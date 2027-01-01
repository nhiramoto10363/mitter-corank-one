module

public import MitterLean.Operators.AbstractDiffAlg

@[expose] public section

/-!
# Bracket identities and the integrand of the energy estimate

The derivations commute pairwise. The divergence identity is the
algebraic step preceding integration by parts on compact support.
-/

namespace MitterLean.AbstractBracket

open scoped BigOperators
open AbstractDiffAlg (M_add M_zero M_one M_smul M_sum lie_M_M)

export AbstractDiffAlg (L₀ ω_antisymm ω_cyclic lie_L₀_M lie_L₀_D)

local instance {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F] :
    LieRing (Module.End R F) := LieRing.ofAssociativeRing

section Operators

variable {R F ι : Type*} [Field R] [CharZero R] [CommRing F] [Algebra R F] [Fintype ι]
variable (d : ι → Derivation R F F) (f : ι → F) (η : F)

noncomputable def multiplier (i j : ι) : F :=
  (∑ a, ω d f j a * ω d f a i) +
    (2⁻¹ : R) • (∑ a, d i (d a (ω d f j a))) + (2⁻¹ : R) • d i (d j η)

omit [CharZero R] in
private theorem lie_mul_right (A B C : Module.End R F) :
    ⁅A, B * C⁆ = ⁅A, B⁆ * C + B * ⁅A, C⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

omit [CharZero R] in
private theorem end_lie_smul (a : R) (A B : Module.End R F) :
    ⁅A, a • B⁆ = a • ⁅A, B⁆ := by
  rw [Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

omit [CharZero R] in
private theorem end_smul_lie (a : R) (A B : Module.End R F) :
    ⁅a • A, B⁆ = a • ⁅A, B⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- First-order and scalar terms of the double bracket. -/
theorem lie_D_lie_L₀_D (hd : ∀ i j a, d i (d j a) = d j (d i a)) (i j : ι) :
    ⁅D d f i, ⁅L₀ d f η, D d f j⁆⁆ =
      (∑ a, M R (d i (ω d f j a)) * D d f a) + M R (multiplier d f η i j) := by
  rw [lie_L₀_D d f η hd, lie_add, lie_add, lie_sum, end_lie_smul, end_lie_smul, lie_D_M, lie_D_M]
  simp_rw [lie_mul_right, lie_D_M, lie_D_D d f hd]
  rw [Finset.sum_add_distrib]
  simp only [multiplier, M_add, M_smul, M_sum, M_mul, map_sum]
  abel

/-- JSSC Lemma 2.14 (2). -/
theorem lemma_2_14_2 (φ : F) :
    ⁅⁅L₀ d f η, M R φ⁆, M R φ⁆ = M R (∑ i, (d i φ)^2) := by
  rw [lie_L₀_M, add_lie, end_smul_lie, lie_M_M, smul_zero, add_zero, sum_lie]
  simp_rw [lemma_2_13_2, sq, M_sum]

variable [DecidableEq ι] (x : ι → F)
variable (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)

include hx

/-- JSSC Lemma 2.14 (1), with coordinate functions specified by their derivatives. -/
theorem lemma_2_14_1 (j : ι) : ⁅L₀ d f η, M R (x j)⁆ = D d f j := by
  rw [lie_L₀_M]
  have h : (∑ i, d i (d i (x j))) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [hx]
    split <;> simp
  rw [h, M_zero, smul_zero, add_zero]
  rw [Finset.sum_eq_single j]
  · rw [hx, ite_eq_left rfl, M_one, one_mul]
  · intro i _ hij
    simp [hx, hij]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- The coordinate case of Jiao–Yau (2025), Lemma 2.14 (2). -/
theorem lemma_2_14_2_X (j : ι) :
    ⁅⁅L₀ d f η, M R (x j)⁆, M R (x j)⁆ = 1 := by
  rw [lemma_2_14_1 d f η x hx, lie_D_M, hx, ite_eq_left rfl, M_one]

/-- JSSC Lemma 2.14 (4). -/
theorem lemma_2_14_4 (j : ι) :
    ⁅L₀ d f η, M R (x j ^ 2)⁆ = M R (2 * x j) * D d f j + 1 := by
  rw [sq, ← M_mul, lie_mul_right, lemma_2_14_1 d f η x hx]
  have h : D d f j * M R (x j) - M R (x j) * D d f j = 1 := by
    rw [← Ring.lie_def, lie_D_M, hx, ite_eq_left rfl, M_one]
  rw [two_mul, M_add, add_mul]
  rw [show D d f j * M R (x j) = 1 + M R (x j) * D d f j by
    rw [← h, sub_add_cancel]]
  abel

end Operators

section Integrand

variable {R F ι : Type*} [CommRing R] [CommRing F] [Algebra R F] [Fintype ι]

/-- Completing the square before integrating the divergence term. -/
theorem pde_integrand_identity (d : ι → Derivation R F F) (f : ι → F) (ψ : F) :
    ψ^2 * ((∑ i, d i (f i)) + ∑ i, f i ^ 2) =
      (∑ i, (ψ * f i - d i ψ)^2) - (∑ i, (d i ψ)^2) + ∑ i, d i (ψ^2 * f i) := by
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [sq, Derivation.leibniz, smul_eq_mul]
  ring

end Integrand

end MitterLean.AbstractBracket
