module

public import MitterLean.Support.Contractions
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

/-!
# Assembly of the full visible support argument

The algebraic inputs are vanishing of the internal contractions, the
growth criterion for the last column and the cyclic identity. The concrete
system is treated in Support.FullVisible.
-/

namespace MitterLean.InnerContractions

open MvPolynomial MitterLean.SupportSymbols
open scoped BigOperators

/-! ## Slopes of an affine matrix and coefficients of the quadratic contraction -/

section Slopes

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Antisymmetry of an affine matrix gives antisymmetry of its slopes. -/
theorem slope_antisymm_of_affine (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (h_antisym : ∀ i j, affineEntry (c i j) (T i j) = -affineEntry (c j i) (T j i))
    (i j k : Fin n) : T i j k = -T j i k := by
  have h := congrArg (pderiv k) (h_antisym i j)
  rw [map_neg, pderiv_affineEntry, pderiv_affineEntry, ← map_neg] at h
  exact C_injective _ _ h

/-- The cyclic condition for an affine matrix gives the cyclic condition for its slopes. -/
theorem slope_cyclic_of_affine (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (h_cyclic : ∀ i j k,
      pderiv k (affineEntry (c i j) (T i j)) +
      pderiv i (affineEntry (c j k) (T j k)) +
      pderiv j (affineEntry (c k i) (T k i)) = 0)
    (i j k : Fin n) : T i j k + T j k i + T k i j = 0 := by
  have h := h_cyclic i j k
  rw [pderiv_affineEntry, pderiv_affineEntry, pderiv_affineEntry, ← map_add, ← map_add] at h
  exact C_injective _ _ (h.trans (map_zero C).symm)

/-- `q_j = 0` gives `T i j k + T k j i = 0` for `i, k ∈ S` (coefficient of `x_i x_k`). -/
theorem slope_sym_of_contractionQuad_zero (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R)
    {j : Fin n} (hq : contractionQuad S T j = 0) {i k : Fin n} (hi : i ∈ S) (hk : k ∈ S) :
    T i j k + T k j i = 0 := by
  have hc := congrArg (fun p : MvPolynomial (Fin n) R =>
    p.coeff (Finsupp.single i 1 + Finsupp.single k 1)) hq
  rw [coeff_contractionQuad_mem_mem S T j hi hk, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hc
  by_cases hik : i = k
  · subst hik
    simp only [ite_true] at hc
    simp [hc]
  · simpa [hik] using hc

/-- `q_j = 0` gives `T i j k = 0` for `i ∈ S`, `k ∉ S` (coefficient of `x_i x_k`). -/
theorem slope_cross_of_contractionQuad_zero (S : Finset (Fin n))
    (T : Fin n → Fin n → Fin n → R) {j : Fin n} (hq : contractionQuad S T j = 0)
    {i k : Fin n} (hi : i ∈ S) (hk : k ∉ S) : T i j k = 0 := by
  have hc := congrArg (fun p : MvPolynomial (Fin n) R =>
    p.coeff (Finsupp.single i 1 + Finsupp.single k 1)) hq
  rw [coeff_contractionQuad_mem_not_mem S T j hi hk, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hc
  exact hc

end Slopes

/-! ## End of A3: the visible block from the visible contractions only -/

section Visible

variable {n : ℕ} {R : Type*} [Field R] [CharZero R]

/-- 3-tensor core of the end of A3, using indices of `S` only: antisymmetry in
`(i, j)`, the cyclic identity and `T i j k + T k j i = 0` (from `q_j = 0`, `j ∈ S`) give
`3 T i j k = 0` on `S`. -/
theorem visible_slope_eq_zero (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R)
    (h_antisym : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, T i j k = -T j i k)
    (h_cyclic : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, T i j k + T j k i + T k i j = 0)
    (h_sym_SS : ∀ i ∈ S, ∀ k ∈ S, ∀ j ∈ S, T i j k + T k j i = 0) :
    ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, T i j k = 0 := by
  intro i hi j hj k hk
  have h1 : T j k i = T i j k := by
    have ha := h_antisym j hj k hk i hi
    have hs := h_sym_SS i hi k hk j hj
    linear_combination ha - hs
  have h2 : T k i j = T i j k := by
    have ha := h_antisym k hk i hi j hj
    have hs := h_sym_SS i hi j hj k hk
    linear_combination ha - hs + h1
  have hc := h_cyclic i hi j hj k hk
  have h3 : (3 : R) * T i j k = 0 := by linear_combination hc - h1 - h2
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

/-- End of A3 (goal A-in), from the visible contractions only.  For an affine matrix
`ω i j = c i j + ∑ k, T i j k * X k` that is antisymmetric and satisfies the cyclic condition, if
the quadratic contraction `q_j` vanishes for the visible `j ∈ S`, then `∂_k ω_{ij} = 0` for
`i, j ∈ S` and every `k`, and the visible block is constant.  No hypothesis on `q_j`, `j ∉ S`, and
none on the size of `Sᶜ`. -/
theorem visible_block_constant_of_contraction_zero
    (S : Finset (Fin n)) (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (h_antisym : ∀ i j, affineEntry (c i j) (T i j) = -affineEntry (c j i) (T j i))
    (h_cyclic : ∀ i j k,
      pderiv k (affineEntry (c i j) (T i j)) +
      pderiv i (affineEntry (c j k) (T j k)) +
      pderiv j (affineEntry (c k i) (T k i)) = 0)
    (h_quad : ∀ j ∈ S,
      homogeneousComponent 2
        (contraction S (fun i l => affineEntry (c i l) (T i l)) j) = 0) :
    (∀ i ∈ S, ∀ j ∈ S, ∀ k, T i j k = 0) ∧
      (∀ i ∈ S, ∀ j ∈ S, affineEntry (c i j) (T i j) = C (c i j)) := by
  have hq : ∀ j ∈ S, contractionQuad S T j = 0 := fun j hj => by
    rw [← homogeneousComponent_two_contraction S c T j, h_quad j hj]
  have hSSS := visible_slope_eq_zero S T
    (fun i _ j _ k _ => slope_antisymm_of_affine c T h_antisym i j k)
    (fun i _ j _ k _ => slope_cyclic_of_affine c T h_cyclic i j k)
    (fun i hi k hk j hj => slope_sym_of_contractionQuad_zero S T (hq j hj) hi hk)
  have hall : ∀ i ∈ S, ∀ j ∈ S, ∀ k, T i j k = 0 := by
    intro i hi j hj k
    by_cases hk : k ∈ S
    · exact hSSS i hi j hj k hk
    · exact slope_cross_of_contractionQuad_zero S T (hq j hj) hi hk
  refine ⟨hall, fun i hi j hj => ?_⟩
  simp [affineEntry, hall i hi j hj]

end Visible

/-! ## The visible part alone is not enough -/

section Counterexample

/-- Slopes of `ω_{01} = x_0`, `ω_{10} = -x_0` for `n = 2`. -/
def exT : Fin 2 → Fin 2 → Fin 2 → ℚ := fun i j k =>
  if k = 0 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0) else 0

/-- `n = 2`, `S = {0}`, `ω_{01} = x_0`: antisymmetry, the cyclic identity, `|Sᶜ| ≤ 1` and the
visible `q_0 = 0` hold, and the tail contraction is `q_1 = x_0² ≠ 0`; the slope `∂_0 ω_{01} = 1`
is not zero.  So `q_j = 0` for `j ∈ S` alone does not give a constant `Ω`. -/
theorem visible_only_not_sufficient :
    (∀ i j k, exT i j k = -exT j i k) ∧
    (∀ i j k, exT i j k + exT j k i + exT k i j = 0) ∧
    (Finset.univ \ ({0} : Finset (Fin 2))).card ≤ 1 ∧
    (∀ j ∈ ({0} : Finset (Fin 2)), contractionQuad {0} exT j = 0) ∧
    contractionQuad {0} exT 1 = X 0 * X 0 ∧
    contractionQuad ({0} : Finset (Fin 2)) exT 1 ≠ 0 ∧
    exT 0 1 0 ≠ 0 := by
  have hq1 : contractionQuad ({0} : Finset (Fin 2)) exT 1 = X 0 * X 0 := by
    simp [contractionQuad, exT, Fin.sum_univ_two]
  refine ⟨?_, ?_, by decide, ?_, hq1, ?_, by simp [exT]⟩
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [exT]
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [exT]
  · intro j hj
    rw [Finset.mem_singleton] at hj
    subst hj
    simp [contractionQuad, exT, Fin.sum_univ_two]
  · rw [hq1]
    exact mul_ne_zero (X_ne_zero 0) (X_ne_zero 0)

end Counterexample

/-! ## A3: from the cubic identities to `q_j = 0` for the visible `j` -/

section SumOfSquares

variable {n : ℕ}

/-- `∑ j ∈ S, x_j q_j = 0`: the antisymmetry of the slopes in `(i, j)` kills the cubic form
`∑ i, j ∈ S, ∑ k, T i j k x_i x_j x_k`. -/
theorem sum_X_mul_contractionQuad_eq_zero {R : Type*} [Field R] [CharZero R]
    (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R)
    (h_antisym : ∀ i j k, T i j k = -T j i k) :
    ∑ j ∈ S, X j * contractionQuad S T j = 0 := by
  have h1 : ∑ j ∈ S, X j * contractionQuad S T j =
      ∑ j ∈ S, ∑ i ∈ S, ∑ k : Fin n, C (T i j k) * X i * X k * X j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold contractionQuad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h2 : (∑ j ∈ S, ∑ i ∈ S, ∑ k : Fin n, C (T i j k) * X i * X k * X j :
      MvPolynomial (Fin n) R) =
      -∑ j ∈ S, ∑ i ∈ S, ∑ k : Fin n, C (T i j k) * X i * X k * X j := by
    nth_rewrite 1 [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h_antisym j i k, map_neg]
    ring
  rw [h1]
  generalize (∑ j ∈ S, ∑ i ∈ S, ∑ k : Fin n, C (T i j k) * X i * X k * X j :
      MvPolynomial (Fin n) R) = s at h2
  have hneg : s = -s := h2
  have h2s : C (2 : R) * s = 0 := by
    have : s + s = 0 := by nth_rewrite 1 [hneg]; exact neg_add_cancel s
    rw [← this, map_ofNat]
    ring
  rcases mul_eq_zero.mp h2s with h | h
  · exact absurd (C_eq_zero.mp h) (by norm_num)
  · exact h

/-- A3, from (3) to `q_j = 0`.  For real polynomials `q_j` (`j ∈ S`) with
`∑ b ∈ S, q_b ∂_b q_j = 0` for `j ∈ S` (the cubic identities (3)) and `∑ j ∈ S, x_j q_j = 0`
(antisymmetry), every `q_j` (`j ∈ S`) is the zero polynomial.  The derivation
`D = ∑ b ∈ S, q_b ∂_b` satisfies `D x_j = q_j` and `D q_j = 0`, so
`SupportContractions.inner_contraction_zero` gives `q_j(x) = 0` at every real point `x`. -/
theorem visible_quad_zero_of_cubic (S : Finset (Fin n)) (q : Fin n → MvPolynomial (Fin n) ℝ)
    (h_cubic : ∀ j ∈ S, ∑ b ∈ S, q b * pderiv b (q j) = 0)
    (h_anti : ∑ j ∈ S, X j * q j = 0) :
    ∀ j ∈ S, q j = 0 := by
  intro j hj
  let D : Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ) :=
    ∑ b ∈ S, q b • pderiv b
  have hD : ∀ p, D p = ∑ b ∈ S, q b * pderiv b p := by
    intro p
    have key : ∀ s : Finset (Fin n),
        (∑ b ∈ s, q b • (pderiv b : Derivation ℝ (MvPolynomial (Fin n) ℝ) _)) p =
          ∑ b ∈ s, q b * pderiv b p := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih,
          smul_apply, smul_eq_mul]
    exact key S
  have hx : ∀ i ∈ S, D (X i) = q i := by
    intro i hi
    rw [hD]
    simp [pderiv_X, Pi.single_apply, hi]
  have hq : ∀ i ∈ S, D (q i) = 0 := fun i hi => by rw [hD]; exact h_cubic i hi
  refine MvPolynomial.funext fun x => ?_
  have h := SupportContractions.inner_contraction_zero S D (fun i => X i) q hx hq h_anti (aeval x) hj
  simpa [aeval_eq_eval] using h

end SumOfSquares

/-! ## Composition: visible and tail contractions give constant `Ω` -/

section Composition

variable {n : ℕ}

/-- Composition of A3 and A5: (i) `q_j = 0` for the visible `j ∈ S` (A1–A3) and
(ii) `q_j = 0` for the tail `j ∉ S` (A4–A5, taken as a hypothesis) give all slopes zero and a
constant `Ω`, when `|Sᶜ| ≤ 1`. -/
theorem affine_omega_constant_of_visible_and_tail {R : Type*} [Field R] [CharZero R]
    (S : Finset (Fin n)) (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (h_antisym : ∀ i j, affineEntry (c i j) (T i j) = -affineEntry (c j i) (T j i))
    (h_cyclic : ∀ i j k,
      pderiv k (affineEntry (c i j) (T i j)) +
      pderiv i (affineEntry (c j k) (T j k)) +
      pderiv j (affineEntry (c k i) (T k i)) = 0)
    (h_visible : ∀ j ∈ S,
      homogeneousComponent 2
        (contraction S (fun i l => affineEntry (c i l) (T i l)) j) = 0)
    (h_tail : ∀ j ∉ S,
      homogeneousComponent 2
        (contraction S (fun i l => affineEntry (c i l) (T i l)) j) = 0)
    (h_comp : (Finset.univ \ S).card ≤ 1) :
    (∀ i j k, T i j k = 0) ∧ (∀ i j, affineEntry (c i j) (T i j) = C (c i j)) :=
  affine_omega_constant_of_contraction_zero S c T h_antisym h_cyclic
    (fun j => by
      by_cases hj : j ∈ S
      · exact h_visible j hj
      · exact h_tail j hj)
    h_comp

/-- A3–A5 in one statement over `ℝ`.  For an affine, antisymmetric matrix `ω` with
the cyclic condition and `|Sᶜ| ≤ 1`, write `q_j` for the quadratic part of `∑ i ∈ S, x_i ω_{ij}`.
If (3) `∑ b ∈ S, q_b ∂_b q_j = 0` for the visible `j ∈ S` (the output of A1–A3 before the sum of
squares) and `q_j = 0` for the tail `j ∉ S` (the output of A4–A5), then all slopes vanish and `Ω`
is constant. -/
theorem affine_omega_constant_of_visible_cubic_and_tail
    (S : Finset (Fin n)) (c : Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ)
    (h_antisym : ∀ i j, affineEntry (c i j) (T i j) = -affineEntry (c j i) (T j i))
    (h_cyclic : ∀ i j k,
      pderiv k (affineEntry (c i j) (T i j)) +
      pderiv i (affineEntry (c j k) (T j k)) +
      pderiv j (affineEntry (c k i) (T k i)) = 0)
    (h_cubic : ∀ j ∈ S, ∑ b ∈ S,
      homogeneousComponent 2 (contraction S (fun i l => affineEntry (c i l) (T i l)) b) *
        pderiv b (homogeneousComponent 2
          (contraction S (fun i l => affineEntry (c i l) (T i l)) j)) = 0)
    (h_tail : ∀ j ∉ S,
      homogeneousComponent 2
        (contraction S (fun i l => affineEntry (c i l) (T i l)) j) = 0)
    (h_comp : (Finset.univ \ S).card ≤ 1) :
    (∀ i j k, T i j k = 0) ∧ (∀ i j, affineEntry (c i j) (T i j) = C (c i j)) := by
  simp only [homogeneousComponent_two_contraction] at h_cubic
  have h_anti := sum_X_mul_contractionQuad_eq_zero S T (slope_antisymm_of_affine c T h_antisym)
  have h_vis := visible_quad_zero_of_cubic S (contractionQuad S T) h_cubic h_anti
  exact affine_omega_constant_of_visible_and_tail S c T h_antisym h_cyclic
    (fun j hj => by rw [homogeneousComponent_two_contraction, h_vis j hj]) h_tail h_comp

end Composition

end MitterLean.InnerContractions
