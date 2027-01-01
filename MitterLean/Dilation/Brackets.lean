module

public import MitterLean.Dilation.DividedPowers
public import MitterLean.System

@[expose] public section

/-!
# A first-order field dilating the last coordinate

With z a translate of the last coordinate, put P = z D_y + p.
For the generator L define A = [P,L] + 2L and H = [P,A] + A.
The first two commutations with multipliers show that
[H,z] = −z p_yy and [[H,u],u] is twice the squared visible gradient
of u. The divided-power argument now excludes a nonzero constant
visible gradient of p_yy.
-/

namespace MitterLean.Dilation

open MvPolynomial CorankOnePolynomial PolyWeyl PolyWeyl.WeylAlgebra

noncomputable section

variable {n : ℕ} {s : OperatorSystem n} {y : Fin n} {b : ℝ} {p : Poly n}

abbrev Op (n : ℕ) := WeylAlgebra (Fin n) ℝ

def z (y : Fin n) (b : ℝ) : Poly n := X y + C b

def field (s : OperatorSystem n) (y : Fin n) (b : ℝ) (p : Poly n) : Op n :=
  M (z y b) * D s.drift y + M p

def first (P L : Op n) := ⁅P, L⁆ + (2 : ℝ) • L

def second (P L : Op n) := ⁅P, first P L⁆ + first P L

theorem z_deriv (y : Fin n) (b : ℝ) : pderiv y (z y b) = 1 := by
  simp [z]

theorem z_deriv_of_ne {i : Fin n} (hi : i ≠ y) (b : ℝ) : pderiv i (z y b) = 0 := by
  simp [z, pderiv_X_of_ne hi.symm]

theorem field_multiplier (s : OperatorSystem n) (y : Fin n) (b : ℝ) (p u : Poly n) :
    ⁅field s y b p, M u⁆ = M (z y b * pderiv y u) := by
  rw [field, add_lie, lie_M_M, add_zero, lemma_2_13_2]

theorem field_position (s : OperatorSystem n) (y : Fin n) (b : ℝ) (p : Poly n) :
    ⁅field s y b p, M (z y b)⁆ = M (z y b) := by
  rw [field_multiplier, z_deriv, mul_one]

theorem generator_position (s : OperatorSystem n) (y : Fin n) (b : ℝ) :
    ⁅s.generator, M (z y b)⁆ = D s.drift y := by
  rw [OperatorSystem.generator, z, M_add, lie_add, lemma_2_14_1, M_C,
    Algebra.algebraMap_eq_smul_one, lie_smul]
  simp [Ring.lie_def]

theorem field_derivative (s : OperatorSystem n) (y : Fin n) (b : ℝ) (p : Poly n) :
    ⁅D s.drift y, field s y b p⁆ = D s.drift y + M (pderiv y p) := by
  rw [field, lie_add, lie_D_M]
  have h := lie_D_M s.drift y (z y b)
  rw [z_deriv, M_one] at h
  congr 1
  rw [show ⁅D s.drift y, M (z y b) * D s.drift y⁆ =
      ⁅D s.drift y, M (z y b)⁆ * D s.drift y by simp [Ring.lie_def, sub_mul, mul_assoc],
    h, one_mul]

theorem first_position (s : OperatorSystem n) (y : Fin n) (b : ℝ) (p : Poly n) :
    ⁅first (field s y b p) s.generator, M (z y b)⁆ = - M (pderiv y p) := by
  rw [first, add_lie, smul_lie, lie_lie, generator_position, field_position, generator_position,
    ← lie_skew (field s y b p) (D s.drift y), field_derivative, two_smul]
  abel

theorem second_position (s : OperatorSystem n) (y : Fin n) (b : ℝ) (p : Poly n) :
    ⁅second (field s y b p) s.generator, M (z y b)⁆ =
      -(M (z y b) * M (pderiv y (pderiv y p))) := by
  rw [second, add_lie, lie_lie, field_position, sub_add_cancel, first_position, lie_neg,
    field_multiplier, M_mul]

/-- Jacobi applied to two multiplier arguments. -/
private theorem double_lie (P L U V : Op n) :
    ⁅⁅⁅P, L⁆, U⁆, V⁆ =
      ⁅P, ⁅⁅L, U⁆, V⁆⁆ - ⁅⁅L, U⁆, ⁅P, V⁆⁆ - ⁅⁅L, ⁅P, U⁆⁆, V⁆ := by
  rw [lie_lie P L U, sub_lie, lie_lie P ⁅L, U⁆ V]

def energy (u v : Poly n) : Poly n := ∑ i, pderiv i u * pderiv i v

theorem double_generator (s : OperatorSystem n) (u v : Poly n) :
    ⁅⁅s.generator, M u⁆, M v⁆ = M (energy u v) := by
  rw [OperatorSystem.generator, lemma_2_14_0, add_lie, smul_lie, lie_M_M, smul_zero, add_zero,
    sum_lie, energy, M_sum]
  simp only [lemma_2_13_2]

private theorem energy_commutator (u v : Poly n) (y : Fin n) (b : ℝ) :
    z y b * pderiv y (energy u v) - energy u (z y b * pderiv y v) -
      energy (z y b * pderiv y u) v = -2 * pderiv y u * pderiv y v := by
  simp only [energy, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single y]
  · simp only [pderiv_mul, z_deriv]
    ring
  · intro i _ hi
    simp only [pderiv_mul, z_deriv_of_ne hi, pderiv_comm y i]
    ring
  · simp

theorem double_field_generator (s : OperatorSystem n) (y : Fin n) (b : ℝ)
    (p u v : Poly n) :
    ⁅⁅⁅field s y b p, s.generator⁆, M u⁆, M v⁆ =
      M (-2 * pderiv y u * pderiv y v) := by
  rw [double_lie, double_generator, field_multiplier, field_multiplier, field_multiplier,
    double_generator, double_generator, ← M_sub, ← M_sub, energy_commutator]

theorem double_iterated (s : OperatorSystem n) (y : Fin n) (b : ℝ)
    (p u v : Poly n) :
    ⁅⁅⁅field s y b p, ⁅field s y b p, s.generator⁆⁆, M u⁆, M v⁆ =
      M (4 * pderiv y u * pderiv y v) := by
  rw [double_lie, double_field_generator, field_multiplier, field_multiplier, field_multiplier,
    double_field_generator, double_field_generator, ← M_sub, ← M_sub]
  congr 1
  have htwo : pderiv y (2 : Poly n) = 0 := by rw [← map_ofNat (C : ℝ →+* Poly n) 2, pderiv_C]
  simp only [pderiv_mul, z_deriv, map_neg, htwo]
  ring

theorem double_second (s : OperatorSystem n) (y : Fin n) (b : ℝ) (p u : Poly n) :
    ⁅⁅second (field s y b p) s.generator, M u⁆, M u⁆ =
      M (2 * ∑ i ∈ Finset.univ.erase y, (pderiv i u)^2) := by
  simp only [second, first, lie_add, lie_smul, add_lie, smul_lie,
    double_iterated, double_field_generator, double_generator, ← M_smul, ← M_add]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ y)]
  congr 1
  simp only [energy, smul_eq_C_mul, map_ofNat, pow_two]
  ring

/-- Apply an operator to 1 and evaluate on the hyperplane z = 0. -/
def atPoint (a : Fin n → ℝ) : Op n →ₗ[ℝ] ℝ where
  toFun P := aeval a (P.val 1)
  map_add' P Q := map_add (aeval a) _ _
  map_smul' c P := by
    change aeval a (c • P.val 1) = c • aeval a (P.val 1)
    rw [map_smul]

theorem not_finite (hP : field s y b p ∈ s.algebra) (r : Fin n → ℝ)
    (hr : ∀ i, i ≠ y → pderiv i (pderiv y (pderiv y p)) = C (r i))
    (hne : ∃ i, i ≠ y ∧ r i ≠ 0) : ¬ s.FiniteDimensional := by
  let P := field s y b p
  let L := s.generator
  have hA : first P L ∈ s.algebra :=
    s.algebra.add_mem (s.algebra.lie_mem hP s.generator_mem) (s.algebra.smul_mem _ s.generator_mem)
  have hC : second P L ∈ s.algebra := s.algebra.add_mem (s.algebra.lie_mem hP hA) hA
  have hL : ⁅⁅L, M (z y b)⁆, M (z y b)⁆ = 1 := by
    rw [show L = s.generator from rfl, generator_position, lie_D_M, z_deriv, M_one]
  let a := 2 * ∑ i ∈ Finset.univ.erase y, (r i)^2
  have ha : a ≠ 0 := by
    obtain ⟨i, hi, hri⟩ := hne
    exact mul_ne_zero (by norm_num) (Finset.sum_pos' (fun j _ => sq_nonneg (r j))
      ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, sq_pos_of_ne_zero hri⟩).ne'
  let u := pderiv y (pderiv y p)
  have hd : ⁅⁅second P L, M u⁆, M u⁆ = a • (1 : Op n) := by
    rw [show P = field s y b p from rfl, show L = s.generator from rfl,
      double_second, ← Algebra.algebraMap_eq_smul_one, ← M_C]
    congr 1
    simp only [a, map_mul, map_ofNat, map_sum, map_pow]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show u = pderiv y (pderiv y p) from rfl, hr i (Finset.ne_of_mem_erase hi)]
  let point := fun _ : Fin n => -b
  apply DividedPowers.not_finite s.generator_mem hC hL (second_position s y b p)
    (by rw [← M_mul, ← M_mul, mul_comm]) ha hd (atPoint point)
  · change aeval point (1 : Poly n) = 1
    exact map_one _
  · intro B
    change aeval point (z y b * B.val 1) = 0
    simp [z, point]

end

end MitterLean.Dilation
