module

public import MitterLean.Support.Symbols
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-! Weighted-symbol iteration along a nonzero eigenvector of the visible block. -/

namespace MitterLean.WeightedFlow

open MvPolynomial
open scoped BigOperators

noncomputable section

abbrev Phase (n : ℕ) := SupportSymbols.PhasePoly n ℝ
abbrev U {n : ℕ} (i : Fin n) : Phase n := X (Sum.inl i)
abbrev M {n : ℕ} (i : Fin n) : Phase n := X (Sum.inr i)

def linear {n : ℕ} (x : Fin n → Phase n) (v : Fin n → ℝ) : Phase n :=
  ∑ i, C (v i) * x i

/-- The quadratic position part, with the tail row containing (d,e). -/
def quadratic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Phase n :=
  C (1/2 : ℝ) * ∑ i, U i * linear U (H i)

def ham {n : ℕ} (P : Phase n) : Derivation ℝ (Phase n) (Phase n) :=
  ∑ i : Fin n, ((pderiv (Sum.inr i) P) • pderiv (Sum.inl i) -
    (pderiv (Sum.inl i) P) • pderiv (Sum.inr i))

theorem ham_apply {n : ℕ} (P Q : Phase n) :
    ham P Q = SupportSymbols.poissonBracket P Q := by
  simp [ham, SupportSymbols.poissonBracket, smul_eq_mul]

private theorem ham_U {n : ℕ} (P : Phase n) (i : Fin n) :
    ham P (U i) = pderiv (Sum.inr i) P := by
  simp [ham_apply, SupportSymbols.poissonBracket, pderiv_X, Pi.single_apply, mul_ite]

private theorem ham_M {n : ℕ} (P : Phase n) (i : Fin n) :
    ham P (M i) = -pderiv (Sum.inl i) P := by
  simp [ham_apply, SupportSymbols.poissonBracket, pderiv_X, Pi.single_apply, mul_ite,
    eq_comm]

private theorem D_linear {n : ℕ} (D : Derivation ℝ (Phase n) (Phase n))
    (x : Fin n → Phase n) (v : Fin n → ℝ) :
    D (linear x v) = ∑ i, C (v i) * D (x i) := by
  simp [linear, Derivation.leibniz, smul_eq_mul, ← algebraMap_eq]

private theorem dU_linear {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    pderiv (Sum.inl i) (linear U v) = C (v i) := by
  rw [D_linear]
  simp [pderiv_X, Pi.single_apply, mul_ite, eq_comm]

private theorem dM_linear {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    pderiv (Sum.inr i) (linear M v) = C (v i) := by
  rw [D_linear]
  simp [pderiv_X, Pi.single_apply, mul_ite, eq_comm]

private theorem dM_linear_U {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    pderiv (Sum.inr i) (linear U v) = 0 := by
  rw [D_linear]
  simp

theorem quadratic_dM {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    pderiv (Sum.inr i) (quadratic H) = 0 := by
  simp [quadratic, Derivation.leibniz, dM_linear_U]

theorem quadratic_dU {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i j, H i j = H j i) (i : Fin n) :
    pderiv (Sum.inl i) (quadratic H) = linear U (H i) := by
  simp only [quadratic, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero,
    map_sum, dU_linear, pderiv_X, Pi.single_apply, mul_ite, mul_one,
    Finset.sum_add_distrib, Sum.inl.injEq]
  rw [Finset.sum_ite_eq' _ _ _]
  simp only [Finset.mem_univ, ite_true]
  have hs : (∑ j, U j * C (H j i)) = linear U (H i) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hH j i, mul_comm]
  rw [hs, ← two_mul, ← mul_assoc, ← map_ofNat C 2, ← map_mul]
  norm_num

def ell {n : ℕ} (t : Fin n) (q : Phase n) : Phase n :=
  (∑ i, C (1/2 : ℝ) * (M i)^2) - q * M t

private theorem L_U {n : ℕ} (t i : Fin n) (q : Phase n)
    (hq : ∀ i, pderiv (Sum.inr i) q = 0) :
    ham (ell t q) (U i) = M i - if i = t then q else 0 := by
  rw [ham_U]
  simp [ell, hq, pderiv_X, Pi.single_apply, mul_ite, eq_comm]
  rw [← mul_assoc, ← map_ofNat C 2, ← map_mul]
  norm_num

private theorem L_M {n : ℕ} (t i : Fin n) (q : Phase n) :
    ham (ell t q) (M i) = pderiv (Sum.inl i) q * M t := by
  rw [ham_M]
  simp [ell, mul_comm]

def phaseWeight {n : ℕ} : Fin n ⊕ Fin n → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)

private theorem D_scaled {n : ℕ} (D : Derivation ℝ (Phase n) (Phase n))
    (a : ℝ) (P : Phase n) : D (C a * P) = C a * D P := by
  simp [Derivation.leibniz, smul_eq_mul, ← algebraMap_eq]

private theorem L_linear_U {n : ℕ} (t : Fin n) (q : Phase n)
    (hq : ∀ i, pderiv (Sum.inr i) q = 0) (v : Fin n → ℝ) :
    ham (ell t q) (linear U v) = linear M v - C (v t) * q := by
  rw [D_linear]
  simp only [L_U t _ q hq, mul_sub, Finset.sum_sub_distrib, linear, mul_ite,
    mul_zero]
  simp [eq_comm]

def gammaStep {n : ℕ} (t : Fin n) (q : Phase n) (P : Phase n) : Phase n :=
  ham (ell t q) (ham (ell t q) P)

theorem gamma_seed {n : ℕ} (t : Fin n) (q : Phase n) (v : Fin n → ℝ) (lam : ℝ)
    (hv : (∑ i, C (v i) * pderiv (Sum.inl i) q) = C lam * linear U v) :
    ham (ell t q) (linear M v) = C lam * linear U v * M t := by
  rw [D_linear]
  simp only [L_M, ← mul_assoc, ← Finset.sum_mul, hv]

theorem gamma_step_power {n : ℕ} (t : Fin n) (q : Phase n) (v : Fin n → ℝ) (lam : ℝ)
    (hq : ∀ i, pderiv (Sum.inr i) q = 0) (ht : pderiv (Sum.inl t) q = 0)
    (hvt : v t = 0)
    (hv : (∑ i, C (v i) * pderiv (Sum.inl i) q) = C lam * linear U v)
    (a : ℝ) (j : ℕ) :
    gammaStep t q (C a * linear U v * (M t)^j) =
      C (lam * a) * linear U v * (M t)^(j+1) := by
  have hZ : ham (ell t q) (M t) = 0 := by rw [L_M, ht, zero_mul]
  have hZj : ham (ell t q) ((M t)^j) = 0 := by simp [Derivation.leibniz_pow, hZ]
  unfold gammaStep
  have hLU : ham (ell t q) (linear U v) = linear M v := by
    simp [L_linear_U t q hq, hvt]
  rw [Derivation.leibniz, hZj, D_scaled, hLU]
  simp only [smul_eq_mul, mul_zero, zero_add]
  rw [Derivation.leibniz, hZj, D_scaled, gamma_seed t q v lam hv, map_mul]
  simp only [smul_eq_mul, mul_zero, add_zero]
  rw [pow_succ (M t) j]
  ring

theorem gamma_iterate_nonzero_and_homogeneous {n : ℕ} (t : Fin n) (q : Phase n)
    (v : Fin n → ℝ) (lam : ℝ) (hq : ∀ i, pderiv (Sum.inr i) q = 0)
    (ht : pderiv (Sum.inl t) q = 0) (hvt : v t = 0)
    (hv : (∑ i, C (v i) * pderiv (Sum.inl i) q) = C lam * linear U v)
    (hlam : lam ≠ 0) (hv0 : ∃ i, v i ≠ 0) (s : ℕ) :
    let seed := ham (ell t q) (linear M v)
    (gammaStep t q)^[s] seed ≠ 0 ∧
      IsWeightedHomogeneous phaseWeight ((gammaStep t q)^[s] seed) (2*s+3) := by
  dsimp only
  have formula (k : ℕ) :
      (gammaStep t q)^[k] (ham (ell t q) (linear M v)) =
        C (lam^(k+1)) * linear U v * (M t)^(k+1) := by
    induction k with
    | zero => simp [gamma_seed t q v lam hv]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, gamma_step_power t q v lam hq ht hvt hv,
        pow_succ', pow_succ' lam (k+1)]
      rw [← pow_succ']
  rw [formula]
  obtain ⟨i, hi⟩ := hv0
  have hlin : linear U v ≠ 0 := by
    intro h
    have hh := dU_linear v i
    rw [h, map_zero] at hh
    exact (C_ne_zero.mpr hi) hh.symm
  constructor
  · exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hlam)) hlin)
      (pow_ne_zero _ (X_ne_zero _))
  · have hU : IsWeightedHomogeneous phaseWeight (linear U v) 1 := by
      apply IsWeightedHomogeneous.sum
      intro j _
      exact (isWeightedHomogeneous_X (R := ℝ) phaseWeight (Sum.inl j)).C_mul (v j)
    have hM := (isWeightedHomogeneous_X (R := ℝ) phaseWeight (Sum.inr t)).pow (s+1)
    simpa only [phaseWeight, Sum.elim_inr, show 1 + (s+1) • 2 = 2*s+3 by simp; omega] using
      (hU.C_mul (lam^(s+1))).mul hM

/-- A nonzero symmetric position matrix with zero tail row supplies the
nonzero eigenvalue and transverse seed in the zero-gradient branch. -/
theorem gamma_matrix_iterates {n : ℕ} (t : Fin n) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i j, H i j = H j i) (hH0 : H ≠ 0) (ht : ∀ i, H t i = 0) :
    ∃ v : Fin n → ℝ, ∀ s : ℕ,
      let q := quadratic H
      let seed := ham (ell t q) (linear M v)
      (gammaStep t q)^[s] seed ≠ 0 ∧
        IsWeightedHomogeneous phaseWeight ((gammaStep t q)^[s] seed) (2*s+3) := by
  have hherm : H.IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using hH j i
  obtain ⟨v, lam, hlam, hv0, heig⟩ := hherm.exists_eigenvector_of_ne_zero hH0
  have row (i : Fin n) : (∑ j, H i j * v j) = lam * v i := congrFun heig i
  have hvt : v t = 0 := by
    have he := row t
    simp [ht] at he
    exact he.resolve_left hlam
  have hderiv : (∑ i, C (v i) * pderiv (Sum.inl i) (quadratic H)) =
      C lam * linear U v := by
    simp only [quadratic_dU H hH, linear, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [← mul_assoc, ← map_mul, mul_comm (v _) (H _ _), hH _ i]
    rw [← Finset.sum_mul, ← map_sum, row, map_mul]
  refine ⟨v, fun s => gamma_iterate_nonzero_and_homogeneous t (quadratic H) v lam
    (quadratic_dM H) ?_ hvt hderiv hlam (Function.ne_iff.mp hv0) s⟩
  simp [quadratic_dU H hH, linear, ht]

end
end MitterLean.WeightedFlow
