module

public import MitterLean.Curvature.LastCoefficientGrowth
public import MitterLean.Support.Eigenline
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section

/-!
# Growth for a polynomial final coefficient

A quadratic top form gives an eigenline or a fixed final momentum.
For higher degree, differentiate in visible directions or use the
lowest exponent of the final momentum. See Section 3 of the notes.
-/

namespace MitterLean.WongTailCases

noncomputable section

open MvPolynomial
open WongTailGen (T hamiltonian)

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ## Part 1: `d = 2`, the dichotomy is exhaustive -/

/-- **Exhaustiveness of the `d = 2` dichotomy.**  A real symmetric `A ≠ 0` has an eigenvector
`v ≠ 0` for an eigenvalue `λ ≠ 0` such that `v_n ≠ 0` or `A e_n = 0`. -/
theorem exists_eigenvector_dichotomy {A : Matrix σ σ ℝ} (hA : A.IsSymm) (hne : A ≠ 0) (n : σ) :
    ∃ (v : σ → ℝ) (lam : ℝ), lam ≠ 0 ∧ v ≠ 0 ∧ A.mulVec v = lam • v ∧
      (v n ≠ 0 ∨ A.mulVec (Pi.single n 1) = 0) := by
  classical
  by_cases hcol : A.mulVec (Pi.single n 1) = 0
  · have hex : ∃ i j, A i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Matrix.ext h)
    obtain ⟨i, j, hij⟩ := hex
    obtain ⟨v, μ, hμ, hv, hvj⟩ := SymbolEigenline.exists_eigenvector_apply_ne_zero hA hij
    exact ⟨v, μ, hμ, fun h => hvj (by rw [h]; rfl), hv, Or.inr hcol⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hcol
    have hin : A i n ≠ 0 := by simpa using hi
    obtain ⟨v, μ, hμ, hv, hvn⟩ := SymbolEigenline.exists_eigenvector_apply_ne_zero hA hin
    exact ⟨v, μ, hμ, fun h => hvn (by rw [h]; rfl), hv, Or.inl hvn⟩

/-- **`d = 2`, matrix form.**  If `∇w = Aξ` with `A` real symmetric and nonzero, then
`T^m H ≠ 0` for all `m`. -/
theorem symmetric_iterate_ne_zero (n : σ) {A : Matrix σ σ ℝ} (hA : A.IsSymm) (hne : A ≠ 0)
    {w : MvPolynomial σ ℝ} (hw : ∀ j, pderiv j w = ∑ i, C (A j i) * X i) (m : ℕ) :
    (T n w)^[m] hamiltonian ≠ 0 := by
  obtain ⟨v, lam, hlam, hv, hAv, hcase⟩ := exists_eigenvector_dichotomy hA hne n
  exact WongTailGen.quadratic_iterate_ne_zero n A hw v lam hlam hv hAv hcase m

/-- The Hessian matrix of `w` at the origin. -/
def hessian (w : MvPolynomial σ ℝ) : Matrix σ σ ℝ :=
  fun j i => (pderiv i (pderiv j w)).coeff 0

omit [Fintype σ] [DecidableEq σ] in
theorem hessian_isSymm (w : MvPolynomial σ ℝ) : (hessian w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hessian]
  rw [pderiv_comm]

omit [DecidableEq σ] in
/-- A homogeneous quadratic has the linear gradient `∇w = (Hess w) ξ`. -/
theorem pderiv_eq_hessian {w : MvPolynomial σ ℝ} (hw : w.IsHomogeneous 2) (j : σ) :
    pderiv j w = ∑ i, C (hessian w j i) * X i := by
  have h1 : (pderiv j w).IsHomogeneous 1 := hw.pderiv
  have h0 : ∀ i, pderiv i (pderiv j w) = C (hessian w j i) := by
    intro i
    have : (pderiv i (pderiv j w)).IsHomogeneous 0 := h1.pderiv
    exact totalDegree_eq_zero_iff_eq_C.mp
      (Nat.le_zero.mp (this.totalDegree_le))
  have hE := h1.sum_X_mul_pderiv
  rw [one_smul] at hE
  rw [← hE]
  exact Finset.sum_congr rfl fun i _ => by rw [h0 i, mul_comm]

omit [DecidableEq σ] in
theorem hessian_ne_zero {w : MvPolynomial σ ℝ} (hw : w.IsHomogeneous 2) (hw0 : w ≠ 0) :
    hessian w ≠ 0 := by
  intro h
  apply hw0
  have hgrad : ∀ j, pderiv j w = 0 := by
    intro j
    rw [pderiv_eq_hessian hw j, h]
    simp
  have hE := hw.sum_X_mul_pderiv
  simp only [hgrad, mul_zero, Finset.sum_const_zero] at hE
  exact (smul_eq_zero.mp hE.symm).resolve_left two_ne_zero

/-- **`d = 2`.**  For a nonzero homogeneous quadratic `w`, `T^m H ≠ 0` for all `m`.  No
eigenvector is given as data. -/
theorem homogeneous_two_iterate_ne_zero (n : σ) {w : MvPolynomial σ ℝ}
    (hw : w.IsHomogeneous 2) (hw0 : w ≠ 0) (m : ℕ) :
    (T n w)^[m] hamiltonian ≠ 0 :=
  symmetric_iterate_ne_zero n (hessian_isSymm w) (hessian_ne_zero hw hw0)
    (pderiv_eq_hessian hw) m

/-! ## Part 2: the abstract model `R[X]` is the multivariable model -/

/-- Read a polynomial as a polynomial in `X n` whose coefficients are polynomials in the other
variables. -/
def tailEquiv (n : σ) :
    MvPolynomial σ ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial {j // j ≠ n} ℝ) :=
  (renameEquiv ℝ (Equiv.optionSubtypeNe n).symm).trans (optionEquivLeft ℝ {j // j ≠ n})

omit [Fintype σ] in
theorem tailEquiv_X_self (n : σ) : tailEquiv n (X n) = Polynomial.X := by
  simp [tailEquiv, optionEquivLeft_X_none]

omit [Fintype σ] in
theorem tailEquiv_X_of_ne (n : σ) {j : σ} (h : j ≠ n) :
    tailEquiv n (X j) = Polynomial.C (X ⟨j, h⟩) := by
  simp [tailEquiv, Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

omit [Fintype σ] in
/-- `tailEquiv` carries `∂/∂x_n` to the derivative of `R[X]`. -/
theorem derivative_tailEquiv (n : σ) (p : MvPolynomial σ ℝ) :
    Polynomial.derivative (tailEquiv n p) = tailEquiv n (pderiv n p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : tailEquiv n (C a) = Polynomial.C (C a) := by
      rw [← algebraMap_eq, AlgEquiv.commutes]; rfl
    simp [this]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    by_cases hi : i = n
    · subst hi
      simp [Derivation.leibniz, hf, tailEquiv_X_self, mul_comm]
    · simp [Derivation.leibniz, hf, tailEquiv_X_of_ne n hi, Pi.single_eq_of_ne hi, mul_comm]

/-- Transport of a derivation `D` of a ring `A` along a ring isomorphism `φ : A ≃ R[X]`.
(Stated for a general coefficient ring `R` so that the `ℤ`-algebra structure on `R[X]` is the one
`WongTailGen.step` uses.) -/
def transportDerivation {A R : Type*} [CommRing A] [CommRing R] (φ : A ≃+* Polynomial R)
    (D : A →+ A) (hD : ∀ a b, D (a * b) = a * D b + b * D a) :
    Derivation ℤ (Polynomial R) (Polynomial R) :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      (AddMonoidHom.mk' (fun p => φ (D (φ.symm p))) (fun a b => by simp)))
    (fun a b => by simp [hD])

theorem transportDerivation_apply {A R : Type*} [CommRing A] [CommRing R]
    (φ : A ≃+* Polynomial R) (D : A →+ A) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (a : A) :
    transportDerivation φ D hD (φ a) = φ (D a) := by
  simp [transportDerivation, Derivation.mk']

/-- The derivation `∂/∂x_j` transported to `R[X]`, `R = ℝ[x_i : i ≠ n]`. -/
def hDeriv (n j : σ) :=
  transportDerivation (tailEquiv n).toRingEquiv
    ((pderiv j : Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ)) :
      MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ).toAddMonoidHom
    (fun a b => by simp [Derivation.leibniz])

omit [Fintype σ] in
theorem hDeriv_apply (n j : σ) (p : MvPolynomial σ ℝ) :
    hDeriv n j (tailEquiv n p) = tailEquiv n (pderiv j p) :=
  transportDerivation_apply (tailEquiv n).toRingEquiv _ _ p

omit [Fintype σ] in
theorem hDeriv_X (n : σ) {j : σ} (h : j ≠ n) : hDeriv n j Polynomial.X = 0 := by
  rw [← tailEquiv_X_self, hDeriv_apply, pderiv_X_of_ne h.symm, map_zero]

/-- **The connection.**  Under `tailEquiv`, the multivariable symbol derivation `T` is the
abstract `step` with the horizontal derivations `∂/∂x_j`, `j ≠ n`. -/
theorem tailEquiv_T (n : σ) (w b : MvPolynomial σ ℝ) :
    tailEquiv n (T n w b) =
      WongTailGen.step (fun j : {j // j ≠ n} => hDeriv n j.1) (tailEquiv n w) (tailEquiv n b) := by
  simp only [T, WongTailGen.step, map_mul, map_sum, tailEquiv_X_self, derivative_tailEquiv]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ n]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun x _ => ?_))
  rw [hDeriv_apply, hDeriv_apply]

theorem tailEquiv_iterate (n : σ) (w b : MvPolynomial σ ℝ) (m : ℕ) :
    tailEquiv n ((T n w)^[m] b) =
      (WongTailGen.step (fun j : {j // j ≠ n} => hDeriv n j.1) (tailEquiv n w))^[m]
        (tailEquiv n b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tailEquiv_T, ih]

/-- **Lowest tail exponent, multivariable form.**  Let `w` be homogeneous of degree `d ≥ 1`
and `w = u ⋅ x_n^s` with `s ≥ 1` and `x_n ∤ u`.  Then `T^m H ≠ 0` for all `m`. -/
theorem lowest_exponent_iterate_ne_zero (n : σ) {w u : MvPolynomial σ ℝ} {d s : ℕ}
    (hw : w.IsHomogeneous d) (hd : 0 < d) (hs : 0 < s) (hwu : w = u * X n ^ s)
    (hu : ¬ X n ∣ u) (m : ℕ) :
    (T n w)^[m] hamiltonian ≠ 0 := by
  intro h0
  have h := tailEquiv_iterate n w hamiltonian m
  rw [h0, map_zero] at h
  have ha : (tailEquiv n u).coeff 0 ≠ 0 := by
    intro hc
    apply hu
    have hX : Polynomial.X ∣ tailEquiv n u := Polynomial.X_dvd_iff.mpr hc
    have := map_dvd (tailEquiv n).symm hX
    rwa [← tailEquiv_X_self n, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at this
  have hinit : WongTail.HasInitial (tailEquiv n w) s ((tailEquiv n u).coeff 0) :=
    ⟨tailEquiv n u, by rw [hwu, map_mul, map_pow, tailEquiv_X_self], rfl⟩
  have hEuler : WongTailGen.step (fun j : {j // j ≠ n} => hDeriv n j.1) (tailEquiv n w)
      (tailEquiv n hamiltonian) =
      Polynomial.C (d : MvPolynomial {j // j ≠ n} ℝ) * Polynomial.X * tailEquiv n w := by
    have hC : (C (d : ℝ) : MvPolynomial σ ℝ) = (d : MvPolynomial σ ℝ) := map_natCast C d
    rw [← tailEquiv_T, WongTailGen.T_hamiltonian n hw, hC, map_mul, map_mul,
      map_natCast (tailEquiv n) d, tailEquiv_X_self,
      map_natCast (Polynomial.C : MvPolynomial {j // j ≠ n} ℝ →+* _) d]
    ring
  exact WongTailGen.iterate_ne_zero (fun j : {j // j ≠ n} => hDeriv n j.1)
    (fun j => hDeriv_X n j.2) hd hs ha hinit hEuler m h.symm

/-! ## Part 3: all `d ≥ 2` -/

omit [DecidableEq σ] in
/-- If all horizontal derivatives of a homogeneous `w` of degree `d ≥ 1` vanish, `x_n ∣ w`. -/
theorem X_dvd_of_horizontal_pderiv_eq_zero (n : σ) {w : MvPolynomial σ ℝ} {d : ℕ}
    (hw : w.IsHomogeneous d) (hd : 0 < d) (h : ∀ j, j ≠ n → pderiv j w = 0) : X n ∣ w := by
  classical
  have hE := hw.sum_X_mul_pderiv
  rw [Finset.sum_eq_single n (fun j _ hj => by rw [h j hj, mul_zero]) (by simp)] at hE
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨C ((d : ℝ)⁻¹) * pderiv n w, ?_⟩
  have : w = C ((d : ℝ)⁻¹) * (d • w) := by
    rw [nsmul_eq_mul, ← map_natCast (C : ℝ →+* MvPolynomial σ ℝ), ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ hd', C_1, one_mul]
  conv_lhs => rw [this, ← hE]
  ring

omit [Fintype σ] [DecidableEq σ] in
/-- Factor out the exact power of `x_n`. -/
theorem exists_tail_factor (n : σ) {w : MvPolynomial σ ℝ} (hw0 : w ≠ 0) :
    ∃ (s : ℕ) (u : MvPolynomial σ ℝ), w = u * X n ^ s ∧ ¬ X n ∣ u := by
  have hX : ¬ IsUnit (X n : MvPolynomial σ ℝ) := (prime_X (i := n)).not_isUnit
  obtain ⟨s, u, hu, hwu⟩ := WfDvdMonoid.max_power_factor' hw0 hX
  exact ⟨s, u, by rw [hwu, mul_comm], hu⟩

/-- Iterated partial derivatives along a list of indices. -/
def pderivList (l : List σ) (w : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  l.foldr (fun j p => pderiv j p) w

omit [Fintype σ] [DecidableEq σ] in
theorem pderivList_append_singleton (l : List σ) (j : σ) (w : MvPolynomial σ ℝ) :
    pderivList (l ++ [j]) w = pderivList l (pderiv j w) := by
  simp [pderivList, List.foldr_append]

/-- **§3, all cases.**  Let `w ≠ 0` be homogeneous of degree `d ≥ 2`.  Then there is a list `l`
of horizontal indices (all `≠ n`) of length at most `d - 2` such that `w' = ∂^l w` (homogeneous
of degree `d - |l| ≥ 2`) satisfies `T_{w'}^m H ≠ 0` for every `m`.

The list is empty when `d = 2` (quadratic case) or `x_n ∣ w` (lowest tail exponent `s ≥ 1`);
otherwise one differentiates in a horizontal direction and repeats. -/
theorem exists_horizontal_derivative_iterate_ne_zero (n : σ) (d : ℕ) :
    ∀ w : MvPolynomial σ ℝ, w.IsHomogeneous d → 2 ≤ d → w ≠ 0 →
      ∃ l : List σ, (∀ j ∈ l, j ≠ n) ∧ l.length + 2 ≤ d ∧
        (pderivList l w).IsHomogeneous (d - l.length) ∧
        ∀ m, (T n (pderivList l w))^[m] hamiltonian ≠ 0 := by
  induction d with
  | zero => intro w _ hd; omega
  | succ d ih =>
    intro w hw hd hw0
    by_cases hdvd : X n ∣ w
    · obtain ⟨s, u, hwu, hu⟩ := exists_tail_factor n hw0
      have hs : 0 < s := by
        rcases Nat.eq_zero_or_pos s with h | h
        · subst h
          rw [pow_zero, mul_one] at hwu
          exact absurd (hwu ▸ hdvd) hu
        · exact h
      exact ⟨[], by simp, by simpa using hd, by simpa [pderivList] using hw,
        fun m => lowest_exponent_iterate_ne_zero n hw (by omega) hs hwu hu m⟩
    · by_cases hd2 : d + 1 = 2
      · rw [hd2] at hw
        exact ⟨[], by simp, by simp [hd2], by simpa [pderivList, hd2] using hw,
          fun m => homogeneous_two_iterate_ne_zero n hw hw0 m⟩
      · have hex : ∃ j, j ≠ n ∧ pderiv j w ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hdvd (X_dvd_of_horizontal_pderiv_eq_zero n hw (by omega) hcon)
        obtain ⟨j, hjn, hj0⟩ := hex
        have hwj : (pderiv j w).IsHomogeneous d := by simpa using hw.pderiv (i := j)
        obtain ⟨l, hl, hlen, hhom, hne⟩ := ih (pderiv j w) hwj (by omega) hj0
        refine ⟨l ++ [j], ?_, ?_, ?_, ?_⟩
        · intro i hi
          rcases List.mem_append.mp hi with h | h
          · exact hl i h
          · rw [List.mem_singleton.mp h]; exact hjn
        · simp; omega
        · rw [pderivList_append_singleton]
          have : d + 1 - (l ++ [j]).length = d - l.length := by simp
          rw [this]; exact hhom
        · intro m
          rw [pderivList_append_singleton]
          exact hne m

/-- Non-vacuity of the reduction: on `Fin 2` with tail index `1`, `w = ξ₀³` is not divisible
by `ξ₁` and has degree `3`, so one horizontal derivative is taken. -/
example : ∃ l : List (Fin 2), (∀ j ∈ l, j ≠ 1) ∧ l.length + 2 ≤ 3 ∧
    ∀ m, (T (1 : Fin 2) (pderivList l (X 0 ^ 3 : MvPolynomial (Fin 2) ℝ)))^[m] hamiltonian ≠ 0 := by
  obtain ⟨l, h1, h2, _, h4⟩ := exists_horizontal_derivative_iterate_ne_zero (1 : Fin 2) 3
    (X 0 ^ 3) (isHomogeneous_X_pow 0 3) (by norm_num) (pow_ne_zero 3 (X_ne_zero 0))
  exact ⟨l, h1, h2, h4⟩

end

end MitterLean.WongTailCases
