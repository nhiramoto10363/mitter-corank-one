module

public import MitterLean.Curvature.InitialTerm
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The tail column of the Wong matrix in corank one, general dimension
(the affine curvature argument, §3)

The momentum variables have arbitrary finite index type `σ` with a distinguished
last index `n`. The lowest power of the last variable is tracked using
`MitterLean.Curvature.InitialTerm`.

The symbol derivation is `T b = ξ_n ∇w_d(ξ) ⋅ ∇_ξ b` and the starting symbol is
`H = |ξ|² / 2`. The proof needs `T^m H ≠ 0` for all `m`.

Contents:
* Part 1 (`MvPolynomial σ ℝ`): `T`, `hamiltonian`, the Euler identity `T_hamiltonian`
  (`T H = d ξ_n w_d`), the chain rule on an affine line `derivative_restrict`, and tangency
  `restrict_T`.
* Part 2 (`d = 2`): `eigenline_iterate_ne_zero` (an eigenvector with `v_n ≠ 0`),
  `kernel_axis_iterate_ne_zero` (`A e_n = 0`), and the combined `quadratic_iterate_ne_zero`
  for `∇w = Aξ`.
* Part 3 (`d > 2`, lowest tail exponent): `step_initial`, `iterate_initial`, `iterate_ne_zero`
  with an arbitrary finite family of horizontal derivations.

-/

namespace MitterLean.WongTailGen

noncomputable section

/-! ## Part 1: the symbol derivation on `MvPolynomial σ ℝ` -/

section Symbol

open MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The symbol derivation `T b = ξ_n ∇w ⋅ ∇b`. -/
def T (n : σ) (w b : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  X n * ∑ j, pderiv j w * pderiv j b

/-- The principal symbol of `L₀`: `H = |ξ|² / 2`. -/
def hamiltonian : MvPolynomial σ ℝ := C (1 / 2) * ∑ j, X j ^ 2

theorem pderiv_hamiltonian (j : σ) : pderiv j (hamiltonian : MvPolynomial σ ℝ) = X j := by
  have h2 : (C (1 / 2 : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
    rw [← map_ofNat (C : ℝ →+* MvPolynomial σ ℝ) 2, ← C_mul]
    norm_num
  rw [hamiltonian, Derivation.leibniz, pderiv_C, map_sum, Finset.sum_eq_single j]
  · simp only [Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul]
    simp only [Nat.add_one_sub_one, pow_one, mul_one, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← mul_assoc, h2, one_mul]
    simp
  · intro i _ hij
    simp [Derivation.leibniz_pow, pderiv_X_of_ne hij]
  · simp

/-- **Euler identity** `T H = d ξ_n w` for `w` homogeneous of degree `d`. -/
theorem T_hamiltonian (n : σ) {w : MvPolynomial σ ℝ} {d : ℕ} (hw : w.IsHomogeneous d) :
    T n w hamiltonian = C (d : ℝ) * (X n * w) := by
  have h := hw.sum_X_mul_pderiv
  simp only [T, pderiv_hamiltonian]
  have : ∑ j, pderiv j w * X j = d • w := by
    rw [← h]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this, nsmul_eq_mul, ← map_natCast (C : ℝ →+* MvPolynomial σ ℝ)]
  ring

/-- Restriction to the affine line `ξ = p + t q`. -/
def restrict (p q : σ → ℝ) : MvPolynomial σ ℝ →ₐ[ℝ] Polynomial ℝ :=
  aeval fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X

/-- Chain rule along the line `ξ = p + t q`. -/
theorem derivative_restrict (p q : σ → ℝ) (b : MvPolynomial σ ℝ) :
    Polynomial.derivative (restrict p q b) =
      ∑ j, Polynomial.C (q j) * restrict p q (pderiv j b) := by
  induction b using MvPolynomial.induction_on with
  | C a => simp [restrict, Polynomial.algebraMap_eq]
  | add f g hf hg => simp [map_add, hf, hg, mul_add, Finset.sum_add_distrib]
  | mul_X f i hf =>
    have hX : ∀ j, restrict p q (pderiv j (X i : MvPolynomial σ ℝ)) = if j = i then 1 else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp only [map_mul, Polynomial.derivative_mul, hf, Derivation.leibniz, smul_eq_mul, map_add,
      hX, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [restrict, aeval_X, Polynomial.derivative_add, Polynomial.derivative_C,
      Polynomial.derivative_mul, Polynomial.derivative_X, zero_mul, zero_add, mul_one,
      Finset.sum_mul]
    rw [add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring

/-- **Tangency.** If the gradient of `w` along the line is `λ t q`, the derivation `T` restricts
to `ξ_n|_line ⋅ λ t d/dt`. -/
theorem restrict_T (n : σ) (p q : σ → ℝ) (lam : ℝ) {w : MvPolynomial σ ℝ}
    (hgrad : ∀ j, restrict p q (pderiv j w) = Polynomial.C (lam * q j) * Polynomial.X)
    (b : MvPolynomial σ ℝ) :
    restrict p q (T n w b) = restrict p q (X n) *
      (Polynomial.C lam * Polynomial.X * Polynomial.derivative (restrict p q b)) := by
  simp only [T, map_mul, map_sum, derivative_restrict, hgrad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq σ] in
/-- If `∇w = Aξ`, `A p = 0` and `A q = λ q`, the gradient of `w` along `p + t q` is `λ t q`. -/
theorem restrict_grad_of_linear (A : Matrix σ σ ℝ) {w : MvPolynomial σ ℝ}
    (hw : ∀ j, pderiv j w = ∑ i, C (A j i) * X i) (p q : σ → ℝ) (lam : ℝ)
    (hp : A.mulVec p = 0) (hq : A.mulVec q = lam • q) (j : σ) :
    restrict p q (pderiv j w) = Polynomial.C (lam * q j) * Polynomial.X := by
  have hpj : ∑ i, A j i * p i = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hp j
  have hqj : ∑ i, A j i * q i = lam * q j := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hq j
  rw [hw, map_sum, ← hqj]
  have : ∀ i, restrict p q (C (A j i) * X i) =
      Polynomial.C (A j i * p i) + Polynomial.C (A j i * q i) * Polynomial.X := by
    intro i
    simp only [restrict, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq]
    ring
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, hpj, map_zero, zero_add]

end Symbol

/-! ## Part 2: the quadratic case `d = 2` -/

section Quadratic

open Polynomial

/-- The restricted derivation `g ⋅ λ t d/dt`. -/
def lineStep (g : ℝ[X]) (lam : ℝ) (P : ℝ[X]) : ℝ[X] := g * (C lam * X * derivative P)

/-- With `g = μ t` (an eigenline through the origin): the coefficient of `t^{m+2}` after `m`
steps is `(m+1)! (μλ)^m` times the coefficient of `t²`. -/
theorem lineStep_radial_coeff (μ lam : ℝ) (P : ℝ[X]) (m : ℕ) :
    ((lineStep (C μ * X) lam)^[m] P).coeff (m + 2) =
      ((m + 1).factorial : ℝ) * (μ * lam) ^ m * P.coeff 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', lineStep]
    have : C μ * X * (C lam * X * derivative ((lineStep (C μ * X) lam)^[m] P)) =
        C (μ * lam) * (derivative ((lineStep (C μ * X) lam)^[m] P) * X ^ 2) := by
      rw [C_mul]; ring
    rw [this, coeff_C_mul, show m + 1 + 2 = (m + 1) + 2 by rfl, coeff_mul_X_pow,
      coeff_derivative, ih, Nat.factorial_succ (m + 1)]
    push_cast
    ring

/-- With `g = 1` (a line through `e_n` in a kernel direction): the coefficient of `t²` after `m`
steps is `(2λ)^m` times the coefficient of `t²`. -/
theorem lineStep_axis_coeff (lam : ℝ) (P : ℝ[X]) (m : ℕ) :
    ((lineStep 1 lam)^[m] P).coeff 2 = (2 * lam) ^ m * P.coeff 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', lineStep, one_mul, mul_assoc, coeff_C_mul,
      show (2 : ℕ) = 1 + 1 by rfl, coeff_X_mul, coeff_derivative, ih]
    push_cast
    ring

end Quadratic

section QuadraticSymbol

open MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem restrict_hamiltonian_coeff_two (p q : σ → ℝ) :
    (restrict p q (hamiltonian : MvPolynomial σ ℝ)).coeff 2 = (∑ j, q j ^ 2) / 2 := by
  have : ∀ j, (Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X : Polynomial ℝ) ^ 2 =
      Polynomial.C (p j ^ 2) + Polynomial.C (2 * p j * q j) * Polynomial.X +
        Polynomial.C (q j ^ 2) * Polynomial.X ^ 2 := by
    intro j
    simp only [Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
    ring
  have hj : ∀ j, ((Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X : Polynomial ℝ) ^ 2).coeff 2
      = q j ^ 2 := by
    intro j
    rw [this, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    simp
  simp only [hamiltonian, restrict, map_mul, map_sum, map_pow, aeval_C, aeval_X,
    Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, hj]
  ring

private theorem restrict_iterate (n : σ) (p q : σ → ℝ) (lam : ℝ) {w : MvPolynomial σ ℝ}
    (hgrad : ∀ j, restrict p q (pderiv j w) = Polynomial.C (lam * q j) * Polynomial.X)
    (b : MvPolynomial σ ℝ) (m : ℕ) :
    restrict p q ((T n w)^[m] b) = (lineStep (restrict p q (X n)) lam)^[m] (restrict p q b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', restrict_T n p q lam hgrad,
      ih, lineStep]

omit [DecidableEq σ] in
private theorem sum_sq_pos {v : σ → ℝ} (hv : v ≠ 0) : 0 < ∑ j, v j ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
    lt_of_le_of_ne (sq_nonneg (v i)) (Ne.symm (pow_ne_zero 2 hi))⟩

/-- **`d = 2`, first case.** If the gradient of `w` along the line `ξ = t v` is `λ t v` with
`λ ≠ 0` and `v_n ≠ 0`, then `T^m H ≠ 0` for all `m`: on the line it has the term
`(m+1)! (λ v_n)^m |v|² t^{m+2} / 2`. -/
theorem eigenline_iterate_ne_zero (n : σ) {w : MvPolynomial σ ℝ} (v : σ → ℝ) (lam : ℝ)
    (hgrad : ∀ j, restrict 0 v (pderiv j w) = Polynomial.C (lam * v j) * Polynomial.X)
    (hlam : lam ≠ 0) (hvn : v n ≠ 0) (m : ℕ) :
    (T n w)^[m] hamiltonian ≠ 0 := by
  intro h0
  have hX : restrict 0 v (X n : MvPolynomial σ ℝ) = Polynomial.C (v n) * Polynomial.X := by
    simp [restrict]
  have h := restrict_iterate n 0 v lam hgrad hamiltonian m
  rw [h0, map_zero, hX] at h
  have hc := lineStep_radial_coeff (v n) lam (restrict 0 v (hamiltonian : MvPolynomial σ ℝ)) m
  rw [← h, Polynomial.coeff_zero, restrict_hamiltonian_coeff_two] at hc
  have hv : v ≠ 0 := fun hv => hvn (by rw [hv]; rfl)
  have hpos := sum_sq_pos hv
  have : ((m + 1).factorial : ℝ) * (v n * lam) ^ m * ((∑ j, v j ^ 2) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (mul_ne_zero hvn hlam))) (div_ne_zero hpos.ne' two_ne_zero)
  exact this hc.symm

/-- **`d = 2`, second case.** If the gradient of `w` along the line `ξ = e_n + t v` is `λ t v`
with `λ ≠ 0`, `v ≠ 0` and `v_n = 0`, then `T^m H ≠ 0` for all `m`: on the line it has the term
`(2λ)^m |v|² t² / 2`. -/
theorem kernel_axis_iterate_ne_zero (n : σ) {w : MvPolynomial σ ℝ} (v : σ → ℝ) (lam : ℝ)
    (hgrad : ∀ j, restrict (Pi.single n 1) v (pderiv j w) =
      Polynomial.C (lam * v j) * Polynomial.X)
    (hlam : lam ≠ 0) (hv : v ≠ 0) (hvn : v n = 0) (m : ℕ) :
    (T n w)^[m] hamiltonian ≠ 0 := by
  intro h0
  have hX : restrict (Pi.single n 1) v (X n : MvPolynomial σ ℝ) = 1 := by
    simp [restrict, hvn]
  have h := restrict_iterate n (Pi.single n 1) v lam hgrad hamiltonian m
  rw [h0, map_zero, hX] at h
  have hc := lineStep_axis_coeff lam
    (restrict (Pi.single n 1) v (hamiltonian : MvPolynomial σ ℝ)) m
  rw [← h, Polynomial.coeff_zero, restrict_hamiltonian_coeff_two] at hc
  have hpos := sum_sq_pos hv
  have : (2 * lam) ^ m * ((∑ j, v j ^ 2) / 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hlam)) (div_ne_zero hpos.ne' two_ne_zero)
  exact this hc.symm

/-- **`d = 2`, combined.** Let `∇w = Aξ` and let `v ≠ 0` be an eigenvector of `A` for an
eigenvalue `λ ≠ 0`. If `v_n ≠ 0`, or if `A e_n = 0`, then `T^m H ≠ 0` for all `m`.
Symmetry of `A` is not needed here; the original proof uses it only to see that the two
alternatives are exhaustive (spectral theorem, outside this file). -/
theorem quadratic_iterate_ne_zero (n : σ) (A : Matrix σ σ ℝ)
    {w : MvPolynomial σ ℝ} (hw : ∀ j, pderiv j w = ∑ i, C (A j i) * X i)
    (v : σ → ℝ) (lam : ℝ) (hlam : lam ≠ 0) (hv : v ≠ 0) (hAv : A.mulVec v = lam • v)
    (hcase : v n ≠ 0 ∨ A.mulVec (Pi.single n 1) = 0) (m : ℕ) :
    (T n w)^[m] hamiltonian ≠ 0 := by
  by_cases hvn : v n ≠ 0
  · exact eigenline_iterate_ne_zero n v lam
      (restrict_grad_of_linear A hw 0 v lam (by simp) hAv) hlam hvn m
  · rcases hcase with h | hAn
    · exact absurd h hvn
    · have hvn0 : v n = 0 := not_not.mp hvn
      exact kernel_axis_iterate_ne_zero n v lam
        (restrict_grad_of_linear A hw _ v lam hAn hAv) hlam hv hvn0 m

/-- For symmetric `A` with `A e_n = 0`, an eigenvector for a nonzero eigenvalue has `v_n = 0`
(the original text's "tangent to `ξ = e_n + t v`" in the second case). -/
theorem eigenvector_tail_zero (n : σ) (A : Matrix σ σ ℝ) (hA : A.IsSymm) (v : σ → ℝ) (lam : ℝ)
    (hlam : lam ≠ 0) (hAv : A.mulVec v = lam • v) (hAn : A.mulVec (Pi.single n 1) = 0) :
    v n = 0 := by
  have h1 : ∑ i, A n i * v i = lam * v n := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hAv n
  have h2 : ∀ i, A i n = 0 := by
    intro i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hAn i
  have h3 : ∀ i, A n i = 0 := fun i => by rw [← hA.apply n i]; exact h2 i
  simp only [h3, zero_mul, Finset.sum_const_zero] at h1
  rcases mul_eq_zero.mp h1.symm with h | h
  · exact absurd h hlam
  · exact h

/-- Non-vacuity, first case: `w = H` (so `A = 1`), `v = e_n`, `λ = 1`, in any dimension. -/
example (n : σ) (m : ℕ) : (T n (hamiltonian : MvPolynomial σ ℝ))^[m] hamiltonian ≠ 0 := by
  refine quadratic_iterate_ne_zero n (1 : Matrix σ σ ℝ)
    (fun j => ?_) (Pi.single n 1) 1 one_ne_zero ?_
    (by rw [Matrix.one_mulVec, one_smul]) (Or.inl (by simp)) m
  · rw [pderiv_hamiltonian, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Ne.symm hij]
    · simp
  · intro h
    simpa using congrFun h n

/-- Non-vacuity, second case: on `Fin 2` with tail index `1`, `w = ξ₀² / 2` (so `A = e₀e₀ᵀ`,
`A e₁ = 0`), `v = e₀`, `λ = 1`. -/
example (m : ℕ) :
    (T (1 : Fin 2) (C (1 / 2) * X 0 ^ 2 : MvPolynomial (Fin 2) ℝ))^[m] hamiltonian ≠ 0 := by
  have h2 : (C (2⁻¹ : ℝ) : MvPolynomial (Fin 2) ℝ) * 2 = 1 := by
    rw [← map_ofNat (C : ℝ →+* MvPolynomial (Fin 2) ℝ) 2, ← C_mul]
    norm_num
  refine quadratic_iterate_ne_zero 1 (Matrix.single 0 0 1)
    (fun j => ?_) (Pi.single 0 1) 1 one_ne_zero ?_ ?_ (Or.inr ?_) m
  · fin_cases j
    · simp [Derivation.leibniz_pow, Matrix.single_apply]
      linear_combination (X 0 : MvPolynomial (Fin 2) ℝ) * h2
    · simp [Derivation.leibniz_pow]
  · intro h
    simpa using congrFun h 0
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.single_apply]

end QuadraticSymbol

/-! ## Part 3: `d > 2`, the lowest tail exponent, with any number of horizontal variables -/

section LowestExponent

open Polynomial
open WongTail (HasInitial)

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- The momentum derivation `z ∇w ⋅ ∇b` with the tail variable `z = X` singled out and an
arbitrary finite family of horizontal derivations. -/
def step (D : ι → Derivation ℤ R[X] R[X]) (w b : R[X]) : R[X] :=
  X * (derivative w * derivative b + ∑ i, D i w * D i b)

private theorem derivative_factored (q : R[X]) (n : ℕ) :
    derivative (q * X ^ (n + 1)) =
      (q * C ((n + 1 : ℕ) : R) + derivative q * X) * X ^ n := by
  rw [derivative_mul, derivative_X_pow_succ, pow_succ X n]
  simp only [Nat.cast_succ]
  ring

private theorem horizontal_factored (D : Derivation ℤ R[X] R[X])
    (hD : D X = 0) (q : R[X]) (n : ℕ) :
    D (q * X ^ n) = D q * X ^ n := by
  rw [D.leibniz, D.leibniz_pow, hD]
  simp [mul_comm]

/-- `T b = s e z^{e+s-1} a c + O(z^{e+s})` for `w = z^s a + O(z^{s+1})`,
`b = z^e c + O(z^{e+1})`. -/
theorem step_initial (D : ι → Derivation ℤ R[X] R[X]) (hD : ∀ i, D i X = 0)
    {w b : R[X]} {s e : ℕ} {a c : R}
    (hs : 0 < s) (he : 0 < e) (hw : HasInitial w s a) (hb : HasInitial b e c) :
    HasInitial (step D w b) (e + s - 1) ((s : R) * (e : R) * a * c) := by
  cases s with
  | zero => omega
  | succ s =>
    cases e with
    | zero => omega
    | succ e =>
      obtain ⟨u, rfl, hu⟩ := hw
      obtain ⟨v, rfl, hv⟩ := hb
      refine ⟨(u * C ((s + 1 : ℕ) : R) + derivative u * X) *
        (v * C ((e + 1 : ℕ) : R) + derivative v * X) +
          X ^ 2 * ∑ i, D i u * D i v, ?_, ?_⟩
      · have hsum :
            (∑ i, D i (u * X ^ (s + 1)) * D i (v * X ^ (e + 1))) =
              (∑ i, D i u * D i v) * (X ^ s * X ^ e * X ^ 2) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [horizontal_factored _ (hD i), horizontal_factored _ (hD i),
            pow_succ X s, pow_succ X e]
          ring
        rw [step, derivative_factored, derivative_factored, hsum,
          show e.succ + s.succ - 1 = s + e + 1 by omega, pow_succ X (s + e), pow_add]
        ring
      · simp [mul_coeff_zero, hu, hv]
        ring

/-- The first iterate follows from the Euler identity `T H = d z w`. -/
theorem first_initial (D : ι → Derivation ℤ R[X] R[X])
    {w H : R[X]} {d s : ℕ} {a : R} (hw : HasInitial w s a)
    (hEuler : step D w H = C (d : R) * X * w) :
    HasInitial (step D w H) (s + 1) ((d : R) * a) := by
  obtain ⟨u, rfl, hu⟩ := hw
  refine ⟨C (d : R) * u, ?_, by simp [mul_coeff_zero, hu]⟩
  rw [hEuler, pow_succ]
  ring

variable [IsDomain R] [CharZero R]

/-- At stage `m + 1` the lowest tail exponent is `s + 1 + m (s - 1)` and its coefficient is
nonzero. -/
theorem iterate_initial (D : ι → Derivation ℤ R[X] R[X]) (hD : ∀ i, D i X = 0)
    {w H : R[X]} {d s : ℕ} {a : R} (hd : 0 < d) (hs : 0 < s) (ha : a ≠ 0)
    (hw : HasInitial w s a) (hEuler : step D w H = C (d : R) * X * w) :
    ∃ c : ℕ → R, c 0 = (d : R) * a ∧
      (∀ m, c (m + 1) = (s : R) * ((s + 1 + m * (s - 1) : ℕ) : R) * a * c m) ∧
      ∀ m, c m ≠ 0 ∧
        HasInitial ((step D w)^[m + 1] H) (s + 1 + m * (s - 1)) (c m) := by
  let c : ℕ → R := Nat.rec ((d : R) * a)
    (fun m prev => (s : R) * ((s + 1 + m * (s - 1) : ℕ) : R) * a * prev)
  refine ⟨c, rfl, fun _ => rfl, ?_⟩
  intro m
  induction m with
  | zero =>
    refine ⟨mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) ha, ?_⟩
    simpa [c] using first_initial D hw hEuler
  | succ m ih =>
    have he : 0 < s + 1 + m * (s - 1) := by omega
    refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt he))) ha) ih.1, ?_⟩
    rw [Function.iterate_succ_apply']
    have hindex : s + 1 + (m + 1) * (s - 1) = (s + 1 + m * (s - 1)) + s - 1 := by
      rw [Nat.add_mul, one_mul]
      omega
    rw [hindex]
    exact step_initial D hD hs he hw ih.2

/-- Every iterate, including the initial symbol, is nonzero. -/
theorem iterate_ne_zero (D : ι → Derivation ℤ R[X] R[X]) (hD : ∀ i, D i X = 0)
    {w H : R[X]} {d s : ℕ} {a : R} (hd : 0 < d) (hs : 0 < s) (ha : a ≠ 0)
    (hw : HasInitial w s a) (hEuler : step D w H = C (d : R) * X * w) (m : ℕ) :
    (step D w)^[m] H ≠ 0 := by
  obtain ⟨c, _, _, hc⟩ := iterate_initial D hD hd hs ha hw hEuler
  have hsucc (j : ℕ) : (step D w)^[j + 1] H ≠ 0 := by
    intro h
    have hcoeff := (hc j).2.coeff_eq
    rw [h, coeff_zero] at hcoeff
    exact (hc j).1 hcoeff.symm
  cases m with
  | zero =>
    intro h
    have hH : H = 0 := h
    apply hsucc 0
    simp [hH, step]
  | succ m => exact hsucc m

end LowestExponent

end

end MitterLean.WongTailGen
