module

public import MitterLean.Normalization.PencilSupport
public import MitterLean.Operators.PolyWeyl

@[expose] public section

/-!
# Common support of the quadratic parts

Use half the Hessian as the symmetric matrix of a quadratic multiplier.
Maximal rank of a diagonal projection restricts every other such matrix
to the same block. The last results express this as vanishing of partials.
-/

namespace MitterLean.QuadraticSupport

open MvPolynomial PolyWeyl.WeylAlgebra
open scoped BigOperators

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The symmetric quadratic coefficient matrix, obtained from half the Hessian at zero. -/
def quadraticMatrix (p : MvPolynomial σ ℝ) : Matrix σ σ ℝ :=
  fun i j => (2⁻¹ : ℝ) * aeval 0 (pderiv i (pderiv j p))

omit [Fintype σ] in
theorem quadraticMatrix_apply (p : MvPolynomial σ ℝ) (i j : σ) :
    quadraticMatrix p i j =
      if i = j then p.coeff (Finsupp.single i 2)
      else (2⁻¹ : ℝ) * p.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  by_cases hij : i = j
  · subst j
    norm_num [quadraticMatrix, aeval_zero, constantCoeff_eq, coeff_pderiv, ← Finsupp.single_add]
    ring
  · simp [quadraticMatrix, aeval_zero, constantCoeff_eq, coeff_pderiv, hij, Ne.symm hij]

omit [Fintype σ] [DecidableEq σ] in
private theorem pderiv_totalDegree_le {p : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d + 1) (i : σ) :
    (pderiv i p).totalDegree ≤ d := by
  unfold totalDegree
  apply Finset.sup_le
  intro a ha
  have hb : a + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff, coeff_pderiv] at ha
    exact mem_support_iff.mpr (left_ne_zero_of_mul ha)
  have h := (le_totalDegree hb).trans hp
  rw [Finsupp.sum_add_index' (h := fun _ n => n) (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at h
  exact Nat.le_of_add_le_add_right h

omit [Fintype σ] [DecidableEq σ] in
private theorem second_pderiv_eq_C {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 2)
    (i j : σ) :
    pderiv i (pderiv j p) = C (aeval 0 (pderiv i (pderiv j p))) := by
  have hd := pderiv_totalDegree_le (d := 0) (pderiv_totalDegree_le (d := 1) hp j) i
  have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
  conv_rhs => rw [hc, aeval_C]
  exact hc

/-- The normalized quadratic with support `A`. -/
def canonical (A : Finset σ) : MvPolynomial σ ℝ := ∑ i ∈ A, X i * X i

omit [Fintype σ] in
theorem quadraticMatrix_canonical (A : Finset σ) :
    quadraticMatrix (canonical A) = PencilSupport.projection A := by
  ext i j
  have h (x : σ) :
      aeval (0 : σ → ℝ) (pderiv i (pderiv j ((X x : MvPolynomial σ ℝ) * X x))) =
        if x = j then (if x = i then 2 else 0) else 0 := by
    by_cases hj : x = j
    · subst j
      by_cases hi : x = i
      · subst i
        norm_num [pderiv_X]
      · simp [pderiv_X, hi]
    · simp [pderiv_X, hj]
  simp only [quadraticMatrix, canonical, map_sum, h, PencilSupport.projection,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp [Finset.sum_ite_eq']
  · have hzero (x : σ) : (if x = j then (if x = i then (2 : ℝ) else 0) else 0) = 0 := by
      by_cases hx : x = j
      · subst x
        simp [Ne.symm hij]
      · simp [hx]
    simp [hzero, hij]

/-- The normalized polynomial realizes the upper bound used in the rank pencil. -/
theorem rank_quadraticMatrix_canonical (A : Finset σ) :
    (quadraticMatrix (canonical A)).rank = A.card := by
  rw [quadraticMatrix_canonical, PencilSupport.projection, Matrix.rank_diagonal]
  rw [← Fintype.card_coe A]
  apply Fintype.card_congr (Equiv.subtypeEquivRight _)
  intro i
  by_cases hi : i ∈ A <;> simp [hi]

/-- The rank bound on the Lie subalgebra gives a rank bound on the entire pencil. -/
theorem quadraticMatrix_support
    {E : LieSubalgebra ℝ (PolyWeyl.WeylAlgebra σ ℝ)} {A : Finset σ}
    (h₀ : M (canonical A) ∈ E)
    (hmax : ∀ p : MvPolynomial σ ℝ, M p ∈ E → (quadraticMatrix p).rank ≤ A.card)
    {p : MvPolynomial σ ℝ} (hp : M p ∈ E)
    (i j : σ) (hout : i ∉ A ∨ j ∉ A) :
    quadraticMatrix p i j = 0 := by
  have hsymm : (quadraticMatrix p).IsSymm := by
    ext a b
    simp only [quadraticMatrix, Matrix.transpose_apply]
    rw [pderiv_comm]
  have hrank (t : ℝ) : (PencilSupport.projection A + t • quadraticMatrix p).rank ≤ A.card := by
    have hmem : M (canonical A + t • p) ∈ E := by
      rw [M_add, M_smul]
      exact E.add_mem h₀ (E.smul_mem t hp)
    have hmatrix : quadraticMatrix (canonical A + t • p) =
        quadraticMatrix (canonical A) + t • quadraticMatrix p := by
      ext a b
      simp only [quadraticMatrix, map_add, Derivation.map_smul, map_smul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    simpa only [hmatrix, quadraticMatrix_canonical] using hmax _ hmem
  exact PencilSupport.support_of_rank_le_card A (quadraticMatrix p) hsymm hrank i j hout

/-- For a degree-at-most-two multiplier, matrix support implies that the corresponding
polynomial second derivatives vanish. -/
theorem second_pderiv_eq_zero
    {E : LieSubalgebra ℝ (PolyWeyl.WeylAlgebra σ ℝ)} {A : Finset σ}
    (h₀ : M (canonical A) ∈ E)
    (hdegree : ∀ p : MvPolynomial σ ℝ, M p ∈ E → p.totalDegree ≤ 2)
    (hmax : ∀ p : MvPolynomial σ ℝ, M p ∈ E → (quadraticMatrix p).rank ≤ A.card)
    {p : MvPolynomial σ ℝ} (hp : M p ∈ E)
    (i j : σ) (hout : i ∉ A ∨ j ∉ A) :
    pderiv i (pderiv j p) = 0 := by
  have hz := quadraticMatrix_support h₀ hmax hp i j hout
  change (2⁻¹ : ℝ) * aeval 0 (pderiv i (pderiv j p)) = 0 at hz
  rw [second_pderiv_eq_C (hdegree p hp), (mul_eq_zero.mp hz).resolve_left (by norm_num), map_zero]

end

end MitterLean.QuadraticSupport
