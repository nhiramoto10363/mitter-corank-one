module

public import MitterLean.Operators.PolyWeyl
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Orthogonal affine changes of variables

Substitute `x ↦ Ux + b` in polynomials and conjugate differential
operators by the resulting equivalence. These formulas control degrees,
the ranks of quadratic parts and the transformation of the Wong matrix.
-/

namespace MitterLean.OrthogonalNormalization

open Matrix MvPolynomial
open scoped Matrix

variable {ι : Type*} [Fintype ι]

/-- The affine coefficient pair after substituting `x = U z - c`. -/
theorem affine_change (U : Matrix ι ι ℝ) (a c z : ι → ℝ) (b : ℝ) :
    a ⬝ᵥ (U *ᵥ z - c) + b = (Uᵀ *ᵥ a) ⬝ᵥ z + (b - a ⬝ᵥ c) := by
  rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose]
  ring

/-- Full expansion after substituting `x = U z - c`, with the quadratic term first. -/
theorem quadratic_change (U A : Matrix ι ι ℝ) (b c z : ι → ℝ) (c₀ : ℝ) :
    (U *ᵥ z - c) ⬝ᵥ (A *ᵥ (U *ᵥ z - c)) + b ⬝ᵥ (U *ᵥ z - c) + c₀ =
      z ⬝ᵥ ((Uᵀ * A * U) *ᵥ z) +
        (Uᵀ *ᵥ (b - A *ᵥ c - Aᵀ *ᵥ c)) ⬝ᵥ z +
        (c ⬝ᵥ (A *ᵥ c) - b ⬝ᵥ c + c₀) := by
  have hdot (v : ι → ℝ) : v ⬝ᵥ (U *ᵥ z) = (Uᵀ *ᵥ v) ⬝ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have htop : (U *ᵥ z) ⬝ᵥ (A *ᵥ (U *ᵥ z)) = z ⬝ᵥ ((Uᵀ * A * U) *ᵥ z) := by
    rw [dotProduct_comm, hdot, dotProduct_comm, mulVec_mulVec, mulVec_mulVec, mul_assoc]
  have hcross : c ⬝ᵥ (A *ᵥ (U *ᵥ z)) = (Uᵀ *ᵥ (Aᵀ *ᵥ c)) ⬝ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hdot]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, htop, hcross,
    dotProduct_comm (U *ᵥ z) (A *ᵥ c), hdot]
  ring

theorem rank_transpose_mul_mul [DecidableEq ι] (U A : Matrix ι ι ℝ)
    (h : U * Uᵀ = 1) : (Uᵀ * A * U).rank = A.rank := by
  have hle (B C D : Matrix ι ι ℝ) : (B * C * D).rank ≤ C.rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  apply le_antisymm (hle _ _ _)
  have hh : U * (Uᵀ * A * U) * Uᵀ = A := by
    rw [← mul_assoc U, ← mul_assoc U, h, one_mul, mul_assoc, h, mul_one]
  simpa only [hh] using hle U (Uᵀ * A * U) Uᵀ

/-- Polynomial `a · x + b` with real coefficients. -/
noncomputable def affine (a : ι → ℝ) (b : ℝ) : MvPolynomial ι ℝ :=
  (∑ i, C (a i) * X i) + C b

theorem totalDegree_affine_le (a : ι → ℝ) (b : ℝ) : (affine a b).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  rw [totalDegree_C, max_eq_left (Nat.zero_le _)]
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

omit [Fintype ι] in
/-- Substitution of degree at most one in every variable cannot increase total degree. -/
theorem totalDegree_aeval_le (g : ι → MvPolynomial ι ℝ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial ι ℝ) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial, algebraMap_eq]
  change (C (p.coeff d) * ∏ i ∈ d.support, g i ^ d i).totalDegree ≤ p.totalDegree
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hd))
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))

/-- Substitution of `U x + t`. The translation is obtained by taking `t = -c`. -/
noncomputable def affineSubst (U : Matrix ι ι ℝ) (t : ι → ℝ) :
    MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
  aeval (fun i => affine (U i) (t i))

theorem affineSubst_affine (U : Matrix ι ι ℝ) (t a : ι → ℝ) (b : ℝ) :
    affineSubst U t (affine a b) = affine (Uᵀ *ᵥ a) (a ⬝ᵥ t + b) := by
  simp only [affineSubst, affine, map_add, map_sum, map_mul, aeval_X,
    aeval_C, algebraMap_eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
  congr 1
  · rw [Finset.sum_comm]
    simp only [mulVec_transpose, vecMul, dotProduct, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  · simp only [dotProduct, map_sum, map_mul]

/-- Substitution by the inverse affine map undoes the original substitution. -/
theorem affineSubst_inverse_comp [DecidableEq ι] (U V : Matrix ι ι ℝ) (t : ι → ℝ)
    (h : U * V = 1) :
    (affineSubst V (-(V *ᵥ t))).comp (affineSubst U t) =
      AlgHom.id ℝ (MvPolynomial ι ℝ) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, AlgHom.id_apply]
  change affineSubst V (-(V *ᵥ t)) (aeval (fun j => affine (U j) (t j)) (X i : MvPolynomial ι ℝ)) = X i
  rw [aeval_X, affineSubst_affine, mulVec_transpose]
  have hrow : (U i) ᵥ* V = (1 : Matrix ι ι ℝ) i := congrFun h i
  have ht : U i ⬝ᵥ (V *ᵥ t) = t i := by
    rw [dotProduct_mulVec, hrow]
    change ((1 : Matrix ι ι ℝ) *ᵥ t) i = t i
    rw [one_mulVec]
  rw [hrow, dotProduct_neg, ht, neg_add_cancel]
  simp [affine, Matrix.one_apply]

/-- The inverse affine substitution has degree at most one on each variable as well. -/
theorem totalDegree_affineSubst [DecidableEq ι] (U V : Matrix ι ι ℝ) (t : ι → ℝ)
    (h : U * V = 1) (p : MvPolynomial ι ℝ) :
    (affineSubst U t p).totalDegree = p.totalDegree := by
  have hinv := affineSubst_inverse_comp U V t h
  apply le_antisymm (totalDegree_aeval_le _ (fun i => totalDegree_affine_le _ _) p)
  have hinvp := DFunLike.congr_fun hinv p
  change affineSubst V (-(V *ᵥ t)) (affineSubst U t p) = p at hinvp
  calc
    p.totalDegree = (affineSubst V (-(V *ᵥ t)) (affineSubst U t p)).totalDegree :=
      congrArg totalDegree hinvp.symm
    _ ≤ (affineSubst U t p).totalDegree :=
      totalDegree_aeval_le _ (fun i => totalDegree_affine_le _ _) _

/-- The residual Wong column transforms under `u' = R u + c`, `y' = ε y + k`.
Here `Rᵀ` is the inverse of `R` and `ε² = 1`. The constant part is kept explicitly. -/
theorem wong_column_change (R G : Matrix ι ι ℝ) (d b c u : ι → ℝ) (ε k y : ℝ)
    (hε : ε * ε = 1) :
    ε • (R *ᵥ (b + G *ᵥ (Rᵀ *ᵥ (u - c)) + (ε * (y - k)) • d)) =
      (ε • (R * G * Rᵀ)) *ᵥ u + y • (R *ᵥ d) +
        (ε • (R *ᵥ b) - (ε • (R * G * Rᵀ)) *ᵥ c - k • (R *ᵥ d)) := by
  simp only [mulVec_add, mulVec_smul, smul_add, smul_smul, ← mul_assoc ε ε, hε, one_mul,
    smul_mulVec, mulVec_mulVec, mulVec_sub, smul_sub, sub_smul, mul_assoc R G Rᵀ]
  abel

open PolyWeyl.WeylAlgebra

private theorem pderiv_affine [DecidableEq ι] (a : ι → ℝ) (b : ℝ) (i : ι) :
    pderiv i (affine a b) = C (a i) := by
  simp only [affine, map_add, map_sum, pderiv_C, add_zero, pderiv_C_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- Formal chain rule for affine substitution, with no invertibility assumption. -/
theorem pderiv_affineSubst (U : Matrix ι ι ℝ) (t : ι → ℝ) (i : ι)
    (p : MvPolynomial ι ℝ) :
    pderiv i (affineSubst U t p) = ∑ j, U j i • affineSubst U t (pderiv j p) := by
  classical
  have hX (j : ι) : affineSubst U t (X j) = affine (U j) (t j) := aeval_X _ _
  have hconst (a : ℝ) : affineSubst U t (C a) = C a := by
    simp [affineSubst, algebraMap_eq]
  induction p using MvPolynomial.induction_on with
  | C a => simp [hconst]
  | add p q hp hq => simp [hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul, pderiv_mul, map_add, smul_add, Finset.sum_add_distrib,
      hp, hX, pderiv_affine, Finset.sum_mul]
    simp only [smul_eq_C_mul, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro j _ hj
      simp [pderiv_X_of_ne (Ne.symm hj)]
    · simp

/-- Affine substitution as an automorphism, with the inverse matrix supplied explicitly. -/
noncomputable def affineSubstEquiv [DecidableEq ι] (U V : Matrix ι ι ℝ) (t : ι → ℝ)
    (h : U * V = 1) : MvPolynomial ι ℝ ≃ₐ[ℝ] MvPolynomial ι ℝ :=
  AlgEquiv.ofAlgHom (affineSubst U t) (affineSubst V (-(V *ᵥ t)))
    (by
      have h' := affineSubst_inverse_comp V U (-(V *ᵥ t)) (mul_eq_one_comm.mp h)
      simpa only [mulVec_neg, neg_neg, mulVec_mulVec, h, one_mulVec] using h')
    (affineSubst_inverse_comp U V t h)

section Conjugation

variable [DecidableEq ι]

local notation "P" => MvPolynomial ι ℝ
local notation "EndP" => Module.End ℝ P

/-- Conjugation by the polynomial substitution automorphism. -/
noncomputable def affineConj (U V : Matrix ι ι ℝ) (t : ι → ℝ) (h : U * V = 1) :
    EndP ≃ₐ[ℝ] EndP where
  __ := (affineSubstEquiv U V t h).toLinearEquiv.conjRingEquiv
  commutes' a := by
    apply LinearMap.ext
    intro p
    change affineSubstEquiv U V t h (a • (affineSubstEquiv U V t h).symm p) = a • p
    rw [map_smul, AlgEquiv.apply_symm_apply]

theorem affineConj_M (U V : Matrix ι ι ℝ) (t : ι → ℝ) (h : U * V = 1) (q : P) :
    affineConj U V t h (M q : EndP) = (M (affineSubst U t q) : EndP) := by
  apply LinearMap.ext
  intro p
  change affineSubstEquiv U V t h (q * (affineSubstEquiv U V t h).symm p) =
    affineSubst U t q * p
  rw [map_mul, AlgEquiv.apply_symm_apply]
  rfl

/-- The coefficient of the new derivative j in the conjugated derivative i is V j i. -/
theorem affineConj_del (U V : Matrix ι ι ℝ) (t : ι → ℝ) (h : U * V = 1) (i : ι) :
    affineConj U V t h (↑(del (σ := ι) (R := ℝ) i) : EndP) = ∑ j, V j i • (↑(del (σ := ι) (R := ℝ) j) : EndP) := by
  apply LinearMap.ext
  intro p
  change affineSubstEquiv U V t h (pderiv i (affineSubst V (-(V *ᵥ t)) p)) = _
  rw [pderiv_affineSubst, map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, coe_del,
    Derivation.coeFn_coe]
  exact Finset.sum_congr rfl fun j _ => congrArg (V j i • ·)
    ((affineSubstEquiv U V t h).apply_symm_apply (pderiv j p))

private theorem sum_squares_orthogonal {A : Type*} [Ring A] [Algebra ℝ A]
    (U : Matrix ι ι ℝ) (h : Uᵀ * U = 1) (B : ι → A) :
    (∑ i, (∑ j, U i j • B j) ^ 2) = ∑ j, B j ^ 2 := by
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  calc
    (∑ k, ∑ i, (U i j * U i k) • (B j * B k)) =
        ∑ k, (Uᵀ * U) j k • (B j * B k) := by
          simp only [Matrix.mul_apply, transpose_apply, Finset.sum_smul]
    _ = B j * B j := by simp [h, Matrix.one_apply]

/-- Orthogonal affine conjugation preserves the polynomial Laplacian. -/
theorem affineConj_laplacian (U : Matrix ι ι ℝ) (t : ι → ℝ) (h : U * Uᵀ = 1) :
    affineConj U Uᵀ t h (∑ i, (↑(del (σ := ι) (R := ℝ) i) : EndP) ^ 2) =
      ∑ i, (↑(del (σ := ι) (R := ℝ) i) : EndP) ^ 2 := by
  simp only [map_sum, map_pow, affineConj_del, transpose_apply]
  exact sum_squares_orthogonal U (mul_eq_one_comm.mp h) _

/-- The drift in the new frame is the substituted drift multiplied by the transpose. -/
noncomputable def affineDrift (U : Matrix ι ι ℝ) (t : ι → ℝ) (f : ι → P) (j : ι) : P :=
  ∑ i, U i j • affineSubst U t (f i)

private theorem sum_affineDrift (U : Matrix ι ι ℝ) (t : ι → ℝ) (h : U * Uᵀ = 1)
    (f : ι → P) (i : ι) :
    (∑ j, U i j • affineDrift U t f j) = affineSubst U t (f i) := by
  simp_rw [affineDrift, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  change (∑ k, (U * Uᵀ) i k • affineSubst U t (f k)) = _
  simp [h, Matrix.one_apply]

theorem affineConj_D (U : Matrix ι ι ℝ) (t : ι → ℝ) (h : U * Uᵀ = 1)
    (f : ι → P) (i : ι) :
    affineConj U Uᵀ t h (↑(D f i) : EndP) =
      ∑ j, U i j • (↑(D (affineDrift U t f) j) : EndP) := by
  have hsum :
      (∑ j, U i j • (M (affineDrift U t f j) : EndP)) =
        (M (affineSubst U t (f i)) : EndP) := by
    apply LinearMap.ext
    intro p
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, coe_M, LinearMap.mulLeft_apply, smul_eq_C_mul,
      ← mul_assoc, ← Finset.sum_mul]
    simp_rw [← smul_eq_C_mul, sum_affineDrift U t h]
  simp only [D, Subalgebra.coe_sub, map_sub, affineConj_del, affineConj_M, transpose_apply,
    smul_sub, Finset.sum_sub_distrib, hsum]

/-- The DMZ operator with transformed drift and substituted potential. -/
theorem affineConj_L₀ (U : Matrix ι ι ℝ) (t : ι → ℝ) (h : U * Uᵀ = 1)
    (f : ι → P) (η : P) :
    affineConj U Uᵀ t h (↑(L₀ f η) : EndP) =
      (↑(L₀ (affineDrift U t f) (affineSubst U t η)) : EndP) := by
  have coe_sq_sum (g : ι → P) :
      (↑(∑ i, D g i ^ 2) : EndP) = ∑ i, (↑(D g i) : EndP) ^ 2 := by
    change (PolyWeyl.WeylAlgebra ι ℝ).val (∑ i, D g i ^ 2) = _
    rw [map_sum]
    simp only [map_pow]
    rfl
  simp only [L₀, Subalgebra.coe_smul, Subalgebra.coe_sub, coe_sq_sum, map_smul, map_sub,
    map_sum, map_pow, affineConj_D, affineConj_M]
  rw [sum_squares_orthogonal U (mul_eq_one_comm.mp h)
    (fun j => (↑(D (affineDrift U t f) j) : EndP))]

omit [DecidableEq ι] in
/-- Coordinate transformation of the polynomial Wong matrix. -/
theorem affineDrift_ω (U : Matrix ι ι ℝ) (t : ι → ℝ) (f : ι → P) (i j : ι) :
    ω (affineDrift U t f) i j =
      ∑ a, ∑ b, (U a i * U b j) • affineSubst U t (ω f a b) := by
  simp only [ω, affineDrift, map_sum, Derivation.map_smul, pderiv_affineSubst, Finset.smul_sum,
    smul_smul, map_sub, smul_sub, Finset.sum_sub_distrib]
  apply congrArg₂ (fun x y : P => x - y)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [mul_comm (U b j) (U a i)]
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [mul_comm (U a i) (U b j)]

noncomputable local instance : LieRing EndP := LieRing.ofAssociativeRing
noncomputable local instance : LieAlgebra ℝ EndP := LieAlgebra.ofAssociativeAlgebra

/-- The polynomial DMZ Lie span in the endomorphism representation. -/
noncomputable def estimationAlgebraEnd (f : ι → P) (η : P) (obs : Set P) :
    LieSubalgebra ℝ EndP :=
  LieSubalgebra.lieSpan ℝ EndP (insert (↑(L₀ f η) : EndP) ((fun q => (M q : EndP)) '' obs))

omit [DecidableEq ι] in
/-- The endomorphism Lie span is the image of the existing Weyl-algebra Lie span. -/
theorem estimationAlgebraEnd_eq_map (f : ι → P) (η : P) (obs : Set P) :
    estimationAlgebraEnd f η obs =
      (estimationAlgebra f η obs).map (PolyWeyl.WeylAlgebra ι ℝ).val.toLieHom := by
  rw [estimationAlgebraEnd, estimationAlgebra, LieSubalgebra.map_lieSpan,
    Set.image_insert_eq, Set.image_image]
  rfl

/-- Conjugation transports the Lie span of the polynomial DMZ generators. -/
theorem affineConj_estimationAlgebraEnd (U : Matrix ι ι ℝ) (t : ι → ℝ)
    (h : U * Uᵀ = 1) (f : ι → P) (η : P) (obs : Set P) :
    (estimationAlgebraEnd f η obs).map (affineConj U Uᵀ t h).toLieEquiv.toLieHom =
      estimationAlgebraEnd (affineDrift U t f) (affineSubst U t η) (affineSubst U t '' obs) := by
  rw [estimationAlgebraEnd, LieSubalgebra.map_lieSpan, estimationAlgebraEnd, Set.image_insert_eq]
  simp only [LieEquiv.coe_toLieHom, AlgEquiv.toLieEquiv_apply, affineConj_L₀]
  rw [Set.image_image, Set.image_image]
  have hobs : (fun q : P => affineConj U Uᵀ t h (M q : EndP)) =
      fun q => (M (affineSubst U t q) : EndP) := funext (affineConj_M U Uᵀ t h)
  change LieSubalgebra.lieSpan ℝ EndP
    (insert (↑(L₀ (affineDrift U t f) (affineSubst U t η)) : EndP)
      ((fun q : P => affineConj U Uᵀ t h (M q : EndP)) '' obs)) = _
  rw [hobs]

end Conjugation

theorem double_lie_affine (f : ι → MvPolynomial ι ℝ) (η : MvPolynomial ι ℝ)
    (a : ι → ℝ) (b : ℝ) :
    ⁅⁅L₀ f η, M (affine a b)⁆, M (affine a b)⁆ =
      (∑ i, (a i) ^ 2) • (1 : PolyWeyl.WeylAlgebra ι ℝ) := by
  classical
  rw [lemma_2_14_2]
  simp_rw [pderiv_affine, ← map_pow, ← map_sum]
  rw [M_C, Algebra.smul_def, mul_one]

theorem one_mem_of_affine_mem {f : ι → MvPolynomial ι ℝ} {η : MvPolynomial ι ℝ}
    {E : LieSubalgebra ℝ (PolyWeyl.WeylAlgebra ι ℝ)} {a : ι → ℝ} {b : ℝ}
    (hL : L₀ f η ∈ E) (haff : M (affine a b) ∈ E) (ha : a ≠ 0) :
    (1 : PolyWeyl.WeylAlgebra ι ℝ) ∈ E := by
  have hs : 0 < ∑ i, (a i) ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    exact (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i))
  have hm := E.lie_mem (E.lie_mem hL haff) haff
  rw [double_lie_affine] at hm
  have hscaled := E.smul_mem (∑ i, (a i) ^ 2)⁻¹ hm
  rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul] at hscaled
  exact hscaled

end MitterLean.OrthogonalNormalization
