module

public import Mathlib.Analysis.Matrix.Spectrum
public import MitterLean.Normalization.OrthogonalNormalization
public import Mathlib.Data.Matrix.Block
public import MitterLean.Operators.PolyWeyl

@[expose] public section

/-!
# From a quadratic multiplier to an orthogonal projection

Center the quadratic form using its symmetric pseudoinverse. Repeated
gradient products give powers of the squared matrix. Polynomial
interpolation on its nonzero eigenvalues gives the projection onto its
image, preserving the rank and membership in the Lie algebra.
-/

open scoped BigOperators
open Matrix Polynomial

namespace MitterLean.CanonicalProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The polynomial attaining one on the nonzero squared eigenvalues and zero at zero.
Repeating a factor for a repeated eigenvalue preserves both properties. -/
private noncomputable def projectionPolynomial (eigenvalues : ι → ℝ) : ℝ[X] :=
  1 - ∏ i, (1 - C ((eigenvalues i ^ 2)⁻¹) * X)

omit [DecidableEq ι] in
private theorem eval_projectionPolynomial (eigenvalues : ι → ℝ) (i : ι) :
    (projectionPolynomial eigenvalues).eval (eigenvalues i ^ 2) = if eigenvalues i = 0 then 0 else 1 := by
  by_cases hi : eigenvalues i = 0
  · simp [projectionPolynomial, eval_prod, hi]
  · have hsq : eigenvalues i ^ 2 ≠ 0 := pow_ne_zero _ hi
    simp only [projectionPolynomial, eval_sub, eval_one, eval_prod, eval_mul,
      eval_C, eval_X, ite_eq_right hi]
    have hprod : (∏ j, (1 - (eigenvalues j ^ 2)⁻¹ * eigenvalues i ^ 2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hsq])
    rw [hprod, sub_zero]

/-- The orthogonal projection onto the image of a real symmetric matrix is a
polynomial in its square with zero constant coefficient. -/
theorem exists_projection_polynomial (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    ∃ p : ℝ[X], p.coeff 0 = 0 ∧
      let P := aeval (A ^ 2) p
      P.IsSymm ∧ P * P = P ∧ Set.range P.mulVec = Set.range A.mulVec := by
  let h : A.IsHermitian := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using (show Aᵀ = A from hA)
  let d := h.eigenvalues
  let F := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have hdiag : A = F (diagonal d) := h.spectral_theorem
  let p := projectionPolynomial d
  let e : ι → ℝ := fun i => if d i = 0 then 0 else 1
  let g : ι → ℝ := fun i => (d i)⁻¹
  have hp : aeval (A ^ 2) p = F (diagonal e) := by
    rw [hdiag, ← map_pow, aeval_algHom_apply]
    congr 1
    have hd : (diagonal d : Matrix ι ι ℝ) = diagonalAlgHom (n := ι) ℝ (α := ℝ) d := rfl
    rw [hd, ← map_pow, aeval_algHom_apply]
    change diagonal (aeval (d ^ 2) p) = diagonal e
    congr 1
    funext i
    have he := aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : ι => ℝ) i) (d ^ 2) p
    exact he.symm.trans (eval_projectionPolynomial d i)
  refine ⟨p, ?_, ?_⟩
  · rw [coeff_zero_eq_eval_zero]
    simp [p, projectionPolynomial, eval_prod]
  dsimp only
  rw [hp]
  have heA : F (diagonal e) * A = A := by
    rw [hdiag, ← map_mul, diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases hi : d i = 0 <;> simp [e, hi]
  have hAg : A * F (diagonal g) = F (diagonal e) := by
    rw [hdiag, ← map_mul, diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases hi : d i = 0 <;> simp [g, e, hi]
  refine ⟨?_, ?_, ?_⟩
  · apply IsHermitian.isSymm
    change star (F (diagonal e)) = F (diagonal e)
    rw [← map_star]
    congr 1
    exact isHermitian_diagonal_of_self_adjoint _ (by ext i; rfl)
  · rw [← map_mul, diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases hi : d i = 0 <;> simp [e, hi]
  · ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨F (diagonal g) *ᵥ x, by rw [mulVec_mulVec, hAg]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨A *ᵥ x, by rw [mulVec_mulVec, heA]⟩

open MvPolynomial

/-- Coordinates translated by a constant vector. -/
noncomputable def coordinates (shift : ι → ℝ) (i : ι) : MvPolynomial ι ℝ :=
  MvPolynomial.X i + MvPolynomial.C (shift i)

/-- The quadratic form in the translated coordinates, as a linear map in its matrix. -/
noncomputable def quadratic (shift : ι → ℝ) :
    Matrix ι ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ where
  toFun M := ∑ i, ∑ j, M i j • (coordinates shift i * coordinates shift j)
  map_add' M N := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c M := by simp [smul_smul, Finset.smul_sum]

noncomputable def gradientPair (u v : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ i, pderiv i u * pderiv i v

omit [DecidableEq ι] in
private theorem quadratic_eq_dotProduct (shift : ι → ℝ) (M : Matrix ι ι ℝ) :
    quadratic shift M =
      coordinates shift ⬝ᵥ (M.map MvPolynomial.C *ᵥ coordinates shift) := by
  simp only [quadratic, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, mulVec, map_apply,
    Finset.mul_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem pderiv_quadratic (shift : ι → ℝ) (M : Matrix ι ι ℝ)
    (hM : M.IsSymm) (k : ι) :
    pderiv k (quadratic shift M) =
      (2 : MvPolynomial ι ℝ) * (M.map MvPolynomial.C *ᵥ coordinates shift) k := by
  have hd (i : ι) : pderiv k (coordinates shift i) = if i = k then 1 else 0 := by
    by_cases hi : i = k
    · subst i; simp [coordinates]
    · simp [coordinates, hi, pderiv_X_of_ne hi]
  have hs (i j : ι) : M i j = M j i := congrFun (congrFun hM j) i
  simp only [quadratic, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, map_sum, pderiv_mul, pderiv_C, hd,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, mul_add,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mulVec, dotProduct, map_apply]
  rw [Finset.sum_comm (f := fun i j => if i = k then _ else _)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hs _ k, Finset.sum_const_zero, zero_add]
  ring

/-- The normalized gradient pairing multiplies the matrices of two symmetric
quadratic forms at the same centre. -/
theorem quarter_gradientPair_quadratic (shift : ι → ℝ) (M N : Matrix ι ι ℝ)
    (hM : M.IsSymm) (hN : N.IsSymm) :
    (1 / 4 : ℝ) • gradientPair (quadratic shift M) (quadratic shift N) =
      quadratic shift (M * N) := by
  have ht : (M.map (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ))ᵀ =
      M.map MvPolynomial.C := by
    apply Matrix.ext
    intro i j
    exact congrArg MvPolynomial.C (congrFun (congrFun hM i) j)
  have hdot :
      (M.map MvPolynomial.C *ᵥ coordinates shift) ⬝ᵥ
          (N.map MvPolynomial.C *ᵥ coordinates shift) =
        quadratic shift (M * N) := by
    rw [← ht, dotProduct_comm, dotProduct_transpose_mulVec, mulVec_mulVec,
      ← Matrix.map_mul (f := MvPolynomial.C), quadratic_eq_dotProduct]
  rw [← hdot]
  simp only [gradientPair, pderiv_quadratic shift M hM, pderiv_quadratic shift N hN,
    dotProduct, Algebra.smul_def, MvPolynomial.algebraMap_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : MvPolynomial.C (1 / 4 : ℝ) * (2 : MvPolynomial ι ℝ) * 2 = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, ← map_mul, ← map_one MvPolynomial.C]
    norm_num
  linear_combination
    ((M.map MvPolynomial.C *ᵥ coordinates shift) i *
      (N.map MvPolynomial.C *ᵥ coordinates shift) i) * hc

/-- (q_m = y^T (A^2)^m y). -/
noncomputable def q (shift : ι → ℝ) (A : Matrix ι ι ℝ) (m : ℕ) :
    MvPolynomial ι ℝ :=
  quadratic shift ((A ^ 2) ^ m)

theorem quarter_gradientPair_q (shift : ι → ℝ) (A : Matrix ι ι ℝ)
    (hA : A.IsSymm) (m : ℕ) :
    (1 / 4 : ℝ) • gradientPair (q shift A m) (q shift A 1) = q shift A (m + 1) := by
  have hB : (A ^ 2).IsSymm := hA.pow 2
  simpa only [q, pow_one, pow_succ _ m] using
    quarter_gradientPair_quadratic shift ((A ^ 2) ^ m) (A ^ 2) (hB.pow m) hB

/-- The quadratic form of a polynomial in (A^2) with zero constant coefficient
lies in the span of the positive powers' quadratic forms. -/
theorem quadratic_aeval_mem_span (shift : ι → ℝ) (A : Matrix ι ι ℝ)
    (p : ℝ[X]) (hp : p.coeff 0 = 0) :
    quadratic shift (aeval (A ^ 2) p) ∈
      Submodule.span ℝ (Set.range (fun m : ℕ => q shift A (m + 1))) := by
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  apply Submodule.sum_mem
  intro m _
  rw [map_smul]
  cases m with
  | zero => simp [hp]
  | succ m => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

private theorem exists_projection_quadratic_mem_aeval (shift : ι → ℝ)
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (E : Submodule ℝ (MvPolynomial ι ℝ))
    (hq : q shift A 1 ∈ E)
    (hclosed : ∀ u ∈ E, ∀ v ∈ E, gradientPair u v ∈ E) :
    ∃ p : ℝ[X], let P := aeval (A ^ 2) p
      P.IsSymm ∧ P * P = P ∧
        Set.range P.mulVec = Set.range A.mulVec ∧ quadratic shift P ∈ E := by
  obtain ⟨p, hp, hs, hi, hr⟩ := exists_projection_polynomial A hA
  refine ⟨p, hs, hi, hr, ?_⟩
  have hq' (m : ℕ) : q shift A (m + 1) ∈ E := by
    induction m with
    | zero => exact hq
    | succ m =>
      rw [← quarter_gradientPair_q shift A hA (m + 1)]
      exact E.smul_mem _ (hclosed _ ‹_› _ hq)
  exact (Submodule.span_le.mpr (by rintro _ ⟨m, rfl⟩; exact hq' m))
    (quadratic_aeval_mem_span shift A p hp)

/-- Gradient closure starting from (q_1) yields the translated projection form. -/
theorem exists_projection_quadratic_mem (shift : ι → ℝ)
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (E : Submodule ℝ (MvPolynomial ι ℝ))
    (hq : q shift A 1 ∈ E)
    (hclosed : ∀ u ∈ E, ∀ v ∈ E, gradientPair u v ∈ E) :
    ∃ P : Matrix ι ι ℝ, P.IsSymm ∧ P * P = P ∧
      Set.range P.mulVec = Set.range A.mulVec ∧ quadratic shift P ∈ E := by
  obtain ⟨p, hp⟩ := exists_projection_quadratic_mem_aeval shift A hA E hq hclosed
  exact ⟨aeval (A ^ 2) p, hp⟩

omit [DecidableEq ι] in
open MitterLean.PolyWeyl.WeylAlgebra in
/-- Polarized double commutator in the polynomial Weyl model. -/
theorem double_commutator_gradientPair (f : ι → MvPolynomial ι ℝ)
    (η u v : MvPolynomial ι ℝ) :
    ⁅⁅L₀ f η, M u⁆, M v⁆ = M (gradientPair u v) := by
  rw [lemma_2_14_0, add_lie, smul_lie, lie_M_M, smul_zero, add_zero, sum_lie]
  simp_rw [lemma_2_13_2, gradientPair, M_sum]

/-- The original affine quadratic (x^T A x + b^T x + c). -/
noncomputable def affineQuadratic (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) :
    MvPolynomial ι ℝ :=
  quadratic 0 A + (∑ i, MvPolynomial.C (b i) * MvPolynomial.X i) + MvPolynomial.C c

/-- Completing the gradient square at any shift satisfying the centering equation. -/
theorem quarter_gradientPair_affine (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (b shift : ι → ℝ) (c : ℝ) (hshift : (A ^ 2).mulVec shift = (1 / 2 : ℝ) • A.mulVec b) :
    ∃ k : ℝ, (1 / 4 : ℝ) • gradientPair (affineQuadratic A b c) (affineQuadratic A b c) =
      q shift A 1 + MvPolynomial.C k := by
  let L := A.map (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ)
  let r : ι → ℝ := b - (2 : ℝ) • A.mulVec shift
  have hr : A.mulVec r = 0 := by
    dsimp [r]
    rw [mulVec_sub, mulVec_smul, mulVec_mulVec, ← pow_two, hshift, smul_smul]
    norm_num
  have hcoords : coordinates shift = coordinates (0 : ι → ℝ) + MvPolynomial.C ∘ shift := by
    funext i
    simp [coordinates]
  have hderiv (i : ι) :
      pderiv i (affineQuadratic A b c) =
        pderiv i (quadratic shift A) + MvPolynomial.C (r i) := by
    have hlin : pderiv i (∑ j, MvPolynomial.C (b j) * MvPolynomial.X j) =
        MvPolynomial.C (b i) := by
      rw [map_sum, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [pderiv_X_of_ne hj]
      · simp
    have hmap : (L.mulVec (MvPolynomial.C ∘ shift)) i = MvPolynomial.C (A.mulVec shift i) :=
      (MvPolynomial.C.map_mulVec A shift i).symm
    simp only [affineQuadratic, map_add, hlin, pderiv_C, add_zero,
      pderiv_quadratic _ A hA]
    change 2 * L.mulVec (coordinates 0) i + _ =
      2 * L.mulVec (coordinates shift) i + _
    rw [hcoords, mulVec_add, Pi.add_apply, hmap]
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_ofNat]
    ring
  have hcross : (∑ i, (L.mulVec (coordinates shift)) i * MvPolynomial.C (r i)) = 0 := by
    have ht : Lᵀ = L := Matrix.ext fun i j =>
      congrArg MvPolynomial.C (congrFun (congrFun hA i) j)
    change L.mulVec (coordinates shift) ⬝ᵥ (MvPolynomial.C ∘ r) = 0
    have hz : L.mulVec (MvPolynomial.C ∘ r) = 0 := by
      funext i
      rw [← MvPolynomial.C.map_mulVec A r i, hr]
      simp
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, ht, hz, dotProduct_zero]
  have hnorm :
      gradientPair (affineQuadratic A b c) (affineQuadratic A b c) =
        gradientPair (quadratic shift A) (quadratic shift A) +
          MvPolynomial.C (∑ i, r i * r i) := by
    simp only [gradientPair, hderiv, pderiv_quadratic _ A hA, map_sum, map_mul]
    change (∑ i, (2 * L.mulVec (coordinates shift) i + MvPolynomial.C (r i)) *
      (2 * L.mulVec (coordinates shift) i + MvPolynomial.C (r i))) = _
    calc
      _ = ∑ i, ((2 * L.mulVec (coordinates shift) i) * (2 * L.mulVec (coordinates shift) i) +
            4 * (L.mulVec (coordinates shift) i * MvPolynomial.C (r i)) +
            MvPolynomial.C (r i) * MvPolynomial.C (r i)) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hcross, mul_zero, add_zero]
  refine ⟨(1 / 4) * ∑ i, r i * r i, ?_⟩
  rw [hnorm, smul_add, quarter_gradientPair_quadratic shift A A hA hA, q, pow_one, pow_two]
  simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

private theorem exists_projection_quadratic_mem_of_affine_aeval (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (b shift : ι → ℝ) (c : ℝ) (hshift : (A ^ 2).mulVec shift = (1 / 2 : ℝ) • A.mulVec b)
    (E : Submodule ℝ (MvPolynomial ι ℝ)) (hone : 1 ∈ E) (hphi : affineQuadratic A b c ∈ E)
    (hclosed : ∀ u ∈ E, ∀ v ∈ E, gradientPair u v ∈ E) :
    ∃ p : ℝ[X], let P := aeval (A ^ 2) p
      P.IsSymm ∧ P * P = P ∧
        Set.range P.mulVec = Set.range A.mulVec ∧ quadratic shift P ∈ E := by
  obtain ⟨k, hk⟩ := quarter_gradientPair_affine A hA b shift c hshift
  have hgrad := E.smul_mem (1 / 4 : ℝ) (hclosed _ hphi _ hphi)
  rw [hk] at hgrad
  have hconst : MvPolynomial.C k ∈ E := by
    simpa [Algebra.smul_def, MvPolynomial.algebraMap_eq] using E.smul_mem k hone
  exact exists_projection_quadratic_mem_aeval shift A hA E
    (by simpa only [add_sub_cancel_right] using E.sub_mem hgrad hconst) hclosed

/-- Part (P)(2) in the polynomial subspace model, at a centre satisfying
(A^2 c_0 = Ab/2). -/
theorem exists_projection_quadratic_mem_of_affine (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (b shift : ι → ℝ) (c : ℝ) (hshift : (A ^ 2).mulVec shift = (1 / 2 : ℝ) • A.mulVec b)
    (E : Submodule ℝ (MvPolynomial ι ℝ)) (hone : 1 ∈ E) (hphi : affineQuadratic A b c ∈ E)
    (hclosed : ∀ u ∈ E, ∀ v ∈ E, gradientPair u v ∈ E) :
    ∃ P : Matrix ι ι ℝ, P.IsSymm ∧ P * P = P ∧
      Set.range P.mulVec = Set.range A.mulVec ∧ quadratic shift P ∈ E := by
  obtain ⟨p, hp⟩ := exists_projection_quadratic_mem_of_affine_aeval
    A hA b shift c hshift E hone hphi hclosed
  exact ⟨aeval (A ^ 2) p, hp⟩

private theorem sq_mulVec_eq_zero_imp (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (v : ι → ℝ) (hv : (A ^ 2).mulVec v = 0) : A.mulVec v = 0 := by
  apply dotProduct_self_eq_zero.mp
  rw [← dotProduct_transpose_mulVec, (show Aᵀ = A from hA), mulVec_mulVec,
    ← pow_two, hv, dotProduct_zero]

/-- Spectral Moore–Penrose inverse of a real symmetric matrix (with zero inverse at zero). -/
noncomputable def symmetricPseudoInverse (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    Matrix ι ι ℝ :=
  let h : A.IsHermitian := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using (show Aᵀ = A from hA)
  Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary (diagonal fun i => (h.eigenvalues i)⁻¹)

noncomputable def canonicalCenter (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : ι → ℝ) :
    ι → ℝ :=
  (1 / 2 : ℝ) • (symmetricPseudoInverse A hA).mulVec b

set_option maxRecDepth 1024 in
/-- The spectral centre is the unique solution of the normal equation in the image of A. -/
theorem canonicalCenter_spec (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : ι → ℝ) :
    let c₀ := canonicalCenter A hA b
    c₀ ∈ Set.range A.mulVec ∧ (A ^ 2).mulVec c₀ = (1 / 2 : ℝ) • A.mulVec b ∧
      ∀ v ∈ Set.range A.mulVec, (A ^ 2).mulVec v = (1 / 2 : ℝ) • A.mulVec b → v = c₀ := by
  let h : A.IsHermitian := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using (show Aᵀ = A from hA)
  let d := h.eigenvalues
  let F := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  let B := symmetricPseudoInverse A hA
  let G := F (diagonal fun i => (d i)⁻¹ ^ 2)
  have hdiag : A = F (diagonal d) := h.spectral_theorem
  have hB : B = F (diagonal fun i => (d i)⁻¹) := rfl
  have hAG : A * G = B := by
    rw [hdiag, hB, show G = F (diagonal fun i => (d i)⁻¹ ^ 2) from rfl,
      ← map_mul, diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases hi : d i = 0 <;> simp [hi, pow_two]
  have hAB : A ^ 2 * B = A := by
    rw [hB, hdiag, ← map_pow, ← map_mul, pow_two, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases hi : d i = 0 <;> simp [hi]
  have hc : canonicalCenter A hA b ∈ Set.range A.mulVec :=
    ⟨(1 / 2 : ℝ) • G.mulVec b, by rw [canonicalCenter, mulVec_smul, mulVec_mulVec, hAG]⟩
  have he : (A ^ 2).mulVec (canonicalCenter A hA b) = (1 / 2 : ℝ) • A.mulVec b := by
    rw [canonicalCenter, mulVec_smul, mulVec_mulVec, hAB]
  refine ⟨hc, he, ?_⟩
  intro v hv hvEq
  obtain ⟨x, hx⟩ := hv
  obtain ⟨y, hy⟩ := hc
  have hdiff : v - canonicalCenter A hA b = A.mulVec (x - y) := by
    rw [mulVec_sub, hx, hy]
  have hz : (A ^ 2).mulVec (v - canonicalCenter A hA b) = 0 := by
    rw [mulVec_sub, hvEq, he, sub_self]
  have hz' := sq_mulVec_eq_zero_imp A hA _ hz
  rw [hdiff, mulVec_mulVec, ← pow_two] at hz'
  exact sub_eq_zero.mp (hdiff.trans (sq_mulVec_eq_zero_imp A hA _ hz'))

/-- A shift solving the centering equation exists even when (A) is singular. -/
theorem exists_center (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : ι → ℝ) :
    ∃ shift : ι → ℝ, (A ^ 2).mulVec shift = (1 / 2 : ℝ) • A.mulVec b :=
  ⟨canonicalCenter A hA b, (canonicalCenter_spec A hA b).2.1⟩

section LieTransfer

open MitterLean.PolyWeyl MitterLean.PolyWeyl.WeylAlgebra

omit [Fintype ι] [DecidableEq ι] in
/-- The polynomials whose multiplication operators belong to a Lie subalgebra. -/
noncomputable def multiplicationSubmodule (E : LieSubalgebra ℝ (WeylAlgebra ι ℝ)) :
    Submodule ℝ (MvPolynomial ι ℝ) where
  carrier := {u | M u ∈ E}
  zero_mem' := by simp [M_zero]
  add_mem' := by
    intro u v hu hv
    change M (u + v) ∈ E
    rw [M_add]
    exact E.add_mem hu hv
  smul_mem' := by
    intro a u hu
    change M (a • u) ∈ E
    rw [M_smul]
    exact E.smul_mem a hu

omit [DecidableEq ι] in
theorem gradientPair_mem_multiplicationSubmodule
    {E : LieSubalgebra ℝ (WeylAlgebra ι ℝ)} {f : ι → MvPolynomial ι ℝ}
    {η : MvPolynomial ι ℝ} (hL : L₀ f η ∈ E)
    {u v : MvPolynomial ι ℝ}
    (hu : u ∈ multiplicationSubmodule E) (hv : v ∈ multiplicationSubmodule E) :
    gradientPair u v ∈ multiplicationSubmodule E := by
  change M (gradientPair u v) ∈ E
  rw [← double_commutator_gradientPair f η]
  exact E.lie_mem (E.lie_mem hL hu) hv

theorem exists_projection_quadratic_mem_of_lie
    {E : LieSubalgebra ℝ (WeylAlgebra ι ℝ)} {f : ι → MvPolynomial ι ℝ}
    {η : MvPolynomial ι ℝ} (hL : L₀ f η ∈ E) (hone : (1 : WeylAlgebra ι ℝ) ∈ E)
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b shift : ι → ℝ) (c : ℝ)
    (hshift : (A ^ 2).mulVec shift = (1 / 2 : ℝ) • A.mulVec b)
    (hphi : M (affineQuadratic A b c) ∈ E) :
    ∃ P : Matrix ι ι ℝ, P.IsSymm ∧ P * P = P ∧
      Set.range P.mulVec = Set.range A.mulVec ∧ M (quadratic shift P) ∈ E :=
  exists_projection_quadratic_mem_of_affine A hA b shift c hshift
    (multiplicationSubmodule E) (by change M (1 : MvPolynomial ι ℝ) ∈ E; rwa [M_one])
    hphi (fun _ hu _ hv => gradientPair_mem_multiplicationSubmodule hL hu hv)

/-- Part (P)(2) at the centre given by the Moore–Penrose inverse. -/
theorem exists_canonical_projection_mem_of_lie
    {E : LieSubalgebra ℝ (WeylAlgebra ι ℝ)} {f : ι → MvPolynomial ι ℝ}
    {η : MvPolynomial ι ℝ} (hL : L₀ f η ∈ E) (hone : (1 : WeylAlgebra ι ℝ) ∈ E)
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : ι → ℝ) (c : ℝ)
    (hφ : M (affineQuadratic A b c) ∈ E) :
    ∃ P : Matrix ι ι ℝ, P.IsSymm ∧ P * P = P ∧
      Set.range P.mulVec = Set.range A.mulVec ∧ M (quadratic (canonicalCenter A hA b) P) ∈ E :=
  exists_projection_quadratic_mem_of_lie hL hone A hA b (canonicalCenter A hA b)
    c (canonicalCenter_spec A hA b).2.1 hφ

end LieTransfer

open MitterLean.OrthogonalNormalization (affine)

private theorem gradientPair_X (i : ι) (p : MvPolynomial ι ℝ) :
    gradientPair (MvPolynomial.X i) p = pderiv i p := by
  unfold gradientPair
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [pderiv_X_of_ne (Ne.symm hj)]
  · simp

private theorem pderiv_affineQuadratic (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (b : ι → ℝ) (c : ℝ) (i : ι) :
    pderiv i (affineQuadratic A b c) = affine (fun j => 2 * A i j) (b i) := by
  have hlin : pderiv i (∑ j, MvPolynomial.C (b j) * MvPolynomial.X j) =
      MvPolynomial.C (b i) := by
    rw [map_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [pderiv_X_of_ne hj]
    · simp
  simp only [affineQuadratic, map_add, hlin, pderiv_C, add_zero, pderiv_quadratic _ A hA,
    affine, mulVec, dotProduct, Matrix.map_apply, coordinates, Pi.zero_apply, map_zero,
    Finset.mul_sum, map_mul, map_ofNat, mul_assoc]

section Blocks

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The prescribed linear coordinate space forces both off-diagonal Hessian blocks to vanish. -/
theorem mixed_entries_eq_zero (A : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hA : A.IsSymm)
    (b : α ⊕ β → ℝ) (c : ℝ) (E : Submodule ℝ (MvPolynomial (α ⊕ β) ℝ))
    (hone : 1 ∈ E) (hX : ∀ i : α, MvPolynomial.X (Sum.inl i) ∈ E)
    (hlinear : ∀ a, affine a 0 ∈ E → ∀ j : β, a (Sum.inr j) = 0)
    (hφ : affineQuadratic A b c ∈ E)
    (hclosed : ∀ u ∈ E, ∀ v ∈ E, gradientPair u v ∈ E) (i : α) (j : β) :
    A (Sum.inl i) (Sum.inr j) = 0 ∧ A (Sum.inr j) (Sum.inl i) = 0 := by
  have hd := hclosed _ (hX i) _ hφ
  rw [gradientPair_X, pderiv_affineQuadratic A hA] at hd
  have hc : MvPolynomial.C (b (Sum.inl i)) ∈ E := by
    simpa [Algebra.smul_def, MvPolynomial.algebraMap_eq] using E.smul_mem (b (Sum.inl i)) hone
  have hm : affine (fun k => 2 * A (Sum.inl i) k) 0 ∈ E := by
    simpa only [affine, map_zero, add_zero, add_sub_cancel_right] using E.sub_mem hd hc
  have hz := hlinear _ hm j
  have hzero : A (Sum.inl i) (Sum.inr j) = 0 := by linarith
  have ht : Aᵀ = A := hA
  have hij : A (Sum.inr j) (Sum.inl i) = A (Sum.inl i) (Sum.inr j) :=
    congrFun (congrFun ht (Sum.inl i)) (Sum.inr j)
  exact ⟨hzero, hij.trans hzero⟩

private theorem projection_diagonal (P : Matrix ι ι ℝ) (hs : P.IsSymm) (hp : P * P = P) :
    ∃ (U : Matrix ι ι ℝ) (d : ι → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * P * U = diagonal d ∧ ∀ i, d i = 0 ∨ d i = 1 := by
  have h : P.IsHermitian := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using (show Pᵀ = P from hs)
  let V := h.eigenvectorUnitary
  let U : Matrix ι ι ℝ := V
  have hstar : star U = Uᵀ := conjTranspose_eq_transpose_of_trivial _
  have hl : Uᵀ * U = 1 := hstar ▸ Unitary.coe_star_mul_self V
  have hr : U * Uᵀ = 1 := hstar ▸ Unitary.coe_mul_star_self V
  have hd : Uᵀ * P * U = diagonal h.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_star_apply, ← mul_assoc, U, V,
      Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      h.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨U, h.eigenvalues, hl, hr, hd, fun i => ?_⟩
  have hid : diagonal h.eigenvalues * diagonal h.eigenvalues = diagonal h.eigenvalues := by
    rw [← hd, mul_assoc (Uᵀ * P), ← mul_assoc U, ← mul_assoc U, hr, one_mul,
      mul_assoc Uᵀ P (P * U), ← mul_assoc P P U, hp, ← mul_assoc]
  have hi := congrFun (congrFun hid i) i
  rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at hi
  exact mul_eq_zero.mp (show h.eigenvalues i * (h.eigenvalues i - 1) = 0 by nlinarith)
    |>.imp id (fun h => sub_eq_zero.mp h)

/-- Polynomial evaluation preserves the two diagonal blocks. -/
theorem aeval_fromBlocks (A : Matrix α α ℝ) (B : Matrix β β ℝ) (p : ℝ[X]) :
    aeval (fromBlocks A 0 0 B) p = fromBlocks (aeval A p) 0 0 (aeval B p) := by
  simp only [Polynomial.aeval_eq_sum_range, fromBlocks_diagonal_pow]
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [Matrix.sum_apply, fromBlocks]

omit [DecidableEq α] [DecidableEq β] in
/-- Equality of the images of two block diagonal matrices implies equality
of the images in each block. -/
theorem range_fromBlocks_eq (A P : Matrix α α ℝ) (B Q : Matrix β β ℝ)
    (h : Set.range (fromBlocks A 0 0 B).mulVec =
      Set.range (fromBlocks P 0 0 Q).mulVec) :
    Set.range A.mulVec = Set.range P.mulVec ∧ Set.range B.mulVec = Set.range Q.mulVec := by
  have hl (M : Matrix α α ℝ) (N : Matrix β β ℝ) :
      (fun v => v ∘ Sum.inl) '' Set.range (fromBlocks M 0 0 N).mulVec =
        Set.range M.mulVec := by
    ext v
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x ∘ Sum.inl, by funext i; simp [fromBlocks_mulVec]⟩
    · rintro ⟨x, rfl⟩
      refine ⟨_, ⟨Sum.elim x 0, rfl⟩, ?_⟩
      funext i
      simp [fromBlocks_mulVec, Function.comp_def]
  have hr (M : Matrix α α ℝ) (N : Matrix β β ℝ) :
      (fun v => v ∘ Sum.inr) '' Set.range (fromBlocks M 0 0 N).mulVec =
        Set.range N.mulVec := by
    ext v
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x ∘ Sum.inr, by funext i; simp [fromBlocks_mulVec]⟩
    · rintro ⟨x, rfl⟩
      refine ⟨_, ⟨Sum.elim 0 x, rfl⟩, ?_⟩
      funext i
      simp [fromBlocks_mulVec, Function.comp_def]
  constructor
  · rw [← hl A B, h, hl]
  · rw [← hr A B, h, hr]

/-- Orthogonal diagonalization of both blocks of an orthogonal projection. -/
theorem projection_diagonal_blocks (P₁ : Matrix α α ℝ) (P₂ : Matrix β β ℝ)
    (hs₁ : P₁.IsSymm) (hs₂ : P₂.IsSymm) (hp₁ : P₁ * P₁ = P₁) (hp₂ : P₂ * P₂ = P₂) :
    ∃ (U₁ : Matrix α α ℝ) (U₂ : Matrix β β ℝ) (d₁ : α → ℝ) (d₂ : β → ℝ),
      let U := fromBlocks U₁ 0 0 U₂
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * fromBlocks P₁ 0 0 P₂ * U = diagonal (Sum.elim d₁ d₂) ∧
      (∀ i, d₁ i = 0 ∨ d₁ i = 1) ∧ (∀ j, d₂ j = 0 ∨ d₂ j = 1) := by
  obtain ⟨U₁, d₁, hl₁, hr₁, hd₁, h₁⟩ := projection_diagonal P₁ hs₁ hp₁
  obtain ⟨U₂, d₂, hl₂, hr₂, hd₂, h₂⟩ := projection_diagonal P₂ hs₂ hp₂
  refine ⟨U₁, U₂, d₁, d₂, ?_, ?_, ?_, h₁, h₂⟩
  · simp [fromBlocks_transpose, fromBlocks_multiply, hl₁, hl₂, fromBlocks_one]
  · simp [fromBlocks_transpose, fromBlocks_multiply, hr₁, hr₂, fromBlocks_one]
  · simp [fromBlocks_transpose, fromBlocks_multiply, hd₁, hd₂, fromBlocks_diagonal]

omit [DecidableEq α] in
/-- A homogeneous combination of rotated and translated coordinates belongs to
the polynomial space exactly when its coefficients vanish on the right block. -/
theorem rotated_affine_mem_iff (E : Submodule ℝ (MvPolynomial (α ⊕ β) ℝ))
    (hone : 1 ∈ E) (hX : ∀ i : α, MvPolynomial.X (Sum.inl i) ∈ E)
    (hlinear : ∀ a, affine a 0 ∈ E → ∀ j : β, a (Sum.inr j) = 0)
    (U₁ : Matrix α α ℝ) (U₂ : Matrix β β ℝ) (h₂ : U₂ᵀ * U₂ = 1)
    (a shift : α ⊕ β → ℝ) :
    affine (fromBlocks U₁ 0 0 U₂ *ᵥ a) ((fromBlocks U₁ 0 0 U₂ *ᵥ a) ⬝ᵥ shift) ∈ E ↔
      ∀ j : β, a (Sum.inr j) = 0 := by
  let v := fromBlocks U₁ 0 0 U₂ *ᵥ a
  have hc : MvPolynomial.C (v ⬝ᵥ shift) ∈ E := by
    simpa [Algebra.smul_def, MvPolynomial.algebraMap_eq] using E.smul_mem (v ⬝ᵥ shift) hone
  have hright (j : β) : v (Sum.inr j) = (U₂ *ᵥ (a ∘ Sum.inr)) j := by
    simp [v, fromBlocks_mulVec]
  change affine v (v ⬝ᵥ shift) ∈ E ↔ _
  constructor
  · intro h
    have hv : affine v 0 ∈ E := by
      simpa only [affine, map_zero, add_zero, add_sub_cancel_right] using E.sub_mem h hc
    have hz : U₂ *ᵥ (a ∘ Sum.inr) = 0 := funext fun j => (hright j).symm.trans (hlinear _ hv j)
    have he := congrArg (fun w => U₂ᵀ *ᵥ w) hz
    rw [mulVec_mulVec, h₂, one_mulVec, mulVec_zero] at he
    exact fun j => congrFun he j
  · intro ha
    have hv (j : β) : v (Sum.inr j) = 0 := by
      have hz : a ∘ Sum.inr = 0 := funext ha
      rw [hright, hz, mulVec_zero]
      rfl
    unfold affine
    rw [Fintype.sum_sum_type]
    simp only [hv, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine E.add_mem (E.sum_mem fun i _ => ?_) hc
    simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq] using E.smul_mem (v (Sum.inl i)) (hX i)

end Blocks

private theorem projection_form_eq_sum_ring {R : Type*} [CommRing R]
    (P U : Matrix ι ι R) (d y : ι → R)
    (hU : U * Uᵀ = 1) (hd : Uᵀ * P * U = diagonal d) :
    y ⬝ᵥ (P *ᵥ y) = ∑ i, d i * ((Uᵀ *ᵥ y) i) ^ 2 := by
  let z := Uᵀ *ᵥ y
  have hy : U *ᵥ z = y := by rw [show z = Uᵀ *ᵥ y from rfl, mulVec_mulVec, hU, one_mulVec]
  change _ = ∑ i, d i * (z i) ^ 2
  calc
    _ = z ⬝ᵥ (diagonal d *ᵥ z) := by
      calc
        _ = (U *ᵥ z) ⬝ᵥ (P *ᵥ (U *ᵥ z)) := by rw [hy]
        _ = _ := by
          rw [dotProduct_comm, ← dotProduct_transpose_mulVec, dotProduct_comm,
            mulVec_mulVec, mulVec_mulVec, hd, dotProduct_comm]
    _ = _ := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_diagonal]
      ring

/-- With orthogonal coordinates, the diagonal form has one square per nonzero
diagonal entry of the projection. -/
theorem projection_form_eq_sum (P U : Matrix ι ι ℝ) (d y : ι → ℝ)
    (hU : U * Uᵀ = 1) (hd : Uᵀ * P * U = diagonal d)
    (h01 : ∀ i, d i = 0 ∨ d i = 1) :
    y ⬝ᵥ (P *ᵥ y) = ∑ i, if d i = 1 then ((Uᵀ *ᵥ y) i) ^ 2 else 0 := by
  rw [projection_form_eq_sum_ring P U d y hU hd]
  exact Finset.sum_congr rfl fun i _ => by
    rcases h01 i with hi | hi <;> simp [hi]

/-- The sum of squares identity holds in the polynomial ring before evaluation. -/
theorem projection_quadratic_eq_sum (P U : Matrix ι ι ℝ) (d shift : ι → ℝ)
    (hU : U * Uᵀ = 1) (hd : Uᵀ * P * U = diagonal d)
    (h01 : ∀ i, d i = 0 ∨ d i = 1) :
    quadratic shift P = ∑ i, if d i = 1 then
      (((Uᵀ).map MvPolynomial.C *ᵥ coordinates shift) i) ^ 2 else 0 := by
  classical
  let C : ℝ →+* MvPolynomial ι ℝ := MvPolynomial.C
  let y := coordinates shift
  have hU' : U.map C * (U.map C)ᵀ = 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, hU, Matrix.map_one] <;> simp
  have hd' : (U.map C)ᵀ * P.map C * U.map C = diagonal (fun i => C (d i)) := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hd, Matrix.diagonal_map]
    simp
  rw [quadratic_eq_dotProduct]
  change y ⬝ᵥ (P.map C *ᵥ y) = ∑ i, if d i = 1 then
    (((Uᵀ).map C *ᵥ y) i) ^ 2 else 0
  rw [projection_form_eq_sum_ring (P.map C) (U.map C) (fun i => C (d i)) y hU' hd']
  exact Finset.sum_congr rfl fun i _ => by
    rcases h01 i with h | h <;> simp [h, Matrix.transpose_map]

omit [DecidableEq ι] in
/-- Equal images give equal ranks, in particular for a matrix and the
orthogonal projection onto its image. -/
theorem rank_eq_of_mulVec_range_eq (A P : Matrix ι ι ℝ)
    (h : Set.range A.mulVec = Set.range P.mulVec) : A.rank = P.rank := by
  have hr : LinearMap.range A.mulVecLin = LinearMap.range P.mulVecLin := by
    apply SetLike.coe_injective
    exact h
  rw [Matrix.rank, Matrix.rank, hr]

/-- The rank is the number of nonzero diagonal coefficients in orthogonal coordinates. -/
theorem projection_rank_eq_card (P U : Matrix ι ι ℝ) (d : ι → ℝ)
    [DecidableEq ℝ]
    (hU : U * Uᵀ = 1) (hd : Uᵀ * P * U = diagonal d) :
    P.rank = Fintype.card {i // d i ≠ 0} := by
  rw [← Matrix.rank_diagonal, ← hd]
  exact (MitterLean.OrthogonalNormalization.rank_transpose_mul_mul U P hU).symm

/-- Permute a binary diagonal so that its ones come first. -/
private theorem exists_ones_first {m k : ℕ} (d : Fin m → ℝ) (h01 : ∀ i, d i = 0 ∨ d i = 1)
    (hk : Fintype.card {i // d i ≠ 0} = k) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, d (e i) = if i.val < k then 1 else 0 := by
  classical
  let p : Fin m → Prop := fun i => d i ≠ 0
  have hk' : Fintype.card {i // p i} = k := hk
  have hc : Fintype.card {i // ¬p i} = m - k := by
    rw [Fintype.card_subtype_compl, hk', Fintype.card_fin]
  have hle : k ≤ m := by
    simpa only [hk', Fintype.card_fin] using Fintype.card_subtype_le p
  let s := (Equiv.sumCompl p).symm.trans
    (Equiv.sumCongr (Fintype.equivFinOfCardEq hk') (Fintype.equivFinOfCardEq hc))
  let f : Fin k ⊕ Fin (m - k) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hle))
  let e := f.symm.trans s.symm
  refine ⟨e, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := f.surjective i
  have he : e (f j) = s.symm j := by simp [e]
  rw [he]
  cases j with
  | inl j =>
    let a := (Fintype.equivFinOfCardEq hk').symm j
    have hda : d a.val = 1 := (h01 a.val).resolve_left a.property
    change d a.val = if (f (Sum.inl j)).val < k then 1 else 0
    simpa [f, finSumFinEquiv_apply_left, j.isLt] using hda
  | inr j =>
    let a := (Fintype.equivFinOfCardEq hc).symm j
    have hda : d a.val = 0 := not_not.mp a.property
    change d a.val = if (f (Sum.inr j)).val < k then 1 else 0
    simpa [f, finSumFinEquiv_apply_right] using hda

private theorem submatrix_columns_orthogonal {m : ℕ}
    (U P : Matrix (Fin m) (Fin m) ℝ) (e : Equiv.Perm (Fin m)) (d : Fin m → ℝ)
    (hL : Uᵀ * U = 1) (hR : U * Uᵀ = 1) (hd : Uᵀ * P * U = diagonal d) :
    let V := U.submatrix (Equiv.refl _) e
    Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧ Vᵀ * P * V = diagonal (d ∘ e) := by
  dsimp only
  rw [transpose_submatrix]
  refine ⟨?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, hL, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, hR, submatrix_one_equiv]
  · have h : Uᵀ.submatrix e (Equiv.refl _) * P =
        (Uᵀ * P).submatrix e (Equiv.refl _) :=
      submatrix_mul_equiv Uᵀ P e (Equiv.refl _) (Equiv.refl _)
    rw [h, submatrix_mul_equiv, hd, submatrix_diagonal_equiv]

private theorem projection_diagonal_ordered {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (hs : P.IsSymm) (hp : P * P = P) (right : Bool) :
    ∃ U : Matrix (Fin m) (Fin m) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * P * U = diagonal (fun i : Fin m =>
        if (if right then m - P.rank ≤ i.val else i.val < P.rank) then 1 else 0) := by
  classical
  obtain ⟨U, d, hL, hR, hd, h01⟩ := projection_diagonal P hs hp
  obtain ⟨e, he⟩ := exists_ones_first d h01 (projection_rank_eq_card P U d hR hd).symm
  let f : Equiv.Perm (Fin m) := if right then Fin.revPerm.trans e else e
  obtain ⟨hl, hr, hf⟩ := submatrix_columns_orthogonal U P f d hL hR hd
  refine ⟨U.submatrix (Equiv.refl _) f, hl, hr, hf.trans ?_⟩
  congr 1
  funext i
  cases right
  · exact he i
  · change d (e i.rev) = if m - P.rank ≤ i.val then 1 else 0
    rw [he]
    have hp' : P.rank ≤ m := by
      rw [projection_rank_eq_card P U d hR hd]
      simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun j => d j ≠ 0)
    have hi := i.isLt
    change (if m - (i.val + 1) < P.rank then (1 : ℝ) else 0) = _
    by_cases h : m - P.rank ≤ i.val
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

open MitterLean.PolyWeyl MitterLean.PolyWeyl.WeylAlgebra in
/-- The canonical projection form, written in ordered block coordinates, belongs to E
as a multiplication operator on polynomials in the original coordinates. -/
theorem exists_ordered_projection_mem_of_lie {r s : ℕ}
    {E : LieSubalgebra ℝ (WeylAlgebra (Fin r ⊕ Fin s) ℝ)}
    {f : (Fin r ⊕ Fin s) → MvPolynomial (Fin r ⊕ Fin s) ℝ}
    {η : MvPolynomial (Fin r ⊕ Fin s) ℝ}
    (hL : L₀ f η ∈ E) (hone : (1 : WeylAlgebra (Fin r ⊕ Fin s) ℝ) ∈ E)
    (A₁ : Matrix (Fin r) (Fin r) ℝ) (A₂ : Matrix (Fin s) (Fin s) ℝ)
    (hA : (fromBlocks A₁ 0 0 A₂).IsSymm) (b : Fin r ⊕ Fin s → ℝ) (c : ℝ)
    (hφ : M (affineQuadratic (fromBlocks A₁ 0 0 A₂) b c) ∈ E) :
    ∃ (P : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℝ)
      (U₁ : Matrix (Fin r) (Fin r) ℝ) (U₂ : Matrix (Fin s) (Fin s) ℝ),
      let A := fromBlocks A₁ 0 0 A₂
      let c₀ := canonicalCenter A hA b
      let U := fromBlocks U₁ 0 0 U₂
      let z := Uᵀ.map MvPolynomial.C *ᵥ coordinates c₀
      let p₀ := (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < A₁.rank),
          (z (Sum.inl i)) ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin s => s - A₂.rank ≤ j.val), (z (Sum.inr j)) ^ 2
      P.IsSymm ∧ P * P = P ∧ Set.range P.mulVec = Set.range A.mulVec ∧
        Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ quadratic c₀ P = p₀ ∧ M p₀ ∈ E := by
  classical
  let A := fromBlocks A₁ 0 0 A₂
  let c₀ := canonicalCenter A hA b
  obtain ⟨p, hs, hi, hRange, hm⟩ := exists_projection_quadratic_mem_of_affine_aeval
    A hA b c₀ c (canonicalCenter_spec A hA b).2.1 (multiplicationSubmodule E)
    (by change M (1 : MvPolynomial (Fin r ⊕ Fin s) ℝ) ∈ E; rwa [M_one])
    hφ (fun _ hu _ hv => gradientPair_mem_multiplicationSubmodule hL hu hv)
  let P₁ := aeval (A₁ ^ 2) p
  let P₂ := aeval (A₂ ^ 2) p
  let P := fromBlocks P₁ 0 0 P₂
  have hP : aeval (A ^ 2) p = P := by
    simp [A, P, P₁, P₂, fromBlocks_diagonal_pow, aeval_fromBlocks]
  change (aeval (A ^ 2) p).IsSymm at hs
  change aeval (A ^ 2) p * aeval (A ^ 2) p = aeval (A ^ 2) p at hi
  change Set.range (aeval (A ^ 2) p).mulVec = Set.range A.mulVec at hRange
  change M (quadratic c₀ (aeval (A ^ 2) p)) ∈ E at hm
  rw [hP] at hs hi hRange hm
  have hs' : P₁.IsSymm ∧ P₂.IsSymm := by
    have ht : Pᵀ = P := hs
    simpa [IsSymm, P, fromBlocks_transpose, fromBlocks_inj] using ht
  have hi' : P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ := by
    simpa [P, fromBlocks_multiply, fromBlocks_inj] using hi
  obtain ⟨hRange₁, hRange₂⟩ := range_fromBlocks_eq P₁ A₁ P₂ A₂ hRange
  obtain ⟨U₁, hL₁, hR₁, hd₁⟩ := projection_diagonal_ordered P₁ hs'.1 hi'.1 false
  obtain ⟨U₂, hL₂, hR₂, hd₂⟩ := projection_diagonal_ordered P₂ hs'.2 hi'.2 true
  rw [rank_eq_of_mulVec_range_eq _ _ hRange₁] at hd₁
  rw [rank_eq_of_mulVec_range_eq _ _ hRange₂] at hd₂
  let U := fromBlocks U₁ 0 0 U₂
  let d₁ : Fin r → ℝ := fun i => if i.val < A₁.rank then 1 else 0
  let d₂ : Fin s → ℝ := fun j => if s - A₂.rank ≤ j.val then 1 else 0
  have hl : Uᵀ * U = 1 := by
    simp [U, fromBlocks_transpose, fromBlocks_multiply, hL₁, hL₂, fromBlocks_one]
  have hr : U * Uᵀ = 1 := by
    simp [U, fromBlocks_transpose, fromBlocks_multiply, hR₁, hR₂, fromBlocks_one]
  have hd : Uᵀ * P * U = diagonal (Sum.elim d₁ d₂) := by
    change U₁ᵀ * P₁ * U₁ = diagonal d₁ at hd₁
    change U₂ᵀ * P₂ * U₂ = diagonal d₂ at hd₂
    simp [P, U, fromBlocks_transpose, fromBlocks_multiply, hd₁, hd₂, fromBlocks_diagonal]
  have h01 : ∀ i, Sum.elim d₁ d₂ i = 0 ∨ Sum.elim d₁ d₂ i = 1 := by
    rintro (i | j)
    · by_cases h : i.val < A₁.rank <;> simp [d₁, h]
    · by_cases h : s - A₂.rank ≤ j.val <;> simp only [Sum.elim_inr, d₂, h, ite_true,
        ite_false, true_or, or_true]
  refine ⟨P, U₁, U₂, hs, hi, hRange, hl, hr, ?_⟩
  have he := projection_quadratic_eq_sum P U (Sum.elim d₁ d₂) c₀ hr hd h01
  rw [Fintype.sum_sum_type] at he
  have hone_iff (p : Prop) [Decidable p] : ((if p then 1 else 0 : ℝ) = 1) ↔ p := by
    by_cases h : p <;> simp [h]
  simp only [Sum.elim_inl, Sum.elim_inr, d₁, d₂, hone_iff] at he
  rw [← Finset.sum_filter, ← Finset.sum_filter] at he
  exact ⟨he, he ▸ hm⟩

theorem covariance_one_of_orthogonal (U g : Matrix ι ι ℝ)
    (hU : Uᵀ * U = 1) (hg : g * gᵀ = 1) :
    (Uᵀ * g) * (Uᵀ * g)ᵀ = 1 := by
  rw [transpose_mul, transpose_transpose, ← mul_assoc, mul_assoc Uᵀ, hg, mul_one, hU]

end MitterLean.CanonicalProjection
