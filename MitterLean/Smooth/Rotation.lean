module

public import MitterLean.Smooth.Conjugation

@[expose] public section

/-!
# Orthogonal alignment on smooth functions

The pullback by an orthogonal matrix preserves the unit diffusion and
transports the space of linear multipliers by polynomial substitution.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth OrthogonalNormalization
open scoped Matrix

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)

def rotate : Fn n →ₐ[ℝ] Fn n where
  toFun g := Smooth.mk _ (g.contDiff.comp U.mulVecLin.toContinuousLinearMap.contDiff)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem rotate_apply (g : Fn n) (x : Fin n → ℝ) : rotate U g x = g (U *ᵥ x) := rfl

theorem rotate_ev (p : Poly n) :
    rotate U (ev p) = ev (affineSubst U 0 p) := by
  have hh : (rotate U).comp ev = ev.comp (affineSubst U 0) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev_X, affineSubst, MvPolynomial.aeval_X]
    apply Smooth.ext
    intro x
    rw [rotate_apply, ev_apply]
    change (U *ᵥ x) i = _
    simp [Matrix.mulVec, dotProduct, affine]
  exact DFunLike.congr_fun hh p

theorem pdDer_rotate (g : Fn n) (i : Fin n) :
    pdDer i (rotate U g) = ∑ j, U j i • rotate U (pdDer j g) := by
  apply Smooth.ext
  intro x
  let A := U.mulVecLin.toContinuousLinearMap
  change fderiv ℝ ((g : (Fin n → ℝ) → ℝ) ∘ A) x (Pi.single i 1) = _
  rw [fderiv_comp x (g.differentiableAt _) A.differentiableAt, A.fderiv]
  change fderiv ℝ (g : (Fin n → ℝ) → ℝ) (U *ᵥ x) (U *ᵥ Pi.single i 1) = _
  rw [Matrix.mulVec_single_one, fderiv_eq_sum, Smooth.sum_apply]
  rfl

theorem rotate_comp (V : Matrix (Fin n) (Fin n) ℝ) (h : V * U = 1) :
    (rotate U).comp (rotate V) = AlgHom.id ℝ (Fn n) := by
  apply AlgHom.ext
  intro g
  apply Smooth.ext
  intro x
  rw [AlgHom.comp_apply, rotate_apply, rotate_apply, Matrix.mulVec_mulVec, h,
    Matrix.one_mulVec, AlgHom.id_apply]

def rotatedDrift (f : Fin n → Fn n) (i : Fin n) : Fn n :=
  ∑ j, U j i • rotate U (f j)

variable (hU : U * Uᵀ = 1)

def rotation : Fn n ≃ₐ[ℝ] Fn n :=
  AlgEquiv.ofAlgHom (rotate U) (rotate Uᵀ) (rotate_comp U Uᵀ (mul_eq_one_comm.mp hU))
    (rotate_comp Uᵀ U hU)

def rotationEnd : EndOp n ≃ₐ[ℝ] EndOp n :=
  (rotation U hU).toLinearEquiv.conjAlgEquiv ℝ

include hU in
private theorem contract {A : Type*} [AddCommGroup A] [Module ℝ A]
    (B : Fin n → Fin n → A) :
    (∑ i, ∑ j, ∑ k, (U j i * U k i) • B j k) = ∑ j, B j j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  change (∑ k, (U * Uᵀ) j k • B j k) = _
  simp [hU, Matrix.one_apply]

include hU in
theorem rotate_eta (f : Fin n → Fn n) (h : Fin m → Fn n) :
    rotate U (smoothEta f h) = smoothEta (rotatedDrift U f) (fun j => rotate U (h j)) := by
  have hdiv : (∑ i, pdDer i (rotatedDrift U f i)) =
      ∑ j, rotate U (pdDer j (f j)) := by
    simp only [rotatedDrift, map_sum, Derivation.map_smul, pdDer_rotate,
      Finset.smul_sum, smul_smul]
    exact contract U hU (fun j k => rotate U (pdDer k (f j)))
  have hsq : (∑ i, rotatedDrift U f i ^ 2) = ∑ j, (rotate U (f j)) ^ 2 := by
    simp only [rotatedDrift, pow_two]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact contract U hU (fun j k => rotate U (f j) * rotate U (f k))
  simp only [smoothEta, Finset.sum_add_distrib, map_add, map_sum, map_pow, hdiv, hsq]

theorem rotation_M (g : Fn n) :
    rotationEnd U hU (M ℝ g) = M ℝ (rotate U g) := by
  apply conj_eq
  intro u
  exact map_mul (rotate U) g u

theorem rotation_D (f : Fin n → Fn n) (i : Fin n) :
    rotationEnd U hU (∑ j, U j i • D pdDer f j) = D pdDer (rotatedDrift U f) i := by
  apply conj_eq
  intro g
  change rotate U ((∑ j, U j i • D pdDer f j) g) =
    pdDer i (rotate U g) - rotatedDrift U f i * rotate U g
  have h (j : Fin n) : D pdDer f j g = pdDer j g - f j * g := rfl
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, h, map_sum, map_smul, map_sub, map_mul,
    smul_sub, Finset.sum_sub_distrib, pdDer_rotate, rotatedDrift, Finset.sum_mul, smul_mul_assoc]

theorem rotation_L (f : Fin n → Fn n) (η : Fn n) :
    rotationEnd U hU (L₀ pdDer f η) = L₀ pdDer (rotatedDrift U f) (rotate U η) := by
  have hsq : (∑ i, (∑ j, U j i • D pdDer f j) ^ 2) = ∑ j, D pdDer f j ^ 2 := by
    simp only [pow_two]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact contract U hU (fun j k => D pdDer f j * D pdDer f k)
  unfold L₀
  rw [← hsq, map_smul, map_sub, map_sum, rotation_M]
  simp only [map_pow, rotation_D]

theorem rotation_algebra (f : Fin n → Fn n) (h : Fin m → Fn n) :
    (smoothEstimationAlgebra f h).map (rotationEnd U hU).toLieEquiv.toLieHom =
      smoothEstimationAlgebra (rotatedDrift U f) (fun j => rotate U (h j)) :=
  generated_map _ (by rw [rotation_L, rotate_eta U hU]) (fun j => rotation_M U hU (h j))

include hU in
theorem rotate_mem (f : Fin n → Fn n) (h : Fin m → Fn n) (g : Fn n) :
    M ℝ g ∈ smoothEstimationAlgebra f h ↔
      M ℝ (rotate U g) ∈ smoothEstimationAlgebra (rotatedDrift U f) (fun j => rotate U (h j)) := by
  rw [← rotation_M U hU, ← mem_conj (rotation_algebra U hU f h)]

include hU in
theorem rotate_linearMultipliers (f : Fin n → Fn n) (h : Fin m → Fn n) :
    linearMultipliers (smoothEstimationAlgebra (rotatedDrift U f) (fun j => rotate U (h j))) =
      (linearMultipliers (smoothEstimationAlgebra f h)).map (affineSubst U 0).toLinearMap := by
  let e := affineSubstEquiv U Uᵀ (0 : Fin n → ℝ) hU
  ext p
  rw [mem_linearMultipliers, Submodule.mem_map]
  constructor
  · rintro ⟨hp,hm⟩
    have he : affineSubst U 0 (e.symm p) = p := e.apply_symm_apply p
    refine ⟨e.symm p, mem_linearMultipliers.mpr ⟨?_, (rotate_mem U hU f h _).mpr ?_⟩, he⟩
    · change affineSubst Uᵀ (-(Uᵀ *ᵥ (0 : Fin n → ℝ))) p ∈
        MvPolynomial.homogeneousSubmodule (Fin n) ℝ 1
      simpa only [Matrix.mulVec_zero, neg_zero] using affineSubst_zero_homogeneous Uᵀ hp
    · rwa [rotate_ev, he]
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨h₁,h₂⟩ := mem_linearMultipliers.mp hq
    exact ⟨affineSubst_zero_homogeneous U h₁, by
      have hm := (rotate_mem U hU f h _).mp h₂
      rw [rotate_ev] at hm
      exact hm⟩

def Aligned (E : LieSubalgebra ℝ (EndOp n)) : Prop :=
  linearMultipliers E =
    Submodule.span ℝ (MvPolynomial.X '' {i : Fin n | i.val < n-1})

theorem exists_aligned {f : Fin n → Fn n} {h : Fin m → Fn n}
    (hr : Module.finrank ℝ (smoothLinearSpace (smoothEstimationAlgebra f h)) = n-1) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ, V * Vᵀ = 1 ∧
      Aligned (smoothEstimationAlgebra (rotatedDrift V f) (fun j => rotate V (h j))) := by
  obtain ⟨V,hV,hspan⟩ := exists_orthogonal_alignment _ hr
  exact ⟨V,hV,(rotate_linearMultipliers V hV f h).trans hspan⟩

theorem Aligned.coord {E : LieSubalgebra ℝ (EndOp n)} (ha : Aligned E)
    {i : Fin n} (hi : i.val < n-1) : M ℝ (X i) ∈ E := by
  have hp : MvPolynomial.X i ∈ linearMultipliers E := by
    rw [ha]
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  simpa only [ev_X] using (mem_linearMultipliers.mp hp).2

theorem Aligned.covariant {f : Fin n → Fn n} {η : Fn n} {E : LieSubalgebra ℝ (EndOp n)}
    (ha : Aligned E) (hL : L₀ pdDer f η ∈ E) {i : Fin n} (hi : i.val < n-1) :
    D pdDer f i ∈ E := by
  rw [← smooth_lemma_2_14_1 f η]
  exact E.lie_mem hL (ha.coord hi)

end

end MitterLean.SmoothModel
