module

public import MitterLean.System
public import MitterLean.Normalization.AlignedBasis

@[expose] public section

/-!
# Aligning the space of linear multipliers

Transport the generator, the linear multiplier space and the estimation
algebra under orthogonal affine substitutions. An initial rotation makes
the first `n - 1` coordinates visible. The potential is transported as a
scalar, including when it was obtained from smooth data by a gauge.
-/

open scoped BigOperators Matrix

namespace MitterLean.CorankOnePolynomial

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra OrthogonalNormalization

noncomputable section

variable {n : ℕ}

namespace PolynomialSystem

/-- The unit-diffusion polynomial system in the coordinates `x = U z + t`. -/
def affineTransform (s : PolynomialSystem n) (U : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) : PolynomialSystem n where
  observationCount := s.observationCount
  drift := affineDrift U t s.drift
  observation j := affineSubst U t (s.observation j)

/-- Recomputing the potential from the transformed coefficients gives its substitution. -/
theorem eta_affineTransform (s : PolynomialSystem n) (U : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) (h : U * Uᵀ = 1) :
    (s.affineTransform U t).eta = affineSubst U t s.eta := by
  classical
  have contract (B : Fin n → Fin n → Poly n) :
      (∑ i, ∑ j, ∑ k, (U j i * U k i) • B j k) = ∑ j, B j j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    change (∑ k, (U * Uᵀ) j k • B j k) = _
    simp [h, Matrix.one_apply]
  have hdiv :
      (∑ i, pderiv i (affineDrift U t s.drift i)) =
        ∑ j, affineSubst U t (pderiv j (s.drift j)) := by
    simp only [affineDrift, map_sum, Derivation.map_smul, pderiv_affineSubst,
      Finset.smul_sum, smul_smul]
    exact contract (fun j k => affineSubst U t (pderiv k (s.drift j)))
  have hsq :
      (∑ i, affineDrift U t s.drift i ^ 2) =
        ∑ j, (affineSubst U t (s.drift j)) ^ 2 := by
    simp only [affineDrift, pow_two]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact contract (fun j k => affineSubst U t (s.drift j) * affineSubst U t (s.drift k))
  simp only [eta, affineTransform, Finset.sum_add_distrib, map_add, map_sum, map_pow, hdiv, hsq]
  rfl

end PolynomialSystem

namespace OperatorSystem

/-- Transport both the potential and its degree constraint. -/
def affineTransform (s : OperatorSystem n) (U : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) (h : U * Uᵀ = 1) : OperatorSystem n where
  toPolynomialSystem := s.toPolynomialSystem.affineTransform U t
  eta := affineSubst U t s.eta
  source := by
    rcases s.source with hs | hs
    · exact Or.inl (by rw [PolynomialSystem.eta_affineTransform _ U t h, hs])
    · right
      have he := hs.substitution U Uᵀ h t
      simp only [map_sub, map_sum, map_pow] at he ⊢
      exact he

theorem eta_affineTransform (s : OperatorSystem n) (U : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) (h : U * Uᵀ = 1) :
    (s.affineTransform U t h).eta = affineSubst U t s.eta := rfl

local notation "EndP" => Module.End ℝ (Poly n)
local instance : LieRing EndP := LieRing.ofAssociativeRing
local instance : LieAlgebra ℝ EndP := LieAlgebra.ofAssociativeAlgebra

def inclusion (n : ℕ) :
    WeylAlgebra (Fin n) ℝ →ₗ⁅ℝ⁆ Module.End ℝ (Poly n) :=
  (WeylAlgebra (Fin n) ℝ).val.toLieHom

theorem generator_affineTransform (s : OperatorSystem n) (U : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) (h : U * Uᵀ = 1) :
    affineConj U Uᵀ t h (s.generator : EndP) =
      ((s.affineTransform U t h).generator : EndP) := by
  simp only [generator, affineConj_L₀, eta_affineTransform _ _ _ h]
  rfl

theorem map_algebra_affineTransform (s : OperatorSystem n)
    (U : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (h : U * Uᵀ = 1) :
    (s.algebra.map (inclusion n)).map (affineConj U Uᵀ t h).toLieEquiv.toLieHom =
      (s.affineTransform U t h).algebra.map (inclusion n) := by
  have hobs : Set.range (s.affineTransform U t h).observation =
      affineSubst U t '' Set.range s.observation := by
    rw [← Set.range_comp]
    rfl
  simp only [inclusion, algebra, ← estimationAlgebraEnd_eq_map, hobs,
    eta_affineTransform _ _ _ h]
  exact affineConj_estimationAlgebraEnd U t h s.drift s.eta (Set.range s.observation)

/-- Orthogonal affine changes preserve and reflect multiplier membership. -/
theorem multiplier_mem_affineTransform (s : OperatorSystem n)
    (U : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (h : U * Uᵀ = 1) (q : Poly n) :
    M q ∈ s.algebra ↔ M (affineSubst U t q) ∈ (s.affineTransform U t h).algebra := by
  have mem_inclusion (u : OperatorSystem n) (p : Poly n) :
      M p ∈ u.algebra ↔ inclusion n (M p) ∈ u.algebra.map (inclusion n) := by
    constructor
    · exact fun hm => ⟨M p, hm, rfl⟩
    · rintro ⟨a, ha, he⟩
      exact (Subtype.ext he : a = M p) ▸ ha
  rw [mem_inclusion, mem_inclusion, ← map_algebra_affineTransform s U t h]
  change _ ↔ (M (affineSubst U t q) : EndP) ∈ _
  rw [← affineConj_M U Uᵀ t h]
  constructor
  · exact fun hm => ⟨inclusion n (M q), hm, rfl⟩
  · rintro ⟨a, ha, he⟩
    exact ((affineConj U Uᵀ t h).injective he : a = inclusion n (M q)) ▸ ha

/-- The polynomial estimation algebras are linearly isomorphic after an affine change. -/
def algebraAffineEquiv (s : OperatorSystem n) (U : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) (h : U * Uᵀ = 1) :
    s.algebra ≃ₗ[ℝ] (s.affineTransform U t h).algebra := by
  let incl := (inclusion n).toLinearMap
  have hincl : Function.Injective incl := Subtype.val_injective
  let conj := (affineConj U Uᵀ t h).toLinearEquiv
  let e₁ := Submodule.equivMapOfInjective incl hincl s.algebra.toSubmodule
  let e₂ := Submodule.equivMapOfInjective incl hincl (s.affineTransform U t h).algebra.toSubmodule
  let e₃ := Submodule.equivMapOfInjective conj.toLinearMap conj.injective
    (s.algebra.toSubmodule.map incl)
  have he : (s.algebra.toSubmodule.map incl).map conj.toLinearMap =
      (s.affineTransform U t h).algebra.toSubmodule.map incl :=
    congrArg LieSubalgebra.toSubmodule (map_algebra_affineTransform s U t h)
  exact e₁.trans (e₃.trans ((LinearEquiv.ofEq _ _ he).trans e₂.symm))

theorem finiteDimensional_affineTransform {s : OperatorSystem n} (hs : s.FiniteDimensional)
    (U : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (h : U * Uᵀ = 1) :
    (s.affineTransform U t h).FiniteDimensional := by
  let _ : Module.Finite ℝ s.algebra := hs
  let e := s.algebraAffineEquiv U t h
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

end OperatorSystem

theorem affineSubst_zero_homogeneous (U : Matrix (Fin n) (Fin n) ℝ) {p : Poly n}
    (hp : p ∈ homogeneousSubmodule (Fin n) ℝ 1) :
    affineSubst U 0 p ∈ homogeneousSubmodule (Fin n) ℝ 1 := by
  rw [homogeneousSubmodule_one_eq_span_X] at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨i, rfl⟩
    rw [affineSubst, aeval_X]
    change affine (U i) 0 ∈ homogeneousSubmodule (Fin n) ℝ 1
    simp only [affine, map_zero, add_zero]
    exact Submodule.sum_mem (homogeneousSubmodule (Fin n) ℝ 1) fun j _ =>
      (isHomogeneous_X ℝ j).C_mul (U i j)
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

theorem OperatorSystem.linearSpace_affineTransform_zero (s : OperatorSystem n)
    (U : Matrix (Fin n) (Fin n) ℝ) (h : U * Uᵀ = 1) :
    (s.affineTransform U 0 h).linearSpace =
      s.linearSpace.map (affineSubst U 0).toLinearMap := by
  let e := affineSubstEquiv U Uᵀ (0 : Fin n → ℝ) h
  ext p
  constructor
  · intro hp
    have hp' : p ∈ homogeneousSubmodule (Fin n) ℝ 1 ∧
        M p ∈ (s.affineTransform U 0 h).algebra := hp
    have he : affineSubst U 0 (e.symm p) = p := e.apply_symm_apply p
    refine ⟨e.symm p, ⟨?_, (s.multiplier_mem_affineTransform U 0 h _).mpr ?_⟩, he⟩
    · change affineSubst Uᵀ (-(Uᵀ *ᵥ (0 : Fin n → ℝ))) p ∈
        homogeneousSubmodule (Fin n) ℝ 1
      simpa only [Matrix.mulVec_zero, neg_zero] using affineSubst_zero_homogeneous Uᵀ hp'.1
    · exact he.symm ▸ hp'.2
  · rintro ⟨q, hq, rfl⟩
    exact ⟨affineSubst_zero_homogeneous U hq.1,
      (s.multiplier_mem_affineTransform U 0 h q).mp hq.2⟩

abbrev Coefficients (n : ℕ) := EuclideanSpace ℝ (Fin n)

def linearPolynomial : Coefficients n →ₗ[ℝ] Poly n :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.constr ℝ X

theorem linearPolynomial_apply (a : Coefficients n) :
    linearPolynomial a = affine (fun i => a i) 0 := by
  rw [linearPolynomial, Module.Basis.constr_apply_fintype]
  simp [affine, smul_eq_C_mul, EuclideanSpace.basisFun]

theorem linearPolynomial_injective :
    Function.Injective (linearPolynomial (n := n)) := by
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.injective_constr_of_linearIndependent
  exact linearIndependent_X _ _

theorem linearPolynomial_range :
    (linearPolynomial (n := n)).range = homogeneousSubmodule (Fin n) ℝ 1 := by
  rw [homogeneousSubmodule_one_eq_span_X, linearPolynomial, Module.Basis.constr_range]

open scoped RealInnerProductSpace

/-- A linear subspace of coefficient vectors can be aligned with the first coordinates. -/
theorem exists_orthogonal_alignment (K : Submodule ℝ (Coefficients n))
    (hK : Module.finrank ℝ K = n - 1) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 ∧
      (K.map linearPolynomial).map (affineSubst U 0).toLinearMap =
        Submodule.span ℝ (X '' {i : Fin n | i.val < n - 1}) := by
  classical
  let visible : Set (Fin n) := {i | i.val < n - 1}
  let e : visible ≃ Fin (Module.finrank ℝ K) :=
    (Equiv.ofBijective (fun i : Fin (n - 1) =>
      (⟨Fin.castLE (Nat.sub_le n 1) i, i.isLt⟩ : visible)) (by
        constructor
        · intro i j hij
          exact Fin.ext (congrArg (fun k : visible => k.val.val) hij)
        · intro i
          exact ⟨⟨i.val.val, i.property⟩, Subtype.ext (Fin.ext rfl)⟩)).symm.trans
      (finCongr hK.symm)
  let B := (stdOrthonormalBasis ℝ K).reindex e.symm
  let v (i : Fin n) : Coefficients n := if hi : i ∈ visible then B ⟨i, hi⟩ else 0
  have hv : Orthonormal ℝ (visible.domRestrict v) := by
    have hb := K.subtypeₗᵢ.orthonormal_comp_iff.mpr B.orthonormal
    convert hb using 1
    funext i
    exact dite_eq_left i.property
  obtain ⟨A, hA⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (Coefficients n) = Fintype.card (Fin n))
  let U : Matrix (Fin n) (Fin n) ℝ := fun i j => A j i
  have hUT : Uᵀ * U = 1 := by
    apply Matrix.ext
    intro i j
    change (∑ k, A i k * A j k) = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    simpa only [Matrix.one_apply, PiLp.inner_apply, Real.inner_apply, mul_comm] using
      (orthonormal_iff_ite.mp A.orthonormal) i j
  have hcolumn (i : visible) : A i = B i := by
    rw [hA i i.property]
    exact dite_eq_left i.property
  have hX (i : visible) : affineSubst U 0 (linearPolynomial (B i : Coefficients n)) = X i.val := by
    rw [linearPolynomial_apply, ← hcolumn, affineSubst_affine]
    have hvec : Uᵀ *ᵥ (fun j => A i j) = fun j => if j = i.val then 1 else 0 := by
      funext j
      exact (congrFun (congrFun hUT j) i).trans Matrix.one_apply
    rw [hvec]
    simp [affine, apply_ite]
  refine ⟨U, mul_eq_one_comm.mp hUT, ?_⟩
  have hspan : K = Submodule.span ℝ (Set.range fun i : visible => (B i : Coefficients n)) := by
    change K = Submodule.span ℝ (Set.range (K.subtype ∘ B.toBasis))
    rw [Set.range_comp, ← Submodule.map_span, B.toBasis.span_eq]
    rw [← LinearMap.range_eq_map, Submodule.range_subtype]
  rw [hspan, Submodule.map_span, Submodule.map_span, ← Set.range_comp', ← Set.range_comp']
  change Submodule.span ℝ (Set.range fun i : visible =>
    affineSubst U 0 (linearPolynomial (B i : Coefficients n))) = _
  simp_rw [hX]
  congr 1
  rw [Set.range_comp' X (Subtype.val : visible → Fin n), Subtype.range_coe]

/-- The initial orthogonal alignment in (P)(1) for polynomial systems. -/
theorem alignLinearSpace (_hn : 2 ≤ n) : AlignLinearSpace n := by
  intro s hs
  rintro ⟨p, hp, hd⟩
  let K := s.linearSpace.comap linearPolynomial
  have hmap : K.map linearPolynomial = s.linearSpace := by
    change Submodule.map linearPolynomial (s.linearSpace.comap linearPolynomial) = _
    rw [Submodule.map_comap_eq, linearPolynomial_range]
    exact inf_eq_right.mpr (show s.linearSpace ≤ _ from inf_le_left)
  have hK : Module.finrank ℝ K = n - 1 := by
    rw [(Submodule.equivMapOfInjective _ linearPolynomial_injective K).finrank_eq, hmap]
    exact hs.2
  obtain ⟨U, hU, hspan⟩ := exists_orthogonal_alignment K hK
  let t := s.affineTransform U 0 hU
  have hlinear := s.linearSpace_affineTransform_zero U hU
  have hrank : t.linearRank = s.linearRank := by
    unfold OperatorSystem.linearRank
    rw [show t.linearSpace = _ from hlinear]
    exact ((affineSubstEquiv U Uᵀ 0 hU).toLinearEquiv.finrank_map_eq _)
  refine ⟨t, ⟨s.finiteDimensional_affineTransform hs.1 U 0 hU, hrank.trans hs.2⟩,
    ?_, affineSubst U 0 p, (s.multiplier_mem_affineTransform U 0 hU p).mp hp, ?_⟩
  · exact hlinear.trans (hmap ▸ hspan)
  · exact (totalDegree_affineSubst U Uᵀ 0 hU p).trans hd

end

end MitterLean.CorankOnePolynomial
