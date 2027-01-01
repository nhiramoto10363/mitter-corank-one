module

public import MitterLean.Normalization.Alignment
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# Transporting an aligned system to canonical coordinates

An affine substitution preserving the visible subspace preserves the
linear and quadratic ranks. Apply it to send the chosen maximal
projection to the canonical sum of coordinate squares in Section 2.
-/

open scoped BigOperators Matrix

namespace MitterLean.CorankOnePolynomial

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra OrthogonalNormalization

noncomputable section

variable {n : ℕ}

private theorem visible_map_le (U : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j : Fin n, i.val < n - 1 → n - 1 ≤ j.val → U i j = 0) :
    (Submodule.span ℝ (X '' {i : Fin n | i.val < n - 1})).map
        (affineSubst U 0).toLinearMap ≤
      Submodule.span ℝ (X '' {i : Fin n | i.val < n - 1}) := by
  rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩
  change affineSubst U 0 (X i) ∈ Submodule.span ℝ (X '' {i : Fin n | i.val < n - 1})
  rw [affineSubst, aeval_X]
  simp only [affine, Pi.zero_apply, map_zero, add_zero]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : j.val < n - 1
  · rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · simp [h i j hi (Nat.le_of_not_gt hj)]

private theorem affineSubst_homogeneous (U : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) {p : Poly n} (hp : p ∈ homogeneousSubmodule (Fin n) ℝ 1) :
    ∃ c : ℝ, affineSubst U t p = affineSubst U 0 p + C c := by
  rw [homogeneousSubmodule_one_eq_span_X] at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨i, rfl⟩
    exact ⟨t i, by simp [affineSubst, affine]⟩
  · exact ⟨0, by simp⟩
  · rintro p q _ _ ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    simp only [map_add, hc, hd]
    ac_rfl
  · rintro a p _ ⟨c, hc⟩
    refine ⟨a * c, ?_⟩
    simp [hc, smul_eq_C_mul, mul_add]

private theorem affineQuadratic_eq_sum (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (c : ℝ) :
    CanonicalProjection.affineQuadratic A b c =
      (C c + ∑ i, C (b i) * X i) + ∑ i, ∑ j, C (A i j) * (X i * X j) := by
  simp [CanonicalProjection.affineQuadratic, CanonicalProjection.quadratic,
    CanonicalProjection.coordinates, Algebra.smul_def]
  ac_rfl

open Matrix in
private theorem affineSubst_affineQuadratic (U A : Matrix (Fin n) (Fin n) ℝ)
    (t b : Fin n → ℝ) (c : ℝ) :
    affineSubst U (-t) (CanonicalProjection.affineQuadratic A b c) =
      CanonicalProjection.affineQuadratic (Uᵀ * A * U)
        (Uᵀ *ᵥ (b - A *ᵥ t - Aᵀ *ᵥ t)) (t ⬝ᵥ (A *ᵥ t) - b ⬝ᵥ t + c) := by
  apply MvPolynomial.funext
  intro z
  have hv (i : Fin n) : eval z (affine (U i) (-t i)) = (U *ᵥ z - t) i := by
    simp [affine, Matrix.mulVec, dotProduct, sub_eq_add_neg]
  have hform (B : Matrix (Fin n) (Fin n) ℝ) (d v : Fin n → ℝ) (a : ℝ) :
      v ⬝ᵥ (B *ᵥ v) + d ⬝ᵥ v + a =
        (a + ∑ i, d i * v i) + ∑ i, ∑ j, B i j * (v i * v j) := by
    have hquad : v ⬝ᵥ (B *ᵥ v) = ∑ i, ∑ j, B i j * (v i * v j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        mul_left_comm (v i) (B i j) (v j)
    rw [hquad]
    unfold dotProduct
    ac_rfl
  have h := quadratic_change U A b t z c
  rw [hform, hform] at h
  simpa only [affineQuadratic_eq_sum, map_add, map_sum, map_mul, affineSubst, aeval_C,
    algebraMap_eq, aeval_X, eval_C, eval_X, Pi.neg_apply, hv] using h

namespace OperatorSystem

/-- With the constant multiplier available, translations disappear from the homogeneous linear space. -/
theorem linearSpace_affineTransform (s : OperatorSystem n)
    (U : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (h : U * Uᵀ = 1)
    (hone : (1 : WeylAlgebra (Fin n) ℝ) ∈ s.algebra) :
    (s.affineTransform U t h).linearSpace = s.linearSpace.map (affineSubst U 0).toLinearMap := by
  have one_trans : (1 : WeylAlgebra (Fin n) ℝ) ∈ (s.affineTransform U t h).algebra := by
    simpa only [map_one, M_one] using (s.multiplier_mem_affineTransform U t h 1).mp
      (by simpa only [M_one] using hone)
  rw [← s.linearSpace_affineTransform_zero U h]
  ext p
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_right
  intro hp
  let e := affineSubstEquiv U Uᵀ (0 : Fin n → ℝ) h
  let q := e.symm p
  have hq : affineSubst U 0 q = p := e.apply_symm_apply p
  have hqh : q ∈ homogeneousSubmodule (Fin n) ℝ 1 := by
    change affineSubst Uᵀ (-(Uᵀ *ᵥ (0 : Fin n → ℝ))) p ∈ _
    simp only [Matrix.mulVec_zero, neg_zero]
    rw [homogeneousSubmodule_one_eq_span_X] at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, rfl⟩
      simp only [affineSubst, aeval_X, affine, Pi.zero_apply, map_zero, add_zero]
      exact Submodule.sum_mem _ fun j _ => (isHomogeneous_X ℝ j).C_mul (Uᵀ i j)
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ a hx
  obtain ⟨c, hc⟩ := affineSubst_homogeneous U t hqh
  rw [hq] at hc
  have hC : M (C c : Poly n) ∈ (s.affineTransform U t h).algebra := by
    rw [M_C]
    simpa only [Algebra.smul_def, mul_one] using
      (s.affineTransform U t h).algebra.smul_mem c one_trans
  have hadd : M (p + C c) ∈ (s.affineTransform U t h).algebra ↔
      M p ∈ (s.affineTransform U t h).algebra := by
    rw [M_add]
    exact ⟨fun hm => by simpa using (s.affineTransform U t h).algebra.sub_mem hm hC,
      fun hm => (s.affineTransform U t h).algebra.add_mem hm hC⟩
  change M p ∈ (s.affineTransform U t h).algebra ↔ M p ∈ (s.affineTransform U 0 h).algebra
  exact hadd.symm.trans ((hc ▸ (s.multiplier_mem_affineTransform U t h q).symm).trans
    (hq ▸ s.multiplier_mem_affineTransform U 0 h q))

theorem normalized_affineTransform {s : OperatorSystem n} (hn : 2 ≤ n)
    (hs : s.Normalized) {U : Matrix (Fin n) (Fin n) ℝ} (hU : PreservesVisible U)
    (t : Fin n → ℝ) : (s.affineTransform U t hU.2.1).Normalized := by
  let i : Fin n := ⟨0, by omega⟩
  have hi : i.val < n - 1 := by dsimp [i]; omega
  have hx : X i ∈ s.linearSpace := by
    rw [hs]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hone := one_mem_of_X_mem s.generator_mem hx.2
  let S : Submodule ℝ (Poly n) := Submodule.span ℝ (X '' {i : Fin n | i.val < n - 1})
  change (s.affineTransform U t hU.2.1).linearSpace = S
  rw [s.linearSpace_affineTransform U t hU.2.1 hone, show s.linearSpace = S from hs]
  apply le_antisymm (visible_map_le U fun i j hi hj => (hU.2.2 i j hi hj).1)
  intro p hp
  let e := affineSubstEquiv U Uᵀ (0 : Fin n → ℝ) hU.2.1
  refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
  have he : e.symm p = affineSubst Uᵀ 0 p := by
    change affineSubst Uᵀ (-(Uᵀ *ᵥ (0 : Fin n → ℝ))) p = _
    simp
  rw [he]
  exact visible_map_le Uᵀ (fun i j hi hj => (hU.2.2 i j hi hj).2) ⟨p, hp, rfl⟩

theorem eligible_affineTransform {s : OperatorSystem n} (hn : 2 ≤ n)
    (he : s.Eligible) (hs : s.Normalized) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : PreservesVisible U) (t : Fin n → ℝ) : (s.affineTransform U t hU.2.1).Eligible := by
  refine ⟨s.finiteDimensional_affineTransform he.1 U t hU.2.1, ?_⟩
  unfold linearRank
  rw [show (s.affineTransform U t hU.2.1).linearSpace = s.linearSpace from
    (normalized_affineTransform hn hs hU t).trans hs.symm]
  exact he.2

private theorem quadraticRank_le_of_transport {s u : OperatorSystem n}
    (U : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (hU : U * Uᵀ = 1)
    (h : ∀ q : Poly n, M q ∈ s.algebra → M (affineSubst U (-t) q) ∈ u.algebra) :
    s.quadraticRank ≤ u.quadraticRank := by
  obtain ⟨c, b, A, hs, hr, hp⟩ := s.exists_maximal_quadratic
  have hm := h _ hp
  rw [affineSubst_affineQuadratic] at hm
  rw [← hr, quadraticRank]
  apply le_csSup
  · refine ⟨n, ?_⟩
    rintro _ ⟨_, _, B, _, rfl, _⟩
    simpa using B.rank_le_card_width
  · refine ⟨t ⬝ᵥ (A *ᵥ t) - b ⬝ᵥ t + c, Uᵀ *ᵥ (b - A *ᵥ t - Aᵀ *ᵥ t),
      Uᵀ * A * U, ?_, rank_transpose_mul_mul U A hU, ?_⟩
    · unfold Matrix.IsSymm at hs ⊢
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hs, mul_assoc]
    · simpa only [affineQuadratic_eq_sum] using hm

theorem quadraticRank_affineTransform (s : OperatorSystem n)
    (U : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (hU : U * Uᵀ = 1) :
    (s.affineTransform U (-t) hU).quadraticRank = s.quadraticRank := by
  let e := affineSubstEquiv U Uᵀ (-t) hU
  apply le_antisymm
  · apply quadraticRank_le_of_transport Uᵀ (Uᵀ *ᵥ (-t))
      (by simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hU)
    intro q hq
    apply (s.multiplier_mem_affineTransform U (-t) hU _).mpr
    exact (e.apply_symm_apply q).symm ▸ hq
  · exact quadraticRank_le_of_transport U t hU
      (fun q => (s.multiplier_mem_affineTransform U (-t) hU q).mp)

end OperatorSystem

/-- Transport preserves both ranks and the normalized linear space. -/
theorem transportAlignedSystem (hn : 2 ≤ n) : TransportAlignedSystem n := by
  intro s U shift he hs hU
  exact ⟨s.affineTransform U (-shift) hU.2.1,
    OperatorSystem.eligible_affineTransform hn he hs hU _,
    OperatorSystem.normalized_affineTransform hn hs hU _,
    s.quadraticRank_affineTransform U shift hU.2.1,
    s.multiplier_mem_affineTransform U (-shift) hU.2.1⟩

end
end MitterLean.CorankOnePolynomial
