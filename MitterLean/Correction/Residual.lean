module

public import MitterLean.Correction.Normalize
public import MitterLean.Support.ComplementBrackets

@[expose] public section

/-!
# Hessians of bracket residuals

The corrected first-order fields produce scalar residuals in the algebra.
Differentiating twice outside the support gives an identity for the fourth
derivatives of the potential.
-/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra
open scoped BigOperators

noncomputable section

variable {n k : ℕ} {s : OperatorSystem n}
  {G : Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ}
  {d : Fin (n - 1 - k) → ℝ}

set_option maxHeartbeats 800000 in
/-- Corrected coordinate derivatives have the same bracket expansion as
ordinary coordinate derivatives, with the corrections entering the curvature
and the scalar part explicitly. -/
theorem corrected_hessian_residual (q : Fin n → Poly n)
    (hV : ∀ a, D s.drift a + M (q a) ∈ s.algebra)
    (i j : Fin n) (c : Fin n → ℝ)
    (hc : ∀ a, pderiv i (ω s.drift j a + pderiv a (q j)) = C (c a)) :
    M ((∑ a, (ω s.drift j a + pderiv a (q j)) *
        (ω s.drift a i - pderiv a (q i))) +
      (2⁻¹ : ℝ) • (∑ a, pderiv i (pderiv a (ω s.drift j a + pderiv a (q j)))) +
      (2⁻¹ : ℝ) • pderiv i (pderiv j s.eta) - ∑ a, c a • q a) ∈ s.algebra := by
  let F := fun a => ω s.drift j a + pderiv a (q j)
  have hbr := s.algebra.lie_mem (hV i) (s.algebra.lie_mem (s.generator_mem) (hV j))
  change ⁅D s.drift i + M (q i), ⁅L₀ s.drift s.eta, D s.drift j + M (q j)⁆⁆ ∈
    s.algebra at hbr
  have hinner : ⁅L₀ s.drift s.eta, D s.drift j + M (q j)⁆ =
      (∑ a, M (F a) * D s.drift a) +
      (2⁻¹ : ℝ) • M (∑ a, pderiv a (F a)) +
      (2⁻¹ : ℝ) • M (pderiv j s.eta) := by
    rw [lie_add, ComplementBrackets.lie_L₀_D, lemma_2_14_0]
    simp only [F, map_add, M_add, Finset.sum_add_distrib, add_mul, smul_add]
    abel
  rw [hinner] at hbr
  have hmul (p : Poly n) :
      ⁅D s.drift i + M (q i), M p⁆ = M (pderiv i p) := by
    rw [add_lie, lie_D_M, lie_M_M, add_zero]
  have hD (a : Fin n) :
      ⁅D s.drift i + M (q i), D s.drift a⁆ =
        M (ω s.drift a i - pderiv a (q i)) := by
    have hs : ⁅M (q i), D s.drift a⁆ = -M (pderiv a (q i)) := by
      rw [← lie_skew, lie_D_M]
    rw [add_lie, lie_D_D, hs, M_sub, sub_eq_add_neg]
  have hprod (a : Fin n) :
      ⁅D s.drift i + M (q i), M (F a) * D s.drift a⁆ =
        c a • D s.drift a + M (F a * (ω s.drift a i - pderiv a (q i))) := by
    have hright (A B C : Op n) : ⁅A, B * C⁆ = ⁅A, B⁆ * C + B * ⁅A, C⁆ := by
      simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
      abel
    rw [hright, hmul, hD, ← M_mul, hc, M_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  simp only [lie_add, lie_sum, lie_smul, hmul, hprod, Finset.sum_add_distrib] at hbr
  have hsum : (∑ a, c a • (D s.drift a + M (q a))) ∈ s.algebra :=
    Submodule.sum_mem s.algebra.toSubmodule fun a _ => s.algebra.smul_mem _ (hV a)
  have hdiff := s.algebra.sub_mem hbr hsum
  simp only [M_sub, M_add, M_smul, M_sum]
  convert hdiff using 1
  simp only [smul_add, Finset.sum_add_distrib, map_sum, ← M_sum, F]
  abel

/-- The Hessian of each scalar bracket residual vanishes when either
differentiation index is outside the quadratic support. -/
def HessianCompatibility (s : OperatorSystem n) (k : ℕ) (y : Fin n)
    (g : Poly n) : Prop :=
  ∀ (i j u v : Fin n), k ≤ u.val ∨ k ≤ v.val →
    let q := fun a : Fin n => if a = y then g else 0
    let F := fun a b => ω s.drift a b + pderiv b (q a)
    ∃ c : Fin n → ℝ, (∀ a, pderiv i (F j a) = C (c a)) ∧
      pderiv u (pderiv v (-(∑ a, F j a * F i a) +
        (2⁻¹ : ℝ) • pderiv i (pderiv j s.eta) - ∑ a, c a • q a)) = 0

/-- The residual compatibility holds for all coordinate pairs, including
both brackets involving the corrected tail derivative. -/
theorem corrected_hessian_compatibility {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (hn : 3 ≤ n) (he : s.Eligible) (hs : s.Normalized)
    (hk : k ≤ n - 2) (hp : s.Canonical k 0) (hr : s.quadraticRank = k)
    (hQ : D s.drift y + M g ∈ s.algebra) (hg : g.totalDegree ≤ 2)
    : HessianCompatibility s k y g ∧ s.eta.totalDegree ≤ 4 := by
  classical
  let q := fun a : Fin n => if a = y then g else 0
  let F := fun a b => ω s.drift a b + pderiv b (q a)
  have hvis (a : Fin n) (ha : a ≠ y) : a.val < n - 1 := by
    have := a.isLt
    by_contra! hh
    exact ha (Fin.ext (by omega))
  have hV (a : Fin n) : D s.drift a + M (q a) ∈ s.algebra := by
    by_cases ha : a = y
    · subst a
      simpa [q] using hQ
    · simpa [q, ha, M_zero] using D_mem hs (hvis a ha)
  have hconst (j l a : Fin n) : ∃ b : ℝ, pderiv l (F j a) = C b := by
    have hω := omega_affine_of_canonical (by omega) he hs (by omega) (by decide) hp
      (by simpa using hr) j a
    have hq : (q j).totalDegree ≤ 2 := by
      unfold q
      split
      · exact hg
      · simp
    have hF : (F j a).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le hω
        ((totalDegree_pderiv_le_pred a (q j)).trans (Nat.pred_le_pred hq)))
    exact ⟨_, pderiv_eq_C_of_affine hF l⟩
  have hres (i j : Fin n) : ∃ c : Fin n → ℝ,
      (∀ a, pderiv i (F j a) = C (c a)) ∧
      M (-(∑ a, F j a * F i a) + (2⁻¹ : ℝ) • pderiv i (pderiv j s.eta) -
        ∑ a, c a • q a) ∈ s.algebra := by
    choose c hci using hconst j i
    have hm := corrected_hessian_residual q hV i j c hci
    have hdiv (a : Fin n) : pderiv i (pderiv a (F j a)) = 0 := by
      obtain ⟨b, hb⟩ := hconst j a a
      rw [hb, pderiv_C]
    have hsign (a : Fin n) : ω s.drift a i - pderiv a (q i) = -F i a := by
      rw [ω_antisymm s.drift a i]
      simp [F, sub_eq_add_neg, add_comm]
    change M ((∑ a, F j a * (ω s.drift a i - pderiv a (q i))) +
      (2⁻¹ : ℝ) • (∑ a, pderiv i (pderiv a (F j a))) +
      (2⁻¹ : ℝ) • pderiv i (pderiv j s.eta) - ∑ a, c a • q a) ∈ s.algebra at hm
    simp only [hdiv, Finset.sum_const_zero, smul_zero, add_zero, hsign, mul_neg,
      Finset.sum_neg_distrib] at hm
    exact ⟨c, hci, hm⟩
  constructor
  · intro i j u v huv
    obtain ⟨c, hci, hm⟩ := hres i j
    exact ⟨c, hci, multiplier_hessian_off_support hn he hk hp hr hm u v huv⟩
  · apply degree_le_succ_of_partials
    intro j
    apply degree_le_succ_of_partials
    intro i
    obtain ⟨c, _, hm⟩ := hres i j
    have hAffine (l a : Fin n) : (F l a).totalDegree ≤ 1 := by
      apply degree_le_succ_of_partials
      intro b
      obtain ⟨r, hr⟩ := hconst l b a
      simp [hr]
    have hprod : (∑ a, F j a * F i a).totalDegree ≤ 2 := by
      apply totalDegree_finsetSum_le
      intro a _
      exact (totalDegree_mul _ _).trans (add_le_add (hAffine j a) (hAffine i a))
    have hq : (∑ a, c a • q a).totalDegree ≤ 2 := by
      apply totalDegree_finsetSum_le
      intro a _
      apply (totalDegree_smul_le _ _).trans
      by_cases ha : a = y <;> simp [q, ha, hg]
    have hdegree := degree_le_two he.1 hm
    have hrewrite : pderiv i (pderiv j s.eta) = (2 : ℝ) •
        ((-(∑ a, F j a * F i a) + (2⁻¹ : ℝ) • pderiv i (pderiv j s.eta) -
          ∑ a, c a • q a) + (∑ a, F j a * F i a) + ∑ a, c a • q a) := by
      module
    rw [hrewrite]
    exact (totalDegree_smul_le _ _).trans
      ((totalDegree_add _ _).trans (max_le
        ((totalDegree_add _ _).trans (max_le hdegree hprod)) hq))

/-- Removing the constant first-order part of the bracket in a supported
direction gives the quadratic degree bound for that derivative of eta. -/
theorem supported_eta_derivative {y i : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (he : s.Eligible) (hs : s.Normalized) (hk : k ≤ n - 2)
    (hc : supportedCurvatureConstant s k) (hi : i.val < k)
    (hQ : D s.drift y + M g ∈ s.algebra) (hg : g.totalDegree ≤ 2) :
    (pderiv i s.eta).totalDegree ≤ 2 := by
  classical
  let q := fun a : Fin n => if a = y then g else 0
  have hV (a : Fin n) : D s.drift a + M (q a) ∈ s.algebra := by
    by_cases ha : a = y
    · simpa [q, ha] using hQ
    · have ha' : a.val < n - 1 := by
        have := a.isLt
        by_contra! hh
        exact ha (Fin.ext (by omega))
      simpa [q, ha, M_zero] using D_mem (s := s) hs ha'
  have hconst (a : Fin n) := hc i a (Or.inl hi)
  choose c hci using hconst
  have hbr := lie_generator_D_mem (s := s) hs (i := i) (by omega)
  change ⁅L₀ s.drift s.eta, D s.drift i⁆ ∈ s.algebra at hbr
  rw [ComplementBrackets.lie_L₀_D] at hbr
  simp_rw [hci, pderiv_C, Finset.sum_const_zero, M_zero, smul_zero, add_zero,
    M_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hbr
  have hsum : (∑ a, c a • (D s.drift a + M (q a))) ∈ s.algebra :=
    Submodule.sum_mem s.algebra.toSubmodule fun a _ => s.algebra.smul_mem _ (hV a)
  have hm : M ((2⁻¹ : ℝ) • pderiv i s.eta - ∑ a, c a • q a) ∈ s.algebra := by
    convert s.algebra.sub_mem hbr hsum using 1
    simp only [M_sub, M_smul, M_sum, smul_add, Finset.sum_add_distrib]
    abel
  have hq : (∑ a, c a • q a).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro a _
    apply (totalDegree_smul_le _ _).trans
    by_cases ha : a = y <;> simp [q, ha, hg]
  have hdegree := degree_le_two he.1 hm
  have hrewrite : pderiv i s.eta = (2 : ℝ) •
      (((2⁻¹ : ℝ) • pderiv i s.eta - ∑ a, c a • q a) + ∑ a, c a • q a) := by
    module
  rw [hrewrite]
  exact (totalDegree_smul_le _ _).trans ((totalDegree_add _ _).trans (max_le hdegree hq))

/-- The quartic component is independent of each supported coordinate. -/
theorem quartic_derivative_zero {i : Fin n}
    (hi : (pderiv i s.eta).totalDegree ≤ 2) :
    pderiv i (homogeneousComponent 4 s.eta) = 0 := by
  ext m
  rw [coeff_pderiv, coeff_homogeneousComponent]
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hm : (m + Finsupp.single i 1).degree = 4
  · rw [ite_eq_left hm]
    rw [map_add, Finsupp.degree_single] at hm
    have hz : (pderiv i s.eta).coeff m = 0 :=
      coeff_eq_zero_of_totalDegree_lt (by
        change (pderiv i s.eta).totalDegree < m.degree
        omega)
    simpa only [coeff_pderiv] using hz
  · rw [ite_eq_right hm, zero_mul]

theorem homogeneousComponent_pderiv {σ R : Type*} [CommRing R] (i : σ) (d : ℕ) (hd : 1 ≤ d)
    (φ : MvPolynomial σ R) :
    homogeneousComponent (d - 1) (pderiv i φ) = pderiv i (homogeneousComponent d φ) := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_pderiv, coeff_pderiv, coeff_homogeneousComponent]
  have hdeg : Finsupp.degree (m + Finsupp.single i 1) = Finsupp.degree m + 1 := by
    rw [map_add, Finsupp.degree_single]
  rw [hdeg]
  by_cases h : Finsupp.degree m = d - 1
  · have hd1 : d - 1 + 1 = d := by omega
    simp only [h, hd1, ↓reduceIte]
  · have h' : Finsupp.degree m + 1 ≠ d := by omega
    simp only [h', h, ↓reduceIte, zero_mul]

/-- The fourth derivatives of the quartic part are determined by the
corrected curvature slopes and the Hessian of the tail correction. -/
theorem quartic_fourth_derivative {y : Fin n} {g : Poly n}
    (hcompat : HessianCompatibility s k y g)
    (i j u v : Fin n) (huv : k ≤ u.val ∨ k ≤ v.val) :
    let q := fun a : Fin n => if a = y then g else 0
    let F := fun a b => ω s.drift a b + pderiv b (q a)
    pderiv u (pderiv v (pderiv i (pderiv j (homogeneousComponent 4 s.eta)))) =
      C (2 * (∑ a, (pderiv u (pderiv v (F j a * F i a))).coeff 0 +
        ∑ a, (pderiv i (F j a)).coeff 0 * (pderiv u (pderiv v (q a))).coeff 0)) := by
  classical
  dsimp only
  let q := fun a : Fin n => if a = y then g else 0
  let F := fun a b => ω s.drift a b + pderiv b (q a)
  obtain ⟨c, hc, hr⟩ := hcompat i j u v huv
  change (∀ a, pderiv i (F j a) = C (c a)) at hc
  change pderiv u (pderiv v (-(∑ a, F j a * F i a) +
    (2⁻¹ : ℝ) • pderiv i (pderiv j s.eta) - ∑ a, c a • q a)) = 0 at hr
  simp only [map_sub, map_add, map_neg, map_sum, Derivation.map_smul] at hr
  have hrewrite : pderiv u (pderiv v (pderiv i (pderiv j s.eta))) =
      (2 : ℝ) • ((∑ a, pderiv u (pderiv v (F j a * F i a))) +
        ∑ a, c a • pderiv u (pderiv v (q a))) := by
    have hz := congrArg (fun p : Poly n => (2 : ℝ) • p) hr
    calc
      _ = (2 : ℝ) • (-(∑ a, pderiv u (pderiv v (F j a * F i a))) +
          (2⁻¹ : ℝ) • pderiv u (pderiv v (pderiv i (pderiv j s.eta))) -
          ∑ a, c a • pderiv u (pderiv v (q a))) +
          (2 : ℝ) • ((∑ a, pderiv u (pderiv v (F j a * F i a))) +
            ∑ a, c a • pderiv u (pderiv v (q a))) := by module
      _ = _ := by rw [hz, smul_zero, zero_add]
  have hproj := congrArg (homogeneousComponent 0) hrewrite
  simp only [homogeneousComponent_pderiv u 1 (by decide),
    homogeneousComponent_pderiv v 2 (by decide),
    homogeneousComponent_pderiv i 3 (by decide),
    homogeneousComponent_pderiv j 4 (by decide)] at hproj
  rw [hproj, homogeneousComponent_zero]
  congr 1
  change _ = 2 * (∑ a, (pderiv u (pderiv v (F j a * F i a))).coeff 0 +
        ∑ a, (pderiv i (F j a)).coeff 0 * (pderiv u (pderiv v (q a))).coeff 0)
  simp [hc, smul_eq_mul, mul_add]

set_option maxHeartbeats 1000000 in
/-- Fourth derivative in terms of the constant slopes of the corrected
curvature. This form exposes the tensor symmetries without polynomial products. -/
theorem quartic_fourth_derivative_slopes {y : Fin n} {g : Poly n}
    (hcompat : HessianCompatibility s k y g)
    (i j u v : Fin n) (huv : k ≤ u.val ∨ k ≤ v.val) :
    let q := fun a : Fin n => if a = y then g else 0
    let F := fun a b => ω s.drift a b + pderiv b (q a)
    let B := fun l a b => (pderiv l (F a b)).coeff 0
    pderiv u (pderiv v (pderiv i (pderiv j (homogeneousComponent 4 s.eta)))) =
      C (2 * (∑ a, (B v j a * B u i a + B u j a * B v i a) +
        B i j y * (pderiv u (pderiv v g)).coeff 0)) := by
  classical
  dsimp only
  let q := fun a : Fin n => if a = y then g else 0
  let F := fun a b => ω s.drift a b + pderiv b (q a)
  have hconstant (l b a : Fin n) : ∃ c : ℝ, pderiv l (F b a) = C c := by
    obtain ⟨c, hc, _⟩ := hcompat l b u v huv
    exact ⟨c a, hc a⟩
  have hprod (a : Fin n) :
      (pderiv u (pderiv v (F j a * F i a))).coeff 0 =
        (pderiv v (F j a)).coeff 0 * (pderiv u (F i a)).coeff 0 +
        (pderiv u (F j a)).coeff 0 * (pderiv v (F i a)).coeff 0 := by
    obtain ⟨vj, hvj⟩ := hconstant v j a
    obtain ⟨vi, hvi⟩ := hconstant v i a
    obtain ⟨uj, huj⟩ := hconstant u j a
    obtain ⟨ui, hui⟩ := hconstant u i a
    simp only [pderiv_mul, hvj, hvi, map_add, pderiv_C, huj, hui, zero_mul, mul_zero,
      zero_add, add_zero]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C, ite_true]
  have hq : (∑ a, (pderiv i (F j a)).coeff 0 * (pderiv u (pderiv v (q a))).coeff 0) =
      (pderiv i (F j y)).coeff 0 * (pderiv u (pderiv v g)).coeff 0 := by
    rw [Finset.sum_eq_single y]
    · simp [q]
    · intro a _ ha
      simp [q, ha]
    · simp
  have h := quartic_fourth_derivative hcompat i j u v huv
  change _ = C (2 * ((∑ a, (pderiv u (pderiv v (F j a * F i a))).coeff 0) +
    ∑ a, (pderiv i (F j a)).coeff 0 * (pderiv u (pderiv v (q a))).coeff 0)) at h
  rw [hq] at h
  simpa only [hprod] using h

end
end MitterLean.CorankOnePolynomial.OperatorSystem
