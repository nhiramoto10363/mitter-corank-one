module

public import MitterLean.Curvature.Affine
public import MitterLean.Normalization.Alignment
public import MitterLean.Constant.Closure
public import MitterLean.Constant.Growth
public import MitterLean.Energy.Degree

@[expose] public section

/-!
# Constant curvature when the support contains the last coordinate

This case is part of Yu–Jiao–Yau (2024), Theorem 1.1. The degree constraint
follows either from a polynomial sum of squares or from the energy estimate.
Lie closure puts every multiplier in the affine span. The visible support
case is treated in `MitterLean.Constant.Visible`.
-/

open scoped BigOperators

namespace MitterLean.CorankOneConstantCurvature

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra CorankOneEuler CorankOnePolynomial

noncomputable section

set_option maxHeartbeats 400000

/-! ## Weighted sum of squares -/

section Weighted

variable {σ : Type*} {w : σ → ℕ}

/-- A real sum of squares of polynomials vanishes only if every term does. -/
theorem eq_zero_of_sum_sq_eq_zero {κ : Type*} (K : Finset κ) (G : κ → MvPolynomial σ ℝ)
    (h : ∑ k ∈ K, G k ^ 2 = 0) : ∀ k ∈ K, G k = 0 := by
  intro k hk
  apply MvPolynomial.funext
  intro x
  have hx := congrArg (eval x) h
  simp only [map_sum, map_pow, map_zero] at hx
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (eval x (G i)))).mp hx k hk
  simpa using this

/-- **Sum-of-squares degree lemma.** If every `g k` has weighted degree at most `D` and the
sum of the squares has weighted degree below `2 D`, then every `g k` has weighted degree
below `D`. -/
theorem wle_pred_of_sq_sum {κ : Type*} (K : Finset κ) (g : κ → MvPolynomial σ ℝ) {D : ℕ}
    (hD : 1 ≤ D) (hg : ∀ k ∈ K, WLe w D (g k))
    (hsum : WLe w (2 * D - 1) (∑ k ∈ K, g k ^ 2)) : ∀ k ∈ K, WLe w (D - 1) (g k) := by
  classical
  let G : κ → MvPolynomial σ ℝ := fun k => weightedHomogeneousComponent w D (g k)
  let r : κ → MvPolynomial σ ℝ := fun k => g k - G k
  have hG (k : κ) : IsWeightedHomogeneous w (G k) D :=
    weightedHomogeneousComponent_isWeightedHomogeneous D (g k)
  have hGle (k : κ) : WLe w D (G k) := fun m hm => (hG k hm).le
  have hr : ∀ k ∈ K, WLe w (D - 1) (r k) := by
    intro k hk m hm
    simp only [r, G, coeff_sub, coeff_weightedHomogeneousComponent] at hm
    by_cases hw : Finsupp.weight w m = D
    · simp [hw] at hm
    · simp only [hw, ite_false, sub_zero] at hm
      have := hg k hk m hm
      omega
  have hsplit : ∑ k ∈ K, G k ^ 2 =
      ∑ k ∈ K, g k ^ 2 - ∑ k ∈ K, ((2 : ℝ) • (G k * r k) + r k * r k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [r, two_smul]
    ring
  have hrest : WLe w (2 * D - 1) (∑ k ∈ K, ((2 : ℝ) • (G k * r k) + r k * r k)) := by
    refine WLe.sum _ _ fun k hk => WLe.add ?_ ?_
    · exact (((hGle k).mul (hr k hk)).smul 2).mono (by omega)
    · exact ((hr k hk).mul (hr k hk)).mono (by omega)
  have hT : WLe w (2 * D - 1) (∑ k ∈ K, G k ^ 2) := hsplit ▸ hsum.sub hrest
  have hhom : IsWeightedHomogeneous w (∑ k ∈ K, G k ^ 2) (D + D) :=
    IsWeightedHomogeneous.sum _ _ _ fun k _ => by
      rw [pow_two]
      exact (hG k).mul (hG k)
  have hzero : ∑ k ∈ K, G k ^ 2 = 0 := by
    ext m
    by_contra hm
    have h0 : (0 : MvPolynomial σ ℝ).coeff m = 0 := rfl
    rw [h0] at hm
    have h1 := hT m hm
    have h2 := hhom hm
    omega
  intro k hk
  have hGk := eq_zero_of_sum_sq_eq_zero K G hzero k hk
  have : g k = r k := by simp [r, hGk]
  rw [this]
  exact hr k hk

end Weighted

/-! ## The degree constraint for a system and the closure exits -/

variable {n : ℕ}

/-- The combined family of drift components and observations. -/
def family (s : PolynomialSystem n) : Fin n ⊕ Fin s.observationCount → Poly n :=
  Sum.elim s.drift s.observation

theorem sum_family_sq (s : PolynomialSystem n) :
    ∑ k, family s k ^ 2 = s.eta - ∑ i, pderiv i (s.drift i) := by
  simp only [family, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, PolynomialSystem.eta,
    Finset.sum_add_distrib]
  ring

/-- **Degree constraint, polynomial model.** If η has weighted degree at most three, the
drift components and the observations have weighted degree at most one. -/
theorem family_wle_one (s : PolynomialSystem n) (w : Fin n → ℕ) (hη : WLe w 3 s.eta) :
    ∀ k, WLe w 1 (family s k) := by
  classical
  have hstep : ∀ N : ℕ, (∀ k, WLe w (N + 1) (family s k)) → ∀ k, WLe w 1 (family s k) := by
    intro N
    induction N with
    | zero => exact fun h => h
    | succ N ih =>
      intro h
      apply ih
      have hsum : WLe w (2 * (N + 2) - 1) (∑ k, family s k ^ 2) := by
        rw [sum_family_sq]
        refine (hη.mono (by omega)).sub (WLe.sum _ _ fun i _ => ?_)
        exact ((h (Sum.inl i)).pderiv i).mono (by omega)
      intro k
      exact wle_pred_of_sq_sum Finset.univ (family s) (by omega) (fun k _ => h k) hsum k
        (Finset.mem_univ k)
  choose N hN using fun k => exists_wle w (family s k)
  apply hstep (Finset.univ.sup N)
  intro k
  exact (hN k).mono ((Finset.le_sup (Finset.mem_univ k)).trans (Nat.le_succ _))

theorem eta_wle_two (s : PolynomialSystem n) (w : Fin n → ℕ)
    (h : ∀ k, WLe w 1 (family s k)) : WLe w 2 s.eta := by
  unfold PolynomialSystem.eta
  refine WLe.add (WLe.sum _ _ fun i _ => WLe.add ?_ ?_) (WLe.sum _ _ fun j _ => ?_)
  · exact ((h (Sum.inl i)).pderiv i).mono (by omega)
  · rw [pow_two]
    exact (h (Sum.inl i)).mul (h (Sum.inl i))
  · rw [pow_two]
    exact (h (Sum.inr j)).mul (h (Sum.inr j))

/-- The two origins of the potential give exactly the bounds needed for closure. -/
theorem operator_degree_constraint (s : OperatorSystem n) (w : Fin n → ℕ)
    (hη : WLe w 3 s.eta) :
    WLe w 2 s.eta ∧ ∀ j, WLe w 1 (s.observation j) := by
  rcases s.source with hs | hs
  · rw [hs] at hη ⊢
    have hfam := family_wle_one s.toPolynomialSystem w hη
    exact ⟨eta_wle_two _ w hfam, fun j => hfam (Sum.inr j)⟩
  · exact Energy.degree_constraint hs hη

/-- An explicit affine form from the degree bound and vanishing outside coefficients. -/
theorem affine_of_degree (S : Finset (Fin n)) {q : Poly n} (hq : q.totalDegree ≤ 1)
    (hS : ∀ j, j ∉ S → q.coeff (Finsupp.single j 1) = 0) : CorankOneClosure.affine S q := by
  classical
  have hform := quadratic_affine_of_totalDegree_le_two (φ := q) (by omega)
  have hquad (i j : Fin n) : quadraticCoeff q i j = 0 := by
    have : q.coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
      by_contra hne
      have := (le_totalDegree (mem_support_iff.mpr hne)).trans hq
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at this
      omega
    simp [quadraticCoeff, this]
  refine ⟨q.coeff 0, fun j => q.coeff (Finsupp.single j.val 1), ?_⟩
  conv_lhs => rw [hform]
  simp only [hquad, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  rw [Finset.sum_coe_sort S (fun j => q.coeff (Finsupp.single j 1) • (X j : Poly n))]
  simp only [smul_eq_C_mul]
  symm
  apply Finset.sum_subset (Finset.subset_univ S)
  intro j _ hj
  simp [hS j hj]

/-- **Closure exit.** The closed space of `CorankOneClosure` for the coordinates `S`
contains `s.algebra`, so every multiplier is affine in the coordinates of `S`. -/
theorem affine_of_closure (s : OperatorSystem n) (S : Finset (Fin n)) (W : Fin n → Fin n → ℝ)
    (hω : ∀ i ∈ S, ∀ j, ω s.drift i j = C (W i j))
    (hout : ∀ i ∈ S, ∀ j, j ∉ S → W i j = 0)
    (hη : ∀ i ∈ S, CorankOneClosure.affine S (pderiv i s.eta))
    (hobs : ∀ j, CorankOneClosure.affine S (s.observation j))
    {p : Poly n} (hp : M p ∈ s.algebra) : CorankOneClosure.affine S p := by
  refine CorankOneClosure.affine_of_M_mem_lieSpan s.drift s.eta S W hω hout hη
    (M '' Set.range s.observation) ?_ hp
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact (CorankOneClosure.M_mem_closureSpace_iff s.drift s.eta S).2 (hobs j)

theorem allAffine_of_closure (s : OperatorSystem n) (S : Finset (Fin n))
    (W : Fin n → Fin n → ℝ)
    (hω : ∀ i ∈ S, ∀ j, ω s.drift i j = C (W i j))
    (hout : ∀ i ∈ S, ∀ j, j ∉ S → W i j = 0)
    (hη : ∀ i ∈ S, CorankOneClosure.affine S (pderiv i s.eta))
    (hobs : ∀ j, CorankOneClosure.affine S (s.observation j)) : s.AllAffine :=
  fun _ hp => CorankOneClosure.totalDegree_le_one_of_affine S
    (affine_of_closure s S W hω hout hη hobs hp)

/-- When the curvature is constant, total degree at most three for the
potential gives affine closure in the full coordinate space. -/
theorem allAffine_of_eta_degree_le_three (s : OperatorSystem n) (hΩ : s.OmegaConstant)
    (hη : s.eta.totalDegree ≤ 3) : s.AllAffine := by
  classical
  obtain ⟨hηw,hobsw⟩ := operator_degree_constraint s (fun _ => 1) (wle_one_iff.mpr hη)
  have hobs (j : Fin s.observationCount) : (s.observation j).totalDegree ≤ 1 :=
    wle_one_iff.mp (hobsw j)
  have hη2 : s.eta.totalDegree ≤ 2 := wle_one_iff.mp hηw
  have hall (q : Poly n) (hq : q.totalDegree ≤ 1) : CorankOneClosure.affine Finset.univ q :=
    affine_of_degree Finset.univ hq (fun j hj => (hj (Finset.mem_univ j)).elim)
  choose W hW using hΩ
  refine allAffine_of_closure s Finset.univ W (fun i _ j => hW i j) ?_ ?_ ?_
  · intro i _ j hj
    exact (hj (Finset.mem_univ j)).elim
  · intro i _
    exact hall _ ((OperatorSystem.totalDegree_pderiv_le_pred i s.eta).trans (by omega))
  · intro j
    exact hall _ (hobs j)

/-! ## Membership facts for a normalized system -/

section Normalized

variable {s : OperatorSystem n} {z : Fin n}

theorem visible_of_ne (hz : z.val = n - 1) {i : Fin n} (hi : i ≠ z) : i.val < n - 1 := by
  have h1 := i.isLt
  have h2 : i.val ≠ z.val := Fin.val_ne_of_ne hi
  omega

/-- The tail coordinate is not in `E`. -/
theorem X_tail_not_mem (hs : s.Normalized) (hz : z.val = n - 1) :
    M (X z : Poly n) ∉ s.algebra := by
  classical
  intro h
  have hx : (X z : Poly n) ∈ s.linearSpace := ⟨isHomogeneous_X ℝ z, h⟩
  rw [hs] at hx
  let point : Fin n → ℝ := fun k => if k = z then 1 else 0
  have hker : Submodule.span ℝ (X '' {k : Fin n | k.val < n - 1}) ≤
      LinearMap.ker (aeval point).toLinearMap (M := Poly n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    have hk' : k.val < n - 1 := hk
    have hne : k ≠ z := fun e => by rw [e] at hk'; omega
    simp [point, hne]
  have h0 : aeval point (X z : Poly n) = 0 := hker hx
  simp [point] at h0

theorem one_mem' (hs : s.Normalized) (hn : 2 ≤ n) :
    (1 : WeylAlgebra (Fin n) ℝ) ∈ s.algebra :=
  OperatorSystem.one_mem hs (i := ⟨0, by omega⟩) (by simp; omega)

/-- `ω_{za} = 0` for every `a`, from a zero-shift square sum containing the tail coordinate
(Lemmas 3.5, 3.6). -/
theorem omega_tail_eq_zero (hs : s.Normalized) (hz : z.val = n - 1)
    {W : Fin n → Fin n → ℝ} (hW : ∀ i j, ω s.drift i j = C (W i j))
    {S : Finset (Fin n)} (hzS : z ∈ S) (hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra)
    (a : Fin n) : ω s.drift z a = 0 := by
  by_cases ha : a = z
  · subst ha
    simp [ω]
  · exact CorankOneGrowth.ω_eq_zero_of_sqSum_mem s.drift s.eta S 0 s.generator_mem hp hzS ha
      (fun i hi => OperatorSystem.X_mem hs (visible_of_ne hz hi)) (X_tail_not_mem hs hz)
      (fun i => W i a) (fun i _ => hW i a)

/-- `∂_i η ∈ E` for a visible `i` with `ω_{iz} = 0` (the element `2 Y_i`). -/
theorem pderiv_eta_mem (hs : s.Normalized) (hz : z.val = n - 1)
    {W : Fin n → Fin n → ℝ} (hW : ∀ i j, ω s.drift i j = C (W i j))
    {i : Fin n} (hi : i ≠ z) (hiz : ω s.drift i z = 0) :
    M (pderiv i s.eta) ∈ s.algebra := by
  have hY := OperatorSystem.lie_generator_D_mem hs (visible_of_ne hz hi)
  rw [OperatorSystem.lie_generator_D] at hY
  have h1 : ∑ a, M (ω s.drift i a) * D s.drift a ∈ s.algebra := by
    refine sum_mem fun a _ => ?_
    by_cases ha : a = z
    · subst ha
      rw [hiz, M_zero, zero_mul]
      exact s.algebra.zero_mem
    · rw [hW i a, M_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact s.algebra.smul_mem _ (OperatorSystem.D_mem hs (visible_of_ne hz ha))
  have h2 := s.algebra.sub_mem hY h1
  rw [add_sub_cancel_left] at h2
  have h0 : ∑ a, pderiv a (ω s.drift i a) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hW i a, pderiv_C]
  rw [h0, zero_add, M_smul] at h2
  have h3 := s.algebra.smul_mem (2 : ℝ) h2
  rwa [smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul] at h3

end Normalized

/-! ## Degree of η from its visible derivatives -/

/-- A monomial of `p` containing a variable other than `z` has total degree at most three,
when all the derivatives of `p` in those variables have total degree at most two. -/
theorem degree_le_three_of_pderiv (p : Poly n) (z : Fin n)
    (h : ∀ i, i ≠ z → (pderiv i p).totalDegree ≤ 2) {m : Fin n →₀ ℕ} (hm : p.coeff m ≠ 0)
    {i : Fin n} (hi : i ≠ z) (hmi : m i ≠ 0) : (m.sum fun _ e => e) ≤ 3 := by
  classical
  let m' : Fin n →₀ ℕ := m - Finsupp.single i 1
  have hm' : m' + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    · simp [m', Finsupp.single_eq_of_ne hj]
  have hc : (pderiv i p).coeff m' ≠ 0 := by
    rw [coeff_pderiv, hm']
    exact mul_ne_zero hm (Nat.cast_add_one_ne_zero _)
  have hle := (le_totalDegree (mem_support_iff.mpr hc)).trans (h i hi)
  have hsum : (m.sum fun _ e => e) = (m'.sum fun _ e => e) + 1 := by
    rw [← hm', Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
  omega

/-- The weight counting the degree in the coordinates other than `z`. -/
def visWeight (z : Fin n) : Fin n → ℕ := fun i => if i = z then 0 else 1

theorem weight_vis_le (z : Fin n) (m : Fin n →₀ ℕ) :
    Finsupp.weight (visWeight z) m ≤ m.sum fun _ e => e := by
  rw [Finsupp.weight_apply]
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i = z <;> simp [visWeight, hi]

theorem weight_vis_eq_zero (z : Fin n) (m : Fin n →₀ ℕ) (h : ∀ i, i ≠ z → m i = 0) :
    Finsupp.weight (visWeight z) m = 0 := by
  rw [Finsupp.weight_apply]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = z
  · simp [visWeight, hi]
  · simp [h i hi]

theorem wle_vis_three_of_pderiv (p : Poly n) (z : Fin n)
    (h : ∀ i, i ≠ z → (pderiv i p).totalDegree ≤ 2) : WLe (visWeight z) 3 p := by
  intro m hm
  by_cases hex : ∃ i, i ≠ z ∧ m i ≠ 0
  · obtain ⟨i, hi, hmi⟩ := hex
    exact (weight_vis_le z m).trans (degree_le_three_of_pderiv p z h hm hi hmi)
  · push Not at hex
    rw [weight_vis_eq_zero z m hex]
    omega

/-! ## Lemma 3.5 with zero shift -/

section Tail

variable {s : OperatorSystem n} {z : Fin n}

/-- **Lemma 3.5, zero shift.** The square of the tail coordinate is not in `E`. -/
theorem sq_tail_not_mem (hn : 2 ≤ n) (hs : s.Normalized) (hf : s.FiniteDimensional)
    (hΩ : s.OmegaConstant) (hz : z.val = n - 1) :
    M (X z ^ 2 : Poly n) ∉ s.algebra := by
  classical
  intro hp
  choose W hW using hΩ
  have hsq : sqSum {z} (0 : Fin n → ℝ) = X z ^ 2 := by simp [sqSum, xs]
  have hp' : M (sqSum {z} (0 : Fin n → ℝ)) ∈ s.algebra := by rw [hsq]; exact hp
  have hωz := omega_tail_eq_zero hs hz hW (Finset.mem_singleton_self z) hp'
  have hchain : M (chain {z} (0 : Fin n → ℝ) s.eta) ∈ s.algebra :=
    euler_chain_mem s.drift s.eta {z} 0
      (fun i hi a => by rw [Finset.mem_singleton.mp hi]; exact hωz a)
      s.generator_mem hp' (one_mem' hs hn)
  have hder : ∀ i, i ≠ z → (pderiv i s.eta).totalDegree ≤ 2 := fun i hi =>
    OperatorSystem.degree_le_two hf
      (pderiv_eta_mem hs hz hW hi (by rw [ω_antisymm, hωz i, neg_zero]))
  have hη : s.eta.totalDegree ≤ 3 := by
    unfold totalDegree
    refine Finset.sup_le fun m hm => ?_
    rw [mem_support_iff] at hm
    by_cases hex : ∃ i, i ≠ z ∧ m i ≠ 0
    · obtain ⟨i, hi, hmi⟩ := hex
      exact degree_le_three_of_pderiv s.eta z hder hm hi hmi
    · push Not at hex
      by_contra hgt
      have hsum : (m.sum fun _ e => e) = m z := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.sum_eq_single z (fun i _ hi => hex i hi) (by simp)
      apply hm
      apply coeff_eq_zero_of_coeff_chain_eq_zero {z} m s.eta
      · rw [Finset.sum_singleton]
        omega
      · by_contra hc
        have h1 := le_totalDegree (mem_support_iff.mpr hc)
        have h2 := OperatorSystem.degree_le_two hf hchain
        omega
  have h := allAffine_of_eta_degree_le_three s (fun i j => ⟨_, hW i j⟩) hη _ hp
  rw [totalDegree_X_pow] at h
  omega

/-! ## Lemmas 3.5, 3.6: a square sum containing the tail coordinate -/

/-- A multiplier of visible degree at most one is a visible affine polynomial plus
`a z² + b z`, and the latter is in `E` (Lemma 3.1 for the cross terms). -/
theorem tail_form (hn : 2 ≤ n) (hs : s.Normalized) (hf : s.FiniteDimensional)
    (hz : z.val = n - 1) {q : Poly n} (hq : M q ∈ s.algebra) (hw : WLe (visWeight z) 1 q) :
    ∃ a b : ℝ, M (C a * X z ^ 2 + C b * X z : Poly n) ∈ s.algebra ∧
      (a = 0 → b = 0 → CorankOneClosure.affine (Finset.univ.erase z) q) := by
  classical
  have : Module.Finite ℝ s.algebra := hf
  have hform := quadratic_affine_of_totalDegree_le_two (OperatorSystem.degree_le_two hf hq)
  have hspan : ∀ p : Poly n, p.IsHomogeneous 1 → M p ∈ s.algebra →
      p ∈ Submodule.span ℝ (X '' {i : Fin n | i.val < n - 1}) := by
    intro p hh hm
    rw [← hs]
    exact ⟨hh, hm⟩
  have hcross (i j : Fin n) (hi : i ≠ z) (hj : j = z) :
      q.coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 :=
    cross_coeff_eq_zero_of_linear_space (r := n - 1) s.generator_mem
      (fun k hk => OperatorSystem.X_mem hs hk) hspan hq i j (visible_of_ne hz hi)
      (by rw [hj, hz])
  have hQ (i j : Fin n) (hij : ¬ (i = z ∧ j = z)) : quadraticCoeff q i j = 0 := by
    have hc : q.coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
      by_cases hi : i = z
      · have hj : j ≠ z := fun h => hij ⟨hi, h⟩
        rw [add_comm]
        exact hcross j i hj hi
      · by_cases hj : j = z
        · exact hcross i j hi hj
        · by_contra hne
          have h := hw _ hne
          rw [map_add, Finsupp.weight_single, Finsupp.weight_single] at h
          simp [visWeight, hi, hj] at h
    simp [quadraticCoeff, hc]
  have hdouble : ∑ i, ∑ j, C (quadraticCoeff q i j) * (X i * X j : Poly n) =
      C (quadraticCoeff q z z) * X z ^ 2 := by
    rw [Finset.sum_eq_single z, Finset.sum_eq_single z]
    · rw [pow_two]
    · intro j _ hj
      rw [hQ z j (fun h => hj h.2), map_zero, zero_mul]
    · simp
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by rw [hQ i j (fun h => hi h.1), map_zero, zero_mul]
    · simp
  let A : Poly n := C (q.coeff 0) +
    ∑ i ∈ Finset.univ.erase z, C (q.coeff (Finsupp.single i 1)) * X i
  have hqA : q = A + (C (quadraticCoeff q z z) * X z ^ 2 +
      C (q.coeff (Finsupp.single z 1)) * X z) := by
    conv_lhs => rw [hform, hdouble, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
    simp only [A]
    ring
  have hA : M A ∈ s.algebra := by
    simp only [A, M_add, M_sum]
    refine s.algebra.add_mem ?_ (sum_mem fun i hi => ?_)
    · rw [M_C, Algebra.algebraMap_eq_smul_one]
      exact s.algebra.smul_mem _ (one_mem' hs hn)
    · rw [← smul_eq_C_mul, M_smul]
      exact s.algebra.smul_mem _
        (OperatorSystem.X_mem hs (visible_of_ne hz (Finset.ne_of_mem_erase hi)))
  refine ⟨quadraticCoeff q z z, q.coeff (Finsupp.single z 1), ?_, fun ha hb => ?_⟩
  · have h := s.algebra.sub_mem hq hA
    rw [← M_sub] at h
    have he : q - A = C (quadraticCoeff q z z) * X z ^ 2 +
        C (q.coeff (Finsupp.single z 1)) * X z := by
      conv_lhs => rw [hqA]
      ring
    rwa [he] at h
  · refine ⟨q.coeff 0, fun j => q.coeff (Finsupp.single j.val 1), ?_⟩
    rw [Finset.sum_coe_sort (Finset.univ.erase z)
      (fun j => q.coeff (Finsupp.single j 1) • (X j : Poly n))]
    conv_lhs => rw [hqA, ha, hb]
    simp [A, smul_eq_C_mul]

theorem pderiv_sqSum_zero (S : Finset (Fin n)) (i : Fin n) :
    pderiv i (sqSum S (0 : Fin n → ℝ)) = if i ∈ S then C 2 * X i else 0 := by
  classical
  unfold sqSum
  rw [map_sum]
  have hterm (j : Fin n) : pderiv i (xs (0 : Fin n → ℝ) j ^ 2) =
      if j = i then C 2 * X i else 0 := by
    rw [pow_two, pderiv_mul, pderiv_xs]
    by_cases h : j = i
    · subst h
      simp only [ite_true, xs, Pi.zero_apply, map_zero, add_zero, mul_one, one_mul, map_ofNat]
      ring
    · simp [h]
  simp only [hterm]
  rw [Finset.sum_ite_eq' S i]

/-- With a zero-shift square sum containing the tail coordinate in `E`, no nonzero
`a z² + b z` is in `E` (Lemma 3.5 for `a`, the missing coordinate for `b`). -/
theorem tail_coeff_eq_zero (hn : 2 ≤ n) (hs : s.Normalized) (hf : s.FiniteDimensional)
    (hΩ : s.OmegaConstant) (hz : z.val = n - 1) {S : Finset (Fin n)} (hzS : z ∈ S)
    (hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra) {a b : ℝ}
    (ht : M (C a * X z ^ 2 + C b * X z : Poly n) ∈ s.algebra) : a = 0 ∧ b = 0 := by
  classical
  let t : Poly n := C a * X z ^ 2 + C b * X z
  have hg : CanonicalProjection.gradientPair (sqSum S (0 : Fin n → ℝ)) t =
      C 2 * X z * (C (2 * a) * X z + C b) := by
    unfold CanonicalProjection.gradientPair
    rw [Finset.sum_eq_single z]
    · rw [pderiv_sqSum_zero, ite_eq_left hzS]
      congr 1
      simp only [t, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, pow_two, pderiv_X_self,
        mul_one, map_mul, map_ofNat]
      ring
    · intro i _ hi
      have : pderiv i t = 0 := by
        simp [t, pow_two, pderiv_X_of_ne (Ne.symm hi)]
      rw [this, mul_zero]
    · simp
  have hmem : M (CanonicalProjection.gradientPair (sqSum S (0 : Fin n → ℝ)) t) ∈ s.algebra := by
    rw [← CanonicalProjection.double_commutator_gradientPair s.drift s.eta]
    exact s.algebra.lie_mem (s.algebra.lie_mem s.generator_mem hp) ht
  have hsq : M (C (2 * a) * X z ^ 2 : Poly n) ∈ s.algebra := by
    have h := s.algebra.sub_mem hmem (s.algebra.smul_mem (2 : ℝ) ht)
    rw [← M_smul, ← M_sub, hg] at h
    have he : C 2 * X z * (C (2 * a) * X z + C b) - (2 : ℝ) • (C a * X z ^ 2 + C b * X z) =
        (C (2 * a) * X z ^ 2 : Poly n) := by
      rw [smul_eq_C_mul]
      simp only [map_mul, map_ofNat]
      ring
    rwa [he] at h
  have ha : a = 0 := by
    by_contra hne
    have h := s.algebra.smul_mem (2 * a)⁻¹ hsq
    rw [← M_smul, smul_eq_C_mul, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero hne), map_one, one_mul] at h
    exact sq_tail_not_mem hn hs hf hΩ hz h
  refine ⟨ha, ?_⟩
  by_contra hne
  have h := s.algebra.smul_mem b⁻¹ ht
  rw [← M_smul, ha, map_zero, zero_mul, zero_add, smul_eq_C_mul, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ hne, map_one, one_mul] at h
  exact X_tail_not_mem hs hz h

/-- **Lemmas 3.5, 3.6 with the closure V.** A normalized finite-dimensional system with
constant Ω whose algebra contains a zero-shift square sum through the tail coordinate has
only affine multipliers. (With `canonicalNotAffine` this excludes the square sum.) -/
theorem allAffine_of_tail_sqSum (hn : 2 ≤ n) (hs : s.Normalized) (hf : s.FiniteDimensional)
    (hΩ : s.OmegaConstant) (hz : z.val = n - 1) {S : Finset (Fin n)} (hzS : z ∈ S)
    (hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra) : s.AllAffine := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Fin n → Fin n → ℝ, ∀ i j, ω s.drift i j = C (W i j) :=
    ⟨fun i j => (hΩ i j).choose, fun i j => (hΩ i j).choose_spec⟩
  have hωz := omega_tail_eq_zero hs hz hW hzS hp
  have hωiz (i : Fin n) : ω s.drift i z = 0 := by rw [ω_antisymm, hωz i, neg_zero]
  have hmem : ∀ i, i ≠ z → M (pderiv i s.eta) ∈ s.algebra := fun i hi =>
    pderiv_eta_mem hs hz hW hi (hωiz i)
  have hη3 : WLe (visWeight z) 3 s.eta :=
    wle_vis_three_of_pderiv s.eta z fun i hi => OperatorSystem.degree_le_two hf (hmem i hi)
  obtain ⟨hη2, hobsw⟩ := operator_degree_constraint s (visWeight z) hη3
  have key : ∀ q : Poly n, M q ∈ s.algebra → WLe (visWeight z) 1 q →
      CorankOneClosure.affine (Finset.univ.erase z) q := by
    intro q hq hw
    obtain ⟨a, b, ht, haff⟩ := tail_form hn hs hf hz hq hw
    obtain ⟨ha, hb⟩ := tail_coeff_eq_zero hn hs hf hΩ hz hzS hp ht
    exact haff ha hb
  refine allAffine_of_closure s (Finset.univ.erase z) W (fun i _ j => hW i j) ?_ ?_ ?_
  · intro i _ j hj
    have hjz : j = z := by simpa using hj
    have h := hW i j
    rw [hjz, hωiz i] at h
    rw [hjz]
    exact (C_eq_zero.mp h.symm)
  · intro i hi
    have hne := Finset.ne_of_mem_erase hi
    exact key _ (hmem i hne) (hη2.pderiv_pred i (by simp [visWeight, hne]))
  · intro j
    exact key _ (s.observation_mem j) (hobsw j)

/-- The canonical form with the tail coordinate (`k₂ = 1`). -/
theorem allAffine_of_canonical_tail (hn : 2 ≤ n) (he : s.Eligible) (hs : s.Normalized)
    (hΩ : s.OmegaConstant) {k₁ : ℕ} (hk₁ : k₁ ≤ n - 1) (hcan : s.Canonical k₁ 1) :
    s.AllAffine := by
  unfold OperatorSystem.Canonical at hcan
  rw [OperatorSystem.canonicalPolynomial_eq_sqSum hk₁ le_rfl] at hcan
  refine allAffine_of_tail_sqSum (z := ⟨n - 1, by omega⟩) hn hs he.1 hΩ rfl ?_ hcan
  simp [OperatorSystem.canonicalSupport]

end Tail

end

end MitterLean.CorankOneConstantCurvature
