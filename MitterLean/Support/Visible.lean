module

public import MitterLean.Support.Forms
public import MitterLean.Support.WithLast

@[expose] public section

/-!
# Visible quadratic support with a nonempty visible complement

Once the support contractions vanish, the complementary curvature is a
linear skew form plus a last column with slopes G and d. This file gives
the split and proves constancy when G and d both vanish.
-/

namespace MitterLean.CorankOnePolynomial

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra CorankOneEuler
open scoped BigOperators

noncomputable section

namespace OperatorSystem

variable {n : ℕ}

/-! ## Indices -/

theorem mem_canonicalSupport_zero {k : ℕ} {i : Fin n} :
    i ∈ canonicalSupport n k 0 ↔ i.val < k := by
  simp [canonicalSupport]

theorem visibleComplementIndex_val (k : ℕ) (i : Fin (n - 1 - k)) :
    (visibleComplementIndex n k i).val = k + i.val := rfl

theorem visibleComplementIndex_injective (k : ℕ) :
    Function.Injective (visibleComplementIndex n k) := by
  intro a b h
  have := congrArg Fin.val h
  simp only [visibleComplementIndex_val] at this
  exact Fin.ext (by omega)

/-- Every index is in the support, in the visible complement, or the tail index. -/
theorem index_cases (k : ℕ) (a : Fin n) :
    a.val < k ∨ (∃ a', visibleComplementIndex n k a' = a) ∨ a.val = n - 1 := by
  by_cases h1 : a.val < k
  · exact Or.inl h1
  by_cases h2 : a.val = n - 1
  · exact Or.inr (Or.inr h2)
  · have := a.isLt
    exact Or.inr (Or.inl ⟨⟨a.val - k, by omega⟩, Fin.ext (by
      change k + (a.val - k) = a.val
      omega)⟩)

/-- A sum over all indices of a function vanishing on the support splits into the visible
complement and the tail index. -/
theorem sum_eq_complement_add_tail {β : Type*} [AddCommMonoid β] {k : ℕ} (hn : 0 < n)
    (F : Fin n → β) (hF : ∀ a : Fin n, a.val < k → F a = 0) :
    ∑ a, F a = (∑ l, F (visibleComplementIndex n k l)) + F ⟨n - 1, by omega⟩ := by
  classical
  set y : Fin n := ⟨n - 1, by omega⟩ with hy
  have hdisj : Disjoint (Finset.univ.image (visibleComplementIndex n k)) {y} := by
    rw [Finset.disjoint_singleton_right]
    intro h
    obtain ⟨l, -, hl⟩ := Finset.mem_image.mp h
    have h1 := congrArg Fin.val hl
    have h2 := l.isLt
    rw [visibleComplementIndex_val] at h1
    change k + l.val = n - 1 at h1
    omega
  rw [← Finset.sum_image (f := F) (g := visibleComplementIndex n k) (s := Finset.univ)
    (fun a _ b _ h => visibleComplementIndex_injective k h), ← Finset.sum_singleton F y,
    ← Finset.sum_union hdisj]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  rcases index_cases k a with h | ⟨a', rfl⟩ | h
  · exact hF a h
  · exact (ha (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a')))).elim
  · exact (ha (Finset.mem_union_right _ (Finset.mem_singleton.mpr (Fin.ext h)))).elim

/-! ## Affine polynomials -/

/-- An affine polynomial is its constant term plus the sum of its slopes. -/
theorem affine_eq_sum {p : Poly n} (hp : p.totalDegree ≤ 1) :
    ∃ c : ℝ, p = C c + ∑ l, C ((pderiv l p).coeff 0) * X l := by
  classical
  obtain ⟨c, hc⟩ := eq_C_of_pderiv_eq_zero
    (p := p - ∑ l, C ((pderiv l p).coeff 0) * X l) (fun a => by
      rw [map_sub, map_sum, pderiv_eq_C_of_affine hp a]
      simp [Derivation.leibniz, pderiv_X, Pi.single_apply])
  exact ⟨c, by rw [← hc]; ring⟩

/-! ## The inputs from the estimation algebra, rank pair `(k, 0)` -/

/-- `p₀ = ∑_{i ∈ S} x_i x_i ∈ E` in the form used by `QuadraticSupport`. -/
theorem canonical_mem_zero {s : OperatorSystem n} {k : ℕ} (hk : k ≤ n - 1)
    (hcan : s.Canonical k 0) :
    M (QuadraticSupport.canonical (canonicalSupport n k 0)) ∈ s.algebra := by
  unfold Canonical at hcan
  rw [canonicalPolynomial_eq_sqSum hk zero_le_one] at hcan
  have he : QuadraticSupport.canonical (canonicalSupport n k 0) =
      sqSum (canonicalSupport n k 0) (0 : Fin n → ℝ) := by
    simp [QuadraticSupport.canonical, sqSum, xs, sq]
  rw [he]
  exact hcan

/-- The standing hypotheses of the branch `(k, 0)`, `1 ≤ k ≤ n - 2`, `3 ≤ n`. -/
structure SplitData (s : OperatorSystem n) (k : ℕ) : Prop where
  three_le : 3 ≤ n
  eligible : s.Eligible
  normalized : s.Normalized
  one_le : 1 ≤ k
  le : k ≤ n - 2
  canonical : s.Canonical k 0
  rank : s.quadraticRank = k

namespace SplitData

variable {s : OperatorSystem n} {k : ℕ}

theorem card (h : SplitData s k) : (canonicalSupport n k 0).card = k := by
  have h4 := h.three_le
  have hk := h.le
  simpa using card_canonicalSupport (n := n) (k₁ := k) (k₂ := 0) (by omega) (by omega)
    zero_le_one

/-- The visible block is affine: `∂_l ω_{ij}` is the constant `slope i j l`. -/
theorem pderiv_visible (h : SplitData s k) {i j : Fin n} (hi : i.val < n - 1)
    (hj : j.val < n - 1) (l : Fin n) :
    pderiv l (ω s.drift i j) = C (s.slope i j l) := by
  have h4 := h.three_le
  have hk := h.le
  exact pderiv_eq_C_of_affine (visible_omega_affine (by omega) h.eligible h.normalized
    (k₁ := k) (k₂ := 0) (by omega) zero_le_one h.canonical (by simpa using h.rank) hi hj) l

/-- The visible block does not depend on the tail coordinate. -/
theorem slope_visible_tail (h : SplitData s k) {i j l : Fin n} (hi : i.val < n - 1)
    (hj : j.val < n - 1) (hl : l.val = n - 1) : s.slope i j l = 0 := by
  have h4 := h.three_le
  have hk := h.le
  have h0 := visible_omega_tail_independent (by omega) h.eligible h.normalized
    (k₁ := k) (k₂ := 0) (by omega) zero_le_one h.canonical (by simpa using h.rank) hi hj
    (k := l) (by omega)
  unfold slope
  rw [h0]
  simp

/-- §2 (support of the quadratic part of `∑_{l ∈ S} x_l ω_{lb} ∈ E`):
`∂_m ω_{ab} = 0` for `a ∈ S`, `b` visible and `m ∉ S`. -/
theorem slope_support_visible_eq_zero (h : SplitData s k) {a b m : Fin n} (ha : a.val < k)
    (hb : b.val < n - 1) (hm : ¬ m.val < k) : s.slope a b m = 0 := by
  classical
  have h4 := h.three_le
  have hk := h.le
  set S := canonicalSupport n k 0 with hSdef
  have hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra := by
    have hcan := h.canonical
    unfold Canonical at hcan
    rw [canonicalPolynomial_eq_sqSum (by omega) zero_le_one] at hcan
    exact hcan
  have hB := B_mem h.normalized hp hb
  have h2 := QuadraticSupport.second_pderiv_eq_zero (E := s.algebra) (A := S)
    (canonical_mem_zero (by omega) h.canonical)
    (fun p hp => degree_le_two h.eligible.1 hp)
    (fun p hp => by
      rw [h.card, ← h.rank]
      exact quadraticMatrix_rank_le h.eligible.1 hp) hB a m
    (Or.inr (fun hmS => hm (mem_canonicalSupport_zero.mp hmS)))
  have hmS : m ∉ S := fun hmS => hm (mem_canonicalSupport_zero.mp hmS)
  have haS : a ∈ S := mem_canonicalSupport_zero.mpr ha
  have h1 : pderiv m (B s.drift S (0 : Fin n → ℝ) b) =
      ∑ l ∈ S, xs (0 : Fin n → ℝ) l * C (s.slope l b m) := by
    rw [pderiv_B]
    simp only [hmS, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have hl' : l.val < n - 1 := by
      have := mem_canonicalSupport_zero.mp hl
      omega
    rw [h.pderiv_visible hl' hb m]
  rw [h1, map_sum] at h2
  simp only [Derivation.leibniz, pderiv_xs, pderiv_C, smul_eq_mul, mul_zero, zero_add,
    mul_ite, mul_one, Finset.sum_ite_eq', haS, ↓reduceIte] at h2
  exact C_injective (Fin n) ℝ (h2.trans (map_zero C).symm)

/-- The visible complement does not depend on the support coordinates. -/
theorem slope_complement_support_eq_zero (h : SplitData s k) {i j l : Fin n}
    (hi : i.val < n - 1) (hj : j.val < n - 1) (hik : ¬ i.val < k) (hjk : ¬ j.val < k)
    (hl : l.val < k) : s.slope i j l = 0 := by
  have hc := s.slope_cyclic i j l
  have h1 := h.slope_support_visible_eq_zero hl hj hik
  have h2 := h.slope_support_visible_eq_zero hl hi hjk
  have h3 := s.slope_skew j l i
  linarith

theorem visible_val (i : Fin (n - 1 - k)) :
    (visibleComplementIndex n k i).val < n - 1 := by
  have := i.isLt
  rw [visibleComplementIndex_val]
  omega

theorem not_support (i : Fin (n - 1 - k)) : ¬ (visibleComplementIndex n k i).val < k := by
  rw [visibleComplementIndex_val]
  omega

/-- The predicate `visibleComplementForm`, with no hypothesis on the operator side. -/
theorem visibleComplementForm (h : SplitData s k) :
    CorankOnePolynomial.visibleComplementForm s k := by
  have h4 := h.three_le
  refine ⟨fun i j => ?_, fun i j l => ω_cyclic s.drift _ _ _⟩
  set e := visibleComplementIndex n k
  have hi := visible_val i
  have hj := visible_val j
  have haff : (ω s.drift (e i) (e j)).totalDegree ≤ 1 := by
    have hk := h.le
    exact visible_omega_affine (by omega) h.eligible h.normalized
      (k₁ := k) (k₂ := 0) (by omega) zero_le_one h.canonical (by simpa using h.rank) hi hj
  obtain ⟨c, hc⟩ := affine_eq_sum haff
  refine ⟨c, fun l => s.slope (e i) (e j) (e l), ?_⟩
  rw [hc, sum_eq_complement_add_tail (k := k) (by omega)]
  · have hy : (pderiv (⟨n - 1, by omega⟩ : Fin n) (ω s.drift (e i) (e j))).coeff 0 = 0 :=
      h.slope_visible_tail hi hj rfl
    rw [hy, map_zero, zero_mul, add_zero]
    rfl
  · intro a ha
    have h0 : (pderiv a (ω s.drift (e i) (e j))).coeff 0 = 0 :=
      h.slope_complement_support_eq_zero hi hj (not_support i) (not_support j) ha
    rw [h0, map_zero, zero_mul]

end SplitData

/-! ## Contractions and slopes of the last column -/

/-- All quadratic contractions vanish on the support of the first k coordinates. -/
def SupportContractionsVanishZero (s : OperatorSystem n) (k : ℕ) : Prop :=
  ∀ j : Fin n, SupportSymbols.contractionQuad (canonicalSupport n k 0) s.slope j = 0

/-- The tail slopes `G = (∂_{u_l} ω_{u_i y})`. -/
def tailG (s : OperatorSystem n) (k : ℕ) (hn : 0 < n) :
    Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ :=
  fun i l => s.slope (visibleComplementIndex n k i) ⟨n - 1, by omega⟩
    (visibleComplementIndex n k l)

/-- The tail slopes `d = (∂_y ω_{u_i y})`. -/
def tailD (s : OperatorSystem n) (k : ℕ) (hn : 0 < n) : Fin (n - 1 - k) → ℝ :=
  fun i => s.slope (visibleComplementIndex n k i) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩

namespace SplitData

variable {s : OperatorSystem n} {k : ℕ}

theorem pos (h : SplitData s k) : 0 < n := by
  have := h.three_le
  omega

/-- §4, coefficient comparison: every slope with an index in the support vanishes. -/
theorem slope_eq_zero_of_touching (_h : SplitData s k) (hq : s.SupportContractionsVanishZero k)
    (i j l : Fin n) (hS : i.val < k ∨ j.val < k ∨ l.val < k) : s.slope i j l = 0 :=
  SupportContractions.slopes_touching_support _ s.slope s.slope_skew
    (fun i j l => by
      have h := s.slope_cyclic i j l
      linarith) hq i j l (by simpa only [mem_canonicalSupport_zero] using hS)

theorem pderiv_omega (h : SplitData s k) (htail : s.TailCriterion) (i j l : Fin n) :
    pderiv l (ω s.drift i j) = C (s.slope i j l) := by
  have h4 := h.three_le
  have hk := h.le
  exact pderiv_eq_C_of_affine (omega_affine (by omega) h.eligible h.normalized
    (k₁ := k) (k₂ := 0) (by omega) zero_le_one h.canonical (by simpa using h.rank) htail i j) l

/-- The predicate `supportedCurvatureConstant`. -/
theorem supportedCurvatureConstant (h : SplitData s k) (htail : s.TailCriterion)
    (hq : s.SupportContractionsVanishZero k) :
    CorankOnePolynomial.supportedCurvatureConstant s k := by
  intro i j hij
  apply eq_C_of_pderiv_eq_zero
  intro l
  rw [h.pderiv_omega htail, h.slope_eq_zero_of_touching hq i j l (by tauto), map_zero]

/-- The predicate `tailComplementForm` for the slopes `G`, `d` of the tail column. -/
theorem tailComplementForm (h : SplitData s k) (htail : s.TailCriterion)
    (hq : s.SupportContractionsVanishZero k) :
    CorankOnePolynomial.tailComplementForm s k (s.tailG k h.pos) (s.tailD k h.pos) := by
  have h4 := h.three_le
  have hk := h.le
  refine ⟨h.pos, ?_⟩
  intro e y i
  have haff : (ω s.drift (e i) y).totalDegree ≤ 1 :=
    omega_affine (by omega) h.eligible h.normalized
      (k₁ := k) (k₂ := 0) (by omega) zero_le_one h.canonical (by simpa using h.rank) htail _ _
  obtain ⟨c, hc⟩ := affine_eq_sum haff
  refine ⟨c, ?_⟩
  rw [hc, sum_eq_complement_add_tail (k := k) h.pos]
  · rw [← add_assoc]
    rfl
  · intro a ha
    have h0 : (pderiv a (ω s.drift (e i) y)).coeff 0 = 0 :=
      h.slope_eq_zero_of_touching hq (e i) y a (Or.inr (Or.inr ha))
    rw [h0, map_zero, zero_mul]

/-- `G = Gᵀ`, from the cyclic condition and the tail independence of the visible block. -/
theorem tailG_isSymm (h : SplitData s k) : (s.tailG k h.pos).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i l
  unfold tailG
  set y : Fin n := ⟨n - 1, by have := h.pos; omega⟩
  set e := visibleComplementIndex n k
  have hc := s.slope_cyclic (e i) y (e l)
  have h1 : s.slope (e l) (e i) y = 0 :=
    h.slope_visible_tail (visible_val l) (visible_val i) rfl
  have h2 := s.slope_skew y (e l) (e i)
  linarith

/-- §4: if the tail slopes vanish, Ω is constant. -/
theorem omegaConstant_of_zero_tail_slopes (h : SplitData s k) (htail : s.TailCriterion)
    (hq : s.SupportContractionsVanishZero k) (hG : s.tailG k h.pos = 0)
    (hd : s.tailD k h.pos = 0) : s.OmegaConstant := by
  classical
  have h4 := h.three_le
  have hk := h.le
  set S := canonicalSupport n k 0 with hSdef
  set e := visibleComplementIndex n k with hedef
  have htouch := h.slope_eq_zero_of_touching hq
  have hform := h.tailComplementForm htail hq
  rw [hG, hd] at hform
  -- slopes with a first index outside the visible complement vanish in complement directions
  have hz : ∀ a b : Fin n, a ∉ Set.range e → ∀ l, s.slope a b (e l) = 0 := by
    intro a b ha l
    rcases index_cases k a with h1 | ⟨a', rfl⟩ | h1
    · exact htouch a b (e l) (Or.inl h1)
    · exact (ha ⟨a', rfl⟩).elim
    · rcases index_cases k b with h2 | ⟨b', rfl⟩ | h2
      · exact htouch a b (e l) (Or.inr (Or.inl h2))
      · have hay : a = ⟨n - 1, by omega⟩ := Fin.ext h1
        have hg : s.tailG k h.pos b' l = 0 := by rw [hG]; rfl
        unfold tailG at hg
        rw [s.slope_skew, hay, hg, neg_zero]
      · have hab : a = b := Fin.ext (h1.trans h2.symm)
        have hsk := s.slope_skew a b (e l)
        rw [hab] at hsk ⊢
        linarith
  have hcomp := (ComplementNormalization.slopes_eq_zero_of_max_rank s.drift s.eta e
    (fun a b l => s.slope a b (e l)) (visibleComplementIndex_injective k)
    (fun a b l => h.pderiv_omega htail a b (e l))
    (fun a b l hab => by
      rcases hab with ha | hb
      · exact hz a b ha l
      · rw [s.slope_skew, hz b a hb l, neg_zero])
    (E := s.algebra) (A := S) s.generator_mem
    (fun a => D_mem h.normalized (visible_val a))
    (canonical_mem_zero (by omega) h.canonical)
    (fun l hl => not_support l (mem_canonicalSupport_zero.mp hl))
    (fun p hp => degree_le_two h.eligible.1 hp)
    (fun p hp => by
      rw [h.card, ← h.rank]
      exact quadraticMatrix_rank_le h.eligible.1 hp)).2
  refine omegaConstant_of_zero_complement_slopes (h.supportedCurvatureConstant htail hq) hform
    (fun i j => ?_)
  apply eq_C_of_pderiv_eq_zero
  intro l
  rw [h.pderiv_omega htail]
  have : s.slope (e i) (e j) l = 0 := by
    rcases index_cases k l with h1 | ⟨l', rfl⟩ | h1
    · exact htouch _ _ l (Or.inr (Or.inr h1))
    · exact hcomp i j l'
    · exact h.slope_visible_tail (visible_val i) (visible_val j) h1
  rw [this, map_zero]

end SplitData

end OperatorSystem

/-- Vanishing of contractions for a proper nonempty visible support. -/
def VisibleContractions (n : ℕ) : Prop :=
  ∀ (s : OperatorSystem n) (k : ℕ), 3 ≤ n → s.Eligible → s.Normalized → 1 ≤ k → k ≤ n - 2 →
    s.Canonical k 0 → s.quadraticRank = k → s.SupportContractionsVanishZero k

/-- Curvature on the visible complement and the form of the last column. -/
theorem complementForms {n : ℕ} (htail : WithTailCriterion n) (hq : VisibleContractions n)
    {s : OperatorSystem n} {k : ℕ} (hn : 3 ≤ n)
    (he : s.Eligible)
    (hs : s.Normalized)
    (hk1 : 1 ≤ k) (hk : k ≤ n - 2)
    (hcan : s.Canonical k 0)
    (hrank : s.quadraticRank = k) :
    supportedCurvatureConstant s k ∧
      visibleComplementForm s k ∧
      ∃ G d, tailComplementForm s k G d ∧
        G.IsSymm ∧
        (G = 0 → d = 0 → s.OmegaConstant) := by
  have h : OperatorSystem.SplitData s k := ⟨hn, he, hs, hk1, hk, hcan, hrank⟩
  have ht : s.TailCriterion := htail s (by omega) he hs
  have hc : s.SupportContractionsVanishZero k := hq s k hn he hs hk1 hk hcan hrank
  exact ⟨h.supportedCurvatureConstant ht hc, h.visibleComplementForm,
    s.tailG k h.pos, s.tailD k h.pos, h.tailComplementForm ht hc, h.tailG_isSymm,
    h.omegaConstant_of_zero_tail_slopes ht hc⟩

end

end MitterLean.CorankOnePolynomial
