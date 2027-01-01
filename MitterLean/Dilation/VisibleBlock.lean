module

public import MitterLean.Support.Visible
public import MitterLean.Dilation.LastOperator

@[expose] public section

/-!
# Constancy of the visible block when the last column varies only in the last direction

A directional compatibility identity forces the linear skew form to
vanish when the visible derivative of the final column is zero.
-/

open scoped BigOperators

namespace MitterLean.CorankOnePolynomial

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra

noncomputable section

variable {n : ℕ}

/-- The derivative of an affine expression in the visible complement coordinates. -/
theorem pderiv_complement_affine (k : ℕ) (c : ℝ) (A : Fin (n - 1 - k) → ℝ)
    (l : Fin (n - 1 - k)) :
    pderiv (visibleComplementIndex n k l)
        ((C c : Poly n) + ∑ l', C (A l') * X (visibleComplementIndex n k l')) = C (A l) := by
  classical
  simp only [map_add, pderiv_C, map_sum, Derivation.leibniz, pderiv_X, smul_eq_mul,
    Pi.single_apply, mul_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hne : visibleComplementIndex n k l ≠ visibleComplementIndex n k b := fun h =>
      hb (OperatorSystem.visibleComplementIndex_injective k h).symm
    simp [hne.symm]
  · intro h
    exact (h (Finset.mem_univ l)).elim

/-- With `G = 0` the tail column of the visible complement does not depend on the visible
complement coordinates. -/
theorem pderiv_tail_eq_zero {s : OperatorSystem n} {k : ℕ}
    {d : Fin (n - 1 - k) → ℝ} (htail : tailComplementForm s k 0 d)
    (i l : Fin (n - 1 - k)) {y : Fin n} (hy : y.val = n - 1) :
    pderiv (visibleComplementIndex n k l) (ω s.drift (visibleComplementIndex n k i) y) = 0 := by
  classical
  obtain ⟨hn, h⟩ := htail
  obtain ⟨c, hc⟩ := h i
  have hyeq : y = ⟨n - 1, by omega⟩ := Fin.ext hy
  have hne : visibleComplementIndex n k l ≠ (⟨n - 1, by omega⟩ : Fin n) := by
    intro e
    have h1 := congrArg Fin.val e
    have h2 := l.isLt
    change k + l.val = n - 1 at h1
    omega
  rw [hyeq, hc]
  simp [Derivation.leibniz, pderiv_X, hne]

/-- The visible slopes vanish when the last column has no visible slope. -/
theorem complementSlopes_eq_zero {s : OperatorSystem n} {k : ℕ}
    {d : Fin (n - 1 - k) → ℝ} (hn : 3 ≤ n) (he : s.Eligible) (hs : s.Normalized)
    (hkmax : k ≤ n - 2) (hcan : s.Canonical k 0) (hrank : s.quadraticRank = k)
    (hsupp : supportedCurvatureConstant s k) (hform : visibleComplementForm s k)
    (htail : tailComplementForm s k 0 d) (i j l : Fin (n - 1 - k)) :
    pderiv (visibleComplementIndex n k l)
      (ω s.drift (visibleComplementIndex n k i) (visibleComplementIndex n k j)) = 0 := by
  classical
  set e := visibleComplementIndex n k with hedef
  have he_inj : Function.Injective e := OperatorSystem.visibleComplementIndex_injective k
  -- outside the visible complement block the derivative along the complement vanishes
  have hsuppder : ∀ a b : Fin n, a.val < k ∨ b.val < k → ∀ l, pderiv (e l) (ω s.drift a b) = 0 := by
    intro a b hab l
    obtain ⟨c, hc⟩ := hsupp a b hab
    rw [hc, pderiv_C]
  have hout0 : ∀ a b : Fin n, (a ∉ Set.range e ∨ b ∉ Set.range e) →
      ∀ l, pderiv (e l) (ω s.drift a b) = 0 := by
    intro a b hab l
    rcases OperatorSystem.index_cases k a with ha | ⟨a', rfl⟩ | ha
    · exact hsuppder a b (Or.inl ha) l
    · rcases OperatorSystem.index_cases k b with hb | ⟨b', rfl⟩ | hb
      · exact hsuppder _ b (Or.inr hb) l
      · rcases hab with h | h
        · exact (h ⟨a', rfl⟩).elim
        · exact (h ⟨b', rfl⟩).elim
      · exact pderiv_tail_eq_zero htail a' l hb
    · rcases OperatorSystem.index_cases k b with hb | ⟨b', rfl⟩ | hb
      · exact hsuppder a b (Or.inr hb) l
      · rw [ω_antisymm, map_neg, pderiv_tail_eq_zero htail b' l ha, neg_zero]
      · have hab' : a = b := Fin.ext (ha.trans hb.symm)
        subst hab'
        have h0 : ω s.drift a a = 0 := by
          unfold ω
          exact sub_self _
        rw [h0, map_zero]
  let S : Fin n → Fin n → Fin (n - 1 - k) → ℝ :=
    fun a b l => (pderiv (e l) (ω s.drift a b)).coeff 0
  have hS : ∀ a b l, pderiv (e l) (ω s.drift a b) = C (S a b l) := by
    intro a b l
    by_cases hab : a ∉ Set.range e ∨ b ∉ Set.range e
    · simp only [S]
      rw [hout0 a b hab l]
      simp
    · rw [not_or, not_not, not_not] at hab
      obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hab
      obtain ⟨c, A, hc⟩ := hform.1 a' b'
      have hder : pderiv (e l) (ω s.drift (e a') (e b')) = C (A l) := by
        rw [hc]
        exact pderiv_complement_affine k c A l
      simp only [S]
      rw [hder, coeff_zero_C]
  have hout : ∀ a b l, (a ∉ Set.range e ∨ b ∉ Set.range e) → S a b l = 0 := by
    intro a b l hab
    simp only [S]
    rw [hout0 a b hab l]
    simp
  have hk1 : k ≤ n - 1 := by omega
  have hvis : ∀ a, (e a).val < n - 1 := by
    intro a
    have := a.isLt
    change k + a.val < n - 1
    omega
  have heA : ∀ a, e a ∉ OperatorSystem.canonicalSupport n k 0 := by
    intro a
    rw [OperatorSystem.mem_canonicalSupport_zero]
    change ¬ (k + a.val < k)
    omega
  have hcard : (OperatorSystem.canonicalSupport n k 0).card = k := by
    simpa using OperatorSystem.card_canonicalSupport (n := n) (k₁ := k) (k₂ := 0)
      (by omega) hk1 zero_le_one
  have hzero := (ComplementNormalization.slopes_eq_zero_of_max_rank s.drift s.eta e S he_inj hS
    hout (E := s.algebra) (A := OperatorSystem.canonicalSupport n k 0) s.generator_mem
    (fun a => OperatorSystem.D_mem hs (hvis a))
    (OperatorSystem.canonical_mem_zero hk1 hcan) heA
    (fun p hp => OperatorSystem.degree_le_two he.1 hp)
    (fun p hp => by
      rw [hcard, ← hrank]
      exact OperatorSystem.quadraticMatrix_rank_le he.1 hp)).2
  have h := hzero i j l
  unfold ComplementBrackets.slopes at h
  rw [hS, h, map_zero]

/-- The complementary visible block is constant. -/
theorem visibleConstant_of_zero_matrix (n : ℕ) : VisibleConstantOfZeroMatrix n := by
  intro s k d hn he hs _hk hkmax hcan hrank hsupp hform htail _hd i j
  obtain ⟨c, A, hc⟩ := hform.1 i j
  have hA : ∀ l, A l = 0 := by
    intro l
    have h := complementSlopes_eq_zero hn he hs hkmax hcan hrank hsupp hform htail i j l
    rw [hc, pderiv_complement_affine k c A l] at h
    exact C_injective (Fin n) ℝ (by rw [h, map_zero])
  refine ⟨c, ?_⟩
  rw [hc]
  simp [hA]

end

end MitterLean.CorankOnePolynomial
