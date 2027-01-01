module

public import MitterLean.Curvature.Affine
public import MitterLean.Support.ComplementNormalization
public import MitterLean.Support.OutsideColumns

@[expose] public section

/-!
# Quadratic support containing the last coordinate

The support is the first k visible indices together with the last index.
The rank and membership conditions give tensor equations for the slopes
of the curvature. The needed inputs are proved in `Support.WithLastContractions`
and `Curvature.LastCoefficient`.
-/

namespace MitterLean.CorankOnePolynomial

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra CorankOneEuler
open scoped BigOperators

noncomputable section

namespace OperatorSystem

variable {n : ℕ}

/-! ## Slopes of an affine Ω -/

/-- `T i j l = ∂_l ω_{ij}` evaluated at the origin (the slope when `ω_{ij}` is affine). -/
def slope (s : OperatorSystem n) (i j l : Fin n) : ℝ :=
  (pderiv l (ω s.drift i j)).coeff 0

theorem pderiv_eq_C_of_affine {p : Poly n} (hp : p.totalDegree ≤ 1) (l : Fin n) :
    pderiv l p = C ((pderiv l p).coeff 0) := by
  have h := totalDegree_pderiv_le_pred l p
  exact totalDegree_eq_zero_iff_eq_C.mp (by omega)

/-- A polynomial all of whose partial derivatives vanish is constant. -/
theorem eq_C_of_pderiv_eq_zero {p : Poly n} (h : ∀ l, pderiv l p = 0) : ∃ c : ℝ, p = C c := by
  classical
  refine ⟨p.coeff 0, totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero ?_)⟩
  unfold totalDegree
  refine Finset.sup_le (fun m hm => ?_)
  have hm0 : m = 0 := by
    by_contra hne
    obtain ⟨l, hl⟩ : ∃ l, m l ≠ 0 := by
      by_contra! hall
      exact hne (Finsupp.ext hall)
    have hcancel : m - Finsupp.single l 1 + Finsupp.single l 1 = m := by
      ext a
      by_cases ha : a = l
      · subst ha
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_eq_of_ne ha]
    have h0 : (pderiv l p).coeff (m - Finsupp.single l 1) = 0 := by rw [h l]; simp
    rw [coeff_pderiv, hcancel] at h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact (mem_support_iff.mp hm) h1
    · exact absurd h1 (Nat.cast_add_one_ne_zero _)
  simp [hm0]

theorem slope_skew (s : OperatorSystem n) (i j l : Fin n) :
    s.slope i j l = -s.slope j i l := by
  unfold slope
  rw [ω_antisymm s.drift i j, map_neg, coeff_neg]

theorem slope_cyclic (s : OperatorSystem n) (i j l : Fin n) :
    s.slope i j l + s.slope j l i + s.slope l i j = 0 := by
  have h := congrArg (fun q : Poly n => q.coeff 0) (ω_cyclic s.drift l i j)
  simpa [slope] using h

/-! ## The inputs of the `SlopeIdentities*` files from the estimation algebra -/

theorem mem_canonicalSupport_one {k : ℕ} {i : Fin n} :
    i ∈ canonicalSupport n k 1 ↔ i.val < k ∨ i.val = n - 1 := by
  simp [canonicalSupport]

/-- `p₀ = ∑_{i ∈ S} x_i x_i ∈ E` in the form used by `QuadraticSupport`. -/
theorem canonical_mem {s : OperatorSystem n} {k : ℕ} (hk : k ≤ n - 1)
    (hcan : s.Canonical k 1) :
    M (QuadraticSupport.canonical (canonicalSupport n k 1)) ∈ s.algebra := by
  unfold Canonical at hcan
  rw [canonicalPolynomial_eq_sqSum hk le_rfl] at hcan
  have he : QuadraticSupport.canonical (canonicalSupport n k 1) =
      sqSum (canonicalSupport n k 1) (0 : Fin n → ℝ) := by
    simp [QuadraticSupport.canonical, sqSum, xs, sq]
  rw [he]
  exact hcan

theorem pderiv_pderiv_expanded (c : ℝ) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    pderiv i (pderiv j (expanded c b A)) = C (A i j + A j i) := by
  classical
  have h1 : pderiv j (expanded c b A) =
      C (b j) + ∑ a, C (A a j + A j a) * X a := by
    unfold expanded
    simp only [map_add, pderiv_C, map_sum, Derivation.leibniz, pderiv_X, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, zero_add, add_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e1 : ∀ x : Fin n, ∑ y, C (A x y) * ((if y = j then (X x : Poly n) else 0) +
        if x = j then X y else 0) =
        C (A x j) * X x + if x = j then ∑ y, C (A j y) * X y else 0 := by
      intro x
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      congr 1
      split_ifs with h
      · subst h; rfl
      · simp
    simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      add_mul]
  rw [h1]
  simp only [map_add, pderiv_C, map_sum, Derivation.leibniz, pderiv_X, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, zero_add, add_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem quadraticMatrix_expanded (c : ℝ) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) : QuadraticSupport.quadraticMatrix (expanded c b A) = A := by
  ext i j
  have hji : A j i = A i j := congrFun (congrFun hA i) j
  unfold QuadraticSupport.quadraticMatrix
  rw [pderiv_pderiv_expanded, aeval_C, hji]
  simp
  ring

/-- The hypothesis `hmax` of the `SlopeIdentities*` files from the definition of `quadraticRank`. -/
theorem quadraticMatrix_rank_le {s : OperatorSystem n} (hf : s.FiniteDimensional)
    {p : Poly n} (hp : M p ∈ s.algebra) :
    (QuadraticSupport.quadraticMatrix p).rank ≤ s.quadraticRank := by
  obtain ⟨c, b, A, hA, hrep⟩ := exists_symmetric_representation p (degree_le_two hf hp)
  rw [affineQuadratic_eq_expanded] at hrep
  rw [hrep, quadraticMatrix_expanded c b A hA]
  apply le_csSup s.quadraticRank_bddAbove
  exact ⟨c, b, A, hA, rfl, by rw [hrep] at hp; exact hp⟩

/-! ## Coefficient comparison and the visible complement -/

/-- The quadratic parts of the contractions with the support Euler field vanish. -/
def SupportContractionsVanish (s : OperatorSystem n) (k : ℕ) : Prop :=
  ∀ j : Fin n, SupportSymbols.contractionQuad (canonicalSupport n k 1) s.slope j = 0

/-- §4, coefficient comparison: every slope with an index in the support vanishes. -/
theorem slope_eq_zero_of_touching {s : OperatorSystem n} {k : ℕ}
    (hq : s.SupportContractionsVanish k) (i j l : Fin n)
    (h : i ∈ canonicalSupport n k 1 ∨ j ∈ canonicalSupport n k 1 ∨
      l ∈ canonicalSupport n k 1) : s.slope i j l = 0 :=
  SupportContractions.slopes_touching_support _ s.slope s.slope_skew
    (fun i j l => by
      have h := s.slope_cyclic i j l
      linarith) hq i j l h

/-- §4: all slopes of Ω vanish. -/
theorem slope_eq_zero {s : OperatorSystem n} (hn : 2 ≤ n) (he : s.Eligible)
    (hs : s.Normalized) {k : ℕ} (hk : k ≤ n - 1) (hcan : s.Canonical k 1)
    (hrank : s.quadraticRank = k + 1) (htail : s.TailCriterion)
    (hq : s.SupportContractionsVanish k) (i j l : Fin n) : s.slope i j l = 0 := by
  classical
  set S := canonicalSupport n k 1 with hSdef
  have haff := fun a b => omega_affine hn he hs hk le_rfl hcan hrank htail a b
  have hT : ∀ a b l, pderiv l (ω s.drift a b) = C (s.slope a b l) :=
    fun a b l => pderiv_eq_C_of_affine (haff a b) l
  have htouch := slope_eq_zero_of_touching hq
  let e : Fin Sᶜ.card → Fin n := fun a => Sᶜ.orderEmbOfFin rfl a
  have he_inj : Function.Injective e := (Sᶜ.orderEmbOfFin rfl).injective
  have he_mem : ∀ a, e a ∉ S := fun a =>
    Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ rfl a)
  have hrange : ∀ a : Fin n, a ∉ Set.range e → a ∈ S := by
    intro a ha
    by_contra hna
    apply ha
    have : a ∈ Set.range (Sᶜ.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_compl.mpr hna)
    exact this
  have hconst : ∀ a b, (a ∉ Set.range e ∨ b ∉ Set.range e) →
      ∃ c : ℝ, ω s.drift a b = C c := by
    intro a b hab
    apply eq_C_of_pderiv_eq_zero
    intro l
    rw [hT, htouch a b l (by
      rcases hab with h | h
      · exact Or.inl (hrange a h)
      · exact Or.inr (Or.inl (hrange b h))), map_zero]
  have hvis : ∀ a, (e a).val < n - 1 := by
    intro a
    have h := he_mem a
    rw [hSdef, mem_canonicalSupport_one] at h
    have := (e a).isLt
    omega
  have hcard : S.card = k + 1 := card_canonicalSupport (by omega) hk le_rfl
  have hcomp := (ComplementNormalization.slopes_eq_zero_of_max_rank_of_const s.drift s.eta e
    (fun a b l => s.slope a b (e l)) he_inj (fun a b l => hT a b (e l)) hconst
    (E := s.algebra) (A := S) s.generator_mem (fun a => D_mem hs (hvis a))
    (canonical_mem hk hcan) he_mem (fun p hp => degree_le_two he.1 hp)
    (fun p hp => by
      rw [hcard, ← hrank]
      exact quadraticMatrix_rank_le he.1 hp)).2
  by_cases hi : i ∈ S
  · exact htouch i j l (Or.inl hi)
  by_cases hj : j ∈ S
  · exact htouch i j l (Or.inr (Or.inl hj))
  by_cases hl : l ∈ S
  · exact htouch i j l (Or.inr (Or.inr hl))
  have hpre : ∀ a : Fin n, a ∉ S → ∃ a', e a' = a := by
    intro a ha
    by_contra hna
    exact ha (hrange a hna)
  obtain ⟨i', rfl⟩ := hpre i hi
  obtain ⟨j', rfl⟩ := hpre j hj
  obtain ⟨l', rfl⟩ := hpre l hl
  exact hcomp i' j' l'

/-- Rank pair `(k, 1)`: Ω is constant, given `TailCriterion` and the vanishing of the
support contractions. -/
theorem omegaConstant_of_contractions {s : OperatorSystem n} (hn : 2 ≤ n) (he : s.Eligible)
    (hs : s.Normalized) {k : ℕ} (hk : k ≤ n - 1) (hcan : s.Canonical k 1)
    (hrank : s.quadraticRank = k + 1) (htail : s.TailCriterion)
    (hq : s.SupportContractionsVanish k) : s.OmegaConstant := by
  intro i j
  apply eq_C_of_pderiv_eq_zero
  intro l
  rw [pderiv_eq_C_of_affine (omega_affine hn he hs hk le_rfl hcan hrank htail i j) l]
  have h := slope_eq_zero hn he hs hk hcan hrank htail hq i j l
  unfold slope at h
  rw [h, map_zero]

end OperatorSystem

/-- Vanishing of all contractions when the support contains the last index. -/
def WithTailContractions (n : ℕ) : Prop :=
  ∀ (s : OperatorSystem n) (k : ℕ), 2 ≤ n → s.Eligible → s.Normalized → k ≤ n - 1 →
    s.Canonical k 1 → s.quadraticRank = k + 1 → s.SupportContractionsVanish k

/-- The last-coefficient criterion on normalized eligible systems. -/
def WithTailCriterion (n : ℕ) : Prop :=
  ∀ s : OperatorSystem n, 2 ≤ n → s.Eligible → s.Normalized → s.TailCriterion

/-- If the support contains the last coordinate, the curvature is constant. -/
theorem withTail {n : ℕ}
    (htail : WithTailCriterion n) (hq : WithTailContractions n)
    {s : OperatorSystem n} {k : ℕ} (hn : 2 ≤ n) (he : s.Eligible)
    (hs : s.Normalized) (hk : k ≤ n - 1)
    (hcan : s.Canonical k 1)
    (hrank : s.quadraticRank = k + 1) :
    s.OmegaConstant :=
  OperatorSystem.omegaConstant_of_contractions hn he hs hk hcan hrank (htail s hn he hs)
    (hq s k hn he hs hk hcan hrank)

end

end MitterLean.CorankOnePolynomial
