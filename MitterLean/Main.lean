module

public import MitterLean.Normalization.Transport
public import MitterLean.Curvature.LastCoefficient
public import MitterLean.Support.FullVisible
public import MitterLean.Support.VisibleContractions
public import MitterLean.Dilation.Exclusion
public import MitterLean.Weighted.Exclusion

@[expose] public section

/-!
# Corank one for polynomial differential operators

The operator may have a potential retained after a gauge transformation.
The proof has two steps. A degree-two multiplier supplies a maximal
projection in normalized coordinates. All its possible supports force
constant curvature or a contradiction. This argument includes a visible
complement of dimension one.
-/

namespace MitterLean.CorankOnePolynomial

open OperatorSystem PolyWeyl PolyWeyl.WeylAlgebra

variable {n : ℕ}

/-- Extract a canonical system, preserving the linear and quadratic ranks. -/
theorem canonicalSystem (hn : 2 ≤ n) {s : OperatorSystem n} (hs : s.Eligible)
    {p : Poly n} (hp : PolyWeyl.WeylAlgebra.M p ∈ s.algebra) (hd : p.totalDegree = 2) :
    ∃ (u : OperatorSystem n) (k₁ k₂ : ℕ),
      u.Eligible ∧ u.Normalized ∧ k₁ ≤ n - 1 ∧ k₂ ≤ 1 ∧
      (k₁, k₂) ≠ (0, 0) ∧ u.Canonical k₁ k₂ ∧ u.quadraticRank = k₁ + k₂ := by
  obtain ⟨t, ht, hnorm, q, hq, hqd⟩ := alignLinearSpace hn s hs ⟨p, hp, hd⟩
  obtain ⟨c, b, B, hB, rfl⟩ := exists_symmetric_representation q hqd.le
  have hpos := quadraticRank_pos_of_degree_two hB hq hqd
  obtain ⟨A, P, shift, hA, hcross, hPs, hPi, hrange, hmax, hmem⟩ :=
    exists_maximal_projection hn hnorm
  obtain ⟨U, k₁, k₂, hU, hk₁, hk₂, hsum, hpoly⟩ :=
    ProjectionDiagonalization.diagonalizeProjection n A P shift hA hcross hPs hPi hrange
  obtain ⟨u, hu, hun, hsame, htransport⟩ := transportAlignedSystem hn t U shift ht hnorm hU
  have hcan : u.Canonical k₁ k₂ := by
    simpa only [Canonical, hpoly] using (htransport _).mp hmem
  refine ⟨u, k₁, k₂, hu, hun, hk₁, hk₂, ?_, hcan, hsame.trans (hmax.symm.trans hsum.symm)⟩
  intro h
  have h₁ : k₁ = 0 := congrArg Prod.fst h
  have h₂ : k₂ = 0 := congrArg Prod.snd h
  omega

/-- For a nonempty visible complement, split according to the two slopes
of the final column of the Wong matrix. -/
theorem constant_of_visible_complement {s : OperatorSystem n} {k : ℕ}
    (hn : 3 ≤ n) (he : s.Eligible) (hs : s.Normalized) (hk : 1 ≤ k)
    (hkn : k ≤ n - 2) (hc : s.Canonical k 0) (hr : s.quadraticRank = k) :
    s.OmegaConstant := by
  classical
  have ht : WithTailCriterion n := fun _ h e h' => tailCriterion e.1 h' h
  obtain ⟨hsupp, hvis, G, d, htail, hsym, hconst⟩ :=
    complementForms_of_criterion ht hn he hs hk hkn hc hr
  have hG : G = 0 := visible_slope_zero hn he hs hk hkn hc hr hsupp htail
  by_cases hd : d = 0
  · exact hconst hG hd
  · exact (exclude_pure_tail_slope hn he hs hk hkn hc hr hsupp hvis htail hsym hG hd).elim

/-- Exclude each possible nonzero support of a maximal quadratic multiplier. -/
theorem noCanonicalSystem (hn : 2 ≤ n) {s : OperatorSystem n} {k b : ℕ}
    (he : s.Eligible) (hs : s.Normalized) (hk : k ≤ n - 1) (hb : b ≤ 1)
    (hne : (k, b) ≠ (0, 0)) (hc : s.Canonical k b) (hr : s.quadraticRank = k+b) :
    False := by
  apply canonicalNotAffine hn hne hc
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (fun h => hne (by rw [h]))
    have hΩ : s.OmegaConstant := by
      by_cases hfull : k = n - 1
      · subst k
        exact fullVisible_polynomial hn he hs hc (tailCriterion he.1 hs hn)
      · exact constant_of_visible_complement (by omega) he hs hk1 (by omega) hc hr
    exact CorankOneVisibleSupport.visibleSupportExclusion hn s k he hs hΩ hk1 hk hc hr
  · have ht : WithTailCriterion n := fun _ h e h' => tailCriterion e.1 h' h
    have hΩ := withTail_of_criterion ht hn he hs hk hc hr
    exact CorankOneConstantCurvature.allAffine_of_canonical_tail hn he hs hΩ hk hc

/-- Every polynomial multiplier in a finite-dimensional estimation algebra
of linear rank n − 1 has total degree at most one. -/
theorem strongMitterOperator (n : ℕ) : StrongMitterOperator n := by
  intro hn s hs p hp
  have hle := degree_le_two hs.1 hp
  by_contra! h
  obtain ⟨u, k, b, he, hnorm, hk, hb, hne, hc, hr⟩ :=
    canonicalSystem hn hs hp (by omega)
  exact noCanonicalSystem hn he hnorm hk hb hne hc hr

/-- Specialization to the potential calculated directly from polynomial data. -/
theorem strongMitterPolynomial (n : ℕ) : StrongMitterPolynomial n := by
  intro hn s hs
  exact strongMitterOperator n hn s.asOperatorSystem hs

/-- The statement with the hypotheses and conclusion written out. -/
theorem multiplier_degree_le_one (hn : 2 ≤ n) (s : PolynomialSystem n)
    (hfin : Module.Finite ℝ s.algebra) (hr : Module.finrank ℝ s.linearSpace = n - 1)
    (p : Poly n) (hp : PolyWeyl.WeylAlgebra.M p ∈ s.algebra) : p.totalDegree ≤ 1 :=
  strongMitterPolynomial n hn s ⟨hfin, hr⟩ p hp

/-- The observation statement follows by applying the result to the generators. -/
theorem affineObservations (hn : 2 ≤ n) (s : PolynomialSystem n) (he : s.Eligible)
    (j : Fin s.observationCount) : (s.observation j).totalDegree ≤ 1 :=
  PolynomialSystem.observation_degree_le_one (strongMitterPolynomial n hn s he) j

end MitterLean.CorankOnePolynomial
