module

public import MitterLean.Energy.Bound
public import MitterLean.Normalization.CanonicalProjection
public import MitterLean.Normalization.QuadraticPart
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Polynomial data and polynomial differential operators

`PolynomialSystem` supplies a drift and observations. `OperatorSystem`
also carries a potential, either given by the original formula or
satisfying the estimate from Appendix A. This allows a gauge to change
the drift while fixing the potential. The remainder defines the two
ranks, the canonical form and the statements used by the polynomial proof.
-/

open scoped BigOperators

namespace MitterLean.CorankOnePolynomial

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

/-- Drift and observations of a unit-diffusion system in the polynomial model. -/
structure PolynomialSystem (n : ℕ) where
  observationCount : ℕ
  drift : Fin n → Poly n
  observation : Fin observationCount → Poly n

namespace PolynomialSystem

variable {n : ℕ}

noncomputable def eta (s : PolynomialSystem n) : Poly n :=
  (∑ i, (pderiv i (s.drift i) + s.drift i ^ 2)) + ∑ j, s.observation j ^ 2

end PolynomialSystem

/-- Polynomial differential operators with a separately transported potential.
The original polynomial data satisfy the first alternative. A smooth
system reduced by a gauge satisfies the second by the test-function bound. -/
structure OperatorSystem (n : ℕ) extends PolynomialSystem n where
  eta : Poly n
  source : eta = toPolynomialSystem.eta ∨
    Energy.BallBound (fun x => eval x (eta - ∑ j, observation j ^ 2))

namespace OperatorSystem

noncomputable abbrev Op (n : ℕ) := WeylAlgebra (Fin n) ℝ

variable {n : ℕ}

noncomputable def generator (s : OperatorSystem n) : WeylAlgebra (Fin n) ℝ :=
  L₀ s.drift s.eta

noncomputable def algebra (s : OperatorSystem n) : LieSubalgebra ℝ (WeylAlgebra (Fin n) ℝ) :=
  estimationAlgebra s.drift s.eta (Set.range s.observation)

theorem generator_mem (s : OperatorSystem n) : s.generator ∈ s.algebra :=
  LieSubalgebra.subset_lieSpan (Set.mem_insert _ _)

theorem observation_mem (s : OperatorSystem n) (j : Fin s.observationCount) :
    M (s.observation j) ∈ s.algebra :=
  LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem _ ⟨_, ⟨j, rfl⟩, rfl⟩)

def FiniteDimensional (s : OperatorSystem n) : Prop := Module.Finite ℝ s.algebra

/-- The homogeneous linear polynomials whose multiplication operators belong to E. -/
noncomputable def linearSpace (s : OperatorSystem n) : Submodule ℝ (Poly n) :=
  homogeneousSubmodule (Fin n) ℝ 1 ⊓
    s.algebra.toSubmodule.comap (MAlgHom (σ := Fin n) (R := ℝ)).toLinearMap

noncomputable def linearRank (s : OperatorSystem n) : ℕ := Module.finrank ℝ s.linearSpace

def Eligible (s : OperatorSystem n) : Prop := s.FiniteDimensional ∧ s.linearRank = n - 1

def AllAffine (s : OperatorSystem n) : Prop :=
  ∀ p : Poly n, M p ∈ s.algebra → p.totalDegree ≤ 1

theorem observation_degree_le_one {s : OperatorSystem n} (ha : s.AllAffine)
    (j : Fin s.observationCount) : (s.observation j).totalDegree ≤ 1 :=
  ha _ (s.observation_mem j)

def Normalized (s : OperatorSystem n) : Prop :=
  s.linearSpace = Submodule.span ℝ (X '' {i : Fin n | i.val < n - 1})

def OmegaConstant (s : OperatorSystem n) : Prop :=
  ∀ i j, ∃ c : ℝ, ω s.drift i j = C c

/-- The largest rank of a symmetric quadratic coefficient matrix of a degree-at-most-two
multiplier. The displayed expression uses the convention `c + bᵀx + xᵀAx`. -/
noncomputable def quadraticRank (s : OperatorSystem n) : ℕ :=
  sSup {r : ℕ | ∃ (c : ℝ) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
    A.IsSymm ∧ A.rank = r ∧ M ((C c + ∑ i, C (b i) * X i) +
      ∑ i, ∑ j, C (A i j) * (X i * X j)) ∈ s.algebra}

/-- The first k₁ coordinate squares and k₂ times the last coordinate square. -/
noncomputable def canonicalPolynomial (n k₁ k₂ : ℕ) : Poly n :=
  ∑ i : Fin n, C ((if i.val < k₁ then 1 else 0) +
    (if i.val = n - 1 then (k₂ : ℝ) else 0)) * X i ^ 2

def Canonical (s : OperatorSystem n) (k₁ k₂ : ℕ) : Prop :=
  M (canonicalPolynomial n k₁ k₂) ∈ s.algebra

theorem degree_le_two {s : OperatorSystem n} (hf : s.FiniteDimensional)
    {p : Poly n} (hp : M p ∈ s.algebra) : p.totalDegree ≤ 2 := by
  by_contra hn
  exact polynomial_ocone_infinite_dim s.generator_mem hp (by omega) hf

theorem cross_eq_zero {s : OperatorSystem n} (hs : s.Normalized)
    (c : ℝ) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hp : M ((C c + ∑ i, C (b i) * X i) +
      ∑ i, ∑ j, C (A i j) * (X i * X j)) ∈ s.algebra)
    (i j : Fin n) (hi : i.val < n - 1) (hj : n - 1 ≤ j.val) : A i j = 0 := by
  apply cross_eq_zero_of_linear_space s.generator_mem _ _ c b A
    (fun i j => (congrFun (congrFun hA i) j).symm) hp i j hi hj
  · intro k hk
    have hx : X k ∈ s.linearSpace := by
      rw [hs]
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    exact hx.2
  · intro p hh hm
    rw [← hs]
    exact ⟨hh, hm⟩

private theorem affineQuadratic_eq_sum (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (c : ℝ) :
    CanonicalProjection.affineQuadratic A b c =
      (C c + ∑ i, C (b i) * X i) + ∑ i, ∑ j, C (A i j) * (X i * X j) := by
  simp [CanonicalProjection.affineQuadratic, CanonicalProjection.quadratic,
    CanonicalProjection.coordinates, Algebra.smul_def]
  ac_rfl

private theorem quadratic_single (i j : Fin n) (a : ℝ) :
    CanonicalProjection.quadratic 0 (Matrix.single i j a) =
      C a * (X i * X j) := by
  classical
  simp [CanonicalProjection.quadratic, CanonicalProjection.coordinates,
    Matrix.single_apply, Algebra.smul_def, ite_and, apply_ite]

theorem exists_symmetric_representation (p : Poly n) (hd : p.totalDegree ≤ 2) :
    ∃ (c : ℝ) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      A.IsSymm ∧ p = CanonicalProjection.affineQuadratic A b c := by
  classical
  let represented (q : Poly n) := ∃ (c : ℝ) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
    A.IsSymm ∧ q = CanonicalProjection.affineQuadratic A b c
  have hzero : represented 0 :=
    ⟨0, 0, 0, by simp [Matrix.IsSymm], by simp [affineQuadratic_eq_sum]⟩
  have hadd {q r : Poly n} (hq : represented q) (hr : represented r) : represented (q + r) := by
    obtain ⟨c, b, A, hA, rfl⟩ := hq
    obtain ⟨d, e, B, hB, rfl⟩ := hr
    refine ⟨c + d, b + e, A + B, hA.add hB, ?_⟩
    simp only [CanonicalProjection.affineQuadratic, map_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    ac_rfl
  change represented p
  have hmon (m : Fin n →₀ ℕ) (hm : m ∈ p.support) : represented (monomial m (p.coeff m)) := by
    let a := p.coeff m
    have hcard : m.toMultiset.card ≤ 2 := by
      rw [Finsupp.card_toMultiset]
      exact (le_totalDegree hm).trans hd
    change represented (monomial m a)
    by_cases h0 : m.toMultiset.card = 0
    · have he : m = 0 := by
        simpa [Multiset.toFinsupp_zero] using
          congrArg Multiset.toFinsupp (Multiset.card_eq_zero.mp h0)
      exact ⟨a, 0, 0, by simp [Matrix.IsSymm], by simp [he, ← C_apply, affineQuadratic_eq_sum]⟩
    by_cases h1 : m.toMultiset.card = 1
    · obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp h1
      have he : m = Finsupp.single i 1 := by simpa using congrArg Multiset.toFinsupp hi
      refine ⟨0, Pi.single i a, 0, by simp [Matrix.IsSymm], ?_⟩
      simp [he, ← C_mul_X_eq_monomial, affineQuadratic_eq_sum, Pi.single_apply,
        apply_ite, Finset.sum_ite_eq']
    · obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp (show m.toMultiset.card = 2 by omega)
      have he : m = Finsupp.single i 1 + Finsupp.single j 1 := by
        have hij' : m.toMultiset = ({i} : Multiset (Fin n)) + {j} := hij
        conv_rhs => rw [← Multiset.toFinsupp_singleton i, ← Multiset.toFinsupp_singleton j,
          ← Multiset.toFinsupp_add, ← hij']
        exact (Multiset.toFinsupp.apply_symm_apply m).symm
      refine ⟨0, 0, Matrix.single i j (a / 2) + Matrix.single j i (a / 2), ?_, ?_⟩
      · simp [Matrix.IsSymm, Matrix.transpose_add, add_comm]
      · rw [he, monomial_add_single]
        simp [CanonicalProjection.affineQuadratic, quadratic_single, ← C_mul_X_eq_monomial,
          map_add]
        calc
          _ = (C (a / 2) + C (a / 2)) * (X i * X j) := by
            rw [← map_add, show a / 2 + a / 2 = a by ring, mul_assoc]
          _ = _ := by ring
  have hsum (S : Finset (Fin n →₀ ℕ)) (hS : S ⊆ p.support) :
      represented (∑ m ∈ S, monomial m (p.coeff m)) := by
    induction S using Finset.induction_on with
    | empty => simpa using hzero
    | insert m S hm ih =>
      rw [Finset.sum_insert hm]
      exact hadd (hmon m (hS (Finset.mem_insert_self m S)))
        (ih fun _ hk => hS (Finset.mem_insert_of_mem hk))
  exact p.as_sum.symm ▸ hsum p.support (fun _ hm => hm)

private theorem rank_bounded (s : OperatorSystem n) :
    BddAbove {r : ℕ | ∃ (c : ℝ) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      A.IsSymm ∧ A.rank = r ∧ M (CanonicalProjection.affineQuadratic A b c) ∈ s.algebra} := by
  refine ⟨n, ?_⟩
  rintro r ⟨_, _, A, _, rfl, _⟩
  simpa using A.rank_le_card_width

theorem exists_maximal_quadratic (s : OperatorSystem n) :
    ∃ (c : ℝ) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      A.IsSymm ∧ A.rank = s.quadraticRank ∧
        M (CanonicalProjection.affineQuadratic A b c) ∈ s.algebra := by
  simp only [quadraticRank, ← affineQuadratic_eq_sum]
  let ranks := {r : ℕ | ∃ (c : ℝ) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
    A.IsSymm ∧ A.rank = r ∧ M (CanonicalProjection.affineQuadratic A b c) ∈ s.algebra}
  change sSup ranks ∈ ranks
  refine Set.Nonempty.csSup_mem ?_ (rank_bounded s).finite
  exact ⟨0, 0, 0, 0, by simp [Matrix.IsSymm], by simp,
    by simp [affineQuadratic_eq_sum, M_zero]⟩

theorem quadraticRank_pos_of_degree_two {s : OperatorSystem n}
    {c : ℝ} {b : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hp : M (CanonicalProjection.affineQuadratic A b c) ∈ s.algebra)
    (hd : (CanonicalProjection.affineQuadratic A b c).totalDegree = 2) :
    0 < s.quadraticRank := by
  have hne : A ≠ 0 := by
    intro h
    subst A
    have hle : (C c + ∑ i, C (b i) * X i : Poly n).totalDegree ≤ 1 := by
      simpa [OrthogonalNormalization.affine, add_comm] using
        OrthogonalNormalization.totalDegree_affine_le b c
    simp [affineQuadratic_eq_sum] at hd
    omega
  have hr : 0 < A.rank := by
    by_contra! h
    have hrange : LinearMap.range A.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    apply hne
    apply Matrix.mulVec_injective
    funext v
    have hv := LinearMap.mem_range_self A.mulVecLin v
    rw [hrange, Submodule.mem_bot] at hv
    simpa using hv
  apply hr.trans_le
  simpa only [quadraticRank, ← affineQuadratic_eq_sum] using
    le_csSup (rank_bounded s) (show A.rank ∈ _ from ⟨c, b, A, hA, rfl, hp⟩)

theorem exists_maximal_projection {s : OperatorSystem n} (hn : 2 ≤ n)
    (hs : s.Normalized) :
    ∃ (A P : Matrix (Fin n) (Fin n) ℝ) (shift : Fin n → ℝ),
      A.IsSymm ∧ (∀ i j, i.val < n - 1 → n - 1 ≤ j.val → A i j = 0) ∧
      P.IsSymm ∧ P * P = P ∧ Set.range P.mulVec = Set.range A.mulVec ∧
      P.rank = s.quadraticRank ∧ M (CanonicalProjection.quadratic shift P) ∈ s.algebra := by
  obtain ⟨c, b, A, hA, hmax, hp⟩ := s.exists_maximal_quadratic
  let i : Fin n := ⟨0, by omega⟩
  have hi : i.val < n - 1 := by dsimp [i]; omega
  have hx : X i ∈ s.linearSpace := by
    rw [hs]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hone := one_mem_of_X_mem s.generator_mem hx.2
  obtain ⟨shift, hshift⟩ := CanonicalProjection.exists_center A hA b
  obtain ⟨P, hPs, hPi, hPr, hPm⟩ :=
    CanonicalProjection.exists_projection_quadratic_mem_of_lie s.generator_mem hone
      A hA b shift c hshift hp
  exact ⟨A, P, shift, hA, fun i j hi hj =>
    cross_eq_zero hs c b A hA (affineQuadratic_eq_sum A b c ▸ hp) i j hi hj,
    hPs, hPi, hPr, (CanonicalProjection.rank_eq_of_mulVec_range_eq P A hPr).trans hmax, hPm⟩

private theorem canonicalCoeff (i : Fin n) (k₁ k₂ : ℕ) :
    (canonicalPolynomial n k₁ k₂).coeff (Finsupp.single i 2) =
      (if i.val < k₁ then 1 else 0) + (if i.val = n - 1 then (k₂ : ℝ) else 0) := by
  classical
  simp only [canonicalPolynomial, coeff_sum, coeff_C_mul, coeff_X_pow,
    Finsupp.single_eq_single_iff]
  simp [mul_ite]

theorem canonicalNotAffine {s : OperatorSystem n} {k₁ k₂ : ℕ} (hn : 2 ≤ n)
    (hne : (k₁, k₂) ≠ (0, 0)) (hp : s.Canonical k₁ k₂) :
    ¬ s.AllAffine := by
  intro ha
  have hdeg := ha _ hp
  have hcoeff (i : Fin n) :
      (canonicalPolynomial n k₁ k₂).coeff (Finsupp.single i 2) = 0 := by
    by_contra h
    have hle := le_totalDegree (mem_support_iff.mpr h)
    simp [Finsupp.sum_single_index] at hle
    omega
  by_cases hk : k₁ = 0
  · have hk₂ : k₂ ≠ 0 := by
      intro hz
      exact hne (by simp [hk, hz])
    let i : Fin n := ⟨n - 1, by omega⟩
    simpa [canonicalCoeff, i, hk, hk₂] using hcoeff i
  · let i : Fin n := ⟨0, by omega⟩
    have hlt : 0 < k₁ := by omega
    have hlast : 0 ≠ n - 1 := by omega
    simpa [canonicalCoeff, i, hlt, hlast] using hcoeff i

end OperatorSystem

namespace PolynomialSystem

variable {n : ℕ}

noncomputable def asOperatorSystem (s : PolynomialSystem n) : OperatorSystem n :=
  ⟨s, s.eta, Or.inl rfl⟩

noncomputable def generator (s : PolynomialSystem n) := s.asOperatorSystem.generator

noncomputable def algebra (s : PolynomialSystem n) := s.asOperatorSystem.algebra

theorem generator_mem (s : PolynomialSystem n) : s.generator ∈ s.algebra :=
  s.asOperatorSystem.generator_mem

theorem observation_mem (s : PolynomialSystem n) (j : Fin s.observationCount) :
    M (s.observation j) ∈ s.algebra := s.asOperatorSystem.observation_mem j

def FiniteDimensional (s : PolynomialSystem n) : Prop := Module.Finite ℝ s.algebra

noncomputable def linearSpace (s : PolynomialSystem n) := s.asOperatorSystem.linearSpace

noncomputable def linearRank (s : PolynomialSystem n) : ℕ := Module.finrank ℝ s.linearSpace

def Eligible (s : PolynomialSystem n) : Prop := s.FiniteDimensional ∧ s.linearRank = n - 1

def AllAffine (s : PolynomialSystem n) : Prop :=
  ∀ p : Poly n, M p ∈ s.algebra → p.totalDegree ≤ 1

theorem observation_degree_le_one {s : PolynomialSystem n} (ha : s.AllAffine)
    (j : Fin s.observationCount) : (s.observation j).totalDegree ≤ 1 :=
  ha _ (s.observation_mem j)

end PolynomialSystem

/-- The corank-one statement for the polynomial operator after a gauge change. -/
def StrongMitterOperator (n : ℕ) : Prop :=
  2 ≤ n → ∀ s : OperatorSystem n, s.Eligible → s.AllAffine

/-- The strong corank-one Mitter statement for unit diffusion and polynomial coefficients. -/
def StrongMitterPolynomial (n : ℕ) : Prop :=
  2 ≤ n → ∀ s : PolynomialSystem n, s.Eligible → s.AllAffine

/-- Initial orthogonal alignment, retaining a degree-two multiplier. -/
def AlignLinearSpace (n : ℕ) : Prop :=
  ∀ s : OperatorSystem n, s.Eligible →
    (∃ p : Poly n, M p ∈ s.algebra ∧ p.totalDegree = 2) →
    ∃ t : OperatorSystem n, t.Eligible ∧ t.Normalized ∧
      ∃ q : Poly n, M q ∈ t.algebra ∧ q.totalDegree = 2

/-- A block-preserving orthogonal change for the visible coordinates and the last one. -/
def PreservesVisible (U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
    ∀ i j, i.val < n - 1 → n - 1 ≤ j.val → U i j = 0 ∧ U j i = 0

/-- Ordered diagonalization of a centered projection with visible and tail blocks. -/
def DiagonalizeProjection (n : ℕ) : Prop :=
  ∀ (A P : Matrix (Fin n) (Fin n) ℝ) (shift : Fin n → ℝ),
    A.IsSymm → (∀ i j, i.val < n - 1 → n - 1 ≤ j.val → A i j = 0) →
    P.IsSymm → P * P = P → Set.range P.mulVec = Set.range A.mulVec →
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (k₁ k₂ : ℕ),
      PreservesVisible U ∧ k₁ ≤ n - 1 ∧ k₂ ≤ 1 ∧ k₁ + k₂ = P.rank ∧
        OrthogonalNormalization.affineSubst U (-shift) (CanonicalProjection.quadratic shift P) =
          OperatorSystem.canonicalPolynomial n k₁ k₂

/-- Transport of multiplier membership and ranks under a visible-block coordinate change. -/
def TransportAlignedSystem (n : ℕ) : Prop :=
  ∀ (s : OperatorSystem n) (U : Matrix (Fin n) (Fin n) ℝ) (shift : Fin n → ℝ),
    s.Eligible → s.Normalized → PreservesVisible U →
    ∃ t : OperatorSystem n, t.Eligible ∧ t.Normalized ∧ t.quadraticRank = s.quadraticRank ∧
      ∀ q : Poly n, M q ∈ s.algebra ↔
        M (OrthogonalNormalization.affineSubst U (-shift) q) ∈ t.algebra

end MitterLean.CorankOnePolynomial
