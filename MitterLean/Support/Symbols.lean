module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Algebraic Cores of General-Dimension Family B (the small complement case)

Formalizes for arbitrary dimension `n : ℕ` (with coordinate indices in `Fin n`) the two pure
algebraic/combinatorial cores of the curvature argument:

* **Part 1**: Given an affine Wong matrix
  `ω : Fin n → Fin n → MvPolynomial (Fin n) R` satisfying antisymmetry (`ω i j = -ω j i`),
  the cyclic closedness condition (`∂_k ω_{ij} + ∂_i ω_{jk} + ∂_j ω_{ki} = 0`), vanishing
  quadratic contraction on a support `S : Finset (Fin n)`
  (`homogeneousComponent 2 (∑ i ∈ S, X i * ω i j) = 0`), and `|Sᶜ| ≤ 1`, all linear slopes
  vanish (`T i j k = 0`) and `ω` is constant (`ω i j = C (c i j)`).
* **Part 2**: For the Family VI principal-symbol recursion on phase
  space `(x, ξ)` (`MvPolynomial (Fin n ⊕ Fin n) R`) with `p_{L₀} = (1/2) |ξ|²` and
  `p_U = F(x) ξ_a`, where `F` is a quadratic polynomial whose real symmetric Hessian `H ≠ 0`
  satisfies `H e_a = 0`, the Poisson-bracket candidate symbol sequence
  `w₁ = {p_{L₀}, p_U}`, `w₂ = {p_{L₀}, w₁}`, `w_{m+1} = {w_m, w₁}` satisfies the closed form
  `w_{k+2} = 2^k ξ_a^{k+1} (ξᵀ H^{k+1} ξ)`, is nonzero at every step (together with `w₁ ≠ 0`),
  has homogeneous degree `k + 3`, and is linearly independent over `R`.

-/

namespace MitterLean.SupportSymbols

open MvPolynomial
open scoped BigOperators Matrix

section Helpers

lemma single_add_single_eq_iff {ι : Type*} [DecidableEq ι] (i k i' k' : ι) :
    Finsupp.single i (1 : ℕ) + Finsupp.single k 1 =
      Finsupp.single i' 1 + Finsupp.single k' 1 ↔
      (i = i' ∧ k = k') ∨ (i = k' ∧ k = i') := by
  constructor
  · intro h
    have hi : (Finsupp.single i (1 : ℕ) + Finsupp.single k 1 : ι →₀ ℕ) i =
        (Finsupp.single i' (1 : ℕ) + Finsupp.single k' 1 : ι →₀ ℕ) i :=
      congrArg (fun f : ι →₀ ℕ => f i) h
    simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at hi
    by_cases h1 : i' = i
    · left
      refine ⟨h1.symm, ?_⟩
      subst h1
      have hk : Finsupp.single k (1 : ℕ) = Finsupp.single k' 1 := add_left_cancel h
      have hk' := congrArg (fun f : ι →₀ ℕ => f k) hk
      simp only [Finsupp.single_apply, ite_true] at hk'
      exact (by simpa using hk' : k' = k).symm
    · right
      have h2 : k' = i := by
        by_contra h2
        simp [h1, h2] at hi
      refine ⟨h2.symm, ?_⟩
      subst h2
      rw [add_comm (Finsupp.single i' (1 : ℕ)) (Finsupp.single k' 1)] at h
      have hk : Finsupp.single k (1 : ℕ) = Finsupp.single i' 1 := add_left_cancel h
      have hk' := congrArg (fun f : ι →₀ ℕ => f k) hk
      simp only [Finsupp.single_apply, ite_true] at hk'
      exact (by simpa using hk' : i' = k).symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

lemma C_mul_X_mul_X_eq_monomial {ι R : Type*} [CommSemiring R] (c : R) (i k : ι) :
    (C c : MvPolynomial ι R) * X i * X k =
      monomial (Finsupp.single i 1 + Finsupp.single k 1) c := by
  rw [← monomial_zero', X, X, monomial_mul_monomial, monomial_mul_monomial,
    zero_add, mul_one, mul_one]

lemma eq_of_not_mem_of_card_sdiff_le_one {n : ℕ} {S : Finset (Fin n)}
    (h_comp : (Finset.univ \ S).card ≤ 1) {a b : Fin n} (ha : a ∉ S) (hb : b ∉ S) :
    a = b := by
  have ha' : a ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
  have hb' : b ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
  exact Finset.card_le_one.mp h_comp a ha' b hb'

lemma isHomogeneous_C_mul_X_mul_X {ι R : Type*} [CommSemiring R] (r : R) (i k : ι) :
    IsHomogeneous ((C r : MvPolynomial ι R) * X i * X k) 2 := by
  have h1 : IsHomogeneous ((C r : MvPolynomial ι R) * X i) 1 := by
    simpa using (isHomogeneous_C ι r).mul (isHomogeneous_X R i)
  simpa using h1.mul (isHomogeneous_X R k)

lemma homogeneousComponent_of_isHomogeneous {ι R : Type*} [CommSemiring R]
    {p : MvPolynomial ι R} {d₁ d₂ : ℕ} (hp : IsHomogeneous p d₁) :
    homogeneousComponent d₂ p = if d₁ = d₂ then p else 0 := by
  ext m
  rw [coeff_homogeneousComponent]
  by_cases h : d₁ = d₂
  · subst h
    simp only [ite_true]
    by_cases hm : p.coeff m = 0
    · simp [hm]
    · have hdeg : Finsupp.degree m = d₁ := by
        rw [Finsupp.degree_eq_weight_one]
        exact hp hm
      simp [hdeg]
  · simp only [h, ite_false, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hdeg
    · by_contra hne
      have h1 : Finsupp.degree m = d₁ := by
        rw [Finsupp.degree_eq_weight_one]
        exact hp hne
      exact h (h1.symm.trans hdeg)
    · rfl

lemma linearIndependent_of_isHomogeneous {ι R : Type*} [Field R]
    {f : ℕ → MvPolynomial ι R} {d : ℕ → ℕ}
    (hd : Function.Injective d)
    (hhom : ∀ k, IsHomogeneous (f k) (d k))
    (hne : ∀ k, f k ≠ 0) :
    LinearIndependent R f := by
  rw [linearIndependent_iff']
  intro s c hsum k hk
  have hcomp := congrArg (homogeneousComponent (d k)) hsum
  rw [map_zero, map_sum] at hcomp
  have hterm : ∀ j ∈ s,
      homogeneousComponent (d k) (c j • f j) = if j = k then c k • f k else 0 := by
    intro j _
    rw [LinearMap.map_smul, homogeneousComponent_of_isHomogeneous (hhom j)]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne_d : d j ≠ d k := fun h => hjk (hd h)
      simp [hjk, hne_d]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s k] at hcomp
  simp only [hk, ite_true] at hcomp
  exact (smul_eq_zero.mp hcomp).resolve_right (hne k)

lemma isSymm_apply {n : ℕ} {R : Type*} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsSymm) (i j : Fin n) : A j i = A i j := by
  simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) hA

end Helpers

/-! ## Part 1: Contraction Vanishing + Cyclic Condition + `|Sᶜ| ≤ 1` Implies Constant `Ω` -/

section PartADefs

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Affine polynomial entry `c + ∑ k, t k * X k` in `MvPolynomial (Fin n) R`. -/
noncomputable def affineEntry (c : R) (t : Fin n → R) : MvPolynomial (Fin n) R :=
  C c + ∑ k : Fin n, C (t k) * X k

/-- Support contraction `B_j = ∑ i ∈ S, X i * ω i j`. -/
noncomputable def contraction (S : Finset (Fin n))
    (ω : Fin n → Fin n → MvPolynomial (Fin n) R) (j : Fin n) : MvPolynomial (Fin n) R :=
  ∑ i ∈ S, X i * ω i j

/-- Explicit quadratic part `q_j = ∑ i ∈ S, ∑ k, T i j k * X i * X k` of the contraction `B_j`. -/
noncomputable def contractionQuad (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R)
    (j : Fin n) : MvPolynomial (Fin n) R :=
  ∑ i ∈ S, ∑ k : Fin n, C (T i j k) * X i * X k

lemma pderiv_affineEntry (c : R) (t : Fin n → R) (k : Fin n) :
    pderiv k (affineEntry c t) = C (t k) := by
  unfold affineEntry
  simp [pderiv_X, Pi.single_apply]

lemma isHomogeneous_contractionQuad (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R)
    (j : Fin n) : IsHomogeneous (contractionQuad S T j) 2 := by
  unfold contractionQuad
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  refine IsHomogeneous.sum _ _ _ fun k _ => ?_
  exact isHomogeneous_C_mul_X_mul_X (T i j k) i k

lemma homogeneousComponent_two_contraction (S : Finset (Fin n))
    (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R) (j : Fin n) :
    homogeneousComponent 2
      (contraction S (fun i l => affineEntry (c i l) (T i l)) j) =
      contractionQuad S T j := by
  have hexp :
      contraction S (fun i l => affineEntry (c i l) (T i l)) j =
        (∑ i ∈ S, C (c i j) * X i) + contractionQuad S T j := by
    unfold contraction affineEntry contractionQuad
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum, mul_comm (X i) (C (c i j))]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hexp, map_add]
  have hlin : IsHomogeneous (∑ i ∈ S, (C (c i j) : MvPolynomial (Fin n) R) * X i) 1 := by
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa using (isHomogeneous_C (Fin n) (c i j)).mul (isHomogeneous_X R i)
  rw [homogeneousComponent_of_isHomogeneous hlin,
      homogeneousComponent_of_isHomogeneous (isHomogeneous_contractionQuad S T j)]
  simp

lemma coeff_contractionQuad_mem_not_mem (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R)
    (j : Fin n) {i k : Fin n} (hi : i ∈ S) (hk : k ∉ S) :
    (contractionQuad S T j).coeff (Finsupp.single i 1 + Finsupp.single k 1) = T i j k := by
  unfold contractionQuad
  simp_rw [C_mul_X_mul_X_eq_monomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      refine ite_eq_right_iff.mpr fun h => ?_
      rw [single_add_single_eq_iff] at h
      rcases h with ⟨_, hkk⟩ | ⟨hik, _⟩
      · exact absurd hkk hk'
      · exact absurd (hik ▸ hi) hk
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro i' hi' hii'
    refine Finset.sum_eq_zero fun k' _ => ?_
    refine ite_eq_right_iff.mpr fun h => ?_
    rw [single_add_single_eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hii'
    · exact absurd (h1 ▸ hi') hk
  · intro h; exact absurd hi h

lemma coeff_contractionQuad_mem_mem (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R)
    (j : Fin n) {i k : Fin n} (hi : i ∈ S) (hk : k ∈ S) :
    (contractionQuad S T j).coeff (Finsupp.single i 1 + Finsupp.single k 1) =
      if i = k then T i j i else T i j k + T k j i := by
  unfold contractionQuad
  simp_rw [C_mul_X_mul_X_eq_monomial, coeff_sum, coeff_monomial]
  by_cases hik : i = k
  · subst hik
    simp only [ite_true]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k' _ hk'
        refine ite_eq_right_iff.mpr fun h => ?_
        rw [single_add_single_eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact absurd h2 hk'
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro i' _ hii'
      refine Finset.sum_eq_zero fun k' _ => ?_
      refine ite_eq_right_iff.mpr fun h => ?_
      rw [single_add_single_eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 hii'
    · intro h; exact absurd hi h
  · simp only [hik, ite_false]
    have hsplit :
        (∑ i' ∈ S, ∑ k' : Fin n,
            if Finsupp.single i' (1 : ℕ) + Finsupp.single k' 1 =
                Finsupp.single i 1 + Finsupp.single k 1 then T i' j k' else 0) =
          (∑ k' : Fin n,
            if Finsupp.single i (1 : ℕ) + Finsupp.single k' 1 =
                Finsupp.single i 1 + Finsupp.single k 1 then T i j k' else 0) +
          (∑ k' : Fin n,
            if Finsupp.single k (1 : ℕ) + Finsupp.single k' 1 =
                Finsupp.single i 1 + Finsupp.single k 1 then T k j k' else 0) := by
      have hsub : ({i, k} : Finset (Fin n)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hik]
      · intro i' _ hi'
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
        refine Finset.sum_eq_zero fun k' _ => ?_
        refine ite_eq_right_iff.mpr fun h => ?_
        rw [single_add_single_eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hi'.1
        · exact absurd h1 hi'.2
    rw [hsplit]
    congr 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        refine ite_eq_right_iff.mpr fun h => ?_
        rw [single_add_single_eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact absurd h2 hk'
        · exact absurd h1 hik
      · intro h; exact absurd (Finset.mem_univ k) h
    · rw [Finset.sum_eq_single i]
      · simp [add_comm]
      · intro k' _ hk'
        refine ite_eq_right_iff.mpr fun h => ?_
        rw [single_add_single_eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1.symm hik
        · exact absurd h2 hk'
      · intro h; exact absurd (Finset.mem_univ i) h

end PartADefs

section PartA

variable {n : ℕ} {R : Type*} [Field R] [CharZero R]

private lemma eq_zero_of_two_mul {x : R} (h : (2 : R) * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left (by norm_num)

private lemma eq_zero_of_three_mul {x : R} (h : (3 : R) * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- Pure 3-tensor core of the cyclic identity:
If `T i j k = ∂_k ω_{ij}` is antisymmetric in `(i, j)`, satisfies the cyclic closedness identity,
and satisfies the support-contraction relations on `S` with `|Sᶜ| ≤ 1`, then `T = 0`. -/
theorem slope_eq_zero_of_contraction_zero
    (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R)
    (h_antisym : ∀ i j k, T i j k = -T j i k)
    (h_cyclic : ∀ i j k, T i j k + T j k i + T k i j = 0)
    (h_sym_SS : ∀ i ∈ S, ∀ k ∈ S, ∀ j, T i j k + T k j i = 0)
    (h_cross_S : ∀ i ∈ S, ∀ k ∉ S, ∀ j, T i j k = 0)
    (h_comp : (Finset.univ \ S).card ≤ 1) :
    ∀ i j k, T i j k = 0 := by
  have h_SSS : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, T i j k = 0 := by
    intro i hi j hj k hk
    have h1 : T j k i = T i j k := by
      have ha := h_antisym j k i
      have hs := h_sym_SS i hi k hk j
      linear_combination ha - hs
    have h2 : T k i j = T i j k := by
      have ha := h_antisym k i j
      have hs := h_sym_SS i hi j hj k
      linear_combination ha - hs + h1
    have hc := h_cyclic i j k
    apply eq_zero_of_three_mul
    linear_combination hc - h1 - h2
  have h_ScS : ∀ i ∈ S, ∀ j ∉ S, ∀ k ∈ S, T i j k = 0 := by
    intro i hi j hj k hk
    have hc := h_cyclic i j k
    have hzero : T k i j = 0 := h_cross_S k hk j hj i
    have ha := h_antisym j k i
    have hs := h_sym_SS i hi k hk j
    apply eq_zero_of_two_mul
    linear_combination hc - hzero - ha + hs
  intro i j k
  by_cases hi : i ∈ S
  · by_cases hk : k ∈ S
    · by_cases hj : j ∈ S
      · exact h_SSS i hi j hj k hk
      · exact h_ScS i hi j hj k hk
    · exact h_cross_S i hi k hk j
  · by_cases hj : j ∈ S
    · rw [h_antisym i j k, neg_eq_zero]
      by_cases hk : k ∈ S
      · exact h_ScS j hj i hi k hk
      · exact h_cross_S j hj k hk i
    · have hij : i = j := eq_of_not_mem_of_card_sdiff_le_one h_comp hi hj
      subst hij
      have ha := h_antisym i i k
      apply eq_zero_of_two_mul
      linear_combination ha

/-- Polynomial-level theorem for the cyclic identity (general dimension `n`):
For an affine matrix `ω i j = c i j + ∑ k, T i j k * X k` over a characteristic-zero field `R`,
if `ω` is antisymmetric, satisfies the cyclic closedness condition, has vanishing quadratic
contraction `homogeneousComponent 2 (∑ i ∈ S, X i * ω i j) = 0` for all `j`, and `|Sᶜ| ≤ 1`,
then every slope `T i j k` vanishes and `ω i j = C (c i j)` is constant. -/
theorem affine_omega_constant_of_contraction_zero
    (S : Finset (Fin n)) (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (h_antisym : ∀ i j, affineEntry (c i j) (T i j) = -affineEntry (c j i) (T j i))
    (h_cyclic : ∀ i j k,
      pderiv k (affineEntry (c i j) (T i j)) +
      pderiv i (affineEntry (c j k) (T j k)) +
      pderiv j (affineEntry (c k i) (T k i)) = 0)
    (h_quad : ∀ j,
      homogeneousComponent 2
        (contraction S (fun i l => affineEntry (c i l) (T i l)) j) = 0)
    (h_comp : (Finset.univ \ S).card ≤ 1) :
    (∀ i j k, T i j k = 0) ∧ (∀ i j, affineEntry (c i j) (T i j) = C (c i j)) := by
  have hT_anti : ∀ i j k, T i j k = -T j i k := by
    intro i j k
    have h := congrArg (pderiv k) (h_antisym i j)
    rw [map_neg, pderiv_affineEntry, pderiv_affineEntry, ← map_neg] at h
    exact C_injective _ _ h
  have hT_cyc : ∀ i j k, T i j k + T j k i + T k i j = 0 := by
    intro i j k
    have h := h_cyclic i j k
    rw [pderiv_affineEntry, pderiv_affineEntry, pderiv_affineEntry,
        ← map_add, ← map_add] at h
    exact C_injective _ _ (h.trans (map_zero C).symm)
  have hq : ∀ j, contractionQuad S T j = 0 := by
    intro j
    rw [← homogeneousComponent_two_contraction S c T j, h_quad j]
  have hT_sym_SS : ∀ i ∈ S, ∀ k ∈ S, ∀ j, T i j k + T k j i = 0 := by
    intro i hi k hk j
    have hc := congrArg (fun p : MvPolynomial (Fin n) R =>
      p.coeff (Finsupp.single i 1 + Finsupp.single k 1)) (hq j)
    rw [coeff_contractionQuad_mem_mem S T j hi hk, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hc
    by_cases hik : i = k
    · subst hik
      simp only [ite_true] at hc
      simp [hc]
    · simp only [hik, ite_false] at hc
      exact hc
  have hT_cross : ∀ i ∈ S, ∀ k ∉ S, ∀ j, T i j k = 0 := by
    intro i hi k hk j
    have hc := congrArg (fun p : MvPolynomial (Fin n) R =>
      p.coeff (Finsupp.single i 1 + Finsupp.single k 1)) (hq j)
    rw [coeff_contractionQuad_mem_not_mem S T j hi hk, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hc
    exact hc
  have hT_zero := slope_eq_zero_of_contraction_zero S T hT_anti hT_cyc hT_sym_SS hT_cross h_comp
  refine ⟨hT_zero, fun i j => ?_⟩
  simp [affineEntry, hT_zero]

end PartA

/-! ## Part 2: Family VI Principal-Symbol Recursion and Linear Independence -/

section PartBDefs

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Quadratic form `∑ i, ∑ j, M i j * X i * X j` in the momentum variables `ξ : Fin n`. -/
noncomputable def quadForm (M : Matrix (Fin n) (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ i : Fin n, ∑ j : Fin n, C (M i j) * X i * X j

/-- The derivation `V(G) = ξ_a (H ξ) · ∂_ξ G` on `x`-independent symbols `MvPolynomial (Fin n) R`. -/
noncomputable def poissonStep (H : Matrix (Fin n) (Fin n) R) (a : Fin n) :
    Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R) :=
  ∑ i : Fin n, (X a * ∑ j : Fin n, C (H i j) * X j) • MvPolynomial.pderiv i

lemma poissonStep_apply (H : Matrix (Fin n) (Fin n) R) (a : Fin n) (P : MvPolynomial (Fin n) R) :
    poissonStep H a P = ∑ i : Fin n, (X a * ∑ j : Fin n, C (H i j) * X j) * pderiv i P := by
  simp [poissonStep, smul_eq_mul]

lemma poissonStep_C (H : Matrix (Fin n) (Fin n) R) (a : Fin n) (r : R) :
    poissonStep H a (C r) = 0 := by
  change poissonStep H a (algebraMap R (MvPolynomial (Fin n) R) r) = 0
  exact Derivation.map_algebraMap _ _

/-- If `H` is symmetric and `H e_a = 0`, then `V(ξ_a) = 0`. -/
lemma poissonStep_X_a {H : Matrix (Fin n) (Fin n) R} {a : Fin n}
    (h_sym : H.IsSymm) (h_col : ∀ i, H i a = 0) :
    poissonStep H a (X a) = 0 := by
  rw [poissonStep_apply]
  have hrow : ∀ j, H a j = 0 := fun j => by
    rw [isSymm_apply h_sym j a, h_col j]
  rw [Finset.sum_eq_single a]
  · simp [pderiv_X, hrow]
  · intro i _ hia
    simp [pderiv_X, hia]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma poissonStep_X_a_pow {H : Matrix (Fin n) (Fin n) R} {a : Fin n}
    (h_sym : H.IsSymm) (h_col : ∀ i, H i a = 0) (m : ℕ) :
    poissonStep H a (X a ^ m) = 0 := by
  rw [Derivation.leibniz_pow, poissonStep_X_a h_sym h_col, smul_zero, smul_zero]

/-- Partial derivative of a symmetric quadratic form: `∂_k (ξᵀ M ξ) = 2 ∑_l M_{kl} ξ_l`. -/
lemma pderiv_quadForm {M : Matrix (Fin n) (Fin n) R} (hM : M.IsSymm) (k : Fin n) :
    pderiv k (quadForm M) = C (2 : R) * ∑ l : Fin n, C (M k l) * X l := by
  unfold quadForm
  rw [map_sum]
  have hterm : ∀ i : Fin n,
      pderiv k (∑ j : Fin n, (C (M i j) : MvPolynomial (Fin n) R) * X i * X j) =
        (if i = k then ∑ j : Fin n, C (M k j) * X j else 0) + C (M i k) * X i := by
    intro i
    rw [map_sum]
    have hinner : ∀ j : Fin n,
        pderiv k ((C (M i j) : MvPolynomial (Fin n) R) * X i * X j) =
          (if i = k then C (M i j) * X j else 0) + (if j = k then C (M i j) * X i else 0) := by
      intro j
      rw [mul_assoc, Derivation.leibniz, pderiv_C, smul_zero, add_zero]
      rw [Derivation.leibniz, pderiv_X, pderiv_X]
      by_cases hi : i = k <;> by_cases hj : j = k
      · simp [hi, hj, smul_eq_mul]; ring
      · simp [hi, hj, smul_eq_mul]
      · simp [hi, hj, smul_eq_mul]
      · simp [hi, hj]
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    · by_cases hi : i = k
      · subst hi; simp
      · simp [hi]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single k]
  · simp only [ite_true]
    have hsym_sum :
        (∑ i : Fin n, (C (M i k) : MvPolynomial (Fin n) R) * X i) =
          ∑ l : Fin n, C (M k l) * X l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [isSymm_apply hM k l]
    rw [hsym_sum, map_ofNat]
    ring
  · intro i _ hik; simp [hik]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Core recursion identity: `V(ξᵀ M ξ) = 2 ξ_a (ξᵀ (H M) ξ)` for symmetric `H, M`. -/
lemma poissonStep_quadForm {H M : Matrix (Fin n) (Fin n) R} (a : Fin n)
    (hH : H.IsSymm) (hM : M.IsSymm) :
    poissonStep H a (quadForm M) = C (2 : R) * X a * quadForm (H * M) := by
  rw [poissonStep_apply]
  simp_rw [pderiv_quadForm hM]
  unfold quadForm
  have hHM : ∀ j l : Fin n, (H * M) j l = ∑ k : Fin n, H k j * M k l := by
    intro j l
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [isSymm_apply hH j k]
  calc
    ∑ k : Fin n,
        X a * (∑ j : Fin n, C (H k j) * X j) * (C (2 : R) * ∑ l : Fin n, C (M k l) * X l)
      = ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
          C (2 : R) * X a * (C (H k j) * C (M k l) * X j * X l) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          C (2 : R) * X a * (C (H k j) * C (M k l) * X j * X l) := by
        rw [Finset.sum_comm]
    _ = ∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
          C (2 : R) * X a * (C (H k j) * C (M k l) * X j * X l) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = C (2 : R) * X a * ∑ j : Fin n, ∑ l : Fin n, C ((H * M) j l) * X j * X l := by
        simp_rw [hHM, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]

/-- The `x`-independent symbol sequence `symbolSeq H a k` representing `w_{k+2}`. -/
noncomputable def symbolSeq (H : Matrix (Fin n) (Fin n) R) (a : Fin n) :
    ℕ → MvPolynomial (Fin n) R
  | 0 => X a * quadForm H
  | k + 1 => poissonStep H a (symbolSeq H a k)

lemma isSymm_pow {H : Matrix (Fin n) (Fin n) R} (hH : H.IsSymm) (m : ℕ) :
    (H ^ m).IsSymm := by
  change (H ^ m)ᵀ = H ^ m
  rw [Matrix.transpose_pow, hH]

/-- Closed form of the candidate principal symbols: `w_{k+2} = 2^k ξ_a^{k+1} (ξᵀ H^{k+1} ξ)`. -/
theorem symbolSeq_eq {H : Matrix (Fin n) (Fin n) R} {a : Fin n}
    (h_sym : H.IsSymm) (h_col : ∀ i, H i a = 0) (k : ℕ) :
    symbolSeq H a k = C ((2 : R) ^ k) * X a ^ (k + 1) * quadForm (H ^ (k + 1)) := by
  induction k with
  | zero =>
    simp [symbolSeq]
  | succ k ih =>
    rw [symbolSeq, ih]
    rw [mul_assoc, Derivation.leibniz, poissonStep_C, smul_zero, add_zero]
    rw [Derivation.leibniz, poissonStep_X_a_pow h_sym h_col, smul_zero, add_zero]
    rw [poissonStep_quadForm a h_sym (isSymm_pow h_sym (k + 1))]
    rw [← pow_succ' H (k + 1), pow_succ' (2 : R) k, map_mul, pow_succ' (X a) (k + 1)]
    simp only [smul_eq_mul]
    ring

lemma coeff_quadForm (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (quadForm M).coeff (Finsupp.single i 1 + Finsupp.single j 1) =
      if i = j then M i i else M i j + M j i := by
  have hq : quadForm M = contractionQuad Finset.univ (fun r _ s => M r s) i := rfl
  rw [hq]
  exact coeff_contractionQuad_mem_mem Finset.univ (fun r _ s => M r s) i
    (Finset.mem_univ i) (Finset.mem_univ j)

lemma isHomogeneous_quadForm (M : Matrix (Fin n) (Fin n) R) :
    IsHomogeneous (quadForm M) 2 := by
  unfold quadForm
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  exact isHomogeneous_C_mul_X_mul_X (M i j) i j

lemma isHomogeneous_symbolSeq {H : Matrix (Fin n) (Fin n) R} {a : Fin n}
    (h_sym : H.IsSymm) (h_col : ∀ i, H i a = 0) (k : ℕ) :
    IsHomogeneous (symbolSeq H a k) (k + 3) := by
  rw [symbolSeq_eq h_sym h_col k]
  have h1 : IsHomogeneous ((C ((2 : R) ^ k) : MvPolynomial (Fin n) R) * X a ^ (k + 1)) (k + 1) := by
    have hx : IsHomogeneous ((X a : MvPolynomial (Fin n) R) ^ (k + 1)) (k + 1) := by
      simpa using (isHomogeneous_X R a).pow (k + 1)
    simpa using (isHomogeneous_C (Fin n) ((2 : R) ^ k)).mul hx
  have h2 := h1.mul (isHomogeneous_quadForm (H ^ (k + 1)))
  simpa [add_assoc] using h2

/-! ### Phase-Space Poisson Bracket Bridge (`(x, ξ) ∈ Fin n ⊕ Fin n`) -/

/-- Polynomial symbols on phase space `(x, ξ)` with `Sum.inl i = x_i` and `Sum.inr i = ξ_i`. -/
abbrev PhasePoly (n : ℕ) (R : Type*) [CommSemiring R] := MvPolynomial (Fin n ⊕ Fin n) R

/-- Embedding of `x`-independent symbols `G(ξ)` into phase-space symbols. -/
noncomputable def liftXi : MvPolynomial (Fin n) R →ₐ[R] PhasePoly n R :=
  rename Sum.inr

/-- Phase-space Poisson bracket `{P, Q} = ∂_ξ P · ∂_x Q - ∂_x P · ∂_ξ Q`. -/
noncomputable def poissonBracket (P Q : PhasePoly n R) : PhasePoly n R :=
  ∑ i : Fin n,
    (pderiv (Sum.inr i) P * pderiv (Sum.inl i) Q -
     pderiv (Sum.inl i) P * pderiv (Sum.inr i) Q)

lemma pderiv_inl_liftXi (i : Fin n) (G : MvPolynomial (Fin n) R) :
    pderiv (Sum.inl i) (liftXi G) = 0 := by
  induction G using MvPolynomial.induction_on with
  | C r =>
    simp [liftXi]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, smul_zero, add_zero]
    simp [liftXi, pderiv_X]

lemma pderiv_inr_liftXi (i : Fin n) (G : MvPolynomial (Fin n) R) :
    pderiv (Sum.inr i) (liftXi G) = liftXi (pderiv i G) := by
  induction G using MvPolynomial.induction_on with
  | C r =>
    simp [liftXi]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp]
    simp only [smul_eq_mul, map_add, map_mul, liftXi, rename_X, pderiv_X]
    by_cases hij : j = i
    · subst hij; simp
    · have hne : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inr i := fun h => hij (Sum.inr.inj h)
      simp [hij, hne]

lemma liftXi_injective : Function.Injective (liftXi (n := n) (R := R)) :=
  MvPolynomial.rename_injective _ Sum.inr_injective

end PartBDefs

section PartBPhase

variable {n : ℕ} {R : Type*} [Field R] [CharZero R]

/-- A nonzero symmetric matrix defines a nonzero quadratic form in `MvPolynomial (Fin n) R`. -/
lemma quadForm_ne_zero_of_isSymm {M : Matrix (Fin n) (Fin n) R} (hM : M.IsSymm) (hne : M ≠ 0) :
    quadForm M ≠ 0 := by
  intro hq
  apply hne
  ext i j
  have hc := congrArg (fun p : MvPolynomial (Fin n) R =>
    p.coeff (Finsupp.single i 1 + Finsupp.single j 1)) hq
  rw [coeff_quadForm, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  by_cases hij : i = j
  · subst hij
    simpa using hc
  · simp only [hij, ite_false] at hc
    rw [isSymm_apply hM i j] at hc
    have h2 : (2 : R) * M i j = 0 := by linear_combination hc
    exact eq_zero_of_two_mul h2

/-- Principal symbol of `L₀`: `p_{L₀} = (1/2) ∑_i ξ_i²`. -/
noncomputable def symbolL0 : PhasePoly n R :=
  C (2⁻¹ : R) * ∑ i : Fin n, X (Sum.inr i) ^ 2

/-- General quadratic polynomial `F(x) = f₀ + ∑_i b_i x_i + (1/2) ∑_{i,j} H_{ij} x_i x_j`. -/
noncomputable def quadPoly (f0 : R) (b : Fin n → R) (H : Matrix (Fin n) (Fin n) R) :
    PhasePoly n R :=
  C f0 + ∑ i : Fin n, C (b i) * X (Sum.inl i) +
    C (2⁻¹ : R) * ∑ i : Fin n, ∑ j : Fin n, C (H i j) * X (Sum.inl i) * X (Sum.inl j)

/-- Principal symbol of `U = F D_a + mul`: `p_U = F(x) ξ_a`. -/
noncomputable def symbolU (f0 : R) (b : Fin n → R) (H : Matrix (Fin n) (Fin n) R) (a : Fin n) :
    PhasePoly n R :=
  quadPoly f0 b H * X (Sum.inr a)

/-- Candidate principal symbol of `W₁ = [L₀, U]`. -/
noncomputable def phaseW1 (f0 : R) (b : Fin n → R) (H : Matrix (Fin n) (Fin n) R) (a : Fin n) :
    PhasePoly n R :=
  poissonBracket symbolL0 (symbolU f0 b H a)

/-- Candidate principal symbol of `W₂ = [L₀, W₁]`. -/
noncomputable def phaseW2 (f0 : R) (b : Fin n → R) (H : Matrix (Fin n) (Fin n) R) (a : Fin n) :
    PhasePoly n R :=
  poissonBracket symbolL0 (phaseW1 f0 b H a)

/-- Phase-space candidate principal symbol sequence `phaseSymbolSeq ... k` representing `w_{k+2}`. -/
noncomputable def phaseSymbolSeq (f0 : R) (b : Fin n → R) (H : Matrix (Fin n) (Fin n) R)
    (a : Fin n) : ℕ → PhasePoly n R
  | 0 => phaseW2 f0 b H a
  | k + 1 => poissonBracket (phaseSymbolSeq f0 b H a k) (phaseW1 f0 b H a)

omit [CharZero R] in
lemma pderiv_inl_symbolL0 (k : Fin n) :
    pderiv (Sum.inl k) (symbolL0 (n := n) (R := R)) = 0 := by
  unfold symbolL0
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, map_sum]
  have hsum : ∑ i : Fin n, pderiv (Sum.inl k) ((X (Sum.inr i) : PhasePoly n R) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz_pow]
    simp [pderiv_X]
  rw [hsum, mul_zero]

lemma pderiv_inr_symbolL0 (k : Fin n) :
    pderiv (Sum.inr k) (symbolL0 (n := n) (R := R)) = X (Sum.inr k) := by
  unfold symbolL0
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, map_sum]
  rw [Finset.sum_eq_single k]
  · rw [Derivation.leibniz_pow]
    simp only [pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one, Nat.reduceSub, pow_one,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [← map_ofNat (C : R →+* PhasePoly n R) 2]
    have h2 : (C (2⁻¹ : R) : PhasePoly n R) * C (2 : R) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    calc (C (2⁻¹ : R) : PhasePoly n R) * (C (2 : R) * X (Sum.inr k))
        = (C (2⁻¹ : R) * C (2 : R)) * X (Sum.inr k) := by ring
      _ = X (Sum.inr k) := by rw [h2, one_mul]
  · intro i _ hik
    rw [Derivation.leibniz_pow]
    have hne : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inr k := fun h => hik (Sum.inr.inj h)
    simp [pderiv_X, hne]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma pderiv_inl_quadPoly (f0 : R) (b : Fin n → R) {H : Matrix (Fin n) (Fin n) R}
    (hH : H.IsSymm) (k : Fin n) :
    pderiv (Sum.inl k) (quadPoly f0 b H) =
      C (b k) + ∑ j : Fin n, C (H k j) * X (Sum.inl j) := by
  unfold quadPoly
  rw [map_add, map_add, pderiv_C, zero_add]
  congr 1
  · rw [map_sum, Finset.sum_eq_single k]
    · simp [pderiv_X]
    · intro i _ hik
      have hne : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inl k := fun h => hik (Sum.inl.inj h)
      simp [pderiv_X, hne]
    · intro h; exact absurd (Finset.mem_univ k) h
  · rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, map_sum]
    have hterm : ∀ i : Fin n,
        pderiv (Sum.inl k)
          (∑ j : Fin n, (C (H i j) : PhasePoly n R) * X (Sum.inl i) * X (Sum.inl j)) =
          (if i = k then ∑ j : Fin n, C (H k j) * X (Sum.inl j) else 0) +
            C (H i k) * X (Sum.inl i) := by
      intro i
      rw [map_sum]
      have hinner : ∀ j : Fin n,
          pderiv (Sum.inl k) ((C (H i j) : PhasePoly n R) * X (Sum.inl i) * X (Sum.inl j)) =
            (if i = k then C (H i j) * X (Sum.inl j) else 0) +
            (if j = k then C (H i j) * X (Sum.inl i) else 0) := by
        intro j
        rw [mul_assoc, Derivation.leibniz, pderiv_C, smul_zero, add_zero]
        rw [Derivation.leibniz, pderiv_X, pderiv_X]
        by_cases hi : i = k <;> by_cases hj : j = k
        · subst hi; subst hj; simp [smul_eq_mul]; ring
        · subst hi
          have hne : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl i := fun h => hj (Sum.inl.inj h)
          simp [hj, hne, smul_eq_mul]
        · subst hj
          have hne : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inl j := fun h => hi (Sum.inl.inj h)
          simp [hi, hne, smul_eq_mul]
        · have hni : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inl k := fun h => hi (Sum.inl.inj h)
          have hnj : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl k := fun h => hj (Sum.inl.inj h)
          simp [hi, hj, hni, hnj]
      simp_rw [hinner, Finset.sum_add_distrib]
      congr 1
      · by_cases hi : i = k
        · subst hi; simp
        · simp [hi]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single k]
    · simp only [ite_true]
      have hsym_sum :
          (∑ i : Fin n, (C (H i k) : PhasePoly n R) * X (Sum.inl i)) =
            ∑ j : Fin n, C (H k j) * X (Sum.inl j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [isSymm_apply hH k j]
      rw [hsym_sum]
      have h2 : (C (2⁻¹ : R) : PhasePoly n R) * C (2 : R) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
      have hsum2 :
          (∑ j : Fin n, (C (H k j) : PhasePoly n R) * X (Sum.inl j)) +
            ∑ j : Fin n, C (H k j) * X (Sum.inl j) =
          C (2 : R) * ∑ j : Fin n, C (H k j) * X (Sum.inl j) := by
        rw [map_ofNat]; ring
      rw [hsum2, ← mul_assoc, h2, one_mul]
    · intro i _ hik; simp [hik]
    · intro h; exact absurd (Finset.mem_univ k) h

lemma phaseW1_eq (f0 : R) (b : Fin n → R) {H : Matrix (Fin n) (Fin n) R}
    (hH : H.IsSymm) (a : Fin n) :
    phaseW1 f0 b H a =
      X (Sum.inr a) *
        ∑ i : Fin n, (C (b i) + ∑ j : Fin n, C (H i j) * X (Sum.inl j)) * X (Sum.inr i) := by
  unfold phaseW1 poissonBracket symbolU
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_inl_symbolL0, pderiv_inr_symbolL0, zero_mul, sub_zero]
  rw [Derivation.leibniz]
  simp only [pderiv_X, Pi.single_apply, reduceCtorEq, ite_false, smul_zero, zero_add]
  rw [pderiv_inl_quadPoly f0 b hH i]
  simp only [smul_eq_mul]
  ring

lemma pderiv_inl_phaseW1 (f0 : R) (b : Fin n → R) {H : Matrix (Fin n) (Fin n) R}
    (hH : H.IsSymm) (a k : Fin n) :
    pderiv (Sum.inl k) (phaseW1 f0 b H a) =
      X (Sum.inr a) * ∑ i : Fin n, C (H k i) * X (Sum.inr i) := by
  rw [phaseW1_eq f0 b hH a, Derivation.leibniz]
  simp only [pderiv_X, Pi.single_apply, reduceCtorEq, ite_false, smul_zero, add_zero]
  rw [map_sum]
  simp only [smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz]
  simp only [pderiv_X, Pi.single_apply, reduceCtorEq, ite_false, smul_zero, zero_add]
  rw [map_add, pderiv_C, zero_add, map_sum, Finset.sum_eq_single k]
  · simp only [Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_same, smul_eq_mul,
      mul_zero, add_zero, mul_one]
    rw [isSymm_apply hH k i, mul_comm]
  · intro j _ hjk
    have hne : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl k := fun h => hjk (Sum.inl.inj h)
    simp [Derivation.leibniz, pderiv_X, hne]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma phaseW2_eq (f0 : R) (b : Fin n → R) {H : Matrix (Fin n) (Fin n) R}
    (hH : H.IsSymm) (a : Fin n) :
    phaseW2 f0 b H a = liftXi (X a * quadForm H) := by
  unfold phaseW2 poissonBracket
  simp_rw [pderiv_inl_symbolL0, pderiv_inr_symbolL0, zero_mul, sub_zero,
    pderiv_inl_phaseW1 f0 b hH a]
  unfold quadForm
  simp only [liftXi, map_mul, map_sum, rename_X, rename_C]
  calc
    ∑ k : Fin n, X (Sum.inr k) * (X (Sum.inr a) * ∑ i : Fin n, C (H k i) * X (Sum.inr i))
      = ∑ k : Fin n, ∑ i : Fin n,
          X (Sum.inr a) * (C (H k i) * X (Sum.inr k) * X (Sum.inr i)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = X (Sum.inr a) * ∑ k : Fin n, ∑ i : Fin n,
          C (H k i) * X (Sum.inr k) * X (Sum.inr i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]

/-- For any `x`-independent symbol `G(ξ)`, `{G, w₁} = V(G)` lifted to phase space. -/
theorem poissonBracket_liftXi_phaseW1 (f0 : R) (b : Fin n → R) {H : Matrix (Fin n) (Fin n) R}
    (hH : H.IsSymm) (a : Fin n) (G : MvPolynomial (Fin n) R) :
    poissonBracket (liftXi G) (phaseW1 f0 b H a) = liftXi (poissonStep H a G) := by
  unfold poissonBracket
  rw [poissonStep_apply]
  simp only [pderiv_inl_liftXi, pderiv_inr_liftXi, zero_mul, sub_zero,
    pderiv_inl_phaseW1 f0 b hH a, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [liftXi, rename_X, rename_C]
  ring

/-- Phase-space candidate symbols agree at every step with `liftXi (symbolSeq H a k)`. -/
theorem phaseSymbolSeq_eq (f0 : R) (b : Fin n → R) {H : Matrix (Fin n) (Fin n) R}
    (hH : H.IsSymm) (a : Fin n) (k : ℕ) :
    phaseSymbolSeq f0 b H a k = liftXi (symbolSeq H a k) := by
  induction k with
  | zero =>
    exact phaseW2_eq f0 b hH a
  | succ k ih =>
    rw [phaseSymbolSeq, ih, poissonBracket_liftXi_phaseW1 f0 b hH a, symbolSeq]

end PartBPhase

section PartBOrdered

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Elementary real-symmetric non-nilpotency: if `A` is symmetric and `A ≠ 0`, then `A * A ≠ 0`. -/
lemma symm_sq_ne_zero {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymm) (hne : A ≠ 0) :
    A * A ≠ 0 := by
  intro hsq
  apply hne
  ext i j
  have hdiag : (A * A) i i = 0 := congrArg (fun M => M i i) hsq
  rw [Matrix.mul_apply] at hdiag
  have hsum : ∑ k : Fin n, A i k ^ 2 = 0 := by
    rw [← hdiag]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [isSymm_apply hA i k, sq]
  have hsq0 : A i j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (A i k)).mp hsum j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hsq0

lemma symm_pow_two_pow_ne_zero {H : Matrix (Fin n) (Fin n) R} (hH : H.IsSymm) (hne : H ≠ 0) :
    ∀ r : ℕ, H ^ (2 ^ r) ≠ 0 := by
  intro r
  induction r with
  | zero => simpa using hne
  | succ r ih =>
    have hexp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    rw [hexp, pow_add]
    exact symm_sq_ne_zero (isSymm_pow hH (2 ^ r)) ih

/-- Every positive power of a nonzero real symmetric matrix is nonzero. -/
theorem symm_pow_ne_zero {H : Matrix (Fin n) (Fin n) R} (hH : H.IsSymm) (hne : H ≠ 0) (m : ℕ) :
    H ^ (m + 1) ≠ 0 := by
  intro hzero
  have hle : m + 1 ≤ 2 ^ (m + 1) := Nat.lt_two_pow_self.le
  have hdecomp : H ^ (2 ^ (m + 1)) = H ^ (m + 1) * H ^ (2 ^ (m + 1) - (m + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hzero, zero_mul] at hdecomp
  exact symm_pow_two_pow_ne_zero hH hne (m + 1) hdecomp

/-- Every term `symbolSeq H a k` (`k ≥ 0`, i.e., `w_{k+2}`) is nonzero. -/
theorem symbolSeq_ne_zero {H : Matrix (Fin n) (Fin n) R} {a : Fin n}
    (h_sym : H.IsSymm) (h_col : ∀ i, H i a = 0) (hne : H ≠ 0) (k : ℕ) :
    symbolSeq H a k ≠ 0 := by
  rw [symbolSeq_eq h_sym h_col k]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · rw [ne_eq, C_eq_zero]
    exact pow_ne_zero k (by norm_num)
  · exact pow_ne_zero (k + 1) (X_ne_zero a)
  · exact quadForm_ne_zero_of_isSymm (isSymm_pow h_sym (k + 1)) (symm_pow_ne_zero h_sym hne k)

/-- Exact total degree of `symbolSeq H a k`: `totalDegree w_{k+2} = k + 3`. -/
theorem symbolSeq_totalDegree {H : Matrix (Fin n) (Fin n) R} {a : Fin n}
    (h_sym : H.IsSymm) (h_col : ∀ i, H i a = 0) (hne : H ≠ 0) (k : ℕ) :
    totalDegree (symbolSeq H a k) = k + 3 :=
  (isHomogeneous_symbolSeq h_sym h_col k).totalDegree (symbolSeq_ne_zero h_sym h_col hne k)

/-- The `x`-independent symbol sequence `symbolSeq H a` is linearly independent over `R`. -/
theorem symbolSeq_linearIndependent {H : Matrix (Fin n) (Fin n) R} {a : Fin n}
    (h_sym : H.IsSymm) (h_col : ∀ i, H i a = 0) (hne : H ≠ 0) :
    LinearIndependent R (symbolSeq H a) :=
  linearIndependent_of_isHomogeneous
    (d := fun k => k + 3)
    (fun _ _ h => Nat.add_right_cancel h)
    (isHomogeneous_symbolSeq h_sym h_col)
    (symbolSeq_ne_zero h_sym h_col hne)

/-- Every phase-space candidate symbol `w_{k+2}` (`k ≥ 0`) is nonzero. -/
theorem phaseSymbolSeq_ne_zero (f0 : R) (b : Fin n → R) {H : Matrix (Fin n) (Fin n) R}
    {a : Fin n} (h_sym : H.IsSymm) (h_col : ∀ i, H i a = 0) (hne : H ≠ 0) (k : ℕ) :
    phaseSymbolSeq f0 b H a k ≠ 0 := by
  rw [phaseSymbolSeq_eq f0 b h_sym a k]
  intro h
  exact symbolSeq_ne_zero h_sym h_col hne k (liftXi_injective (h.trans (map_zero liftXi).symm))

/-- `w₁ = {p_{L₀}, p_U}` is also nonzero when `H ≠ 0`. -/
theorem phaseW1_ne_zero (f0 : R) (b : Fin n → R) {H : Matrix (Fin n) (Fin n) R}
    {a : Fin n} (h_sym : H.IsSymm) (h_col : ∀ i, H i a = 0) (hne : H ≠ 0) :
    phaseW1 f0 b H a ≠ 0 := by
  intro hw1
  have hw2 : phaseW2 f0 b H a = 0 := by
    unfold phaseW2 poissonBracket
    simp [hw1]
  exact phaseSymbolSeq_ne_zero f0 b h_sym h_col hne 0 hw2

/-- The phase-space candidate symbol sequence `w_{k+2}` (`k : ℕ`) is linearly independent over `R`. -/
theorem phaseSymbolSeq_linearIndependent (f0 : R) (b : Fin n → R) {H : Matrix (Fin n) (Fin n) R}
    {a : Fin n} (h_sym : H.IsSymm) (h_col : ∀ i, H i a = 0) (hne : H ≠ 0) :
    LinearIndependent R (phaseSymbolSeq f0 b H a) := by
  have hcomp : phaseSymbolSeq f0 b H a = liftXi.toLinearMap ∘ symbolSeq H a := by
    funext k
    exact phaseSymbolSeq_eq f0 b h_sym a k
  rw [hcomp]
  exact (symbolSeq_linearIndependent h_sym h_col hne).map' liftXi.toLinearMap
    (LinearMap.ker_eq_bot.mpr liftXi_injective)

end PartBOrdered

end MitterLean.SupportSymbols
