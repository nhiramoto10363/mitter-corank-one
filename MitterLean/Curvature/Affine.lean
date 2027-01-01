module

public import MitterLean.System
public import MitterLean.Constant.Euler
public import MitterLean.Normalization.PencilSupport
public import MitterLean.Support.ComplementBrackets

@[expose] public section

/-!
# Affine Wong matrix

The canonical support and the Euler identity control the visible block.
The remaining first-order coefficient is treated using TailCriterion,
proved in `MitterLean.Curvature.LastCoefficient`. See Section 3 of the manuscript.
-/

namespace MitterLean.CorankOnePolynomial

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra CorankOneEuler
open scoped BigOperators

noncomputable section

namespace OperatorSystem

variable {n : ℕ}

/-! ## Stage 1: membership -/

/-- `x_i ∈ E` for a visible index. -/
theorem X_mem {s : OperatorSystem n} (hs : s.Normalized) {i : Fin n} (hi : i.val < n - 1) :
    M (X i : Poly n) ∈ s.algebra := by
  have hx : X i ∈ s.linearSpace := by
    rw [hs]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  exact hx.2

/-- `[L₀, x_i] = D_i` for the generator of a polynomial system. -/
theorem lie_generator_X (s : OperatorSystem n) (i : Fin n) :
    ⁅s.generator, M (X i : Poly n)⁆ = D s.drift i :=
  lemma_2_14_1 s.drift s.eta i

/-- `D_i ∈ E` for a visible index. -/
theorem D_mem {s : OperatorSystem n} (hs : s.Normalized) {i : Fin n} (hi : i.val < n - 1) :
    D s.drift i ∈ s.algebra :=
  D_mem_of_X_mem s.generator_mem (X_mem hs hi)

/-- `1 ∈ E` as soon as there is a visible index. -/
theorem one_mem {s : OperatorSystem n} (hs : s.Normalized) {i : Fin n} (hi : i.val < n - 1) :
    (1 : WeylAlgebra (Fin n) ℝ) ∈ s.algebra :=
  one_mem_of_X_mem s.generator_mem (X_mem hs hi)

/-- `[D_j, D_i] = ω_{ij}` (the index order of `PolyWeyl.WeylAlgebra.lie_D_D`). -/
theorem lie_D_D_visible (s : OperatorSystem n) (i j : Fin n) :
    ⁅D s.drift j, D s.drift i⁆ = M (ω s.drift i j) :=
  lie_D_D s.drift j i

/-- `ω_{ij} ∈ E` for visible `i, j`. -/
theorem omega_mem {s : OperatorSystem n} (hs : s.Normalized) {i j : Fin n}
    (hi : i.val < n - 1) (hj : j.val < n - 1) : M (ω s.drift i j) ∈ s.algebra := by
  rw [← lie_D_D_visible]
  exact s.algebra.lie_mem (D_mem hs hj) (D_mem hs hi)

/-! ## Stage 2: the visible block -/

/-- Visible entries of Ω have total degree at most two (polynomial Ocone). -/
theorem omega_degree_le_two {s : OperatorSystem n} (hf : s.FiniteDimensional)
    (hs : s.Normalized) {i j : Fin n} (hi : i.val < n - 1) (hj : j.val < n - 1) :
    (ω s.drift i j).totalDegree ≤ 2 :=
  degree_le_two hf (omega_mem hs hi hj)

theorem totalDegree_pderiv_le_pred (i : Fin n) (φ : Poly n) :
    (pderiv i φ).totalDegree ≤ φ.totalDegree - 1 := by
  classical
  unfold totalDegree
  refine Finset.sup_le (fun m hm => ?_)
  rw [mem_support_iff, coeff_pderiv] at hm
  have hcoeff : φ.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0; simp [h0] at hm
  have hle : ((m + Finsupp.single i 1).sum fun _ e => e) ≤ φ.totalDegree :=
    le_totalDegree (mem_support_iff.mpr hcoeff)
  have hsum : ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
  unfold totalDegree at hle
  omega

/-- The expanded affine-quadratic polynomial used in `quadraticRank`. -/
def expanded (c : ℝ) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Poly n :=
  (C c + ∑ i, C (b i) * X i) + ∑ i, ∑ j, C (A i j) * (X i * X j)

theorem affineQuadratic_eq_expanded (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (c : ℝ) :
    CanonicalProjection.affineQuadratic A b c = expanded c b A := by
  simp [expanded, CanonicalProjection.affineQuadratic, CanonicalProjection.quadratic,
    CanonicalProjection.coordinates, Algebra.smul_def]
  ac_rfl

theorem expanded_projection (S : Finset (Fin n)) :
    expanded 0 0 (PencilSupport.projection S) = sqSum S (0 : Fin n → ℝ) := by
  classical
  have hrow : ∀ i : Fin n, ∑ j, C (PencilSupport.projection S i j) * (X i * X j) =
      if i ∈ S then (X i : Poly n) * X i else 0 := by
    intro i
    rw [Finset.sum_eq_single i]
    · by_cases hi : i ∈ S <;> simp [PencilSupport.projection, hi]
    · intro j _ hji
      simp [PencilSupport.projection, Ne.symm hji]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  unfold expanded
  simp_rw [hrow]
  simp [sqSum, xs, sq, Finset.sum_ite_mem]

theorem expanded_add_smul (c : ℝ) (b : Fin n → ℝ) (A P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    expanded (t * c) (t • b) (P + t • A) = expanded 0 0 P + t • expanded c b A := by
  simp only [expanded, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    map_add, map_mul, add_mul, Finset.sum_add_distrib, Pi.zero_apply, map_zero, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, smul_eq_C_mul, mul_add, Finset.mul_sum, mul_assoc]
  ring

theorem quadraticRank_bddAbove (s : OperatorSystem n) :
    BddAbove {r : ℕ | ∃ (c : ℝ) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      A.IsSymm ∧ A.rank = r ∧ M ((C c + ∑ i, C (b i) * X i) +
        ∑ i, ∑ j, C (A i j) * (X i * X j)) ∈ s.algebra} := by
  refine ⟨n, ?_⟩
  rintro r ⟨_, _, A, _, rfl, _⟩
  simpa using A.rank_le_card_width

/-- The pencil `P_S + tA` of a multiplier with `p₀ = ∑_{l ∈ S} x_l² ∈ E` has rank at most the
maximal quadratic rank. -/
theorem pencil_rank_le {s : OperatorSystem n} {S : Finset (Fin n)}
    (hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra)
    (c : ℝ) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hq : M (expanded c b A) ∈ s.algebra) (t : ℝ) :
    (PencilSupport.projection S + t • A).rank ≤ s.quadraticRank := by
  apply le_csSup s.quadraticRank_bddAbove
  refine ⟨t * c, t • b, PencilSupport.projection S + t • A, ?_, rfl, ?_⟩
  · have hP : (PencilSupport.projection S).IsSymm := Matrix.isSymm_diagonal _
    exact hP.add (hA.smul t)
  · change M (expanded (t * c) (t • b) (PencilSupport.projection S + t • A)) ∈ s.algebra
    rw [expanded_add_smul, expanded_projection, M_add, M_smul]
    exact s.algebra.add_mem hp (s.algebra.smul_mem t hq)

/-- **Support constraint** (§3): if `p₀ = ∑_{l ∈ S} x_l² ∈ E` and the maximal quadratic rank is
`|S|`, the quadratic part of every multiplier is supported on `S × S`. -/
theorem quadratic_support {s : OperatorSystem n} {S : Finset (Fin n)}
    (hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra) (hr : s.quadraticRank = S.card)
    (c : ℝ) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hq : M (expanded c b A) ∈ s.algebra) :
    ∀ i j, i ∉ S ∨ j ∉ S → A i j = 0 :=
  PencilSupport.support_of_rank_le_card S A hA
    (fun t => hr ▸ pencil_rank_le hp c b A hA hq t)

theorem sum_support_eq (m : Fin n →₀ ℕ) : ∑ i ∈ m.support, m i = ∑ i, m i :=
  Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)

/-- A degree-two monomial of an affine-quadratic polynomial whose matrix is supported on
`S × S` has positive `S`-degree. -/
theorem sdegree_ne_zero_of_support {S : Finset (Fin n)} (c : ℝ) (b : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hsup : ∀ i j, i ∉ S ∨ j ∉ S → A i j = 0)
    (m : Fin n →₀ ℕ) (hm : ∑ i, m i = 2) (hc : (expanded c b A).coeff m ≠ 0) :
    ∑ i ∈ S, m i ≠ 0 := by
  classical
  intro h0
  apply hc
  unfold expanded
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have haff : (C c + ∑ i, C (b i) * X i : Poly n).coeff m = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    rw [sum_support_eq, hm]
    have h := OrthogonalNormalization.totalDegree_affine_le b c
    rw [OrthogonalNormalization.affine, add_comm] at h
    omega
  rw [haff, zero_add, coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_C_mul]
  by_cases hA : A i j = 0
  · rw [hA, zero_mul]
  · have hi : i ∈ S := by
      by_contra hi
      exact hA (hsup i j (Or.inl hi))
    have hmi : m i = 0 := (Finset.sum_eq_zero_iff.mp h0) i hi
    rw [coeff_X_mul', ite_eq_right (by simpa using hmi), mul_zero]

/-- The coefficient argument of §3: a polynomial of degree at most two whose degree-two
monomials have positive `S`-degree, and whose image under `𝓔_S + κ` (`κ ≥ 0`) has degree at
most one, has degree at most one. -/
theorem totalDegree_le_one_of_euler {p : Poly n} {S : Finset (Fin n)} {κ : ℝ} (hκ : 0 ≤ κ)
    (hp2 : p.totalDegree ≤ 2)
    (hsupp : ∀ m : Fin n →₀ ℕ, ∑ i, m i = 2 → p.coeff m ≠ 0 → ∑ i ∈ S, m i ≠ 0)
    (hg : (eulerS S (0 : Fin n → ℝ) p + κ • p).totalDegree ≤ 1) : p.totalDegree ≤ 1 := by
  classical
  unfold totalDegree
  refine Finset.sup_le (fun m hm => ?_)
  have h2 : (m.sum fun _ e => e) ≤ 2 := (le_totalDegree hm).trans hp2
  change ∑ i ∈ m.support, m i ≤ 1
  change ∑ i ∈ m.support, m i ≤ 2 at h2
  rw [sum_support_eq] at h2 ⊢
  by_contra hlt
  have he : ∑ i, m i = 2 := by omega
  have hc := mem_support_iff.mp hm
  have hS := hsupp m he hc
  have hz : (eulerS S (0 : Fin n → ℝ) p + κ • p).coeff m = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    rw [sum_support_eq, he]
    omega
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_eulerS, coeff_smul, smul_eq_mul, ← add_mul] at hz
  have hpos : (0 : ℝ) < ((∑ i ∈ S, m i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  exact hc ((mul_eq_zero.mp hz).resolve_left (by linarith))

/-- `α_a = ∑_{l ∈ S} x_l ω_{la} ∈ E` for a visible index `a` (up to the sign convention of
`CorankOneEuler.B`). -/
theorem B_mem {s : OperatorSystem n} (hs : s.Normalized) {S : Finset (Fin n)}
    (hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra) {a : Fin n} (ha : a.val < n - 1) :
    M (B s.drift S (0 : Fin n → ℝ) a) ∈ s.algebra := by
  have hD := D_mem hs ha
  have hK : K s.drift S (0 : Fin n → ℝ) ∈ s.algebra :=
    K_mem s.drift s.eta S 0 s.generator_mem hp (one_mem hs ha)
  have h := s.algebra.lie_mem hD hK
  rw [lie_D_K] at h
  have hite : (if a ∈ S then D s.drift a else 0) ∈ s.algebra := by
    split_ifs
    · exact hD
    · exact s.algebra.zero_mem
  have he : M (B s.drift S (0 : Fin n → ℝ) a) =
      ((if a ∈ S then D s.drift a else 0) + M (B s.drift S (0 : Fin n → ℝ) a)) -
        (if a ∈ S then D s.drift a else 0) := by
    abel
  rw [he]
  exact s.algebra.sub_mem h hite

theorem pderiv_B (f : Fin n → Poly n) (S : Finset (Fin n)) (c : Fin n → ℝ) (a b : Fin n) :
    pderiv a (B f S c b) =
      (if a ∈ S then ω f a b else 0) + ∑ l ∈ S, xs c l * pderiv a (ω f l b) := by
  classical
  unfold B
  rw [map_sum]
  simp_rw [Derivation.leibniz, pderiv_xs, smul_eq_mul]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  simp [Finset.sum_ite_eq']

/-- **Euler identity** (§3), from the cyclic condition on Ω:
`∂_j α_i − ∂_i α_j = −(𝓔_S + 1_{i ∈ S} + 1_{j ∈ S}) ω_{ij}` with `α_a = ∑_{l ∈ S} x_l ω_{la}`. -/
theorem pderiv_B_sub (f : Fin n → Poly n) (S : Finset (Fin n)) (c : Fin n → ℝ) (i j : Fin n) :
    pderiv j (B f S c i) - pderiv i (B f S c j) =
      -(eulerS S c (ω f i j) +
        (((if i ∈ S then 1 else 0) + (if j ∈ S then 1 else 0) : ℝ)) • ω f i j) := by
  classical
  have hcyc : ∀ l, pderiv j (ω f l i) - pderiv i (ω f l j) = -pderiv l (ω f i j) := by
    intro l
    have h := ω_cyclic f l i j
    rw [ω_antisymm f j l, map_neg] at h
    linear_combination h
  have hsum : ∑ l ∈ S, xs c l * pderiv j (ω f l i) - ∑ l ∈ S, xs c l * pderiv i (ω f l j) =
      -eulerS S c (ω f i j) := by
    unfold eulerS
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← mul_sub, hcyc, mul_neg]
  rw [pderiv_B, pderiv_B]
  have hji : ω f j i = -ω f i j := ω_antisymm f j i
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp only [hi, hj, ite_true, ite_false, hji, add_zero, zero_add, one_smul, zero_smul,
      add_smul] <;> linear_combination hsum

/-- **Visible block, affineness** (§3) in coordinates where `p₀ = ∑_{l ∈ S} x_l² ∈ E` and the
maximal quadratic rank is `|S|`. -/
theorem visible_omega_affine_of_sqSum {s : OperatorSystem n} (hf : s.FiniteDimensional)
    (hs : s.Normalized) {S : Finset (Fin n)}
    (hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra) (hr : s.quadraticRank = S.card)
    {i j : Fin n} (hi : i.val < n - 1) (hj : j.val < n - 1) :
    (ω s.drift i j).totalDegree ≤ 1 := by
  classical
  have hmem := omega_mem hs hi hj
  have hd2 := degree_le_two hf hmem
  obtain ⟨c, b, A, hA, hrep⟩ := exists_symmetric_representation _ hd2
  rw [affineQuadratic_eq_expanded] at hrep
  have hsup := quadratic_support hp hr c b A hA (hrep ▸ hmem)
  refine totalDegree_le_one_of_euler (S := S)
    (κ := (if i ∈ S then 1 else 0) + (if j ∈ S then 1 else 0)) ?_ hd2 ?_ ?_
  · split_ifs <;> norm_num
  · intro m hm hc
    rw [hrep] at hc
    exact sdegree_ne_zero_of_support c b A hsup m hm hc
  · have hBi := degree_le_two hf (B_mem hs hp hi)
    have hBj := degree_le_two hf (B_mem hs hp hj)
    have h1 := totalDegree_pderiv_le_pred j (B s.drift S (0 : Fin n → ℝ) i)
    have h2 := totalDegree_pderiv_le_pred i (B s.drift S (0 : Fin n → ℝ) j)
    have h := pderiv_B_sub s.drift S (0 : Fin n → ℝ) i j
    have h' := congrArg totalDegree (neg_eq_iff_eq_neg.mpr h)
    rw [← h', totalDegree_neg]
    refine (totalDegree_sub _ _).trans ?_
    omega

/-- An affine multiplier does not depend on the tail coordinate (§3, last step). -/
theorem pderiv_eq_zero_of_affine_mem {s : OperatorSystem n} (hs : s.Normalized)
    (h1 : (1 : WeylAlgebra (Fin n) ℝ) ∈ s.algebra) {p : Poly n} (hp : M p ∈ s.algebra)
    (hd : p.totalDegree ≤ 1) {k : Fin n} (hk : n - 1 ≤ k.val) : pderiv k p = 0 := by
  classical
  set q : Poly n := p - C (p.coeff 0) with hq
  have hqm : M q ∈ s.algebra := by
    rw [hq, M_sub, M_C, Algebra.algebraMap_eq_smul_one]
    exact s.algebra.sub_mem hp (s.algebra.smul_mem _ h1)
  have hhom : q ∈ homogeneousSubmodule (Fin n) ℝ 1 := by
    rw [mem_homogeneousSubmodule]
    intro m hm
    rw [hq, coeff_sub, coeff_C] at hm
    by_cases h0 : 0 = m
    · rw [ite_eq_left h0, ← h0, sub_self] at hm
      exact (hm rfl).elim
    · rw [ite_eq_right h0, sub_zero] at hm
      have hle : ∑ i ∈ m.support, m i ≤ 1 := (le_totalDegree (mem_support_iff.mpr hm)).trans hd
      have hpos : ∑ i ∈ m.support, m i ≠ 0 := by
        intro hz
        apply h0
        ext i
        by_cases hi : i ∈ m.support
        · have hmi : m i = 0 := (Finset.sum_eq_zero_iff.mp hz) i hi
          simp [hmi]
        · have hmi : m i = 0 := by simpa using hi
          simp [hmi]
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
      omega
  have hlin : q ∈ s.linearSpace := ⟨hhom, hqm⟩
  rw [hs] at hlin
  have hzero : pderiv k q = 0 := by
    refine Submodule.span_induction (p := fun q _ => pderiv k q = 0) ?_ ?_ ?_ ?_ hlin
    · rintro _ ⟨i, hi, rfl⟩
      have hik : i ≠ k := by
        intro h
        have hi' : i.val < n - 1 := hi
        rw [h] at hi'
        omega
      exact pderiv_X_of_ne hik
    · exact map_zero _
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro a x _ hx
      rw [Derivation.map_smul, hx, smul_zero]
  have hpq : p = q + C (p.coeff 0) := by rw [hq]; ring
  rw [hpq, map_add, hzero, pderiv_C, add_zero]

/-- **Visible block, independence of the tail coordinate** (§3). -/
theorem visible_omega_tail_independent_of_sqSum {s : OperatorSystem n}
    (hf : s.FiniteDimensional) (hs : s.Normalized) {S : Finset (Fin n)}
    (hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra) (hr : s.quadraticRank = S.card)
    {i j : Fin n} (hi : i.val < n - 1) (hj : j.val < n - 1) {k : Fin n} (hk : n - 1 ≤ k.val) :
    pderiv k (ω s.drift i j) = 0 :=
  pderiv_eq_zero_of_affine_mem hs (one_mem hs hi) (omega_mem hs hi hj)
    (visible_omega_affine_of_sqSum hf hs hp hr hi hj) hk

/-! ### The canonical polynomial of `CorankOnePolynomial` -/

/-- The support of `canonicalPolynomial n k₁ k₂` for `k₂ ≤ 1`. -/
def canonicalSupport (n k₁ k₂ : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < k₁ ∨ (i.val = n - 1 ∧ k₂ = 1)

theorem canonicalPolynomial_eq_sqSum {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n - 1) (hk₂ : k₂ ≤ 1) :
    canonicalPolynomial n k₁ k₂ = sqSum (canonicalSupport n k₁ k₂) (0 : Fin n → ℝ) := by
  classical
  unfold canonicalPolynomial sqSum canonicalSupport xs
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hk : k₂ = 0 ∨ k₂ = 1 := by omega
  by_cases h1 : i.val < k₁
  · have h2 : ¬ i.val = n - 1 := by omega
    simp [h1, h2]
  · by_cases h2 : i.val = n - 1
    · rcases hk with hk | hk <;> simp [h2, hk]; omega
    · simp [h1, h2]

theorem card_canonicalSupport {k₁ k₂ : ℕ} (hn : 1 ≤ n) (hk₁ : k₁ ≤ n - 1) (hk₂ : k₂ ≤ 1) :
    (canonicalSupport n k₁ k₂).card = k₁ + k₂ := by
  classical
  have hk : k₂ = 0 ∨ k₂ = 1 := by omega
  have hsplit : canonicalSupport n k₁ k₂ =
      (Finset.univ.filter fun i : Fin n => i.val < k₁) ∪
        (if k₂ = 1 then {(⟨n - 1, by omega⟩ : Fin n)} else ∅) := by
    ext i
    rcases hk with hk | hk <;>
      simp [canonicalSupport, hk, Fin.ext_iff, or_comm]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i.val < k₁)
      (if k₂ = 1 then {(⟨n - 1, by omega⟩ : Fin n)} else ∅) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    rw [Finset.mem_filter] at hi
    split_ifs at hi'
    · rw [Finset.mem_singleton] at hi'
      rw [hi'] at hi
      have := hi.2
      simp at this
      omega
    · simp at hi'
  have hfirst : (Finset.univ.filter fun i : Fin n => i.val < k₁).card = k₁ := by
    have h := Fin.card_filter_val_lt (n := n) (m := k₁)
    rw [min_eq_right (by omega)] at h
    simpa using h
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hfirst]
  rcases hk with hk | hk <;> simp [hk]

/-- The case `k = 0` (`S = ∅`): the canonical polynomial is zero and lies in `E`. -/
theorem canonical_zero_zero (s : OperatorSystem n) : s.Canonical 0 0 := by
  have h : canonicalPolynomial n 0 0 = 0 := by simp [canonicalPolynomial]
  unfold Canonical
  rw [h, M_zero]
  exact s.algebra.zero_mem

/-- **Visible block, affineness** for a normalized eligible system in canonical form. -/
theorem visible_omega_affine {s : OperatorSystem n} (hn : 1 ≤ n) (he : s.Eligible)
    (hs : s.Normalized) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n - 1) (hk₂ : k₂ ≤ 1)
    (hcan : s.Canonical k₁ k₂) (hrank : s.quadraticRank = k₁ + k₂)
    {i j : Fin n} (hi : i.val < n - 1) (hj : j.val < n - 1) :
    (ω s.drift i j).totalDegree ≤ 1 := by
  unfold Canonical at hcan
  rw [canonicalPolynomial_eq_sqSum hk₁ hk₂] at hcan
  exact visible_omega_affine_of_sqSum he.1 hs hcan
    (hrank.trans (card_canonicalSupport hn hk₁ hk₂).symm) hi hj

/-- **Visible block, independence of the tail coordinate** in canonical form. -/
theorem visible_omega_tail_independent {s : OperatorSystem n} (hn : 1 ≤ n) (he : s.Eligible)
    (hs : s.Normalized) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n - 1) (hk₂ : k₂ ≤ 1)
    (hcan : s.Canonical k₁ k₂) (hrank : s.quadraticRank = k₁ + k₂)
    {i j : Fin n} (hi : i.val < n - 1) (hj : j.val < n - 1) {k : Fin n} (hk : n - 1 ≤ k.val) :
    pderiv k (ω s.drift i j) = 0 :=
  pderiv_eq_zero_of_affine_mem hs (one_mem hs hi) (omega_mem hs hi hj)
    (visible_omega_affine hn he hs hk₁ hk₂ hcan hrank hi hj) hk

/-! ## Stage 3: the tail column -/

/-- `Y_i = [L₀, D_i] = ∑_a ω_{ia} D_a + ½ (∑_a ∂_a ω_{ia} + ∂_i η)`. -/
theorem lie_generator_D (s : OperatorSystem n) (i : Fin n) :
    ⁅s.generator, D s.drift i⁆ =
      (∑ a, M (ω s.drift i a) * D s.drift a) +
        M ((2⁻¹ : ℝ) • ((∑ a, pderiv a (ω s.drift i a)) + pderiv i s.eta)) := by
  unfold generator
  rw [ComplementBrackets.lie_L₀_D, smul_add, M_add, M_smul, M_smul, add_assoc]

/-- `Y_i ∈ E` for a visible index. -/
theorem lie_generator_D_mem {s : OperatorSystem n} (hs : s.Normalized) {i : Fin n}
    (hi : i.val < n - 1) : ⁅s.generator, D s.drift i⁆ ∈ s.algebra :=
  s.algebra.lie_mem s.generator_mem (D_mem hs hi)

/-- A first-order element with affine visible coefficients has affine last coefficient.
This property is proved in Curvature.LastCoefficient. -/
def TailCriterion (s : OperatorSystem n) : Prop :=
  ∀ (w : Fin n → Poly n) (g : Poly n),
    (∑ a, M (w a) * D s.drift a) + M g ∈ s.algebra →
    (∀ a : Fin n, a.val < n - 1 → (w a).totalDegree ≤ 1) →
    ∀ a : Fin n, (w a).totalDegree ≤ 1

/-- The visible rows of Ω are affine, given the visible block and `TailCriterion`. -/
theorem omega_row_affine {s : OperatorSystem n} (hs : s.Normalized)
    (hvis : ∀ i j : Fin n, i.val < n - 1 → j.val < n - 1 → (ω s.drift i j).totalDegree ≤ 1)
    (htail : s.TailCriterion) {i : Fin n} (hi : i.val < n - 1) (a : Fin n) :
    (ω s.drift i a).totalDegree ≤ 1 := by
  refine htail (fun a => ω s.drift i a)
    ((2⁻¹ : ℝ) • ((∑ a, pderiv a (ω s.drift i a)) + pderiv i s.eta)) ?_ (fun a ha => hvis i a hi ha) a
  rw [← lie_generator_D]
  exact lie_generator_D_mem hs hi

/-! ## Stage 4: all entries of Ω -/

/-- All entries of Ω are affine once the visible block is affine and `TailCriterion` holds. -/
theorem omega_affine_of_visible {s : OperatorSystem n} (hs : s.Normalized)
    (hvis : ∀ i j : Fin n, i.val < n - 1 → j.val < n - 1 → (ω s.drift i j).totalDegree ≤ 1)
    (htail : s.TailCriterion) (i j : Fin n) : (ω s.drift i j).totalDegree ≤ 1 := by
  by_cases hi : i.val < n - 1
  · exact omega_row_affine hs hvis htail hi j
  · by_cases hj : j.val < n - 1
    · rw [ω_antisymm, totalDegree_neg]
      exact omega_row_affine hs hvis htail hj i
    · have hij : i = j := by
        apply Fin.ext
        have := i.isLt
        have := j.isLt
        omega
      rw [hij]
      simp [ω]

/-- The Wong matrix is affine by the last-coefficient criterion. -/
theorem omega_affine {s : OperatorSystem n} (hn : 2 ≤ n) (he : s.Eligible)
    (hs : s.Normalized) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n - 1) (hk₂ : k₂ ≤ 1)
    (hcan : s.Canonical k₁ k₂) (hrank : s.quadraticRank = k₁ + k₂)
    (htail : s.TailCriterion) (i j : Fin n) : (ω s.drift i j).totalDegree ≤ 1 :=
  omega_affine_of_visible hs
    (fun _ _ hi hj => visible_omega_affine (by omega) he hs hk₁ hk₂ hcan hrank hi hj) htail i j

end OperatorSystem

end

end MitterLean.CorankOnePolynomial
