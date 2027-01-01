module

public import MitterLean.Support.Forms
public import MitterLean.Support.Multipliers
public import MitterLean.Curvature.LastCoefficient

@[expose] public section

/-!
# Normalizing the corrected derivative

A nonzero coefficient of the visible slope matrix gives a derivative in
the last direction up to a scalar term. The support Euler bracket removes
its supported part. The last-coefficient criterion then bounds the degree.
-/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra
open scoped BigOperators

noncomputable section

variable {n k : ℕ} {s : OperatorSystem n}
  {G : Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ}
  {d : Fin (n - 1 - k) → ℝ}

private theorem complement_visible (i : Fin (n - 1 - k)) :
    (visibleComplementIndex n k i).val < n - 1 := by
  have := i.isLt
  change k + i.val < n - 1
  omega

private theorem complement_injective : Function.Injective (visibleComplementIndex n k) := by
  intro i j h
  have hh := congrArg Fin.val h
  change k + i.val = k + j.val at hh
  exact Fin.ext (by omega)

theorem pderiv_tail_column {y : Fin n} (hy : y.val = n - 1)
    {j : Fin (n - 1 - k)} {c : ℝ}
    (h : ω s.drift (visibleComplementIndex n k j) y =
      C c + (∑ l, C (G j l) * X (visibleComplementIndex n k l)) + C (d j) * X y)
    (i : Fin (n - 1 - k)) :
    pderiv (visibleComplementIndex n k i) (ω s.drift (visibleComplementIndex n k j) y) =
      C (G j i) := by
  classical
  have hiy : visibleComplementIndex n k i ≠ y := by
    intro he
    have hh := complement_visible (n := n) (k := k) i
    rw [he, hy] at hh
    omega
  rw [h]
  simp only [map_add, map_sum, Derivation.leibniz, pderiv_C,
    zero_add, pderiv_X, Pi.single_apply]
  simp only [ite_eq_right hiy.symm, smul_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    have hne : visibleComplementIndex n k l ≠ visibleComplementIndex n k i :=
      fun he => hli (complement_injective he)
    simp [hne]
  · simp

/-- The first double commutator with nonzero tail coefficient produces a corrected
tail derivative in the concrete estimation algebra. -/
theorem corrected_tail_mem (hn : 3 ≤ n) (he : s.Eligible) (hs : s.Normalized)
    (hk : k ≤ n - 2) (hp : s.Canonical k 0) (hr : s.quadraticRank = k)
    (ht : tailComplementForm s k G d) (hG : G ≠ 0) :
    ∃ (y : Fin n) (g : Poly n), y.val = n - 1 ∧ D s.drift y + M g ∈ s.algebra := by
  classical
  obtain ⟨hn', ht⟩ := ht
  let y : Fin n := ⟨n - 1, by omega⟩
  have hne : ∃ j i, G j i ≠ 0 := by
    by_contra! h
    exact hG (Matrix.ext fun j i => h j i)
  obtain ⟨j, i, hij⟩ := hne
  let a := visibleComplementIndex n k i
  let b := visibleComplementIndex n k j
  have ha : a.val < n - 1 := complement_visible i
  have hb : b.val < n - 1 := complement_visible j
  obtain ⟨_, hj⟩ := ht j
  have hy : pderiv a (ω s.drift b y) = C (G j i) := pderiv_tail_column rfl hj i
  have hvis (l : Fin n) (hl : l ≠ y) : ∃ c : ℝ, pderiv a (ω s.drift b l) = C c := by
    have hlv : l.val < n - 1 := by
      by_contra! hnlt
      exact hl (Fin.ext (by have := l.isLt; change l.val = n - 1; omega))
    exact ⟨OperatorSystem.slope s b l a,
      OperatorSystem.pderiv_eq_C_of_affine
        (visible_omega_affine (by omega) he hs (show k ≤ n - 1 by omega)
          (by decide : (0 : ℕ) ≤ 1) hp (by simpa using hr) hb hlv) a⟩
  have hsum : (∑ l ∈ Finset.univ.erase y, M (pderiv a (ω s.drift b l)) * D s.drift l)
      ∈ s.algebra := by
    apply Submodule.sum_mem s.algebra.toSubmodule
    intro l hl
    have hly := (Finset.mem_erase.mp hl).1
    obtain ⟨c, hc⟩ := hvis l hly
    have hlv : l.val < n - 1 := by
      by_contra! hh
      exact hly (Fin.ext (by have := l.isLt; change l.val = n - 1; omega))
    rw [hc, M_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact s.algebra.smul_mem c (D_mem hs hlv)
  have hbr := s.algebra.lie_mem (D_mem hs ha) (lie_generator_D_mem hs hb)
  change ⁅D s.drift a, ⁅L₀ s.drift s.eta, D s.drift b⁆⁆ ∈ s.algebra at hbr
  rw [ComplementBrackets.lie_D_lie_L₀_D,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ y), hy,
    M_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, add_assoc] at hbr
  have hm := s.algebra.sub_mem hbr hsum
  rw [add_comm, add_sub_cancel_right] at hm
  refine ⟨y, (G j i)⁻¹ • ComplementBrackets.multiplier s.drift s.eta a b, rfl, ?_⟩
  simpa only [smul_add, smul_smul, inv_mul_cancel₀ hij, one_smul, M_smul] using
    s.algebra.smul_mem (G j i)⁻¹ hm

/-- Commuting a corrected tail derivative with a visible derivative gives a
multiplier in the concrete estimation algebra. -/
theorem residual_mem {y i : Fin n} {g : Poly n}
    (hs : s.Normalized) (hi : i.val < n - 1)
    (hQ : D s.drift y + M g ∈ s.algebra) :
    M (pderiv i g - ω s.drift i y) ∈ s.algebra := by
  have h := s.algebra.lie_mem (D_mem hs hi) hQ
  rw [lie_add, lie_D_D, lie_D_M, ω_antisymm s.drift y i, add_comm, ← M_add,
    ← sub_eq_add_neg] at h
  exact h

theorem residual_closed (hn : 3 ≤ n) (he : s.Eligible) (hs : s.Normalized)
    (hk : k ≤ n - 2) (hp : s.Canonical k 0) (hr : s.quadraticRank = k)
    {y i j : Fin n} (hy : y.val = n - 1)
    (hi : i.val < n - 1) (hj : j.val < n - 1) (g : Poly n) :
    pderiv i (pderiv j g - ω s.drift j y) =
      pderiv j (pderiv i g - ω s.drift i y) := by
  have h := ω_cyclic s.drift i j y
  have hz := visible_omega_tail_independent (by omega : 1 ≤ n) he hs
    (show k ≤ n - 1 by omega) (by decide : (0 : ℕ) ≤ 1) hp (by simpa using hr)
    hi hj (show n - 1 ≤ y.val by rw [hy])
  rw [ω_antisymm s.drift y i, map_neg, hz, add_zero, ← sub_eq_add_neg, sub_eq_zero] at h
  rw [map_sub, map_sub, MvPolynomial.pderiv_comm i j, h]

open CorankOneEuler in
/-- The support Euler bracket removes every term of the tail correction that
depends on a supported coordinate. The removed polynomial is a multiplier in
the estimation algebra. -/
theorem normalize_correction (hn : 3 ≤ n) (he : s.Eligible)
    (hs : s.Normalized) (hk : k ≤ n - 2) (hp : s.Canonical k 0)
    (hc : supportedCurvatureConstant s k) {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (hQ : D s.drift y + M g ∈ s.algebra) :
    ∃ p : Poly n, M p ∈ s.algebra ∧
      D s.drift y + M (g - p) ∈ s.algebra ∧
      ∀ i : Fin n, i.val < k → pderiv i (g - p) = 0 := by
  classical
  let S := canonicalSupport n k 0
  have hS (i : Fin n) : i ∈ S ↔ i.val < k := by simp [S, canonicalSupport]
  have hyS : y ∉ S := fun h => by have := (hS y).mp h; omega
  have hK : K s.drift S 0 ∈ s.algebra := by
    apply K_mem s.drift s.eta S 0 s.generator_mem
    · rw [← canonicalPolynomial_eq_sqSum (show k ≤ n - 1 by omega) (by decide : (0 : ℕ) ≤ 1)]
      exact hp
    · exact one_mem hs (i := ⟨0, by omega⟩) (by change 0 < n - 1; omega)
  have hB : M (B s.drift S 0 y) ∈ s.algebra := by
    rw [B, M_sum]
    apply Submodule.sum_mem s.algebra.toSubmodule
    intro i hi
    obtain ⟨c, hc'⟩ := hc i y (Or.inl ((hS i).mp hi))
    have hiv : i.val < n - 1 := by have := (hS i).mp hi; omega
    rw [hc', show xs (0 : Fin n → ℝ) i * C c = c • X i by
      simp [xs, Algebra.smul_def, mul_comm]]
    rw [M_smul]
    exact s.algebra.smul_mem c (X_mem hs hiv)
  let E := eulerS S (0 : Fin n → ℝ)
  have hEg : M (E g) ∈ s.algebra := by
    have h := s.algebra.lie_mem hQ hK
    rw [add_lie, lie_D_K_of_notMem s.drift S 0 hyS, lie_M_K,
      ← sub_eq_add_neg] at h
    simpa using s.algebra.sub_mem hB h
  have hEEg : M (E (E g)) ∈ s.algebra := by
    have h := s.algebra.lie_mem hEg hK
    rw [lie_M_K] at h
    simpa using s.algebra.neg_mem h
  let p : Poly n := (2⁻¹ : ℝ) • ((3 : ℝ) • E g - E (E g))
  have hpM : M p ∈ s.algebra := by
    simp only [p, M_smul, M_sub]
    exact s.algebra.smul_mem _ (s.algebra.sub_mem (s.algebra.smul_mem _ hEg) hEEg)
  refine ⟨p, hpM, ?_, ?_⟩
  · simpa only [M_sub, ← add_sub_assoc] using s.algebra.sub_mem hQ hpM
  · intro i hi
    ext m
    rw [coeff_pderiv]
    let a := m + Finsupp.single i 1
    have hai : 0 < a i := by simp [a]
    let w := ∑ j ∈ S, a j
    have hwi : a i ≤ w := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) ((hS i).mpr hi)
    have hc₀ : (g - p).coeff a = 0 := by
      have hcoef (q : Poly n) : (E q).coeff a = (w : ℝ) * q.coeff a :=
        coeff_eulerS S a q
      simp only [p, coeff_sub, coeff_smul, smul_eq_mul, hcoef]
      by_cases hw : 2 < w
      · have hsupp : w ≤ ∑ j ∈ a.support, a j := by
          dsimp [w]
          rw [← Finset.sum_filter_ne_zero]
          apply Finset.sum_le_sum_of_subset
          intro j hj
          exact Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hj).2
        have hzero : (E g).coeff a = 0 :=
          coeff_eq_zero_of_totalDegree_lt (by have := degree_le_two he.1 hEg; omega)
        have hw₀ : (w : ℝ) ≠ 0 := by exact_mod_cast (show w ≠ 0 by omega)
        have hg₀ := (mul_eq_zero.mp ((hcoef g).symm.trans hzero)).resolve_left hw₀
        simp [hg₀]
      · have hw' : w = 1 ∨ w = 2 := by omega
        rcases hw' with h | h <;> rw [h] <;> norm_num <;> ring
    rw [show m + Finsupp.single i 1 = a from rfl, hc₀]
    simp

/-- After the Euler correction the visible residuals have zero Hessian, and
the tail derivative of each visible residual vanishes. -/
theorem normalized_residual {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (hn : 3 ≤ n) (he : s.Eligible) (hs : s.Normalized)
    (hk : k ≤ n - 2) (hp : s.Canonical k 0) (hr : s.quadraticRank = k)
    (hc : supportedCurvatureConstant s k) (hQ : D s.drift y + M g ∈ s.algebra)
    (hg : ∀ l : Fin n, l.val < k → pderiv l g = 0)
    {i : Fin n} (hi : i.val < n - 1) :
    let F := pderiv i g - ω s.drift i y
    F.totalDegree ≤ 1 ∧ pderiv y F = 0 := by
  let F := pderiv i g - ω s.drift i y
  have hF : M F ∈ s.algebra := residual_mem hs hi hQ
  have hsupport (l : Fin n) (hl : l.val < k) : pderiv l F = 0 := by
    have hlv : l.val < n - 1 := by omega
    obtain ⟨c, hc'⟩ := hc l y (Or.inl hl)
    rw [show pderiv l F = pderiv l (pderiv i g - ω s.drift i y) from rfl,
      residual_closed hn he hs hk hp hr hy hlv hi, hg l hl, hc']
    simp
  have hH (a b : Fin n) : pderiv a (pderiv b F) = 0 := by
    by_cases hb : b.val < k
    · rw [hsupport b hb, map_zero]
    · exact multiplier_hessian_off_support hn he hk hp hr hF a b (Or.inr (by omega))
  have hd : F.totalDegree ≤ 1 := by
    apply degree_le_succ_of_partials (b := 0)
    intro j
    obtain ⟨c, hc⟩ := eq_C_of_pderiv_eq_zero (fun i => hH i j)
    simp [hc]
  exact ⟨hd, pderiv_eq_zero_of_affine_mem hs (one_mem hs hi) hF hd (by rw [hy])⟩

/-- The first bracket of the corrected derivative has the residuals as coefficients. -/
theorem corrected_tail_field (y : Fin n) (g : Poly n) :
    ⁅s.generator, D s.drift y + M g⁆ =
      s.tailField (fun i => pderiv i g - ω s.drift i y)
        ((2⁻¹ : ℝ) • ((∑ i, pderiv i (pderiv i g - ω s.drift i y)) + pderiv y s.eta)) := by
  rw [lie_add, lie_generator_D, generator, lemma_2_14_0, tailField]
  simp only [ω_antisymm s.drift y, sub_eq_add_neg, map_add, M_add, M_smul, add_mul,
    Finset.sum_add_distrib, smul_add]
  abel

/-- The last-coefficient criterion applied to the corrected bracket gives
the degree bound on the correction itself, including the pure last term. -/
theorem corrected_degree {y : Fin n} {g : Poly n}
    (hn : 3 ≤ n) (he : s.Eligible) (hs : s.Normalized) (hk : k ≤ n - 2)
    (hp : s.Canonical k 0) (hr : s.quadraticRank = k)
    (hQ : D s.drift y + M g ∈ s.algebra)
    (hF : ∀ i : Fin n, i.val < n - 1 → (pderiv i g - ω s.drift i y).totalDegree ≤ 1) :
    g.totalDegree ≤ 2 := by
  have hm := s.algebra.lie_mem s.generator_mem hQ
  rw [corrected_tail_field] at hm
  have hw := tailCriterion he.1 hs (by omega) _ _ hm hF
  apply degree_le_succ_of_partials (b := 1)
  intro i
  have hω := omega_affine_of_canonical (by omega) he hs (by omega) (by decide) hp
    (by simpa using hr) i y
  simpa only [sub_add_cancel] using (totalDegree_add _ _).trans (max_le (hw i) hω)

/-- The first symbol of the corrected tail bracket has the visible residuals
as coefficients and has tail coefficient `pderiv y g`. -/
theorem corrected_bracket_symbol (y : Fin n) (g : Poly n) :
    let B := ⁅s.generator, D s.drift y + M g⁆
    opOrder B ≤ 1 ∧ orderSymbol 1 B =
      ∑ i : Fin n, X (Sum.inr i) *
        rename Sum.inl (pderiv i g - ω s.drift i y) := by
  dsimp only
  rw [corrected_tail_field]
  simpa only [mul_comm] using s.tailField_symbol (fun i => pderiv i g - ω s.drift i y)
    ((2⁻¹ : ℝ) • ((∑ i, pderiv i (pderiv i g - ω s.drift i y)) + pderiv y s.eta))

/-- The only possibly tail-dependent first symbol coefficient is the tail derivative
of the correction. -/
theorem corrected_bracket_tail_symbol {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n}
    (hF : ∀ i : Fin n, i.val < n - 1 → pderiv y (pderiv i g - ω s.drift i y) = 0) :
    pderiv (Sum.inl y) (orderSymbol 1 ⁅s.generator, D s.drift y + M g⁆) =
      X (Sum.inr y) * rename Sum.inl (pderiv y (pderiv y g)) := by
  classical
  rw [(corrected_bracket_symbol (s := s) y g).2, map_sum]
  simp only [pderiv_mul, pderiv_X_of_ne Sum.inr_ne_inl, zero_mul,
    zero_add, pderiv_rename Sum.inl_injective]
  rw [Finset.sum_eq_single y]
  · simp [ω, sub_self]
  · intro i _ hiy
    have hi : i.val < n - 1 := by
      have hi' := i.isLt
      by_contra hn
      exact hiy (Fin.ext (by omega))
    rw [hF i hi, map_zero, mul_zero]
  · simp

/-- Coefficients of the visible-complement derivative of the corrected tail operator. -/
def residualMatrix (s : OperatorSystem n) (k : ℕ) (y : Fin n) (g : Poly n) :
    Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ :=
  fun i j =>
    let a := visibleComplementIndex n k i
    let b := visibleComplementIndex n k j
    (pderiv b (pderiv a g - ω s.drift a y)).coeff 0

end
end MitterLean.CorankOnePolynomial.OperatorSystem
