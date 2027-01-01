module

public import MitterLean.Support.WithLast
public import MitterLean.Constant.Visible

@[expose] public section

/-!
# Multipliers in canonical coordinates with visible support

The maximal Hessian forces all quadratic terms into the support. The
Euler bracket removes those terms and detects the last linear coefficient.
-/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra
open scoped BigOperators

noncomputable section

variable {n k : ℕ} {s : OperatorSystem n}
  {G : Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ}
  {d : Fin (n - 1 - k) → ℝ}

/-- In the canonical rank pair `(k,0)`, the Hessian of an estimation-algebra
multiplier vanishes whenever either index is outside the quadratic support. -/
theorem multiplier_hessian_off_support {p : Poly n} (hn : 3 ≤ n) (he : s.Eligible)
    (_hk : k ≤ n - 2) (hp : s.Canonical k 0) (hr : s.quadraticRank = k)
    (hm : M p ∈ s.algebra) (i j : Fin n) (hij : k ≤ i.val ∨ k ≤ j.val) :
    pderiv i (pderiv j p) = 0 := by
  obtain ⟨c, b, A, hA, hpA⟩ := exists_symmetric_representation p (degree_le_two he.1 hm)
  rw [affineQuadratic_eq_expanded] at hpA
  have hk' : k ≤ n - 1 := by omega
  have hcard := card_canonicalSupport (by omega : 1 ≤ n) hk' (by decide : (0 : ℕ) ≤ 1)
  unfold Canonical at hp
  rw [canonicalPolynomial_eq_sqSum hk' (by decide : (0 : ℕ) ≤ 1)] at hp
  have hsupport := quadratic_support hp (hr.trans (by simpa using hcard.symm))
    c b A hA (hpA ▸ hm)
  have hout (l : Fin n) (hl : k ≤ l.val) : l ∉ canonicalSupport n k 0 := by
    simp [canonicalSupport, Nat.not_lt.mpr hl]
  have hAi := hsupport i j (hij.imp (hout i) (hout j))
  have hAj := hsupport j i (hij.symm.imp (hout j) (hout i))
  rw [hpA, pderiv_pderiv_expanded, hAi, hAj, add_zero, map_zero]

theorem degree_le_succ_of_partials {p : Poly n} {b : ℕ}
    (h : ∀ i : Fin n, (pderiv i p).totalDegree ≤ b) :
    p.totalDegree ≤ b + 1 := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  by_cases hm0 : m = 0
  · simp [hm0]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, m i ≠ 0 := by
    by_contra! hall
    exact hm0 (Finsupp.ext hall)
  let a := m - Finsupp.single i 1
  have ha : a + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : j = i
    · subst j
      simp only [a, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    · simp [a, Finsupp.single_eq_of_ne hj]
  have ham : a ∈ (pderiv i p).support := by
    rw [mem_support_iff, coeff_pderiv, ha]
    exact mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_add_one_ne_zero _)
  have hb := (Finset.le_sup (f := fun d : Fin n →₀ ℕ => d.sum fun _ e => e) ham).trans (h i)
  rw [← ha, Finsupp.sum_add_index']
  · simpa using Nat.add_le_add_right hb 1
  · intro
    rfl
  · intros
    rfl

open CorankOneEuler CorankOneVisibleSupport in
theorem multiplier_tail_zero (hn : 3 ≤ n) (he : s.Eligible)
    (hs : s.Normalized) (hk : k ≤ n - 2) (hp : s.Canonical k 0)
    (hr : s.quadraticRank = k) (hy : y.val = n - 1)
    {p : Poly n} (hm : M p ∈ s.algebra) : pderiv y p = 0 := by
  classical
  let S := canonicalSupport n k 0
  have hS (i : Fin n) : i ∈ S ↔ i.val < k := by simp [S, canonicalSupport]
  have hsq : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra := by
    rw [← canonicalPolynomial_eq_sqSum (show k ≤ n - 1 by omega) (by decide : (0 : ℕ) ≤ 1)]
    exact hp
  let q := (2 : ℝ) • p - eulerS S 0 p
  have hq : M q ∈ s.algebra := by
    rw [show q = (2 : ℝ) • p - eulerS S 0 p from rfl, M_sub, M_smul]
    exact s.algebra.sub_mem (s.algebra.smul_mem _ hm) (eulerS_mem (by omega) hs hsq hm)
  have hess (i j : Fin n) : pderiv i (pderiv j q) = 0 := by
    by_cases hi : i.val < k
    · by_cases hj : j.val < k
      · have hd := degree_le_two he.1 hm
        have hjd := totalDegree_pderiv_le_pred j p
        have hc := pderiv_eq_C_of_affine (by omega : (pderiv j p).totalDegree ≤ 1) i
        simp only [q, map_sub, Derivation.map_smul, pderiv_eulerS, map_add, hS, hi, hj,
          ite_true, one_smul]
        rw [hc]
        simp [eulerS, two_smul]
      · exact multiplier_hessian_off_support hn he hk hp hr hq i j (Or.inr (by omega))
    · exact multiplier_hessian_off_support hn he hk hp hr hq i j (Or.inl (by omega))
  have hd : q.totalDegree ≤ 1 := by
    apply degree_le_succ_of_partials (b := 0)
    intro j
    obtain ⟨c, hc⟩ := eq_C_of_pderiv_eq_zero (fun i => hess i j)
    simp [hc]
  have h1 := one_mem hs (i := ⟨0, by omega⟩) (by change 0 < n-1; omega)
  have hz := pderiv_eq_zero_of_affine_mem hs h1 hq hd (k := y) (by omega)
  have hlast : eulerS S (0 : Fin n → ℝ) (pderiv y p) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [multiplier_hessian_off_support hn he hk hp hr hm i y (Or.inr (by omega)), mul_zero]
  simp only [q, map_sub, Derivation.map_smul, pderiv_eulerS, hS, show ¬y.val < k by omega,
    ite_false, zero_smul, hlast, add_zero, sub_zero] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end
end MitterLean.CorankOnePolynomial.OperatorSystem
