module

public import MitterLean.Correction.Compatibility

@[expose] public section

/-!
# The fourth homogeneous component of the potential

The fourth partials agree with those of the square of the quadratic
correction. Its Hessian contains the visible slope matrix.
-/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra
open scoped BigOperators

noncomputable section

variable {n k : ℕ} {s : OperatorSystem n}
  {G : Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ}
  {d : Fin (n - 1 - k) → ℝ}

theorem quadratic_hessian (g : Poly n) (a b : Fin n) :
    pderiv a (pderiv b (homogeneousComponent 2 g)) =
      C ((pderiv a (pderiv b g)).coeff 0) := by
  rw [← homogeneousComponent_pderiv b 2 (by decide),
    ← homogeneousComponent_pderiv a 1 (by decide), homogeneousComponent_zero]

private theorem quadratic_square_fourth {q : Poly n} {H : Fin n → Fin n → ℝ}
    (hH : ∀ a b, pderiv a (pderiv b q) = C (H a b)) (u v i j : Fin n) :
    pderiv u (pderiv v (pderiv i (pderiv j (q ^ 2)))) =
      C (2 * (H v j * H u i + H u j * H v i + H i j * H u v)) := by
  simp only [pow_two, pderiv_mul, map_add, hH, pderiv_C, zero_mul, mul_zero,
    zero_add, add_zero]
  simp only [map_mul, map_add, map_ofNat]
  ring

set_option maxHeartbeats 1000000 in
/-- When Φ vanishes, the quartic potential is the square of the quadratic correction. -/
theorem phi_zero_quartic {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (hc : supportedCurvatureConstant s k)
    (ht : tailComplementForm s k G d)
    (hg : ∀ l : Fin n, l.val < k → pderiv l g = 0)
    (hF : ∀ l : Fin n, l.val < n - 1 →
      let F := pderiv l g - ω s.drift l y
      F.totalDegree ≤ 1 ∧ pderiv y F = 0)
    (hphi : residualMatrix s k y g = 0)
    (hcompat : HessianCompatibility s k y g)
    (heta : ∀ l : Fin n, l.val < k → pderiv l (homogeneousComponent 4 s.eta) = 0) :
    homogeneousComponent 4 s.eta = (homogeneousComponent 2 g) ^ 2 := by
  classical
  let q := homogeneousComponent 2 g
  let H := fun a b => (pderiv a (pderiv b g)).coeff 0
  have hH (a b : Fin n) : pderiv a (pderiv b q) = C (H a b) :=
    quadratic_hessian g a b
  have hB (l a b : Fin n) :
      (pderiv l (ω s.drift a b + pderiv b (if a = y then g else 0))).coeff 0 =
        if b = y then H l a else 0 := by
    by_cases hb : b = y
    · subst b
      by_cases ha : a = y
      · subst a
        simp [ω, H]
      · simpa [ha, H] using congrArg (fun p : Poly n => p.coeff 0)
          (phi_zero_tail_slopes hy hc ht hg hF hphi a l ha).2
    · by_cases ha : a = y
      · subst a
        simp [hb, (phi_zero_tail_slopes hy hc ht hg hF hphi b l hb).1]
      · simp only [ha, hb, ite_false, map_zero, add_zero]
        by_cases hl : l = y
        · subst l
          have hz := ω_cyclic s.drift y a b
          rw [ω_antisymm s.drift y a, map_neg,
            (phi_zero_tail_slopes hy hc ht hg hF hphi b a hb).2,
            (phi_zero_tail_slopes hy hc ht hg hF hphi a b ha).2,
            pderiv_comm b a g] at hz
          have hh : pderiv y (ω s.drift a b) = 0 := by linear_combination hz
          simp [hh]
        · exact phi_zero_visible_slopes_zero hy hc ht hg hF hphi hcompat l a b hl ha hb
  let r := homogeneousComponent 4 s.eta - q ^ 2
  have h4 (u v i j : Fin n) : pderiv u (pderiv v (pderiv i (pderiv j r))) = 0 := by
    by_cases huv : k ≤ u.val ∨ k ≤ v.val
    · have h := quartic_fourth_derivative_slopes hcompat i j u v huv
      dsimp only at h
      simp only [hB] at h
      rw [Finset.sum_eq_single y] at h
      · simp only [ite_true] at h
        simp only [r, map_sub, h, quadratic_square_fourth hH, H, sub_self]
      · intro a _ ha
        simp [ha]
      · simp
    · push Not at huv
      have hq : pderiv u q = 0 := by
        rw [← homogeneousComponent_pderiv u 2 (by decide), hg u huv.1, map_zero]
      have hr : pderiv u r = 0 := by
        simp [r, pow_two, heta u huv.1, hq]
      rw [pderiv_comm u v, pderiv_comm u i, pderiv_comm u j, hr]
      simp
  have hd : r.totalDegree ≤ 3 := by
    apply degree_le_succ_of_partials
    intro j
    apply degree_le_succ_of_partials
    intro i
    apply degree_le_succ_of_partials
    intro v
    obtain ⟨c, h⟩ := eq_C_of_pderiv_eq_zero (fun u => h4 u v i j)
    simp [h]
  have hq : q.IsHomogeneous 2 := homogeneousComponent_isHomogeneous 2 g
  have hq2 : (q ^ 2).IsHomogeneous 4 := by simpa only [pow_two] using hq.mul hq
  have hh : r.IsHomogeneous 4 := (homogeneousComponent_isHomogeneous _ _).sub hq2
  exact sub_eq_zero.mp ((homogeneousComponent_eq_self hh).symm.trans
    (homogeneousComponent_eq_zero 4 r (by omega)))

/-- In the zero-`Φ` branch the complement block of the Hessian of `g` is
exactly `G`. -/
theorem hessian_ne_zero {y : Fin n} (hy : y.val = n - 1) {g : Poly n}
    (ht : tailComplementForm s k G d) (hG : G ≠ 0) (hphi : residualMatrix s k y g = 0) :
    (fun i j : Fin n => (pderiv i (pderiv j g)).coeff 0 :
      Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
  obtain ⟨hn, ht⟩ := ht
  have hy' : (⟨n - 1, by omega⟩ : Fin n) = y := Fin.ext hy.symm
  intro hH
  apply hG
  apply Matrix.ext
  intro i j
  obtain ⟨c, hi⟩ := ht i
  have hC := pderiv_tail_column hy (by simpa only [hy'] using hi) j
  have hz := congrArg (fun A : Matrix _ _ ℝ => A i j) hphi
  have hHz := congrArg (fun A : Matrix _ _ ℝ =>
    A (visibleComplementIndex n k j) (visibleComplementIndex n k i)) hH
  change (pderiv (visibleComplementIndex n k j) (pderiv (visibleComplementIndex n k i) g)).coeff 0 = 0 at hHz
  change (pderiv (visibleComplementIndex n k j)
    (pderiv (visibleComplementIndex n k i) g - ω s.drift (visibleComplementIndex n k i) y)).coeff 0 = 0 at hz
  rw [map_sub, hC, coeff_sub, coeff_C, ite_eq_left rfl, hHz, zero_sub, neg_eq_zero] at hz
  exact hz

end
end MitterLean.CorankOnePolynomial.OperatorSystem
