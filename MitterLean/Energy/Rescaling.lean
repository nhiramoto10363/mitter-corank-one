module

public import MitterLean.Energy.Weights
public import MitterLean.Energy.Bound

@[expose] public section

/-!
# Weighted rescaling with bounded offsets

After clearing denominators the expression `t^d P(t^{-w} x + z)` extends
continuously to `t = 0`. At zero offset its value there is the weighted
degree-`d` part of `P` evaluated at `x`. Joint continuity controls an
entire ball of offsets with a radius independent of `t`.
-/

namespace MitterLean.Energy

open MvPolynomial CorankOneConstantCurvature

noncomputable section

variable {n : ℕ} {w : Fin n → ℕ} {p : MvPolynomial (Fin n) ℝ} {d : ℕ}

def center (w : Fin n → ℕ) (x : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i => x i / t ^ w i

def rescale (w : Fin n → ℕ) (d : ℕ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (tz : ℝ × (Fin n → ℝ)) : ℝ :=
  ∑ m ∈ p.support, p.coeff m * tz.1 ^ (d - Finsupp.weight w m) *
    ∏ i ∈ m.support, (x i + tz.1 ^ w i * tz.2 i) ^ m i

theorem continuous_rescale (w : Fin n → ℕ) (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : Continuous (rescale w d p x) := by
  unfold rescale
  fun_prop

theorem rescale_zero (hp : WLe w d p) (x : Fin n → ℝ) :
    rescale w d p x 0 = eval x (weightedHomogeneousComponent w d p) := by
  rw [weightedHomogeneousComponent_apply, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, add_zero]
  by_cases he : Finsupp.weight w m = d
  · rw [ite_eq_left he, he, Nat.sub_self, pow_zero, mul_one, eval_monomial]
    rfl
  · have h := hp _ (mem_support_iff.mp hm)
    rw [ite_eq_right he, zero_pow (by omega : d - Finsupp.weight w m ≠ 0), mul_zero, zero_mul]

theorem rescale_eq (hp : WLe w d p) (x z : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) :
    rescale w d p x (t,z) = t^d * eval (center w x t + z) p := by
  conv_rhs => rw [p.as_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hx (i) : x i + t ^ w i * z i = t ^ w i * (center w x t + z) i := by
    rw [Pi.add_apply, center, mul_add, mul_div_cancel₀ _ (pow_ne_zero _ ht)]
  have hw : (∏ i ∈ m.support, (t ^ w i) ^ m i) = t ^ Finsupp.weight w m := by
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum,
      smul_eq_mul, Nat.mul_comm]
  simp only [hx, mul_pow, Finset.prod_mul_distrib, hw, eval_monomial]
  rw [← mul_assoc, mul_assoc (p.coeff m), ← pow_add,
    Nat.sub_add_cancel (hp _ (mem_support_iff.mp hm)), mul_comm (p.coeff m), mul_assoc]
  rfl

theorem drop_top (hp : WLe w (d+1) p)
    (he : ∀ x, eval x (weightedHomogeneousComponent w (d+1) p) = 0) : WLe w d p := by
  have hz : weightedHomogeneousComponent w (d+1) p = 0 :=
    MvPolynomial.funext fun x => (he x).trans (map_zero _).symm
  intro m hm
  have h := hp _ hm
  by_contra! hgt
  have hx := congrArg (fun q : MvPolynomial (Fin n) ℝ => q.coeff m) hz
  rw [coeff_weightedHomogeneousComponent, ite_eq_left (by omega)] at hx
  exact hm hx

/-- Test a continuous expression along centers `x(t)` with all sufficiently
small offsets. The estimate on balls is needed only for positive `t`. -/
theorem limit_nonneg {F : (Fin n → ℝ) → ℝ} (hF : BallBound F)
    (x : ℝ → Fin n → ℝ) {G : ℝ × (Fin n → ℝ) → ℝ} (hc : Continuous G)
    (hd : 0 < d) (he : ∀ t : ℝ, 0 < t → ∀ z, G (t,z) = t^d * F (x t + z)) :
    0 ≤ G 0 := by
  by_contra! hn
  let a := G 0 / 2
  have ha : a < 0 := by unfold a; linarith
  obtain ⟨ε,hε,hG⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually_lt (continuousAt_const (y := a))
      (by change G 0 < a; unfold a; linarith))
  obtain ⟨c,hc'⟩ := hF ε hε
  have hc0 : Continuous (fun t : ℝ => t^d * c) := by fun_prop
  obtain ⟨δ,hδ,hg⟩ := Metric.mem_nhds_iff.mp
    ((continuousAt_const (y := a)).eventually_lt (hc0.continuousAt (x := 0))
      (by simpa [zero_pow hd.ne'] using ha))
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hε hδ)
  obtain ⟨z,hz,hz'⟩ := hc' (x t)
  have h1 : a < t^d * c := hg (show t ∈ Metric.ball (0 : ℝ) δ by
    simpa [Metric.mem_ball, abs_of_pos ht] using (lt_min_iff.mp ht').2)
  have h2 : G (t,z) < a := hG (show (t,z) ∈ Metric.ball 0 ε by
    simpa [Metric.mem_ball, Prod.norm_mk, abs_of_pos ht] using
      And.intro (lt_min_iff.mp ht').1 hz)
  rw [he t ht] at h2
  exact (not_lt.mpr (mul_le_mul_of_nonneg_left hz' (pow_nonneg ht.le d))) (h2.trans h1)

end

end MitterLean.Energy
