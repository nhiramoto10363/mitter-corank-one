module

public import MitterLean.Energy.Rescaling

@[expose] public section

/-!
# The degree constraint from a lower bound on balls

A weighted cubic top term changes sign under reversal of the scaling
parameter. An observation of weighted degree at least two would produce
a negative square at a higher order. Neither is compatible with the bound.
-/

namespace MitterLean.Energy

open MvPolynomial CorankOneConstantCurvature

noncomputable section

variable {n m : ℕ} {w : Fin n → ℕ} {p q : MvPolynomial (Fin n) ℝ}

theorem BallBound.mono {F G : (Fin n → ℝ) → ℝ} (h : BallBound F) (hfg : ∀ x, F x ≤ G x) :
    BallBound G := by
  intro ε hε
  obtain ⟨c,hc⟩ := h ε hε
  refine ⟨c, fun x => ?_⟩
  obtain ⟨z,hz,hz'⟩ := hc x
  exact ⟨z,hz,hz'.trans (hfg _)⟩

theorem cubic_drop (h : BallBound (fun x => eval x p)) (hp : WLe w 3 p) : WLe w 2 p := by
  apply drop_top hp
  intro x
  rw [← rescale_zero hp x]
  have hpos := limit_nonneg h (center w x) (continuous_rescale w 3 p x)
    (by decide : 0 < 3) (fun _ ht z => rescale_eq hp x z ht.ne')
  have hneg := limit_nonneg h (fun t => center w x (-t))
    (G := fun tz => -rescale w 3 p x (-tz.1, tz.2))
    ((continuous_rescale w 3 p x).comp (continuous_fst.neg.prodMk continuous_snd)).neg
    (by decide : 0 < 3) (fun t ht z => by
      rw [rescale_eq hp x z (neg_ne_zero.mpr ht.ne')]
      ring)
  simp only [Prod.fst_zero, Prod.snd_zero, neg_zero, neg_nonneg] at hneg
  exact le_antisymm hneg hpos

private theorem drop_square (hp : WLe w 3 p)
    (h : BallBound (fun x => eval x p - (eval x q)^2)) {d : ℕ}
    (hq : WLe w (d+2) q) : WLe w (d+1) q := by
  apply drop_top hq
  intro x
  let G := fun tz : ℝ × (Fin n → ℝ) =>
    tz.1 ^ (2*d+1) * rescale w 3 p x tz - (rescale w (d+2) q x tz)^2
  have hc : Continuous G := ((continuous_fst.pow _).mul (continuous_rescale _ _ _ _)).sub
    ((continuous_rescale _ _ _ _).pow _)
  have he (t : ℝ) (ht : 0 < t) (z : Fin n → ℝ) : G (t,z) =
      t^(2*(d+2)) * (eval (center w x t + z) p - (eval (center w x t + z) q)^2) := by
    dsimp only [G]
    rw [rescale_eq hp x z ht.ne', rescale_eq hq x z ht.ne', mul_pow, ← pow_mul,
      ← mul_assoc, ← pow_add, show 2*d+1+3 = 2*(d+2) by omega,
      show (d+2)*2 = 2*(d+2) by omega, mul_sub]
  have htop := limit_nonneg h (center w x) hc (by omega : 0 < 2*(d+2)) he
  simp only [G, Prod.fst_zero, zero_pow (by omega : 2*d+1 ≠ 0), zero_mul, zero_sub,
    rescale_zero hq, neg_nonneg] at htop
  exact sq_eq_zero_iff.mp (le_antisymm htop (sq_nonneg _))

theorem square_drop (hp : WLe w 3 p) (h : BallBound (fun x => eval x p - (eval x q)^2)) :
    WLe w 1 q := by
  obtain ⟨d,hd⟩ := exists_wle w q
  suffices H : ∀ k, WLe w (k+1) q → WLe w 1 q from H d (hd.mono (Nat.le_succ _))
  intro k
  induction k with
  | zero => exact id
  | succ k ih => exact fun hq => ih (drop_square hp h hq)

theorem degree_constraint {obs : Fin m → MvPolynomial (Fin n) ℝ}
    (h : BallBound (fun x => eval x (p - ∑ j, obs j ^ 2))) (hp : WLe w 3 p) :
    WLe w 2 p ∧ ∀ j, WLe w 1 (obs j) := by
  have hsum (x : Fin n → ℝ) : 0 ≤ ∑ j, (eval x (obs j))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [map_sub, map_sum, map_pow] at h
  refine ⟨cubic_drop (h.mono fun x => sub_le_self _ (hsum x)) hp, fun j => ?_⟩
  exact square_drop hp (h.mono fun x => sub_le_sub_left
    (Finset.single_le_sum (f := fun i => (eval x (obs i))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) _)

end

end MitterLean.Energy
