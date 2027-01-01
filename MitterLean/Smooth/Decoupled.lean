module

public import MitterLean.Smooth.Horizontal
public import MitterLean.Smooth.Splitting

@[expose] public section

/-!
# The independent last coordinate

When no vertical action has nonzero coefficient, the potential splits as a
polynomial independent of the last variable plus a function of that
variable only. Removing the latter function preserves all multipliers
and finite dimensionality.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n m : ℕ} {f : Fin n → Fn n} {η u v P g : Fn n} {y : Fin n}
  {h : Fin m → Fn n} {T S : EndOp n}

def Vertical (y : Fin n) (g : Fn n) := ∀ i, i ≠ y → pdDer i g = 0

theorem split_potential (hη : VisiblePartials y η)
    (hm : ∀ i, i ≠ y → pdDer y (pdDer i η) = 0) :
    ∃ P : Poly n, pdDer y (ev P) = 0 ∧ Vertical y (η - ev P) := by
  let d := fun i => if i = y then 0 else pdDer i η
  have hd (i) : IsPolynomial (d i) := by
    unfold d
    split
    · exact IsPolynomial.zero
    · rename_i hi; exact hη i hi
  choose p hp using hd
  have hc (i j) : MvPolynomial.pderiv i (p j) = MvPolynomial.pderiv j (p i) := by
    apply ev_injective
    rw [ev_pderiv, ev_pderiv, hp, hp]
    by_cases hi : i = y
    · subst i
      by_cases hj : j = y
      · subst j; rfl
      · simp [d,hj,hm j hj]
    by_cases hj : j = y
    · subst j; simp [d,hi,hm i hi]
    simp only [d,hi,hj,ite_false,pdDer_comm i j]
  obtain ⟨Q,hQ⟩ := exists_polynomial_primitive p hc
  refine ⟨Q, by rw [← ev_pderiv, hQ, hp]; simp [d], ?_⟩
  intro i hi
  rw [map_sub, ← ev_pderiv, hQ, hp]
  simp [d,hi]

private def lastGenerator (f : Fin n → Fn n) (y : Fin n) (g : Fn n) : EndOp n :=
  (2⁻¹ : ℝ) • (D pdDer f y ^ 2 - M ℝ g)

private def visibleGenerator (f : Fin n → Fn n) (y : Fin n) (P : Fn n) : EndOp n :=
  (2⁻¹ : ℝ) • ((∑ i ∈ Finset.univ.erase y, D pdDer f i ^ 2) - M ℝ P)

private theorem generator_split (f : Fin n → Fn n) (y : Fin n) (P g : Fn n) :
    L₀ pdDer f (P+g) = visibleGenerator f y P + lastGenerator f y g := by
  rw [L₀, visibleGenerator, lastGenerator, ← smul_add, sub_add_sub_comm,
    Finset.sum_erase_add _ _ (Finset.mem_univ y), M_add]

private theorem last_top (f : Fin n → Fn n) (y : Fin n) (g : Fn n) :
    delta y (delta y (lastGenerator f y g)) = 1 := by
  rw [lastGenerator, map_smul, map_sub, delta_M, sub_zero, pow_two, delta_apply y (_ * _),
    lie_mul_eq, ← delta_apply, delta_D, ite_eq_left rfl, one_mul, mul_one,
    map_smul, map_add, delta_D, ite_eq_left rfl, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]

private theorem commute_last (hT : ⁅T,D pdDer f y⁆ = 0) (hg : ⁅T,M ℝ g⁆ = 0) :
    ⁅T,lastGenerator f y g⁆ = 0 := by
  rw [lastGenerator, lie_smul, lie_sub, hg, sub_zero, pow_two,
    ← lie_skew T, lie_mul_eq, ← lie_skew _ T, hT, neg_zero, mul_zero, zero_mul, add_zero,
    neg_zero, smul_zero]

private theorem horizontal_M (f : Fin n → Fn n) (g : Fn n) (hu : pdDer y u = 0) :
    Horizontal y (lastGenerator f y g) (lastGenerator f y 0) (M ℝ u) := by
  have hd : ⁅M ℝ u,D pdDer f y⁆ = 0 := by
    rw [← lie_skew, smooth_lie_D_M, hu, M_zero, neg_zero]
  exact ⟨delta_M _ _,commute_last hd (lie_M_M _ _),commute_last hd (lie_M_M _ _)⟩

private theorem horizontal_visible (hω : ∀ i, ω pdDer f i y = 0)
    (hP : pdDer y P = 0) (hg : Vertical y g) :
    Horizontal y (lastGenerator f y g) (lastGenerator f y 0) (visibleGenerator f y P) := by
  let I := Finset.univ.erase y
  have hd (i) (hi : i ∈ I) : Horizontal y (lastGenerator f y g) (lastGenerator f y 0)
      (D pdDer f i) := by
    have hne := (Finset.mem_erase.mp hi).1
    have h : ⁅D pdDer f i,D pdDer f y⁆ = 0 := by
      rw [smooth_lie_D_D, smooth_ω_antisymm, hω, neg_zero, M_zero]
    exact ⟨by rw [delta_D, ite_eq_right hne],
      commute_last h (by rw [smooth_lie_D_M, hg i hne, M_zero]),
      commute_last h (by rw [M_zero,lie_zero])⟩
  have hsum : Horizontal y (lastGenerator f y g) (lastGenerator f y 0)
      (∑ i ∈ I, D pdDer f i ^ 2) := by
    have hs (B : EndOp n) (hB : ∀ i ∈ I, ⁅D pdDer f i,B⁆ = 0) :
        ⁅(∑ i ∈ I, D pdDer f i ^ 2),B⁆ = 0 := by
      rw [sum_lie]
      exact Finset.sum_eq_zero fun i hi => by
        rw [pow_two, lie_mul_eq, hB i hi, mul_zero, zero_mul, add_zero]
    exact ⟨by rw [delta_apply]; exact hs _ (fun i hi => by rw [← delta_apply]; exact (hd i hi).1),
      hs _ (fun i hi => (hd i hi).2.1),hs _ (fun i hi => (hd i hi).2.2)⟩
  have h := hsum.add ((horizontal_M f g hP).smul (-1))
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  exact h.smul _

theorem decoupled_potential (hy : y.val = n-1)
    (hfin : Module.Finite ℝ (generated f η h)) (ha : Aligned (generated f η h))
    (hf : ∀ i, IsPolynomial (f i)) (hc : ¬Coupled (generated f η h) y) :
    ∃ P : Poly n, pdDer y (ev P) = 0 ∧ Vertical y (η - ev P) ∧
      (∀ j, pdDer y (h j) = 0) ∧ Module.Finite ℝ (generated f (ev P) h) ∧
      ∀ u, M ℝ u ∈ generated f η h ↔ M ℝ u ∈ generated f (ev P) h := by
  have hb := generated_order_bound hfin
  have hm := uncoupled_mixed hy generated_L hb ha hf hc
  have hv : VisiblePartials y η := fun i hi =>
    polynomial_visible_eta hb ha generated_L hf (visible_of_ne hy hi)
  obtain ⟨Q,hQ,hg⟩ := split_potential hv hm
  have hh (j) : pdDer y (h j) = 0 :=
    uncoupled_multiplier generated_L hb hf hc (generated_obs j)
  have hω := uncoupled_column hy generated_L hb ha hf hc
  refine ⟨Q,hQ,hg,hh,independent_replacement (horizontal_visible hω hQ hg)
    (fun j => horizontal_M _ _ (hh j)) (last_top _ _ _) (last_top _ _ _) ?_ ?_ hfin⟩
  · simpa only [add_sub_cancel] using generator_split f y (ev Q) (η - ev Q)
  · simpa only [add_zero] using generator_split f y (ev Q) 0

end

end MitterLean.SmoothModel
