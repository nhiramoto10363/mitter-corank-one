module

public import MitterLean.Smooth.Polynomiality

@[expose] public section

/-!
# Order bounds from coordinate commutators

The coordinate used to probe an operator need not itself belong to the
estimation algebra. A uniform exponent exists on every finite-dimensional
Lie span of operators of finite order in that coordinate.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n : ℕ} (i : Fin n)

def delta : Module.End ℝ (EndOp n) := -LieAlgebra.ad ℝ _ (M ℝ (X i))

theorem delta_apply (T : EndOp n) : delta i T = ⁅T, M ℝ (X i)⁆ := lie_skew _ _

theorem delta_lie (T U : EndOp n) :
    delta i ⁅T, U⁆ = ⁅delta i T, U⁆ + ⁅T, delta i U⁆ := by
  simp only [delta, LinearMap.neg_apply, LieAlgebra.ad_apply, leibniz_lie (M ℝ (X i)) T U, neg_lie, lie_neg]
  abel

theorem delta_M (u : Fn n) : delta i (M ℝ u) = 0 := by rw [delta_apply, lie_M_M]

theorem delta_D (f : Fin n → Fn n) (j : Fin n) :
    delta i (D pdDer f j) = if j = i then 1 else 0 := by
  rw [delta_apply, smooth_lie_D_M, pdDer_X]
  split <;> simp only [M_one, M_zero]

theorem delta_L (f : Fin n → Fn n) (η : Fn n) :
    delta i (L₀ pdDer f η) = D pdDer f i := by rw [delta_apply, smooth_lemma_2_14_1]

theorem one_lie_end (T : EndOp n) : ⁅(1 : EndOp n), T⁆ = 0 := by
  rw [Ring.lie_def, one_mul, mul_one, sub_self]

theorem delta_comm (j : Fin n) (T : EndOp n) :
    delta i (delta j T) = delta j (delta i T) := by
  rw [delta_apply j, delta_lie, delta_M, lie_zero, add_zero, ← delta_apply]

theorem delta_power_comm (j : Fin n) (T : EndOp n) (k : ℕ) :
    (delta i ^ k) (delta j T) = delta j ((delta i ^ k) T) := by
  simp only [pow_apply_eq_iterate]
  exact (show Function.Commute (delta i) (delta j) from delta_comm i j).iterate_left k T

theorem delta_power_succ (k : ℕ) (T : EndOp n) :
    (delta i ^ (k+1)) T = delta i ((delta i ^ k) T) := by
  rw [pow_succ', mul_apply_eq_comp]

theorem delta_power_succ' (k : ℕ) (T : EndOp n) :
    (delta i ^ (k+1)) T = (delta i ^ k) (delta i T) := by
  rw [pow_succ, mul_apply_eq_comp]

variable {i} {T U : EndOp n} {j k : ℕ}

theorem delta_zero_of_le (h : (delta i ^ j) T = 0) (hle : j ≤ k) :
    (delta i ^ k) T = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, pow_add, mul_apply_eq_comp, h, map_zero]

private theorem delta_lie_central (h : ∀ V : EndOp n, ⁅delta i T, V⁆ = 0) (U : EndOp n) (k : ℕ) :
    (delta i ^ k) ⁅T, U⁆ = ⁅T, (delta i ^ k) U⁆ := by
  induction k with
  | zero => simp
  | succ k ih => rw [delta_power_succ, ih, delta_lie, h, zero_add, delta_power_succ]

private theorem delta_lie_zero (h : delta i U = 0) (T : EndOp n) (j : ℕ) :
    (delta i ^ j) ⁅T, U⁆ = ⁅(delta i ^ j) T, U⁆ := by
  induction j with
  | zero => simp
  | succ j ih => rw [delta_power_succ, ih, delta_lie, h, lie_zero, add_zero, delta_power_succ]

/-- The leading bracket has a positive combinatorial factor. Allowing a
central next coefficient on the left also handles a constant top symbol. -/
theorem delta_top_bracket (hT : ∀ V : EndOp n, ⁅(delta i ^ (j+1)) T, V⁆ = 0)
    (hU : (delta i ^ (k+1)) U = 0) :
    ∃ c : ℕ, 0 < c ∧ (delta i ^ (j+k)) ⁅T,U⁆ =
      (c : ℝ) • ⁅(delta i ^ j) T, (delta i ^ k) U⁆ := by
  induction j generalizing T k U with
  | zero =>
    simp only [zero_add, pow_one] at hT
    exact ⟨1, Nat.one_pos, by simpa using delta_lie_central hT U k⟩
  | succ j ih =>
    induction k generalizing U with
    | zero =>
      simp only [zero_add, pow_one] at hU
      exact ⟨1, Nat.one_pos, by simpa using delta_lie_zero hU T (j+1)⟩
    | succ k jh =>
      have hT' (V : EndOp n) : ⁅(delta i ^ (j+1)) (delta i T), V⁆ = 0 := by
        rw [← delta_power_succ', hT]
      obtain ⟨r, hr, hs⟩ := ih hT' hU
      rw [delta_power_succ'] at hU
      obtain ⟨t, ht, hu⟩ := jh hU
      refine ⟨r+t, by omega, ?_⟩
      rw [show j+1+(k+1) = (j+1+k)+1 by omega, delta_power_succ', delta_lie, map_add, hu,
        show j+1+k = j+(k+1) by omega, hs, Nat.cast_add, add_smul,
        ← delta_power_succ', ← delta_power_succ']

theorem delta_finite_lieSpan {s : Set (EndOp n)} (hs : ∀ T ∈ s, ∃ j : ℕ, (delta i ^ j) T = 0)
    (hT : T ∈ LieSubalgebra.lieSpan ℝ _ s) : ∃ j : ℕ, (delta i ^ j) T = 0 := by
  refine LieSubalgebra.lieSpan_induction ℝ (p := fun T _ => ∃ j : ℕ, (delta i ^ j) T = 0)
    hs ⟨0, map_zero _⟩ ?_ ?_ ?_ hT
  · rintro T U _ _ ⟨j,hj⟩ ⟨k,hk⟩
    refine ⟨j+k, ?_⟩
    rw [map_add, delta_zero_of_le hj (by omega : j ≤ j+k),
      delta_zero_of_le hk (by omega : k ≤ j+k), add_zero]
  · rintro a T _ ⟨j,hj⟩
    exact ⟨j, by rw [map_smul, hj, smul_zero]⟩
  · rintro T U _ _ ⟨j,hj⟩ ⟨k,hk⟩
    obtain ⟨c,_,hc⟩ := delta_top_bracket (T := T) (j := j) (i := i)
      (fun V => by rw [delta_power_succ, hj, map_zero, zero_lie])
      (delta_zero_of_le hk (Nat.le_succ k))
    exact ⟨j+k, by rw [hc, hj, zero_lie, smul_zero]⟩

theorem uniform_delta_bound {E : LieSubalgebra ℝ (EndOp n)}
    (hfin : Module.Finite ℝ E) (h : ∀ T ∈ E, ∃ j : ℕ, (delta i ^ j) T = 0) :
    ∃ k : ℕ, ∀ T ∈ E, (delta i ^ k) T = 0 := by
  classical
  let b := Module.finBasis ℝ E
  choose d hd using fun j => h (E.incl (b j)) (b j).property
  let k := Finset.univ.sup d
  refine ⟨k, fun T hT => ?_⟩
  let t : E := ⟨T, hT⟩
  change (delta i ^ k) (E.incl t) = 0
  rw [← b.sum_repr t, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [map_smul, map_smul, delta_zero_of_le (hd j) (Finset.le_sup hj : d j ≤ k), smul_zero]

end

end MitterLean.SmoothModel
