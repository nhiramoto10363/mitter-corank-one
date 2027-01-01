module

public import MitterLean.Smooth.FirstOrder
public import MitterLean.Curvature.Affine

@[expose] public section

/-!
# Last-coordinate identities

The brackets used to test which coordinate directions occur in the algebra.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n : ℕ} {f w : Fin n → Fn n} {η u : Fn n} {y : Fin n}
  {E : LieSubalgebra ℝ (EndOp n)}

theorem visible_of_ne (hy : y.val = n-1) {i : Fin n} (hi : i ≠ y) : i.val < n-1 := by
  have h : i.val ≠ y.val := fun h => hi (Fin.ext h)
  omega

theorem lie_field_M (f w : Fin n → Fn n) (u v : Fn n) :
    ⁅field f w u, M ℝ v⁆ = M ℝ (∑ j, w j * pdDer j v) := by
  simp only [field, add_lie, sum_lie, smooth_lemma_2_13_2, lie_M_M, add_zero, M_sum]

theorem lie_D_field (f w : Fin n → Fn n) (u : Fn n) (i : Fin n) :
    ⁅D pdDer f i, field f w u⁆ =
      field f (fun j => pdDer i (w j)) ((∑ j, w j * ω pdDer f j i) + pdDer i u) := by
  have h (j : Fin n) : ⁅D pdDer f i, M ℝ (w j) * D pdDer f j⁆ =
      M ℝ (pdDer i (w j)) * D pdDer f j + M ℝ (w j * ω pdDer f j i) := by
    rw [← M_mul, ← smooth_lie_D_D, ← smooth_lie_D_M f]
    simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
    abel
  simp only [field, lie_add, lie_sum, h, smooth_lie_D_M, M_add, M_sum,
    Finset.sum_add_distrib, add_assoc]

theorem lie_L_M_field (f : Fin n → Fn n) (η u : Fn n) :
    ⁅L₀ pdDer f η, M ℝ u⁆ = field f (fun j => pdDer j u)
      ((2⁻¹ : ℝ) • ∑ j, pdDer j (pdDer j u)) := by
  rw [smooth_lemma_2_14_0, field, M_smul]

theorem polynomial_iterate_zero (hu : IsPolynomial u) (i : Fin n) :
    ∃ k : ℕ, (diff i)^[k] u = 0 := by
  obtain ⟨p,rfl⟩ := hu
  suffices H : ∀ d : ℕ, ∀ q : Poly n, q.totalDegree ≤ d → (diff i)^[d+1] (ev q) = 0 from
    ⟨_, H _ p le_rfl⟩
  intro d
  induction d with
  | zero =>
    intro q hq
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hq)]
    rw [Function.iterate_one]
    change pdDer i _ = _
    rw [← ev_pderiv, MvPolynomial.pderiv_C, map_zero]
  | succ d ih =>
    intro q hq
    rw [Function.iterate_succ_apply]
    change (diff i)^[d+1] (pdDer i (ev q)) = 0
    rw [← ev_pderiv]
    exact ih _ ((OperatorSystem.totalDegree_pderiv_le_pred i q).trans (by omega))

end

end MitterLean.SmoothModel
