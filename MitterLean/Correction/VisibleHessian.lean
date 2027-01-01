module

public import MitterLean.Correction.OrderNilpotence
public import MitterLean.Support.Multipliers

@[expose] public section

/-!
# Visible momentum Hessians

The Euler operator on the quadratic support separates the linear part of
a multiplier. In the canonical pair (k,0), every multiplier is independent
of the last coordinate. A double bracket with visible coordinates then
tests the visible block of any order-two symbol.
-/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra MomentumForms

noncomputable section

variable {n k : ℕ} {s : OperatorSystem n} {y : Fin n}

/-- Right bracketing with a position differentiates in its dual momentum. -/
theorem symbol_lie_coordinate {P : Op n} {j : ℕ} (ho : opOrder P ≤ j+1) (i : Fin n) :
    opOrder ⁅P, M (X i : Poly n)⁆ ≤ j ∧
    orderSymbol j ⁅P, M (X i : Poly n)⁆ = pderiv (Sum.inr i) (orderSymbol (j+1) P) := by
  obtain ⟨h, hs⟩ := orderSymbol_lie ho (opOrder_M (X i : Poly n)).le
  rw [show j+1+0-1 = j by omega] at h hs
  refine ⟨h, ?_⟩
  rw [hs, orderSymbol_zero_M, rename_X, poisson, Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    simp [pderiv_X, Ne.symm hli]
  · simp

/-- The visible block is tested by the multipliers obtained from
two successive brackets with coordinates. -/
theorem visible_hessian_zero (hn : 3 ≤ n) (he : s.Eligible)
    (hs : s.Normalized) (hk : k ≤ n - 2) (hp : s.Canonical k 0)
    (hr : s.quadraticRank = k) (hy : y.val = n - 1)
    {P : Op n} (hm : P ∈ s.algebra) (ho : opOrder P ≤ 2)
    (B : Fin n → Fin n → ℝ)
    (hB : pderiv (Sum.inl y) (orderSymbol 2 P) = rename Sum.inr (form B))
    (i j : Fin n) (hi : i ≠ y) (hj : j ≠ y) :
    pderiv j (pderiv i (form B)) = 0 := by
  have hi' : i.val < n-1 := by omega
  have hj' : j.val < n-1 := by omega
  obtain ⟨h₁, hs₁⟩ := symbol_lie_coordinate (j := 1) ho i
  obtain ⟨h₂, hs₂⟩ := symbol_lie_coordinate (j := 0) h₁ j
  obtain ⟨p, h⟩ := exists_M_of_order_zero h₂
  have hm' := s.algebra.lie_mem (s.algebra.lie_mem hm (X_mem hs hi')) (X_mem hs hj')
  rw [h] at hm' hs₂
  have hz := multiplier_tail_zero hn he hs hk hp hr hy hm'
  rw [orderSymbol_zero_M, hs₁] at hs₂
  have hd := congrArg (pderiv (Sum.inl y)) hs₂
  rw [pderiv_rename Sum.inl_injective, hz, map_zero,
    pderiv_comm (Sum.inl y) (Sum.inr j), pderiv_comm (Sum.inl y) (Sum.inr i),
    hB, pderiv_rename Sum.inr_injective, pderiv_rename Sum.inr_injective] at hd
  exact (rename_injective _ Sum.inr_injective) (hd.symm.trans (map_zero _).symm)

end

end MitterLean.CorankOnePolynomial.OperatorSystem
