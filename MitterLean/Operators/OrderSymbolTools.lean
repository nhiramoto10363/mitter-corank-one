module

public import MitterLean.Operators.SymbolTransport
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section

/-! Auxiliary order bounds and symbols of the coordinate operators. -/

namespace MitterLean.PolyWeyl.WeylAlgebra

open MvPolynomial

/-- A zero candidate symbol at a positive order bound lowers the bound by one. -/
theorem opOrder_le_of_orderSymbol_succ_eq_zero {σ R : Type*} [Field R] [CharZero R]
    {P : WeylAlgebra σ R} {j : ℕ} (ho : opOrder P ≤ j + 1)
    (hz : orderSymbol (j + 1) P = 0) : opOrder P ≤ j := by
  classical
  let unpack : WeylPhase σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
    (sumAlgEquiv R σ σ).toAlgHom.comp (rename Sum.swap)
  have hx : unpack.comp (rename Sum.inl) = IsScalarTower.toAlgHom R (MvPolynomial σ R) (MvPolynomial σ (MvPolynomial σ R)) := by
    ext i
    simp [unpack, sumAlgEquiv_X_inr]
  have hp : unpack.comp (rename Sum.inr) = mapAlgHom (Algebra.ofId R (MvPolynomial σ R)) := by
    ext i
    simp [unpack, sumAlgEquiv_X_inl]
  unfold opOrder at ho ⊢
  apply Finset.sup_le
  intro α ha
  apply Nat.le_of_lt_succ
  refine lt_of_le_of_ne (Finset.le_sup ha |>.trans ho) ?_
  intro he
  let coeffAt : WeylPhase σ R →ₗ[R] MvPolynomial σ R :=
    (lcoeff (MvPolynomial σ R) α).restrictScalars R ∘ₗ unpack.toLinearMap
  have hc := congrArg coeffAt hz
  simp only [map_zero] at hc
  apply (Finsupp.mem_support_iff.mp ha)
  let F := (normalEquiv (σ := σ) (R := R)).symm P
  change F α = 0
  have hsymbol : orderSymbol (j + 1) P = ∑ β ∈ F.support,
      if β.sum (fun _ k => k) = j + 1 then
        rename Sum.inl (F β) * rename Sum.inr (monomial β 1)
      else 0 := by
    simp only [orderSymbol, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsum_apply,
      Finsupp.sum]
    apply Finset.sum_congr rfl
    intro β _
    split <;> rfl
  have hcoeff (β : σ →₀ ℕ) :
      coeffAt (rename Sum.inl (F β) * rename Sum.inr (monomial β 1)) =
        if β = α then F β else 0 := by
    change (unpack (rename Sum.inl (F β) * rename Sum.inr (monomial β 1))).coeff α = _
    rw [map_mul, ← AlgHom.comp_apply, hx, ← AlgHom.comp_apply, hp]
    simp [coeff_C_mul, coeff_monomial, eq_comm]
  rw [hsymbol, map_sum, Finset.sum_eq_single α] at hc
  · simpa only [he, ite_true, hcoeff] using hc
  · intro β _ hb
    split
    · simp [hcoeff, hb]
    · exact map_zero _
  · exact fun hn => (hn ha).elim

variable {σ R : Type*} [Field R] [CharZero R] [DecidableEq σ]

omit [DecidableEq σ] in
/-- The covariant derivative `D_k = ∂_k - f_k` has order at most one and symbol `ξ_k`. -/
theorem orderSymbol_D (f : σ → MvPolynomial σ R) (k : σ) :
    opOrder (D f k) ≤ 1 ∧ orderSymbol 1 (D f k) = X (Sum.inr k) := by
  have h := orderSymbol_covariantVectorField f (1 : MvPolynomial σ R) 0 k
  rw [M_one, one_mul, M_zero, add_zero, map_one, one_mul] at h
  exact h

omit [DecidableEq σ] in
/-- The order-zero symbol of a multiplication operator is its coefficient. -/
theorem orderSymbol_zero_M [Fintype σ] (a : MvPolynomial σ R) :
    orderSymbol 0 (M a) = rename Sum.inl a :=
  (orderSymbol_iterate_lie_L₀ (fun _ => 0) 0 a 0).2

end MitterLean.PolyWeyl.WeylAlgebra
