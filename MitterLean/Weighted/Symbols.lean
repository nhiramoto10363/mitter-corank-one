module

public import MitterLean.Operators.SymbolTransport
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

/-!
# Symbols with position weight one and derivative weight two

Extract the top part of the normal symbol in the filtration of Section 8.
A strictly increasing sequence of weighted orders gives linearly
independent operators.
-/

namespace MitterLean.PolyWeyl.WeylAlgebra

open MvPolynomial Finsupp

variable {σ R : Type*} [Field R] [CharZero R]

/-- The full symbol of a normally ordered operator, with positions on the left of the sum
and momenta on the right. This is a linear equivalence. -/
noncomputable def normalSymbol : WeylAlgebra σ R ≃ₗ[R] WeylPhase σ R :=
  normalEquiv.symm.trans <|
    (AddMonoidAlgebra.coeffLinearEquiv R).symm.trans <|
      (sumAlgEquiv R σ σ).symm.toLinearEquiv.trans
        (renameEquiv R (Equiv.sumComm σ σ)).toLinearEquiv

/-- The full symbol sends a normally ordered term to the corresponding phase polynomial. -/
theorem normalSymbol_term (α : σ →₀ ℕ) (a : MvPolynomial σ R) :
    normalSymbol (M a * delPow α) = rename Sum.inl a * rename Sum.inr (monomial α 1) := by
  let e := (sumAlgEquiv R σ σ).symm.trans (renameEquiv R (Equiv.sumComm σ σ))
  have hn : normalEquiv.symm (M a * delPow α) = Finsupp.single α a := by
    apply normalEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = normalEval _
    exact (normalEval_single α a).symm
  change e ((AddMonoidAlgebra.coeffLinearEquiv R).symm
    (normalEquiv.symm (M a * delPow α))) = _
  rw [hn]
  change e (monomial α a) = _
  have hC (b : MvPolynomial σ R) : e (C b) = rename Sum.inl b := by
    let Cₐ : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
      IsScalarTower.toAlgHom R (MvPolynomial σ R) (MvPolynomial σ (MvPolynomial σ R))
    have h : e.toAlgHom.comp Cₐ = rename Sum.inl := by
      apply MvPolynomial.algHom_ext
      intro i
      change e (C (X i)) = _
      simp [e, renameEquiv]
    exact DFunLike.congr_fun h b
  have hX (i : σ) : e (X i) = X (Sum.inr i) := by simp [e, renameEquiv]
  have hm : e (monomial α (1 : MvPolynomial σ R)) = rename Sum.inr (monomial α 1) := by
    rw [monomial_eq, monomial_eq, map_mul, map_mul]
    simp only [map_one, one_mul, Finsupp.prod, map_prod, map_pow, hX, rename_X]
  rw [show monomial α a = C a * monomial α 1 by simp [monomial_eq],
    map_mul, hC, hm]

/-- Highest monomial weight in the PBW normal form, with zero assigned weight zero. -/
noncomputable def weightedOrder (w : σ ⊕ σ → ℕ) (P : WeylAlgebra σ R) : ℕ :=
  weightedTotalDegree w (normalSymbol P)

/-- The weight-`d` part of the normal symbol. -/
noncomputable def weightedSymbol (w : σ ⊕ σ → ℕ) (d : ℕ) :
    WeylAlgebra σ R →ₗ[R] WeylPhase σ R :=
  (weightedHomogeneousComponent w d).comp normalSymbol.toLinearMap

theorem weightedOrder_le_iff (w : σ ⊕ σ → ℕ) (j : ℕ) (P : WeylAlgebra σ R) :
    weightedOrder w P ≤ j ↔ ∀ α ∈ (normalSymbol P).support, Finsupp.weight w α ≤ j := by
  exact Finset.sup_le_iff

/-- The subspace of operators of weighted order at most `j`. -/
def weightedOrderLE (w : σ ⊕ σ → ℕ) (j : ℕ) : Submodule R (WeylAlgebra σ R) where
  carrier := {P | weightedOrder w P ≤ j}
  zero_mem' := by
    change weightedTotalDegree w (normalSymbol (0 : WeylAlgebra σ R)) ≤ j
    rw [(normalSymbol (σ := σ) (R := R)).map_zero, weightedTotalDegree_zero]
    exact Nat.zero_le j
  add_mem' := by
    classical
    intro A B hA hB
    rw [Set.mem_ofPred_eq, weightedOrder_le_iff, map_add]
    intro α hα
    rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with ha | hb
    · exact (weightedOrder_le_iff w j A).mp hA α ha
    · exact (weightedOrder_le_iff w j B).mp hB α hb
  smul_mem' := by
    classical
    intro c P hP
    rw [Set.mem_ofPred_eq, weightedOrder_le_iff, map_smul]
    intro α hα
    apply (weightedOrder_le_iff w j P).mp hP α
    rw [MvPolynomial.mem_support_iff] at hα ⊢
    intro hz
    apply hα
    simp [hz]

theorem weightedSymbol_eq_zero_of_lt {w : σ ⊕ σ → ℕ} {j : ℕ}
    {P : WeylAlgebra σ R} (h : weightedOrder w P < j) : weightedSymbol w j P = 0 :=
  weightedHomogeneousComponent_eq_zero j (normalSymbol P) h

theorem weightedSymbol_order_ne_zero (w : σ ⊕ σ → ℕ) {P : WeylAlgebra σ R}
    (hP : P ≠ 0) : weightedSymbol w (weightedOrder w P) P ≠ 0 := by
  classical
  have hsym : normalSymbol P ≠ 0 := by
    intro h
    exact hP (normalSymbol.injective (h.trans (normalSymbol (σ := σ) (R := R)).map_zero.symm))
  have hsupport := MvPolynomial.support_nonempty.mpr hsym
  obtain ⟨α, hα, hw⟩ := Finset.exists_mem_eq_sup _ hsupport (Finsupp.weight w)
  change weightedOrder w P = Finsupp.weight w α at hw
  intro hz
  have hc := congrArg (fun p : WeylPhase σ R => p.coeff α) hz
  exact (MvPolynomial.mem_support_iff.mp hα) (by
    simpa [weightedSymbol, coeff_weightedHomogeneousComponent, hw] using hc)

theorem weightedOrder_eq_of_symbol_ne_zero {w : σ ⊕ σ → ℕ} {j : ℕ}
    {P : WeylAlgebra σ R} (h : weightedOrder w P ≤ j) (hs : weightedSymbol w j P ≠ 0) :
    weightedOrder w P = j :=
  eq_of_le_of_not_lt h (fun hlt => hs (weightedSymbol_eq_zero_of_lt hlt))

/-- Nonzero operators of strictly increasing weighted order are linearly independent. -/
theorem linearIndependent_of_strictMono_weightedOrder (w : σ ⊕ σ → ℕ)
    (P : ℕ → WeylAlgebra σ R) (hne : ∀ j, P j ≠ 0)
    (hmono : StrictMono (fun j => weightedOrder w (P j))) : LinearIndependent R P := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  by_contra hcz
  have hs := Finsupp.support_nonempty_iff.mpr hcz
  let j := c.support.max' hs
  have hj : j ∈ c.support := Finset.max'_mem _ hs
  let S : WeylAlgebra σ R →ₗ[R] WeylPhase σ R := weightedSymbol w (weightedOrder w (P j))
  have hsum : ∑ k ∈ c.support, c k • P k = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hc
  have hsym : ∑ k ∈ c.support, c k • S (P k) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using congrArg S hsum
  have hrest : ∑ k ∈ c.support.erase j, c k • S (P k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_erase] at hk
    have hlt : k < j := lt_of_le_of_ne (Finset.le_max' _ _ hk.2) hk.1
    rw [show S (P k) = 0 from weightedSymbol_eq_zero_of_lt (hmono hlt), smul_zero]
  rw [← Finset.add_sum_erase c.support (fun k => c k • S (P k)) hj, hrest, add_zero] at hsym
  exact smul_ne_zero (Finsupp.mem_support_iff.mp hj) (weightedSymbol_order_ne_zero w (hne j)) hsym

end MitterLean.PolyWeyl.WeylAlgebra
