module

public import MitterLean.Correction.DerivationOrder
public import MitterLean.Correction.MomentumForms
public import MitterLean.Operators.OrderSymbolTools
public import MitterLean.Curvature.Affine

@[expose] public section

/-!
# Finite differential order and a divisible symbol

For an operator of order at most two, right bracketing raises the candidate
differential order by one. Therefore the corresponding Poisson derivation
kills each first symbol in finitely many steps. If all coordinate momenta
are realized, it also kills each of their real linear combinations.
-/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra MomentumForms

noncomputable section

variable {n : ℕ} {s : OperatorSystem n} {P : Op n}

abbrev OrderPhase (n : ℕ) := WeylPhase (Fin n) ℝ

/-- The symbol derivation of right bracketing by an operator of order two. -/
def rightPoisson (p a : OrderPhase n) : OrderPhase n := poisson a p

theorem rightPoisson_rules (p : OrderPhase n) : DerivationOrder.Rules (rightPoisson p) := by
  constructor
  · intro a b
    unfold rightPoisson
    rw [poisson_skew (a + b), poisson_add_right, poisson_skew p a, poisson_skew p b]
    abel
  · intro a b
    unfold rightPoisson
    rw [poisson_skew (a * b), poisson_mul_right, poisson_skew p a, poisson_skew p b]
    ring

theorem rightPoisson_momentum (p : OrderPhase n) (i : Fin n) :
    rightPoisson p (X (Sum.inr i)) = pderiv (Sum.inl i) p := by
  rw [rightPoisson, poisson_skew, poisson_momentum_X, neg_neg]

/-- Iteration of the order-two principal symbol eventually annihilates
the first symbol of each operator in the finite-dimensional algebra. -/
theorem order_two_kills_first (hf : s.FiniteDimensional) (hp : P ∈ s.algebra)
    (ho : opOrder P ≤ 2) {A : Op n} (ha : A ∈ s.algebra) (hao : opOrder A ≤ 1) :
    ∃ j, (rightPoisson (orderSymbol 2 P))^[j] (orderSymbol 1 A) = 0 := by
  let T := fun B : Op n => ⁅B, P⁆
  let B := fun j : ℕ => T^[j] A
  let δ := rightPoisson (orderSymbol 2 P)
  have hB (j : ℕ) : B (j+1) = ⁅B j, P⁆ := Function.iterate_succ_apply' T j A
  have hm (j : ℕ) : B j ∈ s.algebra := by
    induction j with
    | zero => exact ha
    | succ j ih => rw [hB]; exact s.algebra.lie_mem ih hp
  have hseq (j : ℕ) : opOrder (B j) ≤ j+1 ∧
      orderSymbol (j+1) (B j) = δ^[j] (orderSymbol 1 A) := by
    induction j with
    | zero => exact ⟨hao, rfl⟩
    | succ j ih =>
      obtain ⟨h, hs⟩ := orderSymbol_lie ih.1 ho
      rw [show j+1+2-1 = j+1+1 by omega] at h hs
      rw [hB, Function.iterate_succ_apply', hs, ih.2]
      exact ⟨h, rfl⟩
  by_contra! hne
  have hn (j : ℕ) : orderSymbol (j+1) (B j) ≠ 0 := by
    rw [(hseq j).2]
    exact hne j
  have he (j : ℕ) : opOrder (B j) = j+1 :=
    opOrder_eq_of_orderSymbol_ne_zero (hseq j).1 (hn j)
  apply not_finite_of_strictMono_opOrder (E := s.algebra.toSubmodule) B hm _ _ hf
  · intro j hz
    exact hn j (by rw [hz, map_zero])
  · intro i j hij
    change opOrder (B i) < opOrder (B j)
    rw [he, he]
    omega

theorem corrected_symbol (s : OperatorSystem n) (y : Fin n) (g : Poly n) :
    opOrder (D s.drift y + M g) ≤ 1 ∧
      orderSymbol 1 (D s.drift y + M g) = X (Sum.inr y) := by
  simpa only [M_one, one_mul, map_one] using orderSymbol_covariantVectorField s.drift 1 g y

/-- The visible covariant derivatives and the corrected last derivative
realize every coordinate momentum. -/
theorem order_two_kills_momentum (hf : s.FiniteDimensional) (hs : s.Normalized)
    {y : Fin n} (hy : y.val = n - 1) {g : Poly n} (hQ : D s.drift y + M g ∈ s.algebra)
    (hp : P ∈ s.algebra) (ho : opOrder P ≤ 2) (i : Fin n) :
    ∃ j, (rightPoisson (orderSymbol 2 P))^[j] (X (Sum.inr i)) = 0 := by
  by_cases hi : i = y
  · rw [hi, ← (corrected_symbol s y g).2]
    exact order_two_kills_first hf hp ho hQ (corrected_symbol s y g).1
  · have hiv : i.val < n - 1 := by omega
    rw [← (orderSymbol_D s.drift i).2]
    exact order_two_kills_first hf hp ho (D_mem hs hiv) (orderSymbol_D s.drift i).1

/-- If the last position derivative of the order-two symbol is a quadratic
momentum form with zero visible block, it vanishes identically. -/
theorem divisible_symbol_zero (hf : s.FiniteDimensional) (hs : s.Normalized)
    {y : Fin n} (hy : y.val = n - 1) {g : Poly n} (hQ : D s.drift y + M g ∈ s.algebra)
    (hp : P ∈ s.algebra) (ho : opOrder P ≤ 2) (B : Fin n → Fin n → ℝ)
    (hB : pderiv (Sum.inl y) (orderSymbol 2 P) = rename Sum.inr (form B))
    (hvis : ∀ i j, i ≠ y → j ≠ y → pderiv j (pderiv i (form B)) = 0) :
    form B = 0 := by
  obtain ⟨v, hv⟩ := form_factor B y hvis
  let δ := rightPoisson (orderSymbol 2 P)
  have hk := order_two_kills_momentum hf hs hy hQ hp ho
  have hδ := rightPoisson_rules (orderSymbol 2 P)
  have hl : ∃ j, δ^[j] (rename Sum.inr (lin v)) = 0 := by
    simp only [lin, map_sum, map_mul, rename_C, rename_X]
    apply DerivationOrder.sum_killed hδ
    intro i
    obtain ⟨j, hj⟩ := hk i
    have hc : δ (C (v i)) = 0 := by simp [δ, rightPoisson, poisson]
    exact ⟨j, by rw [DerivationOrder.iterate_mul_const hδ hc, hj, mul_zero]⟩
  have hz : δ (X (Sum.inr y)) = X (Sum.inr y) * rename Sum.inr (lin v) := by
    dsimp only [δ]
    rw [rightPoisson_momentum, hB, hv, map_mul, rename_X]
  have ht := DerivationOrder.quotient_zero hδ (X_ne_zero _) (hk y) hl hz
  have hlz : lin v = 0 := (rename_injective _ Sum.inr_injective) (ht.trans (map_zero _).symm)
  rw [hv, hlz, mul_zero]

end

end MitterLean.CorankOnePolynomial.OperatorSystem
