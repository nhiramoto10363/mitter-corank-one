module

public import MitterLean.Curvature.Affine
public import MitterLean.Weighted.Eigenvector
public import MitterLean.Weighted.Symbols

@[expose] public section

/-!
# Transfer of growth from weighted symbols to the operator algebra
-/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra
open scoped BigOperators

noncomputable section

variable {n k : ℕ} {s : OperatorSystem n}
  {G : Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ}
  {d : Fin (n - 1 - k) → ℝ}

open WeightedFlow (phaseWeight)

/-- One-step comparison of a concrete bracket word with a reduced symbol.
The chart allows a polynomial gauge before taking the weighted symbol, and
`restrict` allows a projection afterward. -/
def WeightedIteration (s : OperatorSystem n) {m : ℕ}
    (B : s.algebra) (T : s.algebra → s.algebra) (b : ℕ)
    (seed : WeylPhase (Fin m) ℝ)
    (step : WeylPhase (Fin m) ℝ → WeylPhase (Fin m) ℝ) : Prop :=
  ∃ (chart : Op n ≃ₗ⁅ℝ⁆ Op n)
    (restrict : WeylPhase (Fin n) ℝ →ₗ[ℝ] WeylPhase (Fin m) ℝ),
    weightedOrder phaseWeight (chart B.val) ≤ b ∧
    restrict (weightedSymbol phaseWeight b (chart B.val)) = seed ∧
    ∀ j (P : s.algebra), weightedOrder phaseWeight (chart P.val) ≤ b + 2 * j →
      weightedOrder phaseWeight (chart (T P).val) ≤ b + 2 * (j+1) ∧
      restrict (weightedSymbol phaseWeight (b + 2 * (j+1)) (chart (T P).val)) =
        step (restrict (weightedSymbol phaseWeight (b + 2 * j) (chart P.val)))

theorem weighted_not_finite {m : ℕ}
    {B : s.algebra} {T : s.algebra → s.algebra} {b : ℕ}
    {seed : WeylPhase (Fin m) ℝ} {step : WeylPhase (Fin m) ℝ → WeylPhase (Fin m) ℝ}
    (h : WeightedIteration s B T b seed step)
    (hnz : ∀ j, step^[j] seed ≠ 0) : ¬ s.FiniteDimensional := by
  obtain ⟨chart, restrict, hb, hs, ht⟩ := h
  let P (j : ℕ) : Op n := chart (T^[j] B).val
  let w := (phaseWeight (n := n))
  have hiter (j : ℕ) : weightedOrder w (P j) ≤ b + 2*j ∧
      restrict (weightedSymbol w (b + 2*j) (P j)) = step^[j] seed := by
    induction j with
    | zero => simpa [P, w] using And.intro hb hs
    | succ j ih =>
      obtain ⟨hb', hs'⟩ := ht j (T^[j] B) ih.1
      simpa only [P, w, Function.iterate_succ_apply', ← ih.2] using And.intro hb' hs'
  have hsym (j : ℕ) : weightedSymbol w (b + 2*j) (P j) ≠ 0 := by
    intro hz
    exact hnz j ((hiter j).2.symm.trans (by rw [hz, map_zero]))
  have hord (j : ℕ) : weightedOrder w (P j) = b + 2*j :=
    weightedOrder_eq_of_symbol_ne_zero (hiter j).1 (hsym j)
  have hP : LinearIndependent ℝ P := by
    apply linearIndependent_of_strictMono_weightedOrder w
    · intro j hz
      exact hsym j (by simp [hz])
    · intro i j hij
      simp only [hord]
      omega
  intro hf
  let : Module.Finite ℝ s.algebra := hf
  exact Module.Finite.not_linearIndependent_of_infinite (fun j => T^[j] B)
    (LinearIndependent.of_comp (chart.toLinearEquiv.toLinearMap.comp s.algebra.toSubmodule.subtype)
      hP)

def generatorElement (s : OperatorSystem n) : s.algebra :=
  ⟨s.generator, s.generator_mem⟩

def correctedDerivative (s : OperatorSystem n) (hs : s.Normalized)
    (y : Fin n) (hy : y.val = n - 1) (Q : s.algebra) (i : Fin n) : s.algebra :=
  if hi : i = y then Q else
    ⟨D s.drift i, D_mem hs (by
      have hlt := i.isLt
      by_contra! h
      exact hi (Fin.ext (by omega)))⟩

end
end MitterLean.CorankOnePolynomial.OperatorSystem
