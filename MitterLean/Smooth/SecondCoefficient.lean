module

public import MitterLean.Smooth.VerticalAction

@[expose] public section

/-!
# Extracting the equation for the last derivative

Write `Aₖ = ad(L)^k T` and `δ = [·, y]`. If the last component of `T`
is `p = ay + b`, then `δ A₁` has last component `2a` and `δ^k Aₖ` has
last component zero for k ≥ 2. One order lower, the only possibly
nonpolynomial term in `δ A₂` is `(p ∂yy η + 3a ∂y η) / 2`.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n : ℕ} {f : Fin n → Fn n} {η p : Fn n} {y : Fin n} {a b : ℝ}
  {E : LieSubalgebra ℝ (EndOp n)} {T : EndOp n}

theorem tail_deriv (hp : p = a • X y + b • (1 : Fn n)) :
    pdDer y p = a • (1 : Fn n) := by
  rw [hp, map_add, Derivation.map_smul, Derivation.map_smul, pdDer_X, ite_eq_left rfl,
    Derivation.map_one_eq_zero, smul_zero, add_zero]

private theorem first_coeff (hT : VerticalAction y T p)
    (hf : ∀ i, IsPolynomial (f i)) (hp : p = a • X y + b • (1 : Fn n)) (η : Fn n) :
    VerticalAction y (delta y (iterL f η T 1)) ((2*a) • (1 : Fn n)) := by
  rw [iterL_succ, iterL_zero, delta_lie, delta_L, hT.top]
  have h := (hT.covariant hf y).add (VerticalAction.lie_L_M hf η hT.coeff y)
  rw [tail_deriv hp, ← add_smul, ← two_mul] at h
  exact h

private theorem first_coeff_succ (hT : VerticalAction y T p)
    (hf : ∀ i, IsPolynomial (f i)) (hp : p = a • X y + b • (1 : Fn n))
    (η : Fn n) (k : ℕ) :
    VerticalAction y ((delta y ^ (k+2)) (iterL f η T (k+2))) 0 := by
  induction k with
  | zero =>
    have h := first_coeff hT hf hp η
    rw [show 0+2 = 1+1 from rfl, iterL_succ, delta_power_lie_L, delta_power_succ, pow_one,
      h.top, smooth_lemma_2_14_0]
    simp only [Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero, map_zero, M_zero,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    simpa only [Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero] using
      (h.covariant hf y).smul ((1+1 : ℕ) : ℝ)
  | succ k ih =>
    rw [show k+1+2 = k+2+1 from rfl, iterL_succ, delta_power_lie_L, delta_power_succ,
      ih.top, M_zero, lie_zero, zero_add]
    simpa only [map_zero, smul_zero] using (ih.covariant hf y).smul ((k+2+1 : ℕ) : ℝ)

def tailEquation (y : Fin n) (p : Fn n) (a : ℝ) (η : Fn n) : Fn n :=
  p * pdDer y (pdDer y η) + (3*a) • pdDer y η

private theorem second_coeff (hT : VerticalAction y T p)
    (hf : ∀ i, IsPolynomial (f i)) (hp : p = a • X y + b • (1 : Fn n))
    (hη : VisiblePartials y η) :
    ScalarPart (delta y (iterL f η T 2)) ((2⁻¹ : ℝ) • tailEquation y p a η) := by
  rw [iterL_succ, delta_lie, delta_L]
  have h₁ : ScalarPart (iterL f η T 1) ((2⁻¹ : ℝ) • (p * pdDer y η)) :=
    hT.scalar_lie_L hf hη
  have h₂ := (first_coeff hT hf hp η).scalar_lie_L hf hη
  have h := (h₁.covariant hf y).add h₂
  rw [Derivation.map_smul, Derivation.leibniz, tail_deriv hp, smul_eq_mul, smul_eq_mul,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_one, ← smul_add, add_assoc, ← add_smul,
    show a + 2*a = 3*a by ring] at h
  exact h

theorem eventual_tail_equation (hb : HasOrderBound E) (hL : L₀ pdDer f η ∈ E)
    (hf : ∀ i, IsPolynomial (f i)) (hη : VisiblePartials y η)
    (h : T ∈ E) (hT : VerticalAction y T p) (hp : p = a • X y + b • (1 : Fn n)) :
    ∃ k : ℕ, (diff y)^[k] (tailEquation y p a η) = 0 := by
  let g := tailEquation y p a η
  have hc (k : ℕ) : ScalarPart ((delta y ^ (k+1)) (iterL f η T (k+2)))
      ((((k+1).factorial : ℝ) * 2⁻¹) • (diff y)^[k] g) := by
    induction k with
    | zero =>
      simpa [g] using second_coeff hT hf hp hη
    | succ k ih =>
      rw [show k+1+2 = k+2+1 from rfl, iterL_succ, delta_power_lie_L]
      apply ScalarPart.add_left ((first_coeff_succ hT hf hp η k).lie_L_preserves hf hη)
      have ha := (ih.covariant hf y).smul ((k+1+1 : ℕ) : ℝ)
      rw [Derivation.map_smul, smul_smul, ← mul_assoc, ← Nat.cast_mul,
        ← Nat.factorial_succ] at ha
      rw [Function.iterate_succ_apply']
      exact ha
  obtain ⟨k,hk⟩ := hb y
  have hz := delta_zero_of_le (hk _ (iterL_mem f η hL h (k+2))) (Nat.le_succ k)
  have hp' := IsPolynomial.of_smul (by positivity : ((k+1).factorial : ℝ) * 2⁻¹ ≠ 0)
    ((hc k).polynomial hz)
  obtain ⟨j,hj⟩ := polynomial_iterate_zero hp' y
  exact ⟨j+k, by rw [Function.iterate_add_apply]; exact hj⟩

end

end MitterLean.SmoothModel
