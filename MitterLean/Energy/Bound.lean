module

public import MitterLean.Normalization.OrthogonalNormalization
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# A lower bound on every ball

For each fixed radius, every ball contains a point where the function
is at least a common lower bound. The point can depend on the center.
This condition survives invertible affine substitutions.
-/

namespace MitterLean.Energy

open MvPolynomial OrthogonalNormalization
open scoped Matrix

noncomputable section

variable {n : ℕ}

def BallBound (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∀ x, ∃ z : Fin n → ℝ, ‖z‖ < ε ∧ c ≤ F (x + z)

theorem BallBound.affine {F : (Fin n → ℝ) → ℝ} (h : BallBound F)
    (U V : Matrix (Fin n) (Fin n) ℝ) (hU : U * V = 1) (b : Fin n → ℝ) :
    BallBound (fun x => F (U *ᵥ x + b)) := by
  intro ε hε
  have hc : ContinuousAt (fun z => V *ᵥ z) 0 :=
    V.mulVecLin.toContinuousLinearMap.continuous.continuousAt
  obtain ⟨r,hr,hδ⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨c,hc⟩ := h r hr
  refine ⟨c, fun x => ?_⟩
  obtain ⟨z,hz,hF⟩ := hc (U *ᵥ x + b)
  refine ⟨V *ᵥ z, ?_, ?_⟩
  · simpa only [Matrix.mulVec_zero, dist_zero_right] using hδ (by simpa using hz : dist z 0 < r)
  · change c ≤ F (U *ᵥ (x + V *ᵥ z) + b)
    rwa [Matrix.mulVec_add, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, add_right_comm]

theorem eval_affineSubst (U : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    eval x (affineSubst U b p) = eval (U *ᵥ x + b) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [affineSubst]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, eval_X, affineSubst, aeval_X]
    simp [affine, Matrix.mulVec, dotProduct]

theorem BallBound.substitution {p : MvPolynomial (Fin n) ℝ} (h : BallBound (fun x => eval x p))
    (U V : Matrix (Fin n) (Fin n) ℝ) (hU : U * V = 1) (b : Fin n → ℝ) :
    BallBound (fun x => eval x (affineSubst U b p)) := by
  simp only [eval_affineSubst]
  exact h.affine U V hU b

end

end MitterLean.Energy
