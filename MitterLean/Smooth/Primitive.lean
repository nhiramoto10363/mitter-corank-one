module

public import MitterLean.Smooth.Polynomiality
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

@[expose] public section

/-!
# A smooth primitive on the whole state space

The symmetry of the matrix of coordinate derivatives is exactly the
hypothesis of the Poincaré lemma for one-forms on a convex open set.
-/

namespace MitterLean.SmoothModel

open scoped ContDiff

noncomputable section

variable {n : ℕ}

theorem exists_smooth_primitive (g : Fin n → Fn n)
    (h : ∀ i j, pdDer i (g j) = pdDer j (g i)) :
    ∃ u : Fn n, ∀ i, pdDer i u = g i := by
  let π : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let W : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ := fun x => ∑ i, g i x • π i
  have hw : ContDiff ℝ ∞ W :=
    ContDiff.sum (fun i _ => (g i).contDiff.smul (contDiff_const (c := π i)))
  have hd (x a b : Fin n → ℝ) : fderiv ℝ W x a b =
      ∑ i, ∑ j, (a j * pdDer j (g i) x) * b i := by
    have hd' := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((g i).differentiableAt x).hasFDerivAt.smul_const (π i))
    unfold W
    rw [hd'.fderiv]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, fderiv_eq_sum, Finset.sum_mul]
    rfl
  have hsym (x : Fin n → ℝ) (_ : x ∈ Set.univ) (a b : Fin n → ℝ) :
      fderiv ℝ W x a b = fderiv ℝ W x b a := by
    rw [hd, hd, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h i j]
    ring
  obtain ⟨u,hu⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (hw.differentiable (by simp)).differentiableOn hsym
  have hu' (x) := hu x (Set.mem_univ _)
  have hsu : ContDiff ℝ ∞ u := by
    apply contDiff_infty_iff_fderiv.mpr
    exact ⟨fun x => (hu' x).differentiableAt, (funext fun x => (hu' x).fderiv).symm ▸ hw⟩
  refine ⟨Smooth.mk u hsu, fun i => ?_⟩
  apply Smooth.ext
  intro x
  change fderiv ℝ u x (Pi.single i 1) = g i x
  rw [(hu' x).fderiv]
  simp [W, π, sum_apply, Pi.single_apply]

end

end MitterLean.SmoothModel
