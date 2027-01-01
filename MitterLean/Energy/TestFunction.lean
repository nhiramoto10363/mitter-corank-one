module

public import MitterLean.Energy.Bound
public import MitterLean.Smooth.Estimation
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-!
# A translated compactly supported test

Completion of the square bounds the integral of `ψ² (div f + |f|²)`
below by `-∫ |∇ψ|²`. Translating the drift keeps the same test function
and the same lower bound. In particular, every ball of fixed radius
contains a point at which `div f + |f|²` exceeds a uniform constant.
-/

namespace MitterLean.Energy

open MeasureTheory SmoothModel CorankOnePolynomial

noncomputable section

variable {n m : ℕ} {ψ u : Fn n}

private theorem derivative_integrable (hu : HasCompactSupport (u : (Fin n → ℝ) → ℝ))
    (i : Fin n) : Integrable (pdDer i u : (Fin n → ℝ) → ℝ) :=
  (pdDer i u).contDiff.continuous.integrable_of_hasCompactSupport
    (hu.fderiv_apply ℝ (Pi.single i 1))

theorem derivative_integral_zero (hu : HasCompactSupport (u : (Fin n → ℝ) → ℝ))
    (i : Fin n) : (∫ x, pdDer i u x) = 0 := by
  have hi := derivative_integrable hu i
  have h0 := u.contDiff.continuous.integrable_of_hasCompactSupport (μ := volume) hu
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => (1 : ℝ)) (g := (u : (Fin n → ℝ) → ℝ))
    (v := Pi.single i 1) (μ := volume)
    (by simp) (by simp only [one_mul]; exact hi) (by simpa only [one_mul] using h0)
    (fun _ _ => differentiableAt_const _) (fun x _ => u.differentiableAt x)
  simp at h; exact h

private theorem compact_sq (hu : HasCompactSupport (u : (Fin n → ℝ) → ℝ)) :
    HasCompactSupport (fun x => u x ^ 2) := by
  simp only [pow_two]
  exact hu.mul_right (f' := (u : (Fin n → ℝ) → ℝ))

private theorem square_integrable (hu : HasCompactSupport (u : (Fin n → ℝ) → ℝ)) :
    Integrable (fun x => u x ^ 2) :=
  (u.contDiff.continuous.pow 2).integrable_of_hasCompactSupport (compact_sq hu)

def driftEnergy (f : Fin n → Fn n) : Fn n :=
  (∑ i, pdDer i (f i)) + ∑ i, f i ^ 2

def dirichlet (ψ : Fn n) : ℝ := ∫ z, ∑ i, (pdDer i ψ z)^2

private theorem dirichlet_integrable (hψ : HasCompactSupport (ψ : (Fin n → ℝ) → ℝ)) :
    Integrable (fun z => ∑ i, (pdDer i ψ z)^2) :=
  integrable_finsetSum _ fun i _ =>
    square_integrable (u := pdDer i ψ) (hψ.fderiv_apply ℝ (Pi.single i 1))

theorem test_bound (f : Fin n → Fn n) (hψ : HasCompactSupport (ψ : (Fin n → ℝ) → ℝ))
    (c : ℝ) (hc : ∀ z, ψ z ≠ 0 → driftEnergy f z ≤ c) :
    -dirichlet ψ ≤ c * (∫ z, ψ z ^ 2) := by
  let g (i) := ψ ^ 2 * f i
  have hg (i) : HasCompactSupport (g i : (Fin n → ℝ) → ℝ) := by
    have h : HasCompactSupport (ψ ^ 2 : Fn n).1 := by
      change HasCompactSupport (fun z => (ψ ^ 2) z)
      simp only [Smooth.pow_apply]
      exact compact_sq hψ
    exact h.mul_right (f' := (f i : (Fin n → ℝ) → ℝ))
  have hi (i) (_ : i ∈ Finset.univ) := derivative_integrable (hg i) i
  have hI := integrable_finsetSum Finset.univ hi
  have hG := dirichlet_integrable hψ
  have hj : (∫ z, (∑ i, pdDer i (g i) z) - (∑ i, (pdDer i ψ z)^2)) ≤
      ∫ z, c * ψ z ^ 2 := by
    apply integral_mono (hI.sub hG) ((square_integrable hψ).const_mul c)
    intro z
    have he := congrArg (fun v : Fn n => v z) (smooth_pde_integrand_identity f ψ)
    change (ψ^2 * driftEnergy f) z =
      ((∑ i, (ψ * f i - pdDer i ψ)^2) - (∑ i, (pdDer i ψ)^2) + ∑ i, pdDer i (g i)) z at he
    simp only [Smooth.add_apply, Smooth.mul_apply, Smooth.sub_apply, Smooth.sum_apply,
      Smooth.pow_apply] at he
    have hpos : 0 ≤ ∑ i, (ψ z * f i z - pdDer i ψ z)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : ψ z ^ 2 * driftEnergy f z ≤ c * ψ z ^ 2 := by
      rw [mul_comm c]
      by_cases hz : ψ z = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (hc z hz) (sq_nonneg _)
    change (∑ i, pdDer i (g i) z) - (∑ i, (pdDer i ψ z)^2) ≤ c * ψ z ^ 2
    linarith only [he,hpos,hle]
  rw [integral_sub hI hG, integral_finsetSum _ hi, Finset.sum_eq_zero
    (fun i _ => derivative_integral_zero (hg i) i), zero_sub, integral_const_mul] at hj
  exact hj

def shift (x : Fin n → ℝ) (u : Fn n) : Fn n :=
  Smooth.mk (fun z => u (x+z)) (u.contDiff.comp (contDiff_const.add contDiff_id))

theorem shift_deriv (x : Fin n → ℝ) (u : Fn n) (i : Fin n) :
    pdDer i (shift x u) = shift x (pdDer i u) := by
  apply Smooth.ext
  intro z
  have hd := (u.differentiableAt _).hasFDerivAt.comp z ((hasFDerivAt_id _).const_add x)
  change fderiv ℝ ((u : (Fin n → ℝ) → ℝ) ∘ fun t => x + id t) z (Pi.single i 1) =
    fderiv ℝ (u : (Fin n → ℝ) → ℝ) (x+z) (Pi.single i 1)
  rw [hd.fderiv]
  rfl

theorem driftEnergy_shift (f : Fin n → Fn n) (x z : Fin n → ℝ) :
    driftEnergy (fun i => shift x (f i)) z = driftEnergy f (x + z) := by
  simp only [driftEnergy, Smooth.add_apply, Smooth.sum_apply, Smooth.pow_apply, shift_deriv]
  rfl

theorem driftEnergy_bound (f : Fin n → Fn n) :
    BallBound (driftEnergy f : (Fin n → ℝ) → ℝ) := by
  intro ε hε
  obtain ⟨g,hg,hc,hs,_,h0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Metric.ball_mem_nhds (0 : Fin n → ℝ) hε)
  let ψ : Fn n := Smooth.mk g hs
  have hψ : HasCompactSupport (ψ : (Fin n → ℝ) → ℝ) := hc
  have hm : 0 < ∫ z, ψ z ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 0) (ψ.contDiff.continuous.pow 2)
      (square_integrable hψ) (fun z => sq_nonneg _)
      (by rw [show ψ 0 = 1 from h0]; norm_num)
  let c := (-dirichlet ψ - 1) / (∫ z, ψ z ^ 2)
  refine ⟨c,fun x => ?_⟩
  by_contra! hn
  have hle := test_bound (fun i => shift x (f i)) hψ c (fun z hz => by
    rw [driftEnergy_shift]
    have hball := hg (subset_tsupport g (show z ∈ Function.support g from hz))
    exact (hn z (by simpa only [Metric.mem_ball, dist_zero_right] using hball)).le)
  unfold c at hle
  rw [div_mul_cancel₀ _ hm.ne'] at hle
  linarith

theorem smooth_energy (f : Fin n → Fn n) (h : Fin m → Fn n) :
    smoothEta f h - ∑ j, h j ^ 2 = driftEnergy f := by
  rw [smoothEta, add_sub_cancel_right, Finset.sum_add_distrib, driftEnergy]

end

end MitterLean.Energy
