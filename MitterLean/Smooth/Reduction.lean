module

public import MitterLean.Smooth.Gauge
public import MitterLean.Smooth.Coupled
public import MitterLean.Smooth.Decoupled
public import MitterLean.Energy.TestFunction

@[expose] public section

/-!
# Reduction of an aligned smooth system to polynomial data

The resulting polynomial drift, potential, and observations define the
same set of smooth multipliers. The drift was changed by a gauge, so the
retained constraint on the potential is a uniform lower bound on balls.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth Energy

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n m : ℕ} {f : Fin n → Fn n} {h : Fin m → Fn n} {P g : Fn n} {y : Fin n}

theorem drop_vertical_bound (hP : pdDer y P = 0) (hg : Vertical y g)
    (h : BallBound (P + g : Fn n).1) : BallBound (P : (Fin n → ℝ) → ℝ) := by
  intro ε hε
  obtain ⟨c,hc⟩ := h ε hε
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Fin n → ℝ) ε).bddAbove_image
    g.contDiff.continuous.continuousOn
  refine ⟨c-B, fun x => ?_⟩
  let v : Fin n → ℝ := Pi.single y 1
  let b := x - (x y) • v
  have hb : b y = 0 := by simp [b,v]
  obtain ⟨z,hz,hz'⟩ := hc b
  refine ⟨z,hz,?_⟩
  have hgb : g (b+z) = g z := by
    have hh := constant_on_line (u := g) z b 1 (fun i => by
      by_cases hi : i = y
      · subst i; exact Or.inl hb
      · exact Or.inr (hg i hi))
    rwa [one_smul, add_comm z] at hh
  have hPb : P (b+z) = P (x+z) := by
    have hh := constant_on_line (u := P) (x+z) v (-x y) (fun i => by
      by_cases hi : i = y
      · subst i; exact Or.inr hP
      · exact Or.inl (by simp [v,hi]))
    rwa [neg_smul, ← sub_eq_add_neg, add_sub_right_comm] at hh
  have hgz : g z ≤ B := hB ⟨z,by simpa using hz.le,rfl⟩
  change c ≤ P (b+z) + g (b+z) at hz'
  rw [hgb,hPb] at hz'
  linarith

theorem polynomial_data (hn : 2 ≤ n) (hf : Module.Finite ℝ (smoothEstimationAlgebra f h))
    (ha : Aligned (smoothEstimationAlgebra f h)) :
    ∃ (F : Fin n → Poly n) (P : Poly n) (H : Fin m → Poly n),
      BallBound (fun x => MvPolynomial.eval x (P - ∑ j, H j ^ 2)) ∧
      Module.Finite ℝ (generated (fun i => ev (F i)) (ev P) (fun j => ev (H j))) ∧
      ∀ u, M ℝ u ∈ smoothEstimationAlgebra f h ↔
        M ℝ u ∈ generated (fun i => ev (F i)) (ev P) (fun j => ev (H j)) := by
  classical
  obtain ⟨F,hfin,ha',hm⟩ := polynomial_drift_reduction hf ha
  choose H hH using smooth_observations_polynomial hf
  have hH' : (fun j => ev (H j)) = h := funext hH
  have he (Q : Poly n) :
      (fun x => MvPolynomial.eval x (Q - ∑ j, H j ^ 2)) =
        (ev Q - ∑ j, h j ^ 2 : Fn n).1 := by
    funext x
    rw [← ev_apply, map_sub, map_sum]
    simp only [map_pow,hH]
  let y : Fin n := ⟨n-1,by omega⟩
  let F' := fun i => ev (F i)
  have hpoly (i) : IsPolynomial (F' i) := IsPolynomial.of_ev _
  have hb := driftEnergy_bound f
  rw [← smooth_energy f h] at hb
  by_cases hc : Coupled (generated F' (smoothEta f h) h) y
  · obtain ⟨Q,hQ⟩ := coupled_potential (y := y) rfl (generated_order_bound hfin) ha'
      generated_L hpoly hc
    refine ⟨F,Q,H,?_,?_⟩
    · rw [he,hQ]; exact hb
    · rw [hH',hQ]; exact ⟨hfin,hm⟩
  · obtain ⟨Q,hQ,hg,hh,hfin',hm'⟩ := decoupled_potential (y := y) rfl hfin ha' hpoly hc
    refine ⟨F,Q,H,?_,?_⟩
    · rw [he]
      apply drop_vertical_bound _ hg
      · rw [show ev Q - ∑ j, h j ^ 2 + (smoothEta f h - ev Q) =
          smoothEta f h - ∑ j, h j ^ 2 by abel]
        exact hb
      · simp only [map_sub, hQ, map_sum, pow_two, Derivation.leibniz, hh,
          smul_zero, add_zero, Finset.sum_const_zero, sub_zero]
    · rw [hH']
      exact ⟨hfin',fun u => (hm u).trans (hm' u)⟩

end

end MitterLean.SmoothModel
