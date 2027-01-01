module

public import MitterLean.Smooth.Reduction
public import MitterLean.SmoothPolynomial

@[expose] public section

/-!
# The strong Mitter statement in linear corank one

The data are arbitrary smooth functions on the full real state space.
The polynomial operator is constructed inside the proof. The only
hypotheses besides the dimension range are finiteness of the estimation
algebra and the dimension of its space of linear multipliers.
-/

namespace MitterLean

open CorankOnePolynomial SmoothModel WeylSmooth OrthogonalNormalization
open scoped Matrix

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n m : ℕ} {f : Fin n → Fn n} {h : Fin m → Fn n}

private theorem aligned_polynomial (hn : 2 ≤ n)
    (hf : Module.Finite ℝ (smoothEstimationAlgebra f h))
    (hr : Module.finrank ℝ (smoothLinearSpace (smoothEstimationAlgebra f h)) = n - 1)
    (ha : Aligned (smoothEstimationAlgebra f h))
    (u : Fn n) (hu : M ℝ u ∈ smoothEstimationAlgebra f h) :
    ∃ p : Poly n, ev p = u ∧ p.totalDegree ≤ 1 := by
  obtain ⟨F,P,H,hb,hfin,hmem⟩ := polynomial_data hn hf ha
  let s : OperatorSystem n := ⟨⟨m,F,H⟩,P,Or.inr hb⟩
  have hlin : smoothLinearSpace (smoothEstimationAlgebra f h) = smoothLinearSpace s.smoothAlgebra := by
    ext a
    exact hmem _
  rw [hlin,s.smoothRank_eq] at hr
  obtain ⟨p,hp⟩ := smooth_multiplier_polynomial hf hu
  have hpm : M ℝ (ev p) ∈ s.smoothAlgebra := (hmem _).mp (hp.symm ▸ hu)
  exact ⟨p,hp,strongMitterOperator n hn s ⟨s.finite_of_smooth hfin,hr⟩ p
    ((s.smooth_multiplier_mem p).mp hpm)⟩

/-- Strong Mitter theorem for `r = n - 1`, in the unit-covariance model.
Every smooth multiplication operator in the algebra has affine coefficient. -/
theorem strongMitterCorankOne (hn : 2 ≤ n)
    (f : Fin n → Smooth (Fin n)) (h : Fin m → Smooth (Fin n))
    (hf : Module.Finite ℝ (smoothEstimationAlgebra f h))
    (hr : Module.finrank ℝ (smoothLinearSpace (smoothEstimationAlgebra f h)) = n - 1)
    (u : Smooth (Fin n)) (hu : M ℝ u ∈ smoothEstimationAlgebra f h) :
    ∃ (c : ℝ) (a : Fin n → ℝ), ∀ x, u x = c + ∑ i, a i * x i := by
  obtain ⟨U,hU,ha⟩ := exists_aligned hr
  have hf' := finite_conj (rotation_algebra U hU f h) hf
  have hr' : Module.finrank ℝ (smoothLinearSpace
      (smoothEstimationAlgebra (rotatedDrift U f) (fun j => rotate U (h j)))) = n - 1 := by
    rw [← linearMultipliers_finrank, rotate_linearMultipliers U hU]
    exact ((affineSubstEquiv U Uᵀ 0 hU).toLinearEquiv.finrank_map_eq _).trans
      ((linearMultipliers_finrank _).trans hr)
  obtain ⟨p,hp,hd⟩ := aligned_polynomial hn hf' hr' ha _ ((rotate_mem U hU f h u).mp hu)
  have hu' : u = ev (affineSubst Uᵀ 0 p) := by
    rw [← rotate_ev, hp]
    exact (DFunLike.congr_fun (rotate_comp Uᵀ U hU) u).symm
  rw [hu']
  exact affine_of_degree_le_one _ ((totalDegree_affineSubst Uᵀ U 0
    (mul_eq_one_comm.mp hU) p).le.trans hd)

/-- In particular, each scalar observation is an affine function. -/
theorem affineSmoothObservations (hn : 2 ≤ n)
    (f : Fin n → Smooth (Fin n)) (h : Fin m → Smooth (Fin n))
    (hf : Module.Finite ℝ (smoothEstimationAlgebra f h))
    (hr : Module.finrank ℝ (smoothLinearSpace (smoothEstimationAlgebra f h)) = n - 1)
    (j : Fin m) : ∃ (c : ℝ) (a : Fin n → ℝ), ∀ x, h j x = c + ∑ i, a i * x i :=
  strongMitterCorankOne hn f h hf hr (h j) (smooth_observation_mem j)

end

end MitterLean
