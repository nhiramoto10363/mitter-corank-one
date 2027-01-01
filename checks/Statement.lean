import MitterLean

/- This example checks the public theorem against the explicit generator
and rank in the manuscript. All input functions are given as ordinary
functions with separate smoothness proofs. -/

open MitterLean MitterLean.SmoothModel MitterLean.CorankOnePolynomial
open scoped ContDiff

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n m : ℕ}

private def generator (f : Fin n → Fn n) (h : Fin m → Fn n) : EndOp n :=
  let D := fun i => (pdDer i : Fn n →ₗ[ℝ] Fn n) - LinearMap.mulLeft ℝ (f i)
  let η := (∑ i, pdDer i (f i)) + (∑ i, f i ^ 2) + ∑ j, h j ^ 2
  (2⁻¹ : ℝ) • ((∑ i, D i ^ 2) - LinearMap.mulLeft ℝ η)

example (hn : 2 ≤ n)
    (f : Fin n → (Fin n → ℝ) → ℝ) (h : Fin m → (Fin n → ℝ) → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hh : ∀ j, ContDiff ℝ ∞ (h j))
    (E : LieSubalgebra ℝ (EndOp n))
    (hE : E = LieSubalgebra.lieSpan ℝ _ (insert
      (generator (fun i => Smooth.mk _ (hf i)) (fun j => Smooth.mk _ (hh j)))
      (Set.range fun j => LinearMap.mulLeft ℝ (Smooth.mk _ (hh j)))))
    (hfin : Module.Finite ℝ E)
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ a, a ∈ K ↔ LinearMap.mulLeft ℝ (∑ i, a i • X i) ∈ E)
    (hr : Module.finrank ℝ K = n - 1)
    (u : (Fin n → ℝ) → ℝ) (hu : ContDiff ℝ ∞ u)
    (hM : LinearMap.mulLeft ℝ (Smooth.mk u hu) ∈ E) :
    ∃ (c : ℝ) (a : Fin n → ℝ), ∀ x, u x = c + ∑ i, a i * x i := by
  let F := fun i => Smooth.mk _ (hf i)
  let H := fun j => Smooth.mk _ (hh j)
  have he : E = smoothEstimationAlgebra F H := by
    rw [hE]
    simp only [smoothEstimationAlgebra, generated, smoothEta, Finset.sum_add_distrib]
    rfl
  have hk : K = smoothLinearSpace E := Submodule.ext hK
  rw [hk,he] at hr
  rw [he] at hfin hM
  exact strongMitterCorankOne hn F H hfin hr (Smooth.mk u hu) hM

end
