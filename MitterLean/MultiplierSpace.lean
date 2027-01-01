module

public import MitterLean.StrongMitter

@[expose] public section

/-!
# Dimension of the smooth multiplier space

In linear corank one the affine conclusion splits each multiplier uniquely
into a constant and a homogeneous linear multiplier. Hence their space has
dimension equal to the state dimension.
-/

namespace MitterLean

open SmoothModel AbstractDiffAlg CorankOnePolynomial

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n m : ℕ} (E : LieSubalgebra ℝ (EndOp n))

/-- Smooth functions whose multiplication operators belong to `E`. -/
def smoothMultiplierSpace : Submodule ℝ (Fn n) where
  carrier := {u | M ℝ u ∈ E}
  add_mem' := by
    intro u v hu hv
    change M ℝ (u + v) ∈ E
    rw [M_add]
    exact E.add_mem hu hv
  zero_mem' := by
    change M ℝ (0 : Fn n) ∈ E
    rw [M_zero]
    exact E.zero_mem
  smul_mem' := by
    intro c u hu
    change M ℝ (c • u) ∈ E
    rw [M_smul]
    exact E.smul_mem c hu

/-- Affine functions with homogeneous part in the prescribed coefficient space. -/
def affineMap : (ℝ × smoothLinearSpace E) →ₗ[ℝ] Fn n where
  toFun z := z.1 • 1 + ∑ i, z.2.val i • X i
  map_add' := by
    intro z t
    change (z.1 + t.1) • (1 : Fn n) + ∑ i, (z.2.val i + t.2.val i) • X i = _
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro c z
    change (c * z.1) • (1 : Fn n) + ∑ i, (c * z.2.val i) • X i = c • _
    simp only [smul_add, Finset.smul_sum, smul_smul]

theorem affineMap_injective : Function.Injective (affineMap E) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  change z.1 • (1 : Fn n) + ∑ i, z.2.val i • X i = 0 at hz
  have hc := congrArg (fun g : Fn n => g 0) hz
  simp at hc
  refine Prod.ext hc (Subtype.ext ?_)
  ext j
  have hj := congrArg (fun g : Fn n => g (Pi.single j 1)) hz
  simpa [hc, Pi.single_apply] using hj

variable (f : Fin n → Fn n) (h : Fin m → Fn n)

/-- A visible coordinate gives the unit by a double commutator. -/
theorem unit_multiplier_mem (hn : 2 ≤ n)
    (hr : Module.finrank ℝ (smoothLinearSpace (smoothEstimationAlgebra f h)) = n - 1) :
    M ℝ (1 : Fn n) ∈ smoothEstimationAlgebra f h := by
  obtain ⟨U,hU,ha⟩ := exists_aligned hr
  let i : Fin n := ⟨0, by omega⟩
  have hi : i.val < n-1 := by simp [i]; omega
  let F := rotatedDrift U f
  let H := fun j => rotate U (h j)
  apply (rotate_mem U hU f h 1).mpr
  rw [map_one, M_one, ← smooth_lemma_2_14_2_X F (smoothEta F H) i]
  exact (smoothEstimationAlgebra F H).lie_mem
    ((smoothEstimationAlgebra F H).lie_mem smooth_generator_mem (ha.coord hi)) (ha.coord hi)

/-- The multiplier space is exactly the image of the affine parametrization. -/
theorem smoothMultiplierSpace_eq (hn : 2 ≤ n)
    (hf : Module.Finite ℝ (smoothEstimationAlgebra f h))
    (hr : Module.finrank ℝ (smoothLinearSpace (smoothEstimationAlgebra f h)) = n - 1) :
    smoothMultiplierSpace (smoothEstimationAlgebra f h) =
      (affineMap (smoothEstimationAlgebra f h)).range := by
  let A := smoothEstimationAlgebra f h
  have h1 := unit_multiplier_mem f h hn hr
  ext u
  change M ℝ u ∈ A ↔ ∃ z, affineMap A z = u
  constructor
  · intro hu
    obtain ⟨c,a,ha⟩ := strongMitterCorankOne hn f h hf hr u hu
    have he : u = c • (1 : Fn n) + ∑ i, a i • X i := by
      ext x
      simp [ha]
    have hb : WithLp.toLp 2 a ∈ smoothLinearSpace A := by
      have hs := A.sub_mem hu (A.smul_mem c h1)
      rw [he, M_add, M_smul, add_sub_cancel_left] at hs
      exact hs
    exact ⟨(c, ⟨WithLp.toLp 2 a,hb⟩), he.symm⟩
  · rintro ⟨⟨c,a⟩,rfl⟩
    change M ℝ (c • (1 : Fn n) + ∑ i, a.val i • X i) ∈ A
    rw [M_add, M_smul]
    exact A.add_mem (A.smul_mem c h1) a.property

/-- In linear corank one the space of all smooth multipliers has dimension `n`. -/
theorem smoothMultiplierDimension (hn : 2 ≤ n)
    (hf : Module.Finite ℝ (smoothEstimationAlgebra f h))
    (hr : Module.finrank ℝ (smoothLinearSpace (smoothEstimationAlgebra f h)) = n - 1) :
    Module.finrank ℝ (smoothMultiplierSpace (smoothEstimationAlgebra f h)) = n := by
  rw [smoothMultiplierSpace_eq f h hn hf hr,
    LinearMap.finrank_range_of_inj (affineMap_injective _), Module.finrank_prod,
    Module.finrank_self, hr]
  omega

end

end MitterLean
