module

public import MitterLean.Main
public import MitterLean.Smooth.Estimation

@[expose] public section

/-!
# Corank one on smooth functions for polynomial coefficients

We define the Lie algebra by its generators on all smooth functions. When
the coefficients are polynomials, this algebra is precisely the image of
the polynomial estimation algebra. Evaluating an arbitrary multiplication
operator on the constant function one recovers its polynomial coefficient.
-/

namespace MitterLean.CorankOnePolynomial

open SmoothModel (Smooth pdDer)
open WeylSmooth MvPolynomial PolyWeyl

noncomputable section

variable {n m : ℕ}

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

namespace OperatorSystem

variable (s : OperatorSystem n)

/-- The polynomial operator acts on all smooth functions with the given potential. -/
abbrev smoothAlgebra :=
  generated (fun i => ev (s.drift i)) (ev s.eta) (fun j => ev (s.observation j))

theorem map_algebra : s.algebra.map ρLie = s.smoothAlgebra := by
  unfold algebra WeylAlgebra.estimationAlgebra smoothAlgebra generated
  rw [LieSubalgebra.map_lieSpan, Set.image_insert_eq, ρLie_apply, ρ_L₀,
    Set.image_image, ← Set.range_comp]
  simp only [Function.comp_def, ρLie_apply, ρ_M]

theorem comap_smoothAlgebra : s.smoothAlgebra.comap ρLie = s.algebra := by
  ext P
  rw [← map_algebra, LieSubalgebra.mem_comap, LieSubalgebra.mem_map]
  exact ⟨fun ⟨Q, hQ, h⟩ => (show Q = P from ρ_injective h) ▸ hQ,
    fun h => ⟨P, h, rfl⟩⟩

theorem finite_of_smooth (hf : Module.Finite ℝ s.smoothAlgebra) : s.FiniteDimensional := by
  unfold FiniteDimensional
  rw [← comap_smoothAlgebra]
  exact of_not_not fun h => not_finite_of_comap_ρ _ h hf

theorem smooth_multiplier_mem (p : Poly n) :
    M ℝ (ev p) ∈ s.smoothAlgebra ↔ WeylAlgebra.M p ∈ s.algebra := by
  rw [← comap_smoothAlgebra, LieSubalgebra.mem_comap, ρLie_apply, ρ_M]

theorem polynomial_of_smooth_multiplier {g : Smooth (Fin n)}
    (hg : M ℝ g ∈ s.smoothAlgebra) : ∃ p : Poly n, g = ev p := by
  rw [← map_algebra, LieSubalgebra.mem_map] at hg
  obtain ⟨P, _, hP⟩ := hg
  refine ⟨P.1 1, ?_⟩
  rw [← ρ_apply_ev, ← ρLie_apply, hP, map_one]
  change g = g * 1
  rw [mul_one]

theorem smoothLinearSpace_eq :
    smoothLinearSpace s.smoothAlgebra = s.linearSpace.comap linearPolynomial := by
  ext a
  have hhom : linearPolynomial a ∈ homogeneousSubmodule (Fin n) ℝ 1 := by
    rw [← linearPolynomial_range]
    exact ⟨a, rfl⟩
  have hev : ev (linearPolynomial a) = ∑ i, a i • SmoothModel.X i := by
    rw [linearPolynomial_apply, OrthogonalNormalization.affine, map_zero, add_zero]
    simp_rw [← smul_eq_C_mul, map_sum, map_smul, ev_X]
  change M ℝ (∑ i, a i • SmoothModel.X i) ∈ s.smoothAlgebra ↔
    linearPolynomial a ∈ homogeneousSubmodule (Fin n) ℝ 1 ∧
    WeylAlgebra.M (linearPolynomial a) ∈ s.algebra
  rw [← hev, smooth_multiplier_mem, and_iff_right hhom]

theorem smoothRank_eq :
    Module.finrank ℝ (smoothLinearSpace s.smoothAlgebra) = s.linearRank := by
  rw [smoothLinearSpace_eq, (Submodule.equivMapOfInjective _ linearPolynomial_injective _).finrank_eq,
    Submodule.map_comap_eq, linearPolynomial_range, inf_eq_right.mpr
      (show s.linearSpace ≤ _ from inf_le_left)]
  rfl

end OperatorSystem

namespace PolynomialSystem

variable (s : PolynomialSystem n)

/-- Operate on the full space of smooth functions, with polynomial input data. -/
abbrev smoothAlgebra :=
  smoothEstimationAlgebra (fun i => ev (s.drift i)) (fun j => ev (s.observation j))

theorem ev_eta :
    ev s.eta = smoothEta (fun i => ev (s.drift i)) (fun j => ev (s.observation j)) := by
  simp only [eta, smoothEta, map_add, map_sum, map_pow, ev_pderiv]

theorem smoothAlgebra_eq : s.smoothAlgebra = s.asOperatorSystem.smoothAlgebra := by
  change generated _ _ _ = generated _ (ev s.eta) _
  rw [ev_eta]
  rfl

theorem map_algebra : s.algebra.map ρLie = s.smoothAlgebra :=
  s.asOperatorSystem.map_algebra.trans s.smoothAlgebra_eq.symm

theorem comap_smoothAlgebra : s.smoothAlgebra.comap ρLie = s.algebra := by
  rw [s.smoothAlgebra_eq]
  exact s.asOperatorSystem.comap_smoothAlgebra

theorem finite_of_smooth (hf : Module.Finite ℝ s.smoothAlgebra) : s.FiniteDimensional := by
  rw [s.smoothAlgebra_eq] at hf
  exact s.asOperatorSystem.finite_of_smooth hf

theorem smooth_multiplier_mem (p : Poly n) :
    M ℝ (ev p) ∈ s.smoothAlgebra ↔ WeylAlgebra.M p ∈ s.algebra := by
  rw [s.smoothAlgebra_eq]
  exact s.asOperatorSystem.smooth_multiplier_mem p

theorem polynomial_of_smooth_multiplier {g : Smooth (Fin n)}
    (hg : M ℝ g ∈ s.smoothAlgebra) : ∃ p : Poly n, g = ev p := by
  rw [s.smoothAlgebra_eq] at hg
  exact s.asOperatorSystem.polynomial_of_smooth_multiplier hg

theorem smoothLinearSpace_eq :
    smoothLinearSpace s.smoothAlgebra = s.linearSpace.comap linearPolynomial := by
  rw [s.smoothAlgebra_eq]
  exact s.asOperatorSystem.smoothLinearSpace_eq

theorem smoothRank_eq :
    Module.finrank ℝ (smoothLinearSpace s.smoothAlgebra) = s.linearRank := by
  rw [s.smoothAlgebra_eq]
  exact s.asOperatorSystem.smoothRank_eq

end PolynomialSystem

/-- A polynomial of total degree at most one is affine in the ordinary pointwise sense. -/
theorem affine_of_degree_le_one (p : Poly n) (hp : p.totalDegree ≤ 1) :
    ∃ (c : ℝ) (a : Fin n → ℝ), ∀ x, ev p x = c + ∑ i, a i * x i := by
  let a : Fin n → ℝ := fun i => (pderiv i p).coeff 0
  have h : ∀ i, pderiv i (p - MomentumForms.lin a) = 0 := by
    intro i
    rw [map_sub, MomentumForms.pderiv_lin, OperatorSystem.pderiv_eq_C_of_affine hp, sub_self]
  obtain ⟨c, hc⟩ := OperatorSystem.eq_C_of_pderiv_eq_zero h
  refine ⟨c, a, fun x => ?_⟩
  rw [ev_apply, sub_eq_iff_eq_add.mp hc]
  simp [MomentumForms.lin]

/-- Strong Mitter statement on smooth functions with polynomial drift and observations.
The multiplier itself is an arbitrary smooth function. -/
theorem affineSmoothMultiplier (hn : 2 ≤ n) (s : PolynomialSystem n)
    (hf : Module.Finite ℝ s.smoothAlgebra)
    (hr : Module.finrank ℝ (smoothLinearSpace s.smoothAlgebra) = n - 1)
    (g : Smooth (Fin n)) (hg : M ℝ g ∈ s.smoothAlgebra) :
    ∃ (c : ℝ) (a : Fin n → ℝ), ∀ x, g x = c + ∑ i, a i * x i := by
  obtain ⟨p, rfl⟩ := s.polynomial_of_smooth_multiplier hg
  rw [s.smoothRank_eq] at hr
  exact affine_of_degree_le_one p (multiplier_degree_le_one hn s (s.finite_of_smooth hf) hr p
    ((s.smooth_multiplier_mem p).mp hg))

/-- Polynomial drift suffices. Finiteness implies the observations are polynomial. -/
theorem affineWithPolynomialDrift (hn : 2 ≤ n) (F : Fin n → Poly n)
    (h : Fin m → Smooth (Fin n))
    (hf : Module.Finite ℝ (smoothEstimationAlgebra (fun i => ev (F i)) h))
    (hr : Module.finrank ℝ (smoothLinearSpace
      (smoothEstimationAlgebra (fun i => ev (F i)) h)) = n - 1)
    (g : Smooth (Fin n)) (hg : M ℝ g ∈ smoothEstimationAlgebra (fun i => ev (F i)) h) :
    ∃ (c : ℝ) (a : Fin n → ℝ), ∀ x, g x = c + ∑ i, a i * x i := by
  choose p hp using smooth_observations_polynomial hf
  have he : h = fun j => ev (p j) := (funext hp).symm
  subst h
  exact affineSmoothMultiplier hn ⟨m, F, p⟩ hf hr g hg

end

end MitterLean.CorankOnePolynomial
