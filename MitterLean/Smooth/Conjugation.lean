module

public import MitterLean.Smooth.Estimation

@[expose] public section

/-!
# Transport of smooth estimation algebras

These lemmas apply both to changes of coordinates and to conjugation by
a nowhere-vanishing function. In the second application the potential
of the original system stays fixed.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n m : ℕ} {f F : Fin n → Fn n} {η θ : Fn n} {h H : Fin m → Fn n}
  {E E' : LieSubalgebra ℝ (EndOp n)}

theorem generated_L : L₀ pdDer f η ∈ generated f η h :=
  LieSubalgebra.subset_lieSpan (Set.mem_insert _ _)

theorem generated_obs (j : Fin m) : M ℝ (h j) ∈ generated f η h :=
  LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem _ (Set.mem_range_self j))

theorem generated_le (hL : L₀ pdDer f η ∈ E) (hobs : ∀ j, M ℝ (h j) ∈ E) :
    generated f η h ≤ E := by
  apply LieSubalgebra.lieSpan_le.mpr
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact hL
  · exact hobs j

theorem generated_map (e : EndOp n ≃ₐ[ℝ] EndOp n)
    (hL : e (L₀ pdDer f η) = L₀ pdDer F θ) (hobs : ∀ j, e (M ℝ (h j)) = M ℝ (H j)) :
    (generated f η h).map e.toLieEquiv.toLieHom = generated F θ H := by
  unfold generated
  rw [LieSubalgebra.map_lieSpan, Set.image_insert_eq, ← Set.range_comp]
  simp only [Function.comp_def, LieEquiv.coe_toLieHom, AlgEquiv.toLieEquiv_apply, hL, hobs]

theorem finite_conj {e : EndOp n ≃ₐ[ℝ] EndOp n} (he : E.map e.toLieEquiv.toLieHom = E')
    (hf : Module.Finite ℝ E) : Module.Finite ℝ E' := by
  subst E'
  exact Module.Finite.equiv (LieSubalgebra.equivMapOfInjective e.toLieEquiv.toLieHom E
    e.injective).toLinearEquiv

theorem mem_conj {e : EndOp n ≃ₐ[ℝ] EndOp n} (he : E.map e.toLieEquiv.toLieHom = E')
    (T : EndOp n) : T ∈ E ↔ e T ∈ E' := by
  rw [← he, LieSubalgebra.mem_map]
  exact ⟨fun h => ⟨T,h,rfl⟩, fun ⟨S,hS,hs⟩ => (show S = T from e.injective hs) ▸ hS⟩

theorem conj_eq (e : Fn n ≃ₗ[ℝ] Fn n) {T S : EndOp n}
    (h : ∀ u, e (T u) = S (e u)) : e.conjAlgEquiv ℝ T = S := by
  apply LinearMap.ext
  intro v
  change e (T (e.symm v)) = S v
  rw [h, e.apply_symm_apply]

def linearMultipliers (E : LieSubalgebra ℝ (EndOp n)) : Submodule ℝ (Poly n) :=
  (smoothLinearSpace E).map linearPolynomial

theorem mem_linearMultipliers {p : Poly n} :
    p ∈ linearMultipliers E ↔
      p ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ 1 ∧ M ℝ (ev p) ∈ E := by
  rw [← linearPolynomial_range]
  have hev (a : Coefficients n) : ev (linearPolynomial a) = ∑ i, a i • X i := by
    rw [linearPolynomial_apply, OrthogonalNormalization.affine, map_zero, add_zero]
    simp_rw [← MvPolynomial.smul_eq_C_mul, map_sum, map_smul, ev_X]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,rfl⟩, by rw [hev]; exact ha⟩
  · rintro ⟨⟨a,rfl⟩,ha⟩
    rw [hev] at ha
    exact ⟨a,ha,rfl⟩

theorem linearMultipliers_finrank (E : LieSubalgebra ℝ (EndOp n)) :
    Module.finrank ℝ (linearMultipliers E) = Module.finrank ℝ (smoothLinearSpace E) :=
  (Submodule.equivMapOfInjective _ linearPolynomial_injective _).finrank_eq.symm

theorem linearMultipliers_eq (h : ∀ u, M ℝ u ∈ E ↔ M ℝ u ∈ E') :
    linearMultipliers E = linearMultipliers E' := by
  ext p
  rw [mem_linearMultipliers, mem_linearMultipliers, h]

end

end MitterLean.SmoothModel
