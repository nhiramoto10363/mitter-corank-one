module

public import MitterLean.Smooth.VerticalGrowth

@[expose] public section

/-!
# Changing an independent last-coordinate operator

Both `A + V` and `A + W` have the same horizontal generator `A`. If `V`
and `W` commute with `A` and the observations, the Lie words containing
observations are unchanged. A coordinate commutator detects the scalar
coefficient of the generator in the remaining one-dimensional summand.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n m : ℕ} {A V W T S : EndOp n} {y : Fin n} {h : Fin m → Fn n}

def Horizontal (y : Fin n) (V W T : EndOp n) : Prop :=
  delta y T = 0 ∧ ⁅T,V⁆ = 0 ∧ ⁅T,W⁆ = 0

namespace Horizontal

theorem zero : Horizontal y V W 0 := ⟨map_zero _, zero_lie _, zero_lie _⟩

theorem swap (hT : Horizontal y V W T) : Horizontal y W V T :=
  ⟨hT.1,hT.2.2,hT.2.1⟩

theorem add (hT : Horizontal y V W T) (hS : Horizontal y V W S) :
    Horizontal y V W (T+S) := by
  simp only [Horizontal, map_add, add_lie, hT.1, hT.2.1, hT.2.2, hS.1,
    hS.2.1, hS.2.2, add_zero, and_self]

theorem smul (hT : Horizontal y V W T) (c : ℝ) : Horizontal y V W (c • T) := by
  simp only [Horizontal, map_smul, smul_lie, hT.1, hT.2.1, hT.2.2, smul_zero, and_self]

theorem lie (hT : Horizontal y V W T) (hS : Horizontal y V W S) :
    Horizontal y V W ⁅T,S⁆ := by
  refine ⟨by rw [delta_lie, hT.1, hS.1, zero_lie, lie_zero, add_zero], ?_, ?_⟩
  · rw [lie_lie, hS.2.1, hT.2.1, lie_zero, lie_zero, sub_zero]
  · rw [lie_lie, hS.2.2, hT.2.2, lie_zero, lie_zero, sub_zero]

end Horizontal

private def spanWith (B : EndOp n) (h : Fin m → Fn n) : LieSubalgebra ℝ (EndOp n) :=
  LieSubalgebra.lieSpan ℝ _ (insert B (Set.range fun j => M ℝ (h j)))

private theorem decompose (hA : Horizontal y V W A)
    (hh : ∀ j, Horizontal y V W (M ℝ (h j))) (hT : T ∈ spanWith (A+V) h) :
    ∃ (c : ℝ) (R : EndOp n), T = c • (A+V) + R ∧ Horizontal y V W R ∧
      R ∈ spanWith (A+W) h := by
  let E := spanWith (A+W) h
  have hL : A+W ∈ E := LieSubalgebra.subset_lieSpan (Set.mem_insert _ _)
  refine LieSubalgebra.lieSpan_induction ℝ (p := fun T _ =>
    ∃ (c : ℝ) (R : EndOp n), T = c • (A+V) + R ∧ Horizontal y V W R ∧ R ∈ E)
    ?_ ⟨0,0,by simp,Horizontal.zero,E.zero_mem⟩ ?_ ?_ ?_ hT
  · rintro _ (rfl | ⟨j,rfl⟩)
    · exact ⟨1,0,by simp,Horizontal.zero,E.zero_mem⟩
    · exact ⟨0,_,by simp,hh j,LieSubalgebra.subset_lieSpan
        (Set.mem_insert_of_mem _ (Set.mem_range_self j))⟩
  · rintro _ _ _ _ ⟨a,R,rfl,hR,hR'⟩ ⟨b,Q,rfl,hQ,hQ'⟩
    exact ⟨a+b,_,by rw [add_smul, add_add_add_comm],hR.add hQ,E.add_mem hR' hQ'⟩
  · rintro a _ _ ⟨b,R,rfl,hR,hR'⟩
    exact ⟨a*b,_,by rw [smul_add,mul_smul],hR.smul a,E.smul_mem a hR'⟩
  · rintro _ _ _ _ ⟨a,R,rfl,hR,hR'⟩ ⟨b,Q,rfl,hQ,hQ'⟩
    have hc (Z : EndOp n) (hZ : Horizontal y V W Z) (hZ' : Z ∈ E) : ⁅A,Z⁆ ∈ E := by
      have hmem := E.lie_mem hL hZ'
      rwa [add_lie, ← lie_skew W Z, hZ.2.2, neg_zero, add_zero] at hmem
    have hr : ⁅R,A⁆ ∈ E := by
      have hmem := E.lie_mem hR' hL
      rwa [lie_add, hR.2.2, add_zero] at hmem
    refine ⟨0, a • ⁅A,Q⁆ + (b • ⁅R,A⁆ + ⁅R,Q⁆), ?_,
      ((hA.lie hQ).smul a).add (((hR.lie hA).smul b).add (hR.lie hQ)),
      E.add_mem (E.smul_mem a (hc Q hQ hQ')) (E.add_mem (E.smul_mem b hr) (E.lie_mem hR' hQ'))⟩
    rw [add_lie, lie_add, lie_add, smul_lie, lie_smul, lie_self, smul_zero, smul_zero,
      zero_add, smul_lie, lie_smul, add_lie, lie_add, hR.2.1, ← lie_skew V Q, hQ.2.1,
      neg_zero, add_zero, add_zero, zero_smul, zero_add]

private theorem split_mem (hA : Horizontal y V W A)
    (hh : ∀ j, Horizontal y V W (M ℝ (h j))) (hV : delta y (delta y V) = 1)
    {u : Fn n} (hu : M ℝ u ∈ spanWith (A+V) h) : M ℝ u ∈ spanWith (A+W) h := by
  obtain ⟨c,R,he,hR,hR'⟩ := decompose hA hh hu
  have hz := congrArg (fun P => delta y (delta y P)) he
  simp only [delta_M, map_zero, map_add, map_smul, hA.1, hR.1, zero_add, add_zero, hV] at hz
  have hc := (smul_eq_zero.mp hz.symm).resolve_right end_one_ne_zero
  rwa [he, hc, zero_smul, zero_add]

theorem independent_replacement {f : Fin n → Fn n} {η θ : Fn n}
    (hA : Horizontal y V W A) (hh : ∀ j, Horizontal y V W (M ℝ (h j)))
    (hV : delta y (delta y V) = 1) (hW : delta y (delta y W) = 1)
    (hL : L₀ pdDer f η = A+V) (hL' : L₀ pdDer f θ = A+W)
    (hf : Module.Finite ℝ (generated f η h)) :
    Module.Finite ℝ (generated f θ h) ∧
      ∀ u, M ℝ u ∈ generated f η h ↔ M ℝ u ∈ generated f θ h := by
  change Module.Finite ℝ (spanWith (L₀ pdDer f η) h) at hf
  change Module.Finite ℝ (spanWith (L₀ pdDer f θ) h) ∧ ∀ u,
    M ℝ u ∈ spanWith (L₀ pdDer f η) h ↔ M ℝ u ∈ spanWith (L₀ pdDer f θ) h
  rw [hL] at hf
  rw [hL,hL']
  have hh' (j) := (hh j).swap
  refine ⟨?_, fun u => ⟨split_mem hA hh hV, split_mem hA.swap hh' hW⟩⟩
  let S := (spanWith (A+V) h).toSubmodule
  let _ : Module.Finite ℝ S := hf
  have hin : (spanWith (A+W) h).toSubmodule ≤ Submodule.span ℝ {A+W} ⊔ S := by
    intro T hT
    obtain ⟨c,R,he,_,hr⟩ := decompose hA.swap hh' hT
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,R,hr,he.symm⟩
  exact Submodule.finiteDimensional_of_le hin

end

end MitterLean.SmoothModel
