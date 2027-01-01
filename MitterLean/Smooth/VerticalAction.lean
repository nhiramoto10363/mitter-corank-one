module

public import MitterLean.Smooth.VerticalGrowth

@[expose] public section

/-!
# Operators of first order in the last variable

The tests below allow arbitrary order in the visible variables. This
matters when `[L, [L, D_i]]` has a visible second-order part.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n : ℕ} {f w : Fin n → Fn n} {η u v p q : Fn n} {y : Fin n}
  {E : LieSubalgebra ℝ (EndOp n)} {T S : EndOp n}

/-- All visible derivatives of order one are polynomials. -/
def VisiblePartials (y : Fin n) (u : Fn n) := ∀ i, i ≠ y → IsPolynomial (pdDer i u)

theorem VisiblePartials.derivative (hu : VisiblePartials y u) (j : Fin n) :
    VisiblePartials y (pdDer j u) := by
  intro i hi
  rw [pdDer_comm]
  exact (hu i hi).partial_derivative j

/-- The last component of the operator is `p`. Its action on scalar
multipliers is specified modulo polynomial-preserving operators. -/
structure VerticalAction (y : Fin n) (T : EndOp n) (p : Fn n) : Prop where
  preserves : PreservesPolynomials T
  coeff : IsPolynomial p
  top : delta y T = M ℝ p
  action : ∀ g, VisiblePartials y g → ScalarPart ⁅T,M ℝ g⁆ (p * pdDer y g)

namespace VerticalAction

theorem of_field (hf : ∀ i, IsPolynomial (f i)) (hw : ∀ i, IsPolynomial (w i))
    (hu : IsPolynomial u) (y : Fin n) : VerticalAction y (field f w u) (w y) := by
  refine ⟨PreservesPolynomials.field_op hf hw hu, hw y, delta_field _ _ _ _, ?_⟩
  intro g hg
  rw [lie_field_M, ScalarPart, ← M_sub, ← Finset.sum_erase_eq_sub (Finset.mem_univ y)]
  exact PreservesPolynomials.multiplier
    (IsPolynomial.sum fun i hi => (hw i).mul (hg i (Finset.mem_erase.mp hi).1))

theorem of_mem (hb : HasOrderBound E) (hL : L₀ pdDer f η ∈ E) (hf : ∀ i, IsPolynomial (f i))
    (hT : field f w u ∈ E) (y : Fin n) : VerticalAction y (field f w u) (w y) :=
  of_field hf (fun i => polynomial_of_field i hb hL hT (delta_field f w u))
    (polynomial_scalar hb hL hf hT) y

theorem add (hT : VerticalAction y T p) (hS : VerticalAction y S q) :
    VerticalAction y (T+S) (p+q) := by
  refine ⟨hT.preserves.add hS.preserves, hT.coeff.add hS.coeff,
    by rw [map_add, hT.top, hS.top, M_add], fun g hg => ?_⟩
  rw [add_lie, add_mul]
  exact (hT.action _ hg).add (hS.action _ hg)

theorem smul (hT : VerticalAction y T p) (a : ℝ) : VerticalAction y (a • T) (a • p) := by
  refine ⟨hT.preserves.smul a, hT.coeff.smul a,
    by rw [map_smul, hT.top, M_smul], fun g hg => ?_⟩
  rw [smul_lie, smul_mul_assoc]
  exact (hT.action _ hg).smul a

theorem covariant (hT : VerticalAction y T p) (hf : ∀ i, IsPolynomial (f i)) (i : Fin n) :
    VerticalAction y ⁅D pdDer f i,T⁆ (pdDer i p) := by
  refine ⟨(PreservesPolynomials.covariant hf i).lie hT.preserves,
    hT.coeff.partial_derivative i, by rw [delta_lie_D, hT.top, smooth_lie_D_M], fun g hg => ?_⟩
  have hx := ((hT.action g hg).covariant hf i).add ((hT.action _ (hg.derivative i)).smul (-1))
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, pdDer_comm i y, add_sub_cancel_left,
    mul_comm (pdDer y g)] at hx
  rw [lie_lie, smooth_lie_D_M]
  exact hx

theorem lie_L_M (hf : ∀ i, IsPolynomial (f i)) (η : Fn n) (hp : IsPolynomial p) (y : Fin n) :
    VerticalAction y ⁅L₀ pdDer f η,M ℝ p⁆ (pdDer y p) := by
  rw [lie_L_M_field]
  exact of_field hf (fun i => hp.partial_derivative i)
    ((IsPolynomial.sum fun i _ => (hp.partial_derivative i).partial_derivative i).smul _) y

theorem scalar_lie_L (hT : VerticalAction y T p) (hf : ∀ i, IsPolynomial (f i))
    (hη : VisiblePartials y η) :
    ScalarPart ⁅L₀ pdDer f η,T⁆ ((2⁻¹ : ℝ) • (p * pdDer y η)) := by
  let A := ∑ i, D pdDer f i ^ 2
  have hA : PreservesPolynomials A := PreservesPolynomials.sum fun i _ => by
    rw [pow_two]
    exact (PreservesPolynomials.covariant hf i).mul (PreservesPolynomials.covariant hf i)
  rw [L₀, smul_lie, sub_lie, ← lie_skew (M ℝ η), sub_neg_eq_add]
  exact (ScalarPart.add_left (hA.lie hT.preserves) (hT.action _ hη)).smul _

theorem lie_L_preserves (hT : VerticalAction y T 0) (hf : ∀ i, IsPolynomial (f i))
    (hη : VisiblePartials y η) :
    PreservesPolynomials ⁅L₀ pdDer f η,T⁆ := by
  simpa only [ScalarPart, zero_mul, smul_zero, M_zero, sub_zero] using hT.scalar_lie_L hf hη

end VerticalAction

def Coupled (E : LieSubalgebra ℝ (EndOp n)) (y : Fin n) : Prop :=
  ∃ (T : EndOp n) (p : Fn n), T ∈ E ∧ VerticalAction y T p ∧ p ≠ 0

theorem exists_pure_coefficient (hy : y.val = n-1) (ha : Aligned E)
    (hL : L₀ pdDer f η ∈ E) (hf : ∀ i, IsPolynomial (f i)) (hc : Coupled E y) :
    ∃ (T : EndOp n) (p : Fn n), T ∈ E ∧ VerticalAction y T p ∧ p ≠ 0 ∧
      ∀ i, i ≠ y → pdDer i p = 0 := by
  classical
  let P := fun d : ℕ => ∃ (T : EndOp n) (p : Poly n),
    T ∈ E ∧ VerticalAction y T (ev p) ∧ ev p ≠ 0 ∧ p.totalDegree = d
  have hex : ∃ d, P d := by
    obtain ⟨T,u,hT,hv,hne⟩ := hc
    obtain ⟨p,rfl⟩ := hv.coeff
    exact ⟨_, T, p, hT, hv, hne, rfl⟩
  obtain ⟨T,p,hT,hv,hne,hdeg⟩ := (show P _ from Nat.find_spec hex)
  refine ⟨T,_,hT,hv,hne,fun i hi => ?_⟩
  by_contra hn
  have hd : 0 < p.totalDegree := by
    by_contra! hz
    apply hn
    rw [← ev_pderiv, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero hz), MvPolynomial.pderiv_C, map_zero]
  have hlt := OperatorSystem.totalDegree_pderiv_le_pred i p
  have hmem := E.lie_mem (ha.covariant hL (visible_of_ne hy hi)) hT
  apply Nat.find_min hex (show (MvPolynomial.pderiv i p).totalDegree < Nat.find hex by omega)
  exact ⟨_, _, hmem, by rw [ev_pderiv]; exact hv.covariant hf i, by rw [ev_pderiv]; exact hn, rfl⟩

end

end MitterLean.SmoothModel
