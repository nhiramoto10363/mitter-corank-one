module

public import MitterLean.Smooth.VerticalAction

@[expose] public section

/-!
# Detecting mixed derivatives of the potential

A horizontal field `Y` satisfying `[D_y,Y]=M_p` gives a vertical action of
`[L,Y]` with coefficient `p`. Its possibly second-order visible part is
harmless because only commutators with functions having polynomial visible
derivatives are tested.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n : ℕ} {f w : Fin n → Fn n} {η u v p : Fn n} {y : Fin n}
  {E : LieSubalgebra ℝ (EndOp n)} {T : EndOp n}

theorem VerticalAction.horizontal (hT : VerticalAction y T 0)
    (hv : VisiblePartials y v) : PreservesPolynomials ⁅T,M ℝ v⁆ := by
  simpa only [ScalarPart, zero_mul, M_zero, sub_zero] using hT.action v hv

private theorem split_lie_L_M (hf : ∀ i, IsPolynomial (f i)) (η : Fn n)
    (hv : VisiblePartials y v) :
    ∃ A : EndOp n, PreservesPolynomials A ∧
      ⁅L₀ pdDer f η,M ℝ v⁆ = A + (M ℝ (pdDer y v) * D pdDer f y +
        (2⁻¹ : ℝ) • M ℝ (pdDer y (pdDer y v))) := by
  let I := Finset.univ.erase y
  refine ⟨(∑ j ∈ I, M ℝ (pdDer j v) * D pdDer f j) +
    (2⁻¹ : ℝ) • M ℝ (∑ j ∈ I, pdDer j (pdDer j v)), ?_, ?_⟩
  · apply PreservesPolynomials.add
    · exact PreservesPolynomials.sum fun j hj =>
        (PreservesPolynomials.multiplier (hv j (Finset.mem_erase.mp hj).1)).mul
          (PreservesPolynomials.covariant hf j)
    · exact (PreservesPolynomials.multiplier (IsPolynomial.sum fun j hj =>
        (hv j (Finset.mem_erase.mp hj).1).partial_derivative j)).smul _
  · rw [smooth_lemma_2_14_0, add_add_add_comm (∑ j ∈ I, _), ← smul_add, ← M_add]
    unfold I
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ y), Finset.sum_erase_add _ _ (Finset.mem_univ y)]

private theorem horizontal_commutator (hT : VerticalAction y T 0)
    (hf : ∀ i, IsPolynomial (f i)) (hp : ⁅D pdDer f y,T⁆ = M ℝ p)
    (hv : VisiblePartials y v) (η : Fn n) :
    ScalarPart ⁅T,⁅L₀ pdDer f η,M ℝ v⁆⁆ (-(p * pdDer y v)) := by
  obtain ⟨A,hA,he⟩ := split_lie_L_M hf η hv
  have h : ⁅T,M ℝ (pdDer y v) * D pdDer f y⁆ =
      ⁅T,M ℝ (pdDer y v)⁆ * D pdDer f y - M ℝ (p * pdDer y v) := by
    rw [mul_comm p, ← M_mul, ← hp]
    simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
    abel
  rw [he, lie_add, lie_add, h, lie_smul]
  apply ScalarPart.add_left (hT.preserves.lie hA)
  rw [ScalarPart, M_neg, sub_neg_eq_add, add_right_comm, sub_add_cancel]
  exact ((hT.horizontal (hv.derivative y)).mul (PreservesPolynomials.covariant hf y)).add
    ((hT.horizontal ((hv.derivative y).derivative y)).smul _)

theorem horizontal_field_lie_L (hf : ∀ i, IsPolynomial (f i)) (hη : VisiblePartials y η)
    (hT : VerticalAction y (field f w u) 0)
    (hp : ⁅D pdDer f y,field f w u⁆ = M ℝ p) :
    VerticalAction y ⁅L₀ pdDer f η,field f w u⁆ p := by
  have hpp : IsPolynomial p := by
    have h := (PreservesPolynomials.covariant hf y).lie hT.preserves
    rw [hp] at h
    simpa using (show IsPolynomial (p * 1) from h 1 IsPolynomial.one)
  refine ⟨hT.lie_L_preserves hf hη, hpp, ?_, fun g hg => ?_⟩
  · rw [delta_lie, delta_L, hT.top, M_zero, lie_zero, add_zero, hp]
  · have hg' := hT.horizontal hg
    rw [lie_field_M] at hg'
    have hpg : IsPolynomial (∑ j, w j * pdDer j g) := by
      simpa using (show IsPolynomial ((∑ j, w j * pdDer j g) * 1) from hg' 1 IsPolynomial.one)
    have h := (horizontal_commutator hT hf hp hg η).smul (-1)
    rw [neg_one_smul, neg_one_smul, neg_neg] at h
    rw [lie_lie, lie_field_M, sub_eq_add_neg]
    exact ScalarPart.add_left (PreservesPolynomials.lie_L_M hf hpg η) h

theorem uncoupled_multiplier (hL : L₀ pdDer f η ∈ E) (hb : HasOrderBound E)
    (hf : ∀ i, IsPolynomial (f i)) (hc : ¬Coupled E y) (hu : M ℝ u ∈ E) :
    pdDer y u = 0 := by
  by_contra h
  exact hc ⟨_,_,E.lie_mem hL hu, VerticalAction.lie_L_M hf η
    (polynomial_of_multiplier hb hL hu) y,h⟩

theorem uncoupled_column (hy : y.val = n-1) (hL : L₀ pdDer f η ∈ E)
    (hb : HasOrderBound E) (ha : Aligned E)
    (hf : ∀ i, IsPolynomial (f i)) (hc : ¬Coupled E y) (i : Fin n) :
    ω pdDer f i y = 0 := by
  by_cases hi : i = y
  · subst i; rw [ω, sub_self]
  have hT := E.lie_mem hL (ha.covariant hL (visible_of_ne hy hi))
  rw [lie_L_D_field] at hT
  by_contra h
  exact hc ⟨_,_,hT,VerticalAction.of_mem hb hL hf hT y,h⟩

theorem uncoupled_mixed (hy : y.val = n-1) (hL : L₀ pdDer f η ∈ E)
    (hb : HasOrderBound E) (ha : Aligned E)
    (hf : ∀ i, IsPolynomial (f i)) (hc : ¬Coupled E y) (i : Fin n) (hi : i ≠ y) :
    pdDer y (pdDer i η) = 0 := by
  have hc' := uncoupled_column hy hL hb ha hf hc
  have hw (j) : pdDer y (ω pdDer f i j) = 0 := by
    have h := smooth_ω_cyclic f i j y
    rw [smooth_ω_antisymm f y i, hc', hc', neg_zero, map_zero, map_zero,
      add_zero, add_zero] at h
    exact h
  have hT := E.lie_mem hL (ha.covariant hL (visible_of_ne hy hi))
  rw [lie_L_D_field] at hT
  have haction := VerticalAction.of_mem hb hL hf hT y
  rw [hc'] at haction
  have hd : ⁅D pdDer f y,field f (ω pdDer f i) (driftTerm f η i)⁆ =
      M ℝ ((2⁻¹ : ℝ) • pdDer y (pdDer i η)) := by
    rw [lie_D_field]
    simp only [driftTerm, map_sum, Derivation.map_smul, map_add,
      pdDer_comm y _ (ω pdDer f i _), hw, hc', mul_zero, Finset.sum_const_zero, zero_add,
      field, M_zero, zero_mul, map_zero]
  have hvis : VisiblePartials y η := fun j hj =>
    polynomial_visible_eta hb ha hL hf (visible_of_ne hy hj)
  have he := horizontal_field_lie_L hf hvis haction hd
  by_contra hn
  exact hc ⟨_,_,E.lie_mem hL hT,he,smul_ne_zero (by norm_num) hn⟩

end

end MitterLean.SmoothModel
