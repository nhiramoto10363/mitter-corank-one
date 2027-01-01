module

public import MitterLean.Smooth.Rotation

@[expose] public section

/-!
# Polynomial curvature and a polynomial representative

Finite order makes the visible rows of the curvature polynomial.
Antisymmetry recovers the remaining row in corank one. Contracting each
homogeneous component of the closed two-form with the Euler field then
gives an explicit polynomial drift with the same curvature.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n : ℕ} {f : Fin n → Fn n} {η : Fn n} {E : LieSubalgebra ℝ (EndOp n)}

def field (f w : Fin n → Fn n) (u : Fn n) : EndOp n :=
  (∑ i, M ℝ (w i) * D pdDer f i) + M ℝ u

theorem delta_field (f w : Fin n → Fn n) (u : Fn n) (i : Fin n) :
    delta i (field f w u) = M ℝ (w i) := by
  unfold field
  rw [map_add, delta_M, add_zero, map_sum]
  simp only [delta_apply, smooth_lemma_2_13_2, pdDer_X]
  simp [mul_ite, apply_ite (M ℝ)]

def driftTerm (f : Fin n → Fn n) (η : Fn n) (j : Fin n) : Fn n :=
  (2⁻¹ : ℝ) • ((∑ a, pdDer a (ω pdDer f j a)) + pdDer j η)

theorem lie_L_D_field (f : Fin n → Fn n) (η : Fn n) (j : Fin n) :
    ⁅L₀ pdDer f η, D pdDer f j⁆ = field f (ω pdDer f j) (driftTerm f η j) := by
  rw [smooth_lemma_2_14_3, field, driftTerm, M_smul, M_add, smul_add, add_assoc]

theorem polynomial_curvature (hb : HasOrderBound E) (ha : Aligned E)
    (hL : L₀ pdDer f η ∈ E) (i j : Fin n) : IsPolynomial (ω pdDer f i j) := by
  have hrow (a b : Fin n) (ha' : a.val < n-1) : IsPolynomial (ω pdDer f a b) := by
    have h := E.lie_mem hL (ha.covariant hL ha')
    rw [lie_L_D_field] at h
    exact polynomial_of_field b hb hL h (delta_field _ _ _)
  by_cases hi : i.val < n-1
  · exact hrow i j hi
  by_cases hj : j.val < n-1
  · rw [smooth_ω_antisymm]
    exact (hrow j i hj).neg
  have hij : i = j := Fin.ext (by omega)
  subst j
  rw [ω, sub_self]
  exact IsPolynomial.zero

open MvPolynomial in
/-- Radial homotopy for a polynomial closed two-form. -/
theorem curvature_primitive (W : Fin n → Fin n → Poly n)
    (ha : ∀ i j, W i j = -W j i)
    (hc : ∀ i j k, pderiv i (W k j) - pderiv j (W k i) = pderiv k (W i j)) :
    ∃ F : Fin n → Poly n, ∀ i j, pderiv i (F j) - pderiv j (F i) = W i j := by
  classical
  let d := ∑ i, ∑ j, (W i j).totalDegree
  let q := fun r i j => homogeneousComponent r (W i j)
  have qa (r : ℕ) (i j : Fin n) : q r i j = -q r j i := by
    unfold q
    rw [ha i j, map_neg]
  have qc (r : ℕ) (i j k : Fin n) :
      pderiv i (q r k j) - pderiv j (q r k i) = pderiv k (q r i j) := by
    cases r with
    | zero => simp [q, homogeneousComponent_zero]
    | succ r =>
      simp only [q, pderiv_homogeneousComponent_succ, ← map_sub, hc]
  let H := fun (r : ℕ) j => ∑ k, MvPolynomial.X k * q r k j
  have hd (r : ℕ) (i j : Fin n) : pderiv i (H r j) =
      (∑ k, MvPolynomial.X k * pderiv i (q r k j)) + q r i j := by
    simp [H, map_sum, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
      mul_ite, Finset.sum_add_distrib]
  have hterm (r : ℕ) (i j : Fin n) :
      pderiv i (H r j) - pderiv j (H r i) = ((r : ℝ) + 2) • q r i j := by
    rw [hd, hd, add_sub_add_comm, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, qc]
    have he := (homogeneousComponent_isHomogeneous (n := r) (φ := W i j)).sum_X_mul_pderiv
    change ∑ k, MvPolynomial.X k * pderiv k (q r i j) = r • q r i j at he
    rw [he, qa r j i, sub_neg_eq_add, add_smul, Nat.cast_smul_eq_nsmul, two_smul]
  refine ⟨fun j => ∑ r ∈ Finset.range (d+1), ((r : ℝ) + 2)⁻¹ • H r j, ?_⟩
  intro i j
  simp only [map_sum, Derivation.map_smul, ← Finset.sum_sub_distrib, ← smul_sub, hterm, smul_smul]
  have hinv (r : ℕ) : ((r : ℝ) + 2)⁻¹ * ((r : ℝ) + 2) = 1 :=
    inv_mul_cancel₀ (by positivity)
  simp only [hinv, one_smul, q]
  have hi : (W i j).totalDegree ≤ d := le_trans
    (Finset.single_le_sum (f := fun k => (W i k).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun l => ∑ k, (W l k).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi))]
  · exact sum_homogeneousComponent (W i j)
  · intro k _ hk
    exact homogeneousComponent_eq_zero k (W i j) (by simpa using hk)

theorem exists_polynomial_representative
    (hw : ∀ i j, IsPolynomial (ω pdDer f i j)) :
    ∃ F : Fin n → Poly n, ∀ i j,
      ω pdDer (fun k => ev (F k)) i j = ω pdDer f i j := by
  choose W hW using hw
  have ha (i j) : W i j = -W j i := by
    apply ev_injective
    rw [map_neg, hW, hW, smooth_ω_antisymm]
  have hc (i j k) : MvPolynomial.pderiv i (W k j) - MvPolynomial.pderiv j (W k i) =
      MvPolynomial.pderiv k (W i j) := by
    apply ev_injective
    simp only [map_sub, ev_pderiv, hW]
    have h := smooth_ω_cyclic f i j k
    rw [smooth_ω_antisymm f j k, map_neg] at h
    rw [add_right_comm, ← sub_eq_add_neg, sub_eq_zero] at h
    exact sub_eq_iff_eq_add.mpr h.symm
  obtain ⟨F,hF⟩ := curvature_primitive W ha hc
  refine ⟨F, fun i j => ?_⟩
  rw [ω, ← ev_pderiv, ← ev_pderiv, ← map_sub, hF, hW]

end

end MitterLean.SmoothModel
