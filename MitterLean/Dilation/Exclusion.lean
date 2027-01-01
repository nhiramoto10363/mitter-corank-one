module

public import MitterLean.Dilation.Brackets
public import MitterLean.Dilation.VisibleBlock
public import MitterLean.Support.Multipliers

@[expose] public section

/-!
# The last column cannot vary solely in the last coordinate

Choose a single nonzero slope, divide the corresponding tail operator
by it and use the zero of its coefficient as the hyperplane. No rotation
of the complementary visible subspace is required.
-/

namespace MitterLean.CorankOnePolynomial

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra OperatorSystem

noncomputable section

variable {n k : ℕ} {s : OperatorSystem n} {i y : Fin n}

/-- Normalize one nonzero slope to give the coefficient z = x_y + b. -/
theorem normalized_dilation {a c : ℝ} (hc : c ≠ 0)
    (hω : ω s.drift i y = C a + C c * X y)
    (hP : tailOperator s.drift s.eta i y ∈ s.algebra) :
    ∃ b : ℝ, ∃ p : Poly n, Dilation.field s y b p ∈ s.algebra := by
  let p := (2⁻¹ : ℝ) • (pderiv y (ω s.drift i y) + pderiv i s.eta)
  have hz : c⁻¹ • ω s.drift i y = Dilation.z y (c⁻¹ * a) := by
    rw [hω, smul_eq_C_mul, mul_add, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc,
      map_one, one_mul, add_comm]
    rfl
  refine ⟨c⁻¹ * a, c⁻¹ • p, ?_⟩
  have h := s.algebra.smul_mem c⁻¹ hP
  change c⁻¹ • (M (ω s.drift i y) * D s.drift y + M p) ∈ s.algebra at h
  rw [smul_add, ← smul_mul_assoc, ← M_smul, ← M_smul, hz] at h
  exact h

/-- The bracket with a visible derivative is a multiplier. -/
theorem dilation_residual {b : ℝ} {p : Poly n} (hP : Dilation.field s y b p ∈ s.algebra)
    (hs : s.Normalized) (hi : i.val < n-1) (hiy : i ≠ y) :
    M (pderiv i p - Dilation.z y b * ω s.drift i y) ∈ s.algebra := by
  have h := s.algebra.lie_mem (D_mem hs hi) hP
  have hcomm : ⁅D s.drift i, M (Dilation.z y b)⁆ = 0 := by
    rw [lie_D_M, Dilation.z_deriv_of_ne hiy, M_zero]
  have hmul : ⁅D s.drift i, M (Dilation.z y b) * D s.drift y⁆ =
      M (Dilation.z y b) * ⁅D s.drift i, D s.drift y⁆ := by
    rw [Ring.lie_def, sub_eq_zero] at hcomm
    rw [Ring.lie_def, Ring.lie_def, mul_sub, ← mul_assoc, hcomm, mul_assoc, mul_assoc]
  rw [Dilation.field, lie_add, hmul, lie_D_D, lie_D_M, ← M_mul,
    ω_antisymm s.drift y i, mul_neg, add_comm, ← M_add, ← sub_eq_add_neg] at h
  exact h

/-- The visible derivative of p_yy is twice the corresponding tail slope. -/
theorem dilation_slope (hn : 3 ≤ n) (he : s.Eligible) (hs : s.Normalized)
    (hk : k ≤ n - 2) (hp : s.Canonical k 0) (hr : s.quadraticRank = k)
    (hy : y.val = n-1) {b : ℝ} {p : Poly n} (hP : Dilation.field s y b p ∈ s.algebra)
    (hi : i ≠ y) {a c : ℝ} (hω : ω s.drift i y = C a + C c * X y) :
    pderiv i (pderiv y (pderiv y p)) = C (2 * c) := by
  have hm := dilation_residual hP hs (by omega : i.val < n-1) hi
  have hz := multiplier_hessian_off_support hn he hk hp hr hm y y (Or.inl (by omega))
  rw [map_sub, map_sub, sub_eq_zero, pderiv_comm y i, pderiv_comm y i, hω] at hz
  rw [hz]
  simp only [pderiv_mul, map_add, pderiv_C, pderiv_X_self, Dilation.z_deriv,
    map_zero, (show pderiv y (1 : Poly n) = 0 by simp), map_mul, map_ofNat]
  ring

/-- Branch B of the polynomial proof, including one visible complement
coordinate. -/
theorem exclude_pure_tail_slope {G : Matrix (Fin (n-1-k)) (Fin (n-1-k)) ℝ}
    {d : Fin (n-1-k) → ℝ} (hn : 3 ≤ n) (he : s.Eligible) (hs : s.Normalized)
    (hk : 1 ≤ k) (hkn : k ≤ n-2) (hp : s.Canonical k 0) (hr : s.quadraticRank = k)
    (hc : supportedCurvatureConstant s k) (hv : visibleComplementForm s k)
    (ht : tailComplementForm s k G d) (_hsym : G.IsSymm) (hG : G = 0) (hd : d ≠ 0) :
    False := by
  subst G
  have hv' := visibleConstant_of_zero_matrix n s k d hn he hs hk hkn hp hr hc hv ht hd
  obtain ⟨hn', htail⟩ := ht
  let y : Fin n := ⟨n-1, by omega⟩
  let e := visibleComplementIndex n k
  have hform (j : Fin (n-1-k)) : ∃ a, ω s.drift (e j) y = C a + C (d j) * X y := by
    obtain ⟨a, ha⟩ := htail j
    exact ⟨a, by simpa [e, y] using ha⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hd
  change d j ≠ 0 at hj
  obtain ⟨a, ha⟩ := hform j
  obtain ⟨b, p, hP⟩ := normalized_dilation hj ha (tailOperator_mem hn' hs hc hv' j)
  have hy : y.val = n - 1 := rfl
  have hder (t : Fin n) (ht : t ≠ y) : ∃ r : ℝ, pderiv t (pderiv y (pderiv y p)) = C r := by
    rcases index_cases k t with h | ⟨l, rfl⟩ | h
    · obtain ⟨a', ha'⟩ := hc t y (Or.inl h)
      exact ⟨2*0, dilation_slope hn he hs hkn hp hr hy hP ht (a := a') (by simp [ha'])⟩
    · obtain ⟨a', ha'⟩ := hform l
      exact ⟨_, dilation_slope hn he hs hkn hp hr hy hP ht ha'⟩
    · exact (ht (Fin.ext h)).elim
  let r := fun t => (pderiv t (pderiv y (pderiv y p))).coeff 0
  have hcoeff (t : Fin n) (ht : t ≠ y) : pderiv t (pderiv y (pderiv y p)) = C (r t) := by
    obtain ⟨c, hh⟩ := hder t ht
    simp [r, hh]
  apply Dilation.not_finite hP r hcoeff _ he.1
  have hjy : e j ≠ y := by
    have hval : (e j).val = k + j.val := rfl
    have := j.isLt
    omega
  refine ⟨e j, hjy, ?_⟩
  have h := dilation_slope hn he hs hkn hp hr hy hP hjy ha
  simp [r, h, hj]

end

end MitterLean.CorankOnePolynomial
