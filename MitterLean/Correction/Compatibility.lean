module

public import MitterLean.Correction.Residual

@[expose] public section

/-!
# Symmetry and contraction on the visible complement

When the residual matrix is zero, fourth derivatives of the potential
supply the compatibility identities. A positive sum of squares forces all
visible curvature slopes to vanish.
-/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra
open scoped BigOperators

noncomputable section

variable {n k : ℕ} {s : OperatorSystem n}
  {G : Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ}
  {d : Fin (n - 1 - k) → ℝ}

/-- In the zero-Φ branch all visible coefficients of the corrected tail
bracket are constant, including the supported ones. -/
theorem phi_zero_residual_constant {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (hc : supportedCurvatureConstant s k)
    (ht : tailComplementForm s k G d)
    (hg : ∀ l : Fin n, l.val < k → pderiv l g = 0)
    (hF : ∀ l : Fin n, l.val < n - 1 →
      let F := pderiv l g - ω s.drift l y
      F.totalDegree ≤ 1 ∧ pderiv y F = 0)
    (hphi : residualMatrix s k y g = 0) {i : Fin n} (hi : i.val < n - 1) :
    ∃ c : ℝ, pderiv i g - ω s.drift i y = C c := by
  by_cases his : i.val < k
  · obtain ⟨c, hci⟩ := hc i y (Or.inl his)
    exact ⟨-c, by rw [hg i his, hci, zero_sub, map_neg]⟩
  · apply eq_C_of_pderiv_eq_zero
    intro j
    by_cases hjy : j = y
    · simpa only [hjy] using (hF i hi).2
    · by_cases hjs : j.val < k
      · obtain ⟨hn, ht⟩ := ht
        let a : Fin (n - 1 - k) := ⟨i.val - k, by omega⟩
        have ha : visibleComplementIndex n k a = i := Fin.ext (by
          change k + (i.val - k) = i.val
          omega)
        obtain ⟨c, h⟩ := ht a
        have hy' : (⟨n - 1, by omega⟩ : Fin n) = y := Fin.ext hy.symm
        rw [ha, hy'] at h
        have hne (b : Fin (n - 1 - k)) : visibleComplementIndex n k b ≠ j := by
          intro hb
          have hv := congrArg Fin.val hb
          change k + b.val = j.val at hv
          omega
        rw [map_sub, pderiv_comm j i, hg j hjs, map_zero, h]
        simp [pderiv_X, hne, show y ≠ j from Ne.symm hjy]
      · have hjv : j.val < n - 1 := by
          have := j.isLt
          by_contra! h
          exact hjy (Fin.ext (by omega))
        let a : Fin (n - 1 - k) := ⟨i.val - k, by omega⟩
        let b : Fin (n - 1 - k) := ⟨j.val - k, by omega⟩
        have ha : visibleComplementIndex n k a = i := Fin.ext (by
          change k + (i.val - k) = i.val
          omega)
        have hb : visibleComplementIndex n k b = j := Fin.ext (by
          change k + (j.val - k) = j.val
          omega)
        have hz := congrArg (fun A : Matrix _ _ ℝ => A a b) hphi
        change (pderiv (visibleComplementIndex n k b)
          (pderiv (visibleComplementIndex n k a) g -
            ω s.drift (visibleComplementIndex n k a) y)).coeff 0 = 0 at hz
        rw [ha, hb] at hz
        rw [pderiv_eq_C_of_affine (hF i hi).1 j, hz, map_zero]

/-- The two tail blocks of the corrected curvature slopes when `Φ = 0`. -/
theorem phi_zero_tail_slopes {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (hc : supportedCurvatureConstant s k)
    (ht : tailComplementForm s k G d)
    (hg : ∀ l : Fin n, l.val < k → pderiv l g = 0)
    (hF : ∀ l : Fin n, l.val < n - 1 →
      let F := pderiv l g - ω s.drift l y
      F.totalDegree ≤ 1 ∧ pderiv y F = 0)
    (hphi : residualMatrix s k y g = 0) (i l : Fin n) (hi : i ≠ y) :
    pderiv l (ω s.drift y i + pderiv i g) = 0 ∧
      pderiv l (ω s.drift i y) = pderiv l (pderiv i g) := by
  have hiv : i.val < n - 1 := by
    have := i.isLt
    by_contra! h
    exact hi (Fin.ext (by omega))
  obtain ⟨c, h⟩ := phi_zero_residual_constant hy hc ht hg hF hphi hiv
  have hr : pderiv l (pderiv i g - ω s.drift i y) = 0 := by rw [h, pderiv_C]
  rw [map_sub, sub_eq_zero] at hr
  refine ⟨?_, hr.symm⟩
  rw [ω_antisymm s.drift y i, map_add, map_neg, hr, neg_add_cancel]

/-- For a visible inner Hessian pair, the only additional terms in the
zero-Φ branch are products of visible curvature slopes. -/
theorem phi_zero_quartic_visible_fourth {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (hc : supportedCurvatureConstant s k)
    (ht : tailComplementForm s k G d)
    (hg : ∀ l : Fin n, l.val < k → pderiv l g = 0)
    (hF : ∀ l : Fin n, l.val < n - 1 →
      let F := pderiv l g - ω s.drift l y
      F.totalDegree ≤ 1 ∧ pderiv y F = 0)
    (hphi : residualMatrix s k y g = 0)
    (hcompat : HessianCompatibility s k y g)
    (i j u v : Fin n) (hi : i ≠ y) (hj : j ≠ y) (huv : k ≤ u.val ∨ k ≤ v.val) :
    let H := fun a b => (pderiv a (pderiv b g)).coeff 0
    let A := fun l a b => (pderiv l (ω s.drift a b)).coeff 0
    pderiv u (pderiv v (pderiv i (pderiv j (homogeneousComponent 4 s.eta)))) =
      C (2 * ((∑ a ∈ Finset.univ.erase y, (A v j a * A u i a + A u j a * A v i a)) +
        H v j * H u i + H u j * H v i + H i j * H u v)) := by
  classical
  dsimp only
  rw [quartic_fourth_derivative_slopes hcompat i j u v huv]
  dsimp only
  simp only [hi, hj, ite_false, map_zero, add_zero]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y)]
  rw [(phi_zero_tail_slopes hy hc ht hg hF hphi j v hj).2,
    (phi_zero_tail_slopes hy hc ht hg hF hphi j u hj).2,
    (phi_zero_tail_slopes hy hc ht hg hF hphi i v hi).2,
    (phi_zero_tail_slopes hy hc ht hg hF hphi i u hi).2,
    (phi_zero_tail_slopes hy hc ht hg hF hphi j i hj).2]
  ring_nf

/-- The visible compatibility identity before contracting any indices. -/
theorem phi_zero_visible_tensor_compatibility {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (hc : supportedCurvatureConstant s k)
    (ht : tailComplementForm s k G d)
    (hg : ∀ l : Fin n, l.val < k → pderiv l g = 0)
    (hF : ∀ l : Fin n, l.val < n - 1 →
      let F := pderiv l g - ω s.drift l y
      F.totalDegree ≤ 1 ∧ pderiv y F = 0)
    (hphi : residualMatrix s k y g = 0)
    (hcompat : HessianCompatibility s k y g)
    (i j u v : Fin n) (hi : i ≠ y) (hj : j ≠ y) (hv : v ≠ y) :
    let A := fun l a b => (pderiv l (ω s.drift a b)).coeff 0
    (∑ a ∈ Finset.univ.erase y, (A v j a * A u i a + A u j a * A v i a)) =
      ∑ a ∈ Finset.univ.erase y, (A i j a * A u v a + A u j a * A i v a) := by
  classical
  dsimp only
  have hzero (l a b : Fin n) (hl : l.val < k) : pderiv l (ω s.drift a b) = 0 := by
    obtain ⟨c, hc₁⟩ := hc b l (Or.inr hl)
    obtain ⟨e, hc₂⟩ := hc l a (Or.inl hl)
    simpa [hc₁, hc₂, pderiv_C] using ω_cyclic s.drift l a b
  by_cases hu : k ≤ u.val
  · have h₁ := phi_zero_quartic_visible_fourth hy hc ht hg hF hphi hcompat
      i j u v hi hj (Or.inl hu)
    have h₂ := phi_zero_quartic_visible_fourth hy hc ht hg hF hphi hcompat
      v j u i hv hj (Or.inl hu)
    dsimp only at h₁ h₂
    rw [pderiv_comm v i, h₂] at h₁
    have he := C_injective (Fin n) ℝ h₁
    rw [pderiv_comm i v g] at he
    linarith
  · simp [hzero u _ _ (Nat.lt_of_not_ge hu)]

/-- Commuting the fourth derivatives cancels the correction Hessian and
gives the sectional compatibility identity for the visible slopes. -/
theorem phi_zero_visible_compatibility {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (hc : supportedCurvatureConstant s k)
    (ht : tailComplementForm s k G d)
    (hg : ∀ l : Fin n, l.val < k → pderiv l g = 0)
    (hF : ∀ l : Fin n, l.val < n - 1 →
      let F := pderiv l g - ω s.drift l y
      F.totalDegree ≤ 1 ∧ pderiv y F = 0)
    (hphi : residualMatrix s k y g = 0)
    (hcompat : HessianCompatibility s k y g)
    (i j : Fin n) (hi : i ≠ y) (hj : j ≠ y) :
    let A := fun l a b => (pderiv l (ω s.drift a b)).coeff 0
    ∑ a ∈ Finset.univ.erase y,
      (A j i a ^ 2 + A i j a ^ 2 -
        A j j a * A i i a - A i j a * A j i a) = 0 := by
  classical
  have h₁ := phi_zero_visible_tensor_compatibility hy hc ht hg hF hphi hcompat
    i i j j hi hi hj
  have h₂ := phi_zero_visible_tensor_compatibility hy hc ht hg hF hphi hcompat
    j j i i hj hj hi
  dsimp only at h₁ h₂ ⊢
  simp only [pow_two, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_comm] at h₁ h₂ ⊢
  linarith

/-- Polarization in one visible direction of the sectional compatibility. -/
theorem phi_zero_visible_polarized {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (hc : supportedCurvatureConstant s k)
    (ht : tailComplementForm s k G d)
    (hg : ∀ l : Fin n, l.val < k → pderiv l g = 0)
    (hF : ∀ l : Fin n, l.val < n - 1 →
      let F := pderiv l g - ω s.drift l y
      F.totalDegree ≤ 1 ∧ pderiv y F = 0)
    (hphi : residualMatrix s k y g = 0)
    (hcompat : HessianCompatibility s k y g)
    (i j v : Fin n) (hi : i ≠ y) (hj : j ≠ y) (hv : v ≠ y) :
    let A := fun l a b => (pderiv l (ω s.drift a b)).coeff 0
    ∑ a ∈ Finset.univ.erase y,
      (2 * (A v i a * A j i a + A i v a * A i j a) -
        (A v j a + A j v a) * A i i a -
        (A v i a * A i j a + A j i a * A i v a)) = 0 := by
  classical
  let S := Finset.univ.erase y
  let A := fun l a b => (pderiv l (ω s.drift a b)).coeff 0
  have h₁ := phi_zero_visible_tensor_compatibility hy hc ht hg hF hphi hcompat
    i i j v hi hi hv
  have h₂ := phi_zero_visible_tensor_compatibility hy hc ht hg hF hphi hcompat
    v j i i hv hj hi
  change (∑ a ∈ S, (A v i a * A j i a + A j i a * A v i a)) =
    ∑ a ∈ S, (A i i a * A j v a + A j i a * A i v a) at h₁
  change (∑ a ∈ S, (A i j a * A i v a + A i j a * A i v a)) =
    ∑ a ∈ S, (A v j a * A i i a + A i j a * A v i a) at h₂
  change ∑ a ∈ S, _ = 0
  calc
    _ = ((∑ a ∈ S, (A v i a * A j i a + A j i a * A v i a)) -
          ∑ a ∈ S, (A i i a * A j v a + A j i a * A i v a)) +
        ((∑ a ∈ S, (A i j a * A i v a + A i j a * A i v a)) -
          ∑ a ∈ S, (A v j a * A i i a + A i j a * A v i a)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = 0 := by rw [h₁, h₂, sub_self, sub_self, add_zero]

/-- Evaluate the polarized identity twice in the same visible direction. -/
theorem phi_zero_visible_contraction {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (hc : supportedCurvatureConstant s k)
    (ht : tailComplementForm s k G d)
    (hg : ∀ l : Fin n, l.val < k → pderiv l g = 0)
    (hF : ∀ l : Fin n, l.val < n - 1 →
      let F := pderiv l g - ω s.drift l y
      F.totalDegree ≤ 1 ∧ pderiv y F = 0)
    (hphi : residualMatrix s k y g = 0)
    (hcompat : HessianCompatibility s k y g)
    (b : Fin n → ℝ) (i : Fin n) (hi : i ≠ y) :
    let S := Finset.univ.erase y
    let A := fun l a c => (pderiv l (ω s.drift a c)).coeff 0
    let B := fun a => ∑ j ∈ S, b j * A j i a
    let D := fun a => ∑ j ∈ S, b j * A i j a
    let E := fun a => ∑ v ∈ S, ∑ j ∈ S, b v * b j * A v j a
    ∑ a ∈ S, (B a ^ 2 + D a ^ 2 - E a * A i i a - B a * D a) = 0 := by
  classical
  dsimp only
  let S := Finset.univ.erase y
  let A := fun l a c => (pderiv l (ω s.drift a c)).coeff 0
  let B := fun a => ∑ j ∈ S, b j * A j i a
  let D := fun a => ∑ j ∈ S, b j * A i j a
  let E := fun a => ∑ v ∈ S, ∑ j ∈ S, b v * b j * A v j a
  let P := fun v j a =>
    2 * (A v i a * A j i a + A i v a * A i j a) -
      (A v j a + A j v a) * A i i a -
      (A v i a * A i j a + A j i a * A i v a)
  have hP (v j : Fin n) (hv : v ∈ S) (hj : j ∈ S) : ∑ a ∈ S, P v j a = 0 :=
    phi_zero_visible_polarized hy hc ht hg hF hphi hcompat i j v hi
      (Finset.ne_of_mem_erase hj) (Finset.ne_of_mem_erase hv)
  have hsum : (∑ a ∈ S, ∑ v ∈ S, ∑ j ∈ S, b v * b j * P v j a) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro v hv
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    rw [← Finset.mul_sum, hP v j hv hj, mul_zero]
  have hpoint (a : Fin n) : (∑ v ∈ S, ∑ j ∈ S, b v * b j * P v j a) =
      2 * (B a ^ 2 + D a ^ 2 - E a * A i i a - B a * D a) := by
    have hswap : (∑ v ∈ S, ∑ j ∈ S, b v * b j * A j v a) = E a := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by ring
    have hcross : D a * B a = B a * D a := mul_comm _ _
    calc
      _ = 2 * (B a * B a + D a * D a) -
          (E a + ∑ v ∈ S, ∑ j ∈ S, b v * b j * A j v a) * A i i a -
          (B a * D a + D a * B a) := by
        simp only [B, D, E, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by
          dsimp [P]
          ring
      _ = _ := by
        rw [hswap, hcross]
        ring
  simp only [hpoint, ← Finset.mul_sum] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)

/-- The zero-Φ compatibility forces the visible curvature slopes to vanish. -/
theorem phi_zero_visible_slopes_zero {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (hc : supportedCurvatureConstant s k)
    (ht : tailComplementForm s k G d)
    (hg : ∀ l : Fin n, l.val < k → pderiv l g = 0)
    (hF : ∀ l : Fin n, l.val < n - 1 →
      let F := pderiv l g - ω s.drift l y
      F.totalDegree ≤ 1 ∧ pderiv y F = 0)
    (hphi : residualMatrix s k y g = 0)
    (hcompat : HessianCompatibility s k y g)
    (l i a : Fin n) (hl : l ≠ y) (hi : i ≠ y) (ha : a ≠ y) :
    (pderiv l (ω s.drift i a)).coeff 0 = 0 := by
  classical
  let S := Finset.univ.erase y
  let A := fun l i a => (pderiv l (ω s.drift i a)).coeff 0
  let b := fun a => ∑ i ∈ S, A i i a
  let B := fun i a => ∑ j ∈ S, b j * A j i a
  let D := fun i a => ∑ j ∈ S, b j * A i j a
  let E := fun a => ∑ v ∈ S, ∑ j ∈ S, b v * b j * A v j a
  have hskew (l i a : Fin n) : A l i a = -A l a i := by
    simp only [A]
    rw [ω_antisymm s.drift i a, map_neg, AddMonoidAlgebra.coeff_neg]
    rfl
  have hE : (∑ a ∈ S, E a * b a) = 0 := by
    simp only [E, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro v _
    let f := fun a j => b v * b j * A v j a * b a
    have hswap : (∑ a ∈ S, ∑ j ∈ S, f a j) =
        -(∑ a ∈ S, ∑ j ∈ S, f a j) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        dsimp [f]
        rw [hskew v j a]
        ring
    change (∑ a ∈ S, ∑ j ∈ S, f a j) = 0
    linarith
  have hsum : (∑ i ∈ S, ∑ a ∈ S,
      (B i a ^ 2 + D i a ^ 2 - B i a * D i a)) = 0 := by
    have h := Finset.sum_eq_zero (s := S) (f := fun i => ∑ a ∈ S,
      (B i a ^ 2 + D i a ^ 2 - E a * A i i a - B i a * D i a))
      (fun i hi => phi_zero_visible_contraction hy hc ht hg hF hphi hcompat
        b i (Finset.ne_of_mem_erase hi))
    have hterm :
        (∑ i ∈ S, ∑ a ∈ S, E a * A i i a) = ∑ a ∈ S, E a * b a := by
      rw [Finset.sum_comm]
      simp only [b, Finset.mul_sum]
    simp only [Finset.sum_sub_distrib] at h ⊢
    linarith [hterm, hE]
  have hD (i a : Fin n) (hi : i ∈ S) (ha : a ∈ S) : D i a = 0 := by
    have hn (i a : Fin n) : 0 ≤ B i a ^ 2 + D i a ^ 2 - B i a * D i a := by
      nlinarith [sq_nonneg (B i a - D i a), sq_nonneg (B i a), sq_nonneg (D i a)]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun a _ => hn i a))).mp hsum i hi
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hn i a)).mp hz a ha
    nlinarith [sq_nonneg (B i a - D i a), sq_nonneg (B i a), sq_nonneg (D i a)]
  have hb : ∀ a ∈ S, b a = 0 := by
    have h : (∑ i ∈ S, D i i) = -(∑ a ∈ S, b a ^ 2) := by
      simp only [D]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum, pow_two, ← mul_neg]
      congr 1
      simp only [b, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hskew i a i
    rw [Finset.sum_eq_zero (fun i hi => hD i i hi hi)] at h
    have hnorm : (∑ a ∈ S, b a ^ 2) = 0 := neg_eq_zero.mp h.symm
    intro a ha
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (b a))).mp hnorm a ha
    nlinarith [sq_nonneg (b a)]
  have hsec := Finset.sum_eq_zero (s := S) (f := fun i => ∑ a ∈ S,
    (A i l a ^ 2 + A l i a ^ 2 - A i i a * A l l a - A l i a * A i l a))
    (fun i hi => phi_zero_visible_compatibility hy hc ht hg hF hphi hcompat
      l i hl (Finset.ne_of_mem_erase hi))
  have htrace : (∑ i ∈ S, ∑ a ∈ S, A i i a * A l l a) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    exact Finset.sum_eq_zero fun a ha => by
      change b a * _ = 0
      rw [hb a ha, zero_mul]
  simp only [Finset.sum_sub_distrib] at hsec
  have hz : (∑ i ∈ S, ∑ a ∈ S,
      (A i l a ^ 2 + A l i a ^ 2 - A l i a * A i l a)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    linarith
  have hn (i a : Fin n) : 0 ≤ A i l a ^ 2 + A l i a ^ 2 - A l i a * A i l a := by
    nlinarith [sq_nonneg (A i l a - A l i a), sq_nonneg (A i l a), sq_nonneg (A l i a)]
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun a _ => hn i a))).mp hz i (by simpa [S] using hi)
  have hh' := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hn i a)).mp hh a
    (by simpa [S] using ha)
  change A l i a = 0
  nlinarith [sq_nonneg (A i l a - A l i a), sq_nonneg (A i l a), sq_nonneg (A l i a)]

end
end MitterLean.CorankOnePolynomial.OperatorSystem
