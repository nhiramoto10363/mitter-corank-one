module

public import MitterLean.Correction.Quartic
public import MitterLean.Weighted.Growth
public import MitterLean.Operators.PolynomialGauge
public import MitterLean.Weighted.Transport

@[expose] public section

/-! # A polynomial representative with the prescribed curvature -/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra
local notation "ω" => PolyWeyl.WeylAlgebra.ω
open scoped BigOperators

noncomputable section

variable {n k : ℕ} {s : OperatorSystem n}
  {G : Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ}
  {d : Fin (n - 1 - k) → ℝ}

/-- The reference drift has quadratic part only in the tail. Its linear
part realizes the constant curvature of the original drift. -/
def representativeDrift (s : OperatorSystem n) (y : Fin n) (g : Poly n)
    (j : Fin n) : Poly n :=
  (if j = y then homogeneousComponent 2 g else 0) +
    ∑ i, C ((ω s.drift i j).coeff 0 / 2) * X i

theorem phi_zero_gauge {y : Fin n} (hy : y.val = n - 1)
    {g : Poly n} (hc : supportedCurvatureConstant s k)
    (ht : tailComplementForm s k G d)
    (hg : ∀ l : Fin n, l.val < k → pderiv l g = 0)
    (hF : ∀ l : Fin n, l.val < n - 1 →
      let F := pderiv l g - ω s.drift l y
      F.totalDegree ≤ 1 ∧ pderiv y F = 0)
    (hphi : residualMatrix s k y g = 0)
    (hcompat : HessianCompatibility s k y g) (hky : k ≤ y.val)
    (hd : g.totalDegree ≤ 2) :
    ∃ u : Poly n, ∀ i, pderiv i u = s.drift i - representativeDrift s y g i := by
  classical
  let q := homogeneousComponent 2 g
  let f : Fin n → Poly n := fun j => if j = y then q else 0
  have hq (l i : Fin n) : pderiv l (pderiv i q) = pderiv l (pderiv i g) := by
    rw [quadratic_hessian]
    exact (pderiv_eq_C_of_affine
      ((totalDegree_pderiv_le_pred i g).trans (Nat.pred_le_pred hd)) l).symm
  have htail (i l : Fin n) (hi : i ≠ y) :
      pderiv l (ω s.drift i y) = pderiv l (pderiv i q) :=
    (phi_zero_tail_slopes hy hc ht hg hF hphi i l hi).2.trans (hq l i).symm
  have hv (i j l : Fin n) (hi : i ≠ y) (hj : j ≠ y) :
      pderiv l (ω s.drift i j) = 0 := by
    by_cases hl : l = y
    · subst l
      have h := ω_cyclic s.drift y i j
      rw [ω_antisymm s.drift y i, map_neg, htail j i hj, htail i j hi,
        pderiv_comm j i q] at h
      linear_combination h
    · obtain ⟨c, hd, _⟩ := hcompat l i y y (Or.inl hky)
      have hz : pderiv l (ω s.drift i j) = C (c j) := by
        simpa [hi] using hd j
      have hcoeff := phi_zero_visible_slopes_zero hy hc ht hg hF hphi hcompat l i j hl hi hj
      rw [hz] at hcoeff
      simp at hcoeff
      simp [hz, hcoeff]
  have hfy (i : Fin n) (hi : i ≠ y) : ω f i y = pderiv i q := by
    simp [WeylAlgebra.ω, f, hi]
  have hcurv (i j l : Fin n) : pderiv l (ω s.drift i j - ω f i j) = 0 := by
    by_cases hi : i = y
    · subst i
      by_cases hj : j = y
      · subst j
        simp [WeylAlgebra.ω]
      · rw [ω_antisymm s.drift y j, ω_antisymm f y j, map_sub, map_neg, map_neg,
          hfy j hj, htail j l hj, sub_self]
    · by_cases hj : j = y
      · subst j
        rw [map_sub, hfy i hi, htail i l hi, sub_self]
      · have hzero : ω f i j = 0 := by simp [WeylAlgebra.ω, f, hi, hj]
        rw [hzero, sub_zero, hv i j l hi hj]
  apply exists_polynomial_gauge_of_curvature_eq
  intro i j
  obtain ⟨c, h⟩ := eq_C_of_pderiv_eq_zero (hcurv i j)
  have hzero (a b : Fin n) : (pderiv a (f b)).coeff 0 = 0 := by
    by_cases hb : b = y
    · simp only [f, hb, ite_true, q]
      rw [← homogeneousComponent_pderiv a 2 (by decide)]
      simp [coeff_homogeneousComponent]
    · simp [f, hb]
  have hc' : (ω s.drift i j).coeff 0 = c := by
    have hh := congrArg (fun p : Poly n => p.coeff 0) h
    simpa [WeylAlgebra.ω, coeff_sub, hzero] using hh
  have hlin (a b : Fin n) :
      pderiv a (∑ l, C ((ω s.drift l b).coeff 0 / 2) * X l) =
        C ((ω s.drift a b).coeff 0 / 2) := by
    simp [pderiv_X, Pi.single_apply]
  have hskew : (ω s.drift j i).coeff 0 = -(ω s.drift i j).coeff 0 := by
    rw [ω_antisymm s.drift j i, coeff_neg]
  have hh : C ((ω s.drift i j).coeff 0 / 2) -
      C ((ω s.drift j i).coeff 0 / 2) = (C c : Poly n) := by
    rw [hskew, hc', ← map_sub]
    congr 1
    ring
  have h' := sub_eq_iff_eq_add.mp h
  unfold representativeDrift
  change ω s.drift i j = ω (fun b => f b + ∑ a, C ((ω s.drift a b).coeff 0 / 2) * X a) i j
  rw [h']
  change C c + ω f i j =
    pderiv i (f j + ∑ a, C ((ω s.drift a j).coeff 0 / 2) * X a) -
      pderiv j (f i + ∑ a, C ((ω s.drift a i).coeff 0 / 2) * X a)
  simp only [map_add, hlin]
  change C c + ω f i j = (pderiv i (f j) + C ((ω s.drift i j).coeff 0 / 2)) -
    (pderiv j (f i) + C ((ω s.drift j i).coeff 0 / 2))
  change C c + (pderiv i (f j) - pderiv j (f i)) = _
  linear_combination -hh

/-- The gauge gives a Lie equivalence suitable for the weighted symbol transport. -/
def representativeEquiv (u : Poly n) : WeylAlgebra (Fin n) ℝ ≃ₗ⁅ℝ⁆ WeylAlgebra (Fin n) ℝ where
  __ := polynomialGaugeLie u
  invFun := polynomialGauge (-u)
  left_inv := polynomialGauge_neg_apply u
  right_inv := fun P => by
    change polynomialGauge u (polynomialGauge (-u) P) = P
    simpa only [neg_neg] using polynomialGauge_neg_apply (-u) P

theorem phi_zero_gauge_generators {y : Fin n} {g u : Poly n}
    (hu : ∀ i, pderiv i u = s.drift i - representativeDrift s y g i) :
    representativeEquiv u s.generator =
        WeylAlgebra.L₀ (representativeDrift s y g) s.eta ∧
      (∀ i, representativeEquiv u (WeylAlgebra.D s.drift i) =
        WeylAlgebra.D (representativeDrift s y g) i) ∧
      representativeEquiv u (WeylAlgebra.D s.drift y + WeylAlgebra.M g) =
        WeylAlgebra.D (representativeDrift s y g) y + WeylAlgebra.M g := by
  have hf : (fun j => s.drift j - pderiv j u) = representativeDrift s y g := by
    funext j
    rw [hu, sub_sub_cancel]
  change polynomialGauge u s.generator = _ ∧
    (∀ i, polynomialGauge u (WeylAlgebra.D s.drift i) = _) ∧
    polynomialGauge u (WeylAlgebra.D s.drift y + WeylAlgebra.M g) = _
  simp [OperatorSystem.generator, polynomialGauge_L₀, polynomialGauge_D,
    polynomialGauge_M, hf]

private theorem normalSymbol_M (a : Poly n) :
    normalSymbol (WeylAlgebra.M a) = rename Sum.inl a := by
  simpa [delPow_zero] using normalSymbol_term (0 : Fin n →₀ ℕ) a

private theorem normalSymbol_mul_del (a : Poly n) (i : Fin n) (j : ℕ) :
    normalSymbol (WeylAlgebra.M a * WeylAlgebra.del i ^ j) =
      rename Sum.inl a * X (Sum.inr i) ^ j := by
  rw [← delPow_single, normalSymbol_term, ← X_pow_eq_monomial, map_pow, rename_X]

private theorem normalSymbol_del_pow (i : Fin n) (j : ℕ) :
    normalSymbol (WeylAlgebra.del (R := ℝ) i ^ j) = X (Sum.inr i) ^ j := by
  simpa [M_one] using normalSymbol_mul_del (1 : Poly n) i j

/-- The full PBW symbol of the corrected tail in the reference gauge. -/
theorem phi_zero_tail_normalSymbol (y : Fin n) (g : Poly n) :
    normalSymbol (WeylAlgebra.D (representativeDrift s y g) y + WeylAlgebra.M g) =
      X (Sum.inr y) + rename Sum.inl (g - representativeDrift s y g y) := by
  have hd : normalSymbol (WeylAlgebra.del (R := ℝ) y) = X (Sum.inr y) := by
    simpa only [pow_one] using normalSymbol_del_pow y 1
  let N := (normalSymbol (σ := Fin n) (R := ℝ)).toLinearMap
  change N (WeylAlgebra.del y - WeylAlgebra.M (representativeDrift s y g y) +
    WeylAlgebra.M g) = _
  rw [N.map_add, N.map_sub]
  change normalSymbol (WeylAlgebra.del y) - normalSymbol (WeylAlgebra.M _) +
    normalSymbol (WeylAlgebra.M g) = _
  rw [hd, normalSymbol_M, normalSymbol_M, map_sub]
  abel

local notation "w" => WeightedFlow.phaseWeight (n := n)

private theorem weight_rename_position (a : Poly n) :
    weightedTotalDegree w (rename Sum.inl a) = a.totalDegree := by
  classical
  unfold weightedTotalDegree totalDegree
  rw [support_rename_of_injective Sum.inl_injective, Finset.sup_image]
  apply Finset.sup_congr rfl
  intro α _
  simp [Finsupp.weight_apply, WeightedFlow.phaseWeight,
    Finsupp.sum, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]

theorem degree_sub_component {a : Poly n} {j : ℕ}
    (ha : a.totalDegree ≤ j) : (a - homogeneousComponent j a).totalDegree ≤ j - 1 := by
  apply Finset.sup_le
  intro α hα
  change α.degree ≤ j - 1
  have hm : α ∈ a.support := by
    by_contra hn
    have hz : a.coeff α = 0 := by simpa [mem_support_iff] using hn
    exact (mem_support_iff.mp hα) (by simp [coeff_homogeneousComponent, hz])
  have hd : α.degree ≤ j := (le_totalDegree hm).trans ha
  have hn : α.degree ≠ j := by
    intro he
    exact (mem_support_iff.mp hα) (by simp [coeff_homogeneousComponent, he])
  omega

/-- The quadratic correction cancels the weight-two positional term of the tail. -/
theorem phi_zero_tail_weighted (y : Fin n) {g : Poly n} (hg : g.totalDegree ≤ 2) :
    let Q := WeylAlgebra.D (representativeDrift s y g) y + WeylAlgebra.M g
    weightedOrder w Q ≤ 2 ∧ weightedSymbol w 2 Q = X (Sum.inr y) := by
  classical
  dsimp only
  let b := ∑ i : Fin n, C ((ω s.drift i y).coeff 0 / 2) * X i
  let a := g - homogeneousComponent 2 g - b
  have hb : b.totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simp)
  have ha : a.totalDegree ≤ 1 := by
    have hq : (g - homogeneousComponent 2 g).totalDegree ≤ 1 :=
      degree_sub_component hg
    simpa only [a, sub_eq_add_neg, totalDegree_neg] using
      (totalDegree_add (g - homogeneousComponent 2 g) (-b)).trans (max_le hq (by simpa using hb))
  have hnorm : normalSymbol (WeylAlgebra.D (representativeDrift s y g) y + WeylAlgebra.M g) =
      X (Sum.inr y) + rename Sum.inl a := by
    rw [phi_zero_tail_normalSymbol]
    simp [representativeDrift, a, b, sub_add_eq_sub_sub]
  have hx : (X (Sum.inr y) : WeylPhase (Fin n) ℝ).IsWeightedHomogeneous w 2 :=
    isWeightedHomogeneous_X (R := ℝ) w _
  have hdeg : weightedTotalDegree w (rename Sum.inl a) ≤ 1 :=
    (weight_rename_position a).trans_le ha
  constructor
  · rw [weightedOrder, hnorm]
    apply Finset.sup_le
    intro α hα
    obtain h | h := Finset.mem_union.mp (MvPolynomial.support_add hα)
    · exact (hx (mem_support_iff.mp h)).le
    · exact (Finset.le_sup h).trans (hdeg.trans (by decide))
  · change weightedHomogeneousComponent w 2 (normalSymbol _) = _
    rw [hnorm, map_add, weightedHomogeneousComponent_eq_self hx,
      weightedHomogeneousComponent_eq_zero _ _ (by omega), add_zero]

theorem position_weightLE {a : Poly n} {j : ℕ} (h : a.totalDegree ≤ j) :
    WeightLE w (j : ℤ) (rename Sum.inl a) :=
  weightLE_of_weightedTotalDegree_le ((weight_rename_position a).trans_le h)

theorem position_homogeneous {a : Poly n} {j : ℕ} (h : a.IsHomogeneous j) :
    (rename Sum.inl a).IsWeightedHomogeneous w j := by
  intro α hα
  have hm := mem_support_iff.mpr hα
  rw [support_rename_of_injective Sum.inl_injective] at hm
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hm
  have hd := h (mem_support_iff.mp hβ)
  rw [← hd]
  simp [Finsupp.weight_apply, WeightedFlow.phaseWeight,
    Finsupp.sum, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]

/-- Away from the tail the reference drift is linear, and hence the
weight-two symbol of each corrected derivative is its momentum. -/
theorem phi_zero_visible_weighted (y i : Fin n) (g : Poly n) (hi : i ≠ y) :
    let P := WeylAlgebra.D (representativeDrift s y g) i
    weightedOrder w P ≤ 2 ∧ weightedSymbol w 2 P = X (Sum.inr i) := by
  classical
  dsimp only
  let b := ∑ j : Fin n, C ((ω s.drift j i).coeff 0 / 2) * X j
  have hb : b.totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  have hn : normalSymbol (WeylAlgebra.D (representativeDrift s y g) i) =
      X (Sum.inr i) - rename Sum.inl b := by
    let N := (normalSymbol (σ := Fin n) (R := ℝ)).toLinearMap
    change N (WeylAlgebra.del i - WeylAlgebra.M _) = _
    rw [N.map_sub]
    change normalSymbol (WeylAlgebra.del i) - normalSymbol (WeylAlgebra.M _) = _
    rw [normalSymbol_M]
    have hd : normalSymbol (WeylAlgebra.del (R := ℝ) i) = X (Sum.inr i) := by
      simpa only [pow_one] using normalSymbol_del_pow i 1
    rw [hd]
    simp [representativeDrift, hi, b]
  have hw : WeightLE w 1 (rename Sum.inl b) := position_weightLE hb
  have hx : (X (Sum.inr i) : WeylPhase (Fin n) ℝ).IsWeightedHomogeneous w 2 :=
    isWeightedHomogeneous_X (R := ℝ) w _
  constructor
  · rw [weightedOrder, hn]
    have hxw : WeightLE w 2 (X (Sum.inr i) : WeylPhase (Fin n) ℝ) := weightLE_X _
    exact (hxw.sub (hw.mono (by decide))).weightedTotalDegree_le
  · change weightedHomogeneousComponent w 2 (normalSymbol _) = _
    rw [hn, map_sub, weightedHomogeneousComponent_eq_self hx,
      hw.component_eq_zero (by decide), sub_zero]

end

end MitterLean.CorankOnePolynomial.OperatorSystem
