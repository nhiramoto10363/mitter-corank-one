module

public import MitterLean.Weighted.Remainders

@[expose] public section

/-! # Hamiltonian action of the leading symbol and the eigenvector sequence -/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra
local notation "ω" => PolyWeyl.WeylAlgebra.ω
open scoped BigOperators

noncomputable section

variable {n k : ℕ} {s : OperatorSystem n}
  {G : Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ}
  {d : Fin (n - 1 - k) → ℝ}

local notation "w" => WeightedFlow.phaseWeight (n := n)

private theorem pderiv_position_rename (i : Fin n) (q : Poly n) :
    pderiv (Sum.inr i) (rename Sum.inl q : WeylPhase (Fin n) ℝ) = 0 := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a j ha =>
    simp [ha, Derivation.leibniz, pderiv_X_of_ne (show Sum.inl j ≠ Sum.inr i by simp)]

set_option maxHeartbeats 800000 in
private theorem ham_ell (y : Fin n) (q : Poly n) (p : WeylPhase (Fin n) ℝ) :
    WeightedFlow.ham (WeightedFlow.ell y (rename Sum.inl q)) p =
      (∑ i : Fin n, X (Sum.inr i) * pderiv (Sum.inl i) p) -
      (rename Sum.inl q * pderiv (Sum.inl y) p - X (Sum.inr y) * rightFirstOrder q p) := by
  classical
  let K : WeylPhase (Fin n) ℝ := ∑ i : Fin n, C (1 / 2 : ℝ) * X (Sum.inr i)^2
  have hKx (i : Fin n) : pderiv (Sum.inl i) K = 0 := by
    have hx (j : Fin n) : pderiv (Sum.inl i) (X (Sum.inr j) : WeylPhase (Fin n) ℝ) = 0 :=
      pderiv_X_of_ne (by simp)
    simp [K, pow_two, hx]
  have hKξ (i : Fin n) : pderiv (Sum.inr i) K = X (Sum.inr i) := by
    have hterm (j : Fin n) :
        pderiv (Sum.inr i) ((C (1 / 2 : ℝ) * X (Sum.inr j)^2) : WeylPhase (Fin n) ℝ) =
          if i = j then X (Sum.inr j) else 0 := by
      by_cases h : i = j
      · subst j
        simp only [ite_true, pow_two, pderiv_mul, pderiv_C, zero_mul, zero_add,
          pderiv_X_self, mul_one, one_mul]
        rw [← two_mul, ← map_ofNat C 2, ← mul_assoc, ← map_mul]
        norm_num
      · simp [h, pow_two,
          pderiv_X_of_ne (show (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inr i by simpa using Ne.symm h)]
    simp only [K, map_sum, hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [WeightedFlow.ham_apply]
  change SupportSymbols.poissonBracket (K - rename Sum.inl q * X (Sum.inr y)) p = _
  have hxy (i : Fin n) : pderiv (Sum.inl i) (X (Sum.inr y) : WeylPhase (Fin n) ℝ) = 0 :=
    pderiv_X_of_ne (by simp)
  have hξy (i : Fin n) : pderiv (Sum.inr i) (X (Sum.inr y) : WeylPhase (Fin n) ℝ) =
      if i = y then 1 else 0 := by
    by_cases h : i = y
    · subst i
      simp
    · rw [pderiv_X_of_ne (by simpa using Ne.symm h), ite_eq_right h]
  have hterm (i : Fin n) :
      pderiv (Sum.inr i) (K - rename Sum.inl q * X (Sum.inr y)) * pderiv (Sum.inl i) p -
        pderiv (Sum.inl i) (K - rename Sum.inl q * X (Sum.inr y)) * pderiv (Sum.inr i) p =
      X (Sum.inr i) * pderiv (Sum.inl i) p -
        (if i = y then rename Sum.inl q * pderiv (Sum.inl i) p else 0) +
        X (Sum.inr y) * (rename Sum.inl (pderiv i q) * pderiv (Sum.inr i) p) := by
    simp only [map_sub, hKξ, hKx, pderiv_mul, hxy, hξy, pderiv_position_rename,
      pderiv_rename Sum.inl_injective]
    split_ifs <;> ring
  simp only [SupportSymbols.poissonBracket, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, rightFirstOrder, Finset.mul_sum]
  abel

/-- The reference generator commutator is its Hamiltonian action up to a
symbol whose weight is bounded by the input weight. -/
theorem phi_zero_generator_lie_remainder (y : Fin n) {g : Poly n}
    (hη : s.eta.totalDegree ≤ 4)
    (hqη : homogeneousComponent 4 s.eta = (homogeneousComponent 2 g) ^ 2)
    (P : WeylAlgebra (Fin n) ℝ) {m : ℤ} (hP : WeightLE w m (normalSymbol P)) :
    WeightLE w m (normalSymbol ⁅WeylAlgebra.L₀ (representativeDrift s y g) s.eta, P⁆ -
      WeightedFlow.ham (WeightedFlow.ell y (rename Sum.inl (homogeneousComponent 2 g)))
        (normalSymbol P)) := by
  obtain ⟨R, hL, hR⟩ := phi_zero_generator_decomposition (s := s) y hη hqη
  rw [hL, add_lie, sub_lie, map_add, normalSymbol_sub, ham_ell]
  have hK := normalSymbol_kinetic_remainder P hP
  have hD := normalSymbol_quadratic_drift_remainder P y
    (homogeneousComponent_isHomogeneous 2 g) hP
  have hE := ((hK.mono (show m - 2 ≤ m by omega)).sub
    (hD.mono (show m - 2 ≤ m by omega))).add (hR P m hP)
  convert hE using 1
  abel

private theorem ham_ell_weightLE (y : Fin n) {q : Poly n}
    (hq : q.IsHomogeneous 2) {p : WeylPhase (Fin n) ℝ} {m : ℤ}
    (hp : WeightLE w m p) :
    WeightLE w (m + 1) (WeightedFlow.ham (WeightedFlow.ell y (rename Sum.inl q)) p) := by
  rw [ham_ell]
  have hx (i : Fin n) : WeightLE w 2 (X (Sum.inr i) : WeylPhase (Fin n) ℝ) := weightLE_X _
  have hq' : WeightLE w 2 (rename Sum.inl q : WeylPhase (Fin n) ℝ) :=
    position_weightLE hq.totalDegree_le
  have hpos (i : Fin n) : WeightLE w (m - 1) (pderiv (Sum.inl i) p) := hp.pderiv _
  have hmom (i : Fin n) : WeightLE w (m - 2) (pderiv (Sum.inr i) p) := hp.pderiv _
  have hfirst : WeightLE w (m - 1) (rightFirstOrder q p) := by
    apply weightLE_sum
    intro i _
    have hd : WeightLE w 1 (rename Sum.inl (pderiv i q) : WeylPhase (Fin n) ℝ) :=
      position_weightLE hq.pderiv.totalDegree_le
    exact (hd.mul (hmom i)).mono (by omega)
  apply WeightLE.sub
  · apply weightLE_sum
    intro i _
    exact ((hx i).mul (hpos i)).mono (by omega)
  · exact ((hq'.mul (hpos y)).mono (by omega)).sub
      (((hx y).mul hfirst).mono (by omega))

private theorem ham_ell_homogeneous (y : Fin n) {q : Poly n}
    (hq : q.IsHomogeneous 2) {p : WeylPhase (Fin n) ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hp : p.IsWeightedHomogeneous w m) :
    IsWeightedHomogeneous w
      (WeightedFlow.ham (WeightedFlow.ell y (rename Sum.inl q)) p) (m + 1) := by
  rw [ham_ell]
  have hx (i : Fin n) : (X (Sum.inr i) : WeylPhase (Fin n) ℝ).IsWeightedHomogeneous w 2 :=
    isWeightedHomogeneous_X (R := ℝ) w _
  have hpos (i : Fin n) : (pderiv (Sum.inl i) p).IsWeightedHomogeneous w (m - 1) :=
    hp.pderiv (show m - 1 + 1 = m by omega)
  have hmom (i : Fin n) : (pderiv (Sum.inr i) p).IsWeightedHomogeneous w (m - 2) :=
    hp.pderiv (show m - 2 + 2 = m by omega)
  have hfirst : (rightFirstOrder q p).IsWeightedHomogeneous w (m - 1) := by
    apply IsWeightedHomogeneous.sum
    intro i _
    have hd := (position_homogeneous (hq.pderiv (i := i))).mul (hmom i)
    rwa [show 1 + (m - 2) = m - 1 by omega] at hd
  apply IsWeightedHomogeneous.sub
  · apply IsWeightedHomogeneous.sum
    intro i _
    have hi := (hx i).mul (hpos i)
    rwa [show 2 + (m - 1) = m + 1 by omega] at hi
  · rw [show m + 1 = 2 + (m - 1) by omega]
    exact ((position_homogeneous hq).mul (hpos y)).sub ((hx y).mul hfirst)

/-- The reference generator raises the weight bound by at most one and acts
on the corresponding top symbol by its Hamiltonian derivation. -/
theorem phi_zero_generator_lie_weighted (y : Fin n) {g : Poly n}
    (hη : s.eta.totalDegree ≤ 4)
    (hqη : homogeneousComponent 4 s.eta = (homogeneousComponent 2 g) ^ 2)
    (P : WeylAlgebra (Fin n) ℝ) {m : ℕ} (hm : 2 ≤ m) (hP : weightedOrder w P ≤ m) :
    let L := WeylAlgebra.L₀ (representativeDrift s y g) s.eta
    let H := WeightedFlow.ham (WeightedFlow.ell y (rename Sum.inl (homogeneousComponent 2 g)))
    weightedOrder w ⁅L, P⁆ ≤ m + 1 ∧
      weightedSymbol w (m + 1) ⁅L, P⁆ = H (weightedSymbol w m P) := by
  dsimp only
  let L := WeylAlgebra.L₀ (representativeDrift s y g) s.eta
  let H := WeightedFlow.ham (WeightedFlow.ell y (rename Sum.inl (homogeneousComponent 2 g)))
  have hp := weightLE_of_weightedTotalDegree_le hP
  have hR := phi_zero_generator_lie_remainder y hη hqη P hp
  have hsub := ham_ell_weightLE y (homogeneousComponent_isHomogeneous 2 g) hp.sub_component
  change WeightLE w m (normalSymbol ⁅L, P⁆ - H (normalSymbol P)) at hR
  change WeightLE w ((m : ℤ) - 1 + 1) (H (normalSymbol P - weightedSymbol w m P)) at hsub
  rw [map_sub] at hsub
  have herr : WeightLE w m (normalSymbol ⁅L, P⁆ - H (weightedSymbol w m P)) := by
    convert hR.add (hsub.mono (by omega : (m : ℤ) - 1 + 1 ≤ m)) using 1
    abel
  have hHam := ham_ell_weightLE y (homogeneousComponent_isHomogeneous 2 g) hp
  change WeightLE w ((m : ℤ) + 1) (H (normalSymbol P)) at hHam
  have hbound := (hR.mono (show (m : ℤ) ≤ (m : ℤ) + 1 by omega)).add hHam
  rw [sub_add_cancel] at hbound
  refine ⟨hbound.weightedTotalDegree_le, ?_⟩
  have hH := ham_ell_homogeneous y (homogeneousComponent_isHomogeneous 2 g) hm
    (weightedHomogeneousComponent_isWeightedHomogeneous m (normalSymbol P))
  change (H (weightedSymbol w m P)).IsWeightedHomogeneous w (m + 1) at hH
  have hzero := herr.component_eq_zero (n := m + 1) (by omega)
  rw [map_sub, weightedHomogeneousComponent_eq_self hH, sub_eq_zero] at hzero
  exact hzero

private theorem rename_quadratic (g : Poly n) :
    rename Sum.inl (homogeneousComponent 2 g) =
      WeightedFlow.quadratic
        (fun i j : Fin n => (pderiv i (pderiv j g)).coeff 0) := by
  rw [quadratic_coordinates (homogeneousComponent_isHomogeneous 2 g), map_sum]
  unfold WeightedFlow.quadratic WeightedFlow.linear
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [quadratic_hessian, coeff_C, map_mul, rename_C, map_mul, rename_X, rename_X,
    pderiv_comm j i g]
  simp only [ite_true]
  let a := (pderiv i (pderiv j g)).coeff 0
  change C (a / 2) * (X (Sum.inl i) * X (Sum.inl j)) =
    (C (1 / 2 : ℝ) * X (Sum.inl i)) * (C a * X (Sum.inl j))
  have ha : (C (a / 2) : WeylPhase (Fin n) ℝ) = C (1 / 2 : ℝ) * C a := by
    rw [← C_mul]
    congr 1
    ring
  rw [ha]
  ring

set_option maxHeartbeats 1200000 in
/-- The double generator bracket transports the momentum seed in the zero tail row case. -/
theorem phi_zero_gamma_transport (hs : s.Normalized) {y : Fin n} (hy : y.val = n - 1)
    {g u : Poly n} (hQ : WeylAlgebra.D s.drift y + WeylAlgebra.M g ∈ s.algebra)
    (hu : ∀ i, pderiv i u = s.drift i - representativeDrift s y g i)
    (hg : g.totalDegree ≤ 2) (hη : s.eta.totalDegree ≤ 4)
    (hqη : homogeneousComponent 4 s.eta = (homogeneousComponent 2 g) ^ 2)
    (v : Fin n → ℝ) :
    let H : Matrix (Fin n) (Fin n) ℝ := fun i j => (pderiv i (pderiv j g)).coeff 0
    let q := WeightedFlow.quadratic H
    let L := generatorElement s
    let V := correctedDerivative s hs y hy ⟨WeylAlgebra.D s.drift y + WeylAlgebra.M g, hQ⟩
    WeightedIteration s ⁅L, ∑ i, SMul.smul (v i) (V i)⁆ (fun P => ⁅L, ⁅L, P⁆⁆) 3
      (WeightedFlow.ham (WeightedFlow.ell y q)
        (WeightedFlow.linear (fun i => X (Sum.inr i)) v))
      (WeightedFlow.gammaStep y q) := by
  classical
  dsimp only
  let V := correctedDerivative s hs y hy ⟨WeylAlgebra.D s.drift y + WeylAlgebra.M g, hQ⟩
  let chart := representativeEquiv u
  obtain ⟨hL, hD, htail⟩ := phi_zero_gauge_generators (s := s) hu
  have hV (i : Fin n) :
      weightedOrder w (chart (V i).val) ≤ 2 ∧
        weightedSymbol w 2 (chart (V i).val) = X (Sum.inr i) := by
    by_cases hi : i = y
    · subst i
      have hv : (V y).val = WeylAlgebra.D s.drift y + WeylAlgebra.M g := by
        unfold V correctedDerivative
        rw [dite_eq_left rfl]
      rw [hv]
      change weightedOrder w (representativeEquiv u _) ≤ 2 ∧
        weightedSymbol w 2 (representativeEquiv u _) = _
      rw [htail]
      exact phi_zero_tail_weighted (s := s) y hg
    · have hv : (V i).val = WeylAlgebra.D s.drift i := by
        unfold V correctedDerivative
        rw [dite_eq_right hi]
      rw [hv]
      change weightedOrder w (representativeEquiv u _) ≤ 2 ∧
        weightedSymbol w 2 (representativeEquiv u _) = _
      rw [hD i]
      exact phi_zero_visible_weighted (s := s) y i g hi
  let S := ∑ i, SMul.smul (v i) (V i)
  have hS : chart S.val = ∑ i, v i • chart (V i).val := by
    let F := chart.toLinearEquiv.toLinearMap.comp s.algebra.toSubmodule.subtype
    change F (∑ i, v i • V i) = ∑ i, v i • F (V i)
    simp only [map_sum, map_smul]
  have hSbound : weightedOrder w (chart S.val) ≤ 2 := by
    rw [hS]
    exact Submodule.sum_mem (weightedOrderLE w 2) fun i _ =>
      (weightedOrderLE w 2).smul_mem (v i) (hV i).1
  have hSsym : weightedSymbol w 2 (chart S.val) =
      WeightedFlow.linear (fun i => X (Sum.inr i)) v := by
    rw [hS, map_sum]
    simp [WeightedFlow.linear, (hV _).2, smul_eq_C_mul]
  have hchart (P : s.algebra) :
      chart (⁅generatorElement s, P⁆ : s.algebra).val =
        ⁅WeylAlgebra.L₀ (representativeDrift s y g) s.eta, chart P.val⁆ := by
    change chart ⁅s.generator, P.val⁆ = _
    rw [chart.map_lie]
    exact congrArg (fun A => ⁅A, chart P.val⁆) hL
  refine ⟨chart, LinearMap.id, ?_, ?_, ?_⟩
  · rw [hchart]
    exact (phi_zero_generator_lie_weighted y hη hqη _ (by decide) hSbound).1
  · simp only [LinearMap.id_coe, id_eq, hchart]
    rw [(phi_zero_generator_lie_weighted y hη hqη _ (by decide) hSbound).2,
      hSsym, rename_quadratic]
  · intro j P hP
    obtain ⟨h₁, hs₁⟩ := phi_zero_generator_lie_weighted y hη hqη _
      (show 2 ≤ 3 + 2 * j by omega) hP
    obtain ⟨h₂, hs₂⟩ := phi_zero_generator_lie_weighted y hη hqη _
      (show 2 ≤ 3 + 2 * j + 1 by omega) h₁
    simp only [hchart, LinearMap.id_coe, id_eq]
    rw [show 3 + 2 * (j + 1) = 3 + 2 * j + 1 + 1 by omega, hs₂, hs₁,
      rename_quadratic, WeightedFlow.gammaStep]
    exact ⟨h₂, rfl⟩

end

end MitterLean.CorankOnePolynomial.OperatorSystem
