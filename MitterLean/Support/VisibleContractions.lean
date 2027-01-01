module

public import MitterLean.Support.Visible
public import MitterLean.Support.WithLastContractions

@[expose] public section

/-!
# Vanishing contractions for visible support

The interior cubic identity and the growth of the exterior symbols
supply the contractions in `MitterLean.Support.Visible`.
-/

namespace MitterLean.OutsideColumns

open MvPolynomial SupportSymbols
open scoped BigOperators Matrix

variable {n : ℕ}

/-- The substitution `ξ_y := 0`. -/
noncomputable def killTail (y : Fin n) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval (fun i => if i = y then 0 else X i)

theorem killTail_X (y i : Fin n) :
    killTail y (X i) = if i = y then 0 else X i := by simp [killTail]

theorem killTail_C (y : Fin n) (r : ℝ) : killTail y (C r) = C r := by simp [killTail]

theorem killTail_pderiv {y i : Fin n} (hi : i ≠ y) (p : MvPolynomial (Fin n) ℝ) :
    killTail y (pderiv i p) = pderiv i (killTail y p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    by_cases hj : j = y
    · subst hj
      simp [hp, killTail_X, pderiv_X_of_ne (Ne.symm hi)]
    · by_cases hji : j = i
      · subst hji
        simp [hp, killTail_X, hj]
      · simp [hp, killTail_X, hj, pderiv_X_of_ne hji]

theorem eval_killTail {y : Fin n} {w : Fin n → ℝ} (hw : w y = 0)
    (p : MvPolynomial (Fin n) ℝ) : eval w (killTail y p) = eval w p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    by_cases hj : j = y
    · subst hj
      simp [killTail_X, hw]
    · simp [hp, killTail_X, hj]

/-- A column `ξ_y (H ξ) ⋅ ∇` vanishes on the hyperplane `ξ_y = 0`. -/
theorem killTail_poissonStep_tail (y : Fin n) (H : Matrix (Fin n) (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) : killTail y (poissonStep H y p) = 0 := by
  rw [poissonStep_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul, map_mul, killTail_X, ite_eq_left rfl, zero_mul, zero_mul]

/-- A column whose matrix has a zero row `y` is tangent to the hyperplane `ξ_y = 0`. -/
theorem killTail_poissonStep_congr {y : Fin n} {H : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ l, H y l = 0) (j : Fin n) {p q : MvPolynomial (Fin n) ℝ}
    (hpq : killTail y p = killTail y q) :
    killTail y (poissonStep H j p) = killTail y (poissonStep H j q) := by
  rw [poissonStep_apply, poissonStep_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = y
  · subst hi
    simp [hrow]
  · simp only [map_mul, killTail_pderiv hi, hpq]

/-- On the hyperplane `ξ_y = 0` the column `y` drops out of the momentum recursion. -/
theorem killTail_momentumSymbols (y : Fin n) (B : Finset (Fin n))
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ j ∈ B, j ≠ y → ∀ l, H j y l = 0) (k : ℕ) :
    killTail y (momentumSymbols B H k) = killTail y (momentumSymbols (B.erase y) H k) := by
  induction k with
  | zero =>
    rw [momentumSymbols, momentumSymbols, map_sum, map_sum]
    exact (Finset.sum_erase B (by rw [map_mul, killTail_X, ite_eq_left rfl, zero_mul])).symm
  | succ k ih =>
    rw [momentumSymbols, momentumSymbols, map_sum, map_sum,
      ← Finset.sum_erase B (killTail_poissonStep_tail y (H y) _)]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact killTail_poissonStep_congr
      (hrow j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)) j ih

/-- If only the column `y` is nonzero, the momentum recursion is the one-column sequence. -/
theorem momentumSymbols_eq_wSeq (y : Fin n) (B : Finset (Fin n))
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (hy : y ∈ B)
    (hzero : ∀ j ∈ B, j ≠ y → H j = 0) (k : ℕ) :
    momentumSymbols B H k = SymbolEigenline.wSeq (H y) y k := by
  induction k with
  | zero =>
    rw [momentumSymbols, Finset.sum_eq_single_of_mem y hy]
    · rfl
    · intro j hj hjy
      rw [hzero j hj hjy]
      simp [quadForm]
  | succ k ih =>
    rw [momentumSymbols, Finset.sum_eq_single_of_mem y hy]
    · rw [SymbolEigenline.wSeq, ih, SymbolEigenline.poissonStep_eq_V]
    · intro j hj hjy
      rw [hzero j hj hjy, poissonStep_apply]
      simp

/-- **§4, symbol side with a tail column.**  The columns `j ≠ y` have Hessians supported on
`S × S`; the column `y ∉ S` is an arbitrary symmetric matrix.  One nonzero column makes every
stage of the momentum recursion nonzero. -/
theorem momentumSymbols_ne_zero_of_tail (S B : Finset (Fin n)) (y : Fin n) (hyS : y ∉ S)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (hB : ∀ j ∈ B, j ∉ S)
    (hsym : ∀ j ∈ B, (H j).IsSymm) (hsupp : ∀ j ∈ B, j ≠ y → Supported S (H j))
    {j : Fin n} (hj : j ∈ B) (hH : H j ≠ 0) (k : ℕ) : momentumSymbols B H k ≠ 0 := by
  classical
  by_cases hex : ∃ a ∈ B, a ≠ y ∧ H a ≠ 0
  · obtain ⟨a, haB, hay, hHa⟩ := hex
    have hB' : ∀ i ∈ B.erase y, i ∉ S := fun i hi => hB i (Finset.mem_of_mem_erase hi)
    have hsym' : ∀ i ∈ B.erase y, (H i).IsSymm :=
      fun i hi => hsym i (Finset.mem_of_mem_erase hi)
    have hsupp' : ∀ i ∈ B.erase y, Supported S (H i) :=
      fun i hi => hsupp i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    obtain ⟨z, ρ, he⟩ := exists_eigenline_evaluation S (B.erase y) (fun _ => 0)
      (fun _ _ => 0) H hB' hsym' hsupp' (Finset.mem_erase.mpr ⟨hay, haB⟩) hHa
    obtain ⟨heq, hne⟩ := he 0 k
    rw [outsideSymbols_eq_lift _ _ _ H hsym', liftXi, eval_rename] at heq
    change eval (joinMomentum S z (Pi.single a 1)) _ = _ at heq
    have hw : joinMomentum S z (Pi.single a 1) y = 0 := by
      simp [joinMomentum, hyS, Ne.symm hay]
    intro h0
    apply hne
    rw [← heq, ← eval_killTail hw, ← killTail_momentumSymbols y B H
      (fun i hi hiy l => hsupp i hi hiy y l (Or.inl hyS)) k, h0, map_zero, map_zero]
  · push Not at hex
    have hjy : j = y := by
      by_contra hjy
      exact hH (hex j hj hjy)
    subst hjy
    rw [momentumSymbols_eq_wSeq j B H hj hex k]
    exact SymbolEigenline.wSeq_ne_zero (hsym j hj) hH j k

/-- The same for the phase-space symbols `outsideSymbols`. -/
theorem outsideSymbols_ne_zero_of_tail (S B : Finset (Fin n)) (y : Fin n) (hyS : y ∉ S)
    (c : Fin n → ℝ) (b : Fin n → Fin n → ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (hB : ∀ j ∈ B, j ∉ S)
    (hsym : ∀ j ∈ B, (H j).IsSymm) (hsupp : ∀ j ∈ B, j ≠ y → Supported S (H j))
    {j : Fin n} (hj : j ∈ B) (hH : H j ≠ 0) (k : ℕ) :
    outsideSymbols (outsideW1 B c b H) k ≠ 0 := by
  rw [outsideSymbols_eq_lift B c b H hsym]
  intro h
  exact momentumSymbols_ne_zero_of_tail S B y hyS H hB hsym hsupp hj hH k
    (liftXi_injective (h.trans (map_zero liftXi).symm))

end MitterLean.OutsideColumns

namespace MitterLean.CorankOnePolynomial

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra SupportSymbols CorankOneEuler
open scoped BigOperators

noncomputable section

namespace OperatorSystem

variable {n : ℕ}

/-- `K₃ = [[L₀, K], K] - 2 [L₀, K]` for the support of the rank pair `(k, 0)`. -/
def outsideK3Zero (s : OperatorSystem n) (k : ℕ) : QuadraticWeylGrowth.Op n :=
  (∑ a ∈ (canonicalSupport n k 0)ᶜ,
      M (SupportBracket.F s.drift (canonicalSupport n k 0) a) * D s.drift a) +
    M (SupportBracket.psi s.drift s.eta (canonicalSupport n k 0))

/-- The linear coefficients of `F_j` (`j ∉ S`). -/
def outsideLinearZero (s : OperatorSystem n) (k : ℕ) (j i : Fin n) : ℝ :=
  if i ∈ canonicalSupport n k 0 then -3 * s.intercept i j else 0

/-- The first-order symbol of `W₁ = [L₀, K₃]`. -/
def outsideSymbolW1Zero (s : OperatorSystem n) (k : ℕ) : PhasePoly n ℝ :=
  OutsideColumns.outsideW1 (canonicalSupport n k 0)ᶜ (fun _ => 0)
    (s.outsideLinearZero k) (LastContraction.hessF (canonicalSupport n k 0) s.slope)

private theorem transport_eq (p : PhasePoly n ℝ) :
    symbolTransport p = poissonBracket symbolL0 p := by
  simp [symbolTransport_apply, poissonBracket, pderiv_inr_symbolL0, pderiv_inl_symbolL0]

/-- Orders and symbols of the sequence `W_d` (as in `QuadraticWeylGrowth`). -/
private theorem iterate_symbol (f : Fin n → Poly n) (η : Poly n)
    (K₃ : QuadraticWeylGrowth.Op n) (hK : opOrder K₃ ≤ 1)
    (p : ℕ → PhasePoly n ℝ) (w : PhasePoly n ℝ)
    (hw : poissonBracket symbolL0 (orderSymbol 1 K₃) = w)
    (hseed : poissonBracket symbolL0 w = p 0)
    (hstep : ∀ j, poissonBracket (p j) w = p (j + 1)) (j : ℕ) :
    opOrder (QuadraticWeylGrowth.iterates (L₀ f η) K₃ j) ≤ j + 3 ∧
      orderSymbol (j + 3) (QuadraticWeylGrowth.iterates (L₀ f η) K₃ j) = p j := by
  obtain ⟨hW, hsW⟩ := orderSymbol_lie_L₀ f η K₃ 1 hK
  rw [transport_eq, hw] at hsW
  induction j with
  | zero =>
    obtain ⟨ho, hs⟩ := orderSymbol_lie_L₀ f η _ 2 hW
    exact ⟨ho, by rw [QuadraticWeylGrowth.iterates, hs, transport_eq, hsW, hseed]⟩
  | succ j ih =>
    obtain ⟨ho, hs⟩ := orderSymbol_lie ih.1 hW
    rw [show j + 3 + (1 + 1) - 1 = j + 1 + 3 by omega] at ho hs
    change _ = poissonBracket _ _ at hs
    rw [ih.2, hsW, hstep] at hs
    exact ⟨ho, hs⟩

private theorem not_finite_of_iterates (L K₃ : QuadraticWeylGrowth.Op n)
    (E : LieSubalgebra ℝ (QuadraticWeylGrowth.Op n)) (hL : L ∈ E) (hK : K₃ ∈ E)
    (horder : ∀ j, opOrder (QuadraticWeylGrowth.iterates L K₃ j) = j + 3) :
    ¬ Module.Finite ℝ E := by
  apply not_finite_of_strictMono_opOrder (E := E.toSubmodule) (QuadraticWeylGrowth.iterates L K₃)
  · intro j
    have hW : ⁅L, K₃⁆ ∈ E := E.lie_mem hL hK
    induction j with
    | zero => exact E.lie_mem hL hW
    | succ j ih => exact E.lie_mem ih hW
  · intro j hz
    have h1 := horder j
    have hzero : opOrder (0 : QuadraticWeylGrowth.Op n) = 0 := by
      simpa only [M_zero] using opOrder_M (0 : Poly n)
    rw [hz, hzero] at h1
    omega
  · intro i j hij
    simpa only [horder] using Nat.add_lt_add_right hij 3

namespace SplitData

variable {s : OperatorSystem n} {k : ℕ}

local notation "S" => canonicalSupport n k 0

theorem omega_eq_affineEntry (h : SplitData s k) (htail : s.TailCriterion) (i l : Fin n) :
    ω s.drift i l = affineEntry (s.intercept i l) (s.slope i l) := by
  have h4 := h.three_le
  have hk := h.le
  exact eq_affineEntry_of_affine (omega_affine (by omega) h.eligible h.normalized
    (k₁ := k) (k₂ := 0) (by omega) zero_le_one h.canonical (by simpa using h.rank) htail i l)

theorem support_visible (h : SplitData s k) {i : Fin n} (hi : i ∈ S) : i.val < n - 1 := by
  have h4 := h.three_le
  have hk := h.le
  have := mem_canonicalSupport_zero.mp hi
  omega

/-- The tail index. -/
def tail (h : SplitData s k) : Fin n := ⟨n - 1, by have := h.three_le; omega⟩

theorem tail_notMem (h : SplitData s k) : h.tail ∉ S := by
  have h4 := h.three_le
  have hk := h.le
  rw [mem_canonicalSupport_zero]
  simp only [tail]
  omega

theorem visible_of_ne_tail (h : SplitData s k) {i : Fin n} (hi : i ≠ h.tail) :
    i.val < n - 1 := by
  have := i.isLt
  have hne : i.val ≠ n - 1 := fun e => hi (Fin.ext e)
  omega

theorem one_mem' (h : SplitData s k) : (1 : WeylAlgebra (Fin n) ℝ) ∈ s.algebra := by
  have h4 := h.three_le
  exact one_mem h.normalized (i := ⟨0, by omega⟩) (by simp only; omega)

theorem sq_mem (h : SplitData s k) : M (∑ i ∈ S, (X i : Poly n) ^ 2) ∈ s.algebra := by
  have h4 := h.three_le
  have hk := h.le
  have hcan := h.canonical
  unfold Canonical at hcan
  rw [canonicalPolynomial_eq_sqSum (by omega) zero_le_one] at hcan
  simpa [CorankOneEuler.sqSum, CorankOneEuler.xs] using hcan

theorem K_mem (h : SplitData s k) : SupportBracket.K s.drift S ∈ s.algebra :=
  SupportBracket.K_mem s.drift s.eta S s.generator_mem h.sq_mem h.one_mem'

/-- **§4, support columns**: `q_j = 0` for every `j ∈ S`. -/
theorem contractionQuad_eq_zero_of_mem (h : SplitData s k) (htail : s.TailCriterion)
    (j : Fin n) (hj : j ∈ S) : contractionQuad S s.slope j = 0 := by
  have hind : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∉ S, s.slope i j l = 0 := fun i hi j hj l hl =>
    h.slope_support_visible_eq_zero (mem_canonicalSupport_zero.mp hi) (h.support_visible hj)
      (fun hl' => hl (mem_canonicalSupport_zero.mpr hl'))
  exact InnerContractions.visible_quad_zero_of_cubic S (contractionQuad S s.slope)
    (CubicContraction.visible_cubic_of_degree_bound s.drift s.eta S s.intercept s.slope
      (h.omega_eq_affineEntry htail) hind s.generator_mem
      (fun i hi => X_mem h.normalized (h.support_visible hi)) h.sq_mem
      (fun _ hg => degree_le_two h.eligible.1 hg))
    (InnerContractions.sum_X_mul_contractionQuad_eq_zero S s.slope s.slope_skew) j hj

/-- The support block of Ω is constant. -/
theorem support_block_constant (h : SplitData s k) (htail : s.TailCriterion) :
    ∀ a ∈ S, ∀ i ∈ S, ∃ r : ℝ, ω s.drift i a = C r := by
  have hω := h.omega_eq_affineEntry htail
  have hconst := (InnerContractions.visible_block_constant_of_contraction_zero S s.intercept s.slope
    (fun i j => by rw [← hω, ← hω, ω_antisymm])
    (fun i j l => by
      simp only [← hω]
      have hc := ω_cyclic s.drift i j l
      linear_combination hc)
    (fun j hj => by
      rw [homogeneousComponent_two_contraction, h.contractionQuad_eq_zero_of_mem htail j hj])).2
  exact fun a ha i hi => ⟨s.intercept i a, (hω i a).trans (hconst i hi a ha)⟩

theorem outsideK3_mem (h : SplitData s k) (htail : s.TailCriterion) :
    s.outsideK3Zero k ∈ s.algebra := by
  have hK := h.K_mem
  have hL := s.generator_mem
  have hk3 : ⁅⁅s.generator, SupportBracket.K s.drift S⁆, SupportBracket.K s.drift S⁆ -
      (2 : ℝ) • ⁅s.generator, SupportBracket.K s.drift S⁆ ∈ s.algebra :=
    s.algebra.sub_mem (s.algebra.lie_mem (s.algebra.lie_mem hL hK) hK)
      (s.algebra.smul_mem _ (s.algebra.lie_mem hL hK))
  unfold generator at hk3
  rw [SupportBracket.K3_of_const s.drift s.eta S (h.support_block_constant htail)] at hk3
  exact hk3

/-- The operators `W_d ∈ E` have order `≤ d + 3` with the symbols `outsideSymbols`. -/
theorem outside_iterate_symbol (h : SplitData s k) (htail : s.TailCriterion) (j : ℕ) :
    opOrder (QuadraticWeylGrowth.iterates s.generator (s.outsideK3Zero k) j) ≤ j + 3 ∧
      orderSymbol (j + 3) (QuadraticWeylGrowth.iterates s.generator (s.outsideK3Zero k) j) =
        OutsideColumns.outsideSymbols (s.outsideSymbolW1Zero k) j := by
  obtain ⟨hK, hsK⟩ := WithTailHyp.orderSymbol_sum_vectorFields s.drift h.tail (S)ᶜ
    (SupportBracket.F s.drift S) (SupportBracket.psi s.drift s.eta S)
  have hsym : orderSymbol 1 (s.outsideK3Zero k) =
      ∑ a ∈ (S)ᶜ, symbolU 0 (s.outsideLinearZero k a) (LastContraction.hessF S s.slope a) a := by
    rw [show s.outsideK3Zero k = (∑ a ∈ (S)ᶜ, M (SupportBracket.F s.drift S a) * D s.drift a) +
      M (SupportBracket.psi s.drift s.eta S) from rfl, hsK]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LastContraction.rename_F_eq_quadPoly s.drift S s.intercept s.slope
      (h.omega_eq_affineEntry htail) a]
    rfl
  refine iterate_symbol s.drift s.eta (s.outsideK3Zero k) hK _ (s.outsideSymbolW1Zero k) ?_ rfl
    (fun _ => rfl) j
  rw [hsym]
  exact (OutsideColumns.outsideW1_eq _ _ _ _).symm

/-- The Hessian of a visible outside column is supported on `S × S` (§2). -/
theorem hessF_supported (h : SplitData s k) (j : Fin n) (hj : j ≠ h.tail) :
    OutsideColumns.Supported S (LastContraction.hessF S s.slope j) := by
  have hjv := h.visible_of_ne_tail hj
  have hz : ∀ a m : Fin n, a ∈ S → m ∉ S → s.slope a j m = 0 := fun a m ha hm =>
    h.slope_support_visible_eq_zero (mem_canonicalSupport_zero.mp ha) hjv
      (fun hm' => hm (mem_canonicalSupport_zero.mpr hm'))
  intro i l hout
  have hB : LastContraction.hessB S s.slope j i l = 0 := by
    simp only [LastContraction.hessB, Matrix.of_apply]
    by_cases hi : i ∈ S <;> by_cases hl : l ∈ S
    · exact absurd hout (by tauto)
    · simp [hi, hl, hz i l hi hl]
    · simp [hi, hl, hz l i hl hi]
    · simp [hi, hl]
  simp only [LastContraction.hessF, Matrix.of_apply]
  rw [hB, mul_zero]

/-- **§4, outside columns**: `q_j = 0` for every `j ∉ S`, by finite dimensionality. -/
theorem contractionQuad_eq_zero_of_notMem (h : SplitData s k) (htail : s.TailCriterion)
    (j : Fin n) (hj : j ∉ S) : contractionQuad S s.slope j = 0 := by
  by_contra hne
  have hH : LastContraction.hessF S s.slope j ≠ 0 :=
    fun h0 => hne ((LastContraction.hessF_eq_zero_iff_contractionQuad S s.slope j).mp h0)
  refine not_finite_of_iterates s.generator (s.outsideK3Zero k) s.algebra s.generator_mem
    (h.outsideK3_mem htail) (fun d => ?_) h.eligible.1
  obtain ⟨ho, hs⟩ := h.outside_iterate_symbol htail d
  refine opOrder_eq_of_orderSymbol_ne_zero ho ?_
  rw [hs]
  exact OutsideColumns.outsideSymbols_ne_zero_of_tail S (S)ᶜ h.tail h.tail_notMem
    (fun _ => 0) (s.outsideLinearZero k) (LastContraction.hessF S s.slope)
    (fun _ ha => Finset.mem_compl.mp ha)
    (fun a _ => LastContraction.hessF_isSymm S s.slope a)
    (fun a _ ha => h.hessF_supported a ha) (Finset.mem_compl.mpr hj) hH d

/-- **§4**: all support contractions vanish. -/
theorem supportContractionsVanishZero (h : SplitData s k) (htail : s.TailCriterion) :
    s.SupportContractionsVanishZero k := by
  intro j
  by_cases hj : j ∈ S
  · exact h.contractionQuad_eq_zero_of_mem htail j hj
  · exact h.contractionQuad_eq_zero_of_notMem htail j hj

end SplitData

end OperatorSystem

/-- `VisibleContractions` holds for the systems satisfying `TailCriterion`. -/
theorem visibleContractions_of_criterion {n : ℕ} (htail : WithTailCriterion n) :
    VisibleContractions n :=
  fun s _ hn he hs hk1 hk hcan hrank =>
    OperatorSystem.SplitData.supportContractionsVanishZero ⟨hn, he, hs, hk1, hk, hcan, hrank⟩
      (htail s (by omega) he hs)

/-- Curvature on the visible complement and the form of the last column. -/
theorem complementForms_of_criterion {n : ℕ} (htail : WithTailCriterion n)
    {s : OperatorSystem n} {k : ℕ} (hn : 3 ≤ n)
    (he : s.Eligible)
    (hs : s.Normalized)
    (hk1 : 1 ≤ k) (hk : k ≤ n - 2)
    (hcan : s.Canonical k 0)
    (hrank : s.quadraticRank = k) :
    supportedCurvatureConstant s k ∧
      visibleComplementForm s k ∧
      ∃ G d, tailComplementForm s k G d ∧
        G.IsSymm ∧
        (G = 0 → d = 0 → s.OmegaConstant) :=
  complementForms htail (visibleContractions_of_criterion htail) hn he hs hk1 hk hcan hrank

end

end MitterLean.CorankOnePolynomial
