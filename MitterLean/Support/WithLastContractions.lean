module

public import MitterLean.Support.WithLast
public import MitterLean.Support.Cubic
public import MitterLean.Support.OrderGrowth

@[expose] public section

/-!
# Vanishing contractions when the support includes the last coordinate

The internal identities are first restricted to the visible hyperplane.
The remaining slopes follow by coefficient comparison and order growth.
-/

namespace MitterLean.CorankOnePolynomial

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra SupportSymbols
open scoped BigOperators

noncomputable section

namespace OperatorSystem

variable {n : ℕ}

/-! ## Affine form of Ω -/

/-- The constant term of `ω_{ij}`. -/
def intercept (s : OperatorSystem n) (i j : Fin n) : ℝ := (ω s.drift i j).coeff 0

theorem coeff_zero_affineEntry (c : ℝ) (t : Fin n → ℝ) :
    (affineEntry c t).coeff 0 = c := by
  unfold affineEntry
  simp [coeff_C_mul, coeff_zero_X]

theorem eq_affineEntry_of_affine {p : Poly n} (hp : p.totalDegree ≤ 1) :
    p = affineEntry (p.coeff 0) (fun l => (pderiv l p).coeff 0) := by
  obtain ⟨r, hr⟩ := eq_C_of_pderiv_eq_zero
    (p := p - affineEntry (p.coeff 0) (fun l => (pderiv l p).coeff 0)) (fun l => by
      rw [map_sub, pderiv_affineEntry, ← pderiv_eq_C_of_affine hp l, sub_self])
  have h0 : (p - affineEntry (p.coeff 0) (fun l => (pderiv l p).coeff 0)).coeff 0 =
      (C r : Poly n).coeff 0 := by rw [hr]
  rw [coeff_sub, coeff_zero_affineEntry, sub_self, coeff_C, ite_eq_left rfl] at h0
  rw [← h0, C_0] at hr
  exact sub_eq_zero.mp hr

/-- The visible part `A = {i | i < k}` of the support. -/
def visSupport (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < k

/-- The slopes with the third index restricted to `A`. -/
def visSlope (s : OperatorSystem n) (k : ℕ) (i j l : Fin n) : ℝ :=
  if l ∈ visSupport n k then s.slope i j l else 0

/-- `K₃ = [[L₀, K], K] - 2 [L₀, K]`, which is `∑_{a ∉ S} F_a D_a + ψ` once `q_a = 0` on `S`. -/
def outsideK3 (s : OperatorSystem n) (k : ℕ) : QuadraticWeylGrowth.Op n :=
  (∑ a ∈ (canonicalSupport n k 1)ᶜ,
      M (SupportBracket.F s.drift (canonicalSupport n k 1) a) * D s.drift a) +
    M (SupportBracket.psi s.drift s.eta (canonicalSupport n k 1))

/-- The linear coefficients of `F_j` (`j ∉ S`). -/
def outsideLinear (s : OperatorSystem n) (k : ℕ) (j i : Fin n) : ℝ :=
  if i ∈ canonicalSupport n k 1 then -3 * s.intercept i j else 0

/-- The first-order symbol of `W₁ = [L₀, K₃]`. -/
def outsideSymbolW1 (s : OperatorSystem n) (k : ℕ) : PhasePoly n ℝ :=
  OutsideColumns.outsideW1 (canonicalSupport n k 1)ᶜ (fun _ => 0) (s.outsideLinear k)
    (LastContraction.hessF (canonicalSupport n k 1) s.slope)

/-- The hypotheses of the branch `withTail` (rank pair `(k, 1)`), bundled. -/
structure WithTailHyp (s : OperatorSystem n) (k : ℕ) : Prop where
  hn : 2 ≤ n
  he : s.Eligible
  hs : s.Normalized
  hk : k ≤ n - 1
  hcan : s.Canonical k 1
  hrank : s.quadraticRank = k + 1
  htail : s.TailCriterion

namespace WithTailHyp

variable {s : OperatorSystem n} {k : ℕ} (h : s.WithTailHyp k)
include h

local notation "S" => canonicalSupport n k 1

theorem omega_eq_affineEntry (i l : Fin n) :
    ω s.drift i l = affineEntry (s.intercept i l) (s.slope i l) :=
  eq_affineEntry_of_affine (omega_affine h.hn h.he h.hs h.hk le_rfl h.hcan h.hrank h.htail i l)

/-- The last index. -/
def tail : Fin n := ⟨n - 1, by have := h.hn; omega⟩

theorem eq_tail_of_not_visible {i : Fin n} (hi : ¬ i.val < n - 1) : i = h.tail := by
  apply Fin.ext
  have := i.isLt
  simp only [tail]
  omega

theorem tail_mem : h.tail ∈ S := by
  rw [mem_canonicalSupport_one]
  exact Or.inr rfl

omit h in
theorem visible_of_notMem {i : Fin n} (hi : i ∉ S) : i.val < n - 1 := by
  rw [mem_canonicalSupport_one] at hi
  have := i.isLt
  omega

theorem zero_visible : (⟨0, by have := h.hn; omega⟩ : Fin n).val < n - 1 := by
  have := h.hn
  simp only
  omega

theorem one_mem' : (1 : WeylAlgebra (Fin n) ℝ) ∈ s.algebra :=
  one_mem h.hs h.zero_visible

theorem sq_mem : M (∑ i ∈ S, (X i : Poly n) ^ 2) ∈ s.algebra := by
  have hcan := h.hcan
  unfold Canonical at hcan
  rw [canonicalPolynomial_eq_sqSum h.hk le_rfl] at hcan
  simpa [CorankOneEuler.sqSum, CorankOneEuler.xs] using hcan

theorem K_mem : SupportBracket.K s.drift S ∈ s.algebra :=
  SupportBracket.K_mem s.drift s.eta S s.generator_mem h.sq_mem h.one_mem'

/-- `R_a = ∑_{i ∈ S} x_i ω_{ia} ∈ E` for a visible column. -/
theorem B_mem {a : Fin n} (ha : a.val < n - 1) : M (SupportBracket.B s.drift S a) ∈ s.algebra := by
  have hD := D_mem h.hs ha
  have hl := s.algebra.lie_mem hD h.K_mem
  rw [SupportBracket.lie_D_K] at hl
  have hite : (if a ∈ S then D s.drift a else 0) ∈ s.algebra := by
    split_ifs
    · exact hD
    · exact s.algebra.zero_mem
  have he : M (SupportBracket.B s.drift S a) =
      ((if a ∈ S then D s.drift a else 0) + M (SupportBracket.B s.drift S a)) -
        (if a ∈ S then D s.drift a else 0) := by
    abel
  rw [he]
  exact s.algebra.sub_mem hl hite

/-! ## §2 for the multipliers of `E` -/

/-- §2: the Hessian of a multiplier is supported on `S × S`. -/
theorem second_pderiv_eq_zero_of_mem {p : Poly n} (hp : M p ∈ s.algebra) (i j : Fin n)
    (hout : i ∉ S ∨ j ∉ S) : pderiv i (pderiv j p) = 0 := by
  have hcard : (S).card = k + 1 := card_canonicalSupport (by have := h.hn; omega) h.hk le_rfl
  exact QuadraticSupport.second_pderiv_eq_zero (canonical_mem h.hk h.hcan)
    (fun p hp => degree_le_two h.he.1 hp)
    (fun p hp => by rw [hcard, ← h.hrank]; exact quadraticMatrix_rank_le h.he.1 hp) hp i j hout

/-- §2: a multiplier has no monomial `x_i x_t` with `i` visible and `t` the tail index. -/
theorem pderiv_tail_pderiv_eq_zero_of_mem {p : Poly n} (hp : M p ∈ s.algebra) {i : Fin n}
    (hi : i.val < n - 1) : pderiv h.tail (pderiv i p) = 0 := by
  have hm : M (pderiv i p) ∈ s.algebra := by
    rw [← lie_D_M s.drift i p]
    exact s.algebra.lie_mem (D_mem h.hs hi) hp
  have hd : (pderiv i p).totalDegree ≤ 1 := by
    have h1 := totalDegree_pderiv_le_pred i p
    have h2 := degree_le_two h.he.1 hp
    omega
  exact pderiv_eq_zero_of_affine_mem h.hs h.one_mem' hm hd (k := h.tail) (by simp [tail])

/-! ## Slopes of a visible column -/

theorem hessB_eq_zero {a : Fin n} (ha : a.val < n - 1) (i j : Fin n) (hout : i ∉ S ∨ j ∉ S) :
    LastContraction.hessB S s.slope a i j = 0 := by
  have h1 := LastContraction.pderiv_pderiv_B_of_affine s.drift S s.intercept s.slope
    h.omega_eq_affineEntry a i j
  rw [h.second_pderiv_eq_zero_of_mem (h.B_mem ha) i j hout] at h1
  exact C_injective (Fin n) ℝ (h1.symm.trans (map_zero C).symm)

/-- `T_{ijl} = 0` for `i ∈ S`, `j` visible, `l ∉ S`. -/
theorem slope_support_outside {i j l : Fin n} (hi : i ∈ S) (hj : j.val < n - 1) (hl : l ∉ S) :
    s.slope i j l = 0 := by
  have h1 := h.hessB_eq_zero hj l i (Or.inl hl)
  simpa [LastContraction.hessB, hi, hl] using h1

/-- `T_{ijt} = 0` for visible `i`, `j` (the visible block does not depend on the tail). -/
theorem slope_visible_tail {i j : Fin n} (hi : i.val < n - 1) (hj : j.val < n - 1) :
    s.slope i j h.tail = 0 := by
  unfold slope
  rw [visible_omega_tail_independent (by have := h.hn; omega) h.he h.hs h.hk le_rfl h.hcan
    h.hrank hi hj (k := h.tail) (by simp [tail])]
  simp

/-- `T_{tjl} = 0` for visible `j`, `l`. -/
theorem slope_tail_visible {j l : Fin n} (hj : j.val < n - 1) (hl : l.val < n - 1) :
    s.slope h.tail j l = 0 := by
  have h1 := LastContraction.pderiv_pderiv_B_of_affine s.drift S s.intercept s.slope
    h.omega_eq_affineEntry j h.tail l
  rw [h.pderiv_tail_pderiv_eq_zero_of_mem (h.B_mem hj) hl] at h1
  have h2 : LastContraction.hessB S s.slope j h.tail l = 0 :=
    C_injective (Fin n) ℝ (h1.symm.trans (map_zero C).symm)
  simp only [LastContraction.hessB, Matrix.of_apply, h.tail_mem, ite_true,
    h.slope_visible_tail hl hj, ite_self, zero_add] at h2
  exact h2

/-! ## `q_j ∈ E` and the cubic identity -/

omit h in
theorem eulerS_add_aux (A : Finset (Fin n)) (p q : Poly n) :
    SupportBracket.eulerS A (p + q) = SupportBracket.eulerS A p + SupportBracket.eulerS A q := by
  unfold SupportBracket.eulerS
  simp only [map_add, mul_add, Finset.sum_add_distrib]

omit h in
theorem eulerS_linear (j : Fin n) :
    SupportBracket.eulerS S (∑ i ∈ S, (C (s.intercept i j) : Poly n) * X i) =
      ∑ i ∈ S, (C (s.intercept i j) : Poly n) * X i := by
  rw [CubicContraction.eulerS_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [CubicContraction.eulerS_mul, CubicContraction.eulerS_C, CubicContraction.eulerS_X S hi, zero_mul,
    zero_add]

theorem B_eq (j : Fin n) : SupportBracket.B s.drift S j =
    (∑ i ∈ S, (C (s.intercept i j) : Poly n) * X i) + contractionQuad S s.slope j := by
  rw [LastContraction.B_eq_contraction s.drift S s.intercept s.slope h.omega_eq_affineEntry,
    LastContraction.contraction_eq_linear_add_quad]

/-- `q_j = [K, R_j] - R_j ∈ E` for a visible column. -/
theorem contractionQuad_mem {j : Fin n} (hj : j.val < n - 1) :
    M (contractionQuad S s.slope j) ∈ s.algebra := by
  have hind : ∀ i ∈ S, ∀ l ∉ S, s.slope i j l = 0 :=
    fun i hi l hl => h.slope_support_outside hi hj hl
  have hB := h.B_mem hj
  have hl := s.algebra.lie_mem hB h.K_mem
  rw [SupportBracket.lie_M_K] at hl
  have he : M (contractionQuad S s.slope j) =
      - -M (SupportBracket.eulerS S (SupportBracket.B s.drift S j)) - M (SupportBracket.B s.drift S j) := by
    rw [neg_neg, ← M_sub]
    congr 1
    rw [h.B_eq, eulerS_add_aux, eulerS_linear (s := s) (k := k) j,
      CubicContraction.eulerS_contractionQuad S s.slope j hind, two_smul]
    ring
  rw [he]
  exact s.algebra.sub_mem (s.algebra.neg_mem hl) hB

/-- The cubic identity `∑_{b ∈ S} q_b ∂_b q_j = 0` for a visible column. -/
theorem cubic {j : Fin n} (hj : j.val < n - 1) :
    ∑ b ∈ S, contractionQuad S s.slope b * pderiv b (contractionQuad S s.slope j) = 0 := by
  have hind : ∀ i ∈ S, ∀ l ∉ S, s.slope i j l = 0 :=
    fun i hi l hl => h.slope_support_outside hi hj hl
  have hG := s.algebra.lie_mem h.K_mem
    (s.algebra.lie_mem s.generator_mem (h.contractionQuad_mem hj))
  unfold generator at hG
  rw [CubicContraction.G_eq_of_visible_quadratic s.drift s.eta S _
    (CubicContraction.pderiv_contractionQuad_of_not_mem S s.slope j hind)
    (CubicContraction.eulerS_contractionQuad S s.slope j hind)] at hG
  have hd := degree_le_two h.he.1 hG
  rw [totalDegree_neg] at hd
  apply CubicContraction.cubic_of_totalDegree_le_two S s.intercept s.slope j
  have e : (∑ b ∈ S, pderiv b (contractionQuad S s.slope j) *
      contraction S (fun i l => affineEntry (s.intercept i l) (s.slope i l)) b) =
      ∑ b ∈ S, pderiv b (contractionQuad S s.slope j) * SupportBracket.B s.drift S b :=
    Finset.sum_congr rfl fun b _ => by
      rw [LastContraction.B_eq_contraction s.drift S s.intercept s.slope h.omega_eq_affineEntry b]
  rw [e]
  exact hd

/-! ## The support columns: `q_j = 0` for `j ∈ S` -/

theorem support_eq : S = insert h.tail (visSupport n k) := by
  ext i
  simp [canonicalSupport, visSupport, tail, Fin.ext_iff, or_comm]

theorem tail_notMem : h.tail ∉ visSupport n k := by
  have := h.hk
  simp only [visSupport, tail, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem visible_of_mem_vis {i : Fin n} (hi : i ∈ visSupport n k) : i.val < n - 1 := by
  have := h.hk
  simp only [visSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  omega

theorem mem_of_mem_vis {i : Fin n} (hi : i ∈ visSupport n k) : i ∈ S := by
  rw [h.support_eq]
  exact Finset.mem_insert_of_mem hi

/-- `q_j = u_j + μ_j x_t²` for `j ∈ A`. -/
theorem contractionQuad_vis {j : Fin n} (hj : j ∈ visSupport n k) :
    contractionQuad S s.slope j =
      contractionQuad (visSupport n k) (s.visSlope k) j +
        C (s.slope h.tail j h.tail) * X h.tail ^ 2 := by
  have hjv := h.visible_of_mem_vis hj
  have e1 : ∑ i ∈ visSupport n k, ∑ l : Fin n, (C (s.slope i j l) : Poly n) * X i * X l =
      ∑ i ∈ visSupport n k, ∑ l : Fin n, (C (s.visSlope k i j l) : Poly n) * X i * X l := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ visSupport n k
    · rw [visSlope, ite_eq_left hl]
    · have h0 : s.slope i j l = 0 := by
        by_cases hlS : l ∈ S
        · rw [h.support_eq, Finset.mem_insert] at hlS
          rcases hlS with rfl | hlS
          · exact h.slope_visible_tail (h.visible_of_mem_vis hi) hjv
          · exact absurd hlS hl
        · exact h.slope_support_outside (h.mem_of_mem_vis hi) hjv hlS
      rw [visSlope, ite_eq_right hl, h0]
  have e2 : ∑ l : Fin n, (C (s.slope h.tail j l) : Poly n) * X h.tail * X l =
      C (s.slope h.tail j h.tail) * X h.tail ^ 2 := by
    rw [Finset.sum_eq_single h.tail]
    · ring
    · intro l _ hl
      have hlv : l.val < n - 1 := by
        by_contra hc
        exact hl (h.eq_tail_of_not_visible hc)
      rw [h.slope_tail_visible hjv hlv, C_0, zero_mul, zero_mul]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  have e3 : contractionQuad S s.slope j =
      (∑ l : Fin n, (C (s.slope h.tail j l) : Poly n) * X h.tail * X l) +
        ∑ i ∈ visSupport n k, ∑ l : Fin n, (C (s.slope i j l) : Poly n) * X i * X l := by
    unfold contractionQuad
    rw [h.support_eq, Finset.sum_insert h.tail_notMem]
  rw [e3, e1, e2, add_comm]
  rfl

/-- `q_t = -x_t ∑_{i ∈ A} μ_i x_i`. -/
theorem contractionQuad_tail :
    contractionQuad S s.slope h.tail =
      -X h.tail * ∑ i ∈ visSupport n k, C (s.slope h.tail i h.tail) * X i := by
  have e3 : contractionQuad S s.slope h.tail =
      (∑ l : Fin n, (C (s.slope h.tail h.tail l) : Poly n) * X h.tail * X l) +
        ∑ i ∈ visSupport n k, ∑ l : Fin n, (C (s.slope i h.tail l) : Poly n) * X i * X l := by
    unfold contractionQuad
    rw [h.support_eq, Finset.sum_insert h.tail_notMem]
  have h1 : ∑ l : Fin n, (C (s.slope h.tail h.tail l) : Poly n) * X h.tail * X l = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    have h0 : s.slope h.tail h.tail l = 0 := by
      have := s.slope_skew h.tail h.tail l
      linarith
    rw [h0, C_0, zero_mul, zero_mul]
  rw [e3]
  rw [h1, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiv := h.visible_of_mem_vis hi
  rw [Finset.sum_eq_single h.tail]
  · rw [s.slope_skew i h.tail h.tail, map_neg]
    ring
  · intro l _ hl
    have hlv : l.val < n - 1 := by
      by_contra hc
      exact hl (h.eq_tail_of_not_visible hc)
    rw [s.slope_skew i h.tail l, h.slope_tail_visible hiv hlv, neg_zero, C_0, zero_mul, zero_mul]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

omit h in
theorem tail_notMem_vars (j t : Fin n) (ht : t ∉ visSupport n k) :
    t ∉ (contractionQuad (visSupport n k) (s.visSlope k) j).vars := by
  have hmem : contractionQuad (visSupport n k) (s.visSlope k) j ∈
      supported ℝ (visSupport n k : Set (Fin n)) := by
    unfold contractionQuad
    refine Subalgebra.sum_mem _ fun i hi => Subalgebra.sum_mem _ fun l _ => ?_
    by_cases hl : l ∈ visSupport n k
    · refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
      · exact Subalgebra.algebraMap_mem _ _
      · exact X_mem_supported.mpr (Finset.mem_coe.mpr hi)
      · exact X_mem_supported.mpr (Finset.mem_coe.mpr hl)
    · simp [visSlope, hl]
  intro hc
  exact ht (Finset.mem_coe.mp (mem_supported.mp hmem (Finset.mem_coe.mpr hc)))

/-- **§4, support columns**: `q_j = 0` for every `j ∈ S`. -/
theorem contractionQuad_eq_zero_of_mem (j : Fin n) (hj : j ∈ S) :
    contractionQuad S s.slope j = 0 := by
  have hall := OutsideColumns.support_quad_zero_of_cubic (visSupport n k) h.tail
    h.tail_notMem (contractionQuad (visSupport n k) (s.visSlope k))
    (contractionQuad S s.slope) (fun i => s.slope h.tail i h.tail)
    (fun i _ => tail_notMem_vars i h.tail h.tail_notMem)
    (fun i hi => h.contractionQuad_vis hi)
    h.contractionQuad_tail
    (InnerContractions.sum_X_mul_contractionQuad_eq_zero (visSupport n k) (s.visSlope k)
      (fun a b l => by
        unfold visSlope
        split_ifs
        · exact s.slope_skew a b l
        · simp))
    (fun i hi => by
      rw [← h.support_eq]
      exact h.cubic (h.visible_of_mem_vis hi))
  rw [h.support_eq] at hj
  exact hall j hj

/-! ## The outside columns: `q_j = 0` for `j ∉ S` -/

omit h in
private theorem transport_eq (p : PhasePoly n ℝ) :
    symbolTransport p = poissonBracket symbolL0 p := by
  simp [symbolTransport_apply, poissonBracket, pderiv_inr_symbolL0, pderiv_inl_symbolL0]

omit h in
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

omit h in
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

omit h in
/-- Order and first-order symbol of `∑_{a ∈ B} F_a D_a + ψ`. -/
theorem orderSymbol_sum_vectorFields (f : Fin n → Poly n) (i₀ : Fin n) (B : Finset (Fin n))
    (F : Fin n → Poly n) (ψ : Poly n) :
    opOrder ((∑ a ∈ B, M (F a) * D f a) + M ψ) ≤ 1 ∧
      orderSymbol 1 ((∑ a ∈ B, M (F a) * D f a) + M ψ) =
        ∑ a ∈ B, rename Sum.inl (F a) * X (Sum.inr a) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have h0 := orderSymbol_covariantVectorField f 0 ψ i₀
    simpa [M_zero] using h0
  | insert a B ha ih =>
    have h1 := orderSymbol_covariantVectorField f (F a) 0 a
    rw [M_zero, add_zero] at h1
    have e : (∑ b ∈ insert a B, M (F b) * D f b) + M ψ =
        M (F a) * D f a + ((∑ b ∈ B, M (F b) * D f b) + M ψ) := by
      rw [Finset.sum_insert ha, add_assoc]
    rw [e, Finset.sum_insert ha, map_add, h1.2, ih.2]
    exact ⟨opOrder_add_le_of_le h1.1 ih.1, rfl⟩

theorem outsideK3_mem : s.outsideK3 k ∈ s.algebra := by
  have hK := h.K_mem
  have hL := s.generator_mem
  have hk3 : ⁅⁅s.generator, SupportBracket.K s.drift S⁆, SupportBracket.K s.drift S⁆ -
      (2 : ℝ) • ⁅s.generator, SupportBracket.K s.drift S⁆ ∈ s.algebra :=
    s.algebra.sub_mem (s.algebra.lie_mem (s.algebra.lie_mem hL hK) hK)
      (s.algebra.smul_mem _ (s.algebra.lie_mem hL hK))
  unfold generator at hk3
  rw [SupportBracket.K3_eq] at hk3
  have e : ∑ a, M (SupportBracket.coef s.drift S a) * D s.drift a =
      ∑ a ∈ (S)ᶜ, M (SupportBracket.F s.drift S a) * D s.drift a := by
    rw [← Finset.sum_add_sum_compl S, Finset.sum_eq_zero, zero_add]
    · refine Finset.sum_congr rfl fun a ha => ?_
      unfold SupportBracket.coef
      rw [ite_eq_right (Finset.mem_compl.mp ha)]
    · intro a ha
      unfold SupportBracket.coef
      rw [ite_eq_left ha, h.B_eq a, h.contractionQuad_eq_zero_of_mem a ha, add_zero,
        eulerS_linear (s := s) (k := k) a, sub_self, M_zero, zero_mul]
  rw [e] at hk3
  exact hk3

/-- The operators `W_d ∈ E` have order `≤ d + 1` with the symbols `outsideSymbols`. -/
theorem outside_iterate_symbol (j : ℕ) :
    opOrder (QuadraticWeylGrowth.iterates s.generator (s.outsideK3 k) j) ≤ j + 3 ∧
      orderSymbol (j + 3) (QuadraticWeylGrowth.iterates s.generator (s.outsideK3 k) j) =
        OutsideColumns.outsideSymbols (s.outsideSymbolW1 k) j := by
  obtain ⟨hK, hsK⟩ := orderSymbol_sum_vectorFields s.drift h.tail (S)ᶜ
    (SupportBracket.F s.drift S) (SupportBracket.psi s.drift s.eta S)
  have hsym : orderSymbol 1 (s.outsideK3 k) =
      ∑ a ∈ (S)ᶜ, symbolU 0 (s.outsideLinear k a) (LastContraction.hessF S s.slope a) a := by
    rw [show s.outsideK3 k = (∑ a ∈ (S)ᶜ, M (SupportBracket.F s.drift S a) * D s.drift a) +
      M (SupportBracket.psi s.drift s.eta S) from rfl, hsK]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LastContraction.rename_F_eq_quadPoly s.drift S s.intercept s.slope h.omega_eq_affineEntry a]
    rfl
  refine iterate_symbol s.drift s.eta (s.outsideK3 k) hK _ (s.outsideSymbolW1 k) ?_ rfl
    (fun _ => rfl) j
  rw [hsym]
  exact (OutsideColumns.outsideW1_eq _ _ _ _).symm

theorem hessF_supported (j : Fin n) (hj : j ∉ S) :
    OutsideColumns.Supported S (LastContraction.hessF S s.slope j) := by
  intro i l hout
  simp only [LastContraction.hessF, Matrix.of_apply]
  rw [h.hessB_eq_zero (visible_of_notMem hj) i l hout, mul_zero]

/-- **§4, outside columns**: `q_j = 0` for every `j ∉ S`, by finite dimensionality. -/
theorem contractionQuad_eq_zero_of_notMem (j : Fin n) (hj : j ∉ S) :
    contractionQuad S s.slope j = 0 := by
  by_contra hne
  have hsym : ∀ d, OutsideColumns.outsideSymbols (s.outsideSymbolW1 k) d ≠ 0 := by
    intro d hz
    exact hne (OutsideColumns.outside_quad_zero_of_symbol_zero S (fun _ => 0)
      (s.outsideLinear k) s.slope h.hessF_supported hz j hj)
  refine not_finite_of_iterates s.generator (s.outsideK3 k) s.algebra s.generator_mem
    h.outsideK3_mem (fun d => ?_) h.he.1
  obtain ⟨ho, hs⟩ := h.outside_iterate_symbol d
  exact opOrder_eq_of_orderSymbol_ne_zero ho (by rw [hs]; exact hsym d)

/-- **§4**: all support contractions vanish. -/
theorem supportContractionsVanish : s.SupportContractionsVanish k := by
  intro j
  by_cases hj : j ∈ S
  · exact h.contractionQuad_eq_zero_of_mem j hj
  · exact h.contractionQuad_eq_zero_of_notMem j hj

end WithTailHyp

/-- Rank pair `(k, 1)`: Ω is constant, by the last-coefficient criterion. -/
theorem omegaConstant_of_tailCriterion {s : OperatorSystem n} (hn : 2 ≤ n) (he : s.Eligible)
    (hs : s.Normalized) {k : ℕ} (hk : k ≤ n - 1) (hcan : s.Canonical k 1)
    (hrank : s.quadraticRank = k + 1) (htail : s.TailCriterion) : s.OmegaConstant :=
  omegaConstant_of_contractions hn he hs hk hcan hrank htail
    (WithTailHyp.supportContractionsVanish ⟨hn, he, hs, hk, hcan, hrank, htail⟩)

end OperatorSystem

/-- `WithTailContractions` holds for the systems satisfying `TailCriterion`. -/
theorem withTailContractions_of_criterion {n : ℕ} (htail : WithTailCriterion n) :
    WithTailContractions n :=
  fun s _ hn he hs hk hcan hrank =>
    OperatorSystem.WithTailHyp.supportContractionsVanish
      ⟨hn, he, hs, hk, hcan, hrank, htail s hn he hs⟩

/-- If the support contains the last coordinate, the curvature is constant. -/
theorem withTail_of_criterion {n : ℕ} (htail : WithTailCriterion n)
    {s : OperatorSystem n} {k : ℕ} (hn : 2 ≤ n) (he : s.Eligible)
    (hs : s.Normalized) (hk : k ≤ n - 1)
    (hcan : s.Canonical k 1)
    (hrank : s.quadraticRank = k + 1) :
    s.OmegaConstant :=
  withTail htail (withTailContractions_of_criterion htail) hn he hs hk hcan hrank

end

end MitterLean.CorankOnePolynomial
