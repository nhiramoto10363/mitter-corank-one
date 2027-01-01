module

public import MitterLean.Support.LastContraction
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

/-!
# Cubic obstruction on the visible support

The Euler commutator produces a multiplier whose cubic component must
vanish. This is the operator part of the internal sum-of-squares argument.
-/

namespace MitterLean.CubicContraction

open MvPolynomial PolyWeyl.WeylAlgebra MitterLean.SupportSymbols MitterLean.SupportBracket
open scoped BigOperators

noncomputable section

/-! ## The operator `[K, [L₀, g]]` -/

section Operator

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [Field R] [CharZero R]

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem M_neg (g : MvPolynomial σ R) : M (-g) = -M g := by
  simpa [M_zero] using M_sub 0 g

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem sub_mul' (A P Q : PolyWeyl.WeylAlgebra σ R) : (A - P) * Q = A * Q - P * Q := by
  have h : (A - P) * Q + P * Q = A * Q := by rw [← add_mul, sub_add_cancel]
  rw [← h]
  abel

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
theorem eulerS_zero (S : Finset σ) : eulerS S (0 : MvPolynomial σ R) = 0 := by
  unfold eulerS
  simp

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
theorem eulerS_sum {ι : Type*} (S : Finset σ) (s : Finset ι) (g : ι → MvPolynomial σ R) :
    eulerS S (∑ a ∈ s, g a) = ∑ a ∈ s, eulerS S (g a) := by
  unfold eulerS
  simp_rw [map_sum, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
/-- `E_S` is a derivation: `E_S (g h) = (E_S g) h + g (E_S h)`. -/
theorem eulerS_mul (S : Finset σ) (g h : MvPolynomial σ R) :
    eulerS S (g * h) = eulerS S g * h + g * eulerS S h := by
  unfold eulerS
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mul]
  ring

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
theorem eulerS_C (S : Finset σ) (r : R) : eulerS S (C r : MvPolynomial σ R) = 0 := by
  unfold eulerS
  simp

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
theorem eulerS_X (S : Finset σ) {i : σ} (hi : i ∈ S) :
    eulerS S (X i : MvPolynomial σ R) = X i := by
  unfold eulerS
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [pderiv_X_self, mul_one]
  · intro b _ hb
    rw [pderiv_X_of_ne hb.symm, mul_zero]

/-- **`[K, [L₀, g]]` with no hypothesis on `g`**:
`[K, [L₀, g]] = ∑_a (E_S ∂_a g - 1_{a ∈ S} ∂_a g) D_a - ∑_a (∂_a g) B_a + ½ E_S Δ g`. -/
theorem lie_K_lie_L₀_M (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ)
    (g : MvPolynomial σ R) :
    ⁅K f S, ⁅L₀ f η, M g⁆⁆ =
      (∑ a, M (eulerS S (pderiv a g) - (if a ∈ S then pderiv a g else 0)) * D f a) -
        M (∑ a, pderiv a g * B f S a) +
        (2⁻¹ : R) • M (eulerS S (∑ a, pderiv a (pderiv a g))) := by
  have h0 : ⁅K f S, M (∑ a, pderiv a (pderiv a g))⁆ =
      M (eulerS S (∑ a, pderiv a (pderiv a g))) := by
    rw [← lie_skew, lie_M_K, neg_neg]
  have hterm : ∀ a, ⁅K f S, M (pderiv a g) * D f a⁆ =
      M (eulerS S (pderiv a g) - (if a ∈ S then pderiv a g else 0)) * D f a -
        M (pderiv a g * B f S a) := by
    intro a
    rw [← lie_skew, lie_MD_K]
    by_cases h : a ∈ S
    · simp only [ite_eq_left h, M_sub, sub_mul']
      abel
    · simp only [ite_eq_right h, sub_zero]
      abel
  rw [lemma_2_14_0, lie_add, lie_sum, lie_smul, h0]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← M_sum]

/-- **`G = [K, [L₀, g]]` for `g` quadratic in the visible variables** (step A3): if `∂_a g = 0`
for `a ∉ S` and `E_S g = 2 g`, then the first-order terms cancel (Euler's identity) and
`[K, [L₀, g]] = -∑_{b ∈ S} (∂_b g) B_b`, a function. -/
theorem G_eq_of_visible_quadratic (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R)
    (S : Finset σ) (g : MvPolynomial σ R)
    (hS : ∀ a ∉ S, pderiv a g = 0) (hE : eulerS S g = (2 : R) • g) :
    ⁅K f S, ⁅L₀ f η, M g⁆⁆ = M (-∑ b ∈ S, pderiv b g * B f S b) := by
  have h1 : ∀ a ∈ S, eulerS S (pderiv a g) = pderiv a g := by
    intro a ha
    have h := pderiv_eulerS S g a
    rw [hE, ite_eq_left ha, Derivation.map_smul, two_smul] at h
    linear_combination -h
  have h2 : ∀ a, eulerS S (pderiv a (pderiv a g)) = 0 := by
    intro a
    by_cases ha : a ∈ S
    · have h := pderiv_eulerS S (pderiv a g) a
      rw [h1 a ha, ite_eq_left ha] at h
      linear_combination -h
    · rw [hS a ha, map_zero, eulerS_zero]
  have hD : (∑ a, M (eulerS S (pderiv a g) - (if a ∈ S then pderiv a g else 0)) * D f a) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a ∈ S
    · rw [ite_eq_left ha, h1 a ha, sub_self, M_zero, zero_mul]
    · rw [ite_eq_right ha, hS a ha, eulerS_zero, sub_zero, M_zero, zero_mul]
  have hsum : (∑ a, pderiv a g * B f S a) = ∑ b ∈ S, pderiv b g * B f S b := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro a _ ha
    rw [hS a ha, zero_mul]
  rw [lie_K_lie_L₀_M, eulerS_sum]
  simp_rw [h2]
  rw [Finset.sum_const_zero, M_zero, smul_zero, add_zero, hD, zero_sub, hsum, M_neg]

end Operator

/-! ## The quadratic contraction `q_j` -/

section Quad

variable {n : ℕ} {R : Type*} [Field R] [CharZero R]

omit [CharZero R] in
/-- If the slopes `T i j k` (`i ∈ S`) vanish for `k ∉ S`, then `q_j` is a sum over `S × S`. -/
theorem contractionQuad_eq_visible (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R)
    (j : Fin n) (h_indep : ∀ i ∈ S, ∀ k ∉ S, T i j k = 0) :
    contractionQuad S T j = ∑ i ∈ S, ∑ k ∈ S, C (T i j k) * X i * X k := by
  unfold contractionQuad
  refine Finset.sum_congr rfl fun i hi => ?_
  symm
  apply Finset.sum_subset (Finset.subset_univ S)
  intro k _ hk
  rw [h_indep i hi k hk, map_zero, zero_mul, zero_mul]

omit [CharZero R] in
/-- `∂_a q_j = 0` for `a ∉ S`. -/
theorem pderiv_contractionQuad_of_not_mem (S : Finset (Fin n))
    (T : Fin n → Fin n → Fin n → R) (j : Fin n)
    (h_indep : ∀ i ∈ S, ∀ k ∉ S, T i j k = 0) :
    ∀ a ∉ S, pderiv a (contractionQuad S T j) = 0 := by
  intro a ha
  rw [contractionQuad_eq_visible S T j h_indep, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hia : i ≠ a := fun e => ha (e ▸ hi)
  have hka : k ≠ a := fun e => ha (e ▸ hk)
  rw [pderiv_mul, pderiv_mul, pderiv_C, pderiv_X_of_ne hia, pderiv_X_of_ne hka]
  ring

omit [CharZero R] in
/-- `E_S q_j = 2 q_j`. -/
theorem eulerS_contractionQuad (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R)
    (j : Fin n) (h_indep : ∀ i ∈ S, ∀ k ∉ S, T i j k = 0) :
    eulerS S (contractionQuad S T j) = (2 : R) • contractionQuad S T j := by
  rw [contractionQuad_eq_visible S T j h_indep, eulerS_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eulerS_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [eulerS_mul, eulerS_mul, eulerS_C, eulerS_X S hi, eulerS_X S hk, two_smul]
  ring

omit [CharZero R] in
/-- **From the degree bound to (3).**  If the function `∑_{b ∈ S} (∂_b q_j) B_b` (minus the
operator `G_j`) has total degree `≤ 2`, its cubic part `∑_{b ∈ S} q_b ∂_b q_j` vanishes. -/
theorem cubic_of_totalDegree_le_two (S : Finset (Fin n)) (c : Fin n → Fin n → R)
    (T : Fin n → Fin n → Fin n → R) (j : Fin n)
    (h_deg : (∑ b ∈ S, pderiv b (contractionQuad S T j) *
      contraction S (fun i l => affineEntry (c i l) (T i l)) b).totalDegree ≤ 2) :
    ∑ b ∈ S, contractionQuad S T b * pderiv b (contractionQuad S T j) = 0 := by
  have hq1 : ∀ b, IsHomogeneous (pderiv b (contractionQuad S T j)) 1 := fun b => by
    simpa using (isHomogeneous_contractionQuad S T j).pderiv (i := b)
  have hlin : ∀ b, IsHomogeneous (∑ i ∈ S, (C (c i b) : MvPolynomial (Fin n) R) * X i) 1 := by
    intro b
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa using (isHomogeneous_C (Fin n) (c i b)).mul (isHomogeneous_X R i)
  have h3 : homogeneousComponent 3 (∑ b ∈ S, pderiv b (contractionQuad S T j) *
      contraction S (fun i l => affineEntry (c i l) (T i l)) b) = 0 :=
    by
      apply homogeneousComponent_eq_zero
      exact lt_of_le_of_lt h_deg (by norm_num)
  rw [map_sum] at h3
  have hterm : ∀ b ∈ S, homogeneousComponent 3 (pderiv b (contractionQuad S T j) *
      contraction S (fun i l => affineEntry (c i l) (T i l)) b) =
      contractionQuad S T b * pderiv b (contractionQuad S T j) := by
    intro b _
    rw [LastContraction.contraction_eq_linear_add_quad, mul_add, map_add,
      homogeneousComponent_of_isHomogeneous ((hq1 b).mul (hlin b)),
      homogeneousComponent_of_isHomogeneous
        ((hq1 b).mul (isHomogeneous_contractionQuad S T b)),
      ite_eq_right (by norm_num), ite_eq_left (by norm_num), zero_add, mul_comm]
  rw [Finset.sum_congr rfl hterm] at h3
  exact h3

end Quad

/-! ## Membership in `E` and the identity (3) -/

section Membership

variable {n : ℕ} {R : Type*} [Field R] [CharZero R]

/-- **A1–A2**: `q_b ∈ E` for `b ∈ S`, for every Lie subalgebra `E` containing `L₀`, the visible
coordinates `x_i` (`i ∈ S`) and `p₀ = ∑_{i ∈ S} x_i²`, when `Ω` is affine.
`B_b = [D_b, K] - D_b ∈ E`, `B_b⁽¹⁾ ∈ span {x_i : i ∈ S} ⊆ E`, `q_b = B_b - B_b⁽¹⁾`. -/
theorem contractionQuad_mem (f : Fin n → MvPolynomial (Fin n) R) (η : MvPolynomial (Fin n) R)
    (S : Finset (Fin n)) (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (hω : ∀ i l, ω f i l = affineEntry (c i l) (T i l))
    {E : LieSubalgebra R (PolyWeyl.WeylAlgebra (Fin n) R)} (hL : L₀ f η ∈ E)
    (hX : ∀ i ∈ S, M (X i : MvPolynomial (Fin n) R) ∈ E)
    (hp : M (∑ i ∈ S, (X i : MvPolynomial (Fin n) R) ^ 2) ∈ E) :
    ∀ b ∈ S, M (contractionQuad S T b) ∈ E := by
  intro b hb
  have h1 : (1 : PolyWeyl.WeylAlgebra (Fin n) R) ∈ E :=
    one_mem_of_X_mem hL (hX b hb)
  have hK := K_mem f η S hL hp h1
  have hD : D f b ∈ E := D_mem_of_X_mem hL (hX b hb)
  have hB : M (B f S b) ∈ E := by
    have h := lie_D_K f S b
    rw [ite_eq_left hb] at h
    have h' : M (B f S b) = ⁅D f b, K f S⁆ - D f b := by
      rw [h]
      abel
    rw [h']
    exact E.sub_mem (E.lie_mem hD hK) hD
  have hlin : M (∑ i ∈ S, (C (c i b) : MvPolynomial (Fin n) R) * X i) ∈ E := by
    rw [M_sum]
    show _ ∈ E.toSubmodule
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [← smul_eq_C_mul, M_smul]
    exact E.smul_mem _ (hX i hi)
  have hq : contractionQuad S T b =
      B f S b - ∑ i ∈ S, (C (c i b) : MvPolynomial (Fin n) R) * X i := by
    rw [LastContraction.B_eq_contraction f S c T hω b, LastContraction.contraction_eq_linear_add_quad]
    ring
  rw [hq, M_sub]
  exact E.sub_mem hB hlin

/-- **`G_j ∈ E` as a function** (step A3): for `j ∈ S`,
`-∑_{b ∈ S} (∂_b q_j) B_b = [K, [L₀, q_j]] ∈ E`. -/
theorem G_mem (f : Fin n → MvPolynomial (Fin n) R) (η : MvPolynomial (Fin n) R)
    (S : Finset (Fin n)) (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (hω : ∀ i l, ω f i l = affineEntry (c i l) (T i l))
    (h_indep : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∉ S, T i j k = 0)
    {E : LieSubalgebra R (PolyWeyl.WeylAlgebra (Fin n) R)} (hL : L₀ f η ∈ E)
    (hX : ∀ i ∈ S, M (X i : MvPolynomial (Fin n) R) ∈ E)
    (hp : M (∑ i ∈ S, (X i : MvPolynomial (Fin n) R) ^ 2) ∈ E) :
    ∀ j ∈ S, M (-∑ b ∈ S, pderiv b (contractionQuad S T j) * B f S b) ∈ E := by
  intro j hj
  have h1 : (1 : PolyWeyl.WeylAlgebra (Fin n) R) ∈ E :=
    one_mem_of_X_mem hL (hX j hj)
  have hK := K_mem f η S hL hp h1
  have hind : ∀ i ∈ S, ∀ k ∉ S, T i j k = 0 := fun i hi k hk => h_indep i hi j hj k hk
  rw [← G_eq_of_visible_quadratic f η S _ (pderiv_contractionQuad_of_not_mem S T j hind)
    (eulerS_contractionQuad S T j hind)]
  exact E.lie_mem hK (E.lie_mem hL (contractionQuad_mem f η S c T hω hL hX hp j hj))

/-- **Equation (3) as a theorem.**  Let `Ω` be affine with the visible block independent of the
variables outside `S`, and let `E` be a Lie subalgebra containing `L₀`, `x_i` (`i ∈ S`) and
`p₀ = ∑_{i ∈ S} x_i²`, in which every function has total degree `≤ 2` (the degree bound; a
hypothesis here).  Then `∑_{b ∈ S} q_b ∂_b q_j = 0` for every `j ∈ S`. -/
theorem visible_cubic_of_degree_bound (f : Fin n → MvPolynomial (Fin n) R)
    (η : MvPolynomial (Fin n) R)
    (S : Finset (Fin n)) (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (hω : ∀ i l, ω f i l = affineEntry (c i l) (T i l))
    (h_indep : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∉ S, T i j k = 0)
    {E : LieSubalgebra R (PolyWeyl.WeylAlgebra (Fin n) R)} (hL : L₀ f η ∈ E)
    (hX : ∀ i ∈ S, M (X i : MvPolynomial (Fin n) R) ∈ E)
    (hp : M (∑ i ∈ S, (X i : MvPolynomial (Fin n) R) ^ 2) ∈ E)
    (h_deg : ∀ g : MvPolynomial (Fin n) R, M g ∈ E → g.totalDegree ≤ 2) :
    ∀ j ∈ S, ∑ b ∈ S, contractionQuad S T b * pderiv b (contractionQuad S T j) = 0 := by
  intro j hj
  have hd := h_deg _ (G_mem f η S c T hω h_indep hL hX hp j hj)
  rw [totalDegree_neg] at hd
  apply cubic_of_totalDegree_le_two S c T j
  have e : (∑ b ∈ S, pderiv b (contractionQuad S T j) *
      contraction S (fun i l => affineEntry (c i l) (T i l)) b) =
      ∑ b ∈ S, pderiv b (contractionQuad S T j) * B f S b :=
    Finset.sum_congr rfl fun b _ => by rw [LastContraction.B_eq_contraction f S c T hω b]
  rw [e]
  exact hd

end Membership

/-! ## Composition: `Ω` constant without (3) as a hypothesis -/

section Composition

variable {n : ℕ}

private theorem h_cubic_form (S : Finset (Fin n)) (c : Fin n → Fin n → ℝ)
    (T : Fin n → Fin n → Fin n → ℝ)
    (h : ∀ j ∈ S, ∑ b ∈ S, contractionQuad S T b * pderiv b (contractionQuad S T j) = 0) :
    ∀ j ∈ S, ∑ b ∈ S,
      homogeneousComponent 2 (contraction S (fun i l => affineEntry (c i l) (T i l)) b) *
        pderiv b (homogeneousComponent 2
          (contraction S (fun i l => affineEntry (c i l) (T i l)) j)) = 0 := by
  simp only [homogeneousComponent_two_contraction]
  exact h

/-- **A1–A5 with (3) derived.**  Over `ℝ`, for a polynomial drift `f` whose `Ω` is affine with
the visible block independent of the variables outside `S`, `|Sᶜ| ≤ 1`, and a Lie subalgebra `E`
containing `L₀`, `x_i` (`i ∈ S`), `p₀ = ∑_{i ∈ S} x_i²`: if every function in `E` has total
degree `≤ 2` and, for each tail index `j ∉ S`, some candidate symbol `w_m` built from `Hess F_j`
vanishes, then all slopes vanish and `Ω` is constant.  Antisymmetry and the cyclic condition are
those of `ω f`; (3) is `visible_cubic_of_degree_bound`. -/
theorem affine_omega_constant_of_degree_bound_and_symbol_vanish
    (f : Fin n → MvPolynomial (Fin n) ℝ) (η : MvPolynomial (Fin n) ℝ)
    (S : Finset (Fin n)) (c : Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ)
    (hω : ∀ i l, ω f i l = affineEntry (c i l) (T i l))
    (h_indep : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∉ S, T i j k = 0)
    {E : LieSubalgebra ℝ (PolyWeyl.WeylAlgebra (Fin n) ℝ)} (hL : L₀ f η ∈ E)
    (hX : ∀ i ∈ S, M (X i : MvPolynomial (Fin n) ℝ) ∈ E)
    (hp : M (∑ i ∈ S, (X i : MvPolynomial (Fin n) ℝ) ^ 2) ∈ E)
    (h_deg : ∀ g : MvPolynomial (Fin n) ℝ, M g ∈ E → g.totalDegree ≤ 2)
    (h_sym : ∀ j ∉ S, ∃ k, SymbolEigenline.wSeq (LastContraction.hessF S T j) j k = 0)
    (h_comp : (Finset.univ \ S).card ≤ 1) :
    (∀ i j k, T i j k = 0) ∧ (∀ i j, affineEntry (c i j) (T i j) = C (c i j)) :=
  LastContraction.affine_omega_constant_of_visible_cubic_and_symbol_vanish S c T
    (fun i j => by rw [← hω, ← hω, ω_antisymm])
    (fun i j k => by rw [← hω, ← hω, ← hω]; exact ω_cyclic f k i j)
    (h_cubic_form S c T (visible_cubic_of_degree_bound f η S c T hω h_indep hL hX hp h_deg))
    h_sym h_comp

/-- The same with the tail contraction `q_j = 0` (`j ∉ S`) as the hypothesis for A4–A5. -/
theorem affine_omega_constant_of_degree_bound_and_tail
    (f : Fin n → MvPolynomial (Fin n) ℝ) (η : MvPolynomial (Fin n) ℝ)
    (S : Finset (Fin n)) (c : Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ)
    (hω : ∀ i l, ω f i l = affineEntry (c i l) (T i l))
    (h_indep : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∉ S, T i j k = 0)
    {E : LieSubalgebra ℝ (PolyWeyl.WeylAlgebra (Fin n) ℝ)} (hL : L₀ f η ∈ E)
    (hX : ∀ i ∈ S, M (X i : MvPolynomial (Fin n) ℝ) ∈ E)
    (hp : M (∑ i ∈ S, (X i : MvPolynomial (Fin n) ℝ) ^ 2) ∈ E)
    (h_deg : ∀ g : MvPolynomial (Fin n) ℝ, M g ∈ E → g.totalDegree ≤ 2)
    (h_tail : ∀ j ∉ S, contractionQuad S T j = 0)
    (h_comp : (Finset.univ \ S).card ≤ 1) :
    (∀ i j k, T i j k = 0) ∧ (∀ i j, affineEntry (c i j) (T i j) = C (c i j)) :=
  InnerContractions.affine_omega_constant_of_visible_cubic_and_tail S c T
    (fun i j => by rw [← hω, ← hω, ω_antisymm])
    (fun i j k => by rw [← hω, ← hω, ← hω]; exact ω_cyclic f k i j)
    (h_cubic_form S c T (visible_cubic_of_degree_bound f η S c T hω h_indep hL hX hp h_deg))
    (fun j hj => by rw [homogeneousComponent_two_contraction, h_tail j hj])
    h_comp

end Composition

/-! ## Example: the cubic part of `G` is not identically zero -/

section Example

/-- `n = 2`, `S = {0, 1}`, drift `f = (0, x₀²)` (so `ω₀₁ = 2 x₀`), `g = x₀²` (`= ½ q₁`): the
hypotheses of `G_eq_of_visible_quadratic` hold and `[K, [L₀, g]] = 4 x₀² x₁`, a cubic function.
So the degree bound in `visible_cubic_of_degree_bound` is a real restriction. -/
theorem ex_G_cubic (η : MvPolynomial (Fin 2) ℚ) :
    ⁅K (![0, X 0 * X 0] : Fin 2 → MvPolynomial (Fin 2) ℚ) Finset.univ,
        ⁅L₀ (![0, X 0 * X 0] : Fin 2 → MvPolynomial (Fin 2) ℚ) η,
          M (X 0 * X 0 : MvPolynomial (Fin 2) ℚ)⁆⁆ =
      M (C 4 * (X 0 * X 0 * X 1)) := by
  have h4 : (C 4 : MvPolynomial (Fin 2) ℚ) = 4 := map_ofNat C 4
  have h2 : (C 2 : MvPolynomial (Fin 2) ℚ) = 2 := map_ofNat C 2
  rw [G_eq_of_visible_quadratic _ η Finset.univ _ (fun a ha => absurd (Finset.mem_univ a) ha)]
  · congr 1
    simp [B, ω, pderiv_X, Fin.sum_univ_two, h4]
    ring
  · simp [eulerS, pderiv_X, Fin.sum_univ_two, smul_eq_C_mul, h2]
    ring

end Example

end

end MitterLean.CubicContraction
