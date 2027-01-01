module

public import MitterLean.Support.ComplementBrackets

@[expose] public section

/-!
# First-order operator from the Euler commutator

The second-order terms cancel in the adjusted double commutator with the
Euler operator. Its remaining coefficient is used for the growth test.
-/

namespace MitterLean.SupportBracket

open MvPolynomial PolyWeyl.WeylAlgebra
open scoped BigOperators

noncomputable section

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [Field R] [CharZero R]

/-- The partial Euler operator `E_S g = ∑_{i ∈ S} x_i ∂_i g`. -/
def eulerS (S : Finset σ) (g : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ i ∈ S, X i * pderiv i g

/-- `K = ∑_{i ∈ S} x_i D_i`. -/
def K (f : σ → MvPolynomial σ R) (S : Finset σ) : PolyWeyl.WeylAlgebra σ R :=
  ∑ i ∈ S, M (X i) * D f i

/-- `B_a = ∑_{i ∈ S} x_i ω_{ia}`. -/
def B (f : σ → MvPolynomial σ R) (S : Finset σ) (a : σ) : MvPolynomial σ R :=
  ∑ i ∈ S, X i * ω f i a

/-- The zeroth-order part `φ = ½ (∑_a ∂_a B_a + E_S η)` of `K₁ = [L₀, K]`. -/
def phi (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ) : MvPolynomial σ R :=
  (2⁻¹ : R) • ((∑ a, pderiv a (B f S a)) + eulerS S η)

/-- `F_a = -(E_S + 2) B_a`, the coefficient of `D_a` in `K₃` for `a ∉ S`. -/
def F (f : σ → MvPolynomial σ R) (S : Finset σ) (a : σ) : MvPolynomial σ R :=
  -(eulerS S (B f S a) + (2 : R) • B f S a)

/-- The coefficient of `D_a` in `K₃`, with no hypothesis on `ω`. -/
def coef (f : σ → MvPolynomial σ R) (S : Finset σ) (a : σ) : MvPolynomial σ R :=
  if a ∈ S then B f S a - eulerS S (B f S a) else F f S a

/-- The zeroth-order part `ψ = ∑_{a ∈ S} ∂_a B_a + ∑_a B_a² - (E_S + 2) φ` of `K₃`. -/
def psi (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ) : MvPolynomial σ R :=
  (∑ a ∈ S, pderiv a (B f S a)) + (∑ a, B f S a ^ 2) -
    (eulerS S (phi f η S) + (2 : R) • phi f η S)

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem lie_mul_right (A P Q : PolyWeyl.WeylAlgebra σ R) :
    ⁅A, P * Q⁆ = ⁅A, P⁆ * Q + P * ⁅A, Q⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem M_neg (g : MvPolynomial σ R) : M (-g) = -M g := by
  simpa [M_zero] using M_sub 0 g

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem neg_mul' (A P : PolyWeyl.WeylAlgebra σ R) : -A * P = -(A * P) := by
  rw [eq_neg_iff_add_eq_zero, ← add_mul, neg_add_cancel, zero_mul]

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem sub_mul' (A P Q : PolyWeyl.WeylAlgebra σ R) : (A - P) * Q = A * Q - P * Q := by
  rw [sub_eq_add_neg, add_mul, neg_mul', ← sub_eq_add_neg]

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem mul_neg' (A P : PolyWeyl.WeylAlgebra σ R) : A * -P = -(A * P) := by
  rw [eq_neg_iff_add_eq_zero, ← mul_add, neg_add_cancel, mul_zero]

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem lie_M_D (f : σ → MvPolynomial σ R) (g : MvPolynomial σ R) (i : σ) :
    ⁅M g, D f i⁆ = -M (pderiv i g) := by
  rw [← lie_skew, lie_D_M]

omit [Fintype σ] [CharZero R] in
/-- Equation (2): `[D_a, K] = 1_{a ∈ S} D_a + B_a`. -/
theorem lie_D_K (f : σ → MvPolynomial σ R) (S : Finset σ) (a : σ) :
    ⁅D f a, K f S⁆ = (if a ∈ S then D f a else 0) + M (B f S a) := by
  unfold K B
  rw [lie_sum]
  simp_rw [lie_mul_right, lie_D_M, lie_D_D, ← M_mul]
  rw [Finset.sum_add_distrib, M_sum]
  congr 1
  by_cases h : a ∈ S
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem a h]
    · rw [pderiv_X_self, M_one, one_mul]
    · intro i _ hia
      rw [pderiv_X_of_ne hia, M_zero, zero_mul]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i hi
    have hia : i ≠ a := fun e => h (e ▸ hi)
    rw [pderiv_X_of_ne hia, M_zero, zero_mul]

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
/-- `[g, K] = -E_S g`. -/
theorem lie_M_K (f : σ → MvPolynomial σ R) (S : Finset σ) (g : MvPolynomial σ R) :
    ⁅M g, K f S⁆ = -M (eulerS S g) := by
  unfold K eulerS
  rw [lie_sum, M_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [lie_mul_right, lie_M_M, zero_mul, zero_add, lie_M_D, M_mul, mul_neg']

omit [Fintype σ] [CharZero R] in
/-- `[D_a², K] = 2·1_{a ∈ S} D_a² + 2 B_a D_a + ∂_a B_a`. -/
theorem lie_D_sq_K (f : σ → MvPolynomial σ R) (S : Finset σ) (a : σ) :
    ⁅D f a ^ 2, K f S⁆ =
      (2 : R) • ((if a ∈ S then D f a ^ 2 else 0) + M (B f S a) * D f a) +
        M (pderiv a (B f S a)) := by
  have hc : D f a * M (B f S a) = M (B f S a) * D f a + M (pderiv a (B f S a)) := by
    rw [← lie_D_M, Ring.lie_def]
    abel
  rw [sq, lemma_2_13_1, lie_D_K, mul_add, add_mul, hc]
  by_cases h : a ∈ S
  · simp only [ite_eq_left h, two_smul]
    abel
  · simp only [ite_eq_right h, two_smul, mul_zero, zero_mul]
    abel

/-- `K₁ = [L₀, K] = ∑_{a ∈ S} D_a² + ∑_a B_a D_a + φ`. -/
theorem lie_L₀_K (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ) :
    ⁅L₀ f η, K f S⁆ =
      (∑ a, ((if a ∈ S then D f a ^ 2 else 0) + M (B f S a) * D f a)) + M (phi f η S) := by
  have hinv : (2⁻¹ : R) * (2 : R) = 1 := inv_mul_cancel₀ (by norm_num)
  unfold L₀ phi
  rw [smul_lie, sub_lie, sum_lie, lie_M_K]
  simp_rw [lie_D_sq_K]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, sub_neg_eq_add, smul_add, smul_add,
    smul_smul, hinv, one_smul, M_smul, M_add, M_sum, smul_add, add_assoc]

omit [Fintype σ] [CharZero R] in
/-- `[g D_a, K] = 1_{a ∈ S} g D_a + g B_a - (E_S g) D_a`. -/
theorem lie_MD_K (f : σ → MvPolynomial σ R) (S : Finset σ) (g : MvPolynomial σ R) (a : σ) :
    ⁅M g * D f a, K f S⁆ =
      (if a ∈ S then M g * D f a else 0) + M (g * B f S a) - M (eulerS S g) * D f a := by
  rw [lemma_2_13_1, lie_D_K, lie_M_K, M_mul, neg_mul', mul_add]
  by_cases h : a ∈ S
  · simp only [ite_eq_left h]
    abel
  · simp only [ite_eq_right h, mul_zero]
    abel

omit [Fintype σ] [CharZero R] in
private theorem K3_term (f : σ → MvPolynomial σ R) (S : Finset σ) (a : σ) :
    ⁅(if a ∈ S then D f a ^ 2 else 0) + M (B f S a) * D f a, K f S⁆ -
        (2 : R) • ((if a ∈ S then D f a ^ 2 else 0) + M (B f S a) * D f a) =
      M (coef f S a) * D f a +
        M ((if a ∈ S then pderiv a (B f S a) else 0) + B f S a ^ 2) := by
  rw [add_lie, lie_MD_K]
  unfold coef F
  by_cases h : a ∈ S
  · simp only [ite_eq_left h, lie_D_sq_K]
    simp only [M_add, M_sub, sq, M_mul, sub_mul', two_smul]
    abel
  · simp only [ite_eq_right h, zero_lie, M_add, M_neg, sq, M_mul, M_zero, neg_mul', add_mul, two_smul]
    abel

/-- **`K₃` with no hypothesis on `ω`**:
`[K₁, K] - 2 K₁ = ∑_a c_a D_a + ψ`, `c_a = B_a - E_S B_a` (`a ∈ S`), `c_a = -(E_S + 2) B_a`
(`a ∉ S`). -/
theorem K3_eq (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ) :
    ⁅⁅L₀ f η, K f S⁆, K f S⁆ - (2 : R) • ⁅L₀ f η, K f S⁆ =
      (∑ a, M (coef f S a) * D f a) + M (psi f η S) := by
  have hsum : (∑ a, M ((if a ∈ S then pderiv a (B f S a) else 0) + B f S a ^ 2)) =
      M ((∑ a ∈ S, pderiv a (B f S a)) + ∑ a, B f S a ^ 2) := by
    rw [← M_sum, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  rw [lie_L₀_K, add_lie, sum_lie, lie_M_K, smul_add, Finset.smul_sum]
  have hre : ∀ (X1 X2 Y Z : PolyWeyl.WeylAlgebra σ R), X1 + Y - (X2 + Z) = (X1 - X2) + (Y - Z) := by
    intros; abel
  rw [hre, ← Finset.sum_sub_distrib]
  simp_rw [K3_term]
  rw [Finset.sum_add_distrib, hsum, add_assoc]
  congr 1
  unfold psi
  rw [M_sub, M_add (eulerS S (phi f η S)), M_smul]
  abel

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
/-- If `ω_{ia}` is constant for all `i ∈ S`, then `B_a` is linear in the visible variables:
`E_S B_a = B_a`. -/
theorem eulerS_B_of_const (f : σ → MvPolynomial σ R) (S : Finset σ) (a : σ)
    (h : ∀ i ∈ S, ∃ c : R, ω f i a = C c) : eulerS S (B f S a) = B f S a := by
  unfold eulerS B
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  rw [map_sum, Finset.sum_eq_single_of_mem j hj]
  · obtain ⟨c, hc⟩ := h j hj
    rw [hc, pderiv_mul, pderiv_C, pderiv_X_self, mul_zero, add_zero, one_mul]
  · intro i hi hij
    obtain ⟨c, hc⟩ := h i hi
    rw [hc, pderiv_mul, pderiv_C, pderiv_X_of_ne hij, mul_zero, add_zero, zero_mul]

/-- **`K₃` when the visible block is constant**: the components `D_a`, `a ∈ S`, vanish and
`K₃ = ∑_{a ∉ S} F_a D_a + ψ` with `F_a = -(E_S + 2) B_a`. -/
theorem K3_of_const (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ)
    (hconst : ∀ a ∈ S, ∀ i ∈ S, ∃ c : R, ω f i a = C c) :
    ⁅⁅L₀ f η, K f S⁆, K f S⁆ - (2 : R) • ⁅L₀ f η, K f S⁆ =
      (∑ a ∈ Sᶜ, M (F f S a) * D f a) + M (psi f η S) := by
  rw [K3_eq]
  congr 1
  rw [← Finset.sum_add_sum_compl S]
  have h1 : (∑ a ∈ S, M (coef f S a) * D f a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    unfold coef
    rw [ite_eq_left ha, eulerS_B_of_const f S a (hconst a ha), sub_self, M_zero, zero_mul]
  rw [h1, zero_add]
  apply Finset.sum_congr rfl
  intro a ha
  unfold coef
  rw [ite_eq_right (Finset.mem_compl.mp ha)]

/-- **Equation (5)**: if the visible block is constant and `n` is the only index outside `S`,
then `K₃ = [K₁, K] - 2 K₁ = F D_n + ψ` with `F = -(E_S + 2) B_n`. -/
theorem K3_of_const_tail (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ)
    (n : σ) (hn : Sᶜ = {n}) (hconst : ∀ a ∈ S, ∀ i ∈ S, ∃ c : R, ω f i a = C c) :
    ⁅⁅L₀ f η, K f S⁆, K f S⁆ - (2 : R) • ⁅L₀ f η, K f S⁆ =
      M (F f S n) * D f n + M (psi f η S) := by
  rw [K3_of_const f η S hconst, hn, Finset.sum_singleton]

/-- Step A1: `K = ½ [L₀, ∑_{i ∈ S} x_i²] - |S|/2`. -/
theorem K_eq_lie_L₀_sq (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ) :
    K f S = (2⁻¹ : R) • ⁅L₀ f η, M (∑ i ∈ S, (X i : MvPolynomial σ R) ^ 2)⁆ -
      ((2⁻¹ : R) * (S.card : R)) • (1 : PolyWeyl.WeylAlgebra σ R) := by
  have hinv : (2⁻¹ : R) * (2 : R) = 1 := inv_mul_cancel₀ (by norm_num)
  have h2 : ∀ j : σ, M (2 * X j : MvPolynomial σ R) * D f j = (2 : R) • (M (X j) * D f j) := by
    intro j
    have : (2 * X j : MvPolynomial σ R) = (2 : R) • X j := by
      rw [Algebra.smul_def, map_ofNat]
    rw [this, M_smul, smul_mul_assoc]
  rw [M_sum, lie_sum]
  simp_rw [lemma_2_14_4, h2]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, smul_add, smul_smul, hinv,
    one_smul, ← Nat.cast_smul_eq_nsmul R, smul_smul]
  unfold K
  abel

/-- `K ∈ E` for every Lie subalgebra containing `L₀`, `∑_{i ∈ S} x_i²` and `1`. -/
theorem K_mem (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ)
    {E : LieSubalgebra R (PolyWeyl.WeylAlgebra σ R)} (hL : L₀ f η ∈ E)
    (hp : M (∑ i ∈ S, (X i : MvPolynomial σ R) ^ 2) ∈ E)
    (h1 : (1 : PolyWeyl.WeylAlgebra σ R) ∈ E) : K f S ∈ E := by
  rw [K_eq_lie_L₀_sq f η S]
  exact E.sub_mem (E.smul_mem _ (E.lie_mem hL hp)) (E.smul_mem _ h1)

/-- `K₃ = F D_n + ψ ∈ E`: the operator of equation (5) lies in every Lie subalgebra
containing `L₀`, `∑_{i ∈ S} x_i²` and `1`, when the visible block is constant. -/
theorem K3_mem (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ)
    (n : σ) (hn : Sᶜ = {n}) (hconst : ∀ a ∈ S, ∀ i ∈ S, ∃ c : R, ω f i a = C c)
    {E : LieSubalgebra R (PolyWeyl.WeylAlgebra σ R)} (hL : L₀ f η ∈ E)
    (hp : M (∑ i ∈ S, (X i : MvPolynomial σ R) ^ 2) ∈ E)
    (h1 : (1 : PolyWeyl.WeylAlgebra σ R) ∈ E) :
    M (F f S n) * D f n + M (psi f η S) ∈ E := by
  have hK := K_mem f η S hL hp h1
  rw [← K3_of_const_tail f η S n hn hconst]
  exact E.sub_mem (E.lie_mem (E.lie_mem hL hK) hK) (E.smul_mem _ (E.lie_mem hL hK))

omit [Fintype σ] [CharZero R] in
/-- `∂_l E_S g = E_S ∂_l g + 1_{l ∈ S} ∂_l g`. -/
theorem pderiv_eulerS (S : Finset σ) (g : MvPolynomial σ R) (l : σ) :
    pderiv l (eulerS S g) = eulerS S (pderiv l g) + (if l ∈ S then pderiv l g else 0) := by
  unfold eulerS
  rw [map_sum]
  simp_rw [pderiv_mul, pderiv_comm l]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  by_cases h : l ∈ S
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem l h]
    · rw [pderiv_X_self, one_mul]
    · intro i _ hil
      rw [pderiv_X_of_ne hil, zero_mul]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i hi
    have hil : i ≠ l := fun e => h (e ▸ hi)
    rw [pderiv_X_of_ne hil, zero_mul]

omit [Fintype σ] [CharZero R] in
/-- If `∂_k ∂_l B_a` is the constant `h`, then
`∂_k ∂_l F_a = -(2 + 1_{k ∈ S} + 1_{l ∈ S}) h`. -/
theorem pderiv_pderiv_F (f : σ → MvPolynomial σ R) (S : Finset σ) (a k l : σ) (h : R)
    (hB : pderiv k (pderiv l (B f S a)) = C h) :
    pderiv k (pderiv l (F f S a)) =
      C (-((2 : R) + (if k ∈ S then 1 else 0) + (if l ∈ S then 1 else 0)) * h) := by
  have hE : eulerS S (C h : MvPolynomial σ R) = 0 := by
    unfold eulerS
    simp
  have hl : pderiv k (if l ∈ S then pderiv l (B f S a) else 0) =
      C ((if l ∈ S then 1 else 0) * h) := by
    split_ifs <;> simp [hB]
  have hk : (if k ∈ S then pderiv k (pderiv l (B f S a)) else 0) =
      C ((if k ∈ S then 1 else 0) * h) := by
    split_ifs <;> simp [hB]
  unfold F
  rw [map_neg, map_neg, map_add, map_add, pderiv_eulerS, map_add, pderiv_eulerS, hl, hk, hB, hE,
    Derivation.map_smul, Derivation.map_smul, hB, smul_eq_C_mul]
  simp only [map_neg, map_add, map_mul]
  ring

omit [Fintype σ] in
/-- **`Hess F = 0 ⟺ Hess B = 0`** (i.e. `⟺ q = 0` for the quadratic part `q` of `B`), when the
second derivatives of `B_a` are constants. -/
theorem hessF_eq_zero_iff (f : σ → MvPolynomial σ R) (S : Finset σ) (a : σ)
    (hB : ∀ k l, ∃ h : R, pderiv k (pderiv l (B f S a)) = C h) :
    (∀ k l, pderiv k (pderiv l (F f S a)) = 0) ↔
      (∀ k l, pderiv k (pderiv l (B f S a)) = 0) := by
  have hne : ∀ k l : σ,
      -((2 : R) + (if k ∈ S then 1 else 0) + (if l ∈ S then 1 else 0)) ≠ 0 := by
    intro k l
    split_ifs <;> norm_num
  constructor
  · intro hF k l
    obtain ⟨h, hh⟩ := hB k l
    have h0 := hF k l
    rw [pderiv_pderiv_F f S a k l h hh, map_eq_zero_iff C (C_injective σ R)] at h0
    rw [hh, (mul_eq_zero.mp h0).resolve_left (hne k l), map_zero]
  · intro hB0 k l
    obtain ⟨h, hh⟩ := hB k l
    have h0 : h = 0 := by
      have := hB0 k l
      rw [hh, map_eq_zero_iff C (C_injective σ R)] at this
      exact this
    rw [pderiv_pderiv_F f S a k l h hh, h0, mul_zero, map_zero]

/-- Non-vacuity: on `ℚ²` with `S = {0}`, tail index `1` and drift `f = (0, x₀ x₁)` (so
`ω₀₁ = x₁`, and the visible block `ω₀₀ = 0` is constant), the hypotheses of
`K3_of_const_tail` hold and `F = -3 x₀ x₁ ≠ 0` has the nonzero second derivative
`∂₀ ∂₁ F = -3`. -/
example : ∃ f : Fin 2 → MvPolynomial (Fin 2) ℚ,
    ({0} : Finset (Fin 2))ᶜ = {1} ∧
    (∀ a ∈ ({0} : Finset (Fin 2)), ∀ i ∈ ({0} : Finset (Fin 2)), ∃ c : ℚ, ω f i a = C c) ∧
    F f {0} 1 = C (-3) * (X 0 * X 1) ∧
    pderiv 0 (pderiv 1 (F f {0} 1)) = C (-3) := by
  have hF : F ![0, X 0 * X 1] {0} 1 = C (-3 : ℚ) * (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
    have h2 : (C 2 : MvPolynomial (Fin 2) ℚ) = 2 := map_ofNat C 2
    have h3 : (C 3 : MvPolynomial (Fin 2) ℚ) = 3 := map_ofNat C 3
    simp [F, B, eulerS, ω, pderiv_X, smul_eq_C_mul, h2, h3]
    ring
  refine ⟨![0, X 0 * X 1], by decide, ?_, hF, ?_⟩
  · intro a ha i hi
    rw [Finset.mem_singleton] at ha hi
    subst ha hi
    exact ⟨0, by simp [ω]⟩
  · rw [hF]
    simp [pderiv_X]

end

end MitterLean.SupportBracket
