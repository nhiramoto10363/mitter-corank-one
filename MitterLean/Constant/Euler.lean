module

public import MitterLean.Operators.PolyWeyl

@[expose] public section

/-!
# The Euler bracket chain of Yu–Jiao–Yau (2024), Theorem 1.1 (algebraic steps)

Formalizes the purely algebraic steps of the Euler bracket chain used in Lemmas 3.5, 3.6, 3.7 of
Yu–Jiao–Yau (2024).

Model: the polynomial Weyl algebra `PolyWeyl.WeylAlgebra σ R` over a field `R` of
characteristic zero, an arbitrary finite index type `σ`, a polynomial drift `f`, an arbitrary
polynomial `η`, an arbitrary finite set `S` of indices and an arbitrary shift `c : σ → R`
(Lemma 3.5 uses `S = {n}` with the shift `c`; Lemmas 3.6, 3.7 use `c = 0`).

* `xs c i = x_i + c_i`, `sqSum S c = ∑_{i ∈ S} (x_i + c_i)²` (the element `p`),
  `K f S c = ∑_{i ∈ S} (x_i + c_i) D_i` (the element `Z₁`),
  `B f S c a = ∑_{i ∈ S} (x_i + c_i) ω_{ia}`,
  `eulerS S c g = ∑_{i ∈ S} (x_i + c_i) ∂_i g` (the Euler operator `𝓔`),
  `chain S c g = ½ 𝓔² g + 𝓔 g`.
* `K_eq_lie_L₀_sqSum`: `Z₁ = ([L₀, p] - |S|) / 2`.
* `lie_D_K`: `[D_a, Z₁] = 1_{a ∈ S} D_a + B_a`; `lie_D_K_of_notMem`, `lie_D_K_singleton`:
  for `a ∉ S` this is the multiplication operator `B_a`
  (`[D_i, Z₁] = ω_{ni} (z + c)` in Lemma 3.5).
* `lie_L₀_K`: `[L₀, Z₁] = ∑_{a ∈ S} D_a² + ∑_a B_a D_a + ½ (∑_a ∂_a B_a + 𝓔 η)`,
  with no hypothesis on `ω`.
* `lie_L₀_K_of_ω_zero`: if `ω_{ia} = 0` for all `i ∈ S` and all `a`, then
  `Z₂ = [L₀, Z₁] = ∑_{a ∈ S} D_a² + ½ 𝓔 η`.
* `euler_chain`: under the same hypothesis `[Z₁, Z₂] + 2 Z₂ = ½ 𝓔² η + 𝓔 η`.
* `euler_chain_mem`: hence `½ 𝓔² η + 𝓔 η` lies in every Lie subalgebra containing `L₀`, `p`, `1`.
* `lie_K_Y`, `lie_K_Y_mem`: for `a ∉ S`, a scalar `w` and a polynomial `g`,
  `[Z₁, w D_a + g] = 𝓔 g - w B_a` (the bracket of `Z₁` with `Y_j` in Lemma 3.7).
* `eulerS_monomial`, `coeff_eulerS`, `coeff_chain`: for `c = 0`, `𝓔` multiplies the coefficient
  of a monomial `m` by its `S`-degree `d = ∑_{i ∈ S} m_i`, and `½ 𝓔² + 𝓔` multiplies it by
  `d (d + 2) / 2`.
* `coeff_eq_zero_of_coeff_chain_eq_zero`: hence a monomial of positive `S`-degree that does not
  occur in `½ 𝓔² η + 𝓔 η` does not occur in `η` (the polynomial counterpart of the radial
  integration).

The polynomial degree estimate and the closure arguments are in the
Constant modules. The integral argument for smooth coefficients is given
in the manuscript.
-/

namespace MitterLean.CorankOneEuler

open MvPolynomial PolyWeyl.WeylAlgebra
open scoped BigOperators

noncomputable section

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [Field R] [CharZero R]

/-- The shifted coordinate `x_i + c_i`. -/
def xs (c : σ → R) (i : σ) : MvPolynomial σ R := X i + C (c i)

/-- `p = ∑_{i ∈ S} (x_i + c_i)²`. -/
def sqSum (S : Finset σ) (c : σ → R) : MvPolynomial σ R := ∑ i ∈ S, xs c i ^ 2

/-- The (shifted, partial) Euler operator `𝓔 g = ∑_{i ∈ S} (x_i + c_i) ∂_i g`. -/
def eulerS (S : Finset σ) (c : σ → R) (g : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ i ∈ S, xs c i * pderiv i g

/-- `Z₁ = ∑_{i ∈ S} (x_i + c_i) D_i`. -/
def K (f : σ → MvPolynomial σ R) (S : Finset σ) (c : σ → R) : PolyWeyl.WeylAlgebra σ R :=
  ∑ i ∈ S, M (xs c i) * D f i

/-- `B_a = ∑_{i ∈ S} (x_i + c_i) ω_{ia}`. -/
def B (f : σ → MvPolynomial σ R) (S : Finset σ) (c : σ → R) (a : σ) : MvPolynomial σ R :=
  ∑ i ∈ S, xs c i * ω f i a

/-- `½ 𝓔² g + 𝓔 g`. -/
def chain (S : Finset σ) (c : σ → R) (g : MvPolynomial σ R) : MvPolynomial σ R :=
  (2⁻¹ : R) • eulerS S c (eulerS S c g) + eulerS S c g

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem lie_mul_right (A P Q : PolyWeyl.WeylAlgebra σ R) :
    ⁅A, P * Q⁆ = ⁅A, P⁆ * Q + P * ⁅A, Q⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem mul_neg' (A P : PolyWeyl.WeylAlgebra σ R) : A * -P = -(A * P) := by
  rw [eq_neg_iff_add_eq_zero, ← mul_add, neg_add_cancel, mul_zero]

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem lie_M_D (f : σ → MvPolynomial σ R) (g : MvPolynomial σ R) (i : σ) :
    ⁅M g, D f i⁆ = -M (pderiv i g) := by
  rw [← lie_skew, lie_D_M]

omit [Fintype σ] [CharZero R] in
theorem pderiv_xs (c : σ → R) (a i : σ) :
    pderiv a (xs c i) = if i = a then 1 else 0 := by
  unfold xs
  rw [map_add, pderiv_C, add_zero]
  by_cases h : i = a
  · subst h
    rw [ite_eq_left rfl, pderiv_X_self]
  · rw [ite_eq_right h, pderiv_X_of_ne h]

omit [Fintype σ] [CharZero R] in
/-- `[D_a, Z₁] = 1_{a ∈ S} D_a + B_a`. -/
theorem lie_D_K (f : σ → MvPolynomial σ R) (S : Finset σ) (c : σ → R) (a : σ) :
    ⁅D f a, K f S c⁆ = (if a ∈ S then D f a else 0) + M (B f S c a) := by
  unfold K B
  rw [lie_sum]
  simp_rw [lie_mul_right, lie_D_M, lie_D_D, ← M_mul]
  rw [Finset.sum_add_distrib, M_sum]
  congr 1
  by_cases h : a ∈ S
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem a h]
    · rw [pderiv_xs, ite_eq_left rfl, M_one, one_mul]
    · intro i _ hia
      rw [pderiv_xs, ite_eq_right hia, M_zero, zero_mul]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i hi
    have hia : i ≠ a := fun e => h (e ▸ hi)
    rw [pderiv_xs, ite_eq_right hia, M_zero, zero_mul]

omit [Fintype σ] [CharZero R] in
/-- For `a ∉ S`: `[D_a, Z₁] = B_a`, a multiplication operator. -/
theorem lie_D_K_of_notMem (f : σ → MvPolynomial σ R) (S : Finset σ) (c : σ → R) {a : σ}
    (ha : a ∉ S) : ⁅D f a, K f S c⁆ = M (B f S c a) := by
  rw [lie_D_K, ite_eq_right ha, zero_add]

omit [Fintype σ] [CharZero R] in
/-- Lemma 3.5: for `i ≠ n`, `[D_i, (z + c) D_n] = ω_{ni} (z + c)`. -/
theorem lie_D_K_singleton (f : σ → MvPolynomial σ R) (c : σ → R) {n i : σ} (hi : i ≠ n) :
    ⁅D f i, M (xs c n) * D f n⁆ = M (xs c n * ω f n i) := by
  have h := lie_D_K_of_notMem f {n} c (a := i) (by simpa using hi)
  simpa [K, B] using h

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
/-- `[g, Z₁] = -𝓔 g`. -/
theorem lie_M_K (f : σ → MvPolynomial σ R) (S : Finset σ) (c : σ → R) (g : MvPolynomial σ R) :
    ⁅M g, K f S c⁆ = -M (eulerS S c g) := by
  unfold K eulerS
  rw [lie_sum, M_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [lie_mul_right, lie_M_M, zero_mul, zero_add, lie_M_D, M_mul, mul_neg']

omit [Fintype σ] [CharZero R] in
/-- `[D_a², Z₁] = 2·1_{a ∈ S} D_a² + 2 B_a D_a + ∂_a B_a`. -/
theorem lie_D_sq_K (f : σ → MvPolynomial σ R) (S : Finset σ) (c : σ → R) (a : σ) :
    ⁅D f a ^ 2, K f S c⁆ =
      (2 : R) • ((if a ∈ S then D f a ^ 2 else 0) + M (B f S c a) * D f a) +
        M (pderiv a (B f S c a)) := by
  have hc : D f a * M (B f S c a) = M (B f S c a) * D f a + M (pderiv a (B f S c a)) := by
    rw [← lie_D_M, Ring.lie_def]
    abel
  rw [sq, lemma_2_13_1, lie_D_K, mul_add, add_mul, hc]
  by_cases h : a ∈ S
  · simp only [ite_eq_left h, two_smul]
    abel
  · simp only [ite_eq_right h, two_smul, mul_zero, zero_mul]
    abel

/-- `[L₀, Z₁] = ∑_{a ∈ S} D_a² + ∑_a B_a D_a + ½ (∑_a ∂_a B_a + 𝓔 η)`, with no hypothesis on
`ω`. -/
theorem lie_L₀_K (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ) (c : σ → R) :
    ⁅L₀ f η, K f S c⁆ =
      (∑ a, ((if a ∈ S then D f a ^ 2 else 0) + M (B f S c a) * D f a)) +
        (2⁻¹ : R) • M ((∑ a, pderiv a (B f S c a)) + eulerS S c η) := by
  have hinv : (2⁻¹ : R) * (2 : R) = 1 := inv_mul_cancel₀ (by norm_num)
  unfold L₀
  rw [smul_lie, sub_lie, sum_lie, lie_M_K]
  simp_rw [lie_D_sq_K]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, sub_neg_eq_add, smul_add, smul_add,
    smul_smul, hinv, one_smul, M_add, M_sum, smul_add, add_assoc]

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
/-- If `ω_{ia} = 0` for all `i ∈ S`, then `B_a = 0`. -/
theorem B_eq_zero (f : σ → MvPolynomial σ R) (S : Finset σ) (c : σ → R) (a : σ)
    (hω : ∀ i ∈ S, ω f i a = 0) : B f S c a = 0 := by
  unfold B
  apply Finset.sum_eq_zero
  intro i hi
  rw [hω i hi, mul_zero]

/-- **`Z₂`**: if `ω_{ia} = 0` for all `i ∈ S` and all `a`, then
`[L₀, Z₁] = ∑_{a ∈ S} D_a² + ½ 𝓔 η`. -/
theorem lie_L₀_K_of_ω_zero (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ)
    (c : σ → R) (hω : ∀ i ∈ S, ∀ a, ω f i a = 0) :
    ⁅L₀ f η, K f S c⁆ = (∑ a ∈ S, D f a ^ 2) + (2⁻¹ : R) • M (eulerS S c η) := by
  have hB : ∀ a, B f S c a = 0 := fun a => B_eq_zero f S c a (fun i hi => hω i hi a)
  rw [lie_L₀_K]
  simp only [hB, M_zero, zero_mul, add_zero, map_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **The Euler bracket chain** (Lemma 3.5): if `ω_{ia} = 0` for all `i ∈ S` and all `a`, then
`[Z₁, Z₂] + 2 Z₂ = ½ 𝓔² η + 𝓔 η` with `Z₂ = [L₀, Z₁]`. -/
theorem euler_chain (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ)
    (c : σ → R) (hω : ∀ i ∈ S, ∀ a, ω f i a = 0) :
    ⁅K f S c, ⁅L₀ f η, K f S c⁆⁆ + (2 : R) • ⁅L₀ f η, K f S c⁆ = M (chain S c η) := by
  have hinv : (2 : R) * (2⁻¹ : R) = 1 := mul_inv_cancel₀ (by norm_num)
  have hB : ∀ a, B f S c a = 0 := fun a => B_eq_zero f S c a (fun i hi => hω i hi a)
  have hD : ∀ a ∈ S, ⁅D f a ^ 2, K f S c⁆ = (2 : R) • D f a ^ 2 := by
    intro a ha
    rw [lie_D_sq_K, hB a, ite_eq_left ha, M_zero, zero_mul, add_zero, map_zero, M_zero, add_zero]
  rw [lie_L₀_K_of_ω_zero f η S c hω, ← lie_skew, add_lie, sum_lie, smul_lie, lie_M_K,
    Finset.sum_congr rfl hD, ← Finset.smul_sum, smul_add, smul_smul, hinv, one_smul]
  unfold chain
  rw [M_add, M_smul, smul_neg]
  abel

/-- `Z₁ = ([L₀, p] - |S|) / 2` with `p = ∑_{i ∈ S} (x_i + c_i)²`. -/
theorem K_eq_lie_L₀_sqSum (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ)
    (c : σ → R) :
    K f S c = (2⁻¹ : R) • ⁅L₀ f η, M (sqSum S c)⁆ -
      ((2⁻¹ : R) * (S.card : R)) • (1 : PolyWeyl.WeylAlgebra σ R) := by
  have hinv : (2⁻¹ : R) * (2 : R) = 1 := inv_mul_cancel₀ (by norm_num)
  have h2C : (2 : MvPolynomial σ R) = C (2 : R) := (map_ofNat C 2).symm
  have hp1 : ∀ i j : σ, pderiv i (xs c j ^ 2) = if j = i then (2 : R) • xs c j else 0 := by
    intro i j
    rw [sq, pderiv_mul, pderiv_xs]
    by_cases h : j = i
    · simp only [ite_eq_left h, one_mul, mul_one, two_smul]
    · simp only [ite_eq_right h, zero_mul, mul_zero, add_zero]
  have hp2 : ∀ i j : σ, pderiv i (if j = i then (2 : R) • xs c j else 0) =
      if j = i then (2 : MvPolynomial σ R) else 0 := by
    intro i j
    by_cases h : j = i
    · simp only [ite_eq_left h]
      rw [Derivation.map_smul, pderiv_xs, ite_eq_left h, Algebra.smul_def, mul_one, map_ofNat]
    · simp only [ite_eq_right h, map_zero]
  have hterm : ∀ j : σ, ⁅L₀ f η, M (xs c j ^ 2)⁆ = (2 : R) • (M (xs c j) * D f j) + 1 := by
    intro j
    rw [lemma_2_14_0]
    simp_rw [hp1, hp2]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j)]
    have h1 : (∑ i : σ, M (if j = i then (2 : R) • xs c j else 0) * D f i) =
        (2 : R) • (M (xs c j) * D f j) := by
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left rfl, M_smul, smul_mul_assoc]
      · intro i _ hij
        rw [ite_eq_right (Ne.symm hij), M_zero, zero_mul]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [h1]
    congr 1
    have hM2 : M (2 : MvPolynomial σ R) = (2 : R) • (1 : PolyWeyl.WeylAlgebra σ R) := by
      rw [← M_one, ← M_smul, Algebra.smul_def, mul_one, map_ofNat]
    rw [hM2, smul_smul, hinv, one_smul]
  unfold sqSum
  rw [M_sum, lie_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, smul_add, smul_smul, hinv,
    one_smul, ← Nat.cast_smul_eq_nsmul R, smul_smul]
  unfold K
  abel

/-- `Z₁ ∈ E` for every Lie subalgebra containing `L₀`, `p` and `1`. -/
theorem K_mem (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ) (c : σ → R)
    {E : LieSubalgebra R (PolyWeyl.WeylAlgebra σ R)} (hL : L₀ f η ∈ E)
    (hp : M (sqSum S c) ∈ E) (h1 : (1 : PolyWeyl.WeylAlgebra σ R) ∈ E) : K f S c ∈ E := by
  rw [K_eq_lie_L₀_sqSum f η S c]
  exact E.sub_mem (E.smul_mem _ (E.lie_mem hL hp)) (E.smul_mem _ h1)

/-- **`½ 𝓔² η + 𝓔 η ∈ E`** (Lemma 3.5): for every Lie subalgebra containing `L₀`,
`p = ∑_{i ∈ S} (x_i + c_i)²` and `1`, when `ω_{ia} = 0` for all `i ∈ S` and all `a`. -/
theorem euler_chain_mem (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ)
    (c : σ → R) (hω : ∀ i ∈ S, ∀ a, ω f i a = 0)
    {E : LieSubalgebra R (PolyWeyl.WeylAlgebra σ R)} (hL : L₀ f η ∈ E)
    (hp : M (sqSum S c) ∈ E) (h1 : (1 : PolyWeyl.WeylAlgebra σ R) ∈ E) :
    M (chain S c η) ∈ E := by
  have hK := K_mem f η S c hL hp h1
  rw [← euler_chain f η S c hω]
  exact E.add_mem (E.lie_mem hK (E.lie_mem hL hK)) (E.smul_mem _ (E.lie_mem hL hK))

omit [Fintype σ] [CharZero R] in
/-- Lemma 3.7: for `a ∉ S`, `[Z₁, w D_a + g] = 𝓔 g - w B_a`. -/
theorem lie_K_Y (f : σ → MvPolynomial σ R) (S : Finset σ) (c : σ → R) {a : σ} (ha : a ∉ S)
    (w : R) (g : MvPolynomial σ R) :
    ⁅K f S c, w • D f a + M g⁆ = M (eulerS S c g - w • B f S c a) := by
  rw [← lie_skew, add_lie, smul_lie, lie_D_K_of_notMem f S c ha, lie_M_K, M_sub, M_smul]
  abel

/-- Lemma 3.7: `𝓔 g - w B_a ∈ E` for every Lie subalgebra containing `L₀`, `p`, `1` and
`w D_a + g` (`a ∉ S`). -/
theorem lie_K_Y_mem (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ)
    (c : σ → R) {a : σ} (ha : a ∉ S) (w : R) (g : MvPolynomial σ R)
    {E : LieSubalgebra R (PolyWeyl.WeylAlgebra σ R)} (hL : L₀ f η ∈ E)
    (hp : M (sqSum S c) ∈ E) (h1 : (1 : PolyWeyl.WeylAlgebra σ R) ∈ E)
    (hY : w • D f a + M g ∈ E) : M (eulerS S c g - w • B f S c a) ∈ E := by
  rw [← lie_K_Y f S c ha w g]
  exact E.lie_mem (K_mem f η S c hL hp h1) hY

/-! ## The Euler operator on monomials (`c = 0`) -/

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
theorem eulerS_add (S : Finset σ) (c : σ → R) (g h : MvPolynomial σ R) :
    eulerS S c (g + h) = eulerS S c g + eulerS S c h := by
  unfold eulerS
  simp only [map_add, mul_add, Finset.sum_add_distrib]

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
theorem eulerS_smul (S : Finset σ) (c : σ → R) (r : R) (g : MvPolynomial σ R) :
    eulerS S c (r • g) = r • eulerS S c g := by
  unfold eulerS
  simp only [Derivation.map_smul, mul_smul_comm, Finset.smul_sum]

omit [Fintype σ] [CharZero R] in
private theorem X_mul_pderiv_monomial (i : σ) (m : σ →₀ ℕ) (r : R) :
    X i * pderiv i (monomial m r) = (m i : R) • monomial m r := by
  rw [pderiv_monomial, smul_monomial, smul_eq_mul, mul_comm (m i : R) r]
  by_cases h : m i = 0
  · simp [h]
  · have hm : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_eq_of_ne hj]
    rw [X, monomial_mul_monomial, one_mul, hm]

omit [Fintype σ] [CharZero R] in
/-- `𝓔 x^m = (∑_{i ∈ S} m_i) x^m` (for `c = 0`). -/
theorem eulerS_monomial (S : Finset σ) (m : σ →₀ ℕ) (r : R) :
    eulerS S (0 : σ → R) (monomial m r) = ((∑ i ∈ S, m i : ℕ) : R) • monomial m r := by
  unfold eulerS xs
  simp only [Pi.zero_apply, map_zero, add_zero, X_mul_pderiv_monomial]
  rw [← Finset.sum_smul, Nat.cast_sum]

omit [Fintype σ] [CharZero R] in
/-- The coefficient of `x^m` in `𝓔 g` is `(∑_{i ∈ S} m_i)` times that in `g` (for `c = 0`). -/
theorem coeff_eulerS (S : Finset σ) (m : σ →₀ ℕ) (g : MvPolynomial σ R) :
    (eulerS S (0 : σ → R) g).coeff m = ((∑ i ∈ S, m i : ℕ) : R) * g.coeff m := by
  induction g using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [eulerS_monomial, coeff_smul, smul_eq_mul]
    by_cases h : u = m
    · subst h; rfl
    · rw [coeff_monomial, ite_eq_right h, mul_zero, mul_zero]
  | add p q hp hq => rw [eulerS_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]

omit [Fintype σ] in
/-- The coefficient of `x^m` in `½ 𝓔² g + 𝓔 g` is `d (d + 2) / 2` times that in `g`, where
`d = ∑_{i ∈ S} m_i` (for `c = 0`). -/
theorem coeff_chain (S : Finset σ) (m : σ →₀ ℕ) (g : MvPolynomial σ R) :
    (chain S (0 : σ → R) g).coeff m =
      (2⁻¹ : R) * ((∑ i ∈ S, m i : ℕ) : R) * (((∑ i ∈ S, m i : ℕ) : R) + 2) * g.coeff m := by
  have hinv : (2⁻¹ : R) * (2 : R) = 1 := inv_mul_cancel₀ (by norm_num)
  unfold chain
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_smul, smul_eq_mul, coeff_eulerS, coeff_eulerS]
  generalize ((∑ i ∈ S, m i : ℕ) : R) = d
  calc (2⁻¹ : R) * (d * (d * g.coeff m)) + d * g.coeff m
      = (2⁻¹ : R) * (d * (d * g.coeff m)) + ((2⁻¹ : R) * 2) * (d * g.coeff m) := by
        rw [hinv, one_mul]
    _ = (2⁻¹ : R) * d * (d + 2) * g.coeff m := by ring

omit [Fintype σ] in
/-- **Polynomial counterpart of the radial integration**: a monomial of positive `S`-degree
whose coefficient in `½ 𝓔² g + 𝓔 g` vanishes has vanishing coefficient in `g`. -/
theorem coeff_eq_zero_of_coeff_chain_eq_zero (S : Finset σ) (m : σ →₀ ℕ) (g : MvPolynomial σ R)
    (hm : ∑ i ∈ S, m i ≠ 0) (h : (chain S (0 : σ → R) g).coeff m = 0) : g.coeff m = 0 := by
  rw [coeff_chain] at h
  have hd : ((∑ i ∈ S, m i : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hd2 : ((∑ i ∈ S, m i : ℕ) : R) + 2 ≠ 0 := by
    have : ((∑ i ∈ S, m i : ℕ) : R) + 2 = (((∑ i ∈ S, m i) + 2 : ℕ) : R) := by push_cast; ring
    rw [this]
    exact Nat.cast_ne_zero.mpr (by omega)
  have h2 : (2⁻¹ : R) ≠ 0 := inv_ne_zero (by norm_num)
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero h2 hd) hd2)

end

end MitterLean.CorankOneEuler
