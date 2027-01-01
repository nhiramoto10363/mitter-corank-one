module

public import MitterLean.Operators.SymbolTransport
public import MitterLean.Constant.Euler
public import MitterLean.Support.ComplementBrackets
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-!
# Order growth with constant Wong matrix

The first-order correction and the scalar potential are bounded in degree
by producing symbols of strictly increasing order. CorankOneGrowth34
contains the argument for the next derivative of the potential.
-/

namespace MitterLean.CorankOneGrowth

open MvPolynomial PolyWeyl.WeylAlgebra CorankOneEuler
open scoped BigOperators

noncomputable section

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [Field R] [CharZero R]

/-! ## `ω_{in} = 0` (Lemmas 3.5, 3.6) -/

/-- **`ω_{za} = 0`.**  Let `E` be a Lie subalgebra containing `L₀` and
`p = ∑_{i ∈ S} (x_i + c_i)²` with `z ∈ S`.  Suppose `x_i ∈ E` for all `i ≠ z`, `x_z ∉ E`, and
`ω_{ia} = w_i` is constant for all `i ∈ S`, where `a ≠ z`.  Then `ω_{za} = 0`. -/
theorem ω_eq_zero_of_sqSum_mem (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R)
    (S : Finset σ) (c : σ → R) {E : LieSubalgebra R (PolyWeyl.WeylAlgebra σ R)}
    (hL : L₀ f η ∈ E) (hp : M (sqSum S c) ∈ E) {z a : σ} (hz : z ∈ S) (haz : a ≠ z)
    (hX : ∀ i, i ≠ z → M (X i : MvPolynomial σ R) ∈ E)
    (hzE : M (X z : MvPolynomial σ R) ∉ E)
    (w : σ → R) (hω : ∀ i ∈ S, ω f i a = C (w i)) : ω f z a = 0 := by
  have h1 : (1 : PolyWeyl.WeylAlgebra σ R) ∈ E := one_mem_of_X_mem hL (hX a haz)
  have hD : D f a ∈ E := D_mem_of_X_mem hL (hX a haz)
  have hbr := E.lie_mem hD (K_mem f η S c hL hp h1)
  rw [lie_D_K] at hbr
  have hB : M (B f S c a) ∈ E := by
    by_cases ha : a ∈ S
    · rw [ite_eq_left ha] at hbr
      have := E.sub_mem hbr hD
      rwa [add_sub_cancel_left] at this
    · rwa [ite_eq_right ha, zero_add] at hbr
  have hterm : ∀ i ∈ S, M (xs c i * ω f i a) =
      w i • (M (X i : MvPolynomial σ R) + c i • (1 : PolyWeyl.WeylAlgebra σ R)) := by
    intro i hi
    rw [hω i hi, mul_comm, ← MvPolynomial.smul_eq_C_mul, M_smul, xs, M_add, M_C,
      Algebra.algebraMap_eq_smul_one]
  have hsum : M (B f S c a) =
      ∑ i ∈ S, w i • (M (X i : MvPolynomial σ R) + c i • (1 : PolyWeyl.WeylAlgebra σ R)) := by
    unfold B
    rw [M_sum]
    exact Finset.sum_congr rfl hterm
  rw [hsum, ← Finset.add_sum_erase S _ hz] at hB
  have hrest : ∑ i ∈ S.erase z,
      w i • (M (X i : MvPolynomial σ R) + c i • (1 : PolyWeyl.WeylAlgebra σ R)) ∈ E := by
    refine sum_mem fun i hi => ?_
    exact E.smul_mem _ (E.add_mem (hX i (Finset.ne_of_mem_erase hi)) (E.smul_mem _ h1))
  have hzterm := E.sub_mem hB hrest
  rw [add_sub_cancel_right] at hzterm
  rw [hω z hz]
  by_contra hne
  have hw : w z ≠ 0 := fun h => hne (by rw [h, map_zero])
  have h2 := E.smul_mem (w z)⁻¹ hzterm
  rw [smul_smul, inv_mul_cancel₀ hw, one_smul] at h2
  have h3 := E.sub_mem h2 (E.smul_mem (c z) h1)
  rw [add_sub_cancel_right] at h3
  exact hzE h3

/-! ## The order growth step -/

omit [Fintype σ] [DecidableEq σ] in
theorem opOrder_add_le {A B : PolyWeyl.WeylAlgebra σ R} {j : ℕ} (hA : opOrder A ≤ j)
    (hB : opOrder B ≤ j) : opOrder (A + B) ≤ j := by
  classical
  unfold opOrder at *
  rw [map_add]
  exact (Finset.sup_mono Finsupp.support_add).trans
    (by rw [Finset.sup_union]; exact sup_le hA hB)

omit [Fintype σ] [DecidableEq σ] in
theorem opOrder_sum_le {ι : Type*} (s : Finset ι) (A : ι → PolyWeyl.WeylAlgebra σ R) {j : ℕ}
    (hA : ∀ i ∈ s, opOrder (A i) ≤ j) : opOrder (∑ i ∈ s, A i) ≤ j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← M_zero, opOrder_M]
    exact Nat.zero_le _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact opOrder_add_le (hA i (Finset.mem_insert_self i s))
      (ih fun k hk => hA k (Finset.mem_insert_of_mem hk))

omit [Fintype σ] [DecidableEq σ] in
/-- The symbol above the order vanishes. -/
theorem orderSymbol_eq_zero_of_lt {P : PolyWeyl.WeylAlgebra σ R} {j k : ℕ}
    (h : opOrder P ≤ j) (hlt : j < k) : orderSymbol k P = 0 := by
  by_contra hne
  have := opOrder_eq_of_orderSymbol_ne_zero (h.trans hlt.le) hne
  omega

omit [DecidableEq σ] in
/-- **One step of the order growth** (Lemmas 3.3, 3.4).  If `Q` has order `≤ q + 1` with
symbol `(a z + b) ξ_n^{q+1} + C(ξ)` and `P` has order `≤ p` with symbol `c ξ_n^p`, then
`[Q, P]` has order `≤ q + p` and symbol `-(a p c) ξ_n^{q+p}`. -/
theorem growth_step (n : σ) {Q P : PolyWeyl.WeylAlgebra σ R} {q p : ℕ}
    (hQ : opOrder Q ≤ q + 1) (hP : opOrder P ≤ p) (a b c : R) (s : MvPolynomial σ R)
    (hsQ : orderSymbol (q + 1) Q =
      (C a * X (Sum.inl n) + C b) * X (Sum.inr n) ^ (q + 1) + rename Sum.inr s)
    (hsP : orderSymbol p P = C c * X (Sum.inr n) ^ p) :
    opOrder ⁅Q, P⁆ ≤ q + p ∧
      orderSymbol (q + p) ⁅Q, P⁆ = C (-(a * (p : R) * c)) * X (Sum.inr n) ^ (q + p) := by
  classical
  have hs : orderSymbol p P = rename Sum.inr (C c * X n ^ p : MvPolynomial σ R) := by
    rw [hsP]; simp
  obtain ⟨ho, he⟩ := orderSymbol_lie_momentum hQ hP _ hs
  refine ⟨ho, ?_⟩
  rw [he, hsQ]
  have hd : ∀ i : σ, pderiv (Sum.inl i)
      ((C a * X (Sum.inl n) + C b) * X (Sum.inr n) ^ (q + 1) + rename Sum.inr s :
        WeylPhase σ R) = if i = n then C a * X (Sum.inr n) ^ (q + 1) else 0 := by
    intro i
    have hx : pderiv (Sum.inl i) (X (Sum.inr n) ^ (q + 1) : WeylPhase σ R) = 0 := by
      rw [pderiv_pow, pderiv_X_of_ne (by simp), mul_zero]
    rw [map_add, pderiv_momentum_rename, add_zero, pderiv_mul, hx, mul_zero, add_zero,
      map_add, pderiv_C, add_zero, pderiv_C_mul]
    by_cases h : i = n
    · subst h
      rw [ite_eq_left rfl, pderiv_X_self, mul_one]
    · rw [ite_eq_right h, pderiv_X_of_ne (fun e => h (Sum.inl_injective e).symm), mul_zero, zero_mul]
  simp_rw [hd]
  rw [Finset.sum_eq_single n (fun i _ hi => by rw [ite_eq_right hi, zero_mul, neg_zero])
    (fun h => (h (Finset.mem_univ n)).elim), ite_eq_left rfl]
  cases p with
  | zero => simp
  | succ k =>
    rw [pderiv_C_mul, pderiv_pow, pderiv_X_self]
    simp only [map_mul, map_pow, rename_C, rename_X, map_natCast, Nat.add_sub_cancel, mul_one,
      map_neg, map_add, map_one, Nat.cast_add, Nat.cast_one]
    rw [show q + (k + 1) = (q + 1) + k by omega, pow_add]
    ring

/-- The coefficient of the `j`-th iterate: `c_0 = c`, `c_{j+1} = -a (p + j q) c_j`. -/
def growthCoeff (a c : R) (p q : ℕ) : ℕ → R
  | 0 => c
  | j + 1 => -(a * ((p + j * q : ℕ) : R) * growthCoeff a c p q j)

omit [Fintype σ] [DecidableEq σ] in
theorem growthCoeff_ne_zero {a c : R} (ha : a ≠ 0) (hc : c ≠ 0) {p : ℕ} (hp : 1 ≤ p) (q j : ℕ) :
    growthCoeff a c p q j ≠ 0 := by
  induction j with
  | zero => exact hc
  | succ j ih =>
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha (Nat.cast_ne_zero.mpr (by omega))) ih)

omit [DecidableEq σ] in
/-- The iterated bracket `ad_Q^j P` has order `≤ p + j q` and symbol `c_j ξ_n^{p + j q}`. -/
theorem growth_iterate (n : σ) {Q P : PolyWeyl.WeylAlgebra σ R} {q p : ℕ}
    (hQ : opOrder Q ≤ q + 1) (hP : opOrder P ≤ p) (a b c : R) (s : MvPolynomial σ R)
    (hsQ : orderSymbol (q + 1) Q =
      (C a * X (Sum.inl n) + C b) * X (Sum.inr n) ^ (q + 1) + rename Sum.inr s)
    (hsP : orderSymbol p P = C c * X (Sum.inr n) ^ p) (j : ℕ) :
    opOrder ((fun T => ⁅Q, T⁆)^[j] P) ≤ p + j * q ∧
      orderSymbol (p + j * q) ((fun T => ⁅Q, T⁆)^[j] P) =
        C (growthCoeff a c p q j) * X (Sum.inr n) ^ (p + j * q) := by
  induction j with
  | zero => simpa [growthCoeff] using And.intro hP hsP
  | succ j ih =>
    have h := growth_step n hQ ih.1 a b (growthCoeff a c p q j) s hsQ ih.2
    have e : q + (p + j * q) = p + (j + 1) * q := by ring
    rw [e] at h
    rw [Function.iterate_succ_apply']
    exact h

omit [Fintype σ] [DecidableEq σ] in
/-- Operators of strictly increasing order (with nonzero symbols) are linearly independent. -/
theorem linearIndependent_of_strictMono_order (T : ℕ → PolyWeyl.WeylAlgebra σ R) (d : ℕ → ℕ)
    (hd : StrictMono d) (hord : ∀ j, opOrder (T j) ≤ d j)
    (hne : ∀ j, orderSymbol (d j) (T j) ≠ 0) : LinearIndependent R T := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  by_contra hcz
  have hs := Finsupp.support_nonempty_iff.mpr hcz
  have hm : c.support.max' hs ∈ c.support := Finset.max'_mem _ _
  have hcm : c (c.support.max' hs) ≠ 0 := Finsupp.mem_support_iff.mp hm
  have hsym := congrArg (orderSymbol (d (c.support.max' hs))) hc
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_zero] at hsym
  rw [Finset.sum_eq_single_of_mem _ hm] at hsym
  · exact smul_ne_zero hcm (hne _) hsym
  · intro k hk hkm
    have hlt := lt_of_le_of_ne (Finset.le_max' _ _ hk) hkm
    rw [orderSymbol_eq_zero_of_lt (hord k) (hd hlt), smul_zero]

omit [DecidableEq σ] in
/-- **Order growth contradicts finite dimension** (Lemmas 3.3, 3.4).  A Lie subalgebra
containing `Q` of order `≤ q + 1` with symbol `(a z + b) ξ_n^{q+1} + C(ξ)` and `P` of order
`≤ p` with symbol `c ξ_n^p`, where `a, c ≠ 0` and `q, p ≥ 1`, is infinite-dimensional. -/
theorem not_finite_of_growth (n : σ) {Q P : PolyWeyl.WeylAlgebra σ R} {q p : ℕ}
    (hQ : opOrder Q ≤ q + 1) (hP : opOrder P ≤ p) (a b c : R) (s : MvPolynomial σ R)
    (hsQ : orderSymbol (q + 1) Q =
      (C a * X (Sum.inl n) + C b) * X (Sum.inr n) ^ (q + 1) + rename Sum.inr s)
    (hsP : orderSymbol p P = C c * X (Sum.inr n) ^ p)
    (ha : a ≠ 0) (hc : c ≠ 0) (hq : 1 ≤ q) (hp : 1 ≤ p)
    {E : LieSubalgebra R (PolyWeyl.WeylAlgebra σ R)} (hQE : Q ∈ E) (hPE : P ∈ E) :
    ¬ Module.Finite R E := by
  intro hfin
  have hit := growth_iterate n hQ hP a b c s hsQ hsP
  have hmem : ∀ j, (fun T => ⁅Q, T⁆)^[j] P ∈ E := by
    intro j
    induction j with
    | zero => exact hPE
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact E.lie_mem hQE ih
  have hmono : StrictMono fun j : ℕ => p + j * q := by
    intro i j hij
    have : i * q < j * q := Nat.mul_lt_mul_of_pos_right hij (by omega)
    dsimp only
    omega
  have hli : LinearIndependent R fun j => (fun T => ⁅Q, T⁆)^[j] P :=
    linearIndependent_of_strictMono_order _ _ hmono (fun j => (hit j).1) (fun j => by
      rw [(hit j).2]
      exact mul_ne_zero (C_ne_zero.mpr (growthCoeff_ne_zero ha hc hp q j))
        (pow_ne_zero _ (X_ne_zero _)))
  let seq : ℕ → E := fun j => ⟨(fun T => ⁅Q, T⁆)^[j] P, hmem j⟩
  have hli_E : LinearIndependent R seq :=
    LinearIndependent.of_comp E.toSubmodule.subtype (by exact hli)
  exact Module.Finite.not_linearIndependent_of_infinite seq hli_E

/-! ## Lemma 3.3 for a polynomial `φ` -/

/-- `φ(z)` with `z = x_n`, for a univariate polynomial `φ`. -/
def zpoly (n : σ) (φ : Polynomial R) : MvPolynomial σ R := Polynomial.aeval (X n) φ

omit [Fintype σ] [CharZero R] in
theorem pderiv_zpoly (n i : σ) (φ : Polynomial R) :
    pderiv i (zpoly n φ) = if i = n then zpoly n (Polynomial.derivative φ) else 0 := by
  unfold zpoly
  rw [Derivation.map_aeval, pderiv_X]
  by_cases h : i = n
  · subst h
    simp
  · simp [h, Ne.symm h]

omit [DecidableEq σ] [CharZero R] in
/-- `(ξ·∂_x)^m φ(z) = φ^{(m)}(z) ξ_n^m`. -/
theorem iterate_symbolTransport_zpoly (n : σ) (φ : Polynomial R) (m : ℕ) :
    (symbolTransport (σ := σ) (R := R))^[m] (rename Sum.inl (zpoly n φ)) =
      rename Sum.inl (zpoly n (Polynomial.derivative^[m] φ)) * X (Sum.inr n) ^ m := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, symbolTransport_apply, Function.iterate_succ_apply']
    have hx : ∀ i : σ, pderiv (Sum.inl i) (X (Sum.inr n) ^ m : WeylPhase σ R) = 0 := by
      intro i
      rw [pderiv_pow, pderiv_X_of_ne (by simp), mul_zero]
    simp_rw [pderiv_mul, hx, mul_zero, add_zero, pderiv_rename Sum.inl_injective, pderiv_zpoly]
    rw [Finset.sum_eq_single n (fun i _ hi => by rw [ite_eq_right hi]; simp)
      (fun h => (h (Finset.mem_univ n)).elim), ite_eq_left rfl, pow_succ]
    ring

omit [Fintype σ] [DecidableEq σ] in
theorem order_symbol_M_mul_D (f : σ → MvPolynomial σ R) (g : MvPolynomial σ R) (a : σ) :
    opOrder (M g * D f a) ≤ 1 ∧
      orderSymbol 1 (M g * D f a) = rename Sum.inl g * X (Sum.inr a) := by
  have h : M g * D f a = M g * del a + M (-(g * f a)) := by
    apply PolyWeyl.WeylAlgebra.ext
    intro u
    simp [D, M, del, mul_sub]
    ring
  rw [h]
  exact orderSymbol_vectorField g (-(g * f a)) a

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem iterate_lie_add (A : PolyWeyl.WeylAlgebra σ R) (U V : PolyWeyl.WeylAlgebra σ R)
    (m : ℕ) : (fun T => ⁅A, T⁆)^[m] (U + V) =
      (fun T => ⁅A, T⁆)^[m] U + (fun T => ⁅A, T⁆)^[m] V := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, lie_add]

omit [DecidableEq σ] in
/-- `[L₀, D_n]` has order `≤ 1`, and its first-order symbol has constant coefficients, when
`ω_{nj}` is constant for all `j`. -/
theorem order_symbol_lie_L₀_D (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (n : σ)
    (w : σ → R) (hω : ∀ j, ω f n j = C (w j)) :
    opOrder ⁅L₀ f η, D f n⁆ ≤ 1 ∧
      orderSymbol 1 ⁅L₀ f η, D f n⁆ =
        rename Sum.inr (∑ j, C (w j) * X j : MvPolynomial σ R) := by
  rw [ComplementBrackets.lie_L₀_D, ← M_smul, ← M_smul]
  have h0 : ∀ g : MvPolynomial σ R, opOrder (M g) ≤ 1 := fun g => by rw [opOrder_M]; omega
  have hs0 : ∀ g : MvPolynomial σ R, orderSymbol 1 (M g) = 0 := fun g =>
    orderSymbol_eq_zero_of_lt (opOrder_M g).le Nat.zero_lt_one
  refine ⟨opOrder_add_le (opOrder_add_le (opOrder_sum_le _ _ fun a _ =>
    (order_symbol_M_mul_D f _ a).1) (h0 _)) (h0 _), ?_⟩
  rw [map_add, map_add, hs0, hs0, add_zero, add_zero, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(order_symbol_M_mul_D f _ a).2, hω a]
  simp

/-- `ad_{L₀}^{m+1} D_n` has order `≤ m + 1` and, for `m ≥ 1`, zero symbol of order `m + 1`. -/
theorem iterate_lie_L₀_D (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (n : σ)
    (w : σ → R) (hω : ∀ j, ω f n j = C (w j)) (m : ℕ) :
    opOrder ((fun T => ⁅L₀ f η, T⁆)^[m + 2] (D f n)) ≤ m + 2 ∧
      orderSymbol (m + 2) ((fun T => ⁅L₀ f η, T⁆)^[m + 2] (D f n)) = 0 := by
  obtain ⟨h1, hs1⟩ := order_symbol_lie_L₀_D f η n w hω
  induction m with
  | zero =>
    have h := orderSymbol_lie_L₀ f η _ 1 h1
    refine ⟨h.1, ?_⟩
    change orderSymbol 2 ⁅L₀ f η, ⁅L₀ f η, D f n⁆⁆ = 0
    rw [h.2, hs1, symbolTransport_apply]
    simp
  | succ m ih =>
    have h := orderSymbol_lie_L₀ f η _ (m + 2) ih.1
    rw [Function.iterate_succ_apply']
    exact ⟨h.1, by rw [h.2, ih.2, map_zero]⟩

/-- **The chain of Lemma 3.3.**  For `T = D_n + φ(z)` and constant `ω_{nj}`, the iterate
`ad_{L₀}^m T` (`m ≥ 2`) has order `≤ m` and symbol `φ^{(m)}(z) ξ_n^m`. -/
theorem lemma33_symbol (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (n : σ)
    (w : σ → R) (hω : ∀ j, ω f n j = C (w j)) (φ : Polynomial R) (m : ℕ) :
    opOrder ((fun T => ⁅L₀ f η, T⁆)^[m + 2] (D f n + M (zpoly n φ))) ≤ m + 2 ∧
      orderSymbol (m + 2) ((fun T => ⁅L₀ f η, T⁆)^[m + 2] (D f n + M (zpoly n φ))) =
        rename Sum.inl (zpoly n (Polynomial.derivative^[m + 2] φ)) *
          X (Sum.inr n) ^ (m + 2) := by
  obtain ⟨hD, hsD⟩ := iterate_lie_L₀_D f η n w hω m
  obtain ⟨hM, hsM⟩ := orderSymbol_iterate_lie_L₀ f η (zpoly n φ) (m + 2)
  rw [iterate_lie_add]
  exact ⟨opOrder_add_le hD hM, by
    rw [map_add, hsD, zero_add, hsM, iterate_symbolTransport_zpoly]⟩

/-- **Lemma 3.3 (polynomial `φ`).**  If a finite-dimensional Lie subalgebra contains `L₀` and
`T = D_n + φ(z)`, and `ω_{nj}` is constant for all `j`, then `deg φ ≤ 2`. -/
theorem lemma_3_3 (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (n : σ)
    (w : σ → R) (hω : ∀ j, ω f n j = C (w j)) (φ : Polynomial R)
    {E : LieSubalgebra R (PolyWeyl.WeylAlgebra σ R)} (hL : L₀ f η ∈ E)
    (hT : D f n + M (zpoly n φ) ∈ E) (hfin : Module.Finite R E) : φ.natDegree ≤ 2 := by
  by_contra hdeg
  obtain ⟨k, hk⟩ : ∃ k, φ.natDegree = k + 3 := ⟨φ.natDegree - 3, by omega⟩
  have hmem : ∀ j, (fun T => ⁅L₀ f η, T⁆)^[j] (D f n + M (zpoly n φ)) ∈ E := by
    intro j
    induction j with
    | zero => exact hT
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact E.lie_mem hL ih
  -- the two top stages
  set ψ := Polynomial.derivative^[k + 2] φ with hψ
  have hψdeg : ψ.natDegree ≤ 1 := by
    have := Polynomial.natDegree_iterate_derivative φ (k + 2)
    rw [← hψ] at this
    omega
  have hψeq := Polynomial.eq_X_add_C_of_natDegree_le_one hψdeg
  have ha : ψ.coeff 1 ≠ 0 := by
    rw [hψ, Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr ?_) ?_
    · exact (Nat.descFactorial_pos.mpr (by omega)).ne'
    · have : φ.coeff (1 + (k + 2)) = φ.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hk]; congr 1; omega
      rw [this]
      exact Polynomial.leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hk)
  have hψ' : Polynomial.derivative^[k + 3] φ = Polynomial.C (ψ.coeff 1) := by
    rw [Function.iterate_succ_apply', ← hψ, hψeq]
    simp
  obtain ⟨hQ, hsQ⟩ := lemma33_symbol f η n w hω φ k
  obtain ⟨hP, hsP⟩ := lemma33_symbol f η n w hω φ (k + 1)
  rw [← hψ, hψeq] at hsQ
  rw [show k + 1 + 2 = k + 3 by omega] at hP hsP
  rw [hψ'] at hsP
  refine not_finite_of_growth (q := k + 1) (p := k + 3) n hQ hP (ψ.coeff 1) (ψ.coeff 0)
    (ψ.coeff 1) 0 ?_ ?_ ha ha (by omega) (by omega) (hmem (k + 2)) (hmem (k + 3)) hfin
  · rw [hsQ]
    simp [zpoly]
  · rw [hsP]
    simp [zpoly]

end

end MitterLean.CorankOneGrowth
