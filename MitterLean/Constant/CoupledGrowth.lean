module

public import MitterLean.Constant.Growth

@[expose] public section

/-! Polynomial order growth for Lemma 3.4 of the internal TAC 2024 proof. -/

namespace MitterLean.CorankOneGrowth34

open MvPolynomial PolyWeyl.WeylAlgebra CorankOneGrowth
open scoped BigOperators

noncomputable section

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [Field R] [CharZero R]

/-- The chain is indexed from zero: `chain ... k` is the paper's `A_{k+1}`. -/
def chain (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (n : σ)
    (w : σ → R) (q : Polynomial R) (k : ℕ) : PolyWeyl.WeylAlgebra σ R :=
  (fun T => ⁅L₀ f η, T⁆)^[k]
    (⁅L₀ f η, D f n + M (zpoly n q)⁆ - ∑ j, w j • D f j)

/-- The ordinary polynomial Laplacian. -/
def laplacian (g : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ i, pderiv i (pderiv i g)

private theorem lie_zpoly (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R)
    (n : σ) (q : Polynomial R) :
    ⁅L₀ f η, M (zpoly n q)⁆ =
      M (zpoly n q.derivative) * D f n + (2⁻¹ : R) • M (zpoly n q.derivative.derivative) := by
  rw [lemma_2_14_0]
  simp_rw [pderiv_zpoly]
  simp only [apply_ite (pderiv _), map_zero]
  rw [Finset.sum_eq_single n (fun i _ hi => by simp [hi, M_zero])
    (fun h => (h (Finset.mem_univ n)).elim),
    Finset.sum_eq_single n (fun i _ hi => by simp [hi])
    (fun h => (h (Finset.mem_univ n)).elim)]
  simp [pderiv_zpoly]

omit [DecidableEq σ] in
private theorem lie_D_const (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R)
    (n : σ) (w : σ → R) (hω : ∀ j, ω f n j = C (w j)) :
    ⁅L₀ f η, D f n⁆ = (∑ j, w j • D f j) + (2⁻¹ : R) • M (pderiv n η) := by
  rw [ComplementBrackets.lie_L₀_D]
  simp_rw [hω, pderiv_C]
  have hc (c : R) : M (C c : MvPolynomial σ R) = c • (1 : PolyWeyl.WeylAlgebra σ R) := by
    rw [M_C, Algebra.smul_def, mul_one]
  simp [hc, M_zero]

/-- The multiplier in the corrected first commutator. -/
def firstMultiplier (η : MvPolynomial σ R) (n : σ) (q : Polynomial R) :
    MvPolynomial σ R := (2⁻¹ : R) • (zpoly n q.derivative.derivative + pderiv n η)

/-- Full operator identity for `A₁`. -/
theorem A1_eq (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (n : σ)
    (w : σ → R) (q : Polynomial R) (hω : ∀ j, ω f n j = C (w j)) :
    chain f η n w q 0 = M (zpoly n q.derivative) * D f n + M (firstMultiplier η n q) := by
  simp only [chain, Function.iterate_zero, id_eq, lie_add, lie_D_const f η n w hω, lie_zpoly,
    firstMultiplier, M_add, M_smul, smul_add]
  abel

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem lie_product (A B C : PolyWeyl.WeylAlgebra σ R) :
    ⁅A, B * C⁆ = ⁅A, B⁆ * C + B * ⁅A, C⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

/-- Full second commutator. The displayed form retains the term with `q'''`,
which vanishes for quadratic `q`. -/
theorem A2_eq (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (n : σ)
    (w : σ → R) (q : Polynomial R) (hω : ∀ j, ω f n j = C (w j)) :
    chain f η n w q 1 =
      (M (zpoly n q.derivative.derivative) * D f n +
        (2⁻¹ : R) • M (zpoly n q.derivative.derivative.derivative)) * D f n +
      M (zpoly n q.derivative) * ((∑ j, w j • D f j) + (2⁻¹ : R) • M (pderiv n η)) +
      ((∑ i, M (pderiv i (firstMultiplier η n q)) * D f i) +
        (2⁻¹ : R) • M (laplacian (firstMultiplier η n q))) := by
  change ⁅L₀ f η, chain f η n w q 0⁆ = _
  rw [A1_eq f η n w q hω, lie_add, lie_product, lie_zpoly, lie_D_const f η n w hω,
    lemma_2_14_0, laplacian]

omit [Fintype σ] [DecidableEq σ] in
private theorem order_symbol_D_mul_D (f : σ → MvPolynomial σ R) (i j : σ) :
    opOrder (D f i * D f j) ≤ 2 ∧
      orderSymbol 2 (D f i * D f j) = X (Sum.inr i) * X (Sum.inr j) := by
  classical
  let α : σ →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
  have hα : (α.sum fun _ k => k) = 2 := by
    dsimp only [α]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hn : normalEquiv.symm (del (R := R) i * del j) =
      Finsupp.single α (1 : MvPolynomial σ R) := by
    apply normalEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = normalEval (Finsupp.single α 1)
    rw [normalEval_single, M_one, one_mul]
    dsimp only [α]
    rw [delPow_add, delPow_single, delPow_single, pow_one, pow_one]
  have ho : opOrder (del (R := R) i * del j) ≤ 2 := by
    simp [opOrder, hn, Finsupp.support_single, hα]
  have hs : orderSymbol 2 (del (R := R) i * del j) = X (Sum.inr i) * X (Sum.inr j) := by
    simp [orderSymbol, hn, hα]
    change rename Sum.inr (monomial α (1 : R)) = _
    dsimp only [α]
    rw [show (1 : R) = 1 * 1 by simp, ← monomial_mul_monomial]
    change rename Sum.inr (X i * X j : MvPolynomial σ R) = _
    simp
  let g : MvPolynomial σ R := -(f j)
  have hv := orderSymbol_vectorField g (-(pderiv i (f j))) i
  have hw := orderSymbol_vectorField (-(f i)) (f i * f j) j
  have he : D f i * D f j =
      del i * del j + (M g * del i + M (-(pderiv i (f j)))) +
        (M (-(f i)) * del j + M (f i * f j)) := by
    apply PolyWeyl.WeylAlgebra.ext
    intro v
    simp [D, del, M, g]
    ring
  rw [he]
  exact ⟨opOrder_add_le (opOrder_add_le ho (hv.1.trans (by decide))) (hw.1.trans (by decide)), by
    rw [map_add, map_add, orderSymbol_eq_zero_of_lt hv.1 (by decide),
      orderSymbol_eq_zero_of_lt hw.1 (by decide), add_zero, add_zero, hs]⟩

omit [Fintype σ] [DecidableEq σ] in
private theorem order_smul_le {A : PolyWeyl.WeylAlgebra σ R} {k : ℕ}
    (h : opOrder A ≤ k) (c : R) : opOrder (c • A) ≤ k := by
  change (normalEquiv.symm (c • A)).support.sup _ ≤ k
  rw [map_smul]
  apply (Finset.sup_mono ?_).trans h
  intro m hm
  rw [Finsupp.mem_support_iff, Finsupp.smul_apply] at hm
  exact Finsupp.mem_support_iff.mpr (fun hz => hm (by simp [hz]))

omit [DecidableEq σ] in
private theorem lie_D_sq_symbol (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R)
    (n : σ) (w : σ → R) (hω : ∀ j, ω f n j = C (w j)) :
    opOrder ⁅L₀ f η, D f n * D f n⁆ ≤ 2 ∧
    orderSymbol 2 ⁅L₀ f η, D f n * D f n⁆ =
      ∑ j, (2 * w j) • (X (Sum.inr n) * X (Sum.inr j)) := by
  let g := (2⁻¹ : R) • pderiv n η
  have hcomm : D f n * M g = M g * D f n + M (pderiv n g) := by
    rw [← lie_D_M f n g, Ring.lie_def]
    abel
  rw [lie_product, lie_D_const f η n w hω, ← M_smul]
  change opOrder (((∑ j, w j • D f j) + M g) * D f n +
    D f n * ((∑ j, w j • D f j) + M g)) ≤ 2 ∧ _
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [hcomm]
  have h1 := order_symbol_M_mul_D f g n
  have h0 := (opOrder_M (pderiv n g)).le
  have hsum (i j : σ) := order_symbol_D_mul_D f i j
  refine ⟨opOrder_add_le
    (opOrder_add_le (opOrder_sum_le _ _ fun j _ => order_smul_le (hsum j n).1 _) (h1.1.trans (by decide)))
    (opOrder_add_le (opOrder_sum_le _ _ fun j _ => order_smul_le (hsum n j).1 _)
      (opOrder_add_le (h1.1.trans (by decide)) (h0.trans (by decide)))), ?_⟩
  have hz := orderSymbol_eq_zero_of_lt h1.1 (by decide : 1 < 2)
  dsimp only [g] at hz
  simp only [map_add, map_sum, map_smul, hz, orderSymbol_eq_zero_of_lt h1.1 (by decide : 1 < 2),
    orderSymbol_eq_zero_of_lt h0 (by decide : 0 < 2), add_zero, (hsum _ _).2,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (X (Sum.inr j)), two_mul, add_smul]

omit [DecidableEq σ] in
private theorem lie_vector_symbol (f : σ → MvPolynomial σ R) (η g : MvPolynomial σ R)
    (j : σ) :
    opOrder ⁅L₀ f η, M g * D f j⁆ ≤ 2 ∧
    orderSymbol 2 ⁅L₀ f η, M g * D f j⁆ =
      ∑ i : σ, rename Sum.inl (pderiv i g) * (X (Sum.inr j) * X (Sum.inr i)) := by
  obtain ⟨ho, hs⟩ := order_symbol_M_mul_D f g j
  obtain ⟨ho', hs'⟩ := orderSymbol_lie_L₀ f η _ 1 ho
  refine ⟨ho', ?_⟩
  rw [hs', hs, symbolTransport_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_mul, pderiv_X_of_ne (by simp), mul_zero, add_zero,
    pderiv_rename Sum.inl_injective]
  ring

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem pderiv_degree_le (i : σ) (g : MvPolynomial σ R) :
    (pderiv i g).totalDegree ≤ g.totalDegree - 1 := by
  classical
  rw [MvPolynomial.totalDegree_eq]
  refine Finset.sup_le (fun m hm => ?_)
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hcoeff : g.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro hz
    simp [hz] at hm
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hle
  have hcard : Multiset.card (Finsupp.toMultiset m) = m.sum fun _ e => e := by
    simp [Finsupp.card_toMultiset]
    rfl
  rw [hcard]
  omega

/-- The normal form in the covariant derivatives for quadratic `q`. -/
theorem A2_quadratic_eq (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (n : σ)
    (w : σ → R) (q : Polynomial R) (hω : ∀ j, ω f n j = C (w j)) (hq : q.natDegree ≤ 2) :
    let v := firstMultiplier η n q
    let c := q.derivative.derivative.coeff 0
    let b := fun j => w j • zpoly n q.derivative + pderiv j v
    let r := zpoly n q.derivative * ((2⁻¹ : R) • pderiv n η) + (2⁻¹ : R) • laplacian v
    chain f η n w q 1 = c • (D f n * D f n) + (∑ j, M (b j) * D f j) + M r := by
  intro v c b r
  have hcdeg : q.derivative.derivative.natDegree ≤ 0 := by
    have h1 := Polynomial.natDegree_derivative_le q
    have h2 := Polynomial.natDegree_derivative_le q.derivative
    omega
  have hq2 : zpoly n q.derivative.derivative = C c := by
    rw [Polynomial.eq_C_of_natDegree_le_zero hcdeg]
    simp [zpoly, c]
  have hq3 : zpoly n q.derivative.derivative.derivative = 0 := by
    rw [Polynomial.derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero hcdeg)]
    simp [zpoly]
  rw [A2_eq f η n w q hω, hq2, hq3, M_zero, smul_zero, add_zero, M_C, ← Algebra.smul_def,
    mul_add, Finset.mul_sum, ← M_smul, ← M_mul]
  simp only [b, r, M_add, M_smul, add_mul, Finset.sum_add_distrib, smul_mul_assoc,
    ← mul_smul_comm]
  have hterm (j : σ) :
      M (zpoly n q.derivative) * (w j • D f j) =
        (w j • M (zpoly n q.derivative)) * D f j := by
    rw [mul_smul_comm, smul_mul_assoc]
  simp only [hterm]
  abel

/-- Full third commutator, including the lower-order terms.
Here `B` and `δ` are the explicit commutators with a multiplier and with `D_j`. -/
theorem A3_eq (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (n : σ)
    (w : σ → R) (q : Polynomial R) (hω : ∀ j, ω f n j = C (w j)) (hq : q.natDegree ≤ 2) :
    let v := firstMultiplier η n q
    let c := q.derivative.derivative.coeff 0
    let b := fun j => w j • zpoly n q.derivative + pderiv j v
    let r := zpoly n q.derivative * ((2⁻¹ : R) • pderiv n η) + (2⁻¹ : R) • laplacian v
    let B := fun g => (∑ i, M (pderiv i g) * D f i) + (2⁻¹ : R) • M (laplacian g)
    let δ := fun j => (∑ i, M (ω f j i) * D f i) +
      (2⁻¹ : R) • M (∑ i, pderiv i (ω f j i)) + (2⁻¹ : R) • M (pderiv j η)
    chain f η n w q 2 = c • (δ n * D f n + D f n * δ n) +
      (∑ j, (B (b j) * D f j + M (b j) * δ j)) + B r := by
  intro v c b r B δ
  change ⁅L₀ f η, chain f η n w q 1⁆ = _
  have h₂ : chain f η n w q 1 =
      c • (D f n * D f n) + (∑ j, M (b j) * D f j) + M r :=
    A2_quadratic_eq f η n w q hω hq
  rw [h₂, lie_add, lie_add, lie_smul, lie_product, lie_sum]
  simp only [lie_product, ComplementBrackets.lie_L₀_D, lemma_2_14_0, B, δ, laplacian]

/-- At the third commutator, the two leading contributions from the quadratic
term and the vector field give a constant-coefficient symbol plus the tail. -/
theorem A3_symbol (f : σ → MvPolynomial σ R) (P : MvPolynomial σ R) (n : σ)
    (w : σ → R) (q u : Polynomial R) (hω : ∀ j, ω f n j = C (w j))
    (hq : q.natDegree ≤ 2) (hP : P.totalDegree ≤ 3) :
    ∃ s : MvPolynomial σ R,
      opOrder (chain f (P + zpoly n u) n w q 2) ≤ 2 ∧
      orderSymbol 2 (chain f (P + zpoly n u) n w q 2) =
        rename Sum.inr s + (2⁻¹ : R) •
          (rename Sum.inl (zpoly n (Polynomial.derivative^[3] u)) * X (Sum.inr n) ^ 2) := by
  classical
  let η := P + zpoly n u
  let v := firstMultiplier η n q
  let c := q.derivative.derivative.coeff 0
  have hcdeg : q.derivative.derivative.natDegree ≤ 0 := by
    have h1 := Polynomial.natDegree_derivative_le q
    have h2 := Polynomial.natDegree_derivative_le q.derivative
    omega
  have hq2 : zpoly n q.derivative.derivative = C c := by
    rw [Polynomial.eq_C_of_natDegree_le_zero hcdeg]
    simp [zpoly, c]
  let b : σ → MvPolynomial σ R := fun j => w j • zpoly n q.derivative + pderiv j v
  let r := zpoly n q.derivative * ((2⁻¹ : R) • pderiv n η) +
    (2⁻¹ : R) • laplacian v
  have hA2 : chain f η n w q 1 =
      c • (D f n * D f n) + (∑ j, M (b j) * D f j) + M r :=
    A2_quadratic_eq f η n w q hω hq
  let a : σ → σ → R := fun i j =>
    (if i = n then w j * c else 0) + (2⁻¹ : R) * (pderiv i (pderiv j (pderiv n P))).coeff 0
  have hconst (i j : σ) : pderiv i (pderiv j (pderiv n P)) =
      C ((pderiv i (pderiv j (pderiv n P))).coeff 0) := by
    have h1 := pderiv_degree_le n P
    have h2 := pderiv_degree_le j (pderiv n P)
    have h3 := pderiv_degree_le i (pderiv j (pderiv n P))
    exact totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have hb (i j : σ) : pderiv i (b j) =
      C (a i j) + if i = n ∧ j = n then (2⁻¹ : R) •
        zpoly n u.derivative.derivative.derivative else 0 := by
    simp only [b, v, firstMultiplier, η, hq2, map_add, Derivation.map_smul, pderiv_C, zero_add,
      pderiv_zpoly, ite_true]
    nth_rw 1 [hconst i j]
    by_cases hi : i = n <;> by_cases hj : j = n <;>
      simp [hi, hj, pderiv_zpoly, a, Algebra.smul_def, algebraMap_eq]
    ring
  let s : MvPolynomial σ R :=
    c • (∑ j, (2 * w j) • (X n * X j)) +
      ∑ j, ∑ i, C (a i j) * (X j * X i)
  refine ⟨s, ?_⟩
  change opOrder ⁅L₀ f η, chain f η n w q 1⁆ ≤ 2 ∧
    orderSymbol 2 ⁅L₀ f η, chain f η n w q 1⁆ = _
  rw [hA2, lie_add, lie_add, lie_smul, lie_sum]
  have hd := lie_D_sq_symbol f η n w hω
  have hv (j : σ) := lie_vector_symbol f η (b j) j
  have hr := orderSymbol_lie_L₀ f η (M r) 0 (opOrder_M r).le
  refine ⟨opOrder_add_le
    (opOrder_add_le (order_smul_le hd.1 c) (opOrder_sum_le _ _ fun j _ => (hv j).1))
    (hr.1.trans (by decide)), ?_⟩
  simp only [map_add, map_smul, map_sum, hd.2, (hv _).2,
    orderSymbol_eq_zero_of_lt hr.1 (by decide : 1 < 2), add_zero, hb, s,
    rename_C, rename_X, map_mul, add_mul, Finset.sum_add_distrib]
  rw [add_assoc, add_right_inj, add_right_inj]
  rw [Finset.sum_eq_single n (fun j _ hj => by simp [hj])
    (fun h => (h (Finset.mem_univ n)).elim),
    Finset.sum_eq_single n (fun i _ hi => by simp [hi])
    (fun h => (h (Finset.mem_univ n)).elim)]
  simp only [and_self, ite_true, map_smul, smul_mul_assoc, pow_two]
  rfl

omit [DecidableEq σ] in
/-- Higher symbols from the second-order symbol of `A₃`. -/
theorem lemma34_symbol (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (n : σ)
    (w : σ → R) (q u : Polynomial R) (s : MvPolynomial σ R)
    (ho : opOrder (chain f η n w q 2) ≤ 2)
    (hs : orderSymbol 2 (chain f η n w q 2) =
      rename Sum.inr s + (2⁻¹ : R) •
        (rename Sum.inl (zpoly n (Polynomial.derivative^[3] u)) * X (Sum.inr n) ^ 2))
    (k : ℕ) :
    opOrder (chain f η n w q (k + 2)) ≤ k + 2 ∧
    orderSymbol (k + 2) (chain f η n w q (k + 2)) =
      rename Sum.inr (if k = 0 then s else 0) + (2⁻¹ : R) •
        (rename Sum.inl (zpoly n (Polynomial.derivative^[k + 3] u)) * X (Sum.inr n) ^ (k + 2)) := by
  classical
  induction k with
  | zero => exact ⟨ho, by simpa only [Nat.zero_add, ite_true] using hs⟩
  | succ k ih =>
    have h := orderSymbol_lie_L₀ f η _ (k + 2) ih.1
    have hc : chain f η n w q (k + 1 + 2) = ⁅L₀ f η, chain f η n w q (k + 2)⁆ := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, chain, Function.iterate_succ_apply']
      rfl
    rw [hc, show k + 1 + 2 = k + 2 + 1 by omega]
    refine ⟨h.1, ?_⟩
    rw [h.2, ih.2, map_add, map_smul]
    have hz : symbolTransport (rename Sum.inr (if k = 0 then s else 0)) = 0 := by
      simp [symbolTransport_apply, pderiv_momentum_rename]
    rw [hz, zero_add, ite_eq_right (Nat.succ_ne_zero _), map_zero, zero_add]
    congr 1
    have hd : Polynomial.derivative^[k + 1 + 3] u =
        Polynomial.derivative (Polynomial.derivative^[k + 3] u) := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, Function.iterate_succ_apply']
    rw [symbolTransport_apply, hd]
    have hx : ∀ i : σ, pderiv (Sum.inl i) (X (Sum.inr n) ^ (k + 2) : WeylPhase σ R) = 0 := by
      intro i
      rw [pderiv_pow, pderiv_X_of_ne (by simp), mul_zero]
    simp_rw [pderiv_mul, hx, mul_zero, add_zero, pderiv_rename Sum.inl_injective, pderiv_zpoly]
    rw [Finset.sum_eq_single n (fun i _ hi => by rw [ite_eq_right hi]; simp)
      (fun h => (h (Finset.mem_univ n)).elim), ite_eq_left rfl, pow_succ]
    ring

omit [DecidableEq σ] in
/-- Lemma 3.4's degree conclusion from the calculated symbol of `A₃`. -/
theorem lemma_3_4_of_A3 (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (n : σ)
    (w : σ → R) (q u : Polynomial R) (s : MvPolynomial σ R)
    (ho : opOrder (chain f η n w q 2) ≤ 2)
    (hs : orderSymbol 2 (chain f η n w q 2) =
      rename Sum.inr s + (2⁻¹ : R) •
        (rename Sum.inl (zpoly n (Polynomial.derivative^[3] u)) * X (Sum.inr n) ^ 2))
    {E : LieSubalgebra R (PolyWeyl.WeylAlgebra σ R)} (hL : L₀ f η ∈ E)
    (hT : D f n + M (zpoly n q) ∈ E) (hw : (∑ j, w j • D f j) ∈ E)
    (hfin : Module.Finite R E) : u.natDegree ≤ 3 := by
  by_contra hdeg
  obtain ⟨k, hk⟩ : ∃ k, u.natDegree = k + 4 := ⟨u.natDegree - 4, by omega⟩
  have hmem (j : ℕ) : chain f η n w q j ∈ E := by
    unfold chain
    induction j with
    | zero => exact E.sub_mem (E.lie_mem hL hT) hw
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact E.lie_mem hL ih
  set ψ := Polynomial.derivative^[k + 3] u with hψ
  have hψdeg : ψ.natDegree ≤ 1 := by
    have := Polynomial.natDegree_iterate_derivative u (k + 3)
    rw [← hψ] at this
    omega
  have hψeq := Polynomial.eq_X_add_C_of_natDegree_le_one hψdeg
  have ha : ψ.coeff 1 ≠ 0 := by
    rw [hψ, Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne') ?_
    have : u.coeff (1 + (k + 3)) = u.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hk]
      congr 1
      omega
    rw [this]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hk)
  have hψ' : Polynomial.derivative^[k + 1 + 3] u = Polynomial.C (ψ.coeff 1) := by
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Function.iterate_succ_apply', ← hψ, hψeq]
    simp
  obtain ⟨hQ, hsQ⟩ := lemma34_symbol f η n w q u s ho hs k
  obtain ⟨hP, hsP⟩ := lemma34_symbol f η n w q u s ho hs (k + 1)
  rw [← hψ, hψeq] at hsQ
  rw [hψ', ite_eq_right (Nat.succ_ne_zero _), map_zero, zero_add] at hsP
  have hhalf : (2⁻¹ : R) * ψ.coeff 1 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (by norm_num)) ha
  refine not_finite_of_growth (q := k + 1) (p := k + 1 + 2) n
    (by simpa only [Nat.add_assoc] using hQ) hP ((2⁻¹ : R) * ψ.coeff 1)
    ((2⁻¹ : R) * ψ.coeff 0) ((2⁻¹ : R) * ψ.coeff 1) (if k = 0 then s else 0)
    ?_ ?_ hhalf hhalf (by omega) (by omega) (hmem (k + 2)) (hmem (k + 1 + 2)) hfin
  · rw [show k + 1 + 1 = k + 2 by omega, hsQ]
    simp only [zpoly, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, rename_C,
      rename_X, Algebra.smul_def, algebraMap_eq, map_mul]
    ring
  · rw [hsP]
    simp [zpoly, Algebra.smul_def, mul_assoc]

/-- The stage `m = k + 4` has order at most `m - 1` and the pure tail symbol. -/
theorem higher_symbol (f : σ → MvPolynomial σ R) (P : MvPolynomial σ R) (n : σ)
    (w : σ → R) (q u : Polynomial R) (hω : ∀ j, ω f n j = C (w j))
    (hq : q.natDegree ≤ 2) (hP : P.totalDegree ≤ 3) (k : ℕ) :
    opOrder (chain f (P + zpoly n u) n w q (k + 3)) ≤ k + 3 ∧
    orderSymbol (k + 3) (chain f (P + zpoly n u) n w q (k + 3)) =
      (2⁻¹ : R) • (rename Sum.inl (zpoly n (Polynomial.derivative^[k + 4] u)) *
        X (Sum.inr n) ^ (k + 3)) := by
  obtain ⟨s, ho, hs⟩ := A3_symbol f P n w q u hω hq hP
  simpa only [ite_eq_right (Nat.succ_ne_zero k), map_zero, zero_add] using
    lemma34_symbol f (P + zpoly n u) n w q u s ho hs (k + 1)

/-- **Lemma 3.4 (polynomial tail).**  If the finite-dimensional Lie subalgebra
contains `L₀`, `T = D_n + q(z)`, and the Wong correction, then `deg u ≤ 3`. -/
theorem lemma_3_4 (f : σ → MvPolynomial σ R) (P : MvPolynomial σ R) (n : σ)
    (w : σ → R) (q u : Polynomial R) (hω : ∀ j, ω f n j = C (w j))
    (hq : q.natDegree ≤ 2) (hP : P.totalDegree ≤ 3)
    {E : LieSubalgebra R (PolyWeyl.WeylAlgebra σ R)} (hL : L₀ f (P + zpoly n u) ∈ E)
    (hT : D f n + M (zpoly n q) ∈ E) (hw : (∑ j, w j • D f j) ∈ E)
    (hfin : Module.Finite R E) : u.natDegree ≤ 3 := by
  obtain ⟨s, ho, hs⟩ := A3_symbol f P n w q u hω hq hP
  exact lemma_3_4_of_A3 f _ n w q u s ho hs hL hT hw hfin

end

end MitterLean.CorankOneGrowth34
