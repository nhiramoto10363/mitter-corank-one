module

public import MitterLean.Operators.PolyWeyl
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Support

@[expose] public section

/-!
# Principal symbols and differential order

The commutator with the generator transports the principal symbol by
the free quadratic Hamiltonian. Strictly increasing orders yield a
linearly independent sequence and rule out finite dimensionality.
-/

namespace MitterLean.PolyWeyl.WeylAlgebra

open MvPolynomial

variable {σ R : Type*} [Field R] [CharZero R]

abbrev weight (α : σ →₀ ℕ) : ℕ := α.sum fun _ k => k

private theorem weight_add (α β : σ →₀ ℕ) : weight (α + β) = weight α + weight β :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private theorem weight_step (i : σ) (α : σ →₀ ℕ) :
    weight (Finsupp.single i 1 + α) = weight α + 1 := by
  simp [weight_add, weight, Finsupp.sum_single_index, Nat.add_comm]

private theorem weight_eq_zero (α : σ →₀ ℕ) (h : weight α = 0) : α = 0 := by
  classical
  ext i
  have hi : α i ≤ weight α := by
    by_cases hm : i ∈ α.support
    · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
    · simp [Finsupp.notMem_support_iff.mp hm]
  simpa using Nat.eq_zero_of_le_zero (h ▸ hi)

theorem order_iff (P : WeylAlgebra σ R) (j : ℕ) :
    opOrder P ≤ j ↔ ∀ α, opCoeff P α ≠ 0 → weight α ≤ j := by
  unfold opOrder opCoeff
  simp only [Finset.sup_le_iff, Finsupp.mem_support_iff]

/-- Nonzero operators of strictly increasing differential order are linearly independent.
The nonzero hypothesis is needed because the order of zero is defined to be zero. -/
theorem linearIndependent_of_strictMono_opOrder (P : ℕ → WeylAlgebra σ R)
    (hne : ∀ j, P j ≠ 0) (hmono : StrictMono (fun j => opOrder (P j))) :
    LinearIndependent R P := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  by_contra hc_ne
  have hs := Finsupp.support_nonempty_iff.mpr hc_ne
  let j := c.support.max' hs
  have hj : j ∈ c.support := Finset.max'_mem _ hs
  let normal := (normalEquiv (σ := σ) (R := R)).symm
  have hnormal : (normal (P j)).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (by simpa [normal] using hne j)
  obtain ⟨α, hα, hweight⟩ := Finset.exists_mem_eq_sup _ hnormal weight
  change opOrder (P j) = weight α at hweight
  let coeff : WeylAlgebra σ R →ₗ[R] MvPolynomial σ R :=
    (Finsupp.lapply α).comp normal.toLinearMap
  have hsum : ∑ k ∈ c.support, c k • P k = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hc
  have hcoeff : ∑ k ∈ c.support, c k • opCoeff (P k) α = 0 := by
    change ∑ k ∈ c.support, c k • coeff (P k) = 0
    simpa only [map_sum, map_smul, map_zero] using congrArg coeff hsum
  have hrest : ∑ k ∈ c.support.erase j, c k • opCoeff (P k) α = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_erase] at hk
    have hlt : k < j := lt_of_le_of_ne (Finset.le_max' _ _ hk.2) hk.1
    have hz : opCoeff (P k) α = 0 := by
      by_contra h
      have hle := (order_iff (P k) _).1 le_rfl α h
      rw [← hweight] at hle
      exact (not_le_of_gt (hmono hlt)) hle
    rw [hz, smul_zero]
  rw [← Finset.add_sum_erase c.support (fun k => c k • opCoeff (P k) α) hj,
    hrest, add_zero] at hcoeff
  exact smul_ne_zero (Finsupp.mem_support_iff.mp hj) (Finsupp.mem_support_iff.mp hα) hcoeff

/-- A submodule containing a sequence of nonzero operators of strictly increasing
differential order is infinite-dimensional. -/
theorem not_finite_of_strictMono_opOrder {E : Submodule R (WeylAlgebra σ R)}
    (P : ℕ → WeylAlgebra σ R) (hmem : ∀ j, P j ∈ E) (hne : ∀ j, P j ≠ 0)
    (hmono : StrictMono (fun j => opOrder (P j))) : ¬ Module.Finite R E := by
  intro hfin
  let seq : ℕ → E := fun j => ⟨P j, hmem j⟩
  have hli : LinearIndependent R (E.subtype ∘ seq) :=
    linearIndependent_of_strictMono_opOrder P hne hmono
  exact Module.Finite.not_linearIndependent_of_infinite seq
    (LinearIndependent.of_comp E.subtype hli)

private theorem coeff_term (α : σ →₀ ℕ) (a : MvPolynomial σ R) :
    normalEquiv.symm (M a * delPow α) = Finsupp.single α a := by
  apply normalEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (normalEval_single α a).symm

private theorem order_term (α : σ →₀ ℕ) (a : MvPolynomial σ R) :
    opOrder (M a * delPow α) ≤ weight α := by
  classical
  apply (order_iff _ _).2
  intro β hb
  unfold opCoeff at hb
  rw [coeff_term, Finsupp.single_apply] at hb
  split at hb
  · subst β
    exact le_rfl
  · contradiction

/-- Operators of differential order at most `j` form a submodule. -/
def orderLE (j : ℕ) : Submodule R (WeylAlgebra σ R) where
  carrier := {P | opOrder P ≤ j}
  zero_mem' := (order_iff _ _).2 (by simp [opCoeff])
  add_mem' := by
    intro P Q hp hq
    apply (order_iff _ _).2
    intro α h
    by_contra! hlt
    have hp' : opCoeff P α = 0 := not_not.mp (mt ((order_iff P j).1 hp α) (not_le.mpr hlt))
    have hq' : opCoeff Q α = 0 := not_not.mp (mt ((order_iff Q j).1 hq α) (not_le.mpr hlt))
    apply h
    simp only [opCoeff, map_add, Finsupp.add_apply] at hp' hq' ⊢
    rw [hp', hq', add_zero]
  smul_mem' := by
    intro c P hp
    apply (order_iff _ _).2
    intro α h
    apply (order_iff P j).1 hp α
    intro hz
    apply h
    simp only [opCoeff, map_smul, Finsupp.smul_apply] at hz ⊢
    rw [hz, smul_zero]

private theorem order_induction {j : ℕ} (P : WeylAlgebra σ R) (h : opOrder P ≤ j)
    {motive : WeylAlgebra σ R → Prop} (hz : motive 0)
    (ha : ∀ A B, motive A → motive B → motive (A + B))
    (ht : ∀ α a, weight α ≤ j → motive (M a * delPow α)) : motive P := by
  let F := (normalEquiv (R := R) (σ := σ)).symm P
  have hP : P = ∑ α ∈ F.support, M (F α) * delPow α := by
    calc
      P = normalEquiv F := (normalEquiv.apply_symm_apply P).symm
      _ = _ := by simp [normalEquiv, normalEval, Finsupp.lsum, Finsupp.sum]
  rw [hP]
  apply Finset.sum_induction _ _ ha hz
  intro α hα
  exact ht α (F α) ((order_iff P j).1 h α (Finsupp.mem_support_iff.mp hα))

/-- Phase polynomials use the same variable convention as SupportSymbols. -/
abbrev WeylPhase (σ R : Type*) [CommSemiring R] := MvPolynomial (σ ⊕ σ) R

noncomputable def momentum (α : σ →₀ ℕ) : WeylPhase σ R :=
  rename Sum.inr (monomial α 1)

/-- The degree-j symbol in the ordinary partial derivative normal form. -/
noncomputable def orderSymbol (j : ℕ) : WeylAlgebra σ R →ₗ[R] WeylPhase σ R := by
  classical
  exact (Finsupp.lsum R (fun α =>
    if weight α = j then
      (LinearMap.mulRight R (momentum α)).comp (rename Sum.inl).toLinearMap
    else 0)).comp normalEquiv.symm.toLinearMap

@[simp] private theorem symbol_term (j : ℕ) (α : σ →₀ ℕ) (a : MvPolynomial σ R) :
    orderSymbol j (M a * delPow α) =
      if weight α = j then rename Sum.inl a * momentum α else 0 := by
  classical
  simp only [orderSymbol, LinearMap.comp_apply, LinearEquiv.coe_coe, coeff_term,
    Finsupp.lsum_single]
  split <;> rfl

private theorem symbol_vanish {j k : ℕ} {P : WeylAlgebra σ R}
    (h : opOrder P ≤ j) (hlt : j < k) : orderSymbol k P = 0 := by
  apply order_induction P h
  · simp
  · intro A B ha hb; simp [ha, hb]
  · intro α a hα; simp [Nat.ne_of_lt (hα.trans_lt hlt)]

omit [CharZero R] in
private theorem term_mul_del (i : σ) (α : σ →₀ ℕ) (a : MvPolynomial σ R) :
    M a * delPow α * del i = M a * delPow (Finsupp.single i 1 + α) := by
  rw [mul_assoc, add_comm, delPow_add, delPow_single, pow_one]

private theorem order_mul_M {P : WeylAlgebra σ R} {j : ℕ} (h : opOrder P ≤ j)
    (a : MvPolynomial σ R) : opOrder (M a * P) ≤ j := by
  change M a * P ∈ orderLE j
  apply order_induction P h
  · simp
  · intro A B ha hb; rw [mul_add]; exact (orderLE j).add_mem ha hb
  · intro α b hα; rw [← mul_assoc, ← M_mul]; exact (order_term α _).trans hα

private theorem order_mul_del {P : WeylAlgebra σ R} {j : ℕ} (h : opOrder P ≤ j)
    (i : σ) : opOrder (P * del i) ≤ j + 1 := by
  change P * del i ∈ orderLE (j + 1)
  apply order_induction P h
  · simp
  · intro A B ha hb; rw [add_mul]; exact (orderLE _).add_mem ha hb
  · intro α b hα
    rw [term_mul_del]
    exact (order_term _ _).trans (by rw [weight_step]; omega)

omit [CharZero R] in
private theorem lie_product_right (A B C : WeylAlgebra σ R) :
    ⁅A, B * C⁆ = ⁅A, B⁆ * C + B * ⁅A, C⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

omit [CharZero R] in
private theorem lie_product_left (A B C : WeylAlgebra σ R) :
    ⁅A * B, C⁆ = A * ⁅B, C⁆ + ⁅A, C⁆ * B := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

omit [CharZero R] in
private theorem lie_del_term (i : σ) (α : σ →₀ ℕ) (a : MvPolynomial σ R) :
    ⁅del (R := R) i, M a * delPow α⁆ = M (pderiv i a) * delPow α := by
  have hcomm : ⁅del (R := R) i, delPow (R := R) α⁆ = 0 := by
    have hr : delPow α * del (R := R) i = delPow (α + Finsupp.single i 1) := by
      rw [delPow_add, delPow_single, pow_one]
    rw [Ring.lie_def, del_mul_delPow, hr, add_comm, sub_self]
  rw [lie_product_right, lie_del_M, hcomm, mul_zero, add_zero]

omit [CharZero R] in
private theorem lie_M_del (b : MvPolynomial σ R) (i : σ) :
    ⁅M b, del i⁆ = M (-pderiv i b) := by
  rw [← lie_skew, lie_del_M]
  exact (map_neg (MAlgHom (σ := σ) (R := R)) _).symm

private theorem exists_weight_step {α : σ →₀ ℕ} (hα : α ≠ 0) :
    ∃ i β, α = Finsupp.single i 1 + β := by
  classical
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα
  have hp : Finsupp.single i 1 ≤ α := by
    intro k
    by_cases hk : k = i
    · subst k; simpa using Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    · simp [Finsupp.single_eq_of_ne hk]
  exact ⟨i, α - Finsupp.single i 1, (add_tsub_cancel_of_le hp).symm⟩

private theorem order_lie_M_delPow (b : MvPolynomial σ R) (α : σ →₀ ℕ) (j : ℕ)
    (h : weight α ≤ j + 1) : opOrder (⁅M b, delPow α⁆ : WeylAlgebra σ R) ≤ j := by
  classical
  induction j generalizing α b with
  | zero =>
    by_cases hα : α = 0
    · subst α; simp [delPow_zero, Ring.lie_def, opOrder]
    · obtain ⟨i, β, he⟩ := exists_weight_step hα
      have hw : weight β = 0 := by rw [he, weight_step] at h; omega
      have hz : β = 0 := weight_eq_zero β hw
      rw [he, hz, add_zero, delPow_single, pow_one, lie_M_del, opOrder_M]
  | succ j ih =>
    by_cases hα : α = 0
    · subst α; simp [delPow_zero, Ring.lie_def, opOrder]
    · obtain ⟨i, β, he⟩ := exists_weight_step hα
      have hw : weight β ≤ j + 1 := by rw [he, weight_step] at h; omega
      rw [he, add_comm (Finsupp.single i 1) β, delPow_add, delPow_single, pow_one,
        lie_product_right, lie_M_del]
      change _ ∈ orderLE (j + 1)
      apply (orderLE _).add_mem (order_mul_del (ih b β hw) i)
      -- Move the coefficient to the left using the commutator of the shorter derivative word.
      have he' : delPow β * M (-pderiv i b) =
          M (-pderiv i b) * delPow β - ⁅M (-pderiv i b), delPow β⁆ := by
        simp only [Ring.lie_def]
        abel
      rw [he']
      exact (orderLE _).sub_mem ((order_term β _).trans hw)
        ((ih (-pderiv i b) β hw).trans (Nat.le_succ _))

private theorem order_lie_M {P : WeylAlgebra σ R} {j : ℕ} (h : opOrder P ≤ j + 1)
    (b : MvPolynomial σ R) : opOrder ⁅M b, P⁆ ≤ j := by
  change ⁅M b, P⁆ ∈ orderLE j
  apply order_induction P h
  · simp
  · intro A B ha hb; rw [lie_add]; exact (orderLE _).add_mem ha hb
  · intro α a hα
    rw [lie_product_right, lie_M_M, zero_mul, zero_add]
    exact order_mul_M (order_lie_M_delPow b α j hα) a

private theorem order_lie_M_del_left {P : WeylAlgebra σ R} {j : ℕ}
    (h : opOrder P ≤ j) (b : MvPolynomial σ R) (i : σ) :
    opOrder ⁅M b * del i, P⁆ ≤ j := by
  change ⁅M b * del i, P⁆ ∈ orderLE j
  apply order_induction P h
  · simp
  · intro A B ha hb; rw [lie_add]; exact (orderLE _).add_mem ha hb
  · intro α a hα
    rw [lie_product_left, lie_del_term, ← mul_assoc, ← M_mul]
    refine (orderLE _).add_mem ((order_term α _).trans hα) ?_
    cases j with
    | zero =>
      have hz : α = 0 := weight_eq_zero α (Nat.eq_zero_of_le_zero hα)
      subst α
      simp [delPow_zero, lie_M_M]
    | succ j =>
      exact order_mul_del (order_lie_M ((order_term α a).trans hα) b) i

omit [CharZero R] in
private theorem del_mul_term (i : σ) (α : σ →₀ ℕ) (a : MvPolynomial σ R) :
    del (R := R) i * (M a * delPow α) =
      M (pderiv i a) * delPow α + M a * delPow (Finsupp.single i 1 + α) := by
  have h := lie_del_term i α a
  rw [Ring.lie_def, term_mul_del, sub_eq_iff_eq_add] at h
  exact h

omit [CharZero R] in
private theorem lie_del_sq_term (i : σ) (α : σ →₀ ℕ) (a : MvPolynomial σ R) :
    ⁅del (R := R) i ^ 2, M a * delPow α⁆ =
      M (pderiv i (pderiv i a)) * delPow α +
        (2 : R) • (M (pderiv i a) * delPow (Finsupp.single i 1 + α)) := by
  rw [pow_two, lie_product_left, lie_del_term, del_mul_term, term_mul_del, add_assoc, two_smul]

omit [CharZero R] in
/-- A polynomial in the momentum variables has zero position derivative. -/
theorem pderiv_momentum_rename (i : σ) (a : MvPolynomial σ R) :
    pderiv (Sum.inl i) (rename Sum.inr a : WeylPhase σ R) = 0 := by
  induction a using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [Derivation.leibniz, hp]

omit [CharZero R] in
private theorem pderiv_momentum (i : σ) (α : σ →₀ ℕ) :
    pderiv (Sum.inl i) (momentum (R := R) α) = 0 :=
  pderiv_momentum_rename i (monomial α 1)

omit [CharZero R] in
private theorem momentum_step (i : σ) (α : σ →₀ ℕ) :
    momentum (R := R) (Finsupp.single i 1 + α) = X (Sum.inr i) * momentum α := by
  unfold momentum
  rw [← rename_X (Sum.inr : σ → σ ⊕ σ), ← map_mul]
  simp [X]

noncomputable def transportTerm (i : σ) : WeylPhase σ R →ₗ[R] WeylPhase σ R :=
  (LinearMap.mulLeft R (X (Sum.inr i))).comp (pderiv (Sum.inl i)).toLinearMap

omit [CharZero R] in
private theorem transportTerm_momentum (i : σ) (α : σ →₀ ℕ) (a : MvPolynomial σ R) :
    transportTerm i (rename Sum.inl a * momentum α) =
      rename Sum.inl (pderiv i a) * momentum (Finsupp.single i 1 + α) := by
  change X (Sum.inr i) * pderiv (Sum.inl i) (rename Sum.inl a * momentum α) = _
  rw [Derivation.leibniz, pderiv_momentum, smul_zero, zero_add,
    smul_eq_mul, pderiv_rename Sum.inl_injective, momentum_step]
  ac_rfl

private theorem del_sq_transport {P : WeylAlgebra σ R} {j : ℕ} (h : opOrder P ≤ j) (i : σ) :
    ⁅del (R := R) i ^ 2, P⁆ ∈ orderLE (j + 1) ∧
      orderSymbol (j + 1) ⁅del (R := R) i ^ 2, P⁆ = (2 : R) • transportTerm i (orderSymbol j P) := by
  apply order_induction P h
  · simp
  · intro A B ha hb
    rw [lie_add]
    exact ⟨(orderLE _).add_mem ha.1 hb.1, by simp [ha.2, hb.2, smul_add]⟩
  · intro α a hα
    rw [lie_del_sq_term]
    constructor
    · exact (orderLE _).add_mem ((order_term α _).trans (by omega))
        ((orderLE _).smul_mem _ ((order_term _ _).trans (by rw [weight_step]; omega)))
    · have hne : weight α ≠ j + 1 := by omega
      simp [hne, weight_step]
      by_cases he : weight α = j
      · simp [he, transportTerm_momentum]
      · simp [he]

private theorem order_lie_of_order_le_one {A P : WeylAlgebra σ R} {j : ℕ}
    (hA : opOrder A ≤ 1) (hP : opOrder P ≤ j) : opOrder ⁅A, P⁆ ≤ j := by
  change ⁅A, P⁆ ∈ orderLE j
  apply order_induction A hA
  · simp
  · intro B C hB hC
    rw [add_lie]
    exact (orderLE _).add_mem hB hC
  · intro α a hα
    by_cases hzero : α = 0
    · subst α
      rw [delPow_zero, mul_one]
      exact order_lie_M (hP.trans (Nat.le_succ j)) a
    · obtain ⟨i, β, he⟩ := exists_weight_step hzero
      have hw : weight β = 0 := by rw [he, weight_step] at hα; omega
      rw [he, weight_eq_zero β hw, add_zero, delPow_single, pow_one]
      exact order_lie_M_del_left hP a i

/-- A constant pure second derivative transports the input symbol in its own direction,
including with an arbitrary first-order perturbation. -/
theorem orderSymbol_lie_del_sq {P : WeylAlgebra σ R} {j : ℕ} (h : opOrder P ≤ j)
    (i : σ) (c : R) (A : WeylAlgebra σ R) (hA : opOrder A ≤ 1) :
    opOrder ⁅c • del (R := R) i ^ 2 + A, P⁆ ≤ j + 1 ∧
      orderSymbol (j + 1) ⁅c • del (R := R) i ^ 2 + A, P⁆ =
        (c * 2) • (X (Sum.inr i) * pderiv (Sum.inl i) (orderSymbol j P)) := by
  rw [add_lie, smul_lie]
  obtain ⟨hord, hsym⟩ := del_sq_transport h i
  have hlo := order_lie_of_order_le_one hA h
  refine ⟨(orderLE _).add_mem ((orderLE _).smul_mem c hord) (hlo.trans (Nat.le_succ j)), ?_⟩
  rw [map_add, map_smul, hsym, smul_smul, symbol_vanish hlo (Nat.lt_succ_self j), add_zero]
  rfl

omit [CharZero R] in
private theorem D_sq_expand (f : σ → MvPolynomial σ R) (i : σ) :
    D f i ^ 2 = del i ^ 2 - (M (f i) * del i + M (f i) * del i) +
      M (f i * f i - pderiv i (f i)) := by
  have h := lie_del_M i (f i)
  rw [Ring.lie_def, sub_eq_iff_eq_add] at h
  have hm : M (f i * f i - pderiv i (f i)) =
      M (f i) * M (f i) - M (pderiv i (f i)) := by
    rw [M_sub, M_mul]
  rw [hm, D, pow_two, pow_two]
  apply Subtype.ext
  let d := (del (R := R) i).1
  let m := (M (f i)).1
  let p := (M (pderiv i (f i))).1
  change ((d - m) * (d - m)) = d * d - (m * d + m * d) + (m * m - p)
  have h' : d * m = p + m * d := congrArg Subtype.val h
  simp only [sub_mul, mul_sub, h']
  abel

private theorem D_sq_transport {P : WeylAlgebra σ R} {j : ℕ} (h : opOrder P ≤ j)
    (f : σ → MvPolynomial σ R) (i : σ) :
    ⁅D f i ^ 2, P⁆ ∈ orderLE (j + 1) ∧
      orderSymbol (j + 1) ⁅D f i ^ 2, P⁆ = (2 : R) • transportTerm i (orderSymbol j P) := by
  rw [D_sq_expand, add_lie, sub_lie, add_lie]
  have h1 := order_lie_M_del_left h (f i) i
  have h0 := order_lie_M (h.trans (Nat.le_succ _)) (f i * f i - pderiv i (f i))
  refine ⟨(orderLE _).add_mem ((orderLE _).sub_mem (del_sq_transport h i).1
    ((orderLE _).add_mem (h1.trans (Nat.le_succ _)) (h1.trans (Nat.le_succ _))))
    (h0.trans (Nat.le_succ _)), ?_⟩
  simp [(del_sq_transport h i).2, symbol_vanish h1 (Nat.lt_succ_self _),
    symbol_vanish h0 (Nat.lt_succ_self _)]

/-- Transport by the constant quadratic part of the DMZ symbol, i.e. ξ ⋅ ∂ₓ. -/
noncomputable def symbolTransport [Fintype σ] : WeylPhase σ R →ₗ[R] WeylPhase σ R :=
  ∑ i : σ, transportTerm i

/-- The DMZ commutator raises differential order by at most one and transports the symbol. -/
theorem orderSymbol_lie_L₀ [Fintype σ] (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R)
    (P : WeylAlgebra σ R) (j : ℕ) (h : opOrder P ≤ j) :
    opOrder ⁅L₀ f η, P⁆ ≤ j + 1 ∧
      orderSymbol (j + 1) ⁅L₀ f η, P⁆ = symbolTransport (orderSymbol j P) := by
  classical
  have hl (s : Finset σ) : ⁅∑ i ∈ s, D f i ^ 2, P⁆ = ∑ i ∈ s, ⁅D f i ^ 2, P⁆ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert hi, add_lie, ih]
  have h0 := order_lie_M (h.trans (Nat.le_succ _)) η
  rw [L₀, smul_lie, sub_lie, hl]
  constructor
  · exact (orderLE _).smul_mem _ ((orderLE _).sub_mem
      (Submodule.sum_mem _ (fun i _ => (D_sq_transport h f i).1))
      (h0.trans (Nat.le_succ _)))
  · simp only [map_smul, map_sub, map_sum, (D_sq_transport h f _).2,
      symbol_vanish h0 (Nat.lt_succ_self _), sub_zero, ← Finset.smul_sum, smul_smul,
      inv_mul_cancel₀ (show (2 : R) ≠ 0 by norm_num), one_smul, symbolTransport,
      LinearMap.sum_apply]

/-- Nonvanishing of the symbol at an order bound gives the exact order. -/
theorem opOrder_eq_of_orderSymbol_ne_zero {P : WeylAlgebra σ R} {j : ℕ}
    (h : opOrder P ≤ j) (hne : orderSymbol j P ≠ 0) : opOrder P = j := by
  exact le_antisymm h (Nat.le_of_not_gt fun hlt => hne (symbol_vanish le_rfl hlt))

omit [CharZero R] in
/-- The transport map is the sum of the position derivatives weighted by the momenta. -/
theorem symbolTransport_apply [Fintype σ] (p : WeylPhase σ R) :
    symbolTransport p = ∑ i : σ, X (Sum.inr i) * pderiv (Sum.inl i) p := by
  simp only [symbolTransport, LinearMap.sum_apply]
  rfl

/-- The iterated commutator starting from a multiplication operator. -/
theorem orderSymbol_iterate_lie_L₀ [Fintype σ] (f : σ → MvPolynomial σ R) (η a : MvPolynomial σ R)
    (j : ℕ) :
    opOrder ((fun P => ⁅L₀ f η, P⁆)^[j] (M a)) ≤ j ∧
      orderSymbol j ((fun P => ⁅L₀ f η, P⁆)^[j] (M a)) =
        (symbolTransport (σ := σ) (R := R))^[j] (rename Sum.inl a) := by
  induction j with
  | zero =>
    refine ⟨(opOrder_M a).le, ?_⟩
    change orderSymbol 0 (M a) = rename Sum.inl a
    simpa [delPow_zero, weight, momentum] using symbol_term 0 (0 : σ →₀ ℕ) a
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨(orderSymbol_lie_L₀ f η _ j ih.1).1,
      (orderSymbol_lie_L₀ f η _ j ih.1).2.trans (congrArg symbolTransport ih.2)⟩

private theorem symbol_mul_M {P : WeylAlgebra σ R} {j : ℕ} (h : opOrder P ≤ j)
    (a : MvPolynomial σ R) :
    orderSymbol j (M a * P) = rename Sum.inl a * orderSymbol j P := by
  apply order_induction P h
  · simp
  · intro A B ha hb
    simp [mul_add, ha, hb]
  · intro α b _
    rw [← mul_assoc, ← M_mul]
    by_cases he : weight α = j <;> simp [he, mul_assoc]

private theorem symbol_mul_del {P : WeylAlgebra σ R} {j : ℕ} (h : opOrder P ≤ j) (i : σ) :
    orderSymbol (j+1) (P * del i) = orderSymbol j P * X (Sum.inr i) := by
  apply order_induction P h
  · simp
  · intro A B ha hb
    simp [add_mul, ha, hb]
  · intro α a _
    rw [term_mul_del]
    by_cases he : weight α = j
    · simp [weight_step, he, momentum_step]; ring
    · simp [weight_step, he]

/-- The first-order symbol of a single vector-field term plus multiplication. -/
theorem orderSymbol_vectorField (a b : MvPolynomial σ R) (i : σ) :
    opOrder (M a * del i + M b) ≤ 1 ∧
      orderSymbol 1 (M a * del i + M b) = rename Sum.inl a * X (Sum.inr i) := by
  have h := order_mul_del (opOrder_M a).le i
  have hs : orderSymbol 0 (M a) = rename Sum.inl a := by
    simpa [delPow_zero, weight, momentum] using symbol_term 0 (0 : σ →₀ ℕ) a
  exact ⟨(orderLE _).add_mem h ((opOrder_M b).le.trans (Nat.zero_le _)), by
    rw [map_add, symbol_mul_del (opOrder_M a).le, hs,
      symbol_vanish (opOrder_M b).le Nat.zero_lt_one, add_zero]⟩

/-- The first-order symbol is unchanged by the drift and multiplication terms. -/
theorem orderSymbol_covariantVectorField (f : σ → MvPolynomial σ R)
    (a b : MvPolynomial σ R) (i : σ) :
    opOrder (M a * D f i + M b) ≤ 1 ∧
      orderSymbol 1 (M a * D f i + M b) = rename Sum.inl a * X (Sum.inr i) := by
  have he : M a * D f i + M b = M a * del i + M (b - a * f i) := by
    have hd : M a * (del i - M (f i)) = M a * del i - M a * M (f i) :=
      mul_sub (M a) (del i) (M (f i))
    simp only [D, hd, M_sub, M_mul]
    abel
  rw [he]
  exact orderSymbol_vectorField a _ i

/-- Differential order bounds are closed under addition. -/
theorem opOrder_add_le_of_le {P Q : WeylAlgebra σ R} {k : ℕ}
    (hP : opOrder P ≤ k) (hQ : opOrder Q ≤ k) : opOrder (P + Q) ≤ k :=
  (orderLE k).add_mem hP hQ

omit [CharZero R] in
private theorem pderiv_position (i : σ) (a : MvPolynomial σ R) :
    pderiv (Sum.inr i) (rename Sum.inl a : WeylPhase σ R) = 0 := by
  induction a using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [Derivation.leibniz, hp]

private theorem symbol_lie_del {P : WeylAlgebra σ R} {j : ℕ} (h : opOrder P ≤ j) (i : σ) :
    ⁅del (R := R) i, P⁆ ∈ orderLE j ∧
      orderSymbol j ⁅del (R := R) i, P⁆ = pderiv (Sum.inl i) (orderSymbol j P) := by
  apply order_induction P h
  · simp
  · intro A B ha hb
    rw [lie_add]
    exact ⟨(orderLE _).add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
  · intro α a ha
    rw [lie_del_term]
    refine ⟨(order_term _ _).trans ha, ?_⟩
    by_cases he : weight α = j
    · simp [he, Derivation.leibniz, pderiv_momentum, pderiv_rename Sum.inl_injective, mul_comm]
    · simp [he]

private theorem mul_position_right {P : WeylAlgebra σ R} {j : ℕ}
    (h : opOrder P ≤ j) (a : MvPolynomial σ R) :
    P * M a ∈ orderLE j ∧ orderSymbol j (P * M a) = rename Sum.inl a * orderSymbol j P := by
  cases j with
  | zero =>
    apply order_induction P h
    · simp
    · intro A B ha hb
      rw [add_mul]
      exact ⟨(orderLE _).add_mem ha.1 hb.1, by simp [ha.2, hb.2, mul_add]⟩
    · intro α b hb
      have hz := weight_eq_zero α (Nat.eq_zero_of_le_zero hb)
      subst α
      rw [delPow_zero, mul_one, ← M_mul, mul_comm b a]
      refine ⟨(opOrder_M (a*b)).le, ?_⟩
      simpa only [M_mul] using (symbol_mul_M (j := 0) (opOrder_M b).le a)
  | succ j =>
    have he : P * M a = M a * P - ⁅M a, P⁆ := by simp [Ring.lie_def]
    have hl := order_lie_M h a
    rw [he]
    exact ⟨(orderLE _).sub_mem (order_mul_M h a) (hl.trans (Nat.le_succ _)),
      by simp [symbol_mul_M h a, symbol_vanish hl (Nat.lt_succ_self _)]⟩

private theorem product_symbol {A P : WeylAlgebra σ R} {p j : ℕ}
    (hA : opOrder A ≤ p) (hP : opOrder P ≤ j) :
    A * P ∈ orderLE (p+j) ∧ orderSymbol (p+j) (A * P) = orderSymbol p A * orderSymbol j P := by
  induction j generalizing P with
  | zero =>
    apply order_induction P hP
    · simp
    · intro B C hb hc
      rw [mul_add]
      exact ⟨(orderLE _).add_mem hb.1 hc.1, by rw [map_add, hb.2, hc.2, map_add, mul_add]⟩
    · intro α a ha
      rw [weight_eq_zero α (Nat.eq_zero_of_le_zero ha)] at *
      rw [delPow_zero, mul_one]
      have hs : orderSymbol 0 (M a) = rename Sum.inl a := by
        simpa [delPow_zero, weight, momentum] using symbol_term 0 (0 : σ →₀ ℕ) a
      rw [hs, mul_comm (orderSymbol p A), Nat.add_zero]
      exact mul_position_right hA a
  | succ j ih =>
    apply order_induction P hP
    · simp
    · intro B C hb hc
      rw [mul_add]
      exact ⟨(orderLE _).add_mem hb.1 hc.1, by rw [map_add, hb.2, hc.2, map_add, mul_add]⟩
    · intro α a ha
      by_cases he : α = 0
      · subst α
        rw [delPow_zero, mul_one]
        obtain ⟨ho, hs⟩ := mul_position_right hA a
        exact ⟨(show opOrder (A * M a) ≤ p from ho).trans (by omega),
          by rw [symbol_vanish (show opOrder (A * M a) ≤ p from ho) (by omega),
                 symbol_vanish (opOrder_M a).le (by omega), mul_zero]⟩
      · obtain ⟨i, β, rfl⟩ := exists_weight_step he
        have hb : weight β ≤ j := by rw [weight_step] at ha; omega
        rw [← term_mul_del, ← mul_assoc]
        obtain ⟨ho, hs⟩ := ih ((order_term β a).trans hb)
        rw [← Nat.add_assoc]
        exact ⟨order_mul_del ho i, by
          rw [symbol_mul_del ho, symbol_mul_del ((order_term β a).trans hb), hs, mul_assoc]⟩

noncomputable def poisson [Fintype σ] (a b : WeylPhase σ R) : WeylPhase σ R :=
  ∑ i, (pderiv (Sum.inr i) a * pderiv (Sum.inl i) b -
    pderiv (Sum.inl i) a * pderiv (Sum.inr i) b)

omit [CharZero R] in
theorem poisson_add_right [Fintype σ] (a b c : WeylPhase σ R) :
    poisson a (b+c) = poisson a b + poisson a c := by
  rw [poisson, poisson, poisson, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_add]
  ring

omit [CharZero R] in
theorem poisson_mul_right [Fintype σ] (a b c : WeylPhase σ R) :
    poisson a (b*c) = poisson a b * c + b * poisson a c := by
  rw [poisson, poisson, poisson, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

omit [CharZero R] in
private theorem poisson_position [Fintype σ] (b : MvPolynomial σ R) (a : WeylPhase σ R) :
    poisson (rename Sum.inl b) a =
      ∑ i, -(rename Sum.inl (pderiv i b) * pderiv (Sum.inr i) a) := by
  simp [poisson, pderiv_position, pderiv_rename Sum.inl_injective]

omit [CharZero R] in
theorem poisson_momentum_X [Fintype σ] (a : WeylPhase σ R) (i : σ) :
    poisson a (X (Sum.inr i)) = -pderiv (Sum.inl i) a := by
  classical
  rw [poisson]
  simp only [pderiv_X, Pi.single_apply, Sum.inr.injEq, reduceCtorEq, ite_false,
    mul_zero, zero_sub, mul_ite, mul_one]
  simp

private theorem symbol_lie_M [Fintype σ] (b : MvPolynomial σ R) {P : WeylAlgebra σ R}
    {j : ℕ} (hP : opOrder P ≤ j+1) :
    orderSymbol j ⁅M b, P⁆ = poisson (rename Sum.inl b) (orderSymbol (j+1) P) := by
  induction j generalizing P with
  | zero =>
    apply order_induction P hP
    · simp [poisson]
    · intro A B ha hb
      simp only [lie_add, map_add, ha, hb, poisson_add_right]
    · intro α a ha
      by_cases he : α = 0
      · subst α
        rw [delPow_zero, mul_one, lie_M_M, map_zero,
          symbol_vanish (opOrder_M a).le (by omega)]
        simp [poisson]
      · obtain ⟨i, β, rfl⟩ := exists_weight_step he
        have hb : weight β = 0 := by rw [weight_step] at ha; omega
        rw [weight_eq_zero β hb, add_zero, delPow_single, pow_one, lie_product_right,
          lie_M_M, zero_mul, zero_add, lie_M_del, ← M_mul]
        have hm (q : MvPolynomial σ R) : orderSymbol 0 (M q) = rename Sum.inl q := by
          simpa [delPow_zero, weight, momentum] using symbol_term 0 (0 : σ →₀ ℕ) q
        rw [hm]
        have ht : orderSymbol 1 (M a * del i) = rename Sum.inl a * X (Sum.inr i) := by
          simpa [hm] using symbol_mul_del (opOrder_M a).le i
        rw [ht, poisson_mul_right, poisson_position b (rename Sum.inl a), poisson_momentum_X]
        simp [pderiv_position, pderiv_rename Sum.inl_injective]
  | succ j ih =>
    apply order_induction P hP
    · simp [poisson]
    · intro A B ha hb
      simp only [lie_add, map_add, ha, hb, poisson_add_right]
    · intro α a ha
      by_cases he : α = 0
      · subst α
        rw [delPow_zero, mul_one, lie_M_M, map_zero, symbol_vanish (opOrder_M a).le (by omega)]
        simp [poisson]
      · obtain ⟨i, β, rfl⟩ := exists_weight_step he
        have hb : weight β ≤ j+1 := by rw [weight_step] at ha; omega
        have ho := (order_term β a).trans hb
        rw [← term_mul_del, lie_product_right, map_add, symbol_mul_del (order_lie_M ho b),
          ih ho, lie_M_del, (mul_position_right ho _).2, symbol_mul_del ho,
          poisson_mul_right, poisson_momentum_X, pderiv_rename Sum.inl_injective, map_neg]
        ring

/-- The top possible symbol of the Weyl commutator is the Poisson bracket.
The left order bound is positive. -/
private theorem lie_symbol [Fintype σ] {A P : WeylAlgebra σ R} {p j : ℕ}
    (hA : opOrder A ≤ p+1) (hP : opOrder P ≤ j) :
    ⁅A,P⁆ ∈ orderLE (p+j) ∧
      orderSymbol (p+j) ⁅A,P⁆ = poisson (orderSymbol (p+1) A) (orderSymbol j P) := by
  have hM (a : MvPolynomial σ R) :
      ⁅A,M a⁆ ∈ orderLE p ∧ orderSymbol p ⁅A,M a⁆ =
        poisson (orderSymbol (p+1) A) (rename Sum.inl a) := by
    rw [← lie_skew, map_neg, symbol_lie_M a hA]
    refine ⟨(orderLE _).neg_mem (order_lie_M hA a), ?_⟩
    rw [poisson_position, poisson]
    simp [pderiv_position, pderiv_rename Sum.inl_injective, mul_comm]
  have hD (i : σ) :
      ⁅A,del (R := R) i⁆ ∈ orderLE (p+1) ∧ orderSymbol (p+1) ⁅A,del (R := R) i⁆ =
        poisson (orderSymbol (p+1) A) (X (Sum.inr i)) := by
    rw [← lie_skew, map_neg, (symbol_lie_del hA i).2, poisson_momentum_X]
    exact ⟨(orderLE _).neg_mem (symbol_lie_del hA i).1, rfl⟩
  induction j generalizing P with
  | zero =>
    apply order_induction P hP
    · simp [poisson]
    · intro B C hb hc
      rw [lie_add]
      exact ⟨(orderLE _).add_mem hb.1 hc.1, by rw [map_add, hb.2, hc.2, map_add, poisson_add_right]⟩
    · intro α a ha
      rw [weight_eq_zero α (Nat.eq_zero_of_le_zero ha), delPow_zero, mul_one]
      have hs : orderSymbol 0 (M a) = rename Sum.inl a := by
        simpa [delPow_zero, weight, momentum] using symbol_term 0 (0 : σ →₀ ℕ) a
      simpa only [hs, Nat.add_zero] using hM a
  | succ j ih =>
    apply order_induction P hP
    · simp [poisson]
    · intro B C hb hc
      rw [lie_add]
      exact ⟨(orderLE _).add_mem hb.1 hc.1, by rw [map_add, hb.2, hc.2, map_add, poisson_add_right]⟩
    · intro α a ha
      by_cases he : α = 0
      · subst α
        rw [delPow_zero, mul_one]
        have ho : opOrder ⁅A,M a⁆ ≤ p := (hM a).1
        exact ⟨ho.trans (by omega), by
          rw [symbol_vanish ho (by omega), symbol_vanish (opOrder_M a).le (by omega)]
          simp [poisson]⟩
      · obtain ⟨i, β, rfl⟩ := exists_weight_step he
        have hb : weight β ≤ j := by rw [weight_step] at ha; omega
        have ho := (order_term β a).trans hb
        obtain ⟨hleft, hsleft⟩ := ih ho
        obtain ⟨hright, hsright⟩ := product_symbol ho (hD i).1
        rw [← term_mul_del, lie_product_right, symbol_mul_del ho, poisson_mul_right]
        rw [show j+(p+1) = p+j+1 by omega] at hright hsright
        rw [← Nat.add_assoc]
        exact ⟨(orderLE _).add_mem (order_mul_del hleft i) hright, by
          rw [map_add, symbol_mul_del hleft, hsleft, hsright, (hD i).2]⟩

omit [CharZero R] in
theorem poisson_skew [Fintype σ] (a b : WeylPhase σ R) :
    poisson a b = -poisson b a := by
  rw [poisson, poisson, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem exists_M_of_order_zero {A : WeylAlgebra σ R} (h : opOrder A ≤ 0) :
    ∃ a : MvPolynomial σ R, A = M a := by
  apply order_induction A h
  · exact ⟨0, M_zero.symm⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a+b, (M_add a b).symm⟩
  · intro α a ha
    exact ⟨a, by rw [weight_eq_zero α (Nat.eq_zero_of_le_zero ha), delPow_zero, mul_one]⟩

/-- The commutator loses at least one differential order. Its symbol at
the resulting bound is the Poisson bracket of the two input symbols. -/
theorem orderSymbol_lie [Fintype σ] {A B : WeylAlgebra σ R} {k l : ℕ}
    (hA : opOrder A ≤ k) (hB : opOrder B ≤ l) :
    opOrder ⁅A,B⁆ ≤ k+l-1 ∧
      orderSymbol (k+l-1) ⁅A,B⁆ = poisson (orderSymbol k A) (orderSymbol l B) := by
  cases k with
  | succ k =>
    simpa only [show k.succ+l-1 = k+l by omega] using
      (show opOrder ⁅A,B⁆ ≤ k+l ∧ _ from lie_symbol hA hB)
  | zero =>
    cases l with
    | succ l =>
      obtain ⟨h, hs⟩ := lie_symbol hB hA
      rw [Nat.add_zero] at hs
      have ho : opOrder (-⁅B,A⁆) ≤ l := (orderLE l).neg_mem h
      rw [Nat.zero_add, Nat.succ_sub_one, ← lie_skew A B]
      exact ⟨ho, by rw [map_neg, hs, poisson_skew (orderSymbol 0 A)]⟩
    | zero =>
      obtain ⟨a, rfl⟩ := exists_M_of_order_zero hA
      obtain ⟨b, rfl⟩ := exists_M_of_order_zero hB
      have hm (q : MvPolynomial σ R) : orderSymbol 0 (M q) = rename Sum.inl q := by
        simpa [delPow_zero, weight, momentum] using symbol_term 0 (0 : σ →₀ ℕ) q
      rw [lie_M_M]
      simp [opOrder, hm, poisson_position, pderiv_position]

/-- A momentum-only input symbol eliminates the position derivative of the right operand. -/
theorem orderSymbol_lie_momentum [Fintype σ] {A P : WeylAlgebra σ R} {p j : ℕ}
    (hA : opOrder A ≤ p+1) (hP : opOrder P ≤ j) (s : MvPolynomial σ R)
    (hs : orderSymbol j P = rename Sum.inr s) :
    opOrder ⁅A,P⁆ ≤ p+j ∧
    orderSymbol (p+j) ⁅A,P⁆ =
      ∑ i, -(pderiv (Sum.inl i) (orderSymbol (p+1) A) *
        rename Sum.inr (pderiv i s)) := by
  obtain ⟨ho, he⟩ := lie_symbol hA hP
  exact ⟨ho, by rw [he, hs]; simp [poisson, pderiv_momentum_rename,
    pderiv_rename Sum.inr_injective]⟩

/-- Evaluation at a pure partial derivative preserves the degree as operator order. -/
theorem opOrder_aeval_del (i : σ) (q : Polynomial R) :
    opOrder (Polynomial.aeval (del (R := R) i) q) = q.natDegree := by
  classical
  by_cases hq : q = 0
  · subst q
    simp [opOrder]
  have he : Polynomial.aeval (del (R := R) i) q =
      ∑ n ∈ q.support, M (C (q.coeff n)) * delPow (Finsupp.single i n) := by
    conv_lhs => rw [← q.sum_monomial_eq]
    simp only [Polynomial.sum_def, map_sum, Polynomial.aeval_monomial, M_C, delPow_single]
  have hw (n : ℕ) : weight (Finsupp.single i n) = n := by
    simp [weight, Finsupp.sum_single_index]
  apply opOrder_eq_of_orderSymbol_ne_zero
  · rw [he]
    change _ ∈ orderLE _
    apply Submodule.sum_mem
    intro n hn
    exact (order_term _ _).trans ((hw n).trans_le (q.le_natDegree_of_mem_supp n hn))
  · rw [he, map_sum, Finset.sum_eq_single_of_mem _ (q.natDegree_mem_support_of_ne_zero hq)]
    · rw [symbol_term, hw, ite_eq_left rfl]
      simp only [rename_C, momentum]
      exact mul_ne_zero (C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq))
        (by simp [rename_monomial])
    · intro n hn hne
      simp [symbol_term, hw, hne]

end MitterLean.PolyWeyl.WeylAlgebra
