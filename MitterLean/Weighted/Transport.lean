module

public import MitterLean.Weighted.Symbols

@[expose] public section

/-! Exact formulas for the full normal symbol of products in the polynomial Weyl algebra,
and bookkeeping of weighted degrees of phase polynomials.

`normalSymbol (A * P)` and `normalSymbol (P * A)` are linear in `normalSymbol P`.
For the generators: left multiplication by `M g` is multiplication by `g`, left
multiplication by `del i` is `p_i + ∂/∂x_i`, right multiplication by `del i` is
multiplication by `p_i`, and right multiplication by `M (X k)` is `x_k + ∂/∂p_k`. -/

namespace MitterLean.PolyWeyl.WeylAlgebra

open MvPolynomial Finsupp

variable {σ R : Type*} [Field R] [CharZero R]

section Induction

omit [CharZero R] in
/-- Induction over normally ordered terms. -/
theorem term_induction {motive : WeylAlgebra σ R → Prop}
    (hzero : motive 0) (hadd : ∀ P Q, motive P → motive Q → motive (P + Q))
    (hterm : ∀ (a : MvPolynomial σ R) (α : σ →₀ ℕ), motive (M a * delPow α))
    (P : WeylAlgebra σ R) : motive P := by
  obtain ⟨f, rfl⟩ := normalEval_surjective (σ := σ) (R := R) P
  induction f using Finsupp.induction_linear with
  | zero => simpa using hzero
  | add f g hf hg => rw [map_add]; exact hadd _ _ hf hg
  | single α a => rw [normalEval_single]; exact hterm a α

omit [CharZero R] in
/-- Induction by multiplying with partial derivatives on the right. -/
theorem right_del_induction {motive : WeylAlgebra σ R → Prop}
    (hzero : motive 0) (hadd : ∀ P Q, motive P → motive Q → motive (P + Q))
    (hM : ∀ a : MvPolynomial σ R, motive (M a))
    (hdel : ∀ P i, motive P → motive (P * del i))
    (P : WeylAlgebra σ R) : motive P := by
  classical
  have hpow (Q : WeylAlgebra σ R) (i : σ) (k : ℕ) (hQ : motive Q) : motive (Q * del i ^ k) := by
    induction k with
    | zero => simpa using hQ
    | succ k ih => rw [pow_succ, ← mul_assoc]; exact hdel _ i ih
  refine term_induction hzero hadd (fun a α => ?_) P
  induction α using Finsupp.induction with
  | zero => rw [delPow_zero, mul_one]; exact hM a
  | single_add i k f _ _ ih =>
    rw [add_comm, delPow_add, delPow_single, ← mul_assoc]
    exact hpow _ i k ih

end Induction

section Symbol

private theorem normalSymbol_zero : normalSymbol (0 : WeylAlgebra σ R) = 0 :=
  (normalSymbol (σ := σ) (R := R)).map_zero

omit [CharZero R] in
private theorem momentum_mul_X (α : σ →₀ ℕ) (i : σ) :
    (rename Sum.inr (monomial (α + Finsupp.single i 1) (1 : R)) : WeylPhase σ R) =
      rename Sum.inr (monomial α 1) * X (Sum.inr i) := by
  rw [monomial_add_single, pow_one, map_mul, rename_X]

/-- Left multiplication by a multiplication operator multiplies the normal symbol. -/
theorem normalSymbol_M_mul (g : MvPolynomial σ R) (P : WeylAlgebra σ R) :
    normalSymbol (M g * P) = rename Sum.inl g * normalSymbol P := by
  induction P using term_induction with
  | hzero => rw [mul_zero, normalSymbol_zero, mul_zero]
  | hadd P Q hP hQ => rw [mul_add, map_add, hP, hQ, map_add, mul_add]
  | hterm a α =>
    rw [← mul_assoc, ← M_mul, normalSymbol_term, normalSymbol_term, map_mul, mul_assoc]

theorem normalSymbol_M (g : MvPolynomial σ R) :
    normalSymbol (M g) = rename Sum.inl g := by
  have h := normalSymbol_term (0 : σ →₀ ℕ) g
  rw [delPow_zero, mul_one] at h
  rw [h]
  simp

/-- Right multiplication by a partial derivative multiplies the normal symbol by the
momentum. -/
theorem normalSymbol_mul_del (P : WeylAlgebra σ R) (i : σ) :
    normalSymbol (P * del i) = normalSymbol P * X (Sum.inr i) := by
  induction P using term_induction with
  | hzero => rw [zero_mul, normalSymbol_zero, zero_mul]
  | hadd P Q hP hQ => rw [add_mul, map_add, hP, hQ, map_add, add_mul]
  | hterm a α =>
    have hd : delPow (R := R) α * del i = delPow (α + Finsupp.single i 1) := by
      rw [delPow_add, delPow_single, pow_one]
    rw [mul_assoc, hd, normalSymbol_term, normalSymbol_term, momentum_mul_X, mul_assoc]

/-- Left multiplication by a partial derivative. -/
theorem normalSymbol_del_mul (i : σ) (P : WeylAlgebra σ R) :
    normalSymbol (del i * P) =
      X (Sum.inr i) * normalSymbol P + pderiv (Sum.inl i) (normalSymbol P) := by
  induction P using term_induction with
  | hzero => rw [mul_zero, normalSymbol_zero, mul_zero, map_zero, add_zero]
  | hadd P Q hP hQ =>
    rw [mul_add, map_add, hP, hQ, map_add, map_add, mul_add]
    abel
  | hterm a α =>
    have hcomm : del (R := R) i * M a = M a * del i + M (pderiv i a) := by
      rw [← lie_del_M, Ring.lie_def]
      abel
    have hd : del (R := R) i * delPow α = delPow (α + Finsupp.single i 1) := by
      rw [del_mul_delPow, add_comm]
    rw [← mul_assoc, hcomm, add_mul, mul_assoc, hd, map_add, normalSymbol_term,
      normalSymbol_term, normalSymbol_term, momentum_mul_X, Derivation.leibniz,
      pderiv_momentum_rename, smul_zero, zero_add, pderiv_rename Sum.inl_injective,
      smul_eq_mul]
    ring

/-- Right multiplication by a coordinate. -/
theorem normalSymbol_mul_M_X [DecidableEq σ] (P : WeylAlgebra σ R) (k : σ) :
    normalSymbol (P * M (X k)) =
      X (Sum.inl k) * normalSymbol P + pderiv (Sum.inr k) (normalSymbol P) := by
  induction P using right_del_induction with
  | hzero => rw [zero_mul, normalSymbol_zero, mul_zero, map_zero, add_zero]
  | hadd P Q hP hQ =>
    rw [add_mul, map_add, hP, hQ, map_add, map_add, mul_add]
    abel
  | hM a =>
    have hz : pderiv (Sum.inr k) (rename (Sum.inl : σ → σ ⊕ σ) a) = 0 := by
      induction a using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p j hp => simp [Derivation.leibniz, hp]
    rw [← M_mul, normalSymbol_M, normalSymbol_M, map_mul, rename_X, hz, add_zero, mul_comm]
  | hdel P i ih =>
    have hcomm : del (R := R) i * M (X k) = M (X k) * del i + (if i = k then 1 else 0) := by
      rw [← lie_del_X, Ring.lie_def]
      abel
    rw [mul_assoc, hcomm, mul_add, ← mul_assoc, map_add, normalSymbol_mul_del, ih,
      normalSymbol_mul_del, Derivation.leibniz, pderiv_X]
    by_cases hik : i = k
    · subst hik
      simp only [ite_true, mul_one, Pi.single_eq_same, smul_eq_mul]
      ring
    · have hne : (Sum.inr i : σ ⊕ σ) ≠ Sum.inr k := fun h => hik (Sum.inr_injective h)
      simp only [hik, ite_false, mul_zero, normalSymbol_zero, Pi.single_eq_of_ne hne,
        smul_eq_mul]
      ring

theorem normalSymbol_mul_M_C (P : WeylAlgebra σ R) (r : R) :
    normalSymbol (P * M (C r)) = C r * normalSymbol P := by
  rw [M_C, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul,
    MvPolynomial.smul_eq_C_mul]

end Symbol

section Weight

variable {τ : Type*} (w : τ → ℕ)

/-- All monomials have weight at most `j`. The bound is an integer so that derivatives,
which lower the weight, compose without truncation. -/
def WeightLE (j : ℤ) (s : MvPolynomial τ R) : Prop :=
  ∀ m ∈ s.support, ((Finsupp.weight w m : ℕ) : ℤ) ≤ j

variable {w}

omit [CharZero R] in
theorem WeightLE.mono {j k : ℤ} {s : MvPolynomial τ R} (h : WeightLE w j s) (hjk : j ≤ k) :
    WeightLE w k s := fun m hm => (h m hm).trans hjk

omit [CharZero R] in
theorem weightLE_zero (j : ℤ) : WeightLE w j (0 : MvPolynomial τ R) := by
  intro m hm
  simp at hm

omit [CharZero R] in
theorem WeightLE.add {j : ℤ} {s t : MvPolynomial τ R} (hs : WeightLE w j s)
    (ht : WeightLE w j t) : WeightLE w j (s + t) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hs m h
  · exact ht m h

omit [CharZero R] in
theorem WeightLE.neg {j : ℤ} {s : MvPolynomial τ R} (hs : WeightLE w j s) :
    WeightLE w j (-s) := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hs m hm

omit [CharZero R] in
theorem WeightLE.sub {j : ℤ} {s t : MvPolynomial τ R} (hs : WeightLE w j s)
    (ht : WeightLE w j t) : WeightLE w j (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

omit [CharZero R] in
theorem WeightLE.mul {j k : ℤ} {s t : MvPolynomial τ R} (hs : WeightLE w j s)
    (ht : WeightLE w k t) : WeightLE w (j + k) (s * t) := by
  classical
  intro m hm
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul s t hm)
  have := hs m₁ h₁
  have := ht m₂ h₂
  rw [map_add]
  push_cast
  omega

omit [CharZero R] in
theorem weightLE_C (r : R) : WeightLE w 0 (C r : MvPolynomial τ R) := by
  classical
  intro m hm
  have : m = 0 := by
    have h := MvPolynomial.support_monomial_subset (s := (0 : τ →₀ ℕ)) (a := r) hm
    simpa using h
  subst this
  simp

omit [CharZero R] in
theorem weightLE_X (i : τ) : WeightLE w (w i) (X i : MvPolynomial τ R) := by
  classical
  intro m hm
  have : m = Finsupp.single i 1 := by
    have h := MvPolynomial.support_monomial_subset (s := Finsupp.single i 1) (a := (1 : R)) hm
    simpa using h
  subst this
  simp [Finsupp.weight_single]

omit [CharZero R] in
theorem WeightLE.C_mul {j : ℤ} {s : MvPolynomial τ R} (hs : WeightLE w j s) (r : R) :
    WeightLE w j (C r * s) := by
  simpa using (weightLE_C (w := w) r).mul hs

omit [CharZero R] in
theorem WeightLE.smul {j : ℤ} {s : MvPolynomial τ R} (hs : WeightLE w j s) (r : R) :
    WeightLE w j (r • s) := by
  rw [MvPolynomial.smul_eq_C_mul]
  exact hs.C_mul r

omit [CharZero R] in
theorem weightLE_sum {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial τ R) (j : ℤ)
    (h : ∀ i ∈ t, WeightLE w j (f i)) : WeightLE w j (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using weightLE_zero (w := w) (R := R) j
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

omit [CharZero R] in
/-- A partial derivative lowers the weight by the weight of its variable. -/
theorem WeightLE.pderiv {j : ℤ} {s : MvPolynomial τ R} (hs : WeightLE w j s) (i : τ) :
    WeightLE w (j - w i) (pderiv i s) := by
  classical
  rw [MvPolynomial.as_sum s, map_sum]
  apply weightLE_sum
  intro m hm
  rw [pderiv_monomial]
  intro m' hm'
  have hsupp := MvPolynomial.mem_support_iff.mp hm'
  have hm'eq : m' = m - Finsupp.single i 1 := by
    have h := MvPolynomial.support_monomial_subset hm'
    simpa using h
  subst hm'eq
  have hmi : m i ≠ 0 := by
    intro h0
    apply hsupp
    simp [h0]
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.mpr hmi
  have hsplit : Finsupp.weight w m = Finsupp.weight w (m - Finsupp.single i 1) + w i := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle, map_add]
    simp [Finsupp.weight_single]
  have := hs m hm
  rw [hsplit] at this
  push_cast at this
  omega

omit [CharZero R] in
theorem weightLE_of_weightedTotalDegree_le {j : ℕ} {s : MvPolynomial τ R}
    (h : weightedTotalDegree w s ≤ j) : WeightLE w j s := by
  intro m hm
  exact_mod_cast (Finset.sup_le_iff.mp h) m hm

omit [CharZero R] in
theorem WeightLE.weightedTotalDegree_le {j : ℕ} {s : MvPolynomial τ R}
    (h : WeightLE w j s) : weightedTotalDegree w s ≤ j := by
  apply Finset.sup_le
  intro m hm
  exact_mod_cast h m hm

omit [CharZero R] in
/-- No component above the weight bound. -/
theorem WeightLE.component_eq_zero {j : ℤ} {n : ℕ} {s : MvPolynomial τ R}
    (h : WeightLE w j s) (hjn : j < n) : weightedHomogeneousComponent w n s = 0 := by
  classical
  ext m
  have h0 : (0 : MvPolynomial τ R).coeff m = 0 := by simp
  rw [coeff_weightedHomogeneousComponent, h0]
  split_ifs with hm
  · by_contra hc
    have := h m (MvPolynomial.mem_support_iff.mpr hc)
    rw [hm] at this
    omega
  · rfl

omit [CharZero R] in
/-- Removing the top component lowers the bound. -/
theorem WeightLE.sub_component {n : ℕ} {s : MvPolynomial τ R} (h : WeightLE w n s) :
    WeightLE w ((n : ℤ) - 1) (s - weightedHomogeneousComponent w n s) := by
  classical
  intro m hm
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_sub, coeff_weightedHomogeneousComponent] at hc
  by_cases hmn : Finsupp.weight w m = n
  · rw [ite_eq_left hmn, sub_self] at hc
    exact absurd rfl hc
  · rw [ite_eq_right hmn, sub_zero] at hc
    have := h m (MvPolynomial.mem_support_iff.mpr hc)
    have hne : ((Finsupp.weight w m : ℕ) : ℤ) ≠ n := by exact_mod_cast hmn
    omega

end Weight

end MitterLean.PolyWeyl.WeylAlgebra
