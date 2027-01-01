module

public import MitterLean.Correction.VisibleHessian
public import MitterLean.Correction.Normalize

@[expose] public section

/-!
# The third commutator of a corrected derivative

Write Q for the corrected derivative and T, K, P for its first three
successive brackets with the generator L. The first symbol of T has affine
coefficients. The second symbol of K is consequently independent of position,
so P has order at most two. Two applications of Jacobi's identity compute
the last position derivative of its order-two symbol.
-/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra MomentumForms

noncomputable section

variable {n k : ℕ} {s : OperatorSystem n} {y : Fin n} {g : Poly n}

/-- The derivative acts on the first index, so the last column is the
gradient of the last component of the field. -/
def correctedJacobian (s : OperatorSystem n) (y : Fin n) (g : Poly n) (i j : Fin n) : ℝ :=
  (pderiv i (pderiv j g - ω s.drift j y)).coeff 0

theorem correctedJacobian_last (s : OperatorSystem n) (y : Fin n) (g : Poly n) (i : Fin n) :
    correctedJacobian s y g i y = (pderiv i (pderiv y g)).coeff 0 := by
  simp [correctedJacobian, ω]

/-- Differentiate the first symbol of T in a position variable. -/
theorem corrected_position_derivative (hy : y.val = n - 1) (hg : g.totalDegree ≤ 2)
    (ha : ∀ j : Fin n, j.val < n - 1 → (pderiv j g - ω s.drift j y).totalDegree ≤ 1)
    (i : Fin n) :
    pderiv (Sum.inl i) (orderSymbol 1 ⁅s.generator, D s.drift y + M g⁆) =
      rename Sum.inr (lin (correctedJacobian s y g i)) := by
  have h (j : Fin n) : (pderiv j g - ω s.drift j y).totalDegree ≤ 1 := by
    by_cases hj : j = y
    · subst j
      rw [show ω s.drift y y = 0 by simp [ω], sub_zero]
      have := totalDegree_pderiv_le_pred y g
      omega
    · exact ha j (by omega)
  rw [(corrected_bracket_symbol (s := s) y g).2, map_sum, lin, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_mul, pderiv_X_of_ne Sum.inr_ne_inl, zero_mul, zero_add,
    pderiv_rename Sum.inl_injective, pderiv_eq_C_of_affine (h j), rename_C,
    map_mul, rename_C, rename_X, mul_comm]
  rfl

/-- The constant second symbol of K forces the nominal third symbol of P
to vanish. -/
theorem corrected_second_and_third {T : Op n} (ht : opOrder T ≤ 1)
    (B : Fin n → Fin n → ℝ)
    (hs : ∀ i, pderiv (Sum.inl i) (orderSymbol 1 T) = rename Sum.inr (lin (B i))) :
    opOrder ⁅s.generator, T⁆ ≤ 2 ∧
    orderSymbol 2 ⁅s.generator, T⁆ = rename Sum.inr (form B) ∧
    opOrder ⁅s.generator, ⁅s.generator, T⁆⁆ ≤ 2 := by
  have h := orderSymbol_lie_L₀ s.drift s.eta T 1 ht
  change opOrder ⁅s.generator, T⁆ ≤ 2 ∧
      orderSymbol 2 ⁅s.generator, T⁆ = symbolTransport (orderSymbol 1 T) at h
  have h₂ : orderSymbol 2 ⁅s.generator, T⁆ = rename Sum.inr (form B) := by
    rw [h.2, symbolTransport_apply, form, map_sum]
    simp only [hs, map_mul, rename_X]
  refine ⟨h.1, h₂, ?_⟩
  have h₃ := orderSymbol_lie_L₀ s.drift s.eta _ 2 h.1
  apply opOrder_le_of_orderSymbol_succ_eq_zero h₃.1
  rw [h₃.2, h₂, symbolTransport_apply]
  simp only [pderiv_momentum_rename, mul_zero, Finset.sum_const_zero]

/-- The residual after subtracting the constant multiple of Q from [Q,T]
has differential order zero. -/
theorem corrected_jacobi_multiplier (hQ : D s.drift y + M g ∈ s.algebra)
    (hg : g.totalDegree ≤ 2)
    (ha : ∀ j : Fin n, j.val < n - 1 → pderiv y (pderiv j g - ω s.drift j y) = 0)
    (hy : y.val = n - 1) :
    let Q := D s.drift y + M g
    let e := correctedJacobian s y g y y
    ∃ m : Poly n, M m ∈ s.algebra ∧ ⁅Q, ⁅s.generator, Q⁆⁆ = e • Q + M m := by
  let Q := D s.drift y + M g
  let T := ⁅s.generator, Q⁆
  let e := correctedJacobian s y g y y
  have hq := corrected_symbol s y g
  have ht := (corrected_bracket_symbol (s := s) y g).1
  have hw := orderSymbol_lie hq.1 ht
  have ho : opOrder (⁅Q, T⁆ - e • Q) ≤ 1 :=
    (orderLE 1).sub_mem hw.1 ((orderLE 1).smul_mem e hq.1)
  have hz : orderSymbol 1 (⁅Q, T⁆ - e • Q) = 0 := by
    have hyy : (pderiv y g).totalDegree ≤ 1 := by
      have := totalDegree_pderiv_le_pred y g
      omega
    dsimp only [T, Q, e]
    rw [map_sub, map_smul, hw.2, hq.2, ← rightPoisson, rightPoisson_momentum,
      corrected_bracket_tail_symbol hy ha, pderiv_eq_C_of_affine hyy, rename_C,
      correctedJacobian_last, smul_eq_C_mul, mul_comm, sub_self]
  obtain ⟨m, hm⟩ := exists_M_of_order_zero (opOrder_le_of_orderSymbol_succ_eq_zero ho hz)
  refine ⟨m, ?_, ?_⟩
  · rw [← hm]
    exact s.algebra.sub_mem (s.algebra.lie_mem hQ (s.algebra.lie_mem s.generator_mem hQ))
      (s.algebra.smul_mem e hQ)
  · rw [← hm]
    change ⁅Q, T⁆ = e • Q + (⁅Q, T⁆ - e • Q)
    abel

/-- The Jacobi identity before taking symbols. -/
theorem corrected_jacobi_identity (L Q : Op n) (e : ℝ) (m : Poly n)
    (hm : ⁅Q, ⁅L, Q⁆⁆ = e • Q + M m) :
    ⁅Q, ⁅L, ⁅L, ⁅L, Q⁆⁆⁆⁆ =
      ⁅⁅L, ⁅L, Q⁆⁆, ⁅L, Q⁆⁆ + e • ⁅L, ⁅L, Q⁆⁆ + ⁅L, ⁅L, M m⁆⁆ := by
  have h : ⁅Q, ⁅L, ⁅L, Q⁆⁆⁆ = e • ⁅L, Q⁆ + ⁅L, M m⁆ := by
    rw [leibniz_lie Q L, ← lie_skew Q L, neg_lie, lie_self, neg_zero, zero_add,
      hm, lie_add, lie_smul]
  rw [leibniz_lie Q L, ← lie_skew Q L, neg_lie, lie_skew ⁅L, ⁅L, Q⁆⁆ ⁅L, Q⁆, h, lie_add, lie_smul, add_assoc]

/-- Hessian of the residual multiplier, indexed in the same order as B. -/
def residualHessian (m : Poly n) (i j : Fin n) : ℝ :=
  (pderiv i (pderiv j m)).coeff 0

theorem residual_double_symbol (s : OperatorSystem n) (m : Poly n)
    (hd : m.totalDegree ≤ 2) :
    orderSymbol 2 ⁅s.generator, ⁅s.generator, M m⁆⁆ =
      rename Sum.inr (form (residualHessian m)) := by
  have h := (orderSymbol_iterate_lie_L₀ s.drift s.eta m 2).2
  change orderSymbol 2 ⁅s.generator, ⁅s.generator, M m⁆⁆ =
    symbolTransport (symbolTransport (rename Sum.inl m)) at h
  rw [h, symbolTransport_apply, symbolTransport_apply, form, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, rename_X, map_sum, lin, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (pderiv j m).totalDegree ≤ 1 := by
    have := totalDegree_pderiv_le_pred j m
    omega
  rw [pderiv_rename Sum.inl_injective, pderiv_mul, pderiv_X_of_ne Sum.inr_ne_inl,
    zero_mul, zero_add, pderiv_rename Sum.inl_injective, pderiv_eq_C_of_affine hj,
    rename_C, map_mul, rename_C, rename_X, mul_comm]
  rfl

/-- The mixed bracket contributes the product of the momentum derivative
of the quadratic form and the position derivative of the first symbol. -/
theorem corrected_mixed_symbol {K T : Op n} (hk : opOrder K ≤ 2) (ht : opOrder T ≤ 1)
    (B : Fin n → Fin n → ℝ) (hsK : orderSymbol 2 K = rename Sum.inr (form B))
    (hsT : ∀ i, pderiv (Sum.inl i) (orderSymbol 1 T) = rename Sum.inr (lin (B i))) :
    orderSymbol 2 ⁅K, T⁆ =
      rename Sum.inr (∑ i, lin (B i) * pderiv i (form B)) := by
  rw [(orderSymbol_lie hk ht).2, hsK, poisson, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_momentum_rename, zero_mul, sub_zero, pderiv_rename Sum.inr_injective,
    hsT, map_mul, mul_comm]

/-- The position derivative of the third commutator is an explicit
quadratic form in the momenta alone. -/
theorem corrected_third_derivative (hf : s.FiniteDimensional) (hy : y.val = n - 1)
    (hg : g.totalDegree ≤ 2) (hQ : D s.drift y + M g ∈ s.algebra)
    (hF : ∀ i : Fin n, i.val < n - 1 →
      let F := pderiv i g - ω s.drift i y
      F.totalDegree ≤ 1 ∧ pderiv y F = 0) :
    let Q := D s.drift y + M g
    let T := ⁅s.generator, Q⁆
    let K := ⁅s.generator, T⁆
    let P := ⁅s.generator, K⁆
    let B := correctedJacobian s y g
    opOrder P ≤ 2 ∧ ∃ m : Poly n, M m ∈ s.algebra ∧
      pderiv (Sum.inl y) (orderSymbol 2 P) =
        rename Sum.inr (form (jacobiForm B (residualHessian m) y)) := by
  let Q := D s.drift y + M g
  let T := ⁅s.generator, Q⁆
  let K := ⁅s.generator, T⁆
  let P := ⁅s.generator, K⁆
  let B := correctedJacobian s y g
  have ht : opOrder T ≤ 1 := (corrected_bracket_symbol (s := s) y g).1
  have hsT := corrected_position_derivative (s := s) hy hg (fun i hi => (hF i hi).1)
  obtain ⟨hk, hsK, hp⟩ := corrected_second_and_third (s := s) ht B hsT
  obtain ⟨m, hm, hm'⟩ := corrected_jacobi_multiplier hQ hg (fun i hi => (hF i hi).2) hy
  refine ⟨hp, m, hm, ?_⟩
  have hq := corrected_symbol s y g
  have hs : orderSymbol 2 ⁅Q, P⁆ = pderiv (Sum.inl y) (orderSymbol 2 P) := by
    rw [(orderSymbol_lie hq.1 hp).2, hq.2, ← rightPoisson, rightPoisson_momentum]
  change pderiv (Sum.inl y) (orderSymbol 2 P) = _
  rw [← hs]
  change orderSymbol 2 ⁅Q, ⁅s.generator, ⁅s.generator, ⁅s.generator, Q⁆⁆⁆⁆ = _
  rw [corrected_jacobi_identity s.generator Q (B y y) m hm', map_add, map_add, map_smul,
    corrected_mixed_symbol hk ht B hsK hsT, hsK, residual_double_symbol s m (degree_le_two hf hm),
    form_jacobi, map_add, map_add, map_mul, rename_C, smul_eq_C_mul]

/-- The first bracket with the corrected derivative has zero linear part
on the visible complement and in its entire last coefficient. -/
theorem jacobi_vanishing (hn : 3 ≤ n) (he : s.Eligible) (hs : s.Normalized)
    (hk : k ≤ n - 2) (hp : s.Canonical k 0) (hr : s.quadraticRank = k)
    (hy : y.val = n - 1) (hg : g.totalDegree ≤ 2)
    (hQ : D s.drift y + M g ∈ s.algebra)
    (hF : ∀ i : Fin n, i.val < n - 1 →
      let F := pderiv i g - ω s.drift i y
      F.totalDegree ≤ 1 ∧ pderiv y F = 0) :
    residualMatrix s k y g = 0 ∧ ∀ i, (pderiv y (pderiv i g)).coeff 0 = 0 := by
  let Q := D s.drift y + M g
  let L := s.generator
  let P := ⁅L, ⁅L, ⁅L, Q⁆⁆⁆
  let B := correctedJacobian s y g
  have hmP : P ∈ s.algebra := s.algebra.lie_mem s.generator_mem
    (s.algebra.lie_mem s.generator_mem (s.algebra.lie_mem s.generator_mem hQ))
  obtain ⟨ho, m, hm, hder⟩ := corrected_third_derivative he.1 hy hg hQ hF
  let N := residualHessian m
  have hvis := visible_hessian_zero hn he hs hk hp hr hy hmP ho _ hder
  have hz := divisible_symbol_zero he.1 hs hy hQ hmP ho _ hder hvis
  have ht (j : Fin n) (hj : j ≠ y) : B y j = 0 := by
    simp [B, correctedJacobian, (hF j (by omega)).2]
  have hsym (i j : Fin n) (hi : i ≠ y) (hj : j ≠ y) : B i j = B j i := by
    unfold B correctedJacobian
    rw [residual_closed hn he hs hk hp hr hy (by omega) (by omega)]
  have hdiag (i : Fin n) (hi : k ≤ i.val) : N i i = 0 := by
    dsimp only [N, residualHessian]
    simp [multiplier_hessian_off_support hn he hk hp hr hm i i (Or.inl hi)]
  obtain ⟨hcol, hrest⟩ := jacobi_columns_zero hz ht hsym (hdiag y (by omega))
  constructor
  · apply Matrix.ext
    intro i j
    let a := visibleComplementIndex n k i
    let b := visibleComplementIndex n k j
    have ha : a.val = k + i.val := rfl
    have hai := i.isLt
    change B b a = 0
    exact hrest a (by omega) (hdiag a (by omega)) b
  · intro i
    rw [pderiv_comm y i, ← correctedJacobian_last s]
    exact hcol i

end

end MitterLean.CorankOnePolynomial.OperatorSystem
