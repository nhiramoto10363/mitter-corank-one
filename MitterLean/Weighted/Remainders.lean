module

public import MitterLean.Weighted.Representative

@[expose] public section

/-! # Terms of lower weight in the generator commutator -/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra
local notation "ω" => PolyWeyl.WeylAlgebra.ω
open scoped BigOperators

noncomputable section

variable {n k : ℕ} {s : OperatorSystem n}
  {G : Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ}
  {d : Fin (n - 1 - k) → ℝ}

local notation "w" => WeightedFlow.phaseWeight (n := n)

theorem normalSymbol_sub (P Q : WeylAlgebra (Fin n) ℝ) :
    normalSymbol (P - Q) = normalSymbol P - normalSymbol Q :=
  map_sub (normalSymbol (σ := Fin n) (R := ℝ)).toLinearMap P Q

/-- Right multiplication by two coordinates, including the term with two
momentum derivatives. -/
theorem normalSymbol_mul_coordinate_pair (P : WeylAlgebra (Fin n) ℝ)
    (i j : Fin n) :
    normalSymbol (P * WeylAlgebra.M (X i * X j : Poly n)) =
      X (Sum.inl i) * X (Sum.inl j) * normalSymbol P +
      X (Sum.inl i) * pderiv (Sum.inr j) (normalSymbol P) +
      X (Sum.inl j) * pderiv (Sum.inr i) (normalSymbol P) +
      pderiv (Sum.inr j) (pderiv (Sum.inr i) (normalSymbol P)) := by
  rw [WeylAlgebra.M_mul, ← mul_assoc, normalSymbol_mul_M_X, normalSymbol_mul_M_X,
    map_add, Derivation.leibniz]
  simp [pderiv_X, smul_eq_mul]
  ring

/-- The full symbol of the commutator with a pure second derivative. -/
theorem normalSymbol_lie_del_sq (i : Fin n) (P : WeylAlgebra (Fin n) ℝ) :
    normalSymbol ⁅(WeylAlgebra.del (R := ℝ) i) ^ 2, P⁆ =
      2 * X (Sum.inr i) * pderiv (Sum.inl i) (normalSymbol P) +
      pderiv (Sum.inl i) (pderiv (Sum.inl i) (normalSymbol P)) := by
  rw [Ring.lie_def, normalSymbol_sub, pow_two, mul_assoc, ← mul_assoc P,
    normalSymbol_del_mul, normalSymbol_del_mul, normalSymbol_mul_del, normalSymbol_mul_del,
    map_add, Derivation.leibniz]
  simp [pderiv_X, smul_eq_mul]
  ring

private theorem normalSymbol_right_monomial (P : WeylAlgebra (Fin n) ℝ)
    {m : ℤ} (hP : WeightLE w m (normalSymbol P)) (α : Fin n →₀ ℕ) (c : ℝ) :
    let a : Poly n := monomial α c
    let d : ℕ := α.sum fun _ e => e
    WeightLE w (m + d - 3)
      (normalSymbol (P * WeylAlgebra.M a) - rename Sum.inl a * normalSymbol P) := by
  classical
  have step (a : Poly n) (d : ℕ) (i : Fin n)
      (ha : a.totalDegree ≤ d)
      (hr : WeightLE w (m + d - 3)
        (normalSymbol (P * WeylAlgebra.M a) - rename Sum.inl a * normalSymbol P)) :
      WeightLE w (m + (d + 1 : ℕ) - 3)
        (normalSymbol (P * WeylAlgebra.M (a * X i)) -
          rename Sum.inl (a * X i) * normalSymbol P) := by
    have hl := (position_weightLE ha).mul hP
    have hright : WeightLE w (m + d) (normalSymbol (P * WeylAlgebra.M a)) := by
      have h := (hr.mono (show m + d - 3 ≤ m + d by omega)).add
        (hl.mono (show (d : ℤ) + m ≤ m + d by omega))
      simpa only [sub_add_cancel] using h
    rw [WeylAlgebra.M_mul, ← mul_assoc, normalSymbol_mul_M_X,
      map_mul (rename (R := ℝ) (Sum.inl : Fin n → Fin n ⊕ Fin n)), rename_X]
    rw [show X (Sum.inl i) * normalSymbol (P * WeylAlgebra.M a) +
        pderiv (Sum.inr i) (normalSymbol (P * WeylAlgebra.M a)) -
        rename Sum.inl a * X (Sum.inl i) * normalSymbol P =
        X (Sum.inl i) * (normalSymbol (P * WeylAlgebra.M a) -
          rename Sum.inl a * normalSymbol P) +
        pderiv (Sum.inr i) (normalSymbol (P * WeylAlgebra.M a)) by ring]
    have hx : WeightLE w 1 (X (Sum.inl i) : WeylPhase (Fin n) ℝ) := weightLE_X _
    have hd := hright.pderiv (Sum.inr i)
    change WeightLE w (m + d - 2) _ at hd
    exact ((hx.mul hr).mono (by omega)).add (hd.mono (by omega))
  induction α using Finsupp.induction with
  | zero =>
    dsimp
    rw [normalSymbol_mul_M_C, rename_C, sub_self]
    exact weightLE_zero _
  | single_add i e β hi he ih =>
    have hpow (t : ℕ) :
        WeightLE w (m + (β.sum (fun _ e => e) + t : ℕ) - 3)
          (normalSymbol (P * WeylAlgebra.M (monomial β c * X i ^ t)) -
            rename Sum.inl (monomial β c * X i ^ t) * normalSymbol P) := by
      induction t with
      | zero => simpa using ih
      | succ t ht =>
        rw [pow_succ, ← mul_assoc, Nat.add_succ]
        apply step _ _ _ _ ht
        exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_monomial_le β c)
          (totalDegree_X_pow i t).le)
    rw [add_comm (Finsupp.single i e), monomial_add_single]
    simpa [Finsupp.sum_add_index'] using hpow e

/-- The commutator with a multiplier loses at least three units from the
sum of the two weight bounds because its zeroth derivative term cancels. -/
theorem normalSymbol_lie_multiplier (a : Poly n) (P : WeylAlgebra (Fin n) ℝ)
    {m : ℤ} {d : ℕ} (ha : a.totalDegree ≤ d) (hP : WeightLE w m (normalSymbol P)) :
    WeightLE w (m + d - 3) (normalSymbol ⁅WeylAlgebra.M a, P⁆) := by
  classical
  rw [a.as_sum, WeylAlgebra.M_sum, Ring.lie_def, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  let F := (normalSymbol (σ := Fin n) (R := ℝ)).toLinearMap
  change WeightLE w _ (F (∑ α ∈ a.support,
    (WeylAlgebra.M (monomial α (a.coeff α)) * P -
      P * WeylAlgebra.M (monomial α (a.coeff α)))))
  rw [map_sum]
  apply weightLE_sum
  intro α hα
  have hd : α.sum (fun _ e => e) ≤ d := by
    exact (Finset.le_sup (f := fun β => β.sum fun _ e => e) hα).trans ha
  have h := (normalSymbol_right_monomial P hP α (a.coeff α)).neg
  change WeightLE w (m + d - 3) (normalSymbol (_ - _))
  rw [normalSymbol_sub, normalSymbol_M_mul]
  simpa only [neg_sub] using
    h.mono (show m + (α.sum fun _ e => e : ℕ) - 3 ≤ m + d - 3 by omega)

/-- The bracket with a drift summand costs three weight units relative to
the sum of the weight bounds for the two operators. -/
theorem normalSymbol_lie_drift (a : Poly n) (i : Fin n)
    (P : WeylAlgebra (Fin n) ℝ) {m : ℤ} {d : ℕ}
    (ha : a.totalDegree ≤ d) (hP : WeightLE w m (normalSymbol P)) :
    WeightLE w (m + d - 1)
      (normalSymbol ⁅WeylAlgebra.M a * WeylAlgebra.del (R := ℝ) i, P⁆) := by
  have hdecomp : ⁅WeylAlgebra.M a * WeylAlgebra.del (R := ℝ) i, P⁆ =
      WeylAlgebra.M a * ⁅WeylAlgebra.del (R := ℝ) i, P⁆ +
        ⁅WeylAlgebra.M a, P⁆ * WeylAlgebra.del (R := ℝ) i := by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
    abel
  have hdel : normalSymbol ⁅WeylAlgebra.del (R := ℝ) i, P⁆ =
      pderiv (Sum.inl i) (normalSymbol P) := by
    rw [Ring.lie_def, normalSymbol_sub, normalSymbol_del_mul, normalSymbol_mul_del,
      mul_comm (normalSymbol P), add_sub_cancel_left]
  rw [hdecomp]
  change WeightLE w _ ((normalSymbol (σ := Fin n) (R := ℝ)).toLinearMap (_ + _))
  rw [map_add]
  change WeightLE w _ (normalSymbol _ + normalSymbol _)
  rw [normalSymbol_M_mul, normalSymbol_mul_del, hdel, mul_comm _ (X (Sum.inr i))]
  have hl := hP.pderiv (Sum.inl i)
  change WeightLE w (m - 1) _ at hl
  have hx : WeightLE w 2 (X (Sum.inr i) : WeylPhase (Fin n) ℝ) := weightLE_X _
  exact (((position_weightLE ha).mul hl).mono (by omega)).add
    ((hx.mul (normalSymbol_lie_multiplier a P ha hP)).mono (by omega))

private theorem D_sq_expansion (f : Fin n → Poly n) (i : Fin n) :
    WeylAlgebra.D f i ^ 2 =
      WeylAlgebra.del i ^ 2 - (2 : ℝ) • (WeylAlgebra.M (f i) * WeylAlgebra.del i) +
        WeylAlgebra.M (f i ^ 2 - pderiv i (f i)) := by
  have h := lie_del_M i (f i)
  rw [Ring.lie_def, sub_eq_iff_eq_add] at h
  have hexpand : WeylAlgebra.D f i ^ 2 = WeylAlgebra.del i ^ 2 -
      (WeylAlgebra.del i * WeylAlgebra.M (f i) + WeylAlgebra.M (f i) * WeylAlgebra.del i) +
      WeylAlgebra.M (f i) * WeylAlgebra.M (f i) := by
    have expand {A : Type} [Ring A] (a b : A) :
        (a - b) ^ 2 = a ^ 2 - (a * b + b * a) + b * b := by
      rw [pow_two, pow_two, sub_mul, mul_sub, mul_sub]
      abel
    exact expand (WeylAlgebra.del (R := ℝ) i) (WeylAlgebra.M (f i))
  rw [hexpand, h, WeylAlgebra.M_sub, pow_two (f i), WeylAlgebra.M_mul, two_smul]
  abel

set_option maxHeartbeats 800000 in
/-- The reference generator separates into the kinetic and quadratic drift
terms and a remainder whose commutator does not raise weight. -/
theorem phi_zero_generator_decomposition (y : Fin n) {g : Poly n}
    (hη : s.eta.totalDegree ≤ 4)
    (hqη : homogeneousComponent 4 s.eta = (homogeneousComponent 2 g) ^ 2) :
    let q := homogeneousComponent 2 g
    ∃ R : WeylAlgebra (Fin n) ℝ,
      WeylAlgebra.L₀ (representativeDrift s y g) s.eta =
        (2⁻¹ : ℝ) • (∑ i : Fin n, WeylAlgebra.del i ^ 2) -
          WeylAlgebra.M q * WeylAlgebra.del y + R ∧
      ∀ (P : WeylAlgebra (Fin n) ℝ) (m : ℤ),
        WeightLE w m (normalSymbol P) → WeightLE w m (normalSymbol ⁅R, P⁆) := by
  classical
  dsimp only
  let q := homogeneousComponent 2 g
  let t (i : Fin n) : Poly n := if i = y then q else 0
  let b (i : Fin n) : Poly n := ∑ j, C ((ω s.drift j i).coeff 0 / 2) * X j
  let f := representativeDrift s y g
  let a (i : Fin n) := 2 * t i * b i + b i ^ 2 - pderiv i (f i)
  let r := (∑ i, a i) - (s.eta - q ^ 2)
  have hf (i : Fin n) : f i = t i + b i := rfl
  have ht (i : Fin n) : (t i).totalDegree ≤ 2 := by
    dsimp only [t]
    split_ifs
    · exact (homogeneousComponent_isHomogeneous _ _).totalDegree_le
    · simp
  have hb (i : Fin n) : (b i).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  have ha (i : Fin n) : (a i).totalDegree ≤ 3 := by
    have hd : (pderiv i (f i)).totalDegree ≤ 1 := by
      apply (totalDegree_pderiv_le_pred i (f i)).trans
      have hfi : (f i).totalDegree ≤ 2 := by
        rw [hf]
        exact (totalDegree_add _ _).trans (max_le (ht i) ((hb i).trans (by decide)))
      omega
    have hcross : (2 * t i * b i).totalDegree ≤ 3 := by
      rw [← map_ofNat C 2]
      exact (totalDegree_mul _ _).trans
        (add_le_add ((totalDegree_mul _ _).trans (by simpa using ht i)) (hb i))
    have hsq : (b i ^ 2).totalDegree ≤ 2 := by
      rw [pow_two]
      exact (totalDegree_mul _ _).trans (add_le_add (hb i) (hb i))
    dsimp only [a]
    rw [sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le hcross (hsq.trans (by decide))))
      (by simpa using hd.trans (show 1 ≤ 3 by decide)))
  have hr : r.totalDegree ≤ 3 := by
    dsimp only [r]
    rw [sub_eq_add_neg, ← hqη]
    exact (totalDegree_add _ _).trans (max_le
      (totalDegree_finsetSum_le fun i _ => ha i)
      (by rw [totalDegree_neg]; exact degree_sub_component hη))
  let R := (2⁻¹ : ℝ) • WeylAlgebra.M r -
    ∑ i : Fin n, WeylAlgebra.M (b i) * WeylAlgebra.del i
  refine ⟨R, ?_, ?_⟩
  · have hexpand (i : Fin n) : f i ^ 2 - pderiv i (f i) = t i ^ 2 + a i := by
      conv_lhs => rw [show f i ^ 2 = (t i + b i) ^ 2 by rw [hf]]
      dsimp only [a]
      ring
    have hts : (∑ i : Fin n, t i ^ 2) = q ^ 2 := by
      simp [t, apply_ite (fun x : Poly n => x ^ 2)]
    have htd : (∑ i : Fin n, WeylAlgebra.M (t i) * WeylAlgebra.del i) =
        WeylAlgebra.M q * WeylAlgebra.del y := by
      simp [t, apply_ite (fun x : Poly n => WeylAlgebra.M x), ite_mul, WeylAlgebra.M_zero]
    change (2⁻¹ : ℝ) • ((∑ i, WeylAlgebra.D f i ^ 2) - WeylAlgebra.M s.eta) = _
    have hdrift : ∑ i : Fin n, WeylAlgebra.M (f i) * WeylAlgebra.del i =
        WeylAlgebra.M q * WeylAlgebra.del y + ∑ i : Fin n, WeylAlgebra.M (b i) * WeylAlgebra.del i := by
      simp only [hf, WeylAlgebra.M_add, add_mul, Finset.sum_add_distrib, htd]
    simp only [D_sq_expansion, hexpand, WeylAlgebra.M_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hdrift, ← WeylAlgebra.M_sum, hts]
    dsimp only [R, r]
    simp only [WeylAlgebra.M_sub, smul_sub, smul_add, smul_smul]
    norm_num
    abel
  · intro P m hP
    have hS : ∀ i : Fin n, WeightLE w m
        (normalSymbol ⁅WeylAlgebra.M (b i) * WeylAlgebra.del i, P⁆) := by
      intro i
      simpa using normalSymbol_lie_drift (b i) i P (hb i) hP
    let N := (normalSymbol (σ := Fin n) (R := ℝ)).toLinearMap
    change WeightLE w m (N ⁅R, P⁆)
    simp only [R, sub_lie, smul_lie, sum_lie, map_sub, map_smul, map_sum]
    have hM : WeightLE w m ((2⁻¹ : ℝ) • normalSymbol ⁅WeylAlgebra.M r, P⁆) := by
      simpa using (normalSymbol_lie_multiplier r P hr hP).smul (2⁻¹ : ℝ)
    change WeightLE w m ((2⁻¹ : ℝ) • normalSymbol ⁅WeylAlgebra.M r, P⁆ -
      ∑ i : Fin n, normalSymbol ⁅WeylAlgebra.M (b i) * WeylAlgebra.del i, P⁆)
    exact hM.sub (weightLE_sum _ _ _ fun i _ => hS i)

theorem quadratic_coordinates {q : Poly n} (hq : q.IsHomogeneous 2) :
    q = ∑ i : Fin n, ∑ j : Fin n,
      C ((pderiv j (pderiv i q)).coeff 0 / 2) * (X i * X j) := by
  classical
  have hl (i : Fin n) : (pderiv i q).IsHomogeneous 1 := hq.pderiv
  have hc (i j : Fin n) : pderiv j (pderiv i q) =
      C ((pderiv j (pderiv i q)).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (hl i).pderiv.totalDegree_le)
  have hgrad (i : Fin n) : pderiv i q = ∑ j, X j * C ((pderiv j (pderiv i q)).coeff 0) := by
    have h := (hl i).sum_X_mul_pderiv
    rw [one_smul] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg (X j * ·) (hc i j)
  have h := hq.sum_X_mul_pderiv
  have hs : (∑ i, X i * pderiv i q) =
      ∑ i : Fin n, ∑ j : Fin n, X i * (X j * C ((pderiv j (pderiv i q)).coeff 0)) :=
    Finset.sum_congr rfl fun i _ => (congrArg (X i * ·) (hgrad i)).trans (Finset.mul_sum ..)
  rw [hs] at h
  have hh := congrArg (fun a : Poly n => (2⁻¹ : ℝ) • a) h
  rw [← Nat.cast_smul_eq_nsmul ℝ 2 q, Nat.cast_ofNat] at hh
  rw [smul_smul] at hh
  norm_num at hh
  refine hh.symm.trans ?_
  simp only [Finset.smul_sum, smul_eq_C_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv, map_mul, one_mul]
  ring

def rightFirstOrder (a : Poly n) (p : WeylPhase (Fin n) ℝ) :
    WeylPhase (Fin n) ℝ :=
  ∑ i : Fin n, rename Sum.inl (pderiv i a) * pderiv (Sum.inr i) p

private theorem rightFirstOrder_add (a b : Poly n) (p : WeylPhase (Fin n) ℝ) :
    rightFirstOrder (a + b) p = rightFirstOrder a p + rightFirstOrder b p := by
  simp only [rightFirstOrder, map_add, add_mul, Finset.sum_add_distrib]

private theorem rightFirstOrder_smul (r : ℝ) (a : Poly n) (p : WeylPhase (Fin n) ℝ) :
    rightFirstOrder (r • a) p = r • rightFirstOrder a p := by
  simp only [rightFirstOrder, smul_eq_C_mul, pderiv_C_mul, map_mul, rename_C,
    Finset.mul_sum, mul_assoc]

private theorem rightFirstOrder_coordinate_pair (i j : Fin n)
    (p : WeylPhase (Fin n) ℝ) :
    rightFirstOrder (X i * X j) p =
      X (Sum.inl i) * pderiv (Sum.inr j) p + X (Sum.inl j) * pderiv (Sum.inr i) p := by
  classical
  have hd (l : Fin n) : pderiv l (X i * X j : Poly n) =
      (if l = i then X j else 0) + (if l = j then X i else 0) := by
    have hx (b : Fin n) : pderiv l (X b : Poly n) = if l = b then 1 else 0 := by
      by_cases hb : l = b
      · subst b
        simp
      · rw [pderiv_X_of_ne (Ne.symm hb), ite_eq_right hb]
    simp only [pderiv_mul, hx, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
  have hr (a b c : Fin n) :
      rename (R := ℝ) Sum.inl (if a = b then X c else 0) =
        (if a = b then X (Sum.inl c) else (0 : WeylPhase (Fin n) ℝ)) := by
    split_ifs <;> simp
  simp only [rightFirstOrder, hd, map_add, hr, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact add_comm _ _

set_option maxHeartbeats 800000 in
/-- After removing the terms of contraction order zero and one, right
multiplication by a position quadratic lowers the input weight by four. -/
theorem normalSymbol_right_quadratic (P : WeylAlgebra (Fin n) ℝ)
    {q : Poly n} (hq : q.IsHomogeneous 2) {m : ℤ}
    (hP : WeightLE w m (normalSymbol P)) :
    WeightLE w (m - 4) (normalSymbol (P * WeylAlgebra.M q) -
      rename Sum.inl q * normalSymbol P - rightFirstOrder q (normalSymbol P)) := by
  classical
  let p := normalSymbol P
  have hterm (i j : Fin n) :
      normalSymbol (P * WeylAlgebra.M (X i * X j : Poly n)) -
        rename Sum.inl (X i * X j) * p - rightFirstOrder (X i * X j) p =
          pderiv (Sum.inr j) (pderiv (Sum.inr i) p) := by
    rw [normalSymbol_mul_coordinate_pair, map_mul, rename_X, rename_X,
      rightFirstOrder_coordinate_pair]
    abel
  let F : Poly n →ₗ[ℝ] WeylPhase (Fin n) ℝ :=
    { toFun := fun a => normalSymbol (P * WeylAlgebra.M a) -
        rename Sum.inl a * p - rightFirstOrder a p
      map_add' := by
        intro a b
        simp only [WeylAlgebra.M_add, mul_add, map_add, add_mul, rightFirstOrder_add]
        abel
      map_smul' := by
        intro r a
        change normalSymbol (P * WeylAlgebra.M (r • a)) -
          rename Sum.inl (r • a) * p - rightFirstOrder (r • a) p =
          r • (normalSymbol (P * WeylAlgebra.M a) -
            rename Sum.inl a * p - rightFirstOrder a p)
        rw [WeylAlgebra.M_smul, mul_smul_comm, (normalSymbol (σ := Fin n) (R := ℝ)).map_smul,
          rightFirstOrder_smul, smul_sub, smul_sub]
        congr 2
        simp only [smul_eq_C_mul, map_mul, rename_C, mul_assoc] }
  change WeightLE w (m - 4) (F q)
  rw [quadratic_coordinates hq, map_sum]
  apply weightLE_sum
  intro i _
  rw [map_sum]
  apply weightLE_sum
  intro j _
  rw [← smul_eq_C_mul, map_smul]
  change WeightLE w (m - 4) (((pderiv j (pderiv i q)).coeff 0 / 2) •
    (normalSymbol (P * WeylAlgebra.M (X i * X j : Poly n)) -
      rename Sum.inl (X i * X j) * p - rightFirstOrder (X i * X j) p))
  rw [hterm]
  have hd := (hP.pderiv (Sum.inr i)).pderiv (Sum.inr j)
  change WeightLE w (m - 2 - 2) _ at hd
  exact (hd.mono (by omega)).smul _

/-- The quadratic drift bracket differs from its first-derivative terms
by a symbol of weight at most `m - 2`. -/
theorem normalSymbol_quadratic_drift_remainder (P : WeylAlgebra (Fin n) ℝ)
    (y : Fin n) {q : Poly n} (hq : q.IsHomogeneous 2) {m : ℤ}
    (hP : WeightLE w m (normalSymbol P)) :
    WeightLE w (m - 2) (normalSymbol ⁅WeylAlgebra.M q * WeylAlgebra.del y, P⁆ -
      (rename Sum.inl q * pderiv (Sum.inl y) (normalSymbol P) -
        X (Sum.inr y) * rightFirstOrder q (normalSymbol P))) := by
  rw [Ring.lie_def, normalSymbol_sub, mul_assoc, ← mul_assoc P, normalSymbol_M_mul,
    normalSymbol_del_mul, normalSymbol_mul_del]
  have h :
      rename Sum.inl q * (X (Sum.inr y) * normalSymbol P + pderiv (Sum.inl y) (normalSymbol P)) -
        normalSymbol (P * WeylAlgebra.M q) * X (Sum.inr y) -
        (rename Sum.inl q * pderiv (Sum.inl y) (normalSymbol P) -
          X (Sum.inr y) * rightFirstOrder q (normalSymbol P)) =
      -(X (Sum.inr y) * (normalSymbol (P * WeylAlgebra.M q) -
        rename Sum.inl q * normalSymbol P - rightFirstOrder q (normalSymbol P))) := by ring
  rw [h]
  have hx : WeightLE w 2 (X (Sum.inr y) : WeylPhase (Fin n) ℝ) := weightLE_X _
  exact ((hx.mul (normalSymbol_right_quadratic P hq hP)).mono (by omega)).neg

/-- The second derivatives in the kinetic commutator lower weight by two. -/
theorem normalSymbol_kinetic_remainder (P : WeylAlgebra (Fin n) ℝ) {m : ℤ}
    (hP : WeightLE w m (normalSymbol P)) :
    WeightLE w (m - 2) (normalSymbol ⁅(2⁻¹ : ℝ) •
        (∑ i : Fin n, WeylAlgebra.del (R := ℝ) i ^ 2), P⁆ -
      ∑ i : Fin n, X (Sum.inr i) * pderiv (Sum.inl i) (normalSymbol P)) := by
  let N := (normalSymbol (σ := Fin n) (R := ℝ)).toLinearMap
  change WeightLE w _ (N ⁅_, P⁆ - _)
  simp only [smul_lie, sum_lie, map_smul, map_sum]
  change WeightLE w _ ((2⁻¹ : ℝ) •
    (∑ i : Fin n, normalSymbol ⁅WeylAlgebra.del i ^ 2, P⁆) - _)
  simp only [normalSymbol_lie_del_sq, Finset.sum_add_distrib, smul_add]
  have hcancel :
      (2⁻¹ : ℝ) • (∑ i : Fin n, 2 * X (Sum.inr i) * pderiv (Sum.inl i) (normalSymbol P)) =
        ∑ i : Fin n, X (Sum.inr i) * pderiv (Sum.inl i) (normalSymbol P) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_C_mul, ← map_ofNat C 2, ← mul_assoc, ← mul_assoc, ← map_mul]
    norm_num
  rw [hcancel, add_sub_cancel_left]
  apply WeightLE.smul
  apply weightLE_sum
  intro i _
  have hd := (hP.pderiv (Sum.inl i)).pderiv (Sum.inl i)
  change WeightLE w (m - 1 - 1) _ at hd
  exact hd.mono (by omega)

end

end MitterLean.CorankOnePolynomial.OperatorSystem
