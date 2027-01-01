module

public import MitterLean.Curvature.Affine
public import MitterLean.Constant.Growth
public import MitterLean.Curvature.LastCoefficientCases

@[expose] public section

/-!
# Affineness of the last coefficient

If the visible first-order coefficients are affine, a nonlinear last
coefficient produces operators of strictly increasing differential order.
Apply this criterion to the rows of the Wong matrix in Section 3.
-/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl.WeylAlgebra CorankOneGrowth

noncomputable section

variable {n : ℕ}

abbrev TailOp (n : ℕ) := PolyWeyl.WeylAlgebra (Fin n) ℝ

/-- The first-order element before taking the commutators of §3. -/
def tailField (s : OperatorSystem n) (w : Fin n → Poly n) (g : Poly n) : TailOp n :=
  (∑ a, M (w a) * D s.drift a) + M g

/-- The first symbol depends only on the vector field coefficients. -/
theorem tailField_symbol (s : OperatorSystem n) (w : Fin n → Poly n) (g : Poly n) :
    opOrder (s.tailField w g) ≤ 1 ∧
      orderSymbol 1 (s.tailField w g) = ∑ a, rename Sum.inl (w a) * X (Sum.inr a) := by
  have ht (a : Fin n) := orderSymbol_covariantVectorField s.drift (w a) 0 a
  simp only [M_zero, add_zero] at ht
  refine ⟨opOrder_add_le (opOrder_sum_le _ _ fun a _ => (ht a).1)
    ((opOrder_M g).le.trans (by omega)), ?_⟩
  simp only [tailField, map_add, map_sum, (ht _).2,
    orderSymbol_eq_zero_of_lt (opOrder_M g).le Nat.zero_lt_one, add_zero]

/-- The commutator with a visible covariant derivative differentiates all
vector field coefficients, with a new multiplication term. -/
theorem tailField_lie_D (s : OperatorSystem n) (w : Fin n → Poly n)
    (g : Poly n) (j : Fin n) :
    ⁅D s.drift j, s.tailField w g⁆ =
      s.tailField (fun a => pderiv j (w a))
        ((∑ a, w a * ω s.drift a j) + pderiv j g) := by
  have leibniz (A B C : TailOp n) : ⁅A, B * C⁆ = ⁅A, B⁆ * C + B * ⁅A, C⁆ := by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
    abel
  simp only [tailField, lie_add, lie_sum, leibniz, lie_D_M, lie_D_D, ← M_mul,
    Finset.sum_add_distrib, M_add, M_sum, add_assoc]

/-- Horizontal differentiation of the coefficients is realized inside the algebra. -/
theorem tailField_pderivList_mem {s : OperatorSystem n} (hs : s.Normalized)
    (l : List (Fin n)) (hl : ∀ j ∈ l, j.val < n - 1) (w : Fin n → Poly n) (g : Poly n)
    (hY : s.tailField w g ∈ s.algebra) :
    ∃ g', s.tailField (fun a => WongTailCases.pderivList l (w a)) g' ∈ s.algebra := by
  induction l with
  | nil => exact ⟨g, hY⟩
  | cons j l ih =>
    obtain ⟨g', hg'⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem j ha))
    have h := s.algebra.lie_mem (D_mem hs (hl j (by simp))) hg'
    rw [tailField_lie_D] at h
    exact ⟨_, h⟩

/-- The commutator Q uses k applications of ad L₀ to Y. -/
def tailSeed (s : OperatorSystem n) (Y : TailOp n) (k : ℕ) : TailOp n :=
  (fun P => ⁅s.generator, P⁆)^[k] Y

theorem tailSeed_mem {s : OperatorSystem n} {Y : TailOp n}
    (hY : Y ∈ s.algebra) (k : ℕ) : s.tailSeed Y k ∈ s.algebra := by
  induction k with
  | zero => exact hY
  | succ k ih =>
    rw [tailSeed, Function.iterate_succ_apply']
    exact s.algebra.lie_mem s.generator_mem ih

theorem tailSeed_symbol (s : OperatorSystem n) (w : Fin n → Poly n) (g : Poly n) (k : ℕ) :
    opOrder (s.tailSeed (s.tailField w g) k) ≤ 1 + k ∧
      orderSymbol (1 + k) (s.tailSeed (s.tailField w g) k) =
        (symbolTransport (σ := Fin n) (R := ℝ))^[k]
          (∑ a, rename Sum.inl (w a) * X (Sum.inr a)) := by
  induction k with
  | zero => exact s.tailField_symbol w g
  | succ k ih =>
    obtain ⟨ho, he⟩ := orderSymbol_lie_L₀ s.drift s.eta _ (1+k) ih.1
    rw [ih.2] at he
    simpa only [tailSeed, generator, Function.iterate_succ_apply', Nat.add_assoc] using And.intro ho he

/-- The normalized sequence of brackets from §3. -/
def tailSequence (s : OperatorSystem n) (Q : TailOp n) (k : ℕ) : ℕ → TailOp n
  | 0 => s.generator
  | m + 1 => ((k.factorial : ℝ)⁻¹) • ⁅s.tailSequence Q k m, Q⁆

theorem tailSequence_mem {s : OperatorSystem n} {Q : TailOp n} (hQ : Q ∈ s.algebra)
    (k m : ℕ) : s.tailSequence Q k m ∈ s.algebra := by
  induction m with
  | zero => exact s.generator_mem
  | succ m ih => exact s.algebra.smul_mem _ (s.algebra.lie_mem ih hQ)

private theorem del_sq_symbol (i : Fin n) :
    opOrder ((del (R := ℝ) i)^2) ≤ 2 ∧
      orderSymbol 2 ((del (R := ℝ) i)^2) = X (Sum.inr i)^2 := by
  let a : Fin n →₀ ℕ := Finsupp.single i 2
  have hdel : delPow (R := ℝ) a = del i ^ 2 := delPow_single i 2
  have hc : (normalEquiv (σ := Fin n) (R := ℝ)).symm (del i ^ 2) =
      Finsupp.single a 1 := by
    apply normalEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    change del i ^ 2 = normalEval (Finsupp.single a 1)
    rw [normalEval_single, hdel, M_one, one_mul]
  constructor
  · simp [opOrder, hc, a, Finsupp.sum_single_index]
  · simp [orderSymbol, hc, a, Finsupp.sum_single_index]
    change rename Sum.inr (monomial (Finsupp.single i 2) 1 : Poly n) = _
    rw [← rename_X, ← map_pow]
    congr 1
    simp [X, pow_two, monomial_mul_monomial, ← Finsupp.single_add]

private theorem opOrder_smul_bound {A : TailOp n} {k : ℕ} (h : opOrder A ≤ k) (c : ℝ) :
    opOrder (c • A) ≤ k := by
  change (normalEquiv.symm (c • A)).support.sup _ ≤ k
  rw [map_smul]
  apply (Finset.sup_mono ?_).trans h
  intro m hm
  rw [Finsupp.mem_support_iff, Finsupp.smul_apply] at hm
  exact Finsupp.mem_support_iff.mpr (fun hz => hm (by simp [hz]))

private theorem opOrder_sub_bound {A B : TailOp n} {k : ℕ}
    (ha : opOrder A ≤ k) (hb : opOrder B ≤ k) : opOrder (A-B) ≤ k := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B]
  exact opOrder_add_le ha (opOrder_smul_bound hb _)

private theorem generator_symbol (s : OperatorSystem n) :
    opOrder s.generator ≤ 2 ∧
      orderSymbol 2 s.generator = rename Sum.inr (WongTailGen.hamiltonian : Poly n) := by
  have hsq (i : Fin n) : D s.drift i ^ 2 =
      del i ^ 2 - (M (s.drift i) * del i + M (s.drift i) * del i) +
        M (s.drift i * s.drift i - pderiv i (s.drift i)) := by
    have h := lie_del_M i (s.drift i)
    rw [Ring.lie_def, sub_eq_iff_eq_add] at h
    rw [M_sub, M_mul, D, pow_two, pow_two]
    apply Subtype.ext
    let d := (del (R := ℝ) i).1
    let m := (M (s.drift i)).1
    let p := (M (pderiv i (s.drift i))).1
    change ((d - m) * (d - m)) = d * d - (m * d + m * d) + (m * m - p)
    have h' : d * m = p + m * d := congrArg Subtype.val h
    simp only [sub_mul, mul_sub, h']
    abel
  have ht (i : Fin n) := orderSymbol_vectorField (s.drift i) 0 i
  simp only [M_zero, add_zero] at ht
  have hl (i : Fin n) : opOrder (D s.drift i ^ 2) ≤ 2 ∧
      orderSymbol 2 (D s.drift i ^ 2) = X (Sum.inr i)^2 := by
    rw [hsq]
    have hm := (opOrder_M (s.drift i * s.drift i - pderiv i (s.drift i))).le
    have ho := opOrder_add_le (ht i).1 (ht i).1
    exact ⟨opOrder_add_le (opOrder_sub_bound (del_sq_symbol i).1
      (ho.trans (by omega))) (hm.trans (by omega)), by
      rw [map_add, map_sub, (del_sq_symbol i).2,
        orderSymbol_eq_zero_of_lt ho (by omega), orderSymbol_eq_zero_of_lt hm (by omega),
        sub_zero, add_zero]⟩
  constructor
  · exact opOrder_smul_bound (opOrder_sub_bound
      (opOrder_sum_le _ _ fun i _ => (hl i).1) ((opOrder_M s.eta).le.trans (by omega))) _
  · simp [generator, L₀, (hl _).2, orderSymbol_eq_zero_of_lt (opOrder_M s.eta).le
      (by omega : 0 < 2), WongTailGen.hamiltonian, smul_eq_C_mul, one_div]

/-- The position gradient of the transported first-order symbol, as in §3. -/
def TailSeedGradient (w : Fin n → Poly n) (z : Fin n) (k : ℕ) : Prop :=
  ∀ i : Fin n,
    pderiv (Sum.inl i) ((symbolTransport (σ := Fin n) (R := ℝ))^[k]
      (∑ a, rename Sum.inl (w a) * X (Sum.inr a))) =
        (k.factorial : ℝ) • rename Sum.inr (X z * pderiv i (homogeneousComponent (k+1) (w z)))

private theorem poisson_tail (q : WeylPhase (Fin n) ℝ) (z : Fin n)
    (w b : Poly n) (c : ℝ)
    (hq : ∀ i : Fin n, pderiv (Sum.inl i) q = c • rename Sum.inr (X z * pderiv i w)) :
    poisson (rename Sum.inr b) q = c • rename Sum.inr (WongTailGen.T z w b) := by
  simp only [poisson, pderiv_momentum_rename, zero_mul, sub_zero,
    pderiv_rename Sum.inr_injective, hq, WongTailGen.T, map_mul, map_sum, Finset.mul_sum,
    mul_smul_comm]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (c • ·) (by ac_rfl)

/-- With the position gradient of Q given, the entire sequence has the symbols T^m H
at the stated order bounds, regardless of whether any of these symbols vanishes. -/
theorem tailSequence_symbol (s : OperatorSystem n) (w : Fin n → Poly n)
    (g : Poly n) (z : Fin n) (k : ℕ) (hgrad : TailSeedGradient w z k) (m : ℕ) :
    let Q := s.tailSeed (s.tailField w g) k
    opOrder (s.tailSequence Q k m) ≤ 2 + m*k ∧
      orderSymbol (2 + m*k) (s.tailSequence Q k m) =
        rename Sum.inr ((WongTailGen.T z (homogeneousComponent (k+1) (w z)))^[m]
          WongTailGen.hamiltonian) := by
  let Q := s.tailSeed (s.tailField w g) k
  have hQ := s.tailSeed_symbol w g k
  change opOrder (s.tailSequence Q k m) ≤ 2 + m*k ∧ _
  induction m with
  | zero => simpa [tailSequence] using generator_symbol s
  | succ m ih =>
    obtain ⟨ho, he⟩ := orderSymbol_lie ih.1 hQ.1
    have hindex : 2 + m*k + (1+k) - 1 = 2 + (m+1)*k := by rw [Nat.add_mul]; omega
    rw [hindex] at ho he
    have hg : ∀ i : Fin n, _ := hgrad
    have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    refine ⟨opOrder_smul_bound ho _, ?_⟩
    rw [tailSequence, map_smul, he, ih.2, poisson_tail _ z _ _ _ (by simpa only [hQ.2]
      using hg), smul_smul, inv_mul_cancel₀ hfac, one_smul, Function.iterate_succ_apply']

/-- The polynomial dynamics give exact, strictly increasing differential orders. -/
theorem not_finite_of_tailSequence {s : OperatorSystem n} {w : Fin n → Poly n}
    {g : Poly n} (hY : s.tailField w g ∈ s.algebra) (z : Fin n) {k : ℕ}
    (hk : 0 < k) (hgrad : TailSeedGradient w z k)
    (hne : ∀ m, (WongTailGen.T z (homogeneousComponent (k+1) (w z)))^[m]
        WongTailGen.hamiltonian ≠ 0) : ¬ s.FiniteDimensional := by
  let Q := s.tailSeed (s.tailField w g) k
  have hsymbol (m : ℕ) := s.tailSequence_symbol w g z k hgrad m
  have hs (m : ℕ) : orderSymbol (2 + m*k) (s.tailSequence Q k m) ≠ 0 := by
    rw [(hsymbol m).2]
    intro h
    exact hne m (rename_injective _ Sum.inr_injective (h.trans (map_zero _).symm))
  have ho (m : ℕ) : opOrder (s.tailSequence Q k m) = 2 + m*k :=
    opOrder_eq_of_orderSymbol_ne_zero (hsymbol m).1 (hs m)
  apply not_finite_of_strictMono_opOrder (E := s.algebra.toSubmodule) (s.tailSequence Q k)
  · exact s.tailSequence_mem (tailSeed_mem hY k) k
  · intro m hz
    exact hs m (by rw [hz, map_zero])
  · intro i j hij
    simpa only [ho] using Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hk) 2

private theorem homogeneousComponent_pderiv (p : Poly n) (j : Fin n) (k : ℕ) :
    homogeneousComponent k (pderiv j p) = pderiv j (homogeneousComponent (k+1) p) := by
  ext m
  rw [coeff_homogeneousComponent, coeff_pderiv, coeff_pderiv, coeff_homogeneousComponent]
  simp [map_add, Finsupp.degree_single]

private theorem homogeneousComponent_pderivList (p : Poly n) (l : List (Fin n)) (k : ℕ) :
    homogeneousComponent k (WongTailCases.pderivList l p) =
      WongTailCases.pderivList l (homogeneousComponent (k+l.length) p) := by
  induction l generalizing k with
  | nil => rfl
  | cons j l ih =>
    change homogeneousComponent k (pderiv j (WongTailCases.pderivList l p)) = pderiv j _
    rw [homogeneousComponent_pderiv, ih, List.length_cons]
    rw [Nat.add_assoc, Nat.add_comm 1 l.length]
    rfl

private theorem totalDegree_pderivList_le (p : Poly n) (l : List (Fin n)) :
    (WongTailCases.pderivList l p).totalDegree ≤ p.totalDegree - l.length := by
  induction l with
  | nil => simp [WongTailCases.pderivList]
  | cons j l ih =>
    have h := totalDegree_pderiv_le_pred j (WongTailCases.pderivList l p)
    change (pderiv j (WongTailCases.pderivList l p)).totalDegree ≤ _
    simp only [List.length_cons]
    omega

private abbrev Phase := WeylPhase (Fin n) ℝ

private abbrev transportPower (k : ℕ) : Phase (n := n) →ₗ[ℝ] Phase (n := n) :=
  symbolTransport ^ k

private theorem transportPower_apply (k : ℕ) (p : Phase (n := n)) :
    transportPower k p = (symbolTransport (σ := Fin n) (R := ℝ))^[k] p :=
  pow_apply_eq_iterate _ _ _

private theorem pderiv_transportPower (i : Fin n) (k : ℕ) (p : Phase (n := n)) :
    pderiv (Sum.inl i) (transportPower k p) =
      transportPower k (pderiv (Sum.inl i) p) := by
  simp only [transportPower_apply]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', symbolTransport_apply, map_sum,
      pderiv_mul, pderiv_X_of_ne Sum.inr_ne_inl, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [pderiv_comm (Sum.inl i) (Sum.inl j), ih]

private theorem transportPower_momentum (k : ℕ) (p : Phase (n := n)) (b : Poly n) :
    transportPower k (p * rename Sum.inr b) = transportPower k p * rename Sum.inr b := by
  simp only [transportPower_apply]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, symbolTransport_apply, pderiv_mul,
      pderiv_momentum_rename, mul_zero, add_zero, Finset.sum_mul, mul_assoc]

private theorem transportPower_position (k : ℕ) (p : Poly n) (hp : p.totalDegree ≤ k) :
    transportPower k (rename Sum.inl p) =
      (k.factorial : ℝ) • rename Sum.inr (homogeneousComponent k p) := by
  induction k generalizing p with
  | zero =>
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)
    simp only [transportPower_apply, Function.iterate_zero_apply, homogeneousComponent_zero,
      Nat.factorial_zero, Nat.cast_one, one_smul]
    rw [hc]
    simp
  | succ k ih =>
    have hd (j : Fin n) : (pderiv j p).totalDegree ≤ k :=
      (totalDegree_pderiv_le_pred j p).trans (by omega)
    have hit : transportPower (k+1) (rename Sum.inl p) =
        transportPower k (symbolTransport (rename Sum.inl p)) := by
      simp only [transportPower_apply, Function.iterate_succ_apply]
    rw [hit, symbolTransport_apply, map_sum]
    simp only [pderiv_rename Sum.inl_injective]
    have hterm (j : Fin n) :
        transportPower k (X (Sum.inr j) * rename Sum.inl (pderiv j p)) =
          (k.factorial : ℝ) • rename Sum.inr (X j * pderiv j (homogeneousComponent (k+1) p)) := by
      rw [mul_comm, ← rename_X, transportPower_momentum, ih _ (hd j),
        homogeneousComponent_pderiv, smul_mul_assoc, ← map_mul, mul_comm]
    simp_rw [hterm, ← Finset.smul_sum, ← map_sum]
    rw [IsHomogeneous.sum_X_mul_pderiv (homogeneousComponent_isHomogeneous _ _), map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    exact mul_comm _ _

/-- Transporting a bounded-degree first-order symbol yields the position gradient of §3. -/
theorem tailGradientFormula (w : Fin n → Poly n) (z : Fin n) (k : ℕ) (hk : 0 < k)
    (hvis : ∀ a, a ≠ z → (w a).totalDegree ≤ 1) (htail : (w z).totalDegree ≤ k+1) :
    TailSeedGradient w z k := by
  unfold TailSeedGradient
  intro i
  rw [← transportPower_apply, pderiv_transportPower, map_sum, map_sum]
  have hterm (a : Fin n) :
      transportPower k (pderiv (Sum.inl i) (rename Sum.inl (w a) * X (Sum.inr a))) =
        (k.factorial : ℝ) • rename Sum.inr
          (X a * pderiv i (homogeneousComponent (k+1) (w a))) := by
    have hd : (pderiv i (w a)).totalDegree ≤ k := by
      apply (totalDegree_pderiv_le_pred i (w a)).trans
      by_cases ha : a = z
      · rw [ha]; omega
      · have := hvis a ha
        omega
    rw [pderiv_mul, pderiv_X_of_ne Sum.inr_ne_inl, mul_zero, add_zero]
    rw [pderiv_rename Sum.inl_injective, ← rename_X, transportPower_momentum,
      transportPower_position k _ hd, homogeneousComponent_pderiv, smul_mul_assoc,
      ← map_mul, mul_comm]
  simp_rw [hterm]
  apply Finset.sum_eq_single z
  · intro a _ ha
    have hz := homogeneousComponent_eq_zero (n := k+1) (φ := w a) (by have := hvis a ha; omega)
    simp [hz]
  · simp

/-- The operator tail criterion for a finite-dimensional normalized polynomial system. -/
theorem tailCriterion {s : OperatorSystem n} (hf : s.FiniteDimensional)
    (hs : s.Normalized) (hn : 2 ≤ n) : s.TailCriterion := by
  intro w g hY hvis a
  by_contra! ha
  let z : Fin n := ⟨n-1, by omega⟩
  have hz (i : Fin n) (hi : i ≠ z) : i.val < n-1 := by
    have hne : i.val ≠ n-1 := fun h => hi (Fin.ext h)
    have := i.isLt
    omega
  have haz : a = z := by
    by_contra h
    exact (not_lt_of_ge (hvis a (hz a h))) ha
  rw [haz] at ha
  let d := (w z).totalDegree
  have hd : 2 ≤ d := ha
  have htop : homogeneousComponent d (w z) ≠ 0 := by
    have hmax : ∃ m ∈ (w z).support, m.degree = d := by
      have hnonempty : (w z).support.Nonempty := by
        by_contra h
        have hempty := Finset.not_nonempty_iff_eq_empty.mp h
        have h0 : d = 0 := by simp [d, totalDegree, hempty]
        omega
      obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup (w z).support hnonempty Finsupp.degree
      exact ⟨m, hm, he.symm⟩
    obtain ⟨m, hm, he⟩ := hmax
    intro h
    have hc := congrArg (fun p : Poly n => p.coeff m) h
    simp [coeff_homogeneousComponent, he] at hc
    exact (mem_support_iff.mp hm) hc
  obtain ⟨l, hl, hlen, _, hne⟩ :=
    WongTailCases.exists_horizontal_derivative_iterate_ne_zero z d _
      (homogeneousComponent_isHomogeneous d (w z)) hd htop
  obtain ⟨g', hg'⟩ := tailField_pderivList_mem hs l (fun i hi => hz i (hl i hi)) w g hY
  let v := fun i => WongTailCases.pderivList l (w i)
  let k := d - l.length - 1
  have hk : 0 < k := by omega
  have hkd : k + 1 + l.length = d := by omega
  have hgrad := tailGradientFormula v z k hk
    (fun i hi => (totalDegree_pderivList_le (w i) l).trans
      ((Nat.sub_le _ _).trans (hvis i (hz i hi))))
    (by have h := totalDegree_pderivList_le (w z) l; change (v z).totalDegree ≤ d - l.length at h; omega)
  apply not_finite_of_tailSequence hg' z hk hgrad _ hf
  rw [homogeneousComponent_pderivList, hkd]
  exact hne

/-- All entries of Ω are affine once its visible block is affine. -/
theorem omega_affine_of_visible_of_finite {s : OperatorSystem n} (hf : s.FiniteDimensional)
    (hs : s.Normalized) (hn : 2 ≤ n)
    (hvis : ∀ i j : Fin n, i.val < n - 1 → j.val < n - 1 → (ω s.drift i j).totalDegree ≤ 1)
    (i j : Fin n) : (ω s.drift i j).totalDegree ≤ 1 :=
  omega_affine_of_visible hs hvis (tailCriterion hf hs hn) i j

/-- The standard-form theorem with the tail criterion supplied internally. -/
theorem omega_affine_of_canonical {s : OperatorSystem n} (hn : 2 ≤ n) (he : s.Eligible)
    (hs : s.Normalized) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n - 1) (hk₂ : k₂ ≤ 1)
    (hcan : s.Canonical k₁ k₂) (hrank : s.quadraticRank = k₁ + k₂)
    (i j : Fin n) : (ω s.drift i j).totalDegree ≤ 1 :=
  omega_affine hn he hs hk₁ hk₂ hcan hrank (tailCriterion he.1 hs hn) i j

end

end MitterLean.CorankOnePolynomial.OperatorSystem
