module

public import MitterLean.Support.InnerContractions
public import MitterLean.Support.Eigenline
public import MitterLean.Support.LastContraction

@[expose] public section

/-!
# Columns outside the maximal quadratic support

Fix the complementary momenta to isolate a supported Hessian.
An eigenline detects growth whenever that Hessian is nonzero, as in
the proof of Proposition 4.1.
-/

namespace MitterLean.OutsideColumns

open MvPolynomial SupportSymbols
open scoped BigOperators Matrix

variable {n : ℕ}

noncomputable def freeze (S : Finset (Fin n)) (v : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval (fun i => if i ∈ S then X i else C (v i))

private lemma freeze_X (S : Finset (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    freeze S v (X i) = if i ∈ S then X i else C (v i) := by simp [freeze]

private lemma freeze_C (S : Finset (Fin n)) (v : Fin n → ℝ) (r : ℝ) :
    freeze S v (C r) = C r := by simp [freeze]

private lemma freeze_pderiv {S : Finset (Fin n)} (v : Fin n → ℝ) {i : Fin n} (hi : i ∈ S)
    (p : MvPolynomial (Fin n) ℝ) :
    freeze S v (pderiv i p) = pderiv i (freeze S v p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    by_cases hj : j ∈ S
    · by_cases hji : j = i
      · subst j
        simp [hp, freeze_X, hi]
      · simp [hp, freeze_X, hj, pderiv_X_of_ne hji]
    · have hji : j ≠ i := ne_of_mem_of_not_mem hi hj |>.symm
      simp [hp, freeze_X, hj, pderiv_X_of_ne hji]

private noncomputable def atTailZero (t : Fin n) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  freeze ({t}ᶜ) 0

/-- In §4 the cubic identity is available for visible columns, so first restrict it
to the hyperplane where the last coordinate vanishes. -/
theorem support_quad_zero_of_cubic (A : Finset (Fin n)) (t : Fin n) (ht : t ∉ A)
    (u q : Fin n → MvPolynomial (Fin n) ℝ) (μ : Fin n → ℝ)
    (hu : ∀ j ∈ A, t ∉ (u j).vars)
    (hq : ∀ j ∈ A, q j = u j + C (μ j) * X t ^ 2)
    (htail : q t = -X t * ∑ s ∈ A, C (μ s) * X s)
    (hanti : ∑ j ∈ A, X j * u j = 0)
    (hcubic : ∀ j ∈ A, ∑ s ∈ insert t A, q s * pderiv s (q j) = 0) :
    ∀ j ∈ insert t A, q j = 0 := by
  have hu_fix : ∀ j ∈ A, atTailZero t (u j) = u j := by
    intro j hj
    change eval₂Hom C (fun i => if i ∈ ({t} : Finset (Fin n))ᶜ then X i else C 0) (u j) = _
    calc
      _ = eval₂Hom C X (u j) := by
        apply eval₂Hom_congr' rfl _ rfl
        intro i hi _
        have hne : i ≠ t := fun e => hu j hj (e ▸ hi)
        simp [hne]
      _ = _ := eval₂_eta _
  have hq_eval : ∀ j ∈ A, atTailZero t (q j) = u j := by
    intro j hj
    rw [hq j hj, map_add, hu_fix j hj]
    simp [atTailZero, freeze_X]
  have ht_eval : atTailZero t (q t) = 0 := by simp [htail, atTailZero, freeze_X]
  have hu_zero : ∀ j ∈ A, u j = 0 := by
    apply InnerContractions.visible_quad_zero_of_cubic A u _ hanti
    intro j hj
    have h := congrArg (atTailZero t) (hcubic j hj)
    rw [Finset.sum_insert ht, map_add, map_mul, ht_eval, zero_mul, zero_add, map_sum,
      map_zero] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro s hs
    have hs' : s ∈ ({t} : Finset (Fin n))ᶜ := by simpa using ne_of_mem_of_not_mem hs ht
    have hc := freeze_pderiv 0 hs' (q j)
    change atTailZero t (pderiv s (q j)) = pderiv s (atTailZero t (q j)) at hc
    rw [map_mul, hq_eval s hs, hc, hq_eval j hj]
  have hμ : ∀ j ∈ A, μ j = 0 := by
    intro j hj
    have h := hcubic j hj
    rw [Finset.sum_insert ht, Finset.sum_eq_zero, add_zero, hq j hj, hu_zero j hj, zero_add,
      pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one] at h
    · have he := congrArg (eval (fun i => if i = t ∨ i = j then 1 else 0)) h
      rw [htail] at he
      simp only [eval_mul, eval_neg, eval_X, eval_C, eval_pow, map_natCast, map_zero, map_sum] at he
      rw [Finset.sum_eq_single j] at he
      · simp at he
        nlinarith
      · intro s hs hsj
        simp [hsj, ne_of_mem_of_not_mem hs ht]
      · exact fun hn => (hn hj).elim
    · intro s hs
      rw [hq j hj, hu_zero j hj, zero_add, pderiv_C_mul, pderiv_pow,
        pderiv_X_of_ne (ne_of_mem_of_not_mem hs ht).symm, mul_zero, mul_zero, mul_zero]
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · rw [htail, Finset.sum_eq_zero (fun s hs => by simp [hμ s hs]), mul_zero]
  · simp [hq j hj, hu_zero j hj, hμ j hj]

/-- The coefficients of the vanished quadratic contractions kill every slope
with any of its three indices in the support. -/
theorem partial_constancy (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → ℝ)
    (c : Fin n → Fin n → ℝ)
    (hskew : ∀ i j k, T i j k = -T j i k)
    (hcyclic : ∀ i j k, T i j k + T j k i + T k i j = 0)
    (hq : ∀ j, contractionQuad S T j = 0) :
    (∀ s ∈ S, ∀ j, affineEntry (c s j) (T s j) = C (c s j)) ∧
    (∀ s ∈ S, ∀ i j, pderiv s (affineEntry (c i j) (T i j)) = 0) := by
  have h := SupportContractions.slopes_touching_support S T hskew hcyclic hq
  constructor
  · intro s hs j
    simp [affineEntry, fun k => h s j k (Or.inl hs)]
  · intro s hs i j
    rw [pderiv_affineEntry, h i j s (Or.inr (Or.inr hs)), map_zero]

/-- Columns use the coefficients of `-F_j`, including the signed Hessian. -/
noncomputable def outsideW1 (B : Finset (Fin n)) (c : Fin n → ℝ)
    (b : Fin n → Fin n → ℝ) (H : Fin n → Matrix (Fin n) (Fin n) ℝ) : PhasePoly n ℝ :=
  ∑ j ∈ B, phaseW1 (c j) (b j) (H j) j

/-- Index `k` stands for `d - 2` in the sequence from §4. -/
noncomputable def outsideSymbols (w₁ : PhasePoly n ℝ) : ℕ → PhasePoly n ℝ
  | 0 => poissonBracket symbolL0 w₁
  | k + 1 => poissonBracket (outsideSymbols w₁ k) w₁

private lemma bracket_sum_right (p : PhasePoly n ℝ) (B : Finset (Fin n))
    (w : Fin n → PhasePoly n ℝ) :
    poissonBracket p (∑ j ∈ B, w j) = ∑ j ∈ B, poissonBracket p (w j) := by
  unfold poissonBracket
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

/-- The initial symbol is the bracket of the kinetic symbol with the sum of
the signed first-order column symbols. -/
theorem outsideW1_eq (B : Finset (Fin n)) (c : Fin n → ℝ)
    (b : Fin n → Fin n → ℝ) (H : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    outsideW1 B c b H = poissonBracket symbolL0 (∑ j ∈ B, symbolU (c j) (b j) (H j) j) :=
  (bracket_sum_right _ _ _).symm

noncomputable def momentumSymbols (B : Finset (Fin n))
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) : ℕ → MvPolynomial (Fin n) ℝ
  | 0 => ∑ j ∈ B, X j * quadForm (H j)
  | k + 1 => ∑ j ∈ B, poissonStep (H j) j (momentumSymbols B H k)

theorem outsideSymbols_eq_lift (B : Finset (Fin n)) (c : Fin n → ℝ)
    (b : Fin n → Fin n → ℝ) (H : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ j ∈ B, (H j).IsSymm) (k : ℕ) :
    outsideSymbols (outsideW1 B c b H) k = liftXi (momentumSymbols B H k) := by
  induction k with
  | zero =>
    rw [outsideSymbols, outsideW1, bracket_sum_right, momentumSymbols, map_sum]
    exact Finset.sum_congr rfl fun j hj => phaseW2_eq (c j) (b j) (hsym j hj) j
  | succ k ih =>
    rw [outsideSymbols, ih, outsideW1, bracket_sum_right, momentumSymbols, map_sum]
    exact Finset.sum_congr rfl fun j hj =>
      poissonBracket_liftXi_phaseW1 (c j) (b j) (hsym j hj) j _

/-- Hessian after specializing the outside momenta to `v`. -/
noncomputable def mixedH (B : Finset (Fin n)) (v : Fin n → ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j ∈ B, v j • H j

private lemma mixedH_apply (B : Finset (Fin n)) (v : Fin n → ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (i l : Fin n) :
    mixedH B v H i l = ∑ j ∈ B, v j * H j i l := by
  simp [mixedH, Matrix.sum_apply, Matrix.smul_apply]

private lemma mixedH_symm {B : Finset (Fin n)} (v : Fin n → ℝ)
    {H : Fin n → Matrix (Fin n) (Fin n) ℝ} (hsym : ∀ j ∈ B, (H j).IsSymm) :
    (mixedH B v H).IsSymm := by
  ext i l
  simp only [Matrix.transpose_apply, mixedH_apply]
  exact Finset.sum_congr rfl fun j hj => by rw [isSymm_apply (hsym j hj) i l]

def Supported (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i l, i ∉ S ∨ l ∉ S → M i l = 0

private lemma supported_mul {S : Finset (Fin n)} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : Supported S M) (hN : Supported S N) : Supported S (M * N) := by
  intro i l h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases h with hi | hl
  · rw [hM i k (Or.inl hi), zero_mul]
  · rw [hN k l (Or.inr hl), mul_zero]

private lemma supported_pow_succ {S : Finset (Fin n)} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : Supported S M) (k : ℕ) : Supported S (M ^ (k + 1)) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ]; exact supported_mul ih h

private lemma freeze_row {S : Finset (Fin n)} (v : Fin n → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : Supported S M) (i : Fin n) :
    freeze S v (∑ l : Fin n, C (M i l) * X l) = ∑ l : Fin n, C (M i l) * X l := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l ∈ S
  · simp [freeze_X, hl]
  · simp [hM i l (Or.inr hl)]

private lemma freeze_quadForm {S : Finset (Fin n)} (v : Fin n → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : Supported S M) :
    freeze S v (quadForm M) = quadForm M := by
  unfold quadForm
  simp only [map_sum, map_mul, freeze_C, freeze_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hi : i ∈ S <;> by_cases hl : l ∈ S
  · simp [hi, hl]
  · simp [hM i l (Or.inr hl)]
  · simp [hM i l (Or.inl hi)]
  · simp [hM i l (Or.inl hi)]

private noncomputable def direction (M : Matrix (Fin n) (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, (∑ l : Fin n, C (M i l) * X l) * pderiv i p

private lemma direction_quadForm (t : Fin n) {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (r : ℝ) :
    direction M (C r * quadForm N) = C r * (C 2 * quadForm (M * N)) := by
  have h := poissonStep_quadForm t hM hN
  simp only [poissonStep_apply, mul_assoc, ← Finset.mul_sum] at h
  have h' : direction M (quadForm N) = C 2 * quadForm (M * N) := by
    apply mul_left_cancel₀ (X_ne_zero t)
    rw [direction, h, mul_left_comm]
  rw [← h']
  simp only [direction, pderiv_C_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma direction_mixedH (B : Finset (Fin n)) (v : Fin n → ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ) :
    direction (mixedH B v H) p = ∑ j ∈ B, C (v j) * direction (H j) p := by
  unfold direction
  simp only [mixedH_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun l _ => by ring

private lemma quadForm_mixedH (B : Finset (Fin n)) (v : Fin n → ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    quadForm (mixedH B v H) = ∑ j ∈ B, C (v j) * quadForm (H j) := by
  unfold quadForm
  simp only [mixedH_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma freeze_poissonStep {S : Finset (Fin n)} (v : Fin n → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : Supported S M) {j : Fin n} (hj : j ∉ S)
    (p : MvPolynomial (Fin n) ℝ) :
    freeze S v (poissonStep M j p) = C (v j) * direction M (freeze S v p) := by
  rw [poissonStep_apply, direction, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, freeze_X, ite_eq_right hj, freeze_row v hM]
  by_cases hi : i ∈ S
  · rw [freeze_pderiv v hi]
    ring
  · simp [hM i _ (Or.inl hi)]

/-- After an arbitrary specialization of the complement momenta the full Poisson
sequence has the closed form `2^k zᵀ H(v)^(k+1) z`. -/
theorem freeze_momentumSymbols (t : Fin n) (S B : Finset (Fin n)) (v : Fin n → ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (hB : ∀ j ∈ B, j ∉ S)
    (hsym : ∀ j ∈ B, (H j).IsSymm)
    (hsupp : ∀ j ∈ B, Supported S (H j)) (k : ℕ) :
    freeze S v (momentumSymbols B H k) =
      C (2 ^ k : ℝ) * quadForm (mixedH B v H ^ (k + 1)) := by
  induction k with
  | zero =>
    simp only [momentumSymbols, map_sum, map_mul, freeze_X, pow_zero, Nat.zero_add, map_one,
      one_mul, pow_one]
    rw [quadForm_mixedH]
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (hB j hj), freeze_quadForm v (hsupp j hj)]
  | succ k ih =>
    rw [momentumSymbols, map_sum]
    calc
      _ = ∑ j ∈ B, C (v j) * direction (H j) (freeze S v (momentumSymbols B H k)) :=
        Finset.sum_congr rfl fun j hj => freeze_poissonStep v (hsupp j hj) (hB j hj) _
      _ = _ := by
        rw [← direction_mixedH, ih, direction_quadForm t (mixedH_symm v hsym)
          (isSymm_pow (mixedH_symm v hsym) (k + 1)), ← pow_succ', pow_succ' (2 : ℝ), map_mul]
        ring

def joinMomentum (S : Finset (Fin n)) (z v : Fin n → ℝ) :
    Fin n → ℝ := fun i => if i ∈ S then z i else v i

private lemma eval_freeze (S : Finset (Fin n)) (z v : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    eval z (freeze S v p) = eval (joinMomentum S z v) p := by
  change aeval z (aeval _ p) = aeval _ p
  rw [comp_aeval_apply]
  congr 1
  ext i
  by_cases hi : i ∈ S <;> simp [joinMomentum, hi]

/-- The closed formula evaluated at arbitrary positions, support momenta and
complement momenta. All three vectors are unrestricted. -/
theorem eval_outsideSymbols (t : Fin n) (S B : Finset (Fin n)) (c : Fin n → ℝ)
    (b : Fin n → Fin n → ℝ) (H : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ j ∈ B, j ∉ S) (hsym : ∀ j ∈ B, (H j).IsSymm)
    (hsupp : ∀ j ∈ B, Supported S (H j)) (x z v : Fin n → ℝ) (k : ℕ) :
    eval (Sum.elim x (joinMomentum S z v)) (outsideSymbols (outsideW1 B c b H) k) =
      2 ^ k * (z ⬝ᵥ ((mixedH B v H ^ (k + 1)) *ᵥ z)) := by
  rw [outsideSymbols_eq_lift B c b H hsym, liftXi, eval_rename]
  change eval (joinMomentum S z v) _ = _
  rw [← eval_freeze, freeze_momentumSymbols t S B v H hB hsym hsupp k]
  simp only [eval_mul, eval_C, quadForm, map_sum, eval_X, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  congr 1
  funext i
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The Hessian matrix with entries linear in the outside momentum variables. -/
noncomputable def momentumH (B : Finset (Fin n))
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
  Matrix.of fun i l => ∑ j ∈ B, X j * C (H j i l)

/-- The closed form as a phase-space polynomial, before any specialization. -/
theorem outsideSymbols_closed_form (t : Fin n) (S B : Finset (Fin n)) (c : Fin n → ℝ)
    (b : Fin n → Fin n → ℝ) (H : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ j ∈ B, j ∉ S) (hsym : ∀ j ∈ B, (H j).IsSymm)
    (hsupp : ∀ j ∈ B, Supported S (H j)) (k : ℕ) :
    outsideSymbols (outsideW1 B c b H) k =
      liftXi (C (2 ^ k : ℝ) * ((fun i : Fin n => X i) ⬝ᵥ
        ((momentumH B H ^ (k + 1)) *ᵥ fun i => X i))) := by
  rw [outsideSymbols_eq_lift B c b H hsym]
  congr 1
  refine MvPolynomial.funext fun v => ?_
  have hjoin : joinMomentum S v v = v := by funext i; simp [joinMomentum]
  have he := eval_outsideSymbols t S B c b H hB hsym hsupp 0 v v k
  rw [hjoin, outsideSymbols_eq_lift B c b H hsym, liftXi, eval_rename] at he
  change eval v (momentumSymbols B H k) = _ at he
  rw [he]
  have hM : (momentumH B H).map (eval v) = mixedH B v H := by
    ext i l
    simp [momentumH, mixedH_apply]
  have hpow := (Matrix.map_pow (momentumH B H) (eval v) (k + 1)).trans
    (congrArg (fun M => M ^ (k + 1)) hM)
  have hentry (i l : Fin n) : eval v ((momentumH B H ^ (k + 1)) i l) =
      (mixedH B v H ^ (k + 1)) i l :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i l) hpow
  simp only [eval_mul, eval_C, dotProduct, Matrix.mulVec, map_sum, eval_X, hentry]

/-- A single pair of support and complement momenta witnesses nonvanishing
at every stage, with the eigenvalue evaluation from §4. -/
theorem exists_eigenline_evaluation (S B : Finset (Fin n)) (c : Fin n → ℝ)
    (b : Fin n → Fin n → ℝ) (H : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ j ∈ B, j ∉ S) (hsym : ∀ j ∈ B, (H j).IsSymm)
    (hsupp : ∀ j ∈ B, Supported S (H j)) {j : Fin n} (hj : j ∈ B) (hH : H j ≠ 0) :
    ∃ (z : Fin n → ℝ) (ρ : ℝ), ∀ (x : Fin n → ℝ) (k : ℕ),
      eval (Sum.elim x (joinMomentum S z (Pi.single j 1)))
        (outsideSymbols (outsideW1 B c b H) k) =
        2 ^ k * ρ ^ (k + 1) * (∑ i, z i ^ 2) ∧
      2 ^ k * ρ ^ (k + 1) * (∑ i, z i ^ 2) ≠ 0 := by
  obtain ⟨i, l, hil⟩ : ∃ i l, H j i l ≠ 0 := by
    by_contra! h
    exact hH (Matrix.ext fun i l => h i l)
  obtain ⟨z, ρ, hρ, hz, hzl⟩ := SymbolEigenline.exists_eigenvector_apply_ne_zero (hsym j hj) hil
  have hv : mixedH B (Pi.single j 1) H = H j := by
    ext i l
    rw [mixedH_apply, Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro a _ ha
      simp [ha]
  have hp (m : ℕ) : H j ^ m *ᵥ z = ρ ^ m • z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hz, smul_smul, pow_succ]
  have hnorm : 0 < ∑ i, z i ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg (z i))
      ⟨l, Finset.mem_univ l, sq_pos_of_ne_zero hzl⟩
  refine ⟨z, ρ, fun x k => ⟨?_, ?_⟩⟩
  · rw [eval_outsideSymbols j S B c b H hB hsym hsupp, hv, hp, dotProduct_smul,
      smul_eq_mul, mul_assoc]
    congr 2
    simp only [dotProduct, pow_two]
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hρ)) hnorm.ne'

/-- A nonzero supported column gives a nonzero polynomial at each stage. -/
theorem outsideSymbols_ne_zero (S B : Finset (Fin n)) (c : Fin n → ℝ)
    (b : Fin n → Fin n → ℝ) (H : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ j ∈ B, j ∉ S) (hsym : ∀ j ∈ B, (H j).IsSymm)
    (hsupp : ∀ j ∈ B, Supported S (H j)) {j : Fin n} (hj : j ∈ B) (hH : H j ≠ 0) (k : ℕ) :
    outsideSymbols (outsideW1 B c b H) k ≠ 0 := by
  obtain ⟨z, ρ, he⟩ := exists_eigenline_evaluation S B c b H hB hsym hsupp hj hH
  intro h
  have ⟨heq, hne⟩ := he 0 k
  rw [h, map_zero] at heq
  exact hne heq.symm

/-- Once a stage vanishes, all outside contractions vanish. Combined with the
inside result, the coefficient comparison gives partial constancy. -/
theorem outside_quad_zero_of_symbol_zero (S : Finset (Fin n)) (c : Fin n → ℝ)
    (b : Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ)
    (hsupp : ∀ j ∉ S, Supported S (LastContraction.hessF S T j)) {k : ℕ}
    (hz : outsideSymbols (outsideW1 Sᶜ c b (LastContraction.hessF S T)) k = 0) :
    ∀ j ∉ S, contractionQuad S T j = 0 := by
  intro j hj
  rw [← LastContraction.hessF_eq_zero_iff_contractionQuad]
  by_contra h
  exact outsideSymbols_ne_zero S Sᶜ c b (LastContraction.hessF S T)
    (fun _ ha => Finset.mem_compl.mp ha)
    (fun a _ => LastContraction.hessF_isSymm S T a)
    (fun a ha => hsupp a (Finset.mem_compl.mp ha)) (Finset.mem_compl.mpr hj) h k hz

/-- Combine the support and complement contractions at the point where the
operator argument would supply a vanishing symbol. -/
theorem partial_constancy_of_symbol_zero (S : Finset (Fin n)) (c : Fin n → Fin n → ℝ)
    (f0 : Fin n → ℝ)
    (b : Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ)
    (hskew : ∀ i j k, T i j k = -T j i k)
    (hcyclic : ∀ i j k, T i j k + T j k i + T k i j = 0)
    (hinside : ∀ j ∈ S, contractionQuad S T j = 0)
    (hsupp : ∀ j ∉ S, Supported S (LastContraction.hessF S T j)) {k : ℕ}
    (hz : outsideSymbols (outsideW1 Sᶜ f0 b (LastContraction.hessF S T)) k = 0) :
    (∀ s ∈ S, ∀ j, affineEntry (c s j) (T s j) = C (c s j)) ∧
    (∀ s ∈ S, ∀ i j, pderiv s (affineEntry (c i j) (T i j)) = 0) := by
  apply partial_constancy S T c hskew hcyclic
  intro j
  by_cases hj : j ∈ S
  · exact hinside j hj
  · exact outside_quad_zero_of_symbol_zero S _ b T hsupp hz j hj

end MitterLean.OutsideColumns
