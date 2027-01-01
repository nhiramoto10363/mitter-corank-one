module

public import MitterLean.Operators.PolyWeyl
public import MitterLean.Support.SlopeIdentities
public import MitterLean.Normalization.QuadraticSupport

@[expose] public section

/-!
# Compatibility for the complementary visible block

The second derivatives of the residual multiplier vanish on the
complement. The fourth derivatives of the potential cancel in the
combination used in Section 4 of the notes.
-/

namespace MitterLean.ComplementBrackets

open MvPolynomial PolyWeyl.WeylAlgebra
open scoped BigOperators

noncomputable section

section Operator

variable {σ R : Type*} [Fintype σ] [Field R] [CharZero R]

/-- The zeroth-order part `M_{ij}` of `[D_i, [L₀, D_j]]`. -/
def multiplier (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (i j : σ) :
    MvPolynomial σ R :=
  (∑ a, ω f j a * ω f a i) + (2⁻¹ : R) • (∑ a, pderiv i (pderiv a (ω f j a))) +
    (2⁻¹ : R) • pderiv i (pderiv j η)

omit [Fintype σ] [CharZero R] in
private theorem M_two_mul (g : MvPolynomial σ R) : M (2 * g) = (2 : R) • M g := by
  rw [← M_smul]
  congr 1
  rw [Algebra.smul_def, map_ofNat]

omit [Fintype σ] [CharZero R] in
/-- `[D_a², D_j] = 2 ω_{ja} D_a + ∂_a ω_{ja}`. -/
theorem lie_D_sq_D (f : σ → MvPolynomial σ R) (a j : σ) :
    ⁅D f a ^ 2, D f j⁆ = (2 : R) • (M (ω f j a) * D f a) + M (pderiv a (ω f j a)) := by
  have h := lemma_2_13_5 f a j 1
  simp only [M_one, one_mul, mul_one, Derivation.map_one_eq_zero, mul_zero, M_zero, zero_mul,
    zero_add, add_zero, map_zero] at h
  rw [h, M_two_mul, smul_mul_assoc]

/-- `[L₀, D_j] = ∑_a ω_{ja} D_a + ½ ∑_a ∂_a ω_{ja} + ½ ∂_j η`. -/
theorem lie_L₀_D (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (j : σ) :
    ⁅L₀ f η, D f j⁆ =
      (∑ a, M (ω f j a) * D f a) + (2⁻¹ : R) • M (∑ a, pderiv a (ω f j a)) +
        (2⁻¹ : R) • M (pderiv j η) := by
  have hη : ⁅M η, D f j⁆ = -M (pderiv j η) := by
    rw [← lie_skew, lie_D_M]
  have hinv : (2⁻¹ : R) * (2 : R) = 1 := inv_mul_cancel₀ (by norm_num)
  unfold L₀
  rw [smul_lie, sub_lie, sum_lie, hη]
  simp_rw [lie_D_sq_D]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, sub_neg_eq_add, smul_add, smul_add,
    smul_smul, hinv, one_smul, M_sum]

omit [Fintype σ] [CharZero R] in
private theorem lie_mul_right (A B C : PolyWeyl.WeylAlgebra σ R) :
    ⁅A, B * C⁆ = ⁅A, B⁆ * C + B * ⁅A, C⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

/-- `[D_i, [L₀, D_j]] = ∑_a (∂_i ω_{ja}) D_a + M_{ij}`. -/
theorem lie_D_lie_L₀_D (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (i j : σ) :
    ⁅D f i, ⁅L₀ f η, D f j⁆⁆ =
      (∑ a, M (pderiv i (ω f j a)) * D f a) + M (multiplier f η i j) := by
  rw [lie_L₀_D, lie_add, lie_add, lie_sum, lie_smul, lie_smul, lie_D_M, lie_D_M]
  simp_rw [lie_mul_right, lie_D_M, lie_D_D]
  rw [Finset.sum_add_distrib]
  unfold multiplier
  simp only [M_add, M_smul, M_sum, M_mul, map_sum]
  abel

end Operator

section Compatibility

variable {σ : Type*} [Fintype σ] {m : ℕ}

/-- The slope tensor of the complement block, indexed by `Fin m`. -/
def slopes (e : Fin m → σ) (S : σ → σ → Fin m → ℝ) : Fin m → Fin m → Fin m → ℝ :=
  fun a b l => S (e a) (e b) l

private theorem sum_eq_sum_range {β : Type*} [AddCommMonoid β] [DecidableEq σ]
    (e : Fin m → σ) (he : Function.Injective e) (F : σ → β) (hF : ∀ a, a ∉ Set.range e → F a = 0) :
    ∑ a, F a = ∑ l, F (e l) := by
  rw [← Finset.sum_image (f := F) (g := e) (s := Finset.univ) (fun x _ y _ h => he h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  apply hF
  rintro ⟨l, rfl⟩
  exact ha (Finset.mem_image_of_mem e (Finset.mem_univ l))

variable (f : σ → MvPolynomial σ ℝ) (η : MvPolynomial σ ℝ) (e : Fin m → σ)
  (S : σ → σ → Fin m → ℝ)

/-- The first-order part in the complement directions is a constant linear combination
of the complement operators. -/
theorem lie_D_lie_L₀_D_complement [DecidableEq σ] (he : Function.Injective e)
    (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (hout : ∀ a b l, (a ∉ Set.range e ∨ b ∉ Set.range e) → S a b l = 0)
    (i j : Fin m) :
    ⁅D f (e i), ⁅L₀ f η, D f (e j)⁆⁆ =
      (∑ l, slopes e S j l i • D f (e l)) + M (multiplier f η (e i) (e j)) := by
  rw [lie_D_lie_L₀_D]
  congr 1
  simp_rw [hS, M_C]
  rw [sum_eq_sum_range e he]
  · apply Finset.sum_congr rfl
    intro l _
    rw [Algebra.smul_def]
    rfl
  · intro a ha
    rw [hout _ _ _ (Or.inr ha), map_zero, zero_mul]

/-- Subtracting the first-order part of the double bracket yields a multiplier in `E`. -/
theorem multiplier_mem [DecidableEq σ] (he : Function.Injective e)
    (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (hout : ∀ a b l, (a ∉ Set.range e ∨ b ∉ Set.range e) → S a b l = 0)
    {E : LieSubalgebra ℝ (PolyWeyl.WeylAlgebra σ ℝ)}
    (hL : L₀ f η ∈ E) (hD : ∀ l, D f (e l) ∈ E) (i j : Fin m) :
    M (multiplier f η (e i) (e j)) ∈ E := by
  have hsum : (∑ l, slopes e S j l i • D f (e l)) ∈ E :=
    E.sum_mem (fun l _ => E.smul_mem _ (hD l))
  have hbr : ⁅D f (e i), ⁅L₀ f η, D f (e j)⁆⁆ ∈ E := E.lie_mem (hD i) (E.lie_mem hL (hD j))
  rw [lie_D_lie_L₀_D_complement f η e S he hS hout] at hbr
  exact (E.add_mem_iff_right hsum).mp hbr

omit [Fintype σ] in
/-- The slopes are skew in the first two indices, as `ω` is. -/
theorem slope_skew (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l)) (a b : σ) (l : Fin m) :
    S a b l = -S b a l := by
  have h := congrArg (pderiv (e l)) (ω_antisymm f a b)
  rw [map_neg, hS, hS, ← map_neg] at h
  exact C_injective _ _ h

omit [Fintype σ] in
private theorem second_mul (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (a b c d : σ) (p q : Fin m) :
    pderiv (e p) (pderiv (e q) (ω f a b * ω f c d)) =
      C (S a b q * S c d p + S a b p * S c d q) := by
  rw [pderiv_mul, hS, hS, map_add, pderiv_mul, pderiv_mul, hS, hS, pderiv_C, pderiv_C]
  simp only [map_add, map_mul]
  ring

private theorem second_quad [DecidableEq σ] (he : Function.Injective e)
    (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (hout : ∀ a b l, (a ∉ Set.range e ∨ b ∉ Set.range e) → S a b l = 0)
    (i j p q : Fin m) :
    pderiv (e p) (pderiv (e q) (∑ a, ω f (e j) a * ω f a (e i))) =
      C (-∑ l, (slopes e S j l q * slopes e S i l p + slopes e S j l p * slopes e S i l q)) := by
  simp only [map_sum, second_mul f e S hS]
  rw [← map_sum, ← Finset.sum_neg_distrib]
  congr 1
  rw [sum_eq_sum_range e he]
  · apply Finset.sum_congr rfl
    intro l _
    unfold slopes
    rw [slope_skew f e S hS (e l) (e i) p, slope_skew f e S hS (e l) (e i) q]
    ring
  · intro a ha
    simp [hout (e j) a _ (Or.inr ha)]

private theorem second_divergence (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (b : σ) (i : Fin m) :
    (∑ a, pderiv (e i) (pderiv a (ω f b a))) = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  rw [pderiv_comm, hS, pderiv_C]

/-- The compatibility expression of the multipliers `M_{ij}` in the complement directions
is the constant `SlopeIdentities.compatibility` of the slope tensor. -/
theorem compatibility_multiplier [DecidableEq σ] (he : Function.Injective e)
    (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (hout : ∀ a b l, (a ∉ Set.range e ∨ b ∉ Set.range e) → S a b l = 0)
    (i j : Fin m) :
    pderiv (e j) (pderiv (e j) (multiplier f η (e i) (e i))) +
        pderiv (e i) (pderiv (e i) (multiplier f η (e j) (e j))) -
        2 * pderiv (e i) (pderiv (e j) (multiplier f η (e i) (e j))) =
      C (SlopeIdentities.compatibility (slopes e S) i j) := by
  have hη1 : pderiv (e j) (pderiv (e j) (pderiv (e i) (pderiv (e i) η))) =
      pderiv (e i) (pderiv (e j) (pderiv (e i) (pderiv (e j) η))) := by
    rw [pderiv_comm (e j) (e i) (pderiv (e i) η), pderiv_comm (e j) (e i),
      pderiv_comm (e j) (e i) η]
  have hη2 : pderiv (e i) (pderiv (e i) (pderiv (e j) (pderiv (e j) η))) =
      pderiv (e i) (pderiv (e j) (pderiv (e i) (pderiv (e j) η))) := by
    rw [pderiv_comm (e i) (e j) (pderiv (e j) η)]
  have hM (x y p q : Fin m) :
      pderiv (e p) (pderiv (e q) (multiplier f η (e x) (e y))) =
        C (-∑ l, (slopes e S y l q * slopes e S x l p + slopes e S y l p * slopes e S x l q)) +
          (2⁻¹ : ℝ) • pderiv (e p) (pderiv (e q) (pderiv (e x) (pderiv (e y) η))) := by
    unfold multiplier
    rw [second_divergence f e S hS, smul_zero, add_zero, map_add, map_add,
      second_quad f e S he hS hout, Derivation.map_smul, Derivation.map_smul]
  have key : (-∑ l, (slopes e S i l j * slopes e S i l j + slopes e S i l j * slopes e S i l j)) +
      (-∑ l, (slopes e S j l i * slopes e S j l i + slopes e S j l i * slopes e S j l i)) -
      2 * (-∑ l, (slopes e S j l j * slopes e S i l i + slopes e S j l i * slopes e S i l j)) =
      -2 * ∑ l, (slopes e S i l j ^ 2 + slopes e S j l i ^ 2 -
        slopes e S i l i * slopes e S j l j - slopes e S i l j * slopes e S j l i) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hM, hM, hM, hη1, hη2]
  unfold SlopeIdentities.compatibility
  rw [← key]
  simp only [map_add, map_sub, map_mul, map_neg, smul_eq_C_mul, map_ofNat]
  ring

/-- If the multipliers `M_{ij}` have no second derivatives in the complement directions
(the support restriction of multipliers), every compatibility coefficient vanishes. -/
theorem compatibility_eq_zero [DecidableEq σ] (he : Function.Injective e)
    (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (hout : ∀ a b l, (a ∉ Set.range e ∨ b ∉ Set.range e) → S a b l = 0)
    (hsupport : ∀ i j p q : Fin m,
      pderiv (e p) (pderiv (e q) (multiplier f η (e i) (e j))) = 0)
    (i j : Fin m) :
    SlopeIdentities.compatibility (slopes e S) i j = 0 := by
  have h := compatibility_multiplier f η e S he hS hout i j
  rw [hsupport, hsupport, hsupport, mul_zero, add_zero, sub_zero] at h
  exact (C_injective _ _ (h.symm.trans (map_zero C).symm))

/-- Branch A: with the aligned basis supplied as in `SlopeIdentities.slopes_eq_zero`,
the slope tensor of the complement block vanishes. -/
theorem slopes_eq_zero [DecidableEq σ] (he : Function.Injective e)
    (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (hout : ∀ a b l, (a ∉ Set.range e ∨ b ∉ Set.range e) → S a b l = 0)
    (hsupport : ∀ i j p q : Fin m,
      pderiv (e p) (pderiv (e q) (multiplier f η (e i) (e j))) = 0)
    (halign : (∃ l, SlopeIdentities.contraction (slopes e S) l ≠ 0) →
      ∃ (U : Fin m → Fin m → Fin m → ℝ) (i : Fin m),
        (∀ a b k, U a b k = -U b a k) ∧
        (∀ j, SlopeIdentities.compatibility U i j = 0) ∧
        (∀ l, l ≠ i → SlopeIdentities.contraction U l = 0) ∧ SlopeIdentities.contraction U i ≠ 0) :
    ∀ i l j, slopes e S i l j = 0 :=
  (SlopeIdentities.slopes_eq_zero (compatibility_eq_zero f η e S he hS hout hsupport) halign).2

/-- Branch A: the maximal quadratic rank supplies the support condition for the slopes. -/
theorem slopes_eq_zero_of_max_rank [DecidableEq σ] (he : Function.Injective e)
    (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (hout : ∀ a b l, (a ∉ Set.range e ∨ b ∉ Set.range e) → S a b l = 0)
    {E : LieSubalgebra ℝ (PolyWeyl.WeylAlgebra σ ℝ)} {A : Finset σ}
    (hL : L₀ f η ∈ E) (hD : ∀ l, D f (e l) ∈ E)
    (h₀ : M (QuadraticSupport.canonical A) ∈ E) (heA : ∀ l, e l ∉ A)
    (hdegree : ∀ p : MvPolynomial σ ℝ, M p ∈ E → p.totalDegree ≤ 2)
    (hmax : ∀ p : MvPolynomial σ ℝ, M p ∈ E → (QuadraticSupport.quadraticMatrix p).rank ≤ A.card)
    (halign : (∃ l, SlopeIdentities.contraction (slopes e S) l ≠ 0) →
      ∃ (U : Fin m → Fin m → Fin m → ℝ) (i : Fin m),
        (∀ a b k, U a b k = -U b a k) ∧
        (∀ j, SlopeIdentities.compatibility U i j = 0) ∧
        (∀ l, l ≠ i → SlopeIdentities.contraction U l = 0) ∧ SlopeIdentities.contraction U i ≠ 0) :
    ∀ i l j, slopes e S i l j = 0 := by
  apply slopes_eq_zero f η e S he hS hout _ halign
  intro i j p q
  exact QuadraticSupport.second_pderiv_eq_zero h₀ hdegree hmax
    (multiplier_mem f η e S he hS hout hL hD i j) (e p) (e q) (Or.inl (heA p))

/-- Non-vacuity: for the drift `f = (0, x₀ x₁)` on `ℝ²` (so `ω₀₁ = x₁`) the hypotheses on the
slopes hold with a nonzero tensor, and the compatibility coefficient is `-2`. -/
example : ∃ (f : Fin 2 → MvPolynomial (Fin 2) ℝ) (S : Fin 2 → Fin 2 → Fin 2 → ℝ),
    (∀ a b l, pderiv ((id : Fin 2 → Fin 2) l) (ω f a b) = C (S a b l)) ∧
    (∀ a b l, (a ∉ Set.range (id : Fin 2 → Fin 2) ∨ b ∉ Set.range (id : Fin 2 → Fin 2)) →
      S a b l = 0) ∧
    SlopeIdentities.compatibility (slopes id S) 0 1 = -2 := by
  refine ⟨![0, X 0 * X 1],
    fun a b l => if a = 0 ∧ b = 1 ∧ l = 1 then 1 else if a = 1 ∧ b = 0 ∧ l = 1 then -1 else 0,
    ?_, ?_, ?_⟩
  · intro a b l
    fin_cases a <;> fin_cases b <;> fin_cases l <;>
      simp [ω, pderiv_X]
  · intro a b l h
    simp at h
  · simp [SlopeIdentities.compatibility, slopes]

end Compatibility

end

end MitterLean.ComplementBrackets
