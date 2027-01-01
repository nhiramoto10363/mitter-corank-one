module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite sums for the slope identity on the visible complement. -/

namespace MitterLean.SlopeIdentities

open scoped BigOperators
noncomputable section

variable {m : ℕ}

/-- Contraction over the first and third complement indices. -/
def contraction (T : Fin m → Fin m → Fin m → ℝ) (l : Fin m) : ℝ :=
  ∑ j, T j l j

/-- The coefficient formula for the directional Hessian compatibility expression. -/
def compatibility (T : Fin m → Fin m → Fin m → ℝ) (i j : Fin m) : ℝ :=
  -2 * ∑ l, (T i l j ^ 2 + T j l i ^ 2 - T i l i * T j l j - T i l j * T j l i)

private def squares (T : Fin m → Fin m → Fin m → ℝ) (i j l : Fin m) : ℝ :=
  T i l j ^ 2 + T j l i ^ 2 + (T i l j - T j l i) ^ 2

theorem sum_compatibility (T : Fin m → Fin m → Fin m → ℝ) (i : Fin m) :
    ∑ j, compatibility T i j =
      -(∑ j, ∑ l, (T i l j ^ 2 + T j l i ^ 2 + (T i l j - T j l i) ^ 2)) +
        2 * ∑ l, T i l i * contraction T l := by
  change ∑ j, compatibility T i j =
    -(∑ j, ∑ l, squares T i j l) + 2 * ∑ l, T i l i * contraction T l
  calc
    ∑ j, compatibility T i j =
        ∑ j, ∑ l, (-squares T i j l + 2 * (T i l i * T j l j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [compatibility, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      unfold squares
      ring
    _ = -(∑ j, ∑ l, squares T i j l) + 2 * ∑ l, T i l i * contraction T l := by
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, contraction]

private theorem row_eq_zero {T : Fin m → Fin m → Fin m → ℝ} {i : Fin m}
    (hQ : ∀ j, compatibility T i j = 0)
    (hcorrection : ∑ l, T i l i * contraction T l = 0) :
    ∀ l j, T i l j = 0 := by
  have hsum := sum_compatibility T i
  change ∑ j, compatibility T i j =
    -(∑ j, ∑ l, squares T i j l) + 2 * ∑ l, T i l i * contraction T l at hsum
  simp [hQ, hcorrection] at hsum
  have hnonneg (j l : Fin m) : 0 ≤ squares T i j l :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  intro l j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg (fun l _ => hnonneg k l))).mp hsum j (Finset.mem_univ j)
  have hjl := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => hnonneg j k)).mp hj l (Finset.mem_univ l)
  apply sq_eq_zero_iff.mp
  unfold squares at hjl
  linarith only [hjl, sq_nonneg (T i l j), sq_nonneg (T j l i),
    sq_nonneg (T i l j - T j l i)]

/-- In coordinates aligned with the contraction, one compatibility row kills it. -/
theorem contraction_eq_zero_of_aligned {T : Fin m → Fin m → Fin m → ℝ} {i : Fin m}
    (hskew : ∀ a b k, T a b k = -T b a k)
    (hQ : ∀ j, compatibility T i j = 0)
    (haligned : ∀ l, l ≠ i → contraction T l = 0) :
    contraction T i = 0 := by
  have hd : T i i i = 0 := by linarith [hskew i i i]
  have hc : ∑ l, T i l i * contraction T l = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l = i
    · simp [hl, hd]
    · simp [haligned l hl]
  have hrow := row_eq_zero hQ hc
  unfold contraction
  apply Finset.sum_eq_zero
  intro j _
  simp [hskew j i j, hrow j j]

theorem slopes_eq_zero_of_contraction_eq_zero {T : Fin m → Fin m → Fin m → ℝ}
    (hQ : ∀ i j, compatibility T i j = 0)
    (hb : ∀ l, contraction T l = 0) :
    ∀ i l j, T i l j = 0 :=
  fun i => row_eq_zero (hQ i) (by simp [hb])

/-- The orthogonal change of coordinates supplies the witness in `halign`
whenever the original contraction is nonzero. -/
theorem slopes_eq_zero {T : Fin m → Fin m → Fin m → ℝ}
    (hQ : ∀ i j, compatibility T i j = 0)
    (halign : (∃ l, contraction T l ≠ 0) →
      ∃ (U : Fin m → Fin m → Fin m → ℝ) (i : Fin m),
        (∀ a b k, U a b k = -U b a k) ∧
        (∀ j, compatibility U i j = 0) ∧
        (∀ l, l ≠ i → contraction U l = 0) ∧ contraction U i ≠ 0) :
    (∀ l, contraction T l = 0) ∧ ∀ i l j, T i l j = 0 := by
  have hb (l : Fin m) : contraction T l = 0 := by
    by_contra hne
    obtain ⟨U, i, hskew, hQU, haligned, hi⟩ := halign ⟨l, hne⟩
    exact hi (contraction_eq_zero_of_aligned hskew hQU haligned)
  exact ⟨hb, slopes_eq_zero_of_contraction_eq_zero hQ hb⟩

end

end MitterLean.SlopeIdentities
