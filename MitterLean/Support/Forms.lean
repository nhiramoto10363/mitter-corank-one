module

public import MitterLean.System

@[expose] public section

/-!
# The curvature blocks after partial constancy

Record the constant rows meeting the support, the affine visible
complement and the affine last column. When the slopes on the complement
vanish these block descriptions imply constancy of the entire matrix.
-/

open scoped BigOperators

namespace MitterLean.CorankOnePolynomial

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra

variable {n : ℕ}

/-- The first `k` coordinates meet only constant curvature entries. -/
def supportedCurvatureConstant (s : OperatorSystem n) (k : ℕ) : Prop :=
  ∀ i j : Fin n, i.val < k ∨ j.val < k → ∃ c : ℝ, ω s.drift i j = C c

/-- Embed the visible coordinates outside the quadratic support. -/
def visibleComplementIndex (n k : ℕ) (i : Fin (n - 1 - k)) : Fin n :=
  ⟨k + i.val, by have := i.isLt; omega⟩

/-- The visible complement is an affine two-form with closed linear part. -/
def visibleComplementForm (s : OperatorSystem n) (k : ℕ) : Prop :=
  let e := visibleComplementIndex n k
  (∀ i j, ∃ (c : ℝ) (A : Fin (n - 1 - k) → ℝ),
    ω s.drift (e i) (e j) = C c + ∑ l, C (A l) * X (e l)) ∧
  ∀ i j l,
    pderiv (e l) (ω s.drift (e i) (e j)) +
      pderiv (e i) (ω s.drift (e j) (e l)) +
      pderiv (e j) (ω s.drift (e l) (e i)) = 0

/-- The visible-complement entries of the tail column have linear part `Gu + dy`. -/
def tailComplementForm (s : OperatorSystem n) (k : ℕ)
    (G : Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ) (d : Fin (n - 1 - k) → ℝ) : Prop :=
  ∃ hn : 0 < n,
    let e := visibleComplementIndex n k
    let y : Fin n := ⟨n - 1, by omega⟩
    ∀ i, ∃ c : ℝ, ω s.drift (e i) y = C c + (∑ l, C (G i l) * X (e l)) + C (d i) * X y

private theorem omegaConstant_of_ordered {s : OperatorSystem n}
    (h : ∀ i j : Fin n, i < j → ∃ c : ℝ, ω s.drift i j = C c) : s.OmegaConstant := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h i j hij
  · exact ⟨0, by simp [ω]⟩
  · obtain ⟨c, hc⟩ := h j i hji
    exact ⟨-c, by rw [ω_antisymm s.drift i j, hc, map_neg]⟩

/-- Vanishing of the visible linear part, together with zero tail slopes, gives constant
curvature. The visible hypothesis is the zero-slope specialization of the affine display. -/
theorem omegaConstant_of_zero_complement_slopes {s : OperatorSystem n} {k : ℕ}
    (hs : supportedCurvatureConstant s k) (ht : tailComplementForm s k 0 0)
    (hv : ∀ i j : Fin (n - 1 - k), ∃ c : ℝ,
      ω s.drift (visibleComplementIndex n k i) (visibleComplementIndex n k j) = C c) :
    s.OmegaConstant := by
  obtain ⟨hn, ht⟩ := ht
  apply omegaConstant_of_ordered
  intro i j hij
  change i.val < j.val at hij
  by_cases hi : i.val < k
  · exact hs i j (Or.inl hi)
  · have hj := j.isLt
    let a : Fin (n - 1 - k) := ⟨i.val - k, by omega⟩
    have ha : visibleComplementIndex n k a = i := Fin.ext (by
      change k + (i.val - k) = i.val
      omega)
    by_cases hvisible : j.val < n - 1
    · let b : Fin (n - 1 - k) := ⟨j.val - k, by omega⟩
      have hb : visibleComplementIndex n k b = j := Fin.ext (by
        change k + (j.val - k) = j.val
        omega)
      simpa only [ha, hb] using hv a b
    · have hy : (⟨n - 1, by omega⟩ : Fin n) = j := Fin.ext (by
        change n - 1 = j.val
        omega)
      obtain ⟨c, hc⟩ := ht a
      exact ⟨c, by simpa [ha, hy] using hc⟩

end MitterLean.CorankOnePolynomial
