module

public import MitterLean.Support.Forms
public import MitterLean.Curvature.Affine
public import MitterLean.Support.ComplementBrackets

@[expose] public section

/-! Isolating the differential operator in the last direction. -/

namespace MitterLean.PolyWeyl.WeylAlgebra

open MvPolynomial

noncomputable section

section TailOperator

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `P_i = ω_{iy} D_y + ½ (∂_y ω_{iy} + ∂_i η)`: what remains of `[L₀, D_i]` after the terms
with constant coefficients `ω_{ia}`, `a ≠ y`, are removed. -/
def tailOperator (f : σ → MvPolynomial σ ℝ) (η : MvPolynomial σ ℝ) (i y : σ) :
    WeylAlgebra σ ℝ :=
  M (ω f i y) * D f y + M ((2⁻¹ : ℝ) • (pderiv y (ω f i y) + pderiv i η))

/-- `P_i ∈ E` when the row `ω_{ia}`, `a ≠ y`, is constant. -/
theorem tailOperator_mem {f : σ → MvPolynomial σ ℝ} {η : MvPolynomial σ ℝ}
    {E : LieSubalgebra ℝ (WeylAlgebra σ ℝ)} (hL : L₀ f η ∈ E) {i y : σ}
    (hi : D f i ∈ E) (hD : ∀ a, a ≠ y → D f a ∈ E)
    (hrow : ∀ a, a ≠ y → ∃ c : ℝ, ω f i a = C c) : tailOperator f η i y ∈ E := by
  have hY := E.lie_mem hL hi
  rw [ComplementBrackets.lie_L₀_D] at hY
  have hsum : ∑ a ∈ Finset.univ.erase y, M (ω f i a) * D f a ∈ E := by
    change _ ∈ E.toSubmodule
    refine Submodule.sum_mem _ ?_
    intro a ha
    obtain ⟨c, hc⟩ := hrow a (Finset.ne_of_mem_erase ha)
    rw [hc, M_C, ← Algebra.smul_def]
    exact E.smul_mem c (hD a (Finset.ne_of_mem_erase ha))
  have hder : ∑ a, pderiv a (ω f i a) = pderiv y (ω f i y) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), Finset.sum_eq_zero, add_zero]
    intro a ha
    obtain ⟨c, hc⟩ := hrow a (Finset.ne_of_mem_erase ha)
    rw [hc, pderiv_C]
  have heq : tailOperator f η i y =
      ((∑ a, M (ω f i a) * D f a) + (2⁻¹ : ℝ) • M (∑ a, pderiv a (ω f i a)) +
        (2⁻¹ : ℝ) • M (pderiv i η)) - ∑ a ∈ Finset.univ.erase y, M (ω f i a) * D f a := by
    unfold tailOperator
    rw [hder, ← Finset.add_sum_erase _ (fun a => M (ω f i a) * D f a) (Finset.mem_univ y),
      smul_add, M_add, M_smul, M_smul]
    abel
  rw [heq]
  exact E.sub_mem hY hsum

end TailOperator

end

end MitterLean.PolyWeyl.WeylAlgebra

namespace MitterLean.CorankOnePolynomial

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra

noncomputable section

variable {n : ℕ}

namespace OperatorSystem

/-- `P_i ∈ E` for the estimation algebra of a normalized system: `i` visible, `y` the last
index, the visible part of the row `ω_{i·}` constant. -/
theorem tailOperator_mem {s : OperatorSystem n} (hs : s.Normalized) {i y : Fin n}
    (hi : i.val < n - 1) (hy : y.val = n - 1)
    (hrow : ∀ a : Fin n, a.val < n - 1 → ∃ c : ℝ, ω s.drift i a = C c) :
    tailOperator s.drift s.eta i y ∈ s.algebra := by
  have hvis : ∀ a : Fin n, a ≠ y → a.val < n - 1 := by
    intro a ha
    have h1 : a.val ≠ y.val := fun h => ha (Fin.ext h)
    have := a.isLt
    omega
  exact WeylAlgebra.tailOperator_mem s.generator_mem (D_mem hs hi)
    (fun a ha => D_mem hs (hvis a ha)) (fun a ha => hrow a (hvis a ha))

end OperatorSystem

/-- The rows of the visible complement are constant on the visible indices, given the
constancy of the support entries and of the visible complement block. -/
theorem row_constant {s : OperatorSystem n} {k : ℕ}
    (hsupp : supportedCurvatureConstant s k)
    (hvis : ∀ i j : Fin (n - 1 - k), ∃ c : ℝ,
      ω s.drift (visibleComplementIndex n k i) (visibleComplementIndex n k j) = C c)
    (i : Fin (n - 1 - k)) (a : Fin n) (ha : a.val < n - 1) :
    ∃ c : ℝ, ω s.drift (visibleComplementIndex n k i) a = C c := by
  by_cases hak : a.val < k
  · exact hsupp _ a (Or.inr hak)
  · let b : Fin (n - 1 - k) := ⟨a.val - k, by omega⟩
    have hb : visibleComplementIndex n k b = a := Fin.ext (by
      change k + (a.val - k) = a.val
      omega)
    rw [← hb]
    exact hvis i b

/-- Every `P_i` with `i` in the visible
complement lies in the estimation algebra. -/
theorem tailOperator_mem {s : OperatorSystem n} {k : ℕ} (hn : 0 < n)
    (hs : s.Normalized) (hsupp : supportedCurvatureConstant s k)
    (hvis : ∀ i j : Fin (n - 1 - k), ∃ c : ℝ,
      ω s.drift (visibleComplementIndex n k i) (visibleComplementIndex n k j) = C c)
    (i : Fin (n - 1 - k)) :
    tailOperator s.drift s.eta (visibleComplementIndex n k i) ⟨n - 1, by omega⟩ ∈
      s.algebra := by
  have hi : (visibleComplementIndex n k i).val < n - 1 := by
    change k + i.val < n - 1
    have := i.isLt
    omega
  exact OperatorSystem.tailOperator_mem hs hi rfl (row_constant hsupp hvis i)

/-- If the last column varies only in the last direction, the
linear part `A` of the visible complement block vanishes, i.e. that block is constant. -/
def VisibleConstantOfZeroMatrix (n : ℕ) : Prop :=
  ∀ (s : OperatorSystem n) (k : ℕ) (d : Fin (n - 1 - k) → ℝ),
    3 ≤ n → s.Eligible → s.Normalized → 1 ≤ k → k ≤ n - 2 → s.Canonical k 0 →
    s.quadraticRank = k → supportedCurvatureConstant s k → visibleComplementForm s k →
    tailComplementForm s k 0 d → d ≠ 0 →
    ∀ i j : Fin (n - 1 - k), ∃ c : ℝ,
      ω s.drift (visibleComplementIndex n k i) (visibleComplementIndex n k j) = C c

end

end MitterLean.CorankOnePolynomial
