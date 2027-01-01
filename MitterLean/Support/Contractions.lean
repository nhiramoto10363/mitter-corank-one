module

public import MitterLean.Support.Symbols
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Contractions and curvature slopes for an arbitrary quadratic support. -/

namespace MitterLean.SupportContractions

open MvPolynomial
open scoped BigOperators
noncomputable section

theorem component_zero_of_sum_sq {n : ℕ} (S : Finset (Fin n)) (v : Fin n → ℝ)
    (h : ∑ i ∈ S, (v i)^2 = 0) {i : Fin n} (hi : i ∈ S) : v i = 0 := by
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp h i hi)

/-- Apply the support vector field to the antisymmetry identity, then evaluate. -/
theorem inner_contraction_zero {n : ℕ} {F : Type*} [CommRing F] [Algebra ℝ F]
    (S : Finset (Fin n)) (D : Derivation ℝ F F) (x q : Fin n → F)
    (hx : ∀ i ∈ S, D (x i) = q i) (hq : ∀ i ∈ S, D (q i) = 0)
    (antisymm : ∑ i ∈ S, x i * q i = 0) (atPoint : F →ₐ[ℝ] ℝ)
    {i : Fin n} (hi : i ∈ S) : atPoint (q i) = 0 := by
  have hD := congrArg D antisymm
  simp only [map_sum, map_zero, Derivation.leibniz, smul_eq_mul] at hD
  have hs : ∑ j ∈ S, (q j)^2 = 0 := by
    convert hD using 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [hx j hj, hq j hj, pow_two]
  have hs' := congrArg atPoint hs
  simp only [map_sum, map_pow, map_zero] at hs'
  exact component_zero_of_sum_sq S (fun j => atPoint (q j)) hs' hi

/-- Closedness recovers all slopes involving a support index from the contractions. -/
theorem slopes_touching_support {n : ℕ} (S : Finset (Fin n))
    (T : Fin n → Fin n → Fin n → ℝ)
    (skew : ∀ i j k, T i j k = -T j i k)
    (cyclic : ∀ i j k, T i j k + T j k i + T k i j = 0)
    (contract : ∀ j, SupportSymbols.contractionQuad S T j = 0) :
    ∀ i j k, i ∈ S ∨ j ∈ S ∨ k ∈ S → T i j k = 0 := by
  have cross (i j k) (hi : i ∈ S) (hk : k ∉ S) : T i j k = 0 := by
    rw [← SupportSymbols.coeff_contractionQuad_mem_not_mem S T j hi hk, contract]; simp
  have antisymm (i j k) (hi : i ∈ S) (hk : k ∈ S) : T i j k + T k j i = 0 := by
    have h := SupportSymbols.coeff_contractionQuad_mem_mem S T j hi hk
    rw [contract] at h
    simp at h
    by_cases e : i = k
    · subst k
      simp only [ite_true] at h
      linarith
    · simpa [e] using h.symm
  have first (i j k) (hi : i ∈ S) : T i j k = 0 := by
    by_cases hk : k ∈ S
    · by_cases hj : j ∈ S
      · have h1 : T j k i = T i j k := by
          linarith [skew j k i, antisymm i j k hi hk]
        have h2 : T k i j = T i j k := by
          linarith [skew k i j, antisymm i k j hi hj, skew j k i, h1]
        linarith [cyclic i j k]
      · linarith [cyclic i j k, cross k i j hk hj, skew j k i, antisymm i j k hi hk]
    · exact cross i j k hi hk
  intro i j k h
  rcases h with hi | hj | hk
  · exact first i j k hi
  · rw [skew, first j i k hj, neg_zero]
  · linarith [cyclic i j k, first k i j hk, skew j k i, first k j i hk]

end

end MitterLean.SupportContractions
