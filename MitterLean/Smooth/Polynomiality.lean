module

public import MitterLean.Operators.PolynomialGauge

@[expose] public section

/-!
# Detecting polynomial functions by pure partial derivatives

The orders may differ by coordinate. The proof descends one derivative at
a time using a polynomial primitive of a closed one-form.
-/

namespace MitterLean.SmoothModel

open WeylSmooth CorankOnePolynomial
open MvPolynomial (pderiv C)

noncomputable section

abbrev Fn (n : ℕ) := Smooth (Fin n)
abbrev EndOp (n : ℕ) := Module.End ℝ (Fn n)

variable {n : ℕ} {u v : Fn n}

def IsPolynomial (u : Fn n) : Prop := ∃ p : Poly n, ev p = u

namespace IsPolynomial

theorem of_ev (p : Poly n) : IsPolynomial (ev p) := ⟨p, rfl⟩

theorem zero : IsPolynomial (0 : Fn n) := ⟨0, map_zero ev⟩

theorem one : IsPolynomial (1 : Fn n) := ⟨1, map_one ev⟩

theorem coord (i : Fin n) : IsPolynomial (X i) := ⟨MvPolynomial.X i, ev_X i⟩

theorem add (hu : IsPolynomial u) (hv : IsPolynomial v) : IsPolynomial (u + v) := by
  obtain ⟨p, rfl⟩ := hu
  obtain ⟨q, rfl⟩ := hv
  exact ⟨p + q, map_add _ _ _⟩

theorem sub (hu : IsPolynomial u) (hv : IsPolynomial v) : IsPolynomial (u - v) := by
  obtain ⟨p, rfl⟩ := hu
  obtain ⟨q, rfl⟩ := hv
  exact ⟨p - q, map_sub _ _ _⟩

theorem neg (hu : IsPolynomial u) : IsPolynomial (-u) := by
  simpa only [zero_sub] using (zero.sub hu)

theorem mul (hu : IsPolynomial u) (hv : IsPolynomial v) : IsPolynomial (u * v) := by
  obtain ⟨p, rfl⟩ := hu
  obtain ⟨q, rfl⟩ := hv
  exact ⟨p * q, map_mul _ _ _⟩

theorem smul (hu : IsPolynomial u) (r : ℝ) : IsPolynomial (r • u) := by
  obtain ⟨p, rfl⟩ := hu
  exact ⟨r • p, map_smul ev r p⟩

theorem sum {α : Type*} {s : Finset α} {f : α → Fn n}
    (h : ∀ i ∈ s, IsPolynomial (f i)) : IsPolynomial (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem partial_derivative (hu : IsPolynomial u) (i : Fin n) : IsPolynomial (pdDer i u) := by
  obtain ⟨p, rfl⟩ := hu
  exact ⟨pderiv i p, ev_pderiv i p⟩

end IsPolynomial

theorem fderiv_eq_sum (u : Fn n) (x a : Fin n → ℝ) :
    fderiv ℝ (u : (Fin n → ℝ) → ℝ) x a = ∑ i, a i * pdDer i u x := by
  have expand : a = ∑ i, a i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [expand]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

theorem constant_of_zero_partials (hu : ∀ i, pdDer i u = 0) :
    u = ev (C (u 0) : Poly n) := by
  apply Smooth.ext
  intro x
  rw [ev_apply, MvPolynomial.eval_C]
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) u.differentiableAt (fun z => ?_) x 0
  ext a
  simp [fderiv_eq_sum, hu]

theorem isPolynomial_of_partials (hu : ∀ i, IsPolynomial (pdDer i u)) :
    IsPolynomial u := by
  choose p hp using hu
  have hclosed (i j : Fin n) : pderiv i (p j) = pderiv j (p i) := by
    apply ev_injective
    rw [ev_pderiv, ev_pderiv, hp, hp, pdDer_comm]
  obtain ⟨q, hq⟩ := exists_polynomial_primitive p hclosed
  have hzero (i : Fin n) : pdDer i (u - ev q) = 0 := by
    rw [map_sub, ← ev_pderiv, hq, hp, sub_self]
  have h := sub_eq_iff_eq_add.mp (constant_of_zero_partials hzero)
  exact ⟨_, (map_add ev _ _).trans h.symm⟩

abbrev diff (i : Fin n) : Fn n → Fn n := pdDer i

theorem diff_iterate_comm (i j : Fin n) (u : Fn n) (k : ℕ) :
    (diff i)^[k] (pdDer j u) = pdDer j ((diff i)^[k] u) :=
  (show Function.Commute (diff i) (diff j) from pdDer_comm i j).iterate_left k u

/-- It suffices to know that one pure partial derivative in each coordinate
is polynomial. No directional polarization or common degree is required. -/
theorem isPolynomial_of_pure_partials
    (hu : ∀ i, ∃ k : ℕ, IsPolynomial ((diff i)^[k] u)) : IsPolynomial u := by
  classical
  choose b hb using hu
  suffices H : ∀ d : ℕ, ∀ (a : Fin n → ℕ) (g : Fn n), (∑ i, a i) ≤ d →
      (∀ i, IsPolynomial ((diff i)^[a i] g)) → IsPolynomial g from H _ b u le_rfl hb
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a g hd hg
    apply isPolynomial_of_partials
    intro j
    by_cases hj : a j = 0
    · exact IsPolynomial.partial_derivative (by simpa [hj] using hg j) j
    let a' := fun i => if i = j then a i - 1 else a i
    have hlt : (∑ i, a' i) < d := by
      refine lt_of_lt_of_le (Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩) hd
      · unfold a'
        split <;> omega
      · simp only [a', ite_true]
        omega
    apply ih _ hlt a' _ le_rfl
    intro i
    by_cases hi : i = j
    · subst i
      have ha : (a j - 1).succ = a j := by omega
      simpa only [a', ite_true, show pdDer j g = diff j g from rfl,
        ← Function.iterate_succ_apply, ha] using hg j
    · simp only [a', hi, ite_false, diff_iterate_comm]
      exact (hg i).partial_derivative j

end

end MitterLean.SmoothModel
