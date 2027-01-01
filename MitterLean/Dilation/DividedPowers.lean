module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Units
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Orders of vanishing along a hyperplane

The variable X acts by multiplication. We record the first term of an
operator on each divided power of X, keeping the error term as a left
multiple of the next divided power. No convergence or infinite series is
involved. This file works in an arbitrary real associative algebra.
-/

namespace MitterLean.DividedPowers

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {A : Type*} [Ring A] [Algebra ℝ A]

def J (X : A) : ℕ → A
  | 0 => 1
  | m + 1 => ((m : ℝ) + 1)⁻¹ • (J X m * X)

theorem J_succ (X : A) (m : ℕ) : J X (m+1) = ((m : ℝ) + 1)⁻¹ • (J X m * X) := rfl

@[simp] theorem J_zero (X : A) : J X 0 = 1 := rfl

@[simp] theorem J_one (X : A) : J X 1 = X := by simp [J]

theorem J_mul (X : A) (m : ℕ) : J X m * X = ((m : ℝ) + 1) • J X (m+1) := by
  rw [J_succ X m, smul_inv_smul₀ (by positivity)]

theorem mul_J (X : A) (m : ℕ) : X * J X m = J X m * X := by
  induction m with
  | zero => simp
  | succ m ih => rw [J_succ X m, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc]

omit [Algebra ℝ A] in
private theorem lie_product (V a b : A) : ⁅V, a*b⁆ = ⁅V, a⁆*b + a*⁅V, b⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
  abel

/-- First-order commutation with divided powers. -/
theorem lie_J {V X : A} (h : ⁅V, X⁆ * X = X * ⁅V, X⁆) (m : ℕ) :
    ⁅V, J X (m+1)⁆ = J X m * ⁅V, X⁆ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [J_succ X (m+1), lie_smul, lie_product, ih, mul_assoc, h, ← mul_assoc, J_mul,
      smul_mul_assoc, Nat.cast_succ, inv_smul_eq_iff₀ (by positivity)]
    module

/-- A second-order operator with unit second commutator in the X direction. -/
theorem lie_J_two {L X : A} (h : ⁅⁅L, X⁆, X⁆ = 1) (m : ℕ) :
    ⁅L, J X (m+2)⁆ = J X (m+1) * ⁅L, X⁆ + (2⁻¹ : ℝ) • J X m := by
  have hd : ⁅L, X⁆ * X = X * ⁅L, X⁆ + 1 := by
    rw [Ring.lie_def] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  induction m with
  | zero =>
    rw [J_succ X 1, lie_smul, lie_product, J_one, J_zero, hd]
    norm_num
    module
  | succ m ih =>
    rw [J_succ X (m+2), lie_smul, lie_product, ih, add_mul, smul_mul_assoc,
      mul_assoc, hd, mul_add, mul_one, ← mul_assoc, J_mul, smul_mul_assoc, J_mul]
    simp only [Nat.cast_succ]
    rw [inv_smul_eq_iff₀ (by positivity)]
    module

/-- The leading action at a drop of r in the order of vanishing. -/
def Leads (X : A) (r : ℕ) (P : A) (F : ℕ → A) : Prop :=
  ∀ m, ∃ R : A, P * J X (m+r) = J X m * F m + J X (m+1) * R

variable {X P Q : A} {r s : ℕ} {F G : ℕ → A}

theorem Leads.sub (hp : Leads X r P F) (hq : Leads X r Q G) :
    Leads X r (P-Q) (fun m => F m - G m) := by
  intro m
  obtain ⟨R, hR⟩ := hp m
  obtain ⟨S, hS⟩ := hq m
  exact ⟨R-S, by rw [sub_mul, hR, hS, mul_sub, mul_sub]; abel⟩

theorem Leads.smul (hp : Leads X r P F) (c : ℝ) :
    Leads X r (c • P) (fun m => c • F m) := by
  intro m
  obtain ⟨R, hR⟩ := hp m
  exact ⟨c • R, by rw [smul_mul_assoc, hR, smul_add, mul_smul_comm, mul_smul_comm]⟩

theorem Leads.mul (hp : Leads X r P F) (hq : Leads X s Q G) :
    Leads X (r+s) (P*Q) (fun m => F m * G (m+r)) := by
  intro m
  obtain ⟨R, hR⟩ := hp m
  obtain ⟨S, hS⟩ := hq (m+r)
  obtain ⟨T, hT⟩ := hp (m+1)
  rw [show m+1+r = m+r+1 by omega] at hT
  refine ⟨R * G (m+r) + F (m+1) * S +
    ((m : ℝ) + 1 + 1)⁻¹ • (X * T * S), ?_⟩
  rw [mul_assoc, ← Nat.add_assoc, hS, mul_add, ← mul_assoc P, hR, ← mul_assoc P, hT,
    J_succ X (m+1), Nat.cast_succ]
  simp only [add_mul, mul_add, mul_assoc, smul_mul_assoc, mul_smul_comm]
  abel

theorem Leads.lie (hp : Leads X r P F) (hq : Leads X s Q G) :
    Leads X (r+s) ⁅P, Q⁆ (fun m => F m * G (m+r) - G m * F (m+s)) := by
  have h := hq.mul hp
  rw [add_comm s r] at h
  exact (hp.mul hq).sub h

theorem Leads.congr (hp : Leads X r P F) (he : ∀ m, F m = G m) : Leads X r P G :=
  funext he ▸ hp

/-- A scalar leading coefficient can be normalized inside the Lie algebra. -/
theorem normalize {E : LieSubalgebra ℝ A} {c : ℝ} (hc : c ≠ 0) (hm : P ∈ E)
    (U : A) (hp : Leads X r P (fun _ => c • U)) :
    ∃ Q ∈ E, Leads X r Q (fun _ => U) :=
  ⟨c⁻¹ • P, E.smul_mem _ hm, (hp.smul c⁻¹).congr fun _ => inv_smul_smul₀ hc U⟩

theorem leads_two {L : A} (h : ⁅⁅L, X⁆, X⁆ = 1) :
    Leads X 2 L (fun _ => (2⁻¹ : ℝ) • (1 : A)) := by
  intro m
  refine ⟨⁅L, X⁆ + ((m : ℝ) + 1 + 1)⁻¹ • (X * L), ?_⟩
  have hL := lie_J_two h m
  rw [Ring.lie_def, sub_eq_iff_eq_add] at hL
  rw [hL, J_succ X (m+1), Nat.cast_succ]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, mul_one, mul_assoc]
  abel

theorem leads_zero {C U : A} (hc : ⁅C, X⁆ = -(X*U)) (hu : U*X = X*U) :
    Leads X 0 C (fun m => C - (m : ℝ) • U) := by
  intro m
  refine ⟨0, ?_⟩
  rw [mul_zero, Nat.add_zero, add_zero]
  cases m with
  | zero => simp
  | succ m =>
    have h : ⁅C, X⁆ * X = X * ⁅C, X⁆ := by rw [hc, neg_mul, mul_neg, mul_assoc, hu]
    have h' := lie_J h m
    rw [hc, mul_neg, ← mul_assoc, J_mul, smul_mul_assoc, Ring.lie_def, sub_eq_iff_eq_add] at h'
    simp only [h', Nat.cast_succ, mul_sub, mul_smul_comm]
    abel

/-- Leading identities at strictly increasing drops give independence. The
functional e can evaluate the image of the constant function at any point
of the hyperplane. -/
theorem independent (e : A →ₗ[ℝ] ℝ) (he : e 1 = 1) (hx : ∀ a, e (X*a) = 0)
    (P : ℕ → A) (r : ℕ → ℕ) (hr : StrictMono r)
    (h : ∀ j, Leads X (r j) (P j) (fun _ => 1)) : LinearIndependent ℝ P := by
  classical
  have hzero (m : ℕ) (a : A) : e (J X (m+1) * a) = 0 := by
    rw [J_succ, smul_mul_assoc, ← mul_J, mul_assoc, map_smul, hx, smul_zero]
  have diag (j : ℕ) : e (P j * J X (r j)) = 1 := by
    obtain ⟨R, hR⟩ := h j 0
    rw [Nat.zero_add] at hR
    rw [hR, map_add, hzero, J_zero, mul_one, he, add_zero]
  have below (i j : ℕ) (hij : i < j) : e (P i * J X (r j)) = 0 := by
    have := hr hij
    obtain ⟨R, hR⟩ := h i (r j - r i - 1 + 1)
    rw [show r j - r i - 1 + 1 + r i = r j by omega] at hR
    rw [hR, map_add, hzero, hzero, add_zero]
  rw [linearIndependent_iff]
  intro c hc
  by_contra hne
  have hs := Finsupp.support_nonempty_iff.mpr hne
  let j := c.support.max' hs
  have hj : j ∈ c.support := Finset.max'_mem _ hs
  have hsum : ∑ i ∈ c.support, c i • P i = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hc
  have t := congrArg (fun a => e (a * J X (r j))) hsum
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, zero_mul, map_zero] at t
  rw [Finset.sum_eq_single_of_mem j hj, diag, smul_eq_mul, mul_one] at t
  · exact Finsupp.mem_support_iff.mp hj t
  · intro i hi hij
    rw [below i j (lt_of_le_of_ne (Finset.le_max' _ _ hi) hij), smul_zero]

/-- The two-step commutator recurrence produces an element with leading
identity at every positive even drop. -/
theorem even_drops {E : LieSubalgebra ℝ A} {L C U : A} (hl : L ∈ E)
    (hc : C ∈ E) (hL : ⁅⁅L, X⁆, X⁆ = 1) (hC : ⁅C, X⁆ = -(X*U)) (hu : U*X = X*U)
    {a : ℝ} (ha : a ≠ 0) (hd : ⁅⁅C, U⁆, U⁆ = a • (1 : A)) (j : ℕ) :
    ∃ P ∈ E, Leads X (2*j+2) P (fun _ => 1) := by
  have base : ∃ P ∈ E, Leads X 2 P (fun _ => 1) :=
    normalize (by norm_num : (2⁻¹ : ℝ) ≠ 0) hl 1 (leads_two hL)
  have h₀ := leads_zero hC hu
  have step {r : ℕ} (hr : 0 < r) (b : ∃ P ∈ E, Leads X r P (fun _ => 1)) :
      ∃ P ∈ E, Leads X r P (fun _ => U) := by
    obtain ⟨P, hp, hP⟩ := b
    apply normalize (X := X) (r := r) (by positivity : (r : ℝ) ≠ 0) (E.lie_mem hc hp) U
    have hh := h₀.lie hP
    rw [Nat.zero_add] at hh
    apply hh.congr
    intro m
    simp only [mul_one, one_mul, Nat.cast_add]
    module
  obtain ⟨B, hb, hB⟩ := step (by decide) base
  have hD : Leads X 2 ⁅C, B⁆ (fun _ => ⁅C, U⁆ + (2 : ℝ) • (U*U)) := by
    apply (h₀.lie hB).congr
    intro m
    simp only [Nat.cast_add, Nat.cast_ofNat, Ring.lie_def, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm]
    module
  induction j with
  | zero => exact base
  | succ j ih =>
    obtain ⟨Q, hq, hQ⟩ := step (by omega) ih
    rw [show 2*(j+1)+2 = 2+(2*j+2) by omega]
    apply normalize ha (E.lie_mem (E.lie_mem hc hb) hq) 1
    apply (hD.lie hQ).congr
    intro m
    rw [← hd, Ring.lie_def ⁅C, U⁆ U, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      mul_assoc U U U]
    abel

/-- Three bracket identities suffice to force infinite dimension. -/
theorem not_finite {E : LieSubalgebra ℝ A} {L C U : A} (hl : L ∈ E)
    (hc : C ∈ E) (hL : ⁅⁅L, X⁆, X⁆ = 1) (hC : ⁅C, X⁆ = -(X*U)) (hu : U*X = X*U)
    {a : ℝ} (ha : a ≠ 0) (hd : ⁅⁅C, U⁆, U⁆ = a • (1 : A))
    (e : A →ₗ[ℝ] ℝ) (he : e 1 = 1) (hx : ∀ b, e (X*b) = 0) : ¬ Module.Finite ℝ E := by
  classical
  intro hf
  choose P hm hp using even_drops hl hc hL hC hu ha hd
  have hi := independent e he hx P (fun j => 2*j+2) (fun _ _ hij => by dsimp only; omega) hp
  let seq : ℕ → E := fun j => ⟨P j, hm j⟩
  exact Module.Finite.not_linearIndependent_of_infinite seq
    (LinearIndependent.of_comp E.toSubmodule.subtype hi)

end

end MitterLean.DividedPowers
