module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lowest final exponent with three horizontal variables

WongTailGen treats arbitrary finite index sets.
-/

namespace MitterLean.WongTail

open Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- The polynomial is divisible by `X^e` and the quotient has constant coefficient `c`. -/
def HasInitial (p : R[X]) (e : ℕ) (c : R) : Prop :=
  ∃ q : R[X], p = q * X ^ e ∧ q.coeff 0 = c

theorem HasInitial.coeff_eq {p : R[X]} {e : ℕ} {c : R} (h : HasInitial p e c) :
    p.coeff e = c := by
  obtain ⟨q, rfl, hq⟩ := h
  simpa [coeff_mul_X_pow'] using hq

theorem HasInitial.coeff_eq_zero {p : R[X]} {e i : ℕ} {c : R}
    (h : HasInitial p e c) (hi : i < e) : p.coeff i = 0 := by
  obtain ⟨q, rfl, _⟩ := h
  simp [coeff_mul_X_pow', Nat.not_le.mpr hi]

/-- The momentum derivation `X ∇w ⋅ ∇b` with the last variable singled out. -/
noncomputable def step (D : ι → Derivation ℤ R[X] R[X]) (w b : R[X]) : R[X] :=
  X * (derivative w * derivative b + ∑ i, D i w * D i b)

private theorem derivative_factored (q : R[X]) (n : ℕ) :
    derivative (q * X ^ (n + 1)) =
      (q * C ((n + 1 : ℕ) : R) + derivative q * X) * X ^ n := by
  rw [derivative_mul, derivative_X_pow_succ, pow_succ X n]
  simp only [Nat.cast_succ]
  ring

private theorem horizontal_factored (D : Derivation ℤ R[X] R[X])
    (hD : D X = 0) (q : R[X]) (n : ℕ) :
    D (q * X ^ n) = D q * X ^ n := by
  rw [D.leibniz, D.leibniz_pow, hD]
  simp [mul_comm]

theorem step_initial (D : ι → Derivation ℤ R[X] R[X]) (hD : ∀ i, D i X = 0)
    {w b : R[X]} {s e : ℕ} {a c : R}
    (hs : 0 < s) (he : 0 < e) (hw : HasInitial w s a) (hb : HasInitial b e c) :
    HasInitial (step D w b) (e + s - 1) ((s : R) * (e : R) * a * c) := by
  cases s with
  | zero => omega
  | succ s =>
    cases e with
    | zero => omega
    | succ e =>
      obtain ⟨u, rfl, hu⟩ := hw
      obtain ⟨v, rfl, hv⟩ := hb
      refine ⟨(u * C ((s + 1 : ℕ) : R) + derivative u * X) *
        (v * C ((e + 1 : ℕ) : R) + derivative v * X) +
          X ^ 2 * ∑ i, D i u * D i v, ?_, ?_⟩
      · have hsum :
            (∑ i, D i (u * X ^ (s + 1)) * D i (v * X ^ (e + 1))) =
              (∑ i, D i u * D i v) * (X ^ s * X ^ e * X ^ 2) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [horizontal_factored _ (hD i), horizontal_factored _ (hD i),
            pow_succ X s, pow_succ X e]
          ring
        rw [step, derivative_factored, derivative_factored, hsum,
          show e.succ + s.succ - 1 = s + e + 1 by omega, pow_succ X (s + e), pow_add]
        ring
      · simp [mul_coeff_zero, hu, hv]
        ring

/-- The first iterate follows from the Euler identity `TH = d X w`. -/
theorem first_initial (D : ι → Derivation ℤ R[X] R[X])
    {w H : R[X]} {d s : ℕ} {a : R} (hw : HasInitial w s a)
    (hEuler : step D w H = C (d : R) * X * w) :
    HasInitial (step D w H) (s + 1) ((d : R) * a) := by
  obtain ⟨u, rfl, hu⟩ := hw
  refine ⟨C (d : R) * u, ?_, by simp [mul_coeff_zero, hu]⟩
  rw [hEuler, pow_succ]
  ring

section
variable [IsDomain R] [CharZero R]

/-- At stage `m + 1`, the specified index has a nonzero coefficient and all
smaller coefficients vanish. The coefficient is given by the stated recursion. -/
theorem iterate_initial (D : ι → Derivation ℤ R[X] R[X]) (hD : ∀ i, D i X = 0)
    {w H : R[X]} {d s : ℕ} {a : R} (hd : 0 < d) (hs : 0 < s) (ha : a ≠ 0)
    (hw : HasInitial w s a) (hEuler : step D w H = C (d : R) * X * w) :
    ∃ c : ℕ → R, c 0 = (d : R) * a ∧
      (∀ m, c (m + 1) = (s : R) * ((s + 1 + m * (s - 1) : ℕ) : R) * a * c m) ∧
      ∀ m, c m ≠ 0 ∧
        HasInitial ((step D w)^[m + 1] H) (s + 1 + m * (s - 1)) (c m) := by
  let c : ℕ → R := Nat.rec ((d : R) * a)
    (fun m prev => (s : R) * ((s + 1 + m * (s - 1) : ℕ) : R) * a * prev)
  refine ⟨c, rfl, fun _ => rfl, ?_⟩
  intro m
  induction m with
  | zero =>
    refine ⟨mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) ha, ?_⟩
    simpa [c] using first_initial D hw hEuler
  | succ m ih =>
    have he : 0 < s + 1 + m * (s - 1) := by omega
    refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt he))) ha) ih.1, ?_⟩
    rw [Function.iterate_succ_apply']
    have hindex : s + 1 + (m + 1) * (s - 1) = (s + 1 + m * (s - 1)) + s - 1 := by
      rw [Nat.add_mul, one_mul]
      omega
    rw [hindex]
    exact step_initial D hD hs he hw ih.2

/-- Every iterate, including the initial symbol, is nonzero. -/
theorem iterate_ne_zero (D : ι → Derivation ℤ R[X] R[X]) (hD : ∀ i, D i X = 0)
    {w H : R[X]} {d s : ℕ} {a : R} (hd : 0 < d) (hs : 0 < s) (ha : a ≠ 0)
    (hw : HasInitial w s a) (hEuler : step D w H = C (d : R) * X * w) (m : ℕ) :
    (step D w)^[m] H ≠ 0 := by
  obtain ⟨c, _, _, hc⟩ := iterate_initial D hD hd hs ha hw hEuler
  have hsucc (j : ℕ) : (step D w)^[j + 1] H ≠ 0 := by
    intro h
    have hcoeff := (hc j).2.coeff_eq
    rw [h, coeff_zero] at hcoeff
    exact (hc j).1 hcoeff.symm
  cases m with
  | zero =>
    intro h
    have hH : H = 0 := h
    apply hsucc 0
    simp [hH, step]
  | succ m => exact hsucc m

end

end MitterLean.WongTail

namespace MitterLean.WongTail

open Polynomial

/-- The original `n = 4` statement (`Fin 3` horizontal directions) is the
specialization of the general one. -/
example {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (D : Fin 3 → Derivation ℤ R[X] R[X]) (hD : ∀ i, D i X = 0)
    {w H : R[X]} {d s : ℕ} {a : R} (hd : 0 < d) (hs : 0 < s) (ha : a ≠ 0)
    (hw : HasInitial w s a) (hEuler : step D w H = C (d : R) * X * w) (m : ℕ) :
    (step D w)^[m] H ≠ 0 :=
  iterate_ne_zero D hD hd hs ha hw hEuler m

/-- General `n`: `r = n - 1` horizontal directions. -/
example {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (n : ℕ)
    (D : Fin (n - 1) → Derivation ℤ R[X] R[X]) (hD : ∀ i, D i X = 0)
    {w H : R[X]} {d s : ℕ} {a : R} (hd : 0 < d) (hs : 0 < s) (ha : a ≠ 0)
    (hw : HasInitial w s a) (hEuler : step D w H = C (d : R) * X * w) (m : ℕ) :
    (step D w)^[m] H ≠ 0 :=
  iterate_ne_zero D hD hd hs ha hw hEuler m

end MitterLean.WongTail
