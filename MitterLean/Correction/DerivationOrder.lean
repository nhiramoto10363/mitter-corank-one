module

public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
# Iteration of a derivation on two elements

If the iterates of a derivation eventually kill both factors of a product in
a characteristic-zero domain, their last nonzero orders add. In particular
a derivative divisible by the element itself must vanish when the quotient
also has a terminating sequence of derivatives.
-/

namespace MitterLean.DerivationOrder

variable {A : Type*} [CommRing A] {D : A → A}

/-- Only additivity and the product rule are needed. -/
structure Rules (D : A → A) : Prop where
  add : ∀ a b, D (a + b) = D a + D b
  mul : ∀ a b, D (a * b) = D a * b + a * D b

variable (h : Rules D)

include h

theorem zero : D 0 = 0 := by
  have ha := h.add 0 0
  rw [zero_add] at ha
  exact add_eq_left.mp ha.symm

theorem iterate_add (a b : A) (j : ℕ) :
    D^[j] (a + b) = D^[j] a + D^[j] b := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', ih, h.add]

theorem iterate_mul_const {a : A} (ha : D a = 0) (b : A) (j : ℕ) :
    D^[j] (a * b) = a * D^[j] b := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', ih, h.mul, ha, zero_mul, zero_add]

theorem iterate_eq_zero {a : A} {i j : ℕ} (ha : D^[i] a = 0) (hij : i ≤ j) :
    D^[j] a = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply, ha, Function.iterate_fixed (zero h)]

theorem sum_killed {ι : Type*} (S : Finset ι) (v : ι → A)
    (hv : ∀ i, ∃ k, D^[k] (v i) = 0) : ∃ k, D^[k] (∑ i ∈ S, v i) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i S hi ih =>
    obtain ⟨a, ha⟩ := hv i
    obtain ⟨b, hb⟩ := ih
    refine ⟨a + b, ?_⟩
    rw [Finset.sum_insert hi, iterate_add h, iterate_eq_zero h ha (by omega : a ≤ a+b),
      iterate_eq_zero h hb (by omega : b ≤ a+b), add_zero]

/-- The top term in the iterated Leibniz rule has positive integer coefficient.
Its numerical value is immaterial. -/
theorem top_mul {a b : A} {k l : ℕ}
    (ha : D^[k+1] a = 0) (hb : D^[l+1] b = 0) :
    ∃ c : ℕ, 0 < c ∧ D^[k+l] (a*b) = (c : A) * (D^[k] a * D^[l] b) := by
  induction k generalizing a l b with
  | zero =>
    exact ⟨1, Nat.one_pos, by simpa using iterate_mul_const h (a := a) ha b l⟩
  | succ k ih =>
    induction l generalizing b with
    | zero =>
      refine ⟨1, Nat.one_pos, ?_⟩
      rw [mul_comm a b, iterate_mul_const h (a := b) hb]
      simp [mul_comm]
    | succ l jh =>
      rw [Function.iterate_succ_apply] at ha hb
      obtain ⟨r, hr, hs⟩ := ih ha (b := b) (l := l+1) (by rwa [Function.iterate_succ_apply])
      obtain ⟨t, ht, hu⟩ := jh hb
      refine ⟨r+t, by omega, ?_⟩
      rw [show k+1+(l+1) = (k+1+l)+1 by omega, Function.iterate_succ_apply,
        h.mul, iterate_add h, hu, show k+1+l = k+(l+1) by omega, hs, Nat.cast_add,
        add_mul, Function.iterate_succ_apply D k a, Function.iterate_succ_apply D l b]

omit h in
private theorem last_nonzero {a : A} (ha : a ≠ 0) (hk : ∃ k, D^[k] a = 0) :
    ∃ i, D^[i] a ≠ 0 ∧ D^[i+1] a = 0 := by
  classical
  have hw := Nat.find_spec hk
  have hp : Nat.find hk ≠ 0 := by
    intro hz
    rw [hz, Function.iterate_zero_apply] at hw
    exact ha hw
  exact ⟨Nat.find hk - 1, Nat.find_min hk (by omega), by rwa [Nat.sub_add_cancel (by omega)]⟩

/-- A finite chain of derivatives cannot contain a nonzero logarithmic
derivative whose own derivatives terminate. -/
theorem quotient_zero [IsDomain A] [CharZero A] {z t : A} (hz : z ≠ 0)
    (hz' : ∃ i, D^[i] z = 0) (ht' : ∃ i, D^[i] t = 0) (he : D z = z*t) : t = 0 := by
  by_contra ht
  obtain ⟨k, hk, hk'⟩ := last_nonzero hz hz'
  obtain ⟨l, hl, hl'⟩ := last_nonzero ht ht'
  obtain ⟨c, hc, htop⟩ := top_mul h hk' hl'
  have hv := iterate_eq_zero h hk' (by omega : k+1 ≤ k+l+1)
  rw [Function.iterate_succ_apply, he, htop] at hv
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne') (mul_ne_zero hk hl) hv

end MitterLean.DerivationOrder
