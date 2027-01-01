module

public import MitterLean.Smooth.CommutatorOrder

@[expose] public section

/-!
# Leading coefficients of repeated brackets with the generator

Coordinate commutators extract the pure and mixed coefficients needed to
test whether a multiplication operator or a vector field is polynomial.
All backgrounds and potentials in this file may be smooth.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n : ℕ} (f : Fin n → Fn n) (η : Fn n) (i : Fin n)

def iterL (T : EndOp n) : ℕ → EndOp n
  | 0 => T
  | k+1 => ⁅L₀ pdDer f η, iterL T k⁆

theorem iterL_zero (T : EndOp n) : iterL f η T 0 = T := rfl

theorem iterL_succ (T : EndOp n) (k : ℕ) :
    iterL f η T (k+1) = ⁅L₀ pdDer f η, iterL f η T k⁆ := rfl

theorem iterL_mem {E : LieSubalgebra ℝ (EndOp n)} {T : EndOp n}
    (hL : L₀ pdDer f η ∈ E) (hT : T ∈ E) (k : ℕ) : iterL f η T k ∈ E := by
  induction k with
  | zero => exact hT
  | succ k ih => exact E.lie_mem hL ih

theorem delta_lie_D (j : Fin n) (T : EndOp n) :
    delta i ⁅D pdDer f j, T⁆ = ⁅D pdDer f j, delta i T⁆ := by
  rw [delta_lie, delta_D]
  split <;> simp [one_lie_end]

theorem delta_power_lie_D (j : Fin n) (T : EndOp n) (k : ℕ) :
    (delta i ^ k) ⁅D pdDer f j, T⁆ = ⁅D pdDer f j, (delta i ^ k) T⁆ := by
  induction k with
  | zero => simp
  | succ k ih => rw [delta_power_succ, ih, delta_lie_D, delta_power_succ]

theorem delta_power_lie_L (T : EndOp n) (k : ℕ) :
    (delta i ^ (k+1)) ⁅L₀ pdDer f η, T⁆ =
      ⁅L₀ pdDer f η, (delta i ^ (k+1)) T⁆ + ((k+1 : ℕ) : ℝ) • ⁅D pdDer f i, (delta i ^ k) T⁆ := by
  induction k with
  | zero => simp [delta_lie, delta_L, add_comm]
  | succ k ih =>
    rw [delta_power_succ, ih, map_add, map_smul, delta_lie, delta_L, delta_lie_D,
      ← delta_power_succ, ← delta_power_succ, Nat.cast_succ (k+1), add_smul, one_smul]
    abel

theorem delta_power_lie_L_top {T : EndOp n} {k : ℕ} {u : Fn n} {a : ℝ}
    (h : (delta i ^ k) T = a • M ℝ u) :
    (delta i ^ (k+1)) ⁅L₀ pdDer f η, T⁆ = (((k+1 : ℕ) : ℝ) * a) • M ℝ (pdDer i u) := by
  rw [delta_power_lie_L, delta_power_succ, h, map_smul, delta_M, smul_zero, lie_zero,
    zero_add, lie_smul, smooth_lie_D_M, mul_smul]

theorem multiplier_top (u : Fn n) (k : ℕ) :
    (delta i ^ k) (iterL f η (M ℝ u) k) = (k.factorial : ℝ) • M ℝ ((diff i)^[k] u) := by
  induction k with
  | zero => simp [iterL_zero]
  | succ k ih =>
    rw [iterL_succ, delta_power_lie_L_top f η i ih, Nat.factorial_succ, Nat.cast_mul,
      Function.iterate_succ_apply']

theorem field_top {T : EndOp n} {v : Fn n} (h : delta i T = M ℝ v) (k : ℕ) :
    (delta i ^ (k+1)) (iterL f η T k) = ((k+1).factorial : ℝ) • M ℝ ((diff i)^[k] v) := by
  induction k with
  | zero => simp [iterL_zero, h]
  | succ k ih =>
    rw [iterL_succ, delta_power_lie_L_top f η i ih, Nat.factorial_succ (k+1), Nat.cast_mul,
      Function.iterate_succ_apply']

/-- The mixed coefficient, written after one further derivative in direction
`i`, avoids any choice of antiderivative. -/
theorem field_mixed {T : EndOp n} {v w : Fn n} {j : Fin n}
    (hi : delta i T = M ℝ v) (hj : delta j T = M ℝ w) (k : ℕ) :
    ⁅D pdDer f i, (delta i ^ k) (delta j (iterL f η T k))⁆ =
      (k.factorial : ℝ) • M ℝ ((diff i)^[k+1] w + (k : ℝ) • pdDer j ((diff i)^[k] v)) := by
  induction k with
  | zero => simp [iterL_zero, hj, smooth_lie_D_M, diff]
  | succ k ih =>
    have hz : (delta i ^ (k+1)) (delta j (iterL f η T k)) = 0 := by
      rw [delta_power_comm, field_top f η i hi, map_smul, delta_M, smul_zero]
    rw [iterL_succ, delta_lie, delta_L, map_add, delta_power_lie_D,
      field_top f η i hi, delta_power_lie_L, hz, lie_zero, zero_add, ih, lie_smul,
      smooth_lie_D_M, lie_add, lie_smul, smooth_lie_D_M, lie_smul, lie_smul,
      smooth_lie_D_M, ← mul_smul, ← Nat.cast_mul, ← Nat.factorial_succ, ← smul_add,
      ← M_add, map_add, Derivation.map_smul, pdDer_comm i j, Function.iterate_succ_apply' _ (k+1),
      Function.iterate_succ_apply' _ k v, Nat.cast_succ, add_smul, one_smul]
    congr 2
    unfold diff
    abel

variable {f η} {E : LieSubalgebra ℝ (EndOp n)}

def HasOrderBound (E : LieSubalgebra ℝ (EndOp n)) : Prop :=
  ∀ i, ∃ k : ℕ, ∀ T ∈ E, (delta i ^ k) T = 0

private theorem factorial_M_zero {k : ℕ} {u : Fn n}
    (h : (k.factorial : ℝ) • M ℝ u = 0) : u = 0 := by
  apply M_injective (R := ℝ)
  rw [M_zero]
  exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast (Nat.factorial_pos k).ne')

theorem polynomial_of_multiplier (hb : HasOrderBound E) (hL : L₀ pdDer f η ∈ E)
    {u : Fn n} (hu : M ℝ u ∈ E) : IsPolynomial u := by
  apply isPolynomial_of_pure_partials
  intro j
  obtain ⟨k,hk⟩ := hb j
  refine ⟨k, ?_⟩
  have h := hk _ (iterL_mem f η hL hu k)
  rw [multiplier_top] at h
  rw [factorial_M_zero h]
  exact IsPolynomial.zero

theorem polynomial_of_field (hb : HasOrderBound E) (hL : L₀ pdDer f η ∈ E)
    {T : EndOp n} (hT : T ∈ E) {w : Fin n → Fn n} (hw : ∀ j, delta j T = M ℝ (w j)) :
    IsPolynomial (w i) := by
  apply isPolynomial_of_pure_partials
  intro j
  obtain ⟨k,hk⟩ := hb j
  refine ⟨k+1, ?_⟩
  have h := hk _ (iterL_mem f η hL hT k)
  have htop := delta_zero_of_le h (Nat.le_succ k)
  rw [field_top f η j (hw j)] at htop
  have hm := field_mixed f η j (hw j) (hw i) k
  rw [delta_power_comm, h, map_zero, lie_zero, factorial_M_zero htop, map_zero, smul_zero,
    add_zero] at hm
  rw [factorial_M_zero hm.symm]
  exact IsPolynomial.zero

end

end MitterLean.SmoothModel
