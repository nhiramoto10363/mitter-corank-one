module

public import MitterLean.Smooth.Tail

@[expose] public section

/-!
# The last coefficient of a minimal operator is affine

A leading pure coefficient of order at least two with nonzero linear
slope would raise each constant leading coefficient to one of strictly
larger order. The generator supplies the starting coefficient.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n : ℕ} {f : Fin n → Fn n} {η u p : Fn n} {T : EndOp n} {y : Fin n}
  {E : LieSubalgebra ℝ (EndOp n)}

theorem const_eq_smul (h : ∀ i, pdDer i u = 0) : u = u 0 • (1 : Fn n) := by
  calc
    _ = ev (MvPolynomial.C (u 0)) := constant_of_zero_partials h
    _ = _ := by
      apply Smooth.ext
      intro x
      rw [ev_apply, MvPolynomial.eval_C, Smooth.smul_apply, Smooth.one_apply, mul_one]

theorem tail_affine (hp : ∀ i, i ≠ y → pdDer i u = 0)
    (hd : pdDer y (pdDer y u) = 0) :
    ∃ a b : ℝ, u = a • X y + b • (1 : Fn n) := by
  have h (i) : pdDer i (pdDer y u) = 0 := by
    by_cases hi : i = y
    · exact hi.symm ▸ hd
    · rw [pdDer_comm, hp i hi, map_zero]
  let a := pdDer y u 0
  have h' (i) : pdDer i (u - a • X y) = 0 := by
    rw [map_sub, Derivation.map_smul, pdDer_X]
    split
    · subst i
      exact sub_eq_zero.mpr (const_eq_smul h)
    · rename_i hi
      rw [hp i hi, smul_zero, sub_zero]
  refine ⟨a, (u - a • X y) 0, ?_⟩
  exact (sub_eq_iff_eq_add'.mp (const_eq_smul h'))

theorem end_one_ne_zero : (1 : EndOp n) ≠ 0 := by
  intro h
  have hh := congrArg (fun T : EndOp n => T 1 0) h
  exact one_ne_zero (show (1 : ℝ) = 0 from hh)

private theorem leading_growth {Q T : EndOp n} {d j : ℕ} {a b t : ℝ}
    (hQ : (delta y ^ (d+1)) Q = a • M ℝ (X y) + b • (1 : EndOp n))
    (ha : a ≠ 0) (hT : (delta y ^ (j+1)) T = t • (1 : EndOp n)) (ht : t ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ (delta y ^ (j+d+1)) ⁅T,Q⁆ = r • (1 : EndOp n) := by
  have hz : (delta y ^ (d+1+1)) Q = 0 := by
    rw [delta_power_succ, hQ, map_add, map_smul, map_smul, delta_M, delta_apply,
      one_lie_end, smul_zero, smul_zero, add_zero]
  obtain ⟨c,hc,htop⟩ := delta_top_bracket (T := T) (j := j)
    (fun V => by rw [hT, smul_lie, one_lie_end, smul_zero]) hz
  refine ⟨(c : ℝ) * (a*t), mul_ne_zero (by exact_mod_cast hc.ne') (mul_ne_zero ha ht), ?_⟩
  rw [Nat.add_assoc, htop, hQ, lie_add, lie_smul, lie_smul, ← delta_apply,
    ← delta_power_succ, hT, ← lie_skew _ (1 : EndOp n), one_lie_end, neg_zero, smul_zero,
    add_zero, mul_smul, mul_smul]

private theorem no_leading_slope {Q : EndOp n} (hb : HasOrderBound E)
    (hL : L₀ pdDer f η ∈ E) (hQ : Q ∈ E) {d : ℕ} (hd : 0 < d) {a b : ℝ}
    (htop : (delta y ^ (d+1)) Q = a • M ℝ (X y) + b • (1 : EndOp n)) (ha : a ≠ 0) :
    False := by
  have h (k : ℕ) : ∃ (T : EndOp n) (j : ℕ) (t : ℝ), T ∈ E ∧ k ≤ j ∧ t ≠ 0 ∧
      (delta y ^ (j+1)) T = t • (1 : EndOp n) := by
    induction k with
    | zero =>
      exact ⟨_,1,1,hL,by decide,one_ne_zero,by
        rw [delta_power_succ, pow_one, delta_L, delta_D, ite_eq_left rfl, one_smul]⟩
    | succ k ih =>
      obtain ⟨T,j,t,hT,hj,ht,hj'⟩ := ih
      obtain ⟨r,hr,hr'⟩ := leading_growth htop ha hj' ht
      exact ⟨_,j+d,r,E.lie_mem hT hQ,by omega,hr,hr'⟩
  obtain ⟨k,hk⟩ := hb y
  obtain ⟨T,j,t,hT,hj,ht,hj'⟩ := h k
  rw [delta_zero_of_le (hk T hT) (by omega : k ≤ j+1)] at hj'
  exact (smul_eq_zero.mp hj'.symm).elim ht end_one_ne_zero

private theorem last_derivative {v : Fn n} (h : v ≠ 0) (hp : IsPolynomial v) (i : Fin n) :
    ∃ k : ℕ, (diff i)^[k] v ≠ 0 ∧ (diff i)^[k+1] v = 0 := by
  classical
  have hex := polynomial_iterate_zero hp i
  have he := Nat.find_spec hex
  have hn : Nat.find hex ≠ 0 := by
    intro hz
    rw [hz, Function.iterate_zero_apply] at he
    exact h he
  exact ⟨Nat.find hex - 1, Nat.find_min hex (by omega), by rwa [Nat.sub_add_cancel (by omega)]⟩

theorem pure_coefficient_affine (hb : HasOrderBound E) (hL : L₀ pdDer f η ∈ E)
    (hT : T ∈ E) (hTop : delta y T = M ℝ p) (hw : IsPolynomial p)
    (hp : ∀ i, i ≠ y → pdDer i p = 0) :
    ∃ a b : ℝ, p = a • X y + b • (1 : Fn n) := by
  apply tail_affine hp
  by_contra hn
  obtain ⟨k,hk,hz⟩ := last_derivative hn ((hw.partial_derivative y).partial_derivative y) y
  let v := (diff y)^[k+1] p
  have hv : pdDer y v ≠ 0 := by
    have h : (diff y)^[k+1+1] p ≠ 0 := by
      rwa [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [Function.iterate_succ_apply'] at h
    exact h
  have hv' : pdDer y (pdDer y v) = 0 := by
    have h : (diff y)^[k+1+1+1] p = 0 := by
      rwa [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact h
  have hvis (i) (hi : i ≠ y) : pdDer i v = 0 := by
    unfold v
    rw [← diff_iterate_comm, hp i hi, Function.iterate_fixed (show diff y 0 = 0 from map_zero _)]
  obtain ⟨a,b,hab⟩ := tail_affine hvis hv'
  have ha : a ≠ 0 := by
    intro h
    apply hv
    rw [hab, h, zero_smul, zero_add, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero]
  unfold v at hab
  apply no_leading_slope (y := y) hb hL (iterL_mem f η hL hT (k+1)) (Nat.succ_pos k)
    (a := ((k+1+1).factorial : ℝ) * a) (b := ((k+1+1).factorial : ℝ) * b) _
    (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) ha)
  rw [field_top f η y hTop, hab, M_add, M_smul, M_smul, M_one, smul_add,
    smul_smul, smul_smul]

end

end MitterLean.SmoothModel
