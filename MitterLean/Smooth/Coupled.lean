module

public import MitterLean.Smooth.SecondCoefficient

@[expose] public section

/-!
# Polynomial potential in the coupled case

The last equation is an ordinary differential equation on each complete
coordinate line. A positive power of the affine coefficient is an
integrating factor. Evaluation at its root rules out a singular solution.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n : ℕ} {f : Fin n → Fn n} {η u p : Fn n} {y : Fin n} {a b : ℝ}
  {E : LieSubalgebra ℝ (EndOp n)}

theorem constant_on_line (x v : Fin n → ℝ) (t : ℝ)
    (h : ∀ i, v i = 0 ∨ pdDer i u = 0) : u (x + t • v) = u x := by
  let g : ℝ → ℝ := fun r => u (x + r • v)
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    have hs : HasDerivAt (fun r : ℝ => x + r • v) v s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
    have hg := (u.differentiableAt _).hasFDerivAt.comp_hasDerivAt s hs
    rw [fderiv_eq_sum, Finset.sum_eq_zero] at hg
    · exact hg
    · intro i _
      rcases h i with h' | h' <;> simp [h']
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [g] using hc

private theorem equation_iterate (hp : p = a • X y + b • (1 : Fn n)) (η : Fn n) (k : ℕ) :
    (diff y)^[k] (tailEquation y p a η) =
      p * pdDer y ((diff y)^[k+1] η) + (((k+3 : ℕ) : ℝ) * a) • (diff y)^[k+1] η := by
  induction k with
  | zero => simp [tailEquation, diff]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    change pdDer y (_ + _) = _
    rw [map_add, Derivation.map_smul, Derivation.leibniz, tail_deriv hp,
      smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_one, add_assoc, ← add_smul,
      Function.iterate_succ_apply' _ (k+1),
      show a + ((k+3 : ℕ) : ℝ) * a = ((k+1+3 : ℕ) : ℝ) * a by push_cast; ring]

private theorem equation_factor (hp : p = a • X y + b • (1 : Fn n)) (k : ℕ)
    (h : p * pdDer y u + (((k+3 : ℕ) : ℝ) * a) • u = 0) : pdDer y (p^(k+3) * u) = 0 := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, tail_deriv hp, ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [smul_eq_mul, mul_smul_comm, mul_one, smul_smul]
  have hh := congrArg (fun g : Fn n => p^(k+2) * g) h
  simp only [mul_add, mul_smul_comm, mul_zero] at hh
  rw [pow_succ p (k+2), mul_assoc, mul_comm u]
  exact hh

private theorem slope_case (hp : p = a • X y + b • (1 : Fn n)) (ha : a ≠ 0) (k : ℕ)
    (h : p * pdDer y u + (((k+3 : ℕ) : ℝ) * a) • u = 0) : u = 0 := by
  have hd := equation_factor hp k h
  apply Smooth.ext
  intro x
  rw [Smooth.zero_apply]
  by_cases hz : p x = 0
  · have hx := congrArg (fun g : Fn n => g x) h
    simp only [Smooth.add_apply, Smooth.smul_apply, Smooth.mul_apply, hz, zero_mul, zero_add,
      Smooth.zero_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (by positivity) ha)
  let v : Fin n → ℝ := Pi.single y 1
  let t : ℝ := -b/a - x y
  have hroot : p (x + t • v) = 0 := by
    rw [hp]
    simp only [Smooth.add_apply, Smooth.smul_apply, Smooth.one_apply, X_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, v, Pi.single_eq_same, t, mul_one]
    field_simp
    ring
  have hs := constant_on_line (u := p^(k+3) * u) x v t (fun i => by
    by_cases hi : i = y
    · subst i; exact Or.inr hd
    · exact Or.inl (by simp [v, hi]))
  simp only [Smooth.mul_apply, Smooth.pow_apply, hroot, zero_pow (by omega : k+3 ≠ 0),
    zero_mul] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_left (pow_ne_zero _ hz)

theorem polynomial_of_tail_equation (hp : p = a • X y + b • (1 : Fn n)) (hne : p ≠ 0)
    (hη : ∀ i, i ≠ y → IsPolynomial (pdDer i η)) (k : ℕ)
    (hz : (diff y)^[k] (tailEquation y p a η) = 0) : IsPolynomial η := by
  rw [equation_iterate hp] at hz
  apply isPolynomial_of_pure_partials
  intro i
  by_cases hi : i = y
  · subst i
    by_cases ha : a = 0
    · subst a
      rw [zero_smul, zero_add] at hp
      have hb : b ≠ 0 := by intro h; simp [h, hp] at hne
      rw [hp, mul_zero, zero_smul, add_zero, smul_mul_assoc, one_mul] at hz
      refine ⟨k+1+1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact IsPolynomial.of_smul hb (show IsPolynomial (b • pdDer y ((diff y)^[k+1] η)) by
        rw [hz]; exact IsPolynomial.zero)
    · exact ⟨k+1, by rw [slope_case hp ha k hz]; exact IsPolynomial.zero⟩
  · exact ⟨1, hη i hi⟩

theorem coupled_potential (hy : y.val = n-1) (hb : HasOrderBound E) (ha : Aligned E)
    (hL : L₀ pdDer f η ∈ E) (hf : ∀ i, IsPolynomial (f i)) (hc : Coupled E y) :
    IsPolynomial η := by
  obtain ⟨T,p,hT,hv,hne,hp⟩ := exists_pure_coefficient hy ha hL hf hc
  obtain ⟨a,b,hw⟩ := pure_coefficient_affine hb hL hT hv.top hv.coeff hp
  have hη (i) (hi : i ≠ y) := polynomial_visible_eta hb ha hL hf (visible_of_ne hy hi)
  obtain ⟨k,hk⟩ := eventual_tail_equation hb hL hf hη hT
    hv hw
  exact polynomial_of_tail_equation hw hne hη k hk

end

end MitterLean.SmoothModel
