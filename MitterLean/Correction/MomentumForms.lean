module

public import MitterLean.System

@[expose] public section

/-!
# Linear and quadratic forms in the momentum variables

The first index in a coefficient array is the differentiation index. We
keep both indices even when the array is not symmetric.
-/

namespace MitterLean.MomentumForms

open MvPolynomial CorankOnePolynomial

noncomputable section

variable {n : ℕ}

def lin (v : Fin n → ℝ) : Poly n := ∑ i, C (v i) * X i

def form (B : Fin n → Fin n → ℝ) : Poly n := ∑ i, X i * lin (B i)

theorem pderiv_lin (v : Fin n → ℝ) (i : Fin n) :
    pderiv i (lin v) = C (v i) := by
  simp [lin, pderiv_X, Pi.single_apply]

theorem pderiv_form (B : Fin n → Fin n → ℝ) (i : Fin n) :
    pderiv i (form B) = lin (B i) + lin (fun j => B j i) := by
  simp only [form, map_sum, pderiv_mul, pderiv_lin, Finset.sum_add_distrib]
  simp [pderiv_X, Pi.single_apply, lin, mul_comm, add_comm]

theorem hessian_form (B : Fin n → Fin n → ℝ) (i j : Fin n) :
    pderiv j (pderiv i (form B)) = C (B i j + B j i) := by
  rw [pderiv_form, map_add, pderiv_lin, pderiv_lin, map_add]

theorem lin_add (v w : Fin n → ℝ) :
    lin (fun i => v i + w i) = lin v + lin w := by
  simp only [lin, map_add, add_mul, Finset.sum_add_distrib]

theorem lin_scale (a : ℝ) (v : Fin n → ℝ) :
    lin (fun i => a * v i) = C a * lin v := by
  simp only [lin, map_mul, Finset.mul_sum, mul_assoc]

theorem lin_sum (v : Fin n → Fin n → ℝ) :
    lin (fun i => ∑ r, v r i) = ∑ r, lin (v r) := by
  simp only [lin, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem form_add (B N : Fin n → Fin n → ℝ) :
    form (fun i j => B i j + N i j) = form B + form N := by
  simp only [form, lin_add, mul_add, Finset.sum_add_distrib]

theorem form_scale (a : ℝ) (B : Fin n → Fin n → ℝ) :
    form (fun i j => a * B i j) = C a * form B := by
  simp only [form, lin_scale, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem form_product (B N : Fin n → Fin n → ℝ) :
    form (fun i j => ∑ r, B r i * N r j) = ∑ r, lin (B r) * lin (N r) := by
  unfold form
  simp_rw [lin_sum (fun r j => _ * N r j), lin_scale, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [lin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem form_swap (B : Fin n → Fin n → ℝ) :
    form (fun i j => B j i) = form B := by
  simp only [form, lin, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- With zero visible Hessian, a quadratic form is divisible by the last
momentum. The quotient is again a linear form with real coefficients. -/
theorem form_factor (B : Fin n → Fin n → ℝ) (y : Fin n)
    (h : ∀ i j, i ≠ y → j ≠ y → pderiv j (pderiv i (form B)) = 0) :
    ∃ v : Fin n → ℝ, form B = X y * lin v := by
  classical
  let v := fun i => if i = y then B y y else B y i + B i y
  let N := fun i j => if i = y then v j else 0
  have hN : form N = X y * lin v := by
    rw [form, Finset.sum_eq_single y]
    · simp [N]
    · intro i _ hi
      simp [N, hi, lin]
    · simp
  have hsym : (fun i j => B i j + B j i) = (fun i j => N i j + N j i) := by
    funext i j
    by_cases hi : i = y
    · subst i
      by_cases hj : j = y <;> simp [N, v, hj]
    by_cases hj : j = y
    · subst j
      simp [N, hi, v, add_comm]
    have hz := h i j hi hj
    rw [hessian_form] at hz
    simp only [N, ite_eq_right hi, ite_eq_right hj, add_zero]
    exact C_injective (σ := Fin n) ℝ (hz.trans C_0.symm)
  have hd := congrArg form hsym
  rw [form_add B (fun i j => B j i), form_add N (fun i j => N j i),
    form_swap B, form_swap N] at hd
  refine ⟨v, ?_⟩
  rw [← hN]
  rw [← two_mul, ← two_mul] at hd
  exact mul_left_cancel₀ (by norm_num : (2 : Poly n) ≠ 0) hd

/-- Array representing the derivative of the third commutator's order-two
symbol. Here the second array is the Hessian of a multiplier. -/
def jacobiForm (B N : Fin n → Fin n → ℝ) (y : Fin n) (i j : Fin n) : ℝ :=
  (∑ r, B r i * (B r j + B j r)) + B y y * B i j + N i j

theorem form_jacobi (B N : Fin n → Fin n → ℝ) (y : Fin n) :
    form (jacobiForm B N y) =
      (∑ i, lin (B i) * pderiv i (form B)) + C (B y y) * form B + form N := by
  unfold jacobiForm
  rw [form_add, form_add, form_scale, form_product B (fun r j => B r j + B j r)]
  simp_rw [pderiv_form, lin_add]
/-- Once the form is zero, the tail column vanishes by positivity. The same
argument kills each visible column outside the support. -/
theorem jacobi_columns_zero {B N : Fin n → Fin n → ℝ} {y : Fin n}
    (hz : form (jacobiForm B N y) = 0)
    (ht : ∀ j, j ≠ y → B y j = 0)
    (hs : ∀ i j, i ≠ y → j ≠ y → B i j = B j i)
    (hy : N y y = 0) :
    (∀ i, B i y = 0) ∧ ∀ j, j ≠ y → N j j = 0 → ∀ i, B i j = 0 := by
  have hd (j : Fin n) : jacobiForm B N y j j = 0 := by
    have h := hessian_form (jacobiForm B N y) j j
    rw [hz, map_zero, map_zero] at h
    have h' := C_injective (σ := Fin n) ℝ (h.symm.trans C_0.symm)
    linarith
  have hcol (j : Fin n) (hN : N j j = 0)
      (he : 0 ≤ B y y * B j j)
      (hrow : ∀ r, B r j = B j r ∨ B j r = 0) : ∀ i, B i j = 0 := by
    have hpos (r : Fin n) : 0 ≤ B r j * (B r j + B j r) := by
      rcases hrow r with h | h <;> rw [h] <;> nlinarith [sq_nonneg (B j r), sq_nonneg (B r j)]
    have h := hd j
    rw [jacobiForm, hN, add_zero] at h
    have hsum : (∑ r, B r j * (B r j + B j r)) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun r _ => hpos r)
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hpos r)).mp hsum i
      (Finset.mem_univ i)
    rcases hrow i with h' | h' <;> rcases mul_eq_zero.mp hi with hi | hi <;> linarith
  have hlast := hcol y hy (mul_self_nonneg _) (fun r => by
    by_cases hr : r = y
    · exact Or.inl (by rw [hr])
    · exact Or.inr (ht r hr))
  refine ⟨hlast, fun j hj hN => hcol j hN (by rw [hlast, zero_mul]) fun r => ?_⟩
  by_cases hr : r = y
  · exact Or.inr (by rw [hr, hlast])
  · exact Or.inl (hs r j hr hj)

end

end MitterLean.MomentumForms
