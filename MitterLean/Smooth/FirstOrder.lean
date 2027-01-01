module

public import MitterLean.Smooth.Curvature

@[expose] public section

/-!
# The scalar term of a first-order operator

Once the drift is polynomial, a commutator with the generator sends a
polynomial multiplier to a polynomial differential operator, even when
the potential is smooth. We work modulo operators that send polynomials
to polynomials, as this suffices to detect all scalar terms.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n : ℕ} {T S : EndOp n} {f w : Fin n → Fn n} {u v η : Fn n}

def PreservesPolynomials (T : EndOp n) : Prop := ∀ g, IsPolynomial g → IsPolynomial (T g)

namespace PreservesPolynomials

theorem add (hT : PreservesPolynomials T) (hS : PreservesPolynomials S) :
    PreservesPolynomials (T + S) := fun g hg => (hT g hg).add (hS g hg)

theorem sub (hT : PreservesPolynomials T) (hS : PreservesPolynomials S) :
    PreservesPolynomials (T - S) := fun g hg => (hT g hg).sub (hS g hg)

theorem smul (hT : PreservesPolynomials T) (a : ℝ) :
    PreservesPolynomials (a • T) := fun g hg => (hT g hg).smul a

theorem sum {ι : Type*} {s : Finset ι} {A : ι → EndOp n}
    (h : ∀ i ∈ s, PreservesPolynomials (A i)) : PreservesPolynomials (∑ i ∈ s, A i) := by
  intro g hg
  rw [LinearMap.sum_apply]
  exact IsPolynomial.sum (fun i hi => h i hi g hg)

theorem mul (hT : PreservesPolynomials T) (hS : PreservesPolynomials S) :
    PreservesPolynomials (T * S) := fun g hg => hT _ (hS g hg)

theorem lie (hT : PreservesPolynomials T) (hS : PreservesPolynomials S) :
    PreservesPolynomials ⁅T,S⁆ := (hT.mul hS).sub (hS.mul hT)

theorem multiplier (hu : IsPolynomial u) : PreservesPolynomials (M ℝ u) :=
  fun _ hg => hu.mul hg

theorem covariant (hf : ∀ i, IsPolynomial (f i)) (i : Fin n) :
    PreservesPolynomials (D pdDer f i) :=
  fun _ hg => (hg.partial_derivative i).sub ((hf i).mul hg)

theorem lie_L_M (hf : ∀ i, IsPolynomial (f i)) (hu : IsPolynomial u) (η : Fn n) :
    PreservesPolynomials ⁅L₀ pdDer f η, M ℝ u⁆ := by
  rw [smooth_lemma_2_14_0]
  exact (sum fun i _ => (multiplier (hu.partial_derivative i)).mul (covariant hf i)).add
    ((multiplier (IsPolynomial.sum fun i _ =>
      (hu.partial_derivative i).partial_derivative i)).smul _)

theorem field_op (hf : ∀ i, IsPolynomial (f i)) (hw : ∀ i, IsPolynomial (w i))
    (hu : IsPolynomial u) : PreservesPolynomials (field f w u) :=
  (sum fun i _ => (multiplier (hw i)).mul (covariant hf i)).add (multiplier hu)

end PreservesPolynomials

/-- Equality to a scalar multiplier modulo polynomial-preserving operators. -/
def ScalarPart (T : EndOp n) (u : Fn n) := PreservesPolynomials (T - M ℝ u)

namespace ScalarPart

theorem of_preserves (hT : PreservesPolynomials T) : ScalarPart T 0 := by
  rwa [ScalarPart, M_zero, sub_zero]

theorem add (hT : ScalarPart T u) (hS : ScalarPart S v) : ScalarPart (T+S) (u+v) := by
  rw [ScalarPart, M_add, add_sub_add_comm]
  exact PreservesPolynomials.add hT hS

theorem add_left (hT : PreservesPolynomials T) (hS : ScalarPart S v) :
    ScalarPart (T+S) v := by simpa only [zero_add] using (of_preserves hT).add hS

theorem smul (hT : ScalarPart T u) (a : ℝ) : ScalarPart (a • T) (a • u) := by
  rw [ScalarPart, M_smul, ← smul_sub]
  exact PreservesPolynomials.smul hT a

theorem covariant (hT : ScalarPart T u) (hf : ∀ i, IsPolynomial (f i)) (i : Fin n) :
    ScalarPart ⁅D pdDer f i, T⁆ (pdDer i u) := by
  rw [ScalarPart, ← smooth_lie_D_M f, ← lie_sub]
  exact (PreservesPolynomials.covariant hf i).lie hT

theorem polynomial (hT : ScalarPart T u) (hz : T = 0) : IsPolynomial u := by
  subst T
  have h := (show PreservesPolynomials _ from hT) 1 IsPolynomial.one
  change IsPolynomial (0 - u * 1) at h
  simpa using h.neg

end ScalarPart

theorem IsPolynomial.of_smul {a : ℝ} (ha : a ≠ 0) (hu : IsPolynomial (a • u)) :
    IsPolynomial u := by simpa only [inv_smul_smul₀ ha] using hu.smul a⁻¹

theorem isPolynomial_iterate (hu : IsPolynomial u) (i : Fin n) (k : ℕ) :
    IsPolynomial ((diff i)^[k] u) := by
  induction k with
  | zero => exact hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.partial_derivative i

theorem field_scalarPart (hf : ∀ i, IsPolynomial (f i)) (hw : ∀ i, IsPolynomial (w i))
    (η u : Fn n) (i : Fin n) (k : ℕ) :
    ScalarPart ((delta i ^ k) (iterL f η (field f w u) k))
      ((k.factorial : ℝ) • (diff i)^[k] u) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, iterL_zero, Nat.factorial_zero, Nat.cast_one,
      one_smul, Function.iterate_zero_apply, ScalarPart, field, add_sub_cancel_right]
    exact PreservesPolynomials.sum fun j _ =>
      (PreservesPolynomials.multiplier (hw j)).mul (PreservesPolynomials.covariant hf j)
  | succ k ih =>
    rw [iterL_succ, delta_power_lie_L, field_top f η i (delta_field f w u i), lie_smul,
      Nat.factorial_succ, Nat.cast_mul, Function.iterate_succ_apply']
    exact ScalarPart.add_left ((PreservesPolynomials.lie_L_M hf
      (isPolynomial_iterate (hw i) i k) η).smul _) (by
        have a := (ih.covariant hf i).smul ((k+1 : ℕ) : ℝ)
        rw [Derivation.map_smul, ← mul_smul] at a
        exact a)

variable {E : LieSubalgebra ℝ (EndOp n)}

theorem polynomial_scalar (hb : HasOrderBound E) (hL : L₀ pdDer f η ∈ E)
    (hf : ∀ i, IsPolynomial (f i)) (hT : field f w u ∈ E) : IsPolynomial u := by
  have hw (i) := polynomial_of_field i hb hL hT (delta_field f w u)
  apply isPolynomial_of_pure_partials
  intro i
  obtain ⟨k,hk⟩ := hb i
  refine ⟨k, IsPolynomial.of_smul (a := (k.factorial : ℝ))
    (by exact_mod_cast Nat.factorial_ne_zero k) ?_⟩
  exact (field_scalarPart hf hw η u i k).polynomial (hk _ (iterL_mem f η hL hT k))

theorem polynomial_visible_eta (hb : HasOrderBound E) (ha : Aligned E)
    (hL : L₀ pdDer f η ∈ E) (hf : ∀ i, IsPolynomial (f i))
    {i : Fin n} (hi : i.val < n-1) : IsPolynomial (pdDer i η) := by
  have h := E.lie_mem hL (ha.covariant hL hi)
  rw [lie_L_D_field] at h
  have hu := polynomial_scalar hb hL hf h
  have hsum := IsPolynomial.of_smul (by norm_num : (2⁻¹ : ℝ) ≠ 0)
    (show IsPolynomial ((2⁻¹ : ℝ) • (_ + pdDer i η)) from hu)
  have hp := IsPolynomial.sum (s := Finset.univ) fun j _ =>
    (polynomial_curvature hb ha hL i j).partial_derivative j
  simpa using hsum.sub hp

end

end MitterLean.SmoothModel
