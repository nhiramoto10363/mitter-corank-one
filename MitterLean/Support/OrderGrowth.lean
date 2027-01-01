module

public import MitterLean.Operators.SymbolTransport
public import MitterLean.Support.LastContraction

@[expose] public section

/-!
# From the last contraction to unbounded order

Lift growth of the momentum polynomials to a sequence of iterated
commutators. Their exact differential orders force the remaining
quadratic contraction to vanish in a finite-dimensional algebra.
-/

namespace MitterLean.QuadraticWeylGrowth

open MvPolynomial SupportSymbols PolyWeyl.WeylAlgebra

noncomputable section

variable {n : ℕ}

abbrev Op (n : ℕ) := PolyWeyl.WeylAlgebra (Fin n) ℝ

/-- The operator sequence starting at `W₂ = [L₀,[L₀,K₃]]`. -/
def iterates (L K₃ : Op n) : ℕ → Op n
  | 0 => ⁅L, ⁅L,K₃⁆⁆
  | j + 1 => ⁅iterates L K₃ j, ⁅L,K₃⁆⁆

private theorem transport_eq (p : PhasePoly n ℝ) :
    symbolTransport p = poissonBracket symbolL0 p := by
  simp [symbolTransport_apply, poissonBracket, pderiv_inr_symbolL0, pderiv_inl_symbolL0]

variable (f : Fin n → MvPolynomial (Fin n) ℝ) (η : MvPolynomial (Fin n) ℝ)

private theorem iterate_symbol (K₃ : Op n) (hK : opOrder K₃ ≤ 1)
    (p : ℕ → PhasePoly n ℝ) (w : PhasePoly n ℝ)
    (hw : poissonBracket symbolL0 (orderSymbol 1 K₃) = w)
    (hseed : poissonBracket symbolL0 w = p 0)
    (hstep : ∀ j, poissonBracket (p j) w = p (j + 1)) (j : ℕ) :
    opOrder (iterates (L₀ f η) K₃ j) ≤ j + 3 ∧
      orderSymbol (j + 3) (iterates (L₀ f η) K₃ j) = p j := by
  obtain ⟨hW, hsW⟩ := orderSymbol_lie_L₀ f η K₃ 1 hK
  rw [transport_eq, hw] at hsW
  induction j with
  | zero =>
    obtain ⟨ho, hs⟩ := orderSymbol_lie_L₀ f η _ 2 hW
    exact ⟨ho, by rw [iterates, hs, transport_eq, hsW, hseed]⟩
  | succ j ih =>
    obtain ⟨ho, hs⟩ := orderSymbol_lie ih.1 hW
    rw [show j + 3 + (1 + 1) - 1 = j + 1 + 3 by omega] at ho hs
    change _ = poissonBracket _ _ at hs
    rw [ih.2, hsW, hstep] at hs
    exact ⟨ho, hs⟩

private theorem not_finite_of_iterates (L K₃ : Op n) (E : LieSubalgebra ℝ (Op n))
    (hL : L ∈ E) (hK : K₃ ∈ E)
    (horder : ∀ j, opOrder (iterates L K₃ j) = j + 3) : ¬ Module.Finite ℝ E := by
  apply not_finite_of_strictMono_opOrder (E := E.toSubmodule) (iterates L K₃)
  · intro j
    have hW : ⁅L,K₃⁆ ∈ E := E.lie_mem hL hK
    induction j with
    | zero => exact E.lie_mem hL hW
    | succ j ih => exact E.lie_mem ih hW
  · intro j hz
    have h := horder j
    have hzero : opOrder (0 : Op n) = 0 := by
      simpa only [M_zero] using opOrder_M (0 : MvPolynomial (Fin n) ℝ)
    rw [hz, hzero] at h
    omega
  · intro i j hij
    simpa only [horder] using Nat.add_lt_add_right hij 3

namespace LastContraction

open MitterLean.LastContraction SupportBracket

variable (S : Finset (Fin n)) (a : Fin n)
variable (c : Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ)

/-- The tail operator from equation (5), as identified by `K3_of_const_tail`. -/
def tailK3 : Op n := M (F f S a) * D f a + M (psi f η S)

/-- A4: the nonzero quadratic tail gives strict differential order at every step. -/
theorem tail_iterate_exact_order
    (hω : ∀ i l, ω f i l = affineEntry (c i l) (T i l))
    (hq : contractionQuad S T a ≠ 0) (j : ℕ) :
    opOrder (iterates (L₀ f η) (tailK3 f η S a) j) = j + 3 ∧
      orderSymbol (j + 3) (iterates (L₀ f η) (tailK3 f η S a) j) =
        phaseSymbolSeq 0 (fun i => if i ∈ S then -3 * c i a else 0) (hessF S T a) a j := by
  let b : Fin n → ℝ := fun i => if i ∈ S then -3 * c i a else 0
  obtain ⟨hK, hs⟩ := orderSymbol_covariantVectorField f (F f S a) (psi f η S) a
  rw [rename_F_eq_quadPoly f S c T hω] at hs
  obtain ⟨ho, hsym⟩ := iterate_symbol f η (tailK3 f η S a) hK
    (phaseSymbolSeq 0 b (hessF S T a) a) (phaseW1 0 b (hessF S T a) a)
    (by rw [tailK3, hs]; rfl) rfl (fun _ => rfl) j
  refine ⟨opOrder_eq_of_orderSymbol_ne_zero ho ?_, hsym⟩
  rw [hsym]
  exact tail_phaseSymbolSeq_ne_zero S T a hq 0 b j

/-- A4: finite dimensionality excludes a nonzero quadratic tail. -/
theorem tail_iterate_not_finite
    (hω : ∀ i l, ω f i l = affineEntry (c i l) (T i l))
    (ha : Sᶜ = {a}) (hconst : ∀ j ∈ S, ∀ i ∈ S, ∃ r : ℝ, ω f i j = C r)
    (hq : contractionQuad S T a ≠ 0)
    (E : LieSubalgebra ℝ (Op n)) (hL : L₀ f η ∈ E)
    (hp : M (∑ i ∈ S, (X i : MvPolynomial (Fin n) ℝ) ^ 2) ∈ E)
    (h1 : (1 : Op n) ∈ E) : ¬ Module.Finite ℝ E :=
  not_finite_of_iterates _ _ E hL (K3_mem f η S a ha hconst hL hp h1)
    (fun j => (tail_iterate_exact_order f η S a c T hω hq j).1)

/-- Under A4's hypotheses, the quadratic tail vanishes in finite dimension. -/
theorem tail_quad_zero_of_finite
    (hω : ∀ i l, ω f i l = affineEntry (c i l) (T i l))
    (ha : Sᶜ = {a}) (hconst : ∀ j ∈ S, ∀ i ∈ S, ∃ r : ℝ, ω f i j = C r)
    (E : LieSubalgebra ℝ (Op n)) (hL : L₀ f η ∈ E)
    (hp : M (∑ i ∈ S, (X i : MvPolynomial (Fin n) ℝ) ^ 2) ∈ E)
    (h1 : (1 : Op n) ∈ E) (hfin : Module.Finite ℝ E) : contractionQuad S T a = 0 := by
  by_contra hq
  exact tail_iterate_not_finite f η S a c T hω ha hconst hq E hL hp h1 hfin

end LastContraction

end

end MitterLean.QuadraticWeylGrowth
