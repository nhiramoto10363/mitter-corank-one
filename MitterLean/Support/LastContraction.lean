module

public import MitterLean.Support.Brackets
public import MitterLean.Support.Eigenline
public import MitterLean.Support.InnerContractions

@[expose] public section

/-!
# From the last contraction to curvature slopes

This module takes the bounded-order consequence for a symbol sequence as
input. SymbolEigenline handles the nonzero eigenvalue case. The remaining
case uses the orthogonal complement to the final coordinate.
-/

namespace MitterLean.LastContraction

open MvPolynomial MitterLean.SupportSymbols
open scoped BigOperators

/-! ## The explicit Hessians -/

section Hessian

variable {n : ℕ} {R : Type*} [CommRing R]

/-- `(Hess B_a)_{kl} = 1_{l ∈ S} T_{lak} + 1_{k ∈ S} T_{kal}` for `B_a = ∑_{i ∈ S} x_i ω_{ia}`,
`ω_{ia} = c_{ia} + ∑_k T_{iak} x_k`. -/
def hessB (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R) (a : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k l => (if l ∈ S then T l a k else 0) + (if k ∈ S then T k a l else 0)

/-- `(Hess F_a)_{kl} = -(2 + 1_{k ∈ S} + 1_{l ∈ S}) (Hess B_a)_{kl}` for `F_a = -(E_S + 2) B_a`. -/
def hessF (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R) (a : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k l =>
    -((2 : R) + (if k ∈ S then 1 else 0) + (if l ∈ S then 1 else 0)) * hessB S T a k l

theorem hessB_isSymm (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R) (a : Fin n) :
    (hessB S T a).IsSymm :=
  Matrix.IsSymm.ext fun k l => by
    simp only [hessB, Matrix.of_apply]
    ring

theorem hessF_isSymm (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R) (a : Fin n) :
    (hessF S T a).IsSymm :=
  Matrix.IsSymm.ext fun k l => by
    simp only [hessF, hessB, Matrix.of_apply]
    ring

private lemma pderiv_X' (l i : Fin n) :
    pderiv l (X i : MvPolynomial (Fin n) R) = C (if i = l then 1 else 0) := by
  rw [pderiv_X, Pi.single_apply]
  split_ifs <;> simp

private lemma pderiv_pderiv_term (r : R) (i m k l : Fin n) :
    pderiv k (pderiv l (C r * X i * X m : MvPolynomial (Fin n) R)) =
      C (r * ((if i = l then 1 else 0) * (if m = k then 1 else 0) +
        (if m = l then 1 else 0) * (if i = k then 1 else 0))) := by
  have h1 : pderiv l (C r * X i * X m : MvPolynomial (Fin n) R) =
      C (r * (if i = l then 1 else 0)) * X m + C (r * (if m = l then 1 else 0)) * X i := by
    rw [Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_X', pderiv_X']
    simp only [smul_eq_mul, map_mul]
    ring
  rw [h1, map_add, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C, pderiv_X',
    pderiv_X']
  simp only [smul_eq_mul, map_mul, map_add]
  ring

/-- The second derivatives of the quadratic part `q_a` are the entries of `hessB`. -/
theorem pderiv_pderiv_contractionQuad (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R)
    (a k l : Fin n) :
    pderiv k (pderiv l (contractionQuad S T a)) = C (hessB S T a k l) := by
  unfold contractionQuad
  simp only [map_sum, pderiv_pderiv_term]
  simp only [← map_sum, hessB, Matrix.of_apply]
  congr 1
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp
  · simp

/-- `B_j = ∑_{i ∈ S} c_{ij} x_i + q_j` for an affine `ω`. -/
theorem contraction_eq_linear_add_quad (S : Finset (Fin n)) (c : Fin n → Fin n → R)
    (T : Fin n → Fin n → Fin n → R) (j : Fin n) :
    contraction S (fun i l => affineEntry (c i l) (T i l)) j =
      (∑ i ∈ S, C (c i j) * X i) + contractionQuad S T j := by
  unfold contraction affineEntry contractionQuad
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, Finset.mul_sum, mul_comm (X i) (C (c i j))]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The second derivatives of `B_a = ∑_{i ∈ S} x_i ω_{ia}` (affine `ω`) are the entries of
`hessB`. -/
theorem pderiv_pderiv_contraction (S : Finset (Fin n)) (c : Fin n → Fin n → R)
    (T : Fin n → Fin n → Fin n → R) (a k l : Fin n) :
    pderiv k (pderiv l (contraction S (fun i l => affineEntry (c i l) (T i l)) a)) =
      C (hessB S T a k l) := by
  rw [contraction_eq_linear_add_quad, map_add, map_add, pderiv_pderiv_contractionQuad]
  have hlin : pderiv k (pderiv l (∑ i ∈ S, (C (c i a) : MvPolynomial (Fin n) R) * X i)) = 0 := by
    simp [map_sum, pderiv_X, Pi.single_apply, apply_ite]
  rw [hlin, zero_add]

end Hessian

/-! ## The link with `SupportBracket` -/

section K3

variable {n : ℕ} {R : Type*} [Field R] [CharZero R]

omit [CharZero R] in
/-- `SupportBracket.B` is `SupportSymbols.contraction` of the affine matrix. -/
theorem B_eq_contraction (f : Fin n → MvPolynomial (Fin n) R) (S : Finset (Fin n))
    (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (hω : ∀ i l, PolyWeyl.WeylAlgebra.ω f i l = affineEntry (c i l) (T i l)) (a : Fin n) :
    SupportBracket.B f S a = contraction S (fun i l => affineEntry (c i l) (T i l)) a := by
  unfold SupportBracket.B contraction
  exact Finset.sum_congr rfl fun i _ => by rw [hω]

omit [CharZero R] in
/-- For a drift `f` with affine `Ω`, the second derivatives of `B_a` are the entries of
`hessB`. -/
theorem pderiv_pderiv_B_of_affine (f : Fin n → MvPolynomial (Fin n) R) (S : Finset (Fin n))
    (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (hω : ∀ i l, PolyWeyl.WeylAlgebra.ω f i l = affineEntry (c i l) (T i l)) (a k l : Fin n) :
    pderiv k (pderiv l (SupportBracket.B f S a)) = C (hessB S T a k l) := by
  rw [B_eq_contraction f S c T hω, pderiv_pderiv_contraction]

omit [CharZero R] in
/-- For a drift `f` with affine `Ω`, the Hessian of the coefficient `F_a = -(E_S + 2) B_a` of
`D_a` in `K₃` is the constant matrix `hessF S T a`. -/
theorem pderiv_pderiv_F_of_affine (f : Fin n → MvPolynomial (Fin n) R) (S : Finset (Fin n))
    (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (hω : ∀ i l, PolyWeyl.WeylAlgebra.ω f i l = affineEntry (c i l) (T i l)) (a k l : Fin n) :
    pderiv k (pderiv l (SupportBracket.F f S a)) = C (hessF S T a k l) := by
  rw [SupportBracket.pderiv_pderiv_F f S a k l _ (pderiv_pderiv_B_of_affine f S c T hω a k l)]
  rfl

omit [CharZero R] in
private lemma eulerS_add (S : Finset (Fin n)) (p q : MvPolynomial (Fin n) R) :
    SupportBracket.eulerS S (p + q) = SupportBracket.eulerS S p + SupportBracket.eulerS S q := by
  simp only [SupportBracket.eulerS, map_add, mul_add, Finset.sum_add_distrib]

omit [CharZero R] in
private lemma eulerS_linear (S : Finset (Fin n)) (d : Fin n → R) :
    SupportBracket.eulerS S (∑ i ∈ S, C (d i) * X i) = ∑ i ∈ S, C (d i) * X i := by
  unfold SupportBracket.eulerS
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_sum]
  simp only [Derivation.leibniz, pderiv_C, pderiv_X', smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem j hj (fun i _ hij => by simp [hij])]
  simp [mul_comm]

/-- A homogeneous polynomial of degree 2 whose second derivatives are the constants `H_{kl}` is
`½ ξᵀHξ` (Euler's identity twice). -/
theorem eq_half_quadForm_of_isHomogeneous_two {p : MvPolynomial (Fin n) R}
    (hp : p.IsHomogeneous 2) (H : Matrix (Fin n) (Fin n) R)
    (hH : ∀ k l, pderiv k (pderiv l p) = C (H k l)) :
    p = C (2⁻¹ : R) * quadForm H := by
  have h1 : ∀ l, pderiv l p = ∑ k, X k * C (H k l) := fun l => by
    have h := (hp.pderiv (i := l)).sum_X_mul_pderiv
    rw [show 2 - 1 = 1 from rfl, one_smul] at h
    simp only [hH] at h
    exact h.symm
  have h2 := hp.sum_X_mul_pderiv
  have h3 : 2 • p = quadForm H := by
    rw [← h2]
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold quadForm
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h4 : (C (2⁻¹ : R) : MvPolynomial (Fin n) R) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin n) R) = C 2 from (map_ofNat C 2).symm, ← C_mul,
      inv_mul_cancel₀ two_ne_zero, C_1]
  rw [← h3, two_nsmul, ← two_mul, ← mul_assoc, h4, one_mul]

/-- **The coefficient `F_a` of `D_a` in `K₃` as an explicit quadratic polynomial**: for a drift
`f` with affine `Ω`, `F_a = -3 ∑_{i ∈ S} c_{ia} x_i + ½ xᵀ(Hess F_a)x`
(`F = -3 B_n⁽¹⁾ - 4 q' - 3 q''` of A4). -/
theorem F_eq_of_affine (f : Fin n → MvPolynomial (Fin n) R) (S : Finset (Fin n))
    (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (hω : ∀ i l, PolyWeyl.WeylAlgebra.ω f i l = affineEntry (c i l) (T i l)) (a : Fin n) :
    SupportBracket.F f S a =
      -((3 : R) • ∑ i ∈ S, C (c i a) * X i) + C (2⁻¹ : R) * quadForm (hessF S T a) := by
  have hq := isHomogeneous_contractionQuad S T a
  have hsplit : SupportBracket.F f S a = -((3 : R) • ∑ i ∈ S, C (c i a) * X i) +
      -(SupportBracket.eulerS S (contractionQuad S T a) + (2 : R) • contractionQuad S T a) := by
    unfold SupportBracket.F
    rw [B_eq_contraction f S c T hω, contraction_eq_linear_add_quad, eulerS_add, eulerS_linear]
    module
  have hhom : (-(SupportBracket.eulerS S (contractionQuad S T a) +
      (2 : R) • contractionQuad S T a)).IsHomogeneous 2 := by
    refine ((IsHomogeneous.sum _ _ _ fun i _ => ?_).add ?_).neg
    · exact (isHomogeneous_X R i).mul (hq.pderiv (i := i))
    · rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C (Fin n) (2 : R)).mul hq
  have hlin : ∀ k l, pderiv k (pderiv l
      (-((3 : R) • ∑ i ∈ S, (C (c i a) : MvPolynomial (Fin n) R) * X i))) = 0 := by
    intro k l
    simp [map_sum, smul_eq_C_mul, pderiv_X, Pi.single_apply, apply_ite]
  rw [hsplit]
  congr 1
  refine eq_half_quadForm_of_isHomogeneous_two hhom _ fun k l => ?_
  have h := pderiv_pderiv_F_of_affine f S c T hω a k l
  rw [hsplit, map_add, map_add, hlin, zero_add] at h
  exact h

/-- In the phase-space variables: `F_a(x)` is `SupportSymbols.quadPoly 0 b (Hess F_a)` with
`b_i = -3 c_{ia}` for `i ∈ S` and `b_i = 0` otherwise.  So `SupportSymbols.symbolU 0 b (hessF S T a) a`
is `F_a(x) ξ_a`, the first-order symbol of `K₃ = F_a D_a + ψ`, and
`SupportSymbols.phaseSymbolSeq 0 b (hessF S T a) a` is the sequence of iterated Poisson brackets
starting from it. -/
theorem rename_F_eq_quadPoly (f : Fin n → MvPolynomial (Fin n) R) (S : Finset (Fin n))
    (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (hω : ∀ i l, PolyWeyl.WeylAlgebra.ω f i l = affineEntry (c i l) (T i l)) (a : Fin n) :
    rename Sum.inl (SupportBracket.F f S a) =
      quadPoly 0 (fun i => if i ∈ S then -3 * c i a else 0) (hessF S T a) := by
  rw [F_eq_of_affine f S c T hω]
  unfold quadPoly quadForm
  simp only [map_add, map_neg, map_mul, map_sum, rename_C, rename_X, smul_eq_C_mul, map_zero,
    zero_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_filter_add_sum_filter_not
    Finset.univ (· ∈ S)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ S))
    (fun i hi => by simp [(Finset.mem_filter.mp hi).2]), add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [hi, ite_true, map_mul, map_neg]
  have h3 : (C 3 : MvPolynomial (Fin n ⊕ Fin n) R) = 3 := map_ofNat C 3
  rw [h3]
  ring

omit [CharZero R] in
private lemma eq_zero_of_isHomogeneous_one {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous 1)
    (h : ∀ k, pderiv k p = 0) : p = 0 := by
  have hE := hp.sum_X_mul_pderiv
  simp only [h, mul_zero, Finset.sum_const_zero, one_smul] at hE
  exact hE.symm

/-- `q_a = 0 ⟺ Hess B_a = 0`. -/
theorem contractionQuad_eq_zero_iff_hessB (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R)
    (a : Fin n) : contractionQuad S T a = 0 ↔ hessB S T a = 0 := by
  constructor
  · intro hq
    ext k l
    have h := pderiv_pderiv_contractionQuad S T a k l
    rw [hq, map_zero, map_zero] at h
    exact (C_injective (Fin n) R (h.symm.trans (map_zero C).symm))
  · intro hH
    have hq := isHomogeneous_contractionQuad S T a
    have h1 : ∀ l, pderiv l (contractionQuad S T a) = 0 := fun l =>
      eq_zero_of_isHomogeneous_one (hq.pderiv (i := l)) fun k => by
        rw [pderiv_pderiv_contractionQuad, hH, Matrix.zero_apply, map_zero]
    have hE := hq.sum_X_mul_pderiv
    simp only [h1, mul_zero, Finset.sum_const_zero] at hE
    have h2 : (2 : MvPolynomial (Fin n) R) * contractionQuad S T a = 0 := by
      rw [hE]; simp [two_mul]
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- `Hess F_a = 0 ⟺ Hess B_a = 0` for the explicit matrices. -/
theorem hessF_eq_zero_iff_hessB (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → R)
    (a : Fin n) : hessF S T a = 0 ↔ hessB S T a = 0 := by
  have hne : ∀ k l : Fin n,
      -((2 : R) + (if k ∈ S then 1 else 0) + (if l ∈ S then 1 else 0)) ≠ 0 := by
    intro k l
    split_ifs <;> norm_num
  constructor
  · intro h
    ext k l
    have hkl := congrFun (congrFun h k) l
    simp only [hessF, Matrix.of_apply, Matrix.zero_apply] at hkl
    exact (mul_eq_zero.mp hkl).resolve_left (hne k l)
  · intro h
    ext k l
    simp only [hessF, Matrix.of_apply, h, Matrix.zero_apply, mul_zero]

/-- **`Hess F_a = 0 ⟺ q_a = 0`** (the line `H = 0 ⟺ F⁽²⁾ = 0 ⟺ q_n = 0` of A4). -/
theorem hessF_eq_zero_iff_contractionQuad (S : Finset (Fin n))
    (T : Fin n → Fin n → Fin n → R) (a : Fin n) :
    hessF S T a = 0 ↔ contractionQuad S T a = 0 :=
  (hessF_eq_zero_iff_hessB S T a).trans (contractionQuad_eq_zero_iff_hessB S T a).symm

/-- The same for the coefficient `F_a` of `D_a` in `K₃` of a drift `f` with affine `Ω`: all
second derivatives of `F_a` vanish iff the quadratic part of `B_a` vanishes.  Uses
`SupportBracket.hessF_eq_zero_iff`. -/
theorem hess_F_eq_zero_iff_tail_quad (f : Fin n → MvPolynomial (Fin n) R) (S : Finset (Fin n))
    (c : Fin n → Fin n → R) (T : Fin n → Fin n → Fin n → R)
    (hω : ∀ i l, PolyWeyl.WeylAlgebra.ω f i l = affineEntry (c i l) (T i l)) (a : Fin n) :
    (∀ k l, pderiv k (pderiv l (SupportBracket.F f S a)) = 0) ↔
      homogeneousComponent 2 (contraction S (fun i l => affineEntry (c i l) (T i l)) a) = 0 := by
  rw [SupportBracket.hessF_eq_zero_iff f S a
      (fun k l => ⟨_, pderiv_pderiv_B_of_affine f S c T hω a k l⟩),
    homogeneousComponent_two_contraction, contractionQuad_eq_zero_iff_hessB]
  constructor
  · intro h
    ext k l
    have hkl := h k l
    rw [pderiv_pderiv_B_of_affine f S c T hω] at hkl
    exact C_injective (Fin n) R (hkl.trans (map_zero C).symm)
  · intro h k l
    rw [pderiv_pderiv_B_of_affine f S c T hω, h, Matrix.zero_apply, map_zero]

end K3

/-! ## From `q_a ≠ 0` to the nonzero symbol sequence (over `ℝ`) -/

section Symbols

variable {n : ℕ}

/-- **A4, symbol level.**  If the quadratic part `q_a` of `B_a` is not zero, every candidate
symbol `w_m` (`m = k + 2`) built from `H = Hess F_a` is nonzero. -/
theorem tail_wSeq_ne_zero (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → ℝ) (a : Fin n)
    (hq : contractionQuad S T a ≠ 0) (k : ℕ) :
    SymbolEigenline.wSeq (hessF S T a) a k ≠ 0 :=
  SymbolEigenline.wSeq_ne_zero (hessF_isSymm S T a)
    (fun h => hq ((hessF_eq_zero_iff_contractionQuad S T a).mp h)) a k

/-- If `q_a ≠ 0`, the candidate symbols `w_2, w_3, …` built from `Hess F_a` are linearly
independent. -/
theorem tail_wSeq_linearIndependent (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → ℝ)
    (a : Fin n) (hq : contractionQuad S T a ≠ 0) :
    LinearIndependent ℝ (SymbolEigenline.wSeq (hessF S T a) a) :=
  SymbolEigenline.wSeq_linearIndependent (hessF_isSymm S T a)
    (fun h => hq ((hessF_eq_zero_iff_contractionQuad S T a).mp h)) a

/-- The same for `SupportSymbols.symbolSeq`. -/
theorem tail_symbolSeq_linearIndependent (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → ℝ)
    (a : Fin n) (hq : contractionQuad S T a ≠ 0) :
    LinearIndependent ℝ (SupportSymbols.symbolSeq (hessF S T a) a) :=
  SymbolEigenline.symbolSeq_linearIndependent_of_ne_zero (hessF_isSymm S T a)
    (fun h => hq ((hessF_eq_zero_iff_contractionQuad S T a).mp h)) a

/-- The same for the phase-space sequence (iterated Poisson brackets starting from
`p_U = F(x) ξ_a`, `F = quadPoly f0 b (Hess F_a)`): every term is nonzero. -/
theorem tail_phaseSymbolSeq_ne_zero (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → ℝ)
    (a : Fin n) (hq : contractionQuad S T a ≠ 0) (f0 : ℝ) (b : Fin n → ℝ) (k : ℕ) :
    SupportSymbols.phaseSymbolSeq f0 b (hessF S T a) a k ≠ 0 :=
  SymbolEigenline.phaseSymbolSeq_ne_zero_of_ne_zero f0 b (hessF_isSymm S T a)
    (fun h => hq ((hessF_eq_zero_iff_contractionQuad S T a).mp h)) a k

/-- The phase-space sequence is linearly independent. -/
theorem tail_phaseSymbolSeq_linearIndependent (S : Finset (Fin n))
    (T : Fin n → Fin n → Fin n → ℝ) (a : Fin n) (hq : contractionQuad S T a ≠ 0) (f0 : ℝ)
    (b : Fin n → ℝ) :
    LinearIndependent ℝ (SupportSymbols.phaseSymbolSeq f0 b (hessF S T a) a) :=
  SymbolEigenline.phaseSymbolSeq_linearIndependent_of_ne_zero f0 b (hessF_isSymm S T a)
    (fun h => hq ((hessF_eq_zero_iff_contractionQuad S T a).mp h)) a

/-- Contrapositive: if some candidate symbol built from `Hess F_a` vanishes, then `q_a = 0`
(equation (7) of A4). -/
theorem tail_quad_zero_of_symbol_vanish (S : Finset (Fin n)) (T : Fin n → Fin n → Fin n → ℝ)
    (a : Fin n) (h : ∃ k, SymbolEigenline.wSeq (hessF S T a) a k = 0) :
    contractionQuad S T a = 0 := by
  by_contra hq
  obtain ⟨k, hk⟩ := h
  exact tail_wSeq_ne_zero S T a hq k hk

/-- **A3–A5 with the symbol sequence in place of `h_tail`.**  For an affine, antisymmetric `ω`
with the cyclic condition and `|Sᶜ| ≤ 1`: if (3) holds for the visible `j ∈ S` and, for each
tail index `j ∉ S`, some candidate symbol `w_m` built from `Hess F_j` vanishes, then all slopes
vanish and `Ω` is constant.  The hypothesis `h_sym` is what the symbol lift and `dim E < ∞`
give in the original proof; those two steps are inputs to this lemma. -/
theorem affine_omega_constant_of_visible_cubic_and_symbol_vanish
    (S : Finset (Fin n)) (c : Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ)
    (h_antisym : ∀ i j, affineEntry (c i j) (T i j) = -affineEntry (c j i) (T j i))
    (h_cyclic : ∀ i j k,
      pderiv k (affineEntry (c i j) (T i j)) +
      pderiv i (affineEntry (c j k) (T j k)) +
      pderiv j (affineEntry (c k i) (T k i)) = 0)
    (h_cubic : ∀ j ∈ S, ∑ b ∈ S,
      homogeneousComponent 2 (contraction S (fun i l => affineEntry (c i l) (T i l)) b) *
        pderiv b (homogeneousComponent 2
          (contraction S (fun i l => affineEntry (c i l) (T i l)) j)) = 0)
    (h_sym : ∀ j ∉ S, ∃ k, SymbolEigenline.wSeq (hessF S T j) j k = 0)
    (h_comp : (Finset.univ \ S).card ≤ 1) :
    (∀ i j k, T i j k = 0) ∧ (∀ i j, affineEntry (c i j) (T i j) = C (c i j)) :=
  InnerContractions.affine_omega_constant_of_visible_cubic_and_tail S c T h_antisym h_cyclic h_cubic
    (fun j hj => by
      rw [homogeneousComponent_two_contraction]
      exact tail_quad_zero_of_symbol_vanish S T j (h_sym j hj))
    h_comp

end Symbols

/-! ## Non-vacuity -/

section Example

/-- Slopes of `ω_{01} = x_0`, `ω_{10} = -x_0` for `n = 2` over `ℝ` (the example of
`InnerContractions.visible_only_not_sufficient`). -/
def exT : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j k =>
  if k = 0 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0) else 0

/-- `n = 2`, `S = {0}`, tail index `1`, `ω_{01} = x_0`: `q_1 = x_0² ≠ 0`,
`(Hess F_1)_{00} = -8`, and every candidate symbol is nonzero.  So the hypothesis `q_a ≠ 0` of
`tail_wSeq_ne_zero` can hold, and `h_sym` fails for this `ω` (whose `Ω` is not constant). -/
theorem ex_tail_symbols :
    contractionQuad ({0} : Finset (Fin 2)) exT 1 ≠ 0 ∧
    hessF ({0} : Finset (Fin 2)) exT 1 0 0 = -8 ∧
    ∀ k, SymbolEigenline.wSeq (hessF ({0} : Finset (Fin 2)) exT 1) 1 k ≠ 0 := by
  have hq1 : contractionQuad ({0} : Finset (Fin 2)) exT 1 = X 0 * X 0 := by
    simp [contractionQuad, exT, Fin.sum_univ_two]
  have hne : contractionQuad ({0} : Finset (Fin 2)) exT 1 ≠ 0 := by
    rw [hq1]
    exact mul_ne_zero (X_ne_zero 0) (X_ne_zero 0)
  refine ⟨hne, ?_, tail_wSeq_ne_zero _ _ _ hne⟩
  simp [hessF, hessB, exT]
  norm_num

end Example

end MitterLean.LastContraction
