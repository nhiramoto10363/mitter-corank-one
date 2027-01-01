module

public import MitterLean.Operators.PolyWeyl
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Quadratic coefficients of multipliers

Visible covariant derivatives differentiate multipliers. When all linear
multipliers are visible, a quadratic multiplier has no term mixing a
visible coordinate and the last coordinate.
-/

open scoped BigOperators

namespace MitterLean.PolyWeyl.WeylAlgebra

open MvPolynomial

private theorem pderiv_quadratic {n : ℕ} (i : Fin n) (c : ℝ) (b : Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) (hA : ∀ j k, A j k = A k j) :
    pderiv i ((C c + ∑ j, C (b j) * X j) +
      ∑ j, ∑ k, C (A j k) * (X j * X k)) =
      C (b i) + (2 : ℝ) • ∑ j, C (A i j) * X j := by
  classical
  simp only [map_add, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add,
    pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k =>
    C (A j k) * ((if j = i then 1 else 0) * X k))]
  simp [hA, two_smul]

/-- JSSC Lemma 3.2 in the polynomial model, with the degree bound supplied
by the displayed quadratic-affine form of the multiplier. -/
theorem cross_eq_zero_of_linear_space {n r : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {η : MvPolynomial (Fin n) ℝ} {E : LieSubalgebra ℝ (WeylAlgebra (Fin n) ℝ)}
    (hL : L₀ f η ∈ E)
    (hX : ∀ i : Fin n, i.val < r → M (X i : MvPolynomial (Fin n) ℝ) ∈ E)
    (hspan : ∀ p : MvPolynomial (Fin n) ℝ, p.IsHomogeneous 1 → M p ∈ E →
      p ∈ Submodule.span ℝ (X '' {i : Fin n | i.val < r}))
    (c : ℝ) (b : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (hA : ∀ j k, A j k = A k j)
    (hφ : M ((C c + ∑ j, C (b j) * X j) +
      ∑ j, ∑ k, C (A j k) * (X j * X k)) ∈ E)
    (i j : Fin n) (hi : i.val < r) (hj : r ≤ j.val) :
    A i j = 0 := by
  classical
  have hd := E.lie_mem (D_mem_of_X_mem hL (hX i hi)) hφ
  rw [lie_D_M, pderiv_quadratic i c b A hA, M_add] at hd
  have hc : M (C (b i) : MvPolynomial (Fin n) ℝ) ∈ E := by
    rw [M_C, Algebra.algebraMap_eq_smul_one]
    exact E.smul_mem (b i) (one_mem_of_X_mem hL (hX i hi))
  have hlin := E.sub_mem hd hc
  rw [add_sub_cancel_left] at hlin
  let row : MvPolynomial (Fin n) ℝ := ∑ k, C (A i k) * X k
  have hrow : M row ∈ E := by
    have hhalf := E.smul_mem (2⁻¹ : ℝ) hlin
    rw [← M_smul, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hhalf
    exact hhalf
  have hh : row.IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro k _
    simpa using (isHomogeneous_C _ (A i k)).mul (isHomogeneous_X (R := ℝ) k)
  let point : Fin n → ℝ := fun k => if k = j then 1 else 0
  have hker : Submodule.span ℝ (X '' {k : Fin n | k.val < r}) ≤
      LinearMap.ker (aeval point).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    have hne : k ≠ j := fun h => (not_lt_of_ge hj) (h ▸ hk)
    simp [point, hne]
  have hz : aeval point row = 0 := hker (hspan row hh hrow)
  simpa [row, point, map_sum, mul_ite] using hz

private theorem single_add_single_eq_iff {n : ℕ} (a b i j : Fin n) :
    Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single i 1 + Finsupp.single j 1 ↔
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  classical
  constructor
  · intro h
    have hm : a = i ∨ a = j := by
      have he := congrArg Finsupp.toMultiset h
      simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul] at he
      have ha : a ∈ ({i} : Multiset (Fin n)) + {j} := by
        rw [← he]
        simp
      simpa only [Multiset.mem_add, Multiset.mem_singleton] using ha
    rcases hm with rfl | rfl
    · left
      exact ⟨rfl, Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0)
        (add_left_cancel h)⟩
    · right
      rw [add_comm (Finsupp.single i 1)] at h
      exact ⟨rfl, Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0)
        (add_left_cancel h)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

/-- The symmetric quadratic matrix is read from the coefficients of the degree-two monomials. -/
noncomputable def quadraticCoeff {n : ℕ} (φ : MvPolynomial (Fin n) ℝ) (i j : Fin n) : ℝ :=
  φ.coeff (Finsupp.single i 1 + Finsupp.single j 1) / (if i = j then 1 else 2)

theorem quadraticCoeff_symm {n : ℕ} (φ : MvPolynomial (Fin n) ℝ) (i j : Fin n) :
    quadraticCoeff φ i j = quadraticCoeff φ j i := by
  simp only [quadraticCoeff, add_comm (Finsupp.single i 1), eq_comm (a := i)]

/-- Coefficient expansion of a polynomial of total degree at most two, using a symmetric
quadratic matrix. An off-diagonal coefficient is divided by two because both orders occur. -/
theorem quadratic_affine_of_totalDegree_le_two {n : ℕ} {φ : MvPolynomial (Fin n) ℝ}
    (hdeg : φ.totalDegree ≤ 2) :
    φ = (C (φ.coeff 0) + ∑ i, C (φ.coeff (Finsupp.single i 1)) * X i) +
      ∑ i, ∑ j, C (quadraticCoeff φ i j) * (X i * X j) := by
  classical
  ext d
  have coeffAdd (p q : MvPolynomial (Fin n) ℝ) :
      (p + q).coeff d = p.coeff d + q.coeff d := rfl
  simp only [coeffAdd, coeff_sum, X, monomial_mul_monomial, mul_one,
    C_mul_monomial, coeff_monomial, coeff_C]
  let w (m : Fin n →₀ ℕ) : ℕ := m.toMultiset.card
  have w0 : w 0 = 0 := by simp [w]
  have w1 (i : Fin n) : w (Finsupp.single i 1) = 1 := by
    simp [w]
  have w2 (i j : Fin n) : w (Finsupp.single i 1 + Finsupp.single j 1) = 2 := by
    change (Finsupp.toMultiset (_ + _)).card = 2
    rw [Finsupp.toMultiset_add, Multiset.card_add]
    exact congrArg₂ (· + ·) (w1 i) (w1 j)
  have different {a b} (h : w a ≠ w b) : a ≠ b := fun e => h (congrArg w e)
  rcases (show w d = 0 ∨ w d = 1 ∨ w d = 2 ∨ 2 < w d by omega) with hz | ho | ht | hg
  · have hd : d = 0 := by
      apply Multiset.toFinsupp.symm.injective
      rw [Multiset.toFinsupp_symm_apply, Multiset.toFinsupp_symm_apply, Finsupp.toMultiset_zero]
      exact Multiset.card_eq_zero.mp hz
    subst d
    have h1 (i : Fin n) : Finsupp.single i 1 ≠ 0 := different (by rw [w1 i, w0]; decide)
    have h2 (i j : Fin n) : Finsupp.single i 1 + Finsupp.single j 1 ≠ 0 :=
      different (by rw [w2 i j, w0]; decide)
    simp [h1, h2]
  · have hd : ∃ i, d = Finsupp.single i 1 := Finsupp.sum_eq_one_iff d |>.mp
      (by simpa [w, Finsupp.card_toMultiset, Function.id_def] using ho)
    obtain ⟨i, rfl⟩ := hd
    have h0 : 0 ≠ Finsupp.single i 1 := different (by rw [w0, w1 i]; decide)
    have h2 (a b : Fin n) : Finsupp.single a 1 + Finsupp.single b 1 ≠ Finsupp.single i 1 :=
      different (by rw [w2 a b, w1 i]; decide)
    simp [h0, h2, Finsupp.single_left_inj, Finset.sum_ite_eq']
  · obtain ⟨i, j, he⟩ := Multiset.card_eq_two.mp ht
    have hd : d = Finsupp.single i 1 + Finsupp.single j 1 := by
      simpa [← Multiset.singleton_add, Multiset.toFinsupp_add] using
        (Finsupp.toMultiset_eq_iff.mp he)
    subst d
    have h0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 + Finsupp.single j 1 :=
      different (by rw [w0, w2 i j]; decide)
    have h1 (a : Fin n) : Finsupp.single a 1 ≠ Finsupp.single i 1 + Finsupp.single j 1 :=
      different (by rw [w1 a, w2 i j]; decide)
    simp only [h0, h1, ite_false, Finset.sum_const_zero, zero_add, single_add_single_eq_iff]
    by_cases hij : i = j
    · subst j
      simp [ite_and, Finset.sum_ite_irrel, quadraticCoeff]
    · have split (a b : Fin n) :
          (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then quadraticCoeff φ a b else 0) =
            (if a = i ∧ b = j then quadraticCoeff φ a b else 0) +
            (if a = j ∧ b = i then quadraticCoeff φ a b else 0) := by
        by_cases h : a = i ∧ b = j
        · obtain ⟨rfl, rfl⟩ := h
          simp [hij]
        · simp [h]
      simp only [split, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel,
        Fintype.sum_ite_eq', Finset.sum_const_zero]
      rw [quadraticCoeff_symm φ j i]
      simp [quadraticCoeff, hij]
  · have hp : φ.coeff d = 0 := coeff_eq_zero_of_totalDegree_lt
      (show φ.totalDegree < d.sum (fun _ e => e) by
        rw [← show w d = d.sum (fun _ e => e) from Finsupp.card_toMultiset d]
        omega)
    have h0 := different (by rw [w0]; omega : w 0 ≠ w d)
    have h1 (i : Fin n) := different (by rw [w1]; omega : w (Finsupp.single i 1) ≠ w d)
    have h2 (i j : Fin n) := different (by rw [w2]; omega :
      w (Finsupp.single i 1 + Finsupp.single j 1) ≠ w d)
    simp [hp, h0, h1, h2]

/-- The polynomial degree bound supplied by finite dimensionality. -/
theorem totalDegree_le_two_of_finite {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {η φ : MvPolynomial (Fin n) ℝ} {E : LieSubalgebra ℝ (WeylAlgebra (Fin n) ℝ)}
    [hFin : Module.Finite ℝ E] (hL : L₀ f η ∈ E) (hφ : M φ ∈ E) :
    φ.totalDegree ≤ 2 := by
  by_contra h
  exact polynomial_ocone_infinite_dim hL hφ (by omega) hFin

/-- JSSC Lemma 3.2 for arbitrary polynomial multipliers in a finite-dimensional
Lie subalgebra with normalized visible coordinates. -/
theorem cross_coeff_eq_zero_of_linear_space {n r : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {η φ : MvPolynomial (Fin n) ℝ} {E : LieSubalgebra ℝ (WeylAlgebra (Fin n) ℝ)}
    [Module.Finite ℝ E] (hL : L₀ f η ∈ E)
    (hX : ∀ i : Fin n, i.val < r → M (X i : MvPolynomial (Fin n) ℝ) ∈ E)
    (hspan : ∀ p : MvPolynomial (Fin n) ℝ, p.IsHomogeneous 1 → M p ∈ E →
      p ∈ Submodule.span ℝ (X '' {i : Fin n | i.val < r}))
    (hφ : M φ ∈ E) (i j : Fin n) (hi : i.val < r) (hj : r ≤ j.val) :
    φ.coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
  have hform := quadratic_affine_of_totalDegree_le_two (totalDegree_le_two_of_finite hL hφ)
  have hmem := hφ
  rw [hform] at hmem
  have hzero := cross_eq_zero_of_linear_space hL hX hspan (φ.coeff 0)
    (fun k => φ.coeff (Finsupp.single k 1)) (quadraticCoeff φ) (quadraticCoeff_symm φ) hmem
    i j hi hj
  have hij : i ≠ j := fun e => (not_lt_of_ge hj) (e ▸ hi)
  simpa [quadraticCoeff, hij] using hzero

end MitterLean.PolyWeyl.WeylAlgebra
