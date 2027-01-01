module

public import MitterLean.Support.SlopeIdentities
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Aligning a contraction of the slope tensor

An orthogonal change of basis puts a nonzero contraction on the first
axis. Skew symmetry and the sum of squares in Section 4.1 then force the
contraction, and finally the entire tensor, to vanish.
-/

namespace MitterLean.AlignedBasis

open SlopeIdentities
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {m : ℕ}

abbrev Slope (m : ℕ) := Fin m → Fin m → Fin m → ℝ
abbrev Coordinates (m : ℕ) := Fin m → Fin m → ℝ

/-- The columns of the square change-of-basis matrix are orthonormal. -/
def Orthogonal (O : Coordinates m) : Prop :=
  ∀ a k, ∑ j, O j a * O j k = if a = k then 1 else 0

/-- Rows of `O` are the new basis vectors in the old coordinates. -/
def transform (O : Coordinates m) (T : Slope m) : Slope m :=
  fun a b k => ∑ x, ∑ y, ∑ z, O a x * O b y * O k z * T x y z

theorem transform_skew (O : Coordinates m) {T : Slope m}
    (hT : ∀ a b k, T a b k = -T b a k) (a b k : Fin m) :
    transform O T a b k = -transform O T b a k := by
  unfold transform
  rw [Finset.sum_comm (f := fun x y => ∑ z, O a x * O b y * O k z * T x y z)]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro z _
  rw [hT x y z]
  ring

theorem contraction_transform {O : Coordinates m} (hO : Orthogonal O) (T : Slope m)
    (l : Fin m) : contraction (transform O T) l = ∑ y, O l y * contraction T y := by
  classical
  unfold Orthogonal at hO
  unfold contraction transform
  calc
    _ = ∑ j, ∑ x, ∑ y, ∑ z, (O j x * O j z) * (O l y * T x y z) := by
      congr! 4
      ring
    _ = ∑ x, ∑ y, ∑ z, ∑ j, (O j x * O j z) * (O l y * T x y z) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [← Finset.sum_mul, hO, ite_mul, one_mul, zero_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

private theorem identity_orthogonal (m : ℕ) :
    Orthogonal (fun (a b : Fin m) => if a = b then 1 else 0) := by
  classical
  intro a k
  simp [eq_comm]

private theorem transform_identity (T : Slope m) :
    transform (fun a b => if a = b then 1 else 0) T = T := by
  classical
  funext a b k
  simp [transform, ite_mul, mul_ite]

/-- A nonzero vector can be normalized and included in an orthonormal basis. -/
theorem exists_aligned_orthogonal (v : EuclideanSpace ℝ (Fin m)) (hv : v ≠ 0) :
    ∃ (O : Coordinates m) (i : Fin m), Orthogonal O ∧
      (∀ k, O i k = ‖v‖⁻¹ * v k) ∧
      ∀ l, (∑ k, O l k * v k) = if l = i then ‖v‖ else 0 := by
  classical
  let w := ‖v‖⁻¹ • v
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hn]
  have ho : Orthonormal ℝ ((↑) : ({w} : Set (EuclideanSpace ℝ (Fin m))) → EuclideanSpace ℝ (Fin m)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a = w := ha
    have hb' : b = w := hb
    subst a
    subst b
    simp [hw]
  obtain ⟨s, B, hs, hB⟩ := ho.exists_orthonormalBasis_extension
  have hcard : Fintype.card ↥s = Fintype.card (Fin m) := by
    rw [← Module.finrank_eq_card_basis B.toBasis, finrank_euclideanSpace_fin, Fintype.card_fin]
  let e := Fintype.equivOfCardEq hcard
  let C := B.reindex e
  let i := e ⟨w, hs (Set.mem_singleton w)⟩
  have hi : C i = w := by simp [C, i, hB]
  refine ⟨fun l k => C l k, i, ?_, ?_, ?_⟩
  · intro a k
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply, eq_comm] using
      C.sum_inner_mul_inner (EuclideanSpace.single a 1) (EuclideanSpace.single k 1)
  · intro k
    change C i k = _
    rw [hi]
    rfl
  · intro l
    have hinner : ⟪C l, C i⟫ = if l = i then 1 else 0 :=
      (orthonormal_iff_ite.mp C.orthonormal) l i
    have hv' : v = ‖v‖ • C i := by
      rw [hi]
      change v = ‖v‖ • (‖v‖⁻¹ • v)
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    have h := calc
      ⟪C l, v⟫ = ‖v‖ * ⟪C l, C i⟫ := by
        nth_rw 1 [hv']
        rw [real_inner_smul_right]
      _ = if l = i then ‖v‖ else 0 := by simp [hinner, mul_ite]
    simpa only [PiLp.inner_apply, Real.inner_apply] using h

theorem exists_aligned_slopes {T : Slope m}
    (hskew : ∀ a b k, T a b k = -T b a k)
    (hQ : ∀ O : Coordinates m, Orthogonal O → ∀ i j, compatibility (transform O T) i j = 0)
    (hb : ∃ l, contraction T l ≠ 0) :
    ∃ (U : Slope m) (i : Fin m),
      (∀ a b k, U a b k = -U b a k) ∧
      (∀ j, compatibility U i j = 0) ∧
      (∀ l, l ≠ i → contraction U l = 0) ∧ contraction U i ≠ 0 := by
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (contraction T)
  have hv : v ≠ 0 := by
    obtain ⟨l, hl⟩ := hb
    intro h
    exact hl (congrArg (fun x : EuclideanSpace ℝ (Fin m) => x l) h)
  obtain ⟨O, i, hO, _, h⟩ := exists_aligned_orthogonal v hv
  refine ⟨transform O T, i, transform_skew O hskew, hQ O hO i, ?_, ?_⟩
  · intro l hl
    rw [contraction_transform hO, h l, ite_eq_right hl]
  · rw [contraction_transform hO, h i, ite_eq_left rfl]
    exact norm_ne_zero_iff.mpr hv

theorem slopes_eq_zero {T : Slope m}
    (hskew : ∀ a b k, T a b k = -T b a k)
    (hQ : ∀ O : Coordinates m, Orthogonal O → ∀ i j, compatibility (transform O T) i j = 0) :
    (∀ l, contraction T l = 0) ∧ ∀ i l j, T i l j = 0 := by
  apply SlopeIdentities.slopes_eq_zero _ (exists_aligned_slopes hskew hQ)
  simpa only [transform_identity] using hQ _ (identity_orthogonal m)

example : ∃ T : Slope 2, (∀ a b k, T a b k = -T b a k) ∧
    contraction T 0 ≠ 0 ∧ compatibility T 0 1 = -2 := by
  refine ⟨fun a b k => if k = 1 then (a.val : ℝ) - (b.val : ℝ) else 0, ?_, ?_, ?_⟩
  · intro a b k
    change (if k = 1 then (a.val : ℝ) - (b.val : ℝ) else 0) = _
    dsimp only
    split_ifs <;> ring
  · norm_num [contraction, Fin.sum_univ_two]
  · norm_num [compatibility, Fin.sum_univ_two]

end

end MitterLean.AlignedBasis
