module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

/-! Support of real symmetric matrix pencils based at a coordinate projection. -/

namespace MitterLean.PencilSupport

open Matrix Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal projection onto the coordinates in `S`. -/
def projection (S : Finset ι) : Matrix ι ι ℝ :=
  diagonal fun i => if i ∈ S then 1 else 0

private theorem eq_zero_at_zero (f : ℝ → ℝ) (hf : Continuous f)
    (hz : ∀ t > 0, f t = 0) : f 0 = 0 := by
  have h := hf.continuousAt (x := 0)
  have he : f =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (0 : ℝ) :=
    (eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi 0).mono hz
  exact tendsto_nhds_unique h.continuousWithinAt
    (tendsto_const_nhds.congr' he.symm)

private theorem bordered_support {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (B : Matrix α Unit ℝ) (C : Matrix Unit α ℝ)
    (D : Matrix Unit Unit ℝ)
    (h : ∀ t : ℝ, (fromBlocks (1 + t • A) (t • B) (t • C) (t • D)).det = 0) :
    D = 0 ∧ C * B = 0 := by
  let L (t : ℝ) : Matrix (α ⊕ Unit) (α ⊕ Unit) ℝ :=
    fromBlocks 1 0 0 (t • 1)
  have hdet (t : ℝ) : (L t).det = t := by
    simp [L, det_fromBlocks_zero₂₁, det_unique, smul_eq_mul]
  -- Remove the factor t from the last row before evaluating at zero.
  have hrow (t : ℝ) (ht : t ≠ 0) :
      (fromBlocks (1 + t • A) (t • B) C D).det = 0 := by
    have he : L t * fromBlocks (1 + t • A) (t • B) C D =
        fromBlocks (1 + t • A) (t • B) (t • C) (t • D) := by
      simp [L, fromBlocks_multiply]
    have hz := h t
    rw [← he, det_mul, hdet] at hz
    exact (mul_eq_zero.mp hz).resolve_left ht
  have hD : D = 0 := by
    have hz := eq_zero_at_zero
      (fun t => (fromBlocks (1 + t • A) (t • B) C D).det)
      (by
        apply Continuous.matrix_det
        exact ((continuous_const : Continuous fun _ : ℝ => (1 : Matrix α α ℝ)).add
          (continuous_id.smul continuous_const)).matrix_fromBlocks
          (continuous_id.smul continuous_const) continuous_const continuous_const)
      (fun t ht => hrow t (ne_of_gt ht))
    rw [zero_smul, add_zero, zero_smul, det_fromBlocks_zero₁₂, det_one, one_mul,
      det_unique] at hz
    ext i j
    cases i
    cases j
    exact hz
  refine ⟨hD, ?_⟩
  -- The bottom-right entry is zero, so the last column also has a factor t.
  have hcol (t : ℝ) (ht : t ≠ 0) :
      (fromBlocks (1 + t • A) B C (0 : Matrix Unit Unit ℝ)).det = 0 := by
    have he : fromBlocks (1 + t • A) B C (0 : Matrix Unit Unit ℝ) * L t =
        fromBlocks (1 + t • A) (t • B) C D := by
      simp [L, fromBlocks_multiply, hD]
    have hz := hrow t ht
    rw [← he, det_mul, hdet] at hz
    exact (mul_eq_zero.mp hz).resolve_right ht
  have hz := eq_zero_at_zero
    (fun t => (fromBlocks (1 + t • A) B C (0 : Matrix Unit Unit ℝ)).det)
    (by
      apply Continuous.matrix_det
      exact ((continuous_const : Continuous fun _ : ℝ => (1 : Matrix α α ℝ)).add
        (continuous_id.smul continuous_const)).matrix_fromBlocks
        continuous_const continuous_const continuous_const)
    (fun t ht => hcol t (ne_of_gt ht))
  rw [zero_smul, add_zero, det_fromBlocks_one₁₁, zero_sub, det_unique] at hz
  change -(C * B) () () = 0 at hz
  rw [neg_eq_zero] at hz
  ext i j
  cases i
  cases j
  exact hz

/-- A symmetric real pencil of rank at most `|S|` is supported on `S × S`. -/
theorem symm_rank_le_card_pencil_support (S : Finset ι) (J : Matrix ι ι ℝ)
    (hJ : J.IsSymm) (hrank : ∀ t : ℝ, (projection S + t • J).rank ≤ S.card) :
    ∀ i j, ¬ (i ∈ S ∧ j ∈ S) → J i j = 0 := by
  have hborder (i j : ι) (hi : i ∉ S) (hj : j ∉ S) :
      J i j = 0 ∧ ∑ s : {s // s ∈ S}, J i s * J s j = 0 := by
    let row : {s // s ∈ S} ⊕ Unit → ι := Sum.elim Subtype.val (fun _ => i)
    let col : {s // s ∈ S} ⊕ Unit → ι := Sum.elim Subtype.val (fun _ => j)
    let A := J.submatrix (fun s : {s // s ∈ S} => s.val) (fun s : {s // s ∈ S} => s.val)
    let B := J.submatrix (fun s : {s // s ∈ S} => s.val) (fun _ : Unit => j)
    let C := J.submatrix (fun _ : Unit => i) (fun s : {s // s ∈ S} => s.val)
    let D := J.submatrix (fun _ : Unit => i) (fun _ : Unit => j)
    have he (t : ℝ) : (projection S + t • J).submatrix row col =
        fromBlocks (1 + t • A) (t • B) (t • C) (t • D) := by
      ext (a | a) (b | b)
      · by_cases hab : a = b
        · subst b
          simp [projection, row, col, A, a.property]
        · have hval : (a : ι) ≠ b := fun e => hab (Subtype.ext e)
          simp [projection, row, col, A, diagonal_apply_ne _ hval, one_apply_ne hab]
      · simp [projection, row, col, B, ne_of_mem_of_not_mem a.property hj]
      · simp [projection, row, col, C, Ne.symm (ne_of_mem_of_not_mem b.property hi)]
      · simp [projection, row, col, D, diagonal_apply, hi]
    have hd (t : ℝ) : (fromBlocks (1 + t • A) (t • B) (t • C) (t • D)).det = 0 := by
      rw [← he]
      by_contra hn
      have hfull := rank_of_det_ne_zero hn
      have hle := (rank_submatrix_le (projection S + t • J) row col).trans (hrank t)
      rw [hfull, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit] at hle
      omega
    obtain ⟨hD, hCB⟩ := bordered_support A B C D hd
    exact ⟨congrFun (congrFun hD ()) (), by
      simpa [Matrix.mul_apply, C, B] using congrFun (congrFun hCB ()) ()⟩
  have hcross (i j : ι) (hi : i ∉ S) (hj : j ∈ S) : J i j = 0 := by
    have hs : ∑ s : {s // s ∈ S}, (J i s)^2 = 0 := by
      simpa only [sq, ← hJ.apply i _] using (hborder i i hi hi).2
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun (s : {s // s ∈ S}) _ => sq_nonneg (J i s))).mp hs ⟨j, hj⟩ (Finset.mem_univ _))
  have hout (i j : ι) (hi : i ∉ S) : J i j = 0 := by
    by_cases hj : j ∈ S
    · exact hcross i j hi hj
    · exact (hborder i j hi hj).1
  intro i j hij
  by_cases hi : i ∈ S
  · rw [← hJ.apply i j]
    exact hout j i (fun hj => hij ⟨hi, hj⟩)
  · exact hout i j hi

/-- The rank-one statement, obtained by taking a singleton support. -/
theorem symm_rank_le_one_pencil_support (J : Matrix ι ι ℝ) (p : ι)
    (hJ : J.IsSymm) (hrank : ∀ t : ℝ, (Matrix.single p p (1 : ℝ) + t • J).rank ≤ 1) :
    ∀ i j, ¬ (i = p ∧ j = p) → J i j = 0 := by
  have hproj : projection {p} = Matrix.single p p (1 : ℝ) := by
    ext i j
    by_cases hi : i = p <;> by_cases hj : j = p
    · subst i j
      simp [projection]
    · subst i
      simp [projection, Ne.symm hj]
    · subst j
      simp [projection, hi, Ne.symm hi]
    · simp [projection, diagonal_apply, hi, Ne.symm hi]
  have h := symm_rank_le_card_pencil_support {p} J hJ
    (by simpa only [hproj, Finset.card_singleton] using hrank)
  simpa only [Finset.mem_singleton] using h

/-- A rank hypothesis supplies the support conclusion in the form used by
`SupportContractions.support_of_minor_coefficients`, including when the complement has size two. -/
theorem support_of_rank_le_card (S : Finset ι) (J : Matrix ι ι ℝ)
    (hJ : J.IsSymm) (hrank : ∀ t : ℝ, (projection S + t • J).rank ≤ S.card) :
    ∀ i j, i ∉ S ∨ j ∉ S → J i j = 0 := by
  intro i j hout
  exact symm_rank_le_card_pencil_support S J hJ hrank i j
    (fun h => hout.elim (fun hi => hi h.1) (fun hj => hj h.2))

/-- For any nonempty proper support, a single entry in a supported row and an
unsupported column gives a nonsymmetric counterexample. -/
theorem pencil_not_symm_counterexample (S : Finset ι) {p q : ι}
    (hp : p ∈ S) (hq : q ∉ S) :
    let J := Matrix.single p q (1 : ℝ)
    (∀ t : ℝ, (projection S + t • J).rank ≤ S.card) ∧
      ¬ J.IsSymm ∧ J p q ≠ 0 := by
  have hpq : p ≠ q := ne_of_mem_of_not_mem hp hq
  refine ⟨fun t => rank_le_card_of_support_subset _ S ?_, ?_, by simp⟩
  · rw [Function.support_subset_iff']
    intro i hi
    have hip : i ≠ p := Ne.symm (ne_of_mem_of_not_mem hp hi)
    funext j
    change i ∉ S at hi
    simp [projection, Matrix.row, diagonal_apply, hi, Ne.symm hip]
  · intro hs
    have e := hs.apply p q
    simp [hpq, Ne.symm hpq] at e

end MitterLean.PencilSupport
