module

public import MitterLean.System

@[expose] public section

/-!
# Ordered diagonalization of a block projection (JSSC Thm 3.3 (P)(3))

The predicate `DiagonalizeProjection n` in `MitterLean.System` holds in every
dimension. The ordered diagonal form supplies the support used in `canonicalSystem`.
-/

open scoped BigOperators
open Matrix

namespace MitterLean.ProjectionDiagonalization

open MitterLean.CorankOnePolynomial MitterLean.OrthogonalNormalization

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The orthogonal projection onto the image of `A` commutes with every symmetric
matrix commuting with `A`. -/
theorem commute_of_range_eq (A P D : Matrix ι ι ℝ)
    (hP : P.IsSymm) (hD : D.IsSymm) (hPP : P * P = P) (hDA : D * A = A * D)
    (hr : Set.range P.mulVec = Set.range A.mulVec) : D * P = P * D := by
  have h1 : P * (D * P) = D * P := by
    apply Matrix.mulVec_injective
    funext v
    have hv : (D * P) *ᵥ v ∈ Set.range P.mulVec := by
      have hw : P *ᵥ v ∈ Set.range A.mulVec := by
        rw [← hr]
        exact ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hw
      rw [hr]
      exact ⟨D *ᵥ w, by rw [mulVec_mulVec, ← hDA, ← mulVec_mulVec, hw, mulVec_mulVec]⟩
    obtain ⟨u, hu⟩ := hv
    rw [← mulVec_mulVec, ← hu, mulVec_mulVec, hPP]
  have h2 := congrArg transpose h1
  simp only [transpose_mul, hP.eq, hD.eq, mul_assoc] at h2
  rw [← h1, h2]

/-- Permuting the columns of an orthogonal diagonalizing matrix. -/
theorem submatrix_columns_orthogonal (U P : Matrix ι ι ℝ) (e : Equiv.Perm ι) (d : ι → ℝ)
    (hL : Uᵀ * U = 1) (hR : U * Uᵀ = 1) (hd : Uᵀ * P * U = diagonal d) :
    (U.submatrix (Equiv.refl _) e)ᵀ * U.submatrix (Equiv.refl _) e = 1 ∧
      U.submatrix (Equiv.refl _) e * (U.submatrix (Equiv.refl _) e)ᵀ = 1 ∧
      (U.submatrix (Equiv.refl _) e)ᵀ * P * U.submatrix (Equiv.refl _) e = diagonal (d ∘ e) := by
  rw [transpose_submatrix]
  refine ⟨?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, hL, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, hR, submatrix_one_equiv]
  · have h : Uᵀ.submatrix e (Equiv.refl _) * P =
        (Uᵀ * P).submatrix e (Equiv.refl _) :=
      submatrix_mul_equiv Uᵀ P e (Equiv.refl _) (Equiv.refl _)
    rw [h, submatrix_mul_equiv, hd, submatrix_diagonal_equiv]

/-- The substitution `x = U z - shift` sends the rotated shifted coordinate
`(Uᵀ (x + shift))_i` to `z_i`. -/
theorem affineSubst_rotated_coordinate (U : Matrix ι ι ℝ) (shift : ι → ℝ)
    (hL : Uᵀ * U = 1) (i : ι) :
    affineSubst U (-shift)
      (((Uᵀ).map MvPolynomial.C *ᵥ CanonicalProjection.coordinates shift) i) =
        MvPolynomial.X i := by
  have hc (j : ι) : affineSubst U (-shift) (CanonicalProjection.coordinates shift j) =
      ∑ k, MvPolynomial.C (U j k) * MvPolynomial.X k := by
    simp [CanonicalProjection.coordinates, affineSubst, affine, MvPolynomial.algebraMap_eq]
  have hC (a : ℝ) : affineSubst U (-shift) (MvPolynomial.C a) = MvPolynomial.C a := by
    simp [affineSubst, MvPolynomial.algebraMap_eq]
  simp only [mulVec, dotProduct, map_sum, map_mul, hc, hC, Matrix.map_apply, transpose_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have hk (k : ι) : (∑ j, MvPolynomial.C (U j i) * (MvPolynomial.C (U j k) * MvPolynomial.X k)) =
      MvPolynomial.C ((1 : Matrix ι ι ℝ) i k) * (MvPolynomial.X k : MvPolynomial ι ℝ) := by
    rw [← hL]
    simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  simp [hk, Matrix.one_apply]

/-- After the substitution `x = U z - shift`, the centered projection form is the
diagonal form of `Uᵀ P U`. -/
theorem affineSubst_quadratic_of_diagonal (U P : Matrix ι ι ℝ) (shift d : ι → ℝ)
    (hL : Uᵀ * U = 1) (hR : U * Uᵀ = 1) (hd : Uᵀ * P * U = diagonal d)
    (h01 : ∀ i, d i = 0 ∨ d i = 1) :
    affineSubst U (-shift) (CanonicalProjection.quadratic shift P) =
      ∑ i, MvPolynomial.C (d i) * MvPolynomial.X i ^ 2 := by
  rw [CanonicalProjection.projection_quadratic_eq_sum P U d shift hR hd h01, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h01 i with h | h
  · simp [h]
  · rw [ite_eq_left h, map_pow, affineSubst_rotated_coordinate U shift hL, h, map_one, one_mul]

end General

/-- Permute a binary diagonal so that its ones come first. -/
theorem exists_ones_first {m k : ℕ} (d : Fin m → ℝ) (h01 : ∀ i, d i = 0 ∨ d i = 1)
    (hk : Fintype.card {i // d i ≠ 0} = k) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, d (e i) = if i.val < k then 1 else 0 := by
  classical
  let p : Fin m → Prop := fun i => d i ≠ 0
  have hk' : Fintype.card {i // p i} = k := hk
  have hc : Fintype.card {i // ¬p i} = m - k := by
    rw [Fintype.card_subtype_compl, hk', Fintype.card_fin]
  have hle : k ≤ m := by
    simpa only [hk', Fintype.card_fin] using Fintype.card_subtype_le p
  let s := (Equiv.sumCompl p).symm.trans
    (Equiv.sumCongr (Fintype.equivFinOfCardEq hk') (Fintype.equivFinOfCardEq hc))
  let f : Fin k ⊕ Fin (m - k) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hle))
  let e := f.symm.trans s.symm
  refine ⟨e, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := f.surjective i
  have he : e (f j) = s.symm j := by simp [e]
  rw [he]
  cases j with
  | inl j =>
    let a := (Fintype.equivFinOfCardEq hk').symm j
    have hda : d a.val = 1 := (h01 a.val).resolve_left a.property
    change d a.val = if (f (Sum.inl j)).val < k then 1 else 0
    simpa [f, finSumFinEquiv_apply_left, j.isLt] using hda
  | inr j =>
    let a := (Fintype.equivFinOfCardEq hc).symm j
    have hda : d a.val = 0 := not_not.mp a.property
    change d a.val = if (f (Sum.inr j)).val < k then 1 else 0
    simpa [f, finSumFinEquiv_apply_right] using hda

variable {n : ℕ}

/-- The projection onto the image of a matrix with vanishing mixed entries has
vanishing mixed entries. -/
theorem projection_mixed_eq_zero (A P : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hcross : ∀ i j, i.val < n - 1 → n - 1 ≤ j.val → A i j = 0)
    (hP : P.IsSymm) (hPP : P * P = P) (hr : Set.range P.mulVec = Set.range A.mulVec)
    (i j : Fin n) (hi : i.val < n - 1) (hj : n - 1 ≤ j.val) : P i j = 0 ∧ P j i = 0 := by
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => if i.val < n - 1 then 1 else 0
  have hDA : D * A = A * D := by
    ext a b
    rw [diagonal_mul, mul_diagonal]
    have hs : A a b = A b a := congrFun (congrFun hA b) a
    by_cases ha : a.val < n - 1 <;> by_cases hb : b.val < n - 1
    · simp [ha, hb]
    · simp [ha, hb, hcross a b ha (by omega)]
    · simp [ha, hb, hs, hcross b a hb (by omega)]
    · simp [ha, hb]
  have hDP := commute_of_range_eq A P D hP (isSymm_diagonal _) hPP hDA hr
  have h := congrFun (congrFun hDP i) j
  rw [diagonal_mul, mul_diagonal] at h
  have h0 : P i j = 0 := by simpa [hi, show ¬ j.val < n - 1 by omega] using h
  exact ⟨h0, (congrFun (congrFun hP i) j).trans h0⟩

/-- The canonical diagonal: ones in the first `k₁` places and `k₂` in the last place. -/
noncomputable def canonicalDiagonal (n k₁ k₂ : ℕ) (i : Fin n) : ℝ :=
  (if i.val < k₁ then 1 else 0) + (if i.val = n - 1 then (k₂ : ℝ) else 0)

/-- Ordered diagonalization of a symmetric idempotent with vanishing mixed entries,
by an orthogonal matrix with vanishing mixed entries. -/
theorem exists_ordered_diagonal (hn : 0 < n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.IsSymm) (hPP : P * P = P)
    (hmix : ∀ i j : Fin n, i.val < n - 1 → n - 1 ≤ j.val → P i j = 0 ∧ P j i = 0) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (k₁ k₂ : ℕ),
      PreservesVisible U ∧ k₁ ≤ n - 1 ∧ k₂ ≤ 1 ∧ k₁ + k₂ = P.rank ∧
        Uᵀ * P * U = diagonal (canonicalDiagonal n k₁ k₂) := by
  classical
  let e : Fin (n - 1) ⊕ Fin 1 ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hn))
  have he_inl (a : Fin (n - 1)) : (e (Sum.inl a)).val = a.val := by simp [e]
  have he_inr (b : Fin 1) : (e (Sum.inr b)).val = n - 1 := by simp [e]
  -- block form of P
  obtain ⟨P₁, P₂, hblock⟩ : ∃ (P₁ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
      (P₂ : Matrix (Fin 1) (Fin 1) ℝ), P.submatrix e e = fromBlocks P₁ 0 0 P₂ := by
    refine ⟨(P.submatrix e e).toBlocks₁₁, (P.submatrix e e).toBlocks₂₂, ?_⟩
    ext x y
    rcases x with a | b <;> rcases y with a' | b'
    · rfl
    · exact (hmix _ _ (by rw [he_inl]; exact a.isLt) (by rw [he_inr])).1
    · exact (hmix _ _ (by rw [he_inl]; exact a'.isLt) (by rw [he_inr])).2
    · rfl
  have hs' : P₁.IsSymm ∧ P₂.IsSymm := by
    have ht : (fromBlocks P₁ 0 0 P₂)ᵀ = fromBlocks P₁ 0 0 P₂ := by
      rw [← hblock]
      exact hP.submatrix e
    simpa [IsSymm, fromBlocks_transpose, fromBlocks_inj] using ht
  have hi' : P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ := by
    have hi : fromBlocks P₁ 0 0 P₂ * fromBlocks P₁ 0 0 P₂ = fromBlocks P₁ 0 0 P₂ := by
      rw [← hblock, submatrix_mul_equiv, hPP]
    simpa [fromBlocks_multiply, fromBlocks_inj] using hi
  obtain ⟨U₁, U₂, d₁, d₂, hL₀, hR₀, hd₀, h₁, h₂⟩ :=
    CanonicalProjection.projection_diagonal_blocks P₁ P₂ hs'.1 hs'.2 hi'.1 hi'.2
  -- order the visible block
  obtain ⟨e₁, he₁⟩ := exists_ones_first d₁ h₁ rfl
  set k₁ := Fintype.card {i // d₁ i ≠ 0} with hk₁
  let k₂ : ℕ := if d₂ 0 = 0 then 0 else 1
  have hk₂ : (k₂ : ℝ) = d₂ 0 := by
    rcases h₂ 0 with h | h <;> simp [k₂, h]
  let σ : Equiv.Perm (Fin (n - 1) ⊕ Fin 1) := Equiv.sumCongr e₁ (Equiv.refl _)
  obtain ⟨hL', hR', hd'⟩ := submatrix_columns_orthogonal
    (fromBlocks U₁ 0 0 U₂) (fromBlocks P₁ 0 0 P₂) σ (Sum.elim d₁ d₂) hL₀ hR₀ hd₀
  set V' := (fromBlocks U₁ 0 0 U₂).submatrix (Equiv.refl _) σ with hV'
  let U : Matrix (Fin n) (Fin n) ℝ := V'.submatrix e.symm e.symm
  have hPe : P = (fromBlocks P₁ 0 0 P₂).submatrix e.symm e.symm := by
    rw [← hblock]
    ext i j
    simp
  have hUL : Uᵀ * U = 1 := by
    simp only [U, transpose_submatrix]
    rw [submatrix_mul_equiv, hL', submatrix_one_equiv]
  have hUR : U * Uᵀ = 1 := by
    simp only [U, transpose_submatrix]
    rw [submatrix_mul_equiv, hR', submatrix_one_equiv]
  have hdiag : ∀ x, (Sum.elim d₁ d₂ ∘ σ) x = canonicalDiagonal n k₁ k₂ (e x) := by
    rintro (a | b)
    · have hne : a.val ≠ n - 1 := by have := a.isLt; omega
      simp [σ, canonicalDiagonal, he_inl, he₁, hne]
    · have hb : b = 0 := Subsingleton.elim _ _
      have hle : Fintype.card {i // d₁ i ≠ 0} ≤ n - 1 := by
        simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => d₁ i ≠ 0)
      have hnot : ¬ n - 1 < k₁ := by omega
      simp [σ, canonicalDiagonal, he_inr, hnot, hk₂, hb]
  have hUd : Uᵀ * P * U = diagonal (canonicalDiagonal n k₁ k₂) := by
    simp only [U, transpose_submatrix]
    rw [hPe, submatrix_mul_equiv, submatrix_mul_equiv, hd', submatrix_diagonal_equiv]
    congr 1
    funext i
    obtain ⟨x, rfl⟩ := e.surjective i
    simpa using hdiag x
  have hk₁le : k₁ ≤ n - 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => d₁ i ≠ 0)
  have hk₂le : k₂ ≤ 1 := by
    by_cases h : d₂ 0 = 0 <;> simp [k₂, h]
  refine ⟨U, k₁, k₂, ⟨hUL, hUR, ?_⟩, hk₁le, hk₂le, ?_, hUd⟩
  · intro i j hi hj
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    rcases x with a | b
    · rcases y with a' | b'
      · rw [he_inl] at hj
        have := a'.isLt
        omega
      · simp [U, hV', σ]
    · rw [he_inr] at hi
      omega
  · rw [CanonicalProjection.projection_rank_eq_card P U _ hUR hUd, Fintype.card_subtype,
      Finset.card_filter, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [← hdiag]
    have hleft : (∑ a : Fin (n - 1), if (Sum.elim d₁ d₂ ∘ σ) (Sum.inl a) ≠ 0 then 1 else 0) =
        k₁ := by
      rw [hk₁, Fintype.card_subtype, Finset.card_filter]
      exact Equiv.sum_comp e₁ (fun i => if d₁ i ≠ 0 then 1 else 0)
    have hright : (∑ b : Fin 1, if (Sum.elim d₁ d₂ ∘ σ) (Sum.inr b) ≠ 0 then 1 else 0) =
        k₂ := by
      by_cases h : d₂ 0 = 0 <;> simp [σ, k₂, h]
    rw [hleft, hright]

/-- JSSC Thm 3.3 (P)(3) in matrix form: the predicate `DiagonalizeProjection n`
holds for every `n`. -/
theorem diagonalizeProjection (n : ℕ) : DiagonalizeProjection n := by
  intro A P shift hA hcross hP hPP hr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, 0, 0, ⟨by simp, by simp, fun i => i.elim0⟩, le_rfl, zero_le_one, ?_, ?_⟩
    · have h := P.rank_le_card_width
      simp only [Fintype.card_fin] at h
      omega
    · simp [CanonicalProjection.quadratic, OperatorSystem.canonicalPolynomial]
  · obtain ⟨U, k₁, k₂, hU, hk₁, hk₂, hrank, hd⟩ := exists_ordered_diagonal hn P hP hPP
      (projection_mixed_eq_zero A P hA hcross hP hPP hr)
    refine ⟨U, k₁, k₂, hU, hk₁, hk₂, hrank, ?_⟩
    have h01 : ∀ i, canonicalDiagonal n k₁ k₂ i = 0 ∨ canonicalDiagonal n k₁ k₂ i = 1 := by
      intro i
      unfold canonicalDiagonal
      by_cases h₁ : i.val < k₁
      · have hne : i.val ≠ n - 1 := by omega
        simp [h₁, hne]
      · by_cases h₂ : i.val = n - 1
        · have hk : k₂ = 0 ∨ k₂ = 1 := by omega
          have h₁' : ¬ n - 1 < k₁ := by omega
          rcases hk with hk | hk <;> simp [h₂, hk, h₁']
        · simp [h₁, h₂]
    rw [affineSubst_quadratic_of_diagonal U P shift _ hU.1 hU.2.1 hd h01]
    rfl

end MitterLean.ProjectionDiagonalization
