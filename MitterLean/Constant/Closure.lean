module

public import MitterLean.Support.ComplementBrackets
public import MitterLean.Constant.Euler

@[expose] public section

/-! The closing Lie subalgebras in the polynomial corank-one argument. -/

namespace MitterLean.CorankOneClosure

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 1000000

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [Field R] [CharZero R]
variable (f : σ → MvPolynomial σ R) (η : MvPolynomial σ R) (S : Finset σ)

/-- Generators of the linear space, with only the coordinates in `S`. -/
def generators : Set (WeylAlgebra σ R) :=
  {L₀ f η} ∪ {1} ∪ Set.range (fun i : S => M (X i.val : MvPolynomial σ R)) ∪
    Set.range (fun i : S => D f i.val)

/-- The space is V for the complement of the missing coordinate, and W for all coordinates. -/
def closureSpace : Submodule R (WeylAlgebra σ R) := Submodule.span R (generators f η S)

/-- Affine polynomials in the selected coordinates. -/
def affine (g : MvPolynomial σ R) : Prop :=
  ∃ (a : R) (b : S → R), g = C a + ∑ i : S, b i • X i.val

omit [DecidableEq σ] [CharZero R] in
private theorem L_mem : L₀ f η ∈ closureSpace f η S :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inl rfl)))

omit [DecidableEq σ] [CharZero R] in
private theorem one_mem : 1 ∈ closureSpace f η S :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inr rfl)))

omit [DecidableEq σ] [CharZero R] in
private theorem X_mem (i : S) : M (X i.val : MvPolynomial σ R) ∈ closureSpace f η S :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

omit [DecidableEq σ] [CharZero R] in
private theorem D_mem (i : S) : D f i.val ∈ closureSpace f η S :=
  Submodule.subset_span (Or.inr ⟨i, rfl⟩)

omit [DecidableEq σ] [CharZero R] in
private theorem C_mem (c : R) : M (C c : MvPolynomial σ R) ∈ closureSpace f η S := by
  rw [M_C, Algebra.algebraMap_eq_smul_one]
  exact (closureSpace f η S).smul_mem _ (one_mem f η S)

omit [DecidableEq σ] [CharZero R] in
private theorem M_affine_mem {g : MvPolynomial σ R} (hg : affine S g) :
    M g ∈ closureSpace f η S := by
  obtain ⟨a, b, rfl⟩ := hg
  simp only [M_add, M_sum, M_smul]
  exact (closureSpace f η S).add_mem (C_mem f η S a)
    (Submodule.sum_mem _ fun i _ => (closureSpace f η S).smul_mem _ (X_mem f η S i))

/-- The bracket closes when each selected row of Ω is constant and couples only
to selected directions, and the corresponding derivatives of η are affine there. -/
theorem lie_mem_closureSpace
    (w : σ → σ → R)
    (hω : ∀ i ∈ S, ∀ j, ω f i j = C (w i j))
    (hout : ∀ i ∈ S, ∀ j ∉ S, w i j = 0)
    (hη : ∀ i ∈ S, affine S (pderiv i η))
    {P Q : WeylAlgebra σ R} (hP : P ∈ closureSpace f η S)
    (hQ : Q ∈ closureSpace f η S) : ⁅P, Q⁆ ∈ closureSpace f η S := by
  have hLD (i : S) : ⁅L₀ f η, D f i.val⁆ ∈ closureSpace f η S := by
    rw [ComplementBrackets.lie_L₀_D]
    simp_rw [hω i.val i.property, pderiv_C]
    simp only [Finset.sum_const_zero, M_zero, smul_zero, add_zero]
    apply (closureSpace f η S).add_mem _ ((closureSpace f η S).smul_mem _
      (M_affine_mem f η S (hη i.val i.property)))
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j ∈ S
    · rw [M_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact (closureSpace f η S).smul_mem _ (D_mem f η S ⟨j, hj⟩)
    · simp [hout i.val i.property j hj, M_zero]
  have hDX (i j : S) : ⁅D f i.val, M (X j.val : MvPolynomial σ R)⁆ ∈ closureSpace f η S := by
    rw [lie_D_M]
    by_cases h : i.val = j.val
    · simp [h, M_one, one_mem]
    · rw [pderiv_X_of_ne (Ne.symm h), M_zero]
      exact (closureSpace f η S).zero_mem
  have hDD (i j : S) : ⁅D f i.val, D f j.val⁆ ∈ closureSpace f η S := by
    rw [lie_D_D, hω j.val j.property]
    exact C_mem f η S _
  have hneg {A B : WeylAlgebra σ R} (h : ⁅A, B⁆ ∈ closureSpace f η S) :
      ⁅B, A⁆ ∈ closureSpace f η S := by
    rw [← lie_skew]
    exact (closureSpace f η S).neg_mem h
  change P ∈ Submodule.span R (generators f η S) at hP
  change Q ∈ Submodule.span R (generators f η S) at hQ
  induction hP, hQ using Submodule.span_induction₂ with
  | mem_mem P Q hP hQ =>
    rcases hP with ((hP | hP) | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;>
      rcases hQ with ((hQ | hQ) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    all_goals
      simp only [Set.mem_singleton_iff] at *
      subst_vars
    · simp
    · simp [Ring.lie_def]
    · rw [lemma_2_14_1]; exact D_mem f η S _
    · exact hLD _
    · simp [Ring.lie_def]
    · simp
    · simp [Ring.lie_def]
    · simp [Ring.lie_def]
    · apply hneg; rw [lemma_2_14_1]; exact D_mem f η S _
    · simp [Ring.lie_def]
    · simp [lie_M_M]
    · exact hneg (hDX _ _)
    · exact hneg (hLD _)
    · simp [Ring.lie_def]
    · exact hDX _ _
    · exact hDD _ _
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_lie]; exact (closureSpace f η S).add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [lie_add]; exact (closureSpace f η S).add_mem h₁ h₂
  | smul_left _ _ _ _ _ h => rw [smul_lie]; exact (closureSpace f η S).smul_mem _ h
  | smul_right _ _ _ _ _ h => rw [lie_smul]; exact (closureSpace f η S).smul_mem _ h

omit [CharZero R] in
private theorem exists_linear_combination {P : WeylAlgebra σ R} (h : P ∈ closureSpace f η S) :
    ∃ (a b : R) (u v : S → R),
      P = a • L₀ f η + M (C b + ∑ i : S, u i • X i.val) + ∑ i : S, v i • D f i.val := by
  change P ∈ Submodule.span R (generators f η S) at h
  revert h
  refine Submodule.span_induction ?_ ?_ ?_ ?_
  · intro P hP
    rcases hP with ((hP | hP) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · rw [Set.mem_singleton_iff] at hP
      subst P
      exact ⟨1, 0, 0, 0, by simp [M_zero]⟩
    · rw [Set.mem_singleton_iff] at hP
      subst P
      exact ⟨0, 1, 0, 0, by simp [M_one]⟩
    · refine ⟨0, 0, fun j => if j = i then 1 else 0, 0, ?_⟩
      simp [ite_smul, Finset.sum_ite_eq']
    · refine ⟨0, 0, 0, fun j => if j = i then 1 else 0, ?_⟩
      simp [ite_smul, Finset.sum_ite_eq', M_zero]
  · exact ⟨0, 0, 0, 0, by simp [M_zero]⟩
  · rintro x y _ _ ⟨a, b, u, v, rfl⟩ ⟨a', b', u', v', rfl⟩
    refine ⟨a + a', b + b', u + u', v + v', ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, M_add]
    abel
  · rintro k x _ ⟨a, b, u, v, rfl⟩
    refine ⟨k * a, k * b, k • u, k • v, ?_⟩
    have hc : k • C b = (C (k * b) : MvPolynomial σ R) := by
      rw [Algebra.smul_def, algebraMap_eq, C_mul]
    simp only [Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum, smul_smul, ← M_smul, hc]

omit [Fintype σ] [CharZero R] in
private theorem lie_D_X (i j : σ) :
    ⁅D f i, M (X j : MvPolynomial σ R)⁆ = if i = j then 1 else 0 := by
  rw [lie_D_M]
  by_cases h : i = j
  · subst j
    simp [M_one]
  · rw [pderiv_X_of_ne (Ne.symm h), M_zero, ite_eq_right h]

/-- Bracketing twice with a coordinate tests the second-order part. Bracketing
once after that part vanishes tests each remaining first-order coefficient. -/
theorem affine_of_M_mem_closureSpace {g : MvPolynomial σ R}
    (hg : M g ∈ closureSpace f η S) : affine S g := by
  classical
  obtain ⟨a, b, u, v, h⟩ := exists_linear_combination f η S hg
  show ∃ (a : R) (b : S → R), g = C a + ∑ i : S, b i • X i.val
  let G : MvPolynomial σ R := C b + ∑ i : S, u i • X i.val
  change M g = a • L₀ f η + M G + ∑ i : S, v i • D f i.val at h
  have htest (j : σ) :
      0 = a • D f j + ∑ i : S, v i • (if i.val = j then 1 else 0) := by
    have hj := congrArg (fun P : WeylAlgebra σ R => ⁅P, M (X j : MvPolynomial σ R)⁆) h
    simpa only [lie_M_M, add_lie, smul_lie, sum_lie, lemma_2_14_1, lie_D_X, add_zero] using hj
  have ha (j : σ) : a = 0 := by
    have hj := congrArg (fun P : WeylAlgebra σ R => ⁅P, M (X j : MvPolynomial σ R)⁆) (htest j)
    simp only [zero_lie, add_lie, smul_lie, sum_lie, lie_D_X, ite_true] at hj
    have hvanish (i : S) : ⁅(if i.val = j then 1 else 0 : WeylAlgebra σ R),
        M (X j : MvPolynomial σ R)⁆ = 0 := by
      split <;> simp [Ring.lie_def]
    simp only [hvanish, smul_zero, Finset.sum_const_zero, add_zero] at hj
    have hC : M (C a : MvPolynomial σ R) = M 0 := by
      rw [M_C, Algebra.algebraMap_eq_smul_one, M_zero, ← hj]
    simpa using M_injective hC
  have hv (j : S) : v j = 0 := by
    have hj := htest j.val
    simp only [ha j.val, zero_smul, zero_add] at hj
    rw [Finset.sum_eq_single j] at hj
    · simp only [ite_true] at hj
      have hC : M (C (v j) : MvPolynomial σ R) = M 0 := by
        rw [M_C, Algebra.algebraMap_eq_smul_one, M_zero, ← hj]
      simpa using M_injective hC
    · intro i _ hij
      rw [ite_eq_right (fun h => hij (Subtype.ext h)), smul_zero]
    · simp
  by_cases hn : Nonempty σ
  · obtain ⟨j⟩ := hn
    exact ⟨b, u, M_injective (by simpa [G, ha j, hv] using h)⟩
  · refine ⟨g.coeff 0, 0, ?_⟩
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    ext d
    have hd : d = 0 := Finsupp.ext fun i => (hn ⟨i⟩).elim
    subst d
    simp

/-- The affine characterization holds in both directions. -/
theorem M_mem_closureSpace_iff {g : MvPolynomial σ R} :
    M g ∈ closureSpace f η S ↔ affine S g :=
  ⟨affine_of_M_mem_closureSpace f η S, M_affine_mem f η S⟩

/-- Every nonempty shifted square sum is excluded, including the missing-coordinate case. -/
theorem sqSum_not_mem_closureSpace (T : Finset σ) (c : σ → R) {z : σ} (hz : z ∈ T) :
    M (CorankOneEuler.sqSum T c) ∉ closureSpace f η S := by
  intro h
  obtain ⟨a, b, hb⟩ := affine_of_M_mem_closureSpace f η S h
  have hsq (i : σ) :
      pderiv z (pderiv z (CorankOneEuler.xs c i ^ 2)) =
        if i = z then (2 : MvPolynomial σ R) else 0 := by
    by_cases hi : i = z
    · subst i
      simp [sq, CorankOneEuler.pderiv_xs, one_add_one_eq_two]
    · simp [sq, CorankOneEuler.pderiv_xs, hi]
  have hlinear (i : S) : pderiv z (pderiv z (b i • (X i.val : MvPolynomial σ R))) = 0 := by
    by_cases hi : i.val = z
    · simp [Derivation.map_smul, hi]
    · rw [Derivation.map_smul, pderiv_X_of_ne hi]
      simp
  have hh := congrArg (fun q : MvPolynomial σ R => pderiv z (pderiv z q)) hb
  simp only [CorankOneEuler.sqSum, map_sum, hsq, map_add, pderiv_C, zero_add,
    hlinear, Finset.sum_const_zero] at hh
  rw [Finset.sum_eq_single z] at hh
  · simp at hh
  · intro i _ hi
    simp [hi]
  · exact fun hn => (hn hz).elim

/-- The generated Lie algebra lies in the closed linear space. -/
theorem lieSpan_subset_closureSpace
    (w : σ → σ → R) (hω : ∀ i ∈ S, ∀ j, ω f i j = C (w i j))
    (hout : ∀ i ∈ S, ∀ j ∉ S, w i j = 0)
    (hη : ∀ i ∈ S, affine S (pderiv i η))
    (H : Set (WeylAlgebra σ R)) (hH : H ⊆ closureSpace f η S) :
    (LieSubalgebra.lieSpan R _ (insert (L₀ f η) H) : Set (WeylAlgebra σ R)) ⊆
      closureSpace f η S := by
  let K : LieSubalgebra R (WeylAlgebra σ R) :=
    { closureSpace f η S with
      lie_mem' := lie_mem_closureSpace f η S w hω hout hη }
  intro A hA
  apply (LieSubalgebra.lieSpan_le (K := K)).2 _ hA
  intro P hP
  rcases hP with hP | hP
  · subst P
    exact L_mem f η S
  · exact hH hP

/-- Membership of the observations implies the affine conclusion for every
multiplication operator in the generated estimation Lie algebra. -/
theorem affine_of_M_mem_lieSpan
    (w : σ → σ → R) (hω : ∀ i ∈ S, ∀ j, ω f i j = C (w i j))
    (hout : ∀ i ∈ S, ∀ j ∉ S, w i j = 0)
    (hη : ∀ i ∈ S, affine S (pderiv i η))
    (H : Set (WeylAlgebra σ R)) (hH : H ⊆ closureSpace f η S)
    {g : MvPolynomial σ R} (hg : M g ∈ LieSubalgebra.lieSpan R _ (insert (L₀ f η) H)) :
    affine S g :=
  affine_of_M_mem_closureSpace f η S (lieSpan_subset_closureSpace f η S w hω hout hη H hH hg)

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
/-- The explicit affine representation gives the total-degree bound. -/
theorem totalDegree_le_one_of_affine {g : MvPolynomial σ R} (hg : affine S g) :
    g.totalDegree ≤ 1 := by
  obtain ⟨a, b, rfl⟩ := hg
  refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
  intro i _
  exact (totalDegree_smul_le _ _).trans (by simp)

omit [Fintype σ] [DecidableEq σ] [CharZero R] in
private theorem pderiv_degree_le (i : σ) (g : MvPolynomial σ R) :
    (pderiv i g).totalDegree ≤ g.totalDegree - 1 := by
  classical
  rw [MvPolynomial.totalDegree_eq]
  refine Finset.sup_le (fun m hm => ?_)
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hc : g.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h
    simp [h] at hm
  have hd := g.le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hd
  have hmcard : (Finsupp.toMultiset m).card = m.sum (fun _ e => e) := by
    simp [Finsupp.card_toMultiset]
    rfl
  rw [hmcard]
  omega

omit [CharZero R] in
private theorem affine_coefficients {ι : Type*} [Fintype ι] {q : MvPolynomial ι R}
    (hq : q.totalDegree ≤ 1) :
    q = C (q.coeff 0) + ∑ j : ι, q.coeff (Finsupp.single j 1) • X j := by
  classical
  apply MvPolynomial.ext
  intro d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_sum, Algebra.smul_def, algebraMap_eq,
    C_mul_X_eq_monomial, coeff_monomial]
  by_cases h0 : d = 0
  · subst d
    simp
  by_cases h1 : ∃ j, d = Finsupp.single j 1
  · obtain ⟨j, rfl⟩ := h1
    rw [ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      exact ite_eq_right (fun h => hkj (Finsupp.single_left_injective one_ne_zero h))
    · simp
  · have hc : q.coeff d = 0 := by
      by_contra hn
      have hle := (q.le_totalDegree (mem_support_iff.mpr hn)).trans hq
      have hne : d.sum (fun _ e => e) ≠ 0 := by
        intro h
        apply h0
        ext j
        by_contra hj
        have hjm : j ∈ d.support := Finsupp.mem_support_iff.mpr hj
        have hjle := Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) hjm
        change ∑ i ∈ d.support, d i = 0 at h
        rw [h] at hjle
        exact hj (Nat.eq_zero_of_le_zero hjle)
      exact h1 ((Finsupp.sum_eq_one_iff d).mp (by omega))
    rw [hc, ite_eq_right (Ne.symm h0), zero_add]
    exact (Finset.sum_eq_zero (fun j _ => ite_eq_right (Ne.symm (not_exists.mp h1 j)))).symm

/-- The V branch with the split potential. The last
polynomial is in one variable, represented by `MvPolynomial Unit R`. -/
theorem lie_mem_V (z : σ)
    (P₂ : MvPolynomial (↑(Finset.univ.erase z) : Type _) R) (g : MvPolynomial Unit R)
    (hdeg : P₂.totalDegree ≤ 2)
    (hη : η = rename Subtype.val P₂ + rename (fun _ : Unit => z) g)
    (w : σ → σ → R)
    (hω : ∀ i, i ≠ z → ∀ j, ω f i j = C (w i j))
    (hz : ∀ i, i ≠ z → ω f i z = 0)
    {A B : WeylAlgebra σ R}
    (hA : A ∈ closureSpace f η (Finset.univ.erase z))
    (hB : B ∈ closureSpace f η (Finset.univ.erase z)) :
    ⁅A, B⁆ ∈ closureSpace f η (Finset.univ.erase z) := by
  apply lie_mem_closureSpace f η _ w _ _ _ hA hB
  · intro i hi
    exact hω i (Finset.mem_erase.mp hi).1
  · intro i hi j hj
    have hne := (Finset.mem_erase.mp hi).1
    have hjz : j = z := by simpa using hj
    subst j
    have hw := hω i hne z
    rw [hz i hne] at hw
    simpa using hw.symm
  · intro i hi
    let a : (↑(Finset.univ.erase z) : Type _) := ⟨i, hi⟩
    have hg : pderiv i (rename (fun _ : Unit => z) g) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hm
      obtain ⟨j, _, hj⟩ := mem_vars_rename _ _ hm
      exact (Finset.mem_erase.mp hi).1 hj.symm
    rw [hη, map_add, hg, add_zero]
    change affine _ (pderiv (Subtype.val a) (rename Subtype.val P₂))
    rw [pderiv_rename Subtype.val_injective]
    have hq : (pderiv a P₂).totalDegree ≤ 1 := (pderiv_degree_le a P₂).trans (by omega)
    refine ⟨(pderiv a P₂).coeff 0, fun j => (pderiv a P₂).coeff (Finsupp.single j 1), ?_⟩
    conv_lhs => rw [affine_coefficients hq]
    simp only [map_add, rename_C, map_sum, map_smul, rename_X]

/-- The W branch with a quadratic potential and constant Ω. -/
theorem lie_mem_W (hdeg : η.totalDegree ≤ 2) (w : σ → σ → R)
    (hω : ∀ i j, ω f i j = C (w i j)) {A B : WeylAlgebra σ R}
    (hA : A ∈ closureSpace f η Finset.univ)
    (hB : B ∈ closureSpace f η Finset.univ) :
    ⁅A, B⁆ ∈ closureSpace f η Finset.univ := by
  apply lie_mem_closureSpace f η _ w (fun i _ => hω i) (by simp) _ hA hB
  intro i _
  have hq : (pderiv i η).totalDegree ≤ 1 := (pderiv_degree_le i η).trans (by omega)
  refine ⟨(pderiv i η).coeff 0, fun j => (pderiv i η).coeff (Finsupp.single j.val 1), ?_⟩
  conv_lhs => rw [affine_coefficients hq]
  congr 1
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv (Finset.mem_univ : ∀ j : σ, j ∈ Finset.univ))
    _ _ (fun _ => rfl) |>.symm

end

end MitterLean.CorankOneClosure
