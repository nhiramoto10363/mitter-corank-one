import MitterLean

/-!
# A separated smooth family (Section 9.1)

Use `n` visible coordinates and one last coordinate, so the state dimension
is `n + 1`. The drift in the last coordinate may be any smooth function of
that coordinate. Directly compute the dimension and linear rank before
applying the strong theorem.
-/

namespace MitterLean.Examples.Separated

open SmoothModel AbstractDiffAlg CorankOnePolynomial

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n : ℕ} (b : Fn (n+1))

def drift (j : Fin (n+1)) : Fn (n+1) := if j = Fin.last n then b else 0

def obs (i : Fin n) : Fn (n+1) := X i.castSucc

abbrev algebra := smoothEstimationAlgebra (drift b) obs

private abbrev gen := L₀ pdDer (drift b) (smoothEta (drift b) obs)

private abbrev der (i : Fin n) := D pdDer (drift b) i.castSucc

private abbrev pos (i : Fin n) := M ℝ (obs i)

variable (hb : Vertical (Fin.last n) b)

include hb in
private theorem curvature (i : Fin n) (j : Fin (n+1)) :
    ω pdDer (drift b) i.castSucc j = 0 := by
  simp [ω, drift, Fin.castSucc_ne_last]
  split <;> simp [hb _ i.castSucc_ne_last]

include hb in
private theorem potential (i : Fin n) :
    pdDer i.castSucc (smoothEta (drift b) obs) = (2 : ℝ) • obs i := by
  have h (j : Fin (n+1)) : pdDer i.castSucc (drift b j) = 0 := by
    unfold drift
    split <;> simp [hb _ i.castSucc_ne_last]
  have hd (j : Fin (n+1)) : pdDer i.castSucc (pdDer j (drift b j) + drift b j ^ 2) = 0 := by
    rw [map_add, pdDer_comm, pow_two, Derivation.leibniz, h]
    simp
  simp only [smoothEta, map_add, map_sum, hd, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp [obs, pow_two, Derivation.leibniz, pdDer_X, two_smul]
  · intro j _ hji
    simp [obs, pow_two, Derivation.leibniz, pdDer_X, Ne.symm hji]
  · simp

include hb in
private theorem lie_gen_der (i : Fin n) : ⁅gen b, der b i⁆ = pos i := by
  rw [smooth_lemma_2_14_3]
  simp only [curvature b hb, potential b hb, M_zero, M_smul, map_zero, zero_mul,
    Finset.sum_const_zero, smul_zero, zero_add, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Indices for the generator, identity, visible derivatives and observations. -/
abbrev Index (n : ℕ) := Option (Option (Fin n ⊕ Fin n))

def family : Index n → EndOp (n+1)
  | none => gen b
  | some none => 1
  | some (some (.inl i)) => der b i
  | some (some (.inr i)) => pos i

private abbrev V := Submodule.span ℝ (Set.range (family b))

private theorem mem (k : Index n) : family b k ∈ V b := Submodule.subset_span ⟨k, rfl⟩

include hb in
private theorem closed {P Q : EndOp (n+1)} (hP : P ∈ V b) (hQ : Q ∈ V b) :
    ⁅P, Q⁆ ∈ V b := by
  have hid : (1 : EndOp (n+1)) ∈ V b := mem b (some none)
  have hdx (i j : Fin n) : ⁅der b i, pos j⁆ ∈ V b := by
    rw [smooth_lie_D_M, obs, pdDer_X]
    split
    · rw [M_one]; exact hid
    · rw [M_zero]; exact (V b).zero_mem
  have hneg {A B : EndOp (n+1)} (h : ⁅A, B⁆ ∈ V b) : ⁅B, A⁆ ∈ V b := by
    rw [← lie_skew]
    exact (V b).neg_mem h
  induction hP, hQ using Submodule.span_induction₂ with
  | mem_mem P Q hP hQ =>
    rcases hP with ⟨_ | (_ | (i | i)), rfl⟩ <;>
      rcases hQ with ⟨_ | (_ | (j | j)), rfl⟩ <;> simp only [family]
    · simp
    · simp [Ring.lie_def]
    · rw [lie_gen_der b hb]; exact mem b (some (some (.inr j)))
    · rw [pos, obs, smooth_lemma_2_14_1]; exact mem b (some (some (.inl j)))
    · simp [Ring.lie_def]
    · simp
    · simp [Ring.lie_def]
    · simp [Ring.lie_def]
    · apply hneg; rw [lie_gen_der b hb]; exact mem b (some (some (.inr i)))
    · simp [Ring.lie_def]
    · rw [smooth_lie_D_D, curvature b hb, M_zero]; exact (V b).zero_mem
    · exact hdx i j
    · apply hneg; rw [pos, obs, smooth_lemma_2_14_1]; exact mem b (some (some (.inl i)))
    · simp [Ring.lie_def]
    · exact hneg (hdx j i)
    · rw [lie_M_M]; exact (V b).zero_mem
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_lie]; exact (V b).add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [lie_add]; exact (V b).add_mem h₁ h₂
  | smul_left _ _ _ _ _ h => rw [smul_lie]; exact (V b).smul_mem _ h
  | smul_right _ _ _ _ _ h => rw [lie_smul]; exact (V b).smul_mem _ h

include hb in
/-- The four types of operators account for all Lie words. -/
theorem span_eq (hn : 1 ≤ n) :
    (algebra b).toSubmodule = Submodule.span ℝ (Set.range (family b)) := by
  let K : LieSubalgebra ℝ (EndOp (n+1)) := ⟨V b, closed b hb⟩
  have hL : gen b ∈ algebra b := smooth_generator_mem
  have hX (i : Fin n) : pos i ∈ algebra b := smooth_observation_mem i
  have hD (i : Fin n) : der b i ∈ algebra b := by
    rw [der, ← smooth_lemma_2_14_1 _ (smoothEta (drift b) obs)]
    exact (algebra b).lie_mem hL (hX i)
  apply le_antisymm
  · suffices algebra b ≤ K from fun _ h => this h
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact mem b none
    · exact mem b (some (some (.inr j)))
  · apply Submodule.span_le.mpr
    rintro _ ⟨_ | (_ | (i | i)), rfl⟩
    · exact hL
    · let j : Fin n := ⟨0, hn⟩
      have h := (algebra b).lie_mem (hD j) (hX j)
      rw [smooth_lie_D_M, obs, pdDer_X, ite_eq_left rfl, M_one] at h
      exact h
    · exact hD i
    · exact hX i

private theorem delta_one (i : Fin (n+1)) : delta i 1 = 0 := by
  rw [delta_apply, one_lie_end]

/-- Reading the coefficients of an arbitrary multiplier in the span. -/
private theorem coefficients (c : Index n → ℝ) (u : Fn (n+1))
    (h : ∑ k, c k • family b k = M ℝ u) :
    c none = 0 ∧ (∀ i, c (some (some (.inl i))) = 0) ∧
      u = c (some none) • 1 + ∑ i, c (some (some (.inr i))) • obs i := by
  simp only [Fintype.sum_option, Fintype.sum_sum_type, family] at h
  have hL := congrArg (delta (Fin.last n)) h
  simp only [map_add, map_smul, map_sum, gen, der, pos, obs, delta_L, delta_D, delta_one,
    delta_M, Fin.castSucc_ne_last, ↓reduceIte, smul_zero, Finset.sum_const_zero, add_zero] at hL
  have hL' := congrArg (delta (Fin.last n)) hL
  rw [map_smul, delta_D, ite_eq_left rfl, map_zero] at hL'
  have h₀ := (smul_eq_zero.mp hL').resolve_right end_one_ne_zero
  rw [h₀, zero_smul, zero_add] at h
  have h₁ (j : Fin n) : c (some (some (.inl j))) = 0 := by
    have hj := congrArg (delta j.castSucc) h
    simp only [map_add, map_sum, map_smul, der, pos, delta_D, delta_one, delta_M, smul_zero,
      Finset.sum_const_zero, zero_add, add_zero, Fin.castSucc_inj, smul_ite] at hj
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at hj
    exact (smul_eq_zero.mp hj).resolve_right end_one_ne_zero
  refine ⟨h₀,h₁,?_⟩
  apply M_injective (R := ℝ)
  rw [← h, M_add, M_smul, M_one, M_sum]
  simp only [h₁, zero_smul, Finset.sum_const_zero, zero_add, pos, M_smul]

private theorem smooth_unit_ne_zero : (1 : Fn (n+1)) ≠ 0 := by
  intro h
  have hh : (1 : ℝ) = 0 := congrArg (fun g : Fn (n+1) => g 0) h
  exact one_ne_zero hh

/-- The family is independent even before the drift is assumed to be vertical. -/
theorem independent : LinearIndependent ℝ (family b) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [← M_zero] at hc
  obtain ⟨h₀,h₁,h⟩ := coefficients b c 0 hc
  have h₂ (j : Fin n) : c (some (some (.inr j))) = 0 := by
    have hj := congrArg (pdDer j.castSucc) h
    simp only [map_zero, map_add, map_sum, Derivation.map_smul, Derivation.map_one_eq_zero,
      obs, pdDer_X, Fin.castSucc_inj, smul_ite, smul_zero, zero_add] at hj
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)] at hj
    exact (smul_eq_zero.mp hj.symm).resolve_right smooth_unit_ne_zero
  simp only [h₂, zero_smul, Finset.sum_const_zero, add_zero] at h
  have hh := congrArg (fun g : Fn (n+1) => g 0) h
  simp only [Smooth.zero_apply, Smooth.smul_apply, Smooth.one_apply, mul_one] at hh
  rintro (_ | (_ | (i | i)))
  · exact h₀
  · exact hh.symm
  · exact h₁ i
  · exact h₂ i

include hb in
theorem finite (hn : 1 ≤ n) : Module.Finite ℝ (algebra b) := by
  change Module.Finite ℝ (algebra b).toSubmodule
  rw [span_eq b hb hn]
  exact Module.Finite.span_of_finite ℝ (Set.finite_range _)

include hb in
/-- The dimension is twice the dimension of the state space. -/
theorem dimension (hn : 1 ≤ n) : Module.finrank ℝ (algebra b) = 2 * (n+1) := by
  change Module.finrank ℝ (algebra b).toSubmodule = _
  rw [span_eq b hb hn, finrank_span_eq_card (independent b)]
  simp [Index]
  omega

include hb in
/-- A homogeneous linear form belongs precisely when its last coefficient vanishes. -/
theorem linear_iff (hn : 1 ≤ n) (a : Coefficients (n+1)) :
    a ∈ smoothLinearSpace (algebra b) ↔ a (Fin.last n) = 0 := by
  change M ℝ (∑ i, a i • X i) ∈ (algebra b).toSubmodule ↔ _
  constructor
  · rw [span_eq b hb hn, Submodule.mem_span_range_iff_exists_fun]
    rintro ⟨c, hc⟩
    obtain ⟨_,_,h⟩ := coefficients b c _ hc
    have hh := congrArg (pdDer (Fin.last n)) h
    simp only [map_add, map_sum, Derivation.map_smul, Derivation.map_one_eq_zero,
      obs, pdDer_X, Ne.symm (Fin.castSucc_ne_last _),
      smul_ite, smul_zero, zero_add] at hh
    simpa [smooth_unit_ne_zero] using hh
  · intro ha
    rw [Fin.sum_univ_castSucc, ha, zero_smul, add_zero, M_sum]
    apply Submodule.sum_mem
    intro i _
    rw [M_smul]
    exact (algebra b).smul_mem _ (smooth_observation_mem i)

include hb in
theorem rank (hn : 1 ≤ n) : Module.finrank ℝ (smoothLinearSpace (algebra b)) = n := by
  let p : Coefficients (n+1) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (Fin.last n)).toLinearMap
  have h : smoothLinearSpace (algebra b) = p.ker := Submodule.ext (linear_iff b hb hn)
  have hp : p.range = ⊤ := LinearMap.range_eq_top.mpr fun a =>
    ⟨EuclideanSpace.single (Fin.last n) a, by simp [p]⟩
  have hd := p.finrank_range_add_finrank_ker
  rw [hp, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hd
  rw [h]
  omega

include hb in
/-- Apply the main theorem to the verified hypotheses. -/
theorem affine (hn : 1 ≤ n) (u : Fn (n+1)) (hu : M ℝ u ∈ algebra b) :
    ∃ (c : ℝ) (a : Fin (n+1) → ℝ), ∀ x, u x = c + ∑ i, a i * x i :=
  strongMitterCorankOne (by omega) (drift b) obs (finite b hb hn)
    (by simpa using rank b hb hn) u hu

open scoped ContDiff

/-- Pull a one-variable smooth function back to the last coordinate. -/
def onLast (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : Fn (n+1) :=
  Smooth.mk (g ∘ (X (Fin.last n)).1) (hg.comp (X (Fin.last n)).contDiff)

theorem vertical_onLast {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Vertical (Fin.last n) (onLast n hg) := by
  intro i hi
  apply Smooth.ext
  intro x
  let y := X (Fin.last n)
  change (fderiv ℝ (g ∘ y.1) x) (Pi.single i 1) = 0
  rw [fderiv_comp x ((hg.differentiable (by simp)).differentiableAt) (y.differentiableAt x),
    ContinuousLinearMap.comp_apply]
  have he : fderiv ℝ y.1 x (Pi.single i 1) = 0 := by
    change pdDer i (X (Fin.last n)) x = 0
    rw [pdDer_X, ite_eq_right hi, Smooth.zero_apply]
  rw [he, map_zero]

/-- In particular this includes the sine drift from the manuscript. -/
theorem sine (hn : 1 ≤ n) :
    let E := algebra (onLast n (g := Real.sin) Real.contDiff_sin)
    Module.Finite ℝ E ∧ Module.finrank ℝ E = 2 * (n+1) ∧
      Module.finrank ℝ (smoothLinearSpace E) = n :=
  ⟨finite _ (vertical_onLast _) hn, dimension _ (vertical_onLast _) hn,
    rank _ (vertical_onLast _) hn⟩

end

end MitterLean.Examples.Separated
