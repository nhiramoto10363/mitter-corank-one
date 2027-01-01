module

public import MitterLean.Constant.WithLast
public import MitterLean.Constant.CoupledGrowth
public import MitterLean.Normalization.ProjectionDiagonalization

@[expose] public section

/-!
# Constant curvature when the support is visible

For a zero last column, one uses closure on the visible coordinates.
For a nonzero last column, the degree bound for the potential follows
from two growth results. This gives the canonical case of Yu–Jiao–Yau
(2024), Theorem 1.1.
-/

open scoped BigOperators

namespace MitterLean.CorankOneVisibleSupport

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra CorankOneEuler CorankOnePolynomial
open CorankOneConstantCurvature

noncomputable section

set_option maxHeartbeats 400000

variable {n : ℕ}

/-! ## Lemma 3.5 with a shift -/

/-- The coefficient of `z^d` in `(z + c) ∂_z g`. -/
theorem coeff_eulerS_tail (z : Fin n) (c : ℝ) (g : Poly n) (d : ℕ) :
    (eulerS {z} (fun _ : Fin n => c) g).coeff (Finsupp.single z d) =
      (d : ℝ) * g.coeff (Finsupp.single z d) +
        c * (((d + 1 : ℕ) : ℝ) * g.coeff (Finsupp.single z (d + 1))) := by
  classical
  have hadd (p q : Poly n) (m : Fin n →₀ ℕ) : (p + q).coeff m = p.coeff m + q.coeff m := rfl
  unfold eulerS xs
  rw [Finset.sum_singleton, add_mul, hadd, coeff_C_mul, coeff_pderiv, ← Finsupp.single_add]
  congr 1
  · cases d with
    | zero => simp [coeff_X_mul']
    | succ e =>
      rw [coeff_X_mul', ite_eq_left (by simp), coeff_pderiv, ← Finsupp.single_tsub,
        ← Finsupp.single_add]
      simp
      ring
  · simp only [Finsupp.single_eq_same]
    push_cast
    ring

/-- The recursion behind the shifted Lemma 3.5: `½ 𝓔² + 𝓔` with `𝓔 = (z + c) ∂_z` is injective
on the coefficients of degree at least four, from the top down. -/
theorem seq_vanish (c : ℝ) (a b : ℕ → ℝ) (N : ℕ) (hN : ∀ d : ℕ, N < d → a d = 0)
    (hb : ∀ d : ℕ, b d = (d : ℝ) * a d + c * (((d + 1 : ℕ) : ℝ) * a (d + 1)))
    (he : ∀ d : ℕ, 3 ≤ d →
      (2⁻¹ : ℝ) * ((d : ℝ) * b d + c * (((d + 1 : ℕ) : ℝ) * b (d + 1))) + b d = 0) :
    ∀ d : ℕ, 4 ≤ d → a d = 0 := by
  have key : ∀ k d : ℕ, 4 ≤ d → N < d + k → a d = 0 := by
    intro k
    induction k with
    | zero => exact fun d _ h => hN d (by omega)
    | succ k ih =>
      intro d hd h
      have h1 := ih (d + 1) (by omega) (by omega)
      have h2 := ih (d + 1 + 1) (by omega) (by omega)
      have hbd : b d = (d : ℝ) * a d := by rw [hb, h1]; ring
      have hbd1 : b (d + 1) = 0 := by rw [hb, h1, h2]; ring
      have h3 := he d (by omega)
      rw [hbd, hbd1] at h3
      have hd0 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h4 : a d * ((d : ℝ) * ((d : ℝ) + 2)) = 0 := by linear_combination 2 * h3
      rcases mul_eq_zero.mp h4 with h | h
      · exact h
      · nlinarith
  exact fun d hd => key (N + 1) d hd (by omega)

section Tail

variable {s : OperatorSystem n} {z : Fin n}

/-- **Lemma 3.5.** No shifted square of the tail coordinate is in `E`. -/
theorem shifted_sq_tail_not_mem (hn : 2 ≤ n) (hs : s.Normalized) (hf : s.FiniteDimensional)
    (hΩ : s.OmegaConstant) (hz : z.val = n - 1) (c : ℝ) :
    M ((X z + C c) ^ 2 : Poly n) ∉ s.algebra := by
  classical
  intro hp
  choose W hW using hΩ
  have hsq : sqSum {z} (fun _ : Fin n => c) = (X z + C c) ^ 2 := by simp [sqSum, xs]
  have hp' : M (sqSum {z} (fun _ : Fin n => c)) ∈ s.algebra := by rw [hsq]; exact hp
  have hωz : ∀ a, ω s.drift z a = 0 := by
    intro a
    by_cases ha : a = z
    · subst ha
      simp [ω]
    · exact CorankOneGrowth.ω_eq_zero_of_sqSum_mem s.drift s.eta {z} _ s.generator_mem hp'
        (Finset.mem_singleton_self z) ha
        (fun i hi => OperatorSystem.X_mem hs (visible_of_ne hz hi)) (X_tail_not_mem hs hz)
        (fun i => W i a) (fun i _ => hW i a)
  have hchain : M (chain {z} (fun _ : Fin n => c) s.eta) ∈ s.algebra :=
    euler_chain_mem s.drift s.eta {z} _
      (fun i hi a => by rw [Finset.mem_singleton.mp hi]; exact hωz a)
      s.generator_mem hp' (one_mem' hs hn)
  have hder : ∀ i, i ≠ z → (pderiv i s.eta).totalDegree ≤ 2 := fun i hi =>
    OperatorSystem.degree_le_two hf
      (pderiv_eta_mem hs hz hW hi (by rw [ω_antisymm, hωz i, neg_zero]))
  have hpure : ∀ d, 4 ≤ d → s.eta.coeff (Finsupp.single z d) = 0 := by
    refine seq_vanish c (fun d => s.eta.coeff (Finsupp.single z d))
      (fun d => (eulerS {z} (fun _ : Fin n => c) s.eta).coeff (Finsupp.single z d))
      s.eta.totalDegree ?_ (fun d => coeff_eulerS_tail z c s.eta d) ?_
    · intro d hd
      by_contra hne
      have := le_totalDegree (mem_support_iff.mpr hne)
      rw [Finsupp.sum_single_index rfl] at this
      omega
    · intro d hd
      have hc0 : (chain {z} (fun _ : Fin n => c) s.eta).coeff (Finsupp.single z d) = 0 := by
        by_contra hne
        have h1 := le_totalDegree (mem_support_iff.mpr hne)
        rw [Finsupp.sum_single_index rfl] at h1
        have h2 := OperatorSystem.degree_le_two hf hchain
        omega
      have hadd (p q : Poly n) (m : Fin n →₀ ℕ) : (p + q).coeff m = p.coeff m + q.coeff m :=
        rfl
      unfold chain at hc0
      rw [hadd, coeff_smul, smul_eq_mul, coeff_eulerS_tail] at hc0
      exact hc0
  have hη : s.eta.totalDegree ≤ 3 := by
    unfold totalDegree
    refine Finset.sup_le fun m hm => ?_
    rw [mem_support_iff] at hm
    by_cases hex : ∃ i, i ≠ z ∧ m i ≠ 0
    · obtain ⟨i, hi, hmi⟩ := hex
      exact degree_le_three_of_pderiv s.eta z hder hm hi hmi
    · push Not at hex
      by_contra hgt
      have hsum : (m.sum fun _ e => e) = m z := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.sum_eq_single z (fun i _ hi => hex i hi) (by simp)
      have hm' : m = Finsupp.single z (m z) := by
        ext i
        by_cases hi : i = z
        · subst hi
          simp
        · simp [hex i hi, Finsupp.single_eq_of_ne hi]
      apply hm
      rw [hm']
      exact hpure (m z) (by omega)
  have h := allAffine_of_eta_degree_le_three s (fun i j => ⟨_, hW i j⟩) hη _ hp
  have hdeg : ((X z + C c) ^ 2 : Poly n).totalDegree = 2 := by
    have hcoeff : ((X z + C c) ^ 2 : Poly n).coeff (Finsupp.single z 2) ≠ 0 := by
      have e : ((X z + C c) ^ 2 : Poly n) =
          monomial (Finsupp.single z 2) 1 + (C (2 * c) * X z + C (c ^ 2)) := by
        rw [← X_pow_eq_monomial]
        simp only [map_mul, map_pow, map_ofNat]
        ring
      have hadd (p q : Poly n) (m : Fin n →₀ ℕ) : (p + q).coeff m = p.coeff m + q.coeff m :=
        rfl
      rw [e, hadd, coeff_monomial, ite_eq_left rfl]
      have h0 : (C (2 * c) * X z + C (c ^ 2) : Poly n).coeff (Finsupp.single z 2) = 0 := by
        rw [hadd, coeff_C_mul, coeff_X, coeff_C]
        have h1 : Finsupp.single z 1 ≠ Finsupp.single z 2 := by
          intro h
          have := congrArg (fun m : Fin n →₀ ℕ => m z) h
          simp at this
        have h2 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single z 2 := by
          intro h
          have := congrArg (fun m : Fin n →₀ ℕ => m z) h
          simp at this
        rw [ite_eq_right h1, ite_eq_right h2]
        ring
      rw [h0]
      norm_num
    have := le_totalDegree (mem_support_iff.mpr hcoeff)
    rw [Finsupp.sum_single_index rfl] at this
    omega
  omega

/-- No nonzero `a z² + b z` is in `E` (Lemma 3.5 after completing the square, and `z ∉ E`). -/
theorem tail_quadratic_eq_zero (hn : 2 ≤ n) (hs : s.Normalized) (hf : s.FiniteDimensional)
    (hΩ : s.OmegaConstant) (hz : z.val = n - 1) {a b : ℝ}
    (ht : M (C a * X z ^ 2 + C b * X z : Poly n) ∈ s.algebra) : a = 0 ∧ b = 0 := by
  classical
  have ha : a = 0 := by
    by_contra hne
    apply shifted_sq_tail_not_mem hn hs hf hΩ hz (b / (2 * a))
    have h1 : (C a⁻¹ * C a : Poly n) = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    have h2 : (C a⁻¹ * C b : Poly n) = C 2 * C (b / (2 * a)) := by
      rw [← map_mul, ← map_mul]
      congr 1
      field_simp
    have e : ((X z + C (b / (2 * a))) ^ 2 : Poly n) =
        a⁻¹ • (C a * X z ^ 2 + C b * X z) + C ((b / (2 * a)) ^ 2) := by
      rw [smul_eq_C_mul]
      calc ((X z + C (b / (2 * a))) ^ 2 : Poly n)
          = 1 * X z ^ 2 + (C 2 * C (b / (2 * a))) * X z + C ((b / (2 * a)) ^ 2) := by
            simp only [map_pow, map_ofNat]
            ring
        _ = (C a⁻¹ * C a) * X z ^ 2 + (C a⁻¹ * C b) * X z + C ((b / (2 * a)) ^ 2) := by
            rw [h1, h2]
        _ = _ := by ring
    rw [e, M_add, M_smul, M_C, Algebra.algebraMap_eq_smul_one]
    exact s.algebra.add_mem (s.algebra.smul_mem _ ht) (s.algebra.smul_mem _ (one_mem' hs hn))
  refine ⟨ha, ?_⟩
  by_contra hne
  have h := s.algebra.smul_mem b⁻¹ ht
  rw [← M_smul, ha, map_zero, zero_mul, zero_add, smul_eq_C_mul, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ hne, map_one, one_mul] at h
  exact X_tail_not_mem hs hz h

/-- A multiplier of `E` of visible degree at most one is affine in the visible coordinates. -/
theorem affine_of_wle_one (hn : 2 ≤ n) (hs : s.Normalized) (hf : s.FiniteDimensional)
    (hΩ : s.OmegaConstant) (hz : z.val = n - 1) {q : Poly n} (hq : M q ∈ s.algebra)
    (hw : WLe (visWeight z) 1 q) : CorankOneClosure.affine (Finset.univ.erase z) q := by
  obtain ⟨a, b, ht, haff⟩ := tail_form hn hs hf hz hq hw
  obtain ⟨ha, hb⟩ := tail_quadratic_eq_zero hn hs hf hΩ hz ht
  exact haff ha hb

/-! ## All `ω_{iz} = 0`: the closure V -/

/-- **Lemma 3.7, uncoupled case.** If the tail column of the constant Ω vanishes, every
multiplier is affine. No quadratic element is needed. -/
theorem allAffine_of_omega_tail_zero (hn : 2 ≤ n) (hs : s.Normalized) (hf : s.FiniteDimensional)
    (hΩ : s.OmegaConstant) (hz : z.val = n - 1) (hωiz : ∀ i, ω s.drift i z = 0) :
    s.AllAffine := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Fin n → Fin n → ℝ, ∀ i j, ω s.drift i j = C (W i j) :=
    ⟨fun i j => (hΩ i j).choose, fun i j => (hΩ i j).choose_spec⟩
  have hmem : ∀ i, i ≠ z → M (pderiv i s.eta) ∈ s.algebra := fun i hi =>
    pderiv_eta_mem hs hz hW hi (hωiz i)
  have hη3 : WLe (visWeight z) 3 s.eta :=
    wle_vis_three_of_pderiv s.eta z fun i hi => OperatorSystem.degree_le_two hf (hmem i hi)
  obtain ⟨hη2, hobsw⟩ := operator_degree_constraint s (visWeight z) hη3
  refine allAffine_of_closure s (Finset.univ.erase z) W (fun i _ j => hW i j) ?_ ?_ ?_
  · intro i _ j hj
    have hjz : j = z := by simpa using hj
    have h := hW i j
    rw [hjz, hωiz i] at h
    rw [hjz]
    exact (C_eq_zero.mp h.symm)
  · intro i hi
    have hne := Finset.ne_of_mem_erase hi
    exact affine_of_wle_one hn hs hf hΩ hz (hmem i hne)
      (hη2.pderiv_pred i (by simp [visWeight, hne]))
  · intro j
    exact affine_of_wle_one hn hs hf hΩ hz (s.observation_mem j) (hobsw j)

end Tail

/-! ## The support of the quadratic parts -/

theorem sub_single_add {m : Fin n →₀ ℕ} {i : Fin n} (h : m i ≠ 0) :
    m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
  classical
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_same]
    omega
  · simp [Finsupp.single_eq_of_ne hj]

theorem weight_vis_eq_sum (z : Fin n) (m : Fin n →₀ ℕ) :
    Finsupp.weight (visWeight z) m = ∑ i ∈ Finset.univ.erase z, m i := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
  have h0 : m z • visWeight z z = 0 := by simp [visWeight]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [visWeight, Finset.ne_of_mem_erase hi]

theorem sum_eq_weight_vis_add (z : Fin n) (m : Fin n →₀ ℕ) :
    (m.sum fun _ e => e) = Finsupp.weight (visWeight z) m + m z := by
  classical
  rw [weight_vis_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z), add_comm]

theorem pure_eq {z : Fin n} {m : Fin n →₀ ℕ} (h : ∀ i, i ≠ z → m i = 0) :
    m = Finsupp.single z (m z) := by
  classical
  ext i
  by_cases hi : i = z
  · subst hi
    simp
  · simp [h i hi, Finsupp.single_eq_of_ne hi]

section Support

variable {s : OperatorSystem n} {z : Fin n}

/-- `𝓔_S q ∈ E` for a multiplier `q ∈ E`, when `p = ∑_{i ∈ S} x_i² ∈ E`. -/
theorem eulerS_mem (hn : 2 ≤ n) (hs : s.Normalized) {S : Finset (Fin n)}
    (hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra) {q : Poly n} (hq : M q ∈ s.algebra) :
    M (eulerS S (0 : Fin n → ℝ) q) ∈ s.algebra := by
  have hK := K_mem s.drift s.eta S 0 s.generator_mem hp (one_mem' hs hn)
  have h := s.algebra.lie_mem hq hK
  rw [lie_M_K] at h
  have h' := s.algebra.neg_mem h
  rwa [neg_neg] at h'

/-- With the full visible square sum in `E`, no multiplier of `E` has a `z²` term. -/
theorem zz_coeff_eq_zero (hn : 2 ≤ n) (hs : s.Normalized) (hf : s.FiniteDimensional)
    (hΩ : s.OmegaConstant) (hz : z.val = n - 1)
    (hp : M (sqSum (Finset.univ.erase z) (0 : Fin n → ℝ)) ∈ s.algebra)
    {q : Poly n} (hq : M q ∈ s.algebra) :
    q.coeff (Finsupp.single z 1 + Finsupp.single z 1) = 0 := by
  classical
  have hE := eulerS_mem hn hs hp hq
  let r : Poly n := q - (2⁻¹ : ℝ) • eulerS (Finset.univ.erase z) (0 : Fin n → ℝ) q
  have hr : M r ∈ s.algebra := by
    simp only [r, M_sub, M_smul]
    exact s.algebra.sub_mem hq (s.algebra.smul_mem _ hE)
  have hcoeff (m : Fin n →₀ ℕ) : r.coeff m =
      (1 - 2⁻¹ * ((Finsupp.weight (visWeight z) m : ℕ) : ℝ)) * q.coeff m := by
    have hsub (p₁ p₂ : Poly n) : (p₁ - p₂).coeff m = p₁.coeff m - p₂.coeff m := rfl
    simp only [r, hsub, coeff_smul, smul_eq_mul, coeff_eulerS, weight_vis_eq_sum]
    ring
  have hw : WLe (visWeight z) 1 r := by
    intro m hm
    rw [hcoeff] at hm
    have hq0 := right_ne_zero_of_mul hm
    have hfac := left_ne_zero_of_mul hm
    have h2 := (le_totalDegree (mem_support_iff.mpr hq0)).trans
      (OperatorSystem.degree_le_two hf hq)
    have h3 := weight_vis_le z m
    by_contra hgt
    have h4 : Finsupp.weight (visWeight z) m = 2 := by omega
    apply hfac
    rw [h4]
    norm_num
  have haff := affine_of_wle_one hn hs hf hΩ hz hr hw
  have hdeg := CorankOneClosure.totalDegree_le_one_of_affine _ haff
  have hr0 : r.coeff (Finsupp.single z 1 + Finsupp.single z 1) = 0 := by
    by_contra hne
    have := le_totalDegree (mem_support_iff.mpr hne)
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at this
    omega
  rw [hcoeff] at hr0
  have hw0 : Finsupp.weight (visWeight z) (Finsupp.single z 1 + Finsupp.single z 1) = 0 := by
    rw [map_add, Finsupp.weight_single]
    simp [visWeight]
  rw [hw0] at hr0
  simpa using hr0

/-- **Support of the quadratic parts.** With `p = ∑_{i ∈ S} x_i² ∈ E`, `z ∉ S`, and either
`S` all visible coordinates or the maximal quadratic rank equal to `|S|`, the quadratic part
of every multiplier of `E` is supported on `S × S`. -/
theorem quadraticCoeff_support (hn : 2 ≤ n) (hs : s.Normalized) (hf : s.FiniteDimensional)
    (hΩ : s.OmegaConstant) (hz : z.val = n - 1) {S : Finset (Fin n)}
    (hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra)
    (hr : S = Finset.univ.erase z ∨ s.quadraticRank = S.card)
    {q : Poly n} (hq : M q ∈ s.algebra) :
    ∀ i j, i ∉ S ∨ j ∉ S → quadraticCoeff q i j = 0 := by
  classical
  have hfin : Module.Finite ℝ s.algebra := hf
  have hform := quadratic_affine_of_totalDegree_le_two (OperatorSystem.degree_le_two hf hq)
  rcases hr with rfl | hr
  · have hspan : ∀ p : Poly n, p.IsHomogeneous 1 → M p ∈ s.algebra →
        p ∈ Submodule.span ℝ (X '' {i : Fin n | i.val < n - 1}) := by
      intro p hh hm
      rw [← hs]
      exact ⟨hh, hm⟩
    have hcross (i : Fin n) (hi : i ≠ z) :
        q.coeff (Finsupp.single i 1 + Finsupp.single z 1) = 0 :=
      cross_coeff_eq_zero_of_linear_space (r := n - 1) s.generator_mem
        (fun k hk => OperatorSystem.X_mem hs hk) hspan hq i z (visible_of_ne hz hi)
        (by rw [hz])
    intro i j hij
    have hij' : i = z ∨ j = z := by simpa using hij
    have hc : q.coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
      by_cases hi : i = z
      · by_cases hj : j = z
        · rw [hi, hj]
          exact zz_coeff_eq_zero hn hs hf hΩ hz hp hq
        · rw [hi, add_comm]
          exact hcross j hj
      · have hj : j = z := hij'.resolve_left hi
        rw [hj]
        exact hcross i hi
    simp [quadraticCoeff, hc]
  · have hA : Matrix.IsSymm (quadraticCoeff q : Matrix (Fin n) (Fin n) ℝ) :=
      Matrix.IsSymm.ext fun i j => quadraticCoeff_symm q j i
    have hq' : M (OperatorSystem.expanded (q.coeff 0) (fun i => q.coeff (Finsupp.single i 1))
        (quadraticCoeff q)) ∈ s.algebra := by
      have e : OperatorSystem.expanded (q.coeff 0) (fun i => q.coeff (Finsupp.single i 1))
          (quadraticCoeff q) = q := hform.symm
      rw [e]
      exact hq
    exact OperatorSystem.quadratic_support hp hr _ _ _ hA hq'

/-- The Euler criterion: a multiplier of `E` whose quadratic part is supported on `S × S` and
whose image under `𝓔_S + κ` (`κ ≥ 0`) has degree at most one, has degree at most one. -/
theorem euler_degree_le_one (hf : s.FiniteDimensional) {S : Finset (Fin n)} {q : Poly n}
    (hq : M q ∈ s.algebra) (hsup : ∀ i j, i ∉ S ∨ j ∉ S → quadraticCoeff q i j = 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hg : (eulerS S (0 : Fin n → ℝ) q + κ • q).totalDegree ≤ 1) : q.totalDegree ≤ 1 := by
  have hd2 := OperatorSystem.degree_le_two hf hq
  have hform := quadratic_affine_of_totalDegree_le_two hd2
  have e : OperatorSystem.expanded (q.coeff 0) (fun i => q.coeff (Finsupp.single i 1))
      (quadraticCoeff q) = q := hform.symm
  refine OperatorSystem.totalDegree_le_one_of_euler hκ hd2 (fun m hm hc => ?_) hg
  rw [← e] at hc
  exact OperatorSystem.sdegree_ne_zero_of_support _ _ _ hsup m hm hc

end Support

/-! ## The visible Hessian of η and the decomposition of `∂_i η` -/

theorem pderiv_eulerS (S : Finset (Fin n)) (i : Fin n) (g : Poly n) :
    pderiv i (eulerS S (0 : Fin n → ℝ) g) =
      eulerS S (0 : Fin n → ℝ) (pderiv i g) + (if i ∈ S then (1 : ℝ) else 0) • pderiv i g := by
  classical
  unfold eulerS
  rw [map_sum]
  simp_rw [pderiv_mul, pderiv_xs, pderiv_comm i]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp [hi]
    · intro l _ hl
      simp [hl]
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro l hl
      have : l ≠ i := fun h => hi (h ▸ hl)
      simp [this]

theorem degree_le_succ_of_pderiv (p : Poly n) (z : Fin n) (d : ℕ)
    (h : ∀ i, i ≠ z → (pderiv i p).totalDegree ≤ d) {m : Fin n →₀ ℕ} (hm : p.coeff m ≠ 0)
    {i : Fin n} (hi : i ≠ z) (hmi : m i ≠ 0) : (m.sum fun _ e => e) ≤ d + 1 := by
  classical
  have hm' := sub_single_add hmi
  have hc : (pderiv i p).coeff (m - Finsupp.single i 1) ≠ 0 := by
    rw [coeff_pderiv, hm']
    exact mul_ne_zero hm (Nat.cast_add_one_ne_zero _)
  have hle := (le_totalDegree (mem_support_iff.mpr hc)).trans (h i hi)
  have hsum : (m.sum fun _ e => e) = ((m - Finsupp.single i 1).sum fun _ e => e) + 1 := by
    conv_lhs => rw [← hm']
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
  omega

theorem wle_vis_succ_of_pderiv (p : Poly n) (z : Fin n) (d : ℕ)
    (h : ∀ i, i ≠ z → WLe (visWeight z) d (pderiv i p)) : WLe (visWeight z) (d + 1) p := by
  classical
  intro m hm
  by_cases hex : ∃ i, i ≠ z ∧ m i ≠ 0
  · obtain ⟨i, hi, hmi⟩ := hex
    have hm' := sub_single_add hmi
    have hc : (pderiv i p).coeff (m - Finsupp.single i 1) ≠ 0 := by
      rw [coeff_pderiv, hm']
      exact mul_ne_zero hm (Nat.cast_add_one_ne_zero _)
    have hle := h i hi _ hc
    rw [← hm', map_add, Finsupp.weight_single]
    simp only [visWeight, hi, ite_false, smul_eq_mul, mul_one]
    omega
  · push Not at hex
    rw [weight_vis_eq_zero z m hex]
    omega

theorem totalDegree_le_zero_of_vis {z : Fin n} {h : Poly n} (hw : WLe (visWeight z) 0 h)
    (hz : pderiv z h = 0) : h.totalDegree ≤ 0 := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff] at hm
  have h1 := hw m hm
  rw [sum_eq_weight_vis_add z m]
  have hmz : m z = 0 := by
    by_contra hne
    have hm' := sub_single_add hne
    have hc : (pderiv z h).coeff (m - Finsupp.single z 1) ≠ 0 := by
      rw [coeff_pderiv, hm']
      exact mul_ne_zero hm (Nat.cast_add_one_ne_zero _)
    rw [hz] at hc
    exact hc rfl
  omega

/-- The part of `g` depending on `z` alone, as a univariate polynomial. -/
def tailPart (z : Fin n) (g : Poly n) : Polynomial ℝ :=
  ∑ m ∈ g.support.filter (fun m => ∀ i, i ≠ z → m i = 0),
    Polynomial.monomial (m z) (g.coeff m)

theorem coeff_zpoly_tailPart (z : Fin n) (g : Poly n) (m : Fin n →₀ ℕ) :
    (CorankOneGrowth.zpoly z (tailPart z g)).coeff m =
      if ∀ i, i ≠ z → m i = 0 then g.coeff m else 0 := by
  classical
  unfold tailPart CorankOneGrowth.zpoly
  rw [map_sum, coeff_sum]
  have hterm : ∀ m' ∈ g.support.filter (fun m => ∀ i, i ≠ z → m i = 0),
      (Polynomial.aeval (X z : Poly n) (Polynomial.monomial (m' z) (g.coeff m'))).coeff m =
        if m' = m then g.coeff m' else 0 := by
    intro m' hm'
    have hpure := (Finset.mem_filter.mp hm').2
    rw [Polynomial.aeval_monomial, algebraMap_eq, C_mul_X_pow_eq_monomial, coeff_monomial,
      ← pure_eq hpure]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hpure : ∀ i, i ≠ z → m i = 0
  · by_cases hc : g.coeff m = 0
    · simp [hc]
    · simp [hc]
  · simp [hpure]

theorem coeff_sub_tailPart (z : Fin n) (g : Poly n) (m : Fin n →₀ ℕ) :
    (g - CorankOneGrowth.zpoly z (tailPart z g)).coeff m =
      if ∀ i, i ≠ z → m i = 0 then 0 else g.coeff m := by
  have hsub (p₁ p₂ : Poly n) : (p₁ - p₂).coeff m = p₁.coeff m - p₂.coeff m := rfl
  rw [hsub, coeff_zpoly_tailPart]
  split_ifs <;> simp

theorem totalDegree_sub_tailPart_le (z : Fin n) (g : Poly n) (d : ℕ)
    (h : ∀ k, k ≠ z → (pderiv k g).totalDegree ≤ d) :
    (g - CorankOneGrowth.zpoly z (tailPart z g)).totalDegree ≤ d + 1 := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, coeff_sub_tailPart] at hm
  by_cases hpure : ∀ i, i ≠ z → m i = 0
  · rw [ite_eq_left hpure] at hm
    exact (hm rfl).elim
  · rw [ite_eq_right hpure] at hm
    push Not at hpure
    obtain ⟨i, hi, hmi⟩ := hpure
    exact degree_le_succ_of_pderiv g z d h hm hi hmi

theorem totalDegree_zpoly_le (z : Fin n) (φ : Polynomial ℝ) :
    (CorankOneGrowth.zpoly z φ).totalDegree ≤ φ.natDegree := by
  classical
  unfold CorankOneGrowth.zpoly
  rw [Polynomial.aeval_eq_sum_range]
  refine totalDegree_finsetSum_le fun d hd => ?_
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  have := Finset.mem_range.mp hd
  omega

theorem zpoly_smul (z : Fin n) (c : ℝ) (φ : Polynomial ℝ) :
    CorankOneGrowth.zpoly z (c • φ) = c • CorankOneGrowth.zpoly z φ := by
  unfold CorankOneGrowth.zpoly
  rw [map_smul]

/-! ## Membership of the Hessian, and the coupled case -/

section Coupled

variable {s : OperatorSystem n} {z : Fin n}

theorem mem_of_affine (hn : 2 ≤ n) (hs : s.Normalized) (hz : z.val = n - 1) {q : Poly n}
    (hq : CorankOneClosure.affine (Finset.univ.erase z) q) : M q ∈ s.algebra := by
  obtain ⟨a, b, rfl⟩ := hq
  simp only [M_add, M_sum, M_smul, M_C]
  refine s.algebra.add_mem ?_ (sum_mem fun i _ => ?_)
  · rw [Algebra.algebraMap_eq_smul_one]
    exact s.algebra.smul_mem _ (one_mem' hs hn)
  · exact s.algebra.smul_mem _
      (OperatorSystem.X_mem hs (visible_of_ne hz (Finset.ne_of_mem_erase i.2)))

/-- `Y_i = ω_{iz} D_z + ½ ∂_i η ∈ E` for a visible `i`. -/
theorem Y_mem (hs : s.Normalized) (hz : z.val = n - 1)
    {W : Fin n → Fin n → ℝ} (hW : ∀ i j, ω s.drift i j = C (W i j)) {i : Fin n} (hi : i ≠ z) :
    W i z • D s.drift z + M ((2⁻¹ : ℝ) • pderiv i s.eta) ∈ s.algebra := by
  classical
  have hY := OperatorSystem.lie_generator_D_mem hs (visible_of_ne hz hi)
  rw [OperatorSystem.lie_generator_D] at hY
  have h1 : ∑ a ∈ Finset.univ.erase z, M (ω s.drift i a) * D s.drift a ∈ s.algebra := by
    refine sum_mem fun a ha => ?_
    rw [hW i a, M_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact s.algebra.smul_mem _
      (OperatorSystem.D_mem hs (visible_of_ne hz (Finset.ne_of_mem_erase ha)))
  have h0 : ∑ a, pderiv a (ω s.drift i a) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hW i a, pderiv_C]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z), h0, zero_add] at hY
  have h2 := s.algebra.sub_mem hY h1
  have e : M (ω s.drift i z) * D s.drift z +
      ∑ a ∈ Finset.univ.erase z, M (ω s.drift i a) * D s.drift a +
        M ((2⁻¹ : ℝ) • pderiv i s.eta) -
      ∑ a ∈ Finset.univ.erase z, M (ω s.drift i a) * D s.drift a =
      W i z • D s.drift z + M ((2⁻¹ : ℝ) • pderiv i s.eta) := by
    rw [hW i z, M_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    abel
  rwa [e] at h2

/-- `∂_i ∂_j η ∈ E` for visible `i`, `j`. -/
theorem hessian_mem (hn : 2 ≤ n) (hs : s.Normalized) (hz : z.val = n - 1)
    {W : Fin n → Fin n → ℝ} (hW : ∀ i j, ω s.drift i j = C (W i j)) {i j : Fin n}
    (hi : i ≠ z) (hj : j ≠ z) : M (pderiv i (pderiv j s.eta)) ∈ s.algebra := by
  have h := s.algebra.lie_mem (OperatorSystem.D_mem hs (visible_of_ne hz hi))
    (Y_mem hs hz hW hj)
  rw [lie_add, lie_smul, lie_D_D, lie_D_M, hW z i, M_C, Algebra.algebraMap_eq_smul_one,
    Derivation.map_smul, M_smul] at h
  have h1 := s.algebra.sub_mem h
    (s.algebra.smul_mem (W j z) (s.algebra.smul_mem (W z i) (one_mem' hs hn)))
  rw [add_sub_cancel_left] at h1
  have h2 := s.algebra.smul_mem (2 : ℝ) h1
  rwa [smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul] at h2

/-- `𝓔_S ∂_j η ∈ E` for a visible `j` (the Euler bracket of Lemma 3.7). -/
theorem euler_pderiv_eta_mem (hn : 2 ≤ n) (hs : s.Normalized) (hz : z.val = n - 1)
    {W : Fin n → Fin n → ℝ} (hW : ∀ i j, ω s.drift i j = C (W i j)) {S : Finset (Fin n)}
    (hzS : z ∉ S) (hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra) {j : Fin n} (hj : j ≠ z) :
    M (eulerS S (0 : Fin n → ℝ) (pderiv j s.eta)) ∈ s.algebra := by
  classical
  have h := lie_K_Y_mem s.drift s.eta S (0 : Fin n → ℝ) hzS (W j z)
    ((2⁻¹ : ℝ) • pderiv j s.eta) s.generator_mem hp (one_mem' hs hn) (Y_mem hs hz hW hj)
  have hB : M (B s.drift S (0 : Fin n → ℝ) z) ∈ s.algebra := by
    unfold B
    rw [M_sum]
    refine sum_mem fun i hi => ?_
    have hiz : i ≠ z := fun e => hzS (e ▸ hi)
    have e : xs (0 : Fin n → ℝ) i * ω s.drift i z = W i z • (X i : Poly n) := by
      rw [hW i z, smul_eq_C_mul]
      simp [xs, mul_comm]
    rw [e, M_smul]
    exact s.algebra.smul_mem _ (OperatorSystem.X_mem hs (visible_of_ne hz hiz))
  rw [M_sub, M_smul, eulerS_smul, M_smul] at h
  have h1 := s.algebra.add_mem h (s.algebra.smul_mem (W j z) hB)
  rw [sub_add_cancel] at h1
  have h2 := s.algebra.smul_mem (2 : ℝ) h1
  rwa [smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul] at h2

/-- **The visible Hessian of η is affine** (Lemma 3.7, "simplification of η"). -/
theorem hessian_degree_le_one (hn : 2 ≤ n) (hs : s.Normalized) (hf : s.FiniteDimensional)
    (hΩ : s.OmegaConstant) (hz : z.val = n - 1) {S : Finset (Fin n)} (hzS : z ∉ S)
    (hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra)
    (hr : S = Finset.univ.erase z ∨ s.quadraticRank = S.card) {i j : Fin n}
    (hi : i ≠ z) (hj : j ≠ z) : (pderiv i (pderiv j s.eta)).totalDegree ≤ 1 := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Fin n → Fin n → ℝ, ∀ i j, ω s.drift i j = C (W i j) :=
    ⟨fun i j => (hΩ i j).choose, fun i j => (hΩ i j).choose_spec⟩
  have hH := hessian_mem hn hs hz hW hi hj
  refine euler_degree_le_one hf hH (quadraticCoeff_support hn hs hf hΩ hz hp hr hH)
    (κ := if i ∈ S then 1 else 0) (by split_ifs <;> norm_num) ?_
  rw [← pderiv_eulerS]
  have h1 := OperatorSystem.degree_le_two hf (euler_pderiv_eta_mem hn hs hz hW hzS hp hj)
  have h2 := OperatorSystem.totalDegree_pderiv_le_pred i
    (eulerS S (0 : Fin n → ℝ) (pderiv j s.eta))
  omega

/-- **Lemma 3.7.** A normalized finite-dimensional system with constant Ω whose algebra
contains `∑_{i ∈ S} x_i²` with `S` inside the visible coordinates, where `S` is all of them or
the maximal quadratic rank is `|S|`, has only affine multipliers. -/
theorem allAffine_of_visible_sqSum (hn : 2 ≤ n) (hs : s.Normalized) (hf : s.FiniteDimensional)
    (hΩ : s.OmegaConstant) (hz : z.val = n - 1) {S : Finset (Fin n)} (hzS : z ∉ S)
    (hp : M (sqSum S (0 : Fin n → ℝ)) ∈ s.algebra)
    (hr : S = Finset.univ.erase z ∨ s.quadraticRank = S.card) : s.AllAffine := by
  classical
  by_cases h0 : ∀ i, ω s.drift i z = 0
  · exact allAffine_of_omega_tail_zero hn hs hf hΩ hz h0
  push Not at h0
  obtain ⟨j₀, hj₀⟩ := h0
  obtain ⟨W, hW⟩ : ∃ W : Fin n → Fin n → ℝ, ∀ i j, ω s.drift i j = C (W i j) :=
    ⟨fun i j => (hΩ i j).choose, fun i j => (hΩ i j).choose_spec⟩
  have hfin : Module.Finite ℝ s.algebra := hf
  have hWzz : W z z = 0 := by
    have h := hW z z
    have h' : ω s.drift z z = 0 := by simp [ω]
    rw [h'] at h
    exact C_eq_zero.mp h.symm
  have hj₀z : j₀ ≠ z := by
    rintro rfl
    exact hj₀ (by simp [ω])
  have hWj₀ : W j₀ z ≠ 0 := by
    intro h
    apply hj₀
    rw [hW j₀ z, h, map_zero]
  have h1 := one_mem' hs hn
  -- the visible weight of η
  have hH1 : ∀ i j, i ≠ z → j ≠ z → (pderiv i (pderiv j s.eta)).totalDegree ≤ 1 :=
    fun i j hi hj => hessian_degree_le_one hn hs hf hΩ hz hzS hp hr hi hj
  have hη3 : WLe (visWeight z) 3 s.eta := by
    refine wle_vis_succ_of_pderiv _ z 2 fun j hj => ?_
    refine wle_vis_succ_of_pderiv _ z 1 fun i hi => ?_
    intro m hm
    exact (weight_vis_le z m).trans ((le_totalDegree (mem_support_iff.mpr hm)).trans
      (hH1 i j hi hj))
  obtain ⟨hη2, _⟩ := operator_degree_constraint s (visWeight z) hη3
  -- the decomposition of ∂_i η
  have hconst : ∀ i k, i ≠ z → k ≠ z → (pderiv k (pderiv i s.eta)).totalDegree ≤ 0 := by
    intro i k hi hk
    refine totalDegree_le_zero_of_vis (z := z) ?_ ?_
    · have h := (hη2.pderiv_pred i (by simp [visWeight, hi])).pderiv_pred k
        (by simp [visWeight, hk])
      exact h
    · exact OperatorSystem.pderiv_eq_zero_of_affine_mem hs h1 (hessian_mem hn hs hz hW hk hi)
        (hH1 k i hk hi) (by omega)
  let φ : Fin n → Polynomial ℝ := fun i => tailPart z (pderiv i s.eta)
  have hR : ∀ i, i ≠ z → CorankOneClosure.affine (Finset.univ.erase z)
      (pderiv i s.eta - CorankOneGrowth.zpoly z (φ i)) := by
    intro i hi
    refine affine_of_degree _ (totalDegree_sub_tailPart_le z _ 0 fun k hk => hconst i k hi hk) ?_
    intro j hj
    have hjz : j = z := by simpa using hj
    rw [coeff_sub_tailPart, ite_eq_left]
    intro l hl
    rw [hjz]
    exact Finsupp.single_eq_of_ne hl
  have hT : ∀ i, i ≠ z →
      W i z • D s.drift z + M ((2⁻¹ : ℝ) • CorankOneGrowth.zpoly z (φ i)) ∈ s.algebra := by
    intro i hi
    have h2 := s.algebra.sub_mem (Y_mem hs hz hW hi)
      (s.algebra.smul_mem (2⁻¹ : ℝ) (mem_of_affine hn hs hz (hR i hi)))
    have e : W i z • D s.drift z + M ((2⁻¹ : ℝ) • pderiv i s.eta) -
        (2⁻¹ : ℝ) • M (pderiv i s.eta - CorankOneGrowth.zpoly z (φ i)) =
        W i z • D s.drift z + M ((2⁻¹ : ℝ) • CorankOneGrowth.zpoly z (φ i)) := by
      rw [M_smul, M_smul, M_sub, smul_sub]
      abel
    rwa [e] at h2
  -- Lemma 3.3
  have hq : ∀ i, i ≠ z → W i z ≠ 0 →
      D s.drift z + M (CorankOneGrowth.zpoly z ((2 * W i z)⁻¹ • φ i)) ∈ s.algebra ∧
        ((2 * W i z)⁻¹ • φ i).natDegree ≤ 2 := by
    intro i hi hWi
    have hmem : D s.drift z + M (CorankOneGrowth.zpoly z ((2 * W i z)⁻¹ • φ i)) ∈
        s.algebra := by
      have h2 := s.algebra.smul_mem (W i z)⁻¹ (hT i hi)
      have e : (W i z)⁻¹ • (W i z • D s.drift z +
          M ((2⁻¹ : ℝ) • CorankOneGrowth.zpoly z (φ i))) =
          D s.drift z + M (CorankOneGrowth.zpoly z ((2 * W i z)⁻¹ • φ i)) := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ hWi, one_smul, zpoly_smul, M_smul, M_smul,
          smul_smul, mul_inv, mul_comm]
      rwa [e] at h2
    exact ⟨hmem, CorankOneGrowth.lemma_3_3 s.drift s.eta z (fun a => W z a) (fun a => hW z a) _
      s.generator_mem hmem hfin⟩
  have hφdeg : ∀ i, i ≠ z → (CorankOneGrowth.zpoly z (φ i)).totalDegree ≤ 2 := by
    intro i hi
    by_cases hWi : W i z = 0
    · have h2 := hT i hi
      rw [hWi, zero_smul, zero_add, M_smul] at h2
      have h3 := s.algebra.smul_mem (2 : ℝ) h2
      rw [smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul] at h3
      exact OperatorSystem.degree_le_two hf h3
    · have h2 := (hq i hi hWi).2
      have e : φ i = (2 * W i z) • ((2 * W i z)⁻¹ • φ i) := by
        rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hWi), one_smul]
      rw [e, zpoly_smul]
      exact (totalDegree_smul_le _ _).trans ((totalDegree_zpoly_le z _).trans h2)
  have hder : ∀ i, i ≠ z → (pderiv i s.eta).totalDegree ≤ 2 := by
    intro i hi
    have e : pderiv i s.eta = (pderiv i s.eta - CorankOneGrowth.zpoly z (φ i)) +
        CorankOneGrowth.zpoly z (φ i) := by ring
    rw [e]
    refine (totalDegree_add _ _).trans (max_le ?_ (hφdeg i hi))
    exact (CorankOneClosure.totalDegree_le_one_of_affine _ (hR i hi)).trans (by omega)
  -- Lemma 3.4
  let u : Polynomial ℝ := tailPart z s.eta
  let P : Poly n := s.eta - CorankOneGrowth.zpoly z u
  have hP : P.totalDegree ≤ 3 := totalDegree_sub_tailPart_le z s.eta 2 hder
  have hηP : P + CorankOneGrowth.zpoly z u = s.eta := sub_add_cancel _ _
  have hL : L₀ s.drift (P + CorankOneGrowth.zpoly z u) ∈ s.algebra := by
    rw [hηP]
    exact s.generator_mem
  have hw : (∑ a, W z a • D s.drift a) ∈ s.algebra := by
    refine sum_mem fun a _ => ?_
    by_cases ha : a = z
    · rw [ha, hWzz, zero_smul]
      exact s.algebra.zero_mem
    · exact s.algebra.smul_mem _ (OperatorSystem.D_mem hs (visible_of_ne hz ha))
  obtain ⟨hTq, hqdeg⟩ := hq j₀ hj₀z hWj₀
  have hu : u.natDegree ≤ 3 :=
    CorankOneGrowth34.lemma_3_4 s.drift P z (fun a => W z a) _ u (fun a => hW z a) hqdeg hP hL
      hTq hw hfin
  have hη : s.eta.totalDegree ≤ 3 := by
    rw [← hηP]
    exact (totalDegree_add _ _).trans (max_le hP ((totalDegree_zpoly_le z u).trans hu))
  exact allAffine_of_eta_degree_le_three s hΩ hη

end Coupled

/-- Constant curvature excludes a nonempty maximal visible support. -/
theorem visibleSupportExclusion (hn : 2 ≤ n) (s : OperatorSystem n) (k : ℕ)
    (he : s.Eligible) (hs : s.Normalized) (hΩ : s.OmegaConstant)
    (_hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hcan : s.Canonical k 0)
    (hrank : s.quadraticRank = k) : s.AllAffine := by
  classical
  unfold OperatorSystem.Canonical at hcan
  rw [OperatorSystem.canonicalPolynomial_eq_sqSum hkn (Nat.zero_le 1)] at hcan
  refine allAffine_of_visible_sqSum (z := ⟨n - 1, by omega⟩) hn hs he.1 hΩ rfl ?_ hcan ?_
  · simp only [OperatorSystem.canonicalSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · by_cases hk : k < n - 1
    · right
      rw [OperatorSystem.card_canonicalSupport (by omega) hkn (Nat.zero_le 1), add_zero]
      exact hrank
    · left
      ext i
      simp only [OperatorSystem.canonicalSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      have hne : i ≠ (⟨n - 1, by omega⟩ : Fin n) ↔ i.val ≠ n - 1 := by rw [Ne, Fin.ext_iff]
      rw [hne]
      have := i.isLt
      omega

end

end MitterLean.CorankOneVisibleSupport
