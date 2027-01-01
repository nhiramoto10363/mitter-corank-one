module

public import MitterLean.Support.ComplementBrackets
public import MitterLean.Normalization.AlignedBasis
public import MitterLean.Normalization.OrthogonalNormalization
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-!
# Orthogonal changes within the visible complement

A block transformation fixes the canonical quadratic multiplier.
Transport the compatibility identity to a basis aligned with the
contraction of the visible slopes, as in Section 4.1.
-/

namespace MitterLean.ComplementNormalization

open MvPolynomial PolyWeyl.WeylAlgebra in
private theorem slopes_outside_eq_zero {σ : Type*} {m : ℕ}
    (f : σ → MvPolynomial σ ℝ) (e : Fin m → σ) (S : σ → σ → Fin m → ℝ)
    (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (hconst : ∀ a b, (a ∉ Set.range e ∨ b ∉ Set.range e) → ∃ c : ℝ, ω f a b = C c)
    (a b : σ) (l : Fin m) (h : a ∉ Set.range e ∨ b ∉ Set.range e) : S a b l = 0 := by
  obtain ⟨c, hc⟩ := hconst a b h
  have h1 := hS a b l
  rw [hc, pderiv_C] at h1
  exact C_injective _ _ (h1.symm.trans (map_zero C).symm)

open Matrix MvPolynomial OrthogonalNormalization PolyWeyl.WeylAlgebra
open scoped Matrix
noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {m : ℕ}

/-- Extend the transpose of the new frame on the complement by the identity. -/
theorem exists_block_substitution (e : Fin m → σ) (he : Function.Injective e)
    (O : AlignedBasis.Coordinates m) (hO : AlignedBasis.Orthogonal O) :
    ∃ U : Matrix σ σ ℝ, U * Uᵀ = 1 ∧
      (∀ a b, U (e a) (e b) = O b a) ∧
      (∀ a, a ∉ Set.range e → ∀ b, U a b = (1 : Matrix σ σ ℝ) a b) ∧
      (∀ b, b ∉ Set.range e → ∀ a, U a b = (1 : Matrix σ σ ℝ) a b) := by
  classical
  let E := (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))
  have hin (a : Fin m) : E (Sum.inl a) = e a := rfl
  have hout (a : ↥((Set.range e)ᶜ)) : E (Sum.inr a) = a := rfl
  let Q : Matrix (Fin m) (Fin m) ℝ := O
  let B : Matrix (Fin m ⊕ ↥((Set.range e)ᶜ)) (Fin m ⊕ ↥((Set.range e)ᶜ)) ℝ :=
    fromBlocks Qᵀ 0 0 1
  refine ⟨B.submatrix E.symm E.symm, ?_, ?_, ?_, ?_⟩
  · have ho : Qᵀ * Q = 1 := by
      ext a b
      simpa [Matrix.mul_apply, Matrix.one_apply] using hO a b
    rw [transpose_submatrix, submatrix_mul_equiv]
    have hB : B * Bᵀ = 1 := by
      simp [B, fromBlocks_transpose, fromBlocks_multiply, ho, fromBlocks_one]
    rw [hB, submatrix_one_equiv]
  · intro a b
    simpa [← hin, B] using (show Qᵀ a b = O b a from rfl)
  · intro a ha b
    let x : ↥((Set.range e)ᶜ) := ⟨a, ha⟩
    have hx : E (Sum.inr x) = a := hout x
    obtain ⟨y, rfl⟩ := E.surjective b
    cases y <;> simp [← hx, B, Matrix.one_apply]
  · intro b hb a
    let x : ↥((Set.range e)ᶜ) := ⟨b, hb⟩
    have hx : E (Sum.inr x) = b := hout x
    obtain ⟨y, rfl⟩ := E.surjective a
    cases y <;> simp [← hx, B, Matrix.one_apply]

omit [DecidableEq σ] in
/-- Half the Hessian at the origin transforms by congruence under a linear substitution. -/
theorem quadraticMatrix_subst (U : Matrix σ σ ℝ) (p : MvPolynomial σ ℝ) :
    QuadraticSupport.quadraticMatrix (affineSubst U 0 p) =
      Uᵀ * QuadraticSupport.quadraticMatrix p * U := by
  have hzero : (aeval (0 : σ → ℝ)).comp (affineSubst U 0) = aeval 0 := by
    apply algHom_ext
    intro i
    simp [affineSubst, affine]
  have hev (q : MvPolynomial σ ℝ) : aeval (0 : σ → ℝ) (affineSubst U 0 q) =
      aeval (0 : σ → ℝ) q := DFunLike.congr_fun hzero q
  ext i j
  simp only [QuadraticSupport.quadraticMatrix, pderiv_affineSubst, map_sum,
    Derivation.map_smul, Finset.smul_sum, map_smul, hev, Matrix.mul_apply,
    transpose_apply, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

local notation "P" => MvPolynomial σ ℝ
local notation "EndP" => Module.End ℝ P
local notation "W" => PolyWeyl.WeylAlgebra σ ℝ

noncomputable local instance : LieRing EndP := LieRing.ofAssociativeRing
noncomputable local instance : LieAlgebra ℝ EndP := LieAlgebra.ofAssociativeAlgebra

/-- The conjugated subalgebra, expressed in the original Weyl representation. -/
def conjugated (U : Matrix σ σ ℝ) (h : U * Uᵀ = 1) (E : LieSubalgebra ℝ W) :
    LieSubalgebra ℝ W :=
  (E.map ((PolyWeyl.WeylAlgebra σ ℝ).val.toLieHom)).map (affineConj U Uᵀ 0 h).toLieEquiv.toLieHom
    |>.comap (PolyWeyl.WeylAlgebra σ ℝ).val.toLieHom

theorem conj_mem {U : Matrix σ σ ℝ} {h : U * Uᵀ = 1} {E : LieSubalgebra ℝ W}
    {X Y : W} (hX : X ∈ E) (hY : affineConj U Uᵀ 0 h (X : EndP) = (Y : EndP)) :
    Y ∈ conjugated U h E := by
  exact ⟨(X : EndP), ⟨X, hX, rfl⟩, hY⟩

theorem multiplier_mem_conjugated_iff {U : Matrix σ σ ℝ} {h : U * Uᵀ = 1}
    {E : LieSubalgebra ℝ W} (q : P) :
    M (affineSubst U 0 q) ∈ conjugated U h E ↔ M q ∈ E := by
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, heq⟩
    apply (show X = M q from Subtype.ext ?_) ▸ hX
    apply (affineConj U Uᵀ 0 h).injective
    exact heq.trans (affineConj_M U Uᵀ 0 h q).symm
  · intro hq
    exact conj_mem hq (affineConj_M U Uᵀ 0 h q)

theorem conjugated_bounds {U : Matrix σ σ ℝ} {h : U * Uᵀ = 1}
    {E : LieSubalgebra ℝ W} {k : ℕ}
    (hdegree : ∀ p : P, M p ∈ E → p.totalDegree ≤ 2)
    (hmax : ∀ p : P, M p ∈ E → (QuadraticSupport.quadraticMatrix p).rank ≤ k)
    (q : P) (hq : M q ∈ conjugated U h E) :
    q.totalDegree ≤ 2 ∧ (QuadraticSupport.quadraticMatrix q).rank ≤ k := by
  obtain ⟨p, hp⟩ := (affineSubstEquiv U Uᵀ 0 h).surjective q
  change affineSubst U 0 p = q at hp
  subst q
  have hm := (multiplier_mem_conjugated_iff p).mp hq
  exact ⟨(totalDegree_affineSubst U Uᵀ 0 h p).le.trans (hdegree p hm),
    by rw [quadraticMatrix_subst, rank_transpose_mul_mul U _ h]; exact hmax p hm⟩

theorem conjugated_L₀ {U : Matrix σ σ ℝ} {h : U * Uᵀ = 1}
    {E : LieSubalgebra ℝ W} {f : σ → P} {η : P} (hL : L₀ f η ∈ E) :
    L₀ (affineDrift U 0 f) (affineSubst U 0 η) ∈ conjugated U h E :=
  conj_mem hL (affineConj_L₀ U 0 h f η)

theorem subst_canonical (U : Matrix σ σ ℝ) (A : Finset σ)
    (hfix : ∀ a ∈ A, ∀ b, U a b = (1 : Matrix σ σ ℝ) a b) :
    affineSubst U 0 (QuadraticSupport.canonical A) = QuadraticSupport.canonical A := by
  simp only [QuadraticSupport.canonical, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have hx : affineSubst U 0 (X a) = X a := by
    simp [affineSubst, affine, hfix a ha, Matrix.one_apply, ite_mul]
  rw [hx]

theorem conjugated_D {U : Matrix σ σ ℝ} {h : U * Uᵀ = 1}
    {E : LieSubalgebra ℝ W} {f : σ → P} {e : Fin m → σ}
    (hD : ∀ l, D f (e l) ∈ E)
    (hcol : ∀ a, a ∉ Set.range e → ∀ l, U a (e l) = 0) (l : Fin m) :
    D (affineDrift U 0 f) (e l) ∈ conjugated U h E := by
  let X : W := ∑ a, U a (e l) • D f a
  have hX : X ∈ E := by
    apply E.toSubmodule.sum_mem
    intro a _
    by_cases ha : a ∈ Set.range e
    · obtain ⟨k, rfl⟩ := ha
      exact E.smul_mem _ (hD k)
    · rw [hcol a ha l, zero_smul]
      exact E.zero_mem
  apply conj_mem hX
  change affineConj U Uᵀ 0 h ((PolyWeyl.WeylAlgebra σ ℝ).val X) = _
  simp only [X, map_sum, map_smul]
  change (∑ a, U a (e l) • affineConj U Uᵀ 0 h (↑(D f a) : EndP)) = _
  simp only [affineConj_D, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  change (∑ j, (Uᵀ * U) (e l) j •
    (↑(D (affineDrift U 0 f) j) : EndP)) = _
  simp [mul_eq_one_comm.mp h, Matrix.one_apply]

private theorem sum_complement {G : Type*} [AddCommMonoid G]
    {e : Fin m → σ} (he : Function.Injective e) (g : σ → G)
    (hg : ∀ a, a ∉ Set.range e → g a = 0) :
    ∑ a, g a = ∑ k, g (e k) := by
  classical
  calc
    _ = ∑ a ∈ Finset.univ.image e, g a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      exact hg a (by simpa using ha)
    _ = _ := Finset.sum_image (fun a _ b _ hab => he hab)

private def changedSlopes (U : Matrix σ σ ℝ) (e : Fin m → σ)
    (S : σ → σ → Fin m → ℝ) (a b : σ) (l : Fin m) : ℝ :=
  ∑ x, ∑ y, ∑ z, (U x a * U y b) * (U (e z) (e l) * S x y z)

private theorem pderiv_wong_subst (U : Matrix σ σ ℝ) (f : σ → P) (e : Fin m → σ)
    (he : Function.Injective e) (S : σ → σ → Fin m → ℝ)
    (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (hcol : ∀ a, a ∉ Set.range e → ∀ l, U a (e l) = 0) (a b : σ) (l : Fin m) :
    pderiv (e l) (ω (affineDrift U 0 f) a b) = C (changedSlopes U e S a b l) := by
  have hchain (x y : σ) :
      pderiv (e l) (affineSubst U 0 (ω f x y)) =
        ∑ z, U (e z) (e l) • C (S x y z) := by
    rw [pderiv_affineSubst, sum_complement he]
    · simp [hS, affineSubst]
    · intro z hz
      simp [hcol z hz l]
  simp only [affineDrift_ω, map_sum, Derivation.map_smul, hchain,
    Finset.smul_sum, smul_smul, changedSlopes]
  simp only [smul_eq_C_mul, ← map_mul, mul_assoc]

private theorem changedSlopes_restrict {U : Matrix σ σ ℝ} {e : Fin m → σ}
    (he : Function.Injective e) {O : AlignedBasis.Coordinates m}
    (hblock : ∀ a b, U (e a) (e b) = O b a)
    (hcol : ∀ a, a ∉ Set.range e → ∀ l, U a (e l) = 0)
    (S : σ → σ → Fin m → ℝ) :
    ComplementBrackets.slopes e (changedSlopes U e S) =
      AlignedBasis.transform O (ComplementBrackets.slopes e S) := by
  funext a b l
  unfold ComplementBrackets.slopes changedSlopes AlignedBasis.transform
  rw [sum_complement he]
  · apply Finset.sum_congr rfl
    intro x _
    rw [sum_complement he]
    · simp only [hblock]
      congr! 2
      ring
    · intro y hy
      simp [hcol y hy]
  · intro x hx
    simp [hcol x hx]

private theorem changedSlopes_outside {U : Matrix σ σ ℝ} {e : Fin m → σ}
    (hfix : ∀ b, b ∉ Set.range e → ∀ a, U a b = (1 : Matrix σ σ ℝ) a b)
    {S : σ → σ → Fin m → ℝ}
    (hout : ∀ a b l, (a ∉ Set.range e ∨ b ∉ Set.range e) → S a b l = 0)
    (a b : σ) (l : Fin m) (hab : a ∉ Set.range e ∨ b ∉ Set.range e) :
    changedSlopes U e S a b l = 0 := by
  unfold changedSlopes
  rcases hab with ha | hb
  · simp [hfix a ha, Matrix.one_apply, ite_mul, hout a _ _ (Or.inl ha)]
  · simp [hfix b hb, Matrix.one_apply, ite_mul, mul_ite, hout _ b _ (Or.inr hb)]

/-- The bracket compatibility holds in every orthonormal complement frame. -/
theorem compatibility_transform_eq_zero (f : σ → P) (η : P) (e : Fin m → σ)
    (S : σ → σ → Fin m → ℝ) (he : Function.Injective e)
    (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (hout : ∀ a b l, (a ∉ Set.range e ∨ b ∉ Set.range e) → S a b l = 0)
    {E : LieSubalgebra ℝ W} {A : Finset σ}
    (hL : L₀ f η ∈ E) (hD : ∀ l, D f (e l) ∈ E)
    (h₀ : M (QuadraticSupport.canonical A) ∈ E) (heA : ∀ l, e l ∉ A)
    (hdegree : ∀ p : P, M p ∈ E → p.totalDegree ≤ 2)
    (hmax : ∀ p : P, M p ∈ E → (QuadraticSupport.quadraticMatrix p).rank ≤ A.card)
    (O : AlignedBasis.Coordinates m) (hO : AlignedBasis.Orthogonal O) (i j : Fin m) :
    SlopeIdentities.compatibility (AlignedBasis.transform O (ComplementBrackets.slopes e S)) i j = 0 := by
  obtain ⟨U, hU, hblock, hrow, hfix⟩ := exists_block_substitution e he O hO
  have hcol (a : σ) (ha : a ∉ Set.range e) (l : Fin m) : U a (e l) = 0 := by
    have hne : a ≠ e l := fun h => ha ⟨l, h.symm⟩
    simp [hrow a ha, hne]
  have h₀' : M (QuadraticSupport.canonical A) ∈ conjugated U hU E := by
    have hf := subst_canonical U A (fun a ha => hrow a (by
      rintro ⟨l, rfl⟩
      exact heA l ha))
    rw [← hf]
    exact (multiplier_mem_conjugated_iff _).mpr h₀
  have hS' := pderiv_wong_subst U f e he S hS hcol
  have hout' := changedSlopes_outside (U := U) hfix hout
  rw [← changedSlopes_restrict he hblock hcol S]
  apply ComplementBrackets.compatibility_eq_zero (affineDrift U 0 f) (affineSubst U 0 η)
    e (changedSlopes U e S) he hS' hout'
  intro a b p q
  exact QuadraticSupport.second_pderiv_eq_zero h₀'
    (fun g hg => (conjugated_bounds hdegree hmax g hg).1)
    (fun g hg => (conjugated_bounds hdegree hmax g hg).2)
    (ComplementBrackets.multiplier_mem _ _ _ _ he hS' hout' (conjugated_L₀ hL)
      (conjugated_D hD hcol) a b) (e p) (e q) (Or.inl (heA p))

/-- The complement slopes vanish under the maximal quadratic rank hypotheses. -/
theorem slopes_eq_zero_of_max_rank (f : σ → P) (η : P) (e : Fin m → σ)
    (S : σ → σ → Fin m → ℝ) (he : Function.Injective e)
    (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (hout : ∀ a b l, (a ∉ Set.range e ∨ b ∉ Set.range e) → S a b l = 0)
    {E : LieSubalgebra ℝ W} {A : Finset σ}
    (hL : L₀ f η ∈ E) (hD : ∀ l, D f (e l) ∈ E)
    (h₀ : M (QuadraticSupport.canonical A) ∈ E) (heA : ∀ l, e l ∉ A)
    (hdegree : ∀ p : P, M p ∈ E → p.totalDegree ≤ 2)
    (hmax : ∀ p : P, M p ∈ E → (QuadraticSupport.quadraticMatrix p).rank ≤ A.card) :
    (∀ l, SlopeIdentities.contraction (ComplementBrackets.slopes e S) l = 0) ∧
      ∀ i l j, ComplementBrackets.slopes e S i l j = 0 := by
  apply AlignedBasis.slopes_eq_zero _
    (compatibility_transform_eq_zero f η e S he hS hout hL hD h₀ heA hdegree hmax)
  exact fun a b k => ComplementBrackets.slope_skew f e S hS (e a) (e b) k

/-- The rank pair (k₁, 1), with constant components touching the fixed block. -/
theorem slopes_eq_zero_of_max_rank_of_const (f : σ → P) (η : P) (e : Fin m → σ)
    (S : σ → σ → Fin m → ℝ) (he : Function.Injective e)
    (hS : ∀ a b l, pderiv (e l) (ω f a b) = C (S a b l))
    (hconst : ∀ a b, (a ∉ Set.range e ∨ b ∉ Set.range e) → ∃ c : ℝ, ω f a b = C c)
    {E : LieSubalgebra ℝ W} {A : Finset σ}
    (hL : L₀ f η ∈ E) (hD : ∀ l, D f (e l) ∈ E)
    (h₀ : M (QuadraticSupport.canonical A) ∈ E) (heA : ∀ l, e l ∉ A)
    (hdegree : ∀ p : P, M p ∈ E → p.totalDegree ≤ 2)
    (hmax : ∀ p : P, M p ∈ E → (QuadraticSupport.quadraticMatrix p).rank ≤ A.card) :
    (∀ l, SlopeIdentities.contraction (ComplementBrackets.slopes e S) l = 0) ∧
      ∀ i l j, ComplementBrackets.slopes e S i l j = 0 :=
  slopes_eq_zero_of_max_rank f η e S he hS (slopes_outside_eq_zero f e S hS hconst)
    hL hD h₀ heA hdegree hmax

end
end MitterLean.ComplementNormalization
