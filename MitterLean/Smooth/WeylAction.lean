module

public import MitterLean.Operators.PolyWeyl
public import MitterLean.Smooth.Model

@[expose] public section

/-!
# The polynomial Weyl algebra acts faithfully on `C^∞(ℝ^σ)`

`MitterLean.PolyWeyl.WeylAlgebra σ ℝ` is the algebra of differential operators with
polynomial coefficients, realised as operators on the polynomial ring.  This file realises the same
operators on `C^∞(ℝ^σ)` (`MitterLean.SmoothModel.Smooth σ`):

* `ev : MvPolynomial σ ℝ →ₐ[ℝ] Smooth σ` : a polynomial as a smooth function (`ev_apply`,
  `ev_injective`, `ev_pderiv`).
* `dS i`, `dPow α` : the operators `∂_i` and `∂^α` on `C^∞(ℝ^σ)`.
* `ρ : WeylAlgebra σ ℝ →ₐ[ℝ] Module.End ℝ (Smooth σ)` : the algebra homomorphism with
  `ρ (M g) = M ℝ (ev g)` (`ρ_M`), `ρ (del i) = dS i` (`ρ_del`), and
  `ρ (M a * delPow α) = M ℝ (ev a) * dPow α` (`ρ_normal`); `ρ_M_apply`, `ρ_del_apply` unfold the
  first two to functions and `fderiv`.
* `ρ_lie` : `ρ ⁅P, Q⁆ = ⁅ρ P, ρ Q⁆`; `ρLie` is `ρ` as a Lie algebra homomorphism.
* `ρ_apply_ev` : `ρ P (ev u) = ev (P u)`: on polynomial functions `ρ P` is `P`.
* `ρ_injective` : `ρ` is injective.
* `ρ_D`, `ρ_L₀` : `ρ` maps the polynomial-model operators `D_i`, `L₀` to the operators
  `D pdDer f i`, `L₀ pdDer f η` of the smooth model.
* `linearIndependent_ρ_iff`, `not_finite_of_comap_ρ` : linear independence and
  infinite-dimensionality transfer along `ρ`.
* `smooth_polynomial_ocone_infinite_dim` : `PolyWeyl.polynomial_ocone_infinite_dim` as a statement
  about Lie algebras of operators on `C^∞(ℝ^σ)`.

The map `ρ` acts on polynomial operators. The reduction of general smooth
input data to such operators is proved in `MitterLean.Smooth.Reduction`.

-/

namespace MitterLean.WeylSmooth

open MvPolynomial
open MitterLean.PolyWeyl
open MitterLean.PolyWeyl.WeylAlgebra (del delPow normalEval normalEquiv)
open MitterLean.SmoothModel (Smooth pdDer pdDer_comm pdDer_X)

open scoped BigOperators

/-! ## Multi-index powers of a commuting family -/

section CommPow

variable {σ A : Type*} [Monoid A]

private theorem noncommProd_subset_eq {α β : Type*} [DecidableEq α] [Monoid β]
    {t s : Finset α} (hsub : t ⊆ s) (f : α → β)
    (comm : (s : Set α).Pairwise (Function.onFun Commute f))
    (hone : ∀ x ∈ s, x ∉ t → f x = 1) :
    s.noncommProd f comm =
      t.noncommProd f (comm.mono (Finset.coe_subset.mpr hsub)) := by
  have hunion : t ∪ (s \ t) = s := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint t (s \ t) := Finset.disjoint_sdiff
  have heq : s.noncommProd f comm =
      (t ∪ (s \ t)).noncommProd f (by rw [hunion]; exact comm) := by
    exact Finset.noncommProd_congr hunion.symm (fun _ _ => rfl) _
  rw [heq, Finset.noncommProd_union_of_disjoint hdisj]
  have h1 : (s \ t).noncommProd f (comm.mono (Finset.coe_subset.mpr Finset.sdiff_subset)) = 1 := by
    rw [Finset.noncommProd_eq_pow_card _ _ _ 1]
    · exact one_pow _
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      exact hone x hx.1 hx.2
  rw [h1, mul_one]

/-- `∏_i (d i)^(α i)` for a pairwise commuting family `d` in a monoid. -/
noncomputable def commPow (d : σ → A) (hd : ∀ i j, Commute (d i) (d j)) (α : σ →₀ ℕ) : A :=
  α.support.noncommProd (fun i => d i ^ α i) (by
    intro i _ j _ _
    exact (hd i j).pow_pow (α i) (α j))

variable (d : σ → A) (hd : ∀ i j, Commute (d i) (d j))

theorem commPow_zero : commPow d hd 0 = 1 := by
  exact Finset.noncommProd_empty _ _

theorem commPow_single (i : σ) (k : ℕ) : commPow d hd (Finsupp.single i k) = d i ^ k := by
  classical
  by_cases hk : k = 0
  · subst hk; simp [commPow_zero]
  · simp [commPow, Finsupp.support_single, hk]

theorem commPow_add (α β : σ →₀ ℕ) : commPow d hd (α + β) = commPow d hd α * commPow d hd β := by
  classical
  let s : Finset σ := α.support ∪ β.support
  have hsub_add : (α + β).support ⊆ s := Finsupp.support_add
  have hsub_a : α.support ⊆ s := Finset.subset_union_left
  have hsub_b : β.support ⊆ s := Finset.subset_union_right
  have heq (γ : σ →₀ ℕ) (hsub : γ.support ⊆ s) :
      commPow d hd γ = s.noncommProd (fun i => d i ^ γ i) (by
        intro i _ j _ _; exact (hd i j).pow_pow _ _) := by
    unfold commPow
    refine (noncommProd_subset_eq hsub (fun i => d i ^ γ i) _ ?_).symm
    intro i _ hi
    have : γ i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [this]
  rw [heq (α + β) hsub_add, heq α hsub_a, heq β hsub_b]
  have hmul := Finset.noncommProd_mul_distrib (s := s)
    (f := fun i => d i ^ α i)
    (g := fun i => d i ^ β i)
    (comm_ff := fun i _ j _ _ => (hd i j).pow_pow _ _)
    (comm_gg := fun i _ j _ _ => (hd i j).pow_pow _ _)
    (comm_gf := fun i _ j _ _ => (hd i j).pow_pow _ _)
  rw [← hmul]
  refine Finset.noncommProd_congr rfl (fun i _ => ?_) _
  simp [Finsupp.add_apply, pow_add]

theorem mul_commPow (i : σ) (α : σ →₀ ℕ) :
    d i * commPow d hd α = commPow d hd (Finsupp.single i 1 + α) := by
  rw [commPow_add, commPow_single, pow_one]

end CommPow

/-! ## Induction on the generators of the polynomial Weyl algebra -/

section WeylInduction

variable {σ R : Type*} [CommRing R]

/-- A property of elements of `WeylAlgebra σ R` that holds for the multiplication operators and the
partial derivatives and is closed under sums and products holds for every element. -/
theorem weyl_induction {p : WeylAlgebra σ R → Prop}
    (hM : ∀ g : MvPolynomial σ R, p (WeylAlgebra.M g)) (hdel : ∀ i : σ, p (del i))
    (hadd : ∀ P Q, p P → p Q → p (P + Q)) (hmul : ∀ P Q, p P → p Q → p (P * Q))
    (P : WeylAlgebra σ R) : p P := by
  have key : ∀ (x : Module.End R (MvPolynomial σ R)) (hx : x ∈ WeylAlgebra σ R),
      p ⟨x, hx⟩ := by
    intro x hx
    refine Algebra.adjoin_induction (p := fun x hx => p ⟨x, hx⟩) ?_ ?_ ?_ ?_ hx
    · rintro _ (⟨g, rfl⟩ | ⟨i, rfl⟩)
      · exact hM g
      · exact hdel i
    · intro r
      have h := hM (C r)
      rw [WeylAlgebra.M_C] at h
      exact h
    · intro x y hx hy px py
      exact hadd ⟨x, hx⟩ ⟨y, hy⟩ px py
    · intro x y hx hy px py
      exact hmul ⟨x, hx⟩ ⟨y, hy⟩ px py
  exact key P.1 P.2

end WeylInduction

/-! ## Polynomials as smooth functions, and the operators `∂^α` on `C^∞(ℝ^σ)` -/

section Realisation

variable {σ : Type*} [Fintype σ]

/-- The commutator Lie ring structure on the linear operators on `C^∞(ℝ^σ)` (in this Mathlib
`LieRing.ofAssociativeRing` is not a global instance). -/
noncomputable local instance instLieRingEndSmooth : LieRing (Module.End ℝ (Smooth σ)) :=
  LieRing.ofAssociativeRing

/-- The commutator Lie algebra structure on the linear operators on `C^∞(ℝ^σ)`. -/
noncomputable local instance instLieAlgebraEndSmooth :
    LieAlgebra ℝ (Module.End ℝ (Smooth σ)) :=
  LieAlgebra.ofAssociativeAlgebra

/-- A polynomial as a `C^∞` function on `ℝ^σ`. -/
noncomputable def ev : MvPolynomial σ ℝ →ₐ[ℝ] Smooth σ := aeval SmoothModel.X

@[simp] theorem ev_X (j : σ) : ev (X j : MvPolynomial σ ℝ) = SmoothModel.X j := by
  simp [ev]

/-- The value of `ev a` at a point is the value of the polynomial. -/
theorem ev_apply (a : MvPolynomial σ ℝ) (x : σ → ℝ) : ev a x = eval x a := by
  have h : (SmoothModel.Smooth.evalHom x).comp (ev : MvPolynomial σ ℝ →ₐ[ℝ] Smooth σ).toRingHom =
      eval x := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have : ev (C r : MvPolynomial σ ℝ) = r • (1 : Smooth σ) := by
        rw [ev, aeval_C, Algebra.algebraMap_eq_smul_one]
      change ev (C r : MvPolynomial σ ℝ) x = _
      rw [this]
      simp
    · intro j
      change ev (X j : MvPolynomial σ ℝ) x = _
      simp
  exact congrArg (fun φ : MvPolynomial σ ℝ →+* ℝ => φ a) h

/-- A polynomial that vanishes as a function on `ℝ^σ` is zero. -/
theorem ev_injective : Function.Injective (ev : MvPolynomial σ ℝ → Smooth σ) := by
  intro a b hab
  apply MvPolynomial.funext
  intro x
  rw [← ev_apply, ← ev_apply, hab]

variable [DecidableEq σ]

/-- `ev` intertwines the formal partial derivative with the analytic one. -/
theorem ev_pderiv (i : σ) (a : MvPolynomial σ ℝ) : ev (pderiv i a) = pdDer i (ev a) := by
  induction a using MvPolynomial.induction_on with
  | C r =>
    have : ev (C r : MvPolynomial σ ℝ) = algebraMap ℝ (Smooth σ) r := by rw [ev, aeval_C]
    rw [this, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, ev_X, pdDer_X, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

/-- `∂_i` as a linear operator on `C^∞(ℝ^σ)`. -/
noncomputable def dS (i : σ) : Module.End ℝ (Smooth σ) := (pdDer i : Smooth σ →ₗ[ℝ] Smooth σ)

@[simp] theorem dS_apply (i : σ) (u : Smooth σ) : dS i u = pdDer i u := rfl

theorem commute_dS (i j : σ) : Commute (dS (σ := σ) i) (dS j) :=
  LinearMap.ext fun u => pdDer_comm i j u

/-- `[∂_i, g] = ∂_i g` on `C^∞(ℝ^σ)`, in product form. -/
theorem dS_mul_M (i : σ) (g : Smooth σ) : dS i * M ℝ g = M ℝ g * dS i + M ℝ (pdDer i g) := by
  refine LinearMap.ext fun u => ?_
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.mulLeft_apply, dS_apply,
    Derivation.leibniz, smul_eq_mul]
  rw [mul_comm u]

/-- The canonical relation `[∂_i, x_j] = δ_ij` on `C^∞(ℝ^σ)`. -/
theorem lie_dS_M_X (i j : σ) :
    ⁅dS i, M ℝ (SmoothModel.X j)⁆ = if i = j then (1 : Module.End ℝ (Smooth σ)) else 0 := by
  rw [Ring.lie_def, dS_mul_M, add_sub_cancel_left, pdDer_X]
  by_cases hij : i = j
  · simp [hij, Module.End.one_eq_id]
  · simp [hij]

/-- `∂^α` as a linear operator on `C^∞(ℝ^σ)`. -/
noncomputable def dPow (α : σ →₀ ℕ) : Module.End ℝ (Smooth σ) := commPow dS commute_dS α

theorem dPow_zero : dPow (σ := σ) 0 = 1 := commPow_zero _ _

theorem dPow_single (i : σ) (k : ℕ) : dPow (Finsupp.single i k) = dS i ^ k :=
  commPow_single _ _ i k

theorem dPow_add (α β : σ →₀ ℕ) : dPow (α + β) = dPow α * dPow β := commPow_add _ _ α β

theorem dS_mul_dPow (i : σ) (α : σ →₀ ℕ) : dS i * dPow α = dPow (Finsupp.single i 1 + α) :=
  mul_commPow _ _ i α

/-! ## The homomorphism `ρ` -/

/-- The normal form `∑_α a_α ∂^α` read as an operator on `C^∞(ℝ^σ)`. -/
noncomputable def normalS : ((σ →₀ ℕ) →₀ MvPolynomial σ ℝ) →ₗ[ℝ] Module.End ℝ (Smooth σ) :=
  Finsupp.lsum ℝ (fun α =>
    { toFun := fun a => M ℝ (ev a) * dPow α
      map_add' := fun a b => by
        rw [map_add]
        ext u
        simp [add_mul]
      map_smul' := fun c a => by
        rw [map_smul]
        ext u
        simp })

theorem normalS_single (α : σ →₀ ℕ) (a : MvPolynomial σ ℝ) :
    normalS (Finsupp.single α a) = M ℝ (ev a) * dPow α := by
  simp [normalS]

/-- `ρ` as a linear map: read the normal form of `P` on `C^∞(ℝ^σ)`. -/
noncomputable def rhoLin : WeylAlgebra σ ℝ →ₗ[ℝ] Module.End ℝ (Smooth σ) :=
  normalS ∘ₗ (normalEquiv (σ := σ) (R := ℝ)).symm.toLinearMap

theorem rhoLin_normalEval (F : (σ →₀ ℕ) →₀ MvPolynomial σ ℝ) :
    rhoLin (normalEval F) = normalS F := by
  have : (normalEquiv (σ := σ) (R := ℝ)).symm (normalEval F) = F :=
    (normalEquiv (σ := σ) (R := ℝ)).symm_apply_apply F
  simp [rhoLin, this]

theorem rhoLin_normal (a : MvPolynomial σ ℝ) (α : σ →₀ ℕ) :
    rhoLin (WeylAlgebra.M a * delPow α) = M ℝ (ev a) * dPow α := by
  rw [← WeylAlgebra.normalEval_single, rhoLin_normalEval, normalS_single]

theorem rhoLin_M (g : MvPolynomial σ ℝ) : rhoLin (WeylAlgebra.M g) = M ℝ (ev g) := by
  have h := rhoLin_normal g (0 : σ →₀ ℕ)
  rwa [WeylAlgebra.delPow_zero, mul_one, dPow_zero, mul_one] at h

theorem rhoLin_one : rhoLin (1 : WeylAlgebra σ ℝ) = 1 := by
  rw [← WeylAlgebra.M_one, rhoLin_M, map_one]
  ext u; simp

theorem rhoLin_del (i : σ) : rhoLin (del (R := ℝ) i) = dS i := by
  have h := rhoLin_normal (1 : MvPolynomial σ ℝ) (Finsupp.single i 1)
  rw [WeylAlgebra.delPow_single, pow_one, WeylAlgebra.M_one, one_mul, dPow_single, pow_one,
    map_one] at h
  rw [h]
  ext u; simp

theorem rhoLin_M_mul (g : MvPolynomial σ ℝ) (P : WeylAlgebra σ ℝ) :
    rhoLin (WeylAlgebra.M g * P) = M ℝ (ev g) * rhoLin P := by
  obtain ⟨F, rfl⟩ := WeylAlgebra.normalEval_surjective P
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => rw [map_add, mul_add, map_add, h₁, h₂, map_add, mul_add]
  | single α a =>
    rw [WeylAlgebra.normalEval_single, ← mul_assoc, ← WeylAlgebra.M_mul, rhoLin_normal,
      rhoLin_normal, map_mul, ← mul_assoc]
    congr 1
    ext u; simp

theorem rhoLin_del_mul (i : σ) (P : WeylAlgebra σ ℝ) :
    rhoLin (del i * P) = dS i * rhoLin P := by
  obtain ⟨F, rfl⟩ := WeylAlgebra.normalEval_surjective P
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => rw [map_add, mul_add, map_add, h₁, h₂, map_add, mul_add]
  | single α a =>
    have hcomm : del (R := ℝ) i * WeylAlgebra.M a =
        WeylAlgebra.M a * del i + WeylAlgebra.M (pderiv i a) := by
      have h := WeylAlgebra.lie_del_M (R := ℝ) i a
      rw [Ring.lie_def] at h
      rw [← h]; abel
    rw [WeylAlgebra.normalEval_single, ← mul_assoc, hcomm, add_mul, mul_assoc,
      WeylAlgebra.del_mul_delPow, map_add, rhoLin_normal, rhoLin_normal, rhoLin_normal,
      ← mul_assoc, dS_mul_M, add_mul, mul_assoc, dS_mul_dPow, ev_pderiv]

theorem rhoLin_mul (P Q : WeylAlgebra σ ℝ) : rhoLin (P * Q) = rhoLin P * rhoLin Q := by
  revert Q
  induction P using weyl_induction with
  | hM g => intro Q; rw [rhoLin_M_mul, rhoLin_M]
  | hdel i => intro Q; rw [rhoLin_del_mul, rhoLin_del]
  | hadd P₁ P₂ h₁ h₂ => intro Q; rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
  | hmul P₁ P₂ h₁ h₂ => intro Q; rw [mul_assoc, h₁, h₂, h₁, mul_assoc]

/-- The polynomial Weyl algebra acting on `C^∞(ℝ^σ)`: the `ℝ`-algebra homomorphism that sends the
multiplication operator by a polynomial to the multiplication operator by the corresponding smooth
function, and the formal `∂_i` to the analytic `∂_i`. -/
noncomputable def ρ : WeylAlgebra σ ℝ →ₐ[ℝ] Module.End ℝ (Smooth σ) :=
  AlgHom.ofLinearMap rhoLin rhoLin_one rhoLin_mul

theorem ρ_M (g : MvPolynomial σ ℝ) : ρ (WeylAlgebra.M g) = M ℝ (ev g) := rhoLin_M g

theorem ρ_X (j : σ) : ρ (WeylAlgebra.M (X j : MvPolynomial σ ℝ)) = M ℝ (SmoothModel.X j) := by
  rw [ρ_M, ev_X]

theorem ρ_del (i : σ) : ρ (del (R := ℝ) i) = dS i := rhoLin_del i

theorem ρ_normal (a : MvPolynomial σ ℝ) (α : σ →₀ ℕ) :
    ρ (WeylAlgebra.M a * delPow α) = M ℝ (ev a) * dPow α := rhoLin_normal a α

/-- `ρ (M g)` at a function and a point: multiplication by the value of the polynomial `g`. -/
theorem ρ_M_apply (g : MvPolynomial σ ℝ) (u : Smooth σ) (x : σ → ℝ) :
    ρ (WeylAlgebra.M g) u x = eval x g * u x := by
  rw [ρ_M, ← ev_apply]; rfl

/-- `ρ (del i)` at a function and a point: the partial derivative through `fderiv`. -/
theorem ρ_del_apply (i : σ) (u : Smooth σ) (x : σ → ℝ) :
    ρ (del (R := ℝ) i) u x = fderiv ℝ (u : (σ → ℝ) → ℝ) x (Pi.single i 1) := by
  rw [ρ_del]; rfl

/-- `ρ` preserves the commutator. -/
theorem ρ_lie (P Q : WeylAlgebra σ ℝ) : ρ ⁅P, Q⁆ = ⁅ρ P, ρ Q⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]

/-- `ρ` as a homomorphism of Lie algebras (commutator brackets). -/
noncomputable def ρLie : WeylAlgebra σ ℝ →ₗ⁅ℝ⁆ Module.End ℝ (Smooth σ) :=
  { (ρ : WeylAlgebra σ ℝ →ₐ[ℝ] Module.End ℝ (Smooth σ)).toLinearMap with
    map_lie' := fun {P Q} => ρ_lie P Q }

@[simp] theorem ρLie_apply (P : WeylAlgebra σ ℝ) : ρLie P = ρ P := rfl

/-- On polynomial functions, `ρ P` is `P`. -/
theorem ρ_apply_ev (P : WeylAlgebra σ ℝ) (u : MvPolynomial σ ℝ) : ρ P (ev u) = ev (P.1 u) := by
  revert u
  induction P using weyl_induction with
  | hM g => intro u; rw [ρ_M]; simp
  | hdel i => intro u; rw [ρ_del, dS_apply, ← ev_pderiv]; rfl
  | hadd P₁ P₂ h₁ h₂ =>
    intro u
    rw [map_add, LinearMap.add_apply, h₁, h₂, ← map_add]; rfl
  | hmul P₁ P₂ h₁ h₂ =>
    intro u
    rw [map_mul, mul_apply_eq_comp, h₂, h₁]; rfl

/-- `ρ` is injective: a polynomial-coefficient differential operator that vanishes on
`C^∞(ℝ^σ)` is zero. -/
theorem ρ_injective : Function.Injective (ρ : WeylAlgebra σ ℝ → Module.End ℝ (Smooth σ)) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  apply WeylAlgebra.ext
  intro u
  apply ev_injective
  rw [← ρ_apply_ev, hP]
  simp

/-! ## The operators of the filtering problem -/

/-- `ρ` sends the polynomial-model `D_i = ∂_i - f_i` to the smooth-model `D_i`. -/
theorem ρ_D (f : σ → MvPolynomial σ ℝ) (i : σ) :
    ρ (WeylAlgebra.D f i) = D pdDer (fun j => ev (f j)) i := by
  rw [WeylAlgebra.D, map_sub, ρ_del, ρ_M]
  rfl

/-- `ρ` sends the polynomial-model `L₀ = ½(∑ D_i² - η)` to the smooth-model `L₀`. -/
theorem ρ_L₀ (f : σ → MvPolynomial σ ℝ) (η : MvPolynomial σ ℝ) :
    ρ (WeylAlgebra.L₀ f η) = AbstractDiffAlg.L₀ pdDer (fun j => ev (f j)) (ev η) := by
  rw [WeylAlgebra.L₀, AbstractDiffAlg.L₀, map_smul, map_sub, map_sum, ρ_M]
  simp_rw [map_pow, ρ_D]

/-! ## Transfer of linear independence and of infinite-dimensionality -/

/-- A family of polynomial-coefficient operators is linearly independent iff its image on
`C^∞(ℝ^σ)` is. -/
theorem linearIndependent_ρ_iff {κ : Type*} (v : κ → WeylAlgebra σ ℝ) :
    LinearIndependent ℝ (fun k => ρ (v k)) ↔ LinearIndependent ℝ v :=
  LinearMap.linearIndependent_iff (ρ : WeylAlgebra σ ℝ →ₐ[ℝ] Module.End ℝ (Smooth σ)).toLinearMap
    (LinearMap.ker_eq_bot.mpr ρ_injective)

/-- If the preimage under `ρ` of a Lie algebra `E'` of operators on `C^∞(ℝ^σ)` is not
finite-dimensional, then neither is `E'`. -/
theorem not_finite_of_comap_ρ (E' : LieSubalgebra ℝ (Module.End ℝ (Smooth σ)))
    (h : ¬ Module.Finite ℝ (E'.comap ρLie)) : ¬ Module.Finite ℝ E' := by
  intro hfin
  apply h
  let g : (E'.comap (ρLie (σ := σ))) →ₗ[ℝ] E' :=
    { toFun := fun P => ⟨ρ P.1, P.2⟩
      map_add' := fun P Q => Subtype.ext (map_add ρ P.1 Q.1)
      map_smul' := fun c P => Subtype.ext (map_smul ρ c P.1) }
  have hg : Function.Injective g := by
    intro P Q hPQ
    apply Subtype.ext
    apply ρ_injective
    exact congrArg Subtype.val hPQ
  exact Module.Finite.of_injective g hg

/-- Ocone-type infinite-dimensionality for polynomial data, as a statement about operators on
`C^∞(ℝ^σ)`: let `f_i`, `η`, `φ` be polynomials with `deg φ ≥ 3`.  A Lie algebra `E'` of linear
operators on `C^∞(ℝ^σ)` that contains `L₀ = ½(∑_i (∂_i - f_i)² - η)` and the multiplication
operator by `φ` is not finite-dimensional. -/
theorem smooth_polynomial_ocone_infinite_dim
    {f : σ → MvPolynomial σ ℝ} {η φ : MvPolynomial σ ℝ}
    {E' : LieSubalgebra ℝ (Module.End ℝ (Smooth σ))}
    (hL : AbstractDiffAlg.L₀ pdDer (fun j => ev (f j)) (ev η) ∈ E')
    (hφ : M ℝ (ev φ) ∈ E') (hdeg : 3 ≤ φ.totalDegree) :
    ¬ Module.Finite ℝ E' := by
  apply not_finite_of_comap_ρ
  refine WeylAlgebra.polynomial_ocone_infinite_dim (f := f) (η := η) (φ := φ) ?_ ?_ hdeg
  · change ρ (WeylAlgebra.L₀ f η) ∈ E'
    rw [ρ_L₀]; exact hL
  · change ρ (WeylAlgebra.M φ) ∈ E'
    rw [ρ_M]; exact hφ

end Realisation

end MitterLean.WeylSmooth
