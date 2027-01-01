module

public import MitterLean.Operators.AbstractBracket
public import MitterLean.Operators.Commutators
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-!
# The abstract derivation model is realised by `C^∞(ℝ^ι)`

The abstract model uses a commutative `R`-algebra `F` with commuting derivations.
The modules `Operators.Bracket`, `Operators.Commutators` and `Operators.AbstractDiffAlg`
give the bracket identities in this setting. Here the coordinate derivatives on
smooth functions on `ℝ^ι` realize the model for every finite index type `ι`.

* `Smooth ι` : the type of `C^∞` functions `(ι → ℝ) → ℝ` (the elements of the `ℝ`-subalgebra
  `smoothSubalgebra ι` of `ContDiff ℝ ∞` functions), a commutative `ℝ`-algebra.
* `pd i g` : `x ↦ fderiv ℝ g x (Pi.single i 1)`, the partial derivative `∂_i g`.
* `pdDer i : Derivation ℝ (Smooth ι) (Smooth ι)` : `pd i` on `Smooth ι` (additivity, homogeneity,
  Leibniz rule).
* `pdDer_comm` : `∂_i ∂_j = ∂_j ∂_i` (Schwarz, `ContDiffAt.isSymmSndFDerivAt`).
* `X j` : the coordinate function, with `pdDer_X : ∂_i x_j = δ_ij`.
* `M_apply`, `D_apply`, `ω_apply`, `L₀_apply` : the operators of the abstract model, evaluated at a
  point, are the operators of the mathematical statement (multiplication, `∂_i - f_i`,
  `∂_i f_j - ∂_j f_i`, `½(∑ D_i² - η)`).
* Section `Instances` : JSSC Lemma 2.13 (0)–(8), Lemma 2.14 (0)–(4), antisymmetry and the cyclic
  identity of `ω`, and the integrand identity of the underdetermined PDE, as statements about
  `C^∞(ℝ^ι)`.
* Section `Pointwise` : two of them unfolded to statements about functions and `fderiv` only.

-/

namespace MitterLean.SmoothModel

open scoped BigOperators

/-- `C^∞` smoothness exponent (`ContDiff`'s own notation `∞` lives in a scope that also
redefines `ω`, which this file uses for Wong's matrix). -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section Model

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The `ℝ`-subalgebra of `(ι → ℝ) → ℝ` of `C^∞` functions. -/
def smoothSubalgebra : Subalgebra ℝ ((ι → ℝ) → ℝ) where
  carrier := {g | ContDiff ℝ ∞ g}
  mul_mem' := fun {a b} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) =>
    show ContDiff ℝ ∞ (a * b) from ha.mul hb
  add_mem' := fun {a b} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) =>
    show ContDiff ℝ ∞ (a + b) from ha.add hb
  algebraMap_mem' := fun r => (contDiff_const (c := r) : ContDiff ℝ ∞ fun _ : ι → ℝ => r)

variable (ι) in
/-- `C^∞(ℝ^ι)`: the type of `C^∞` functions `(ι → ℝ) → ℝ`.  (A `def`, not an `abbrev`, with the
ring structure copied from `smoothSubalgebra`: instance search and unification through the
`Subalgebra` structure made the instantiated statements time out.) -/
def Smooth : Type _ := ↥(smoothSubalgebra ι)

noncomputable instance : CommRing (Smooth ι) := inferInstanceAs (CommRing ↥(smoothSubalgebra ι))

noncomputable instance : Algebra ℝ (Smooth ι) :=
  inferInstanceAs (Algebra ℝ ↥(smoothSubalgebra ι))

instance : CoeFun (Smooth ι) (fun _ => (ι → ℝ) → ℝ) := ⟨fun g => g.1⟩

/-- A `C^∞` function as an element of `Smooth ι`. -/
def Smooth.mk (g : (ι → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) : Smooth ι := ⟨g, hg⟩

@[simp] theorem Smooth.mk_apply (g : (ι → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (x : ι → ℝ) :
    Smooth.mk g hg x = g x := rfl

theorem Smooth.contDiff (g : Smooth ι) : ContDiff ℝ ∞ (g : (ι → ℝ) → ℝ) := g.2

theorem Smooth.differentiableAt (g : Smooth ι) (x : ι → ℝ) :
    DifferentiableAt ℝ (g : (ι → ℝ) → ℝ) x :=
  (g.contDiff.differentiable (by simp)).differentiableAt

@[ext] theorem Smooth.ext {g h : Smooth ι} (H : ∀ x, g x = h x) : g = h :=
  Subtype.ext (funext H)

/-- The ring operations of `Smooth ι` are the pointwise ones. -/
@[simp] theorem Smooth.add_apply (g h : Smooth ι) (x : ι → ℝ) : (g + h) x = g x + h x := rfl
@[simp] theorem Smooth.mul_apply (g h : Smooth ι) (x : ι → ℝ) : (g * h) x = g x * h x := rfl
@[simp] theorem Smooth.sub_apply (g h : Smooth ι) (x : ι → ℝ) : (g - h) x = g x - h x := rfl
@[simp] theorem Smooth.neg_apply (g : Smooth ι) (x : ι → ℝ) : (-g) x = -g x := rfl
@[simp] theorem Smooth.zero_apply (x : ι → ℝ) : (0 : Smooth ι) x = 0 := rfl
@[simp] theorem Smooth.one_apply (x : ι → ℝ) : (1 : Smooth ι) x = 1 := rfl
@[simp] theorem Smooth.smul_apply (r : ℝ) (g : Smooth ι) (x : ι → ℝ) : (r • g) x = r * g x := rfl

/-- Evaluation at a point, as a ring homomorphism. -/
def Smooth.evalHom (x : ι → ℝ) : Smooth ι →+* ℝ where
  toFun g := g x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem Smooth.pow_apply (g : Smooth ι) (m : ℕ) (x : ι → ℝ) : (g ^ m) x = g x ^ m :=
  map_pow (Smooth.evalHom x) g m

@[simp] theorem Smooth.sum_apply {α : Type*} (s : Finset α) (G : α → Smooth ι) (x : ι → ℝ) :
    (∑ a ∈ s, G a) x = ∑ a ∈ s, G a x :=
  map_sum (Smooth.evalHom x) G s

variable [DecidableEq ι]

/-- The partial derivative `∂_i g` of a function on `ℝ^ι`, through the Fréchet derivative. -/
noncomputable def pd (i : ι) (g : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  fun x => fderiv ℝ g x (Pi.single i (1 : ℝ))

theorem contDiff_pd (i : ι) {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (pd i g) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff).comp hf

/-- Schwarz's theorem for `pd`, for `C^2` functions. -/
theorem pd_comm {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (i j : ι) :
    pd i (pd j g) = pd j (pd i g) := by
  funext x
  have hgx : ContDiffAt ℝ 2 g x := hg.contDiffAt
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hgx.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have h' (k : ι) : HasFDerivAt (pd k g)
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    by
      have := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).hasFDerivAt).comp x
        hfd.hasFDerivAt
      exact this
  have hsym : IsSymmSndFDerivAt ℝ g x := hgx.isSymmSndFDerivAt (by simp)
  change (fderiv ℝ (pd j g) x) (Pi.single i 1) = (fderiv ℝ (pd i g) x) (Pi.single j 1)
  rw [(h' j).fderiv, (h' i).fderiv]
  exact hsym (Pi.single i 1) (Pi.single j 1)

/-- `∂_i` as an `ℝ`-derivation of `C^∞(ℝ^ι)`. -/
noncomputable def pdDer (i : ι) : Derivation ℝ (Smooth ι) (Smooth ι) :=
  Derivation.mk'
    { toFun := fun g => Smooth.mk (pd i g) (contDiff_pd i g.contDiff)
      map_add' := fun a b => by
        ext x
        change fderiv ℝ ((a : (ι → ℝ) → ℝ) + (b : (ι → ℝ) → ℝ)) x (Pi.single i 1) = _
        rw [fderiv_add (a.differentiableAt x) (b.differentiableAt x)]
        rfl
      map_smul' := fun r a => by
        ext x
        change fderiv ℝ (r • (a : (ι → ℝ) → ℝ)) x (Pi.single i 1) = _
        rw [fderiv_const_smul (a.differentiableAt x)]
        rfl }
    (fun a b => by
      ext x
      change fderiv ℝ ((a : (ι → ℝ) → ℝ) * (b : (ι → ℝ) → ℝ)) x (Pi.single i 1) =
        a x * fderiv ℝ (b : (ι → ℝ) → ℝ) x (Pi.single i 1) +
          b x * fderiv ℝ (a : (ι → ℝ) → ℝ) x (Pi.single i 1)
      rw [fderiv_mul (a.differentiableAt x) (b.differentiableAt x)]
      simp [smul_eq_mul])

/-- The derivation `pdDer i` is the partial derivative `pd i`. -/
@[simp] theorem pdDer_apply (i : ι) (g : Smooth ι) (x : ι → ℝ) :
    pdDer i g x = pd i (g : (ι → ℝ) → ℝ) x := rfl

/-- The partial derivatives commute on `C^∞(ℝ^ι)`: the hypothesis `hd` of the abstract model. -/
theorem pdDer_comm (i j : ι) (a : Smooth ι) : pdDer i (pdDer j a) = pdDer j (pdDer i a) :=
  Smooth.ext fun x => congrFun (pd_comm (a.contDiff.of_le (by simp)) i j) x

/-- The coordinate function `x_j`. -/
def X (j : ι) : Smooth ι :=
  Smooth.mk (fun x => x j)
    (contDiff_apply ℝ (fun _ : ι => ℝ) j : ContDiff ℝ ∞ fun x : ι → ℝ => x j)

omit [DecidableEq ι] in
@[simp] theorem X_apply (j : ι) (x : ι → ℝ) : X j x = x j := rfl

/-- `∂_i x_j = δ_ij`: the hypothesis `hx` of the abstract model. -/
theorem pdDer_X (i j : ι) : pdDer i (X j) = if i = j then 1 else 0 := by
  ext x
  have h : HasFDerivAt (fun y : ι → ℝ => y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).hasFDerivAt
  change fderiv ℝ (fun y : ι → ℝ => y j) x (Pi.single i 1) = _
  rw [h.fderiv]
  change (Pi.single i (1 : ℝ) : ι → ℝ) j = _
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-! ### The operators of the model, evaluated at a point -/

variable (f : ι → Smooth ι) (η : Smooth ι)

omit [DecidableEq ι] in
/-- `M g` is multiplication by `g`. -/
theorem M_apply (g u : Smooth ι) (x : ι → ℝ) : M ℝ g u x = g x * u x := rfl

/-- `D_i u = ∂_i u - f_i u`. -/
theorem D_apply (i : ι) (u : Smooth ι) (x : ι → ℝ) :
    D pdDer f i u x = pd i (u : (ι → ℝ) → ℝ) x - f i x * u x := rfl

/-- `ω_ij = ∂_i f_j - ∂_j f_i`. -/
theorem ω_apply (i j : ι) (x : ι → ℝ) :
    ω pdDer f i j x = pd i (f j : (ι → ℝ) → ℝ) x - pd j (f i : (ι → ℝ) → ℝ) x := rfl

/-- `L₀ u = ½ (∑_i D_i (D_i u) - η u)`. -/
theorem L₀_apply (u : Smooth ι) :
    AbstractDiffAlg.L₀ pdDer f η u =
      (2⁻¹ : ℝ) • ((∑ i, D pdDer f i (D pdDer f i u)) - η * u) := by
  simp [AbstractDiffAlg.L₀, sq, LinearMap.sum_apply]

end Model

/-! ## The identities as statements about `C^∞(ℝ^ι)` -/

section Instances

open AbstractDiffAlg (L₀)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (f : ι → Smooth ι) (η g h φ : Smooth ι) (i j k : ι)

/-- JSSC Lemma 2.13 (0), first half, on `C^∞(ℝ^ι)`. -/
theorem smooth_lie_D_M : ⁅D pdDer f i, M ℝ h⁆ = M ℝ (pdDer i h) := lie_D_M pdDer f i h

/-- JSSC Lemma 2.13 (0), second half, on `C^∞(ℝ^ι)`. -/
theorem smooth_lie_D_D : ⁅D pdDer f i, D pdDer f j⁆ = M ℝ (ω pdDer f j i) :=
  lie_D_D pdDer f pdDer_comm i j

omit [DecidableEq ι] in
/-- JSSC Lemma 2.13 (1) for operators on `C^∞(ℝ^ι)`. -/
theorem smooth_lemma_2_13_1 (A B C : Module.End ℝ (Smooth ι)) :
    ⁅A * B, C⁆ = A * ⁅B, C⁆ + ⁅A, C⁆ * B := lie_mul_eq A B C

/-- JSSC Lemma 2.13 (2) on `C^∞(ℝ^ι)`. -/
theorem smooth_lemma_2_13_2 : ⁅M ℝ g * D pdDer f i, M ℝ h⁆ = M ℝ (g * pdDer i h) :=
  lemma_2_13_2 pdDer f i g h

/-- JSSC Lemma 2.13 (3) (corrected form) on `C^∞(ℝ^ι)`. -/
theorem smooth_lemma_2_13_3 :
    ⁅M ℝ g * D pdDer f i, M ℝ h * D pdDer f j⁆ =
      M ℝ (g * h * ω pdDer f j i) + M ℝ (g * pdDer i h) * D pdDer f j -
        M ℝ (h * pdDer j g) * D pdDer f i :=
  lemma_2_13_3 pdDer f pdDer_comm i j g h

/-- JSSC Lemma 2.13 (4) on `C^∞(ℝ^ι)`. -/
theorem smooth_lemma_2_13_4 :
    ⁅M ℝ g * (D pdDer f i) ^ 2, M ℝ h⁆ =
      M ℝ (2 * g * pdDer i h) * D pdDer f i + M ℝ (g * pdDer i (pdDer i h)) :=
  lemma_2_13_4 pdDer f i g h

/-- JSSC Lemma 2.13 (5) on `C^∞(ℝ^ι)`. -/
theorem smooth_lemma_2_13_5 :
    ⁅(D pdDer f i) ^ 2, M ℝ h * D pdDer f j⁆ =
      M ℝ (2 * pdDer i h) * D pdDer f i * D pdDer f j + M ℝ (2 * h * ω pdDer f j i) * D pdDer f i +
        M ℝ (pdDer i (pdDer i h)) * D pdDer f j + M ℝ (h * pdDer i (ω pdDer f j i)) :=
  lemma_2_13_5 pdDer f pdDer_comm i j h

/-- JSSC Lemma 2.13 (6) on `C^∞(ℝ^ι)`. -/
theorem smooth_lemma_2_13_6 :
    ⁅(D pdDer f i) ^ 2, (D pdDer f j) ^ 2⁆ =
      M ℝ (4 * ω pdDer f j i) * D pdDer f j * D pdDer f i + M ℝ (2 * pdDer j (ω pdDer f j i)) * D pdDer f i +
        M ℝ (2 * pdDer i (ω pdDer f j i)) * D pdDer f j +
        M ℝ (pdDer i (pdDer j (ω pdDer f j i)) + 2 * ω pdDer f j i ^ 2) :=
  lemma_2_13_6 pdDer f pdDer_comm i j

/-- JSSC Lemma 2.13 (7) on `C^∞(ℝ^ι)`. -/
theorem smooth_lemma_2_13_7 :
    ⁅(D pdDer f k) ^ 2, M ℝ h * D pdDer f i * D pdDer f j⁆ =
      M ℝ (2 * pdDer k h) * D pdDer f k * D pdDer f i * D pdDer f j +
        M ℝ (2 * h * ω pdDer f j k) * D pdDer f i * D pdDer f k +
        M ℝ (2 * h * ω pdDer f i k) * D pdDer f k * D pdDer f j +
        M ℝ (pdDer k (pdDer k h)) * D pdDer f i * D pdDer f j +
        M ℝ (2 * h * pdDer i (ω pdDer f j k)) * D pdDer f k + M ℝ (h * pdDer k (ω pdDer f j k)) * D pdDer f i +
        M ℝ (h * pdDer k (ω pdDer f i k)) * D pdDer f j + M ℝ (h * pdDer i (pdDer k (ω pdDer f j k))) :=
  lemma_2_13_7 pdDer f pdDer_comm i j k h

/-- JSSC Lemma 2.13 (8) on `C^∞(ℝ^ι)`. -/
theorem smooth_lemma_2_13_8 :
    ⁅M ℝ g * D pdDer f i * D pdDer f j, M ℝ h * D pdDer f k⁆ =
      M ℝ (g * pdDer j h) * D pdDer f i * D pdDer f k + M ℝ (g * pdDer i h) * D pdDer f j * D pdDer f k -
        M ℝ (h * pdDer k g) * D pdDer f i * D pdDer f j + M ℝ (g * h * ω pdDer f k j) * D pdDer f i +
        M ℝ (g * h * ω pdDer f k i) * D pdDer f j + M ℝ (g * pdDer i (pdDer j h)) * D pdDer f k +
        M ℝ (g * h * pdDer i (ω pdDer f k j)) :=
  lemma_2_13_8 pdDer f pdDer_comm i j k g h

/-- JSSC Lemma 2.14 (0) on `C^∞(ℝ^ι)`. -/
theorem smooth_lemma_2_14_0 :
    ⁅L₀ pdDer f η, M ℝ φ⁆ =
      (∑ a, M ℝ (pdDer a φ) * D pdDer f a) + (2⁻¹ : ℝ) • M ℝ (∑ a, pdDer a (pdDer a φ)) :=
  AbstractDiffAlg.lie_L₀_M pdDer f η φ

/-- JSSC Lemma 2.14 (1) on `C^∞(ℝ^ι)`: `[L₀, x_j] = D_j`. -/
theorem smooth_lemma_2_14_1 : ⁅L₀ pdDer f η, M ℝ (X j)⁆ = D pdDer f j :=
  AbstractBracket.lemma_2_14_1 pdDer f η X pdDer_X j

/-- JSSC Lemma 2.14 (2) on `C^∞(ℝ^ι)`. -/
theorem smooth_lemma_2_14_2 :
    ⁅⁅L₀ pdDer f η, M ℝ φ⁆, M ℝ φ⁆ = M ℝ (∑ a, (pdDer a φ) ^ 2) :=
  AbstractBracket.lemma_2_14_2 pdDer f η φ

/-- JSSC Lemma 2.14 (2) for a coordinate function on `C^∞(ℝ^ι)`. -/
theorem smooth_lemma_2_14_2_X : ⁅⁅L₀ pdDer f η, M ℝ (X j)⁆, M ℝ (X j)⁆ = 1 :=
  AbstractBracket.lemma_2_14_2_X pdDer f η X pdDer_X j

/-- JSSC Lemma 2.14 (3) on `C^∞(ℝ^ι)`. -/
theorem smooth_lemma_2_14_3 :
    ⁅L₀ pdDer f η, D pdDer f j⁆ =
      (∑ a, M ℝ (ω pdDer f j a) * D pdDer f a) + (2⁻¹ : ℝ) • M ℝ (∑ a, pdDer a (ω pdDer f j a)) +
        (2⁻¹ : ℝ) • M ℝ (pdDer j η) :=
  AbstractDiffAlg.lie_L₀_D pdDer f η pdDer_comm j

/-- JSSC Lemma 2.14 (4) on `C^∞(ℝ^ι)`: `[L₀, x_j²] = 2 x_j D_j + 1`. -/
theorem smooth_lemma_2_14_4 :
    ⁅L₀ pdDer f η, M ℝ (X j ^ 2)⁆ = M ℝ (2 * X j) * D pdDer f j + 1 :=
  AbstractBracket.lemma_2_14_4 pdDer f η X pdDer_X j

/-- Antisymmetry of Wong's matrix on `C^∞(ℝ^ι)`. -/
theorem smooth_ω_antisymm : ω pdDer f i j = -ω pdDer f j i :=
  AbstractDiffAlg.ω_antisymm pdDer f i j

/-- The cyclic identity of Wong's matrix on `C^∞(ℝ^ι)`. -/
theorem smooth_ω_cyclic :
    pdDer k (ω pdDer f i j) + pdDer i (ω pdDer f j k) + pdDer j (ω pdDer f k i) = 0 :=
  AbstractDiffAlg.ω_cyclic pdDer f pdDer_comm k i j

/-- The integrand identity of the underdetermined PDE on `C^∞(ℝ^ι)`. -/
theorem smooth_pde_integrand_identity (ψ : Smooth ι) :
    ψ ^ 2 * ((∑ a, pdDer a (f a)) + ∑ a, f a ^ 2) =
      (∑ a, (ψ * f a - pdDer a ψ) ^ 2) - (∑ a, (pdDer a ψ) ^ 2) + ∑ a, pdDer a (ψ ^ 2 * f a) :=
  AbstractBracket.pde_integrand_identity pdDer f ψ

end Instances

/-! ## Two statements with the model unfolded: functions and `fderiv` only -/

section Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cyclic identity `∂_l ω_ij + ∂_i ω_jl + ∂_j ω_li = 0` for a smooth drift
`f : ι → (ι → ℝ) → ℝ`, with `ω_ij = ∂_i f_j - ∂_j f_i` written out. -/
theorem ω_cyclic_pointwise (f : ι → (ι → ℝ) → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (l i j : ι) (x : ι → ℝ) :
    pd l (fun y => pd i (f j) y - pd j (f i) y) x +
      pd i (fun y => pd j (f l) y - pd l (f j) y) x +
      pd j (fun y => pd l (f i) y - pd i (f l) y) x = 0 := by
  have h := smooth_ω_cyclic (fun a => Smooth.mk (f a) (hf a)) i j l
  exact congrArg (fun g : Smooth ι => g x) h

/-- JSSC Lemma 2.13 (0), `[D_i, D_j] u = ω_ji u`, written out for smooth `f`, `u`:
`D_i (D_j u) - D_j (D_i u) = (∂_j f_i - ∂_i f_j) u` with `D_i v = ∂_i v - f_i v`. -/
theorem lie_D_D_pointwise (f : ι → (ι → ℝ) → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (u : (ι → ℝ) → ℝ) (hu : ContDiff ℝ ∞ u) (i j : ι) (x : ι → ℝ) :
    (pd i (fun y => pd j u y - f j y * u y) x - f i x * (pd j u x - f j x * u x)) -
      (pd j (fun y => pd i u y - f i y * u y) x - f j x * (pd i u x - f i x * u x)) =
      (pd j (f i) x - pd i (f j) x) * u x := by
  have h := smooth_lie_D_D (fun a => Smooth.mk (f a) (hf a)) i j
  have h' := congrArg (fun A : Module.End ℝ (Smooth ι) => A (Smooth.mk u hu) x) h
  exact h'

/-- The integrand identity
`ψ² (div f + |f|²) = |ψ f - ∇ψ|² - |∇ψ|² + div (ψ² f)` at every point, for smooth `f`, `ψ`. -/
theorem pde_integrand_identity_pointwise (f : ι → (ι → ℝ) → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (ψ : (ι → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (x : ι → ℝ) :
    ψ x ^ 2 * ((∑ a, pd a (f a) x) + ∑ a, f a x ^ 2) =
      (∑ a, (ψ x * f a x - pd a ψ x) ^ 2) - (∑ a, pd a ψ x ^ 2) +
        ∑ a, pd a (fun y => ψ y ^ 2 * f a y) x := by
  have h := smooth_pde_integrand_identity (fun a => Smooth.mk (f a) (hf a))
    (Smooth.mk ψ hψ)
  have h' := congrArg (fun g : Smooth ι => g x) h
  simp only [Smooth.mul_apply, Smooth.add_apply, Smooth.sub_apply, Smooth.pow_apply,
    Smooth.sum_apply, pdDer_apply, Smooth.mk_apply] at h'
  exact h'

end Pointwise

end MitterLean.SmoothModel
