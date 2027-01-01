module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Bracket formulas of Jiao–Yau (JSSC 2025), Lemma 2.13 1)–3)

* Part A: identities in an arbitrary associative ring (commutator bracket).
* Part B: a concrete algebraic model.  `F` is a commutative `R`-algebra
  (think `F = C^∞(ℝⁿ)`, `R = ℝ`), `d i` are pairwise commuting `R`-derivations
  of `F` (think `∂/∂x_i`), `f i : F` is the drift.  Operators are elements of
  `Module.End R F`; `M g` is multiplication by `g`, and `D i = d i - M (f i)`.

-/

namespace MitterLean

section Abstract

variable {A : Type*} [Ring A]

/-- JSSC Lemma 2.13 1): `[XY, Z] = X[Y,Z] + [X,Z]Y`. -/
theorem lie_mul_eq (X Y Z : A) : ⁅X * Y, Z⁆ = X * ⁅Y, Z⁆ + ⁅X, Z⁆ * Y := by
  simp only [Ring.lie_def]; noncomm_ring

/-- Abstract form of JSSC Lemma 2.13 2): if `g`, `h` commute and `[Dᵢ, h] = hᵢ`
with `g`, `hᵢ` arbitrary, then `[g Dᵢ, h] = g hᵢ`. -/
theorem lie_gD_h (g h hi Di : A) (hgh : g * h = h * g) (hDih : ⁅Di, h⁆ = hi) :
    ⁅g * Di, h⁆ = g * hi := by
  subst hDih
  simp only [Ring.lie_def]
  have e : h * (g * Di) = g * h * Di := by rw [← mul_assoc, hgh]
  rw [e]; noncomm_ring

/-- Abstract form of JSSC Lemma 2.13 3) (corrected: the second term carries `Dⱼ`):
`[g Dᵢ, h Dⱼ] = g h ω + g hᵢ Dⱼ - h gⱼ Dᵢ`, where `ω = [Dᵢ, Dⱼ]`,
`hᵢ = [Dᵢ, h]`, `gⱼ = [Dⱼ, g]` and `g h = h g`. -/
theorem lie_gD_hD (g h hi gj w Di Dj : A) (hgh : g * h = h * g)
    (hDih : ⁅Di, h⁆ = hi) (hDjg : ⁅Dj, g⁆ = gj) (hDD : ⁅Di, Dj⁆ = w) :
    ⁅g * Di, h * Dj⁆ = g * h * w + g * hi * Dj - h * gj * Di := by
  subst hDih hDjg hDD
  simp only [Ring.lie_def]
  have e : h * Dj * (g * Di) = g * h * Dj * Di + h * (Dj * g - g * Dj) * Di := by
    calc h * Dj * (g * Di)
        = h * (Dj * g - g * Dj) * Di + h * g * Dj * Di := by noncomm_ring
      _ = g * h * Dj * Di + h * (Dj * g - g * Dj) * Di := by rw [← hgh]; abel
  rw [e]; noncomm_ring

end Abstract

section Concrete

variable {R F ι : Type*} [CommRing R] [CommRing F] [Algebra R F]
variable (d : ι → Derivation R F F) (f : ι → F)

variable (R) in
/-- Multiplication operator by a function. -/
abbrev M (g : F) : Module.End R F := LinearMap.mulLeft R g

/-- `D i = ∂ᵢ - fᵢ` (JSSC eq. (5)). -/
def D (i : ι) : Module.End R F := (d i : F →ₗ[R] F) - M R (f i)

/-- Wong's matrix `ω i j = ∂ᵢ fⱼ - ∂ⱼ fᵢ` (JSSC Def. 2.10). -/
def ω (i j : ι) : F := d i (f j) - d j (f i)

theorem M_mul (g h : F) : M R g * M R h = M R (g * h) := by
  ext u; simp

/-- `[Dᵢ, h] = ∂ᵢ h`. -/
theorem lie_D_M (i : ι) (h : F) : ⁅D d f i, M R h⁆ = M R (d i h) := by
  ext u
  simp only [Ring.lie_def, D, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  ring

/-- `[Dᵢ, Dⱼ] = ω_{ji}`, assuming the derivations commute. -/
theorem lie_D_D (hd : ∀ i j a, d i (d j a) = d j (d i a)) (i j : ι) :
    ⁅D d f i, D d f j⁆ = M R (ω d f j i) := by
  ext u
  simp only [Ring.lie_def, D, ω, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
    map_sub, hd i j u]
  ring

/-- JSSC Lemma 2.13 2): `[g Dᵢ, h] = g ∂ᵢh`. -/
theorem lemma_2_13_2 (i : ι) (g h : F) :
    ⁅M R g * D d f i, M R h⁆ = M R (g * d i h) := by
  rw [lie_gD_h (M R g) (M R h) (M R (d i h)) (D d f i) (by rw [M_mul, M_mul, mul_comm])
    (lie_D_M d f i h), M_mul]

/-- JSSC Lemma 2.13 3), corrected form:
`[g Dᵢ, h Dⱼ] = g h ω_{ji} + g ∂ᵢh Dⱼ - h ∂ⱼg Dᵢ`. -/
theorem lemma_2_13_3 (hd : ∀ i j a, d i (d j a) = d j (d i a)) (i j : ι) (g h : F) :
    ⁅M R g * D d f i, M R h * D d f j⁆
      = M R (g * h * ω d f j i) + M R (g * d i h) * D d f j - M R (h * d j g) * D d f i := by
  rw [lie_gD_hD (M R g) (M R h) (M R (d i h)) (M R (d j g)) (M R (ω d f j i)) (D d f i) (D d f j)
    (by rw [M_mul, M_mul, mul_comm]) (lie_D_M d f i h) (lie_D_M d f j g) (lie_D_D d f hd i j)]
  simp only [M_mul]

end Concrete

end MitterLean
