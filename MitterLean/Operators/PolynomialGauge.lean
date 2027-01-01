module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MitterLean.Smooth.WeylAction
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import MitterLean.Support.Forms

@[expose] public section

/-!
# Polynomial gauge transformations

Conjugation by the exponential of a polynomial is defined on smooth
functions. It preserves the polynomial Weyl algebra. A polynomial
primitive exists whenever the two drifts have the same curvature.
-/

namespace MitterLean.CorankOnePolynomial

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra

noncomputable section

variable {n : ℕ}

section Gauge

open WeylSmooth (ρ ev dS)
open SmoothModel (Smooth pdDer)

def gaugeExp (v : Smooth (Fin n)) : Smooth (Fin n) :=
  Smooth.mk (fun x => Real.exp (v x)) v.contDiff.exp

def expGaugeLinear (u : Smooth (Fin n)) : Smooth (Fin n) ≃ₗ[ℝ] Smooth (Fin n) where
  toLinearMap := LinearMap.mulLeft ℝ (gaugeExp (-u))
  invFun g := gaugeExp u * g
  left_inv g := by
    apply Smooth.ext
    intro x
    change Real.exp (u x) * (Real.exp (-u x) * g x) = g x
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  right_inv g := by
    apply Smooth.ext
    intro x
    change Real.exp (-u x) * (Real.exp (u x) * g x) = g x
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

def gaugeLinear (u : Poly n) : Smooth (Fin n) ≃ₗ[ℝ] Smooth (Fin n) :=
  expGaugeLinear (ev u)

def gaugeSmooth (u : Poly n) : Module.End ℝ (Smooth (Fin n)) ≃ₐ[ℝ]
    Module.End ℝ (Smooth (Fin n)) := (gaugeLinear u).conjAlgEquiv ℝ

private theorem gaugeSmooth_M (u g : Poly n) :
    gaugeSmooth u (ρ (WeylAlgebra.M g)) = ρ (WeylAlgebra.M g) := by
  rw [WeylSmooth.ρ_M]
  apply LinearMap.ext
  intro v
  apply Smooth.ext
  intro x
  change Real.exp (-ev u x) * (ev g x * (Real.exp (ev u x) * v x)) = ev g x * v x
  calc
    _ = (Real.exp (-ev u x) * Real.exp (ev u x)) * (ev g x * v x) := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem pdDer_gaugeExp (v : Smooth (Fin n)) (i : Fin n) :
    pdDer i (gaugeExp v) = gaugeExp v * pdDer i v := by
  apply Smooth.ext
  intro x
  change fderiv ℝ (fun y => Real.exp (v y)) x (Pi.single i 1) =
    Real.exp (v x) * fderiv ℝ (fun y => v y) x (Pi.single i 1)
  rw [fderiv_exp (v.differentiableAt x)]
  rfl

private theorem gaugeSmooth_del (u : Poly n) (i : Fin n) :
    gaugeSmooth u (ρ (del i)) = ρ (del i + WeylAlgebra.M (pderiv i u)) := by
  rw [map_add, WeylSmooth.ρ_del, WeylSmooth.ρ_M, WeylSmooth.ev_pderiv]
  apply LinearMap.ext
  intro v
  change gaugeExp (-ev u) * pdDer i (gaugeExp (ev u) * v) =
    pdDer i v + pdDer i (ev u) * v
  rw [Derivation.leibniz, pdDer_gaugeExp]
  have h : gaugeExp (-ev u) * gaugeExp (ev u) = 1 := by
    apply Smooth.ext
    intro x
    change Real.exp (-ev u x) * Real.exp (ev u x) = 1
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [smul_eq_mul]
  calc
    _ = (gaugeExp (-ev u) * gaugeExp (ev u)) *
          (pdDer i v + pdDer i (ev u) * v) := by ring
    _ = _ := by rw [h, one_mul]

theorem gaugeSmooth_exists (u : Poly n) (P : WeylAlgebra (Fin n) ℝ) :
    ∃ Q, ρ Q = gaugeSmooth u (ρ P) := by
  induction P using WeylSmooth.weyl_induction with
  | hM g => exact ⟨WeylAlgebra.M g, (gaugeSmooth_M u g).symm⟩
  | hdel i => exact ⟨del i + WeylAlgebra.M (pderiv i u), (gaugeSmooth_del u i).symm⟩
  | hadd P Q hP hQ =>
    obtain ⟨P', hP'⟩ := hP
    obtain ⟨Q', hQ'⟩ := hQ
    exact ⟨P' + Q', by simp [hP', hQ']⟩
  | hmul P Q hP hQ =>
    obtain ⟨P', hP'⟩ := hP
    obtain ⟨Q', hQ'⟩ := hQ
    exact ⟨P' * Q', by simp [hP', hQ']⟩

/-- Conjugation by the exponential of a polynomial preserves polynomial differential operators. -/
def polynomialGauge (u : Poly n) :
    WeylAlgebra (Fin n) ℝ →ₐ[ℝ] WeylAlgebra (Fin n) ℝ :=
  { toFun := fun P => (gaugeSmooth_exists u P).choose
    map_one' := WeylSmooth.ρ_injective (by
      rw [(gaugeSmooth_exists u 1).choose_spec, map_one, map_one])
    map_mul' := fun P Q => WeylSmooth.ρ_injective (by
      rw [(gaugeSmooth_exists u (P * Q)).choose_spec, map_mul, map_mul, map_mul,
        (gaugeSmooth_exists u P).choose_spec, (gaugeSmooth_exists u Q).choose_spec])
    map_zero' := WeylSmooth.ρ_injective (by
      rw [(gaugeSmooth_exists u 0).choose_spec, map_zero, map_zero])
    map_add' := fun P Q => WeylSmooth.ρ_injective (by
      rw [(gaugeSmooth_exists u (P + Q)).choose_spec, map_add, map_add, map_add,
        (gaugeSmooth_exists u P).choose_spec, (gaugeSmooth_exists u Q).choose_spec])
    commutes' := fun c => WeylSmooth.ρ_injective (by
      rw [(gaugeSmooth_exists u (algebraMap ℝ _ c)).choose_spec,
        AlgHom.commutes, AlgEquiv.commutes]) }

private theorem rho_polynomialGauge (u : Poly n) (P : WeylAlgebra (Fin n) ℝ) :
    ρ (polynomialGauge u P) = gaugeSmooth u (ρ P) :=
  (gaugeSmooth_exists u P).choose_spec

theorem polynomialGauge_M (u g : Poly n) : polynomialGauge u (WeylAlgebra.M g) = WeylAlgebra.M g :=
  WeylSmooth.ρ_injective ((rho_polynomialGauge u _).trans (gaugeSmooth_M u g))

theorem polynomialGauge_del (u : Poly n) (i : Fin n) :
    polynomialGauge u (del i) = del i + WeylAlgebra.M (pderiv i u) :=
  WeylSmooth.ρ_injective ((rho_polynomialGauge u _).trans (gaugeSmooth_del u i))

/-- The drift shifts by the gradient of the conjugating polynomial. -/
theorem polynomialGauge_D (u : Poly n) (f : Fin n → Poly n) (i : Fin n) :
    polynomialGauge u (WeylAlgebra.D f i) =
      WeylAlgebra.D (fun j => f j - pderiv j u) i := by
  rw [WeylAlgebra.D, WeylAlgebra.D, map_sub, polynomialGauge_del, polynomialGauge_M, M_sub]
  abel

/-- The gauge transport keeps the original potential in the generator. -/
theorem polynomialGauge_L₀ (u η : Poly n) (f : Fin n → Poly n) :
    polynomialGauge u (WeylAlgebra.L₀ f η) =
      WeylAlgebra.L₀ (fun j => f j - pderiv j u) η := by
  simp only [WeylAlgebra.L₀, map_smul, map_sub, map_sum, map_pow, polynomialGauge_D,
    polynomialGauge_M]

/-- Gauging a Lie subalgebra preserves the multiplication operators and finite dimension. -/
def polynomialGaugeLie (u : Poly n) :
    WeylAlgebra (Fin n) ℝ →ₗ⁅ℝ⁆ WeylAlgebra (Fin n) ℝ :=
  { (polynomialGauge u).toLinearMap with
    map_lie' := fun {P Q} => by
      change polynomialGauge u ⁅P, Q⁆ = ⁅polynomialGauge u P, polynomialGauge u Q⁆
      simp only [Ring.lie_def, map_sub, map_mul] }

theorem polynomialGaugeLie_apply (u : Poly n) (P : WeylAlgebra (Fin n) ℝ) :
    polynomialGaugeLie u P = polynomialGauge u P := rfl

theorem polynomialGauge_injective (u : Poly n) : Function.Injective (polynomialGauge u) := by
  intro P Q h
  apply WeylSmooth.ρ_injective
  apply (gaugeSmooth u).injective
  simpa only [← rho_polynomialGauge] using congrArg (fun T => ρ T) h

/-- Reversing the sign of the primitive reverses the conjugation. -/
theorem polynomialGauge_neg_apply (u : Poly n) (P : WeylAlgebra (Fin n) ℝ) :
    polynomialGauge (-u) (polynomialGauge u P) = P := by
  induction P using WeylSmooth.weyl_induction with
  | hM g => rw [polynomialGauge_M, polynomialGauge_M]
  | hdel i =>
    simp only [polynomialGauge_del, map_add, polynomialGauge_M, map_neg]
    have hm := map_neg (MAlgHom (σ := Fin n) (R := ℝ)) (pderiv i u)
    change WeylAlgebra.M (-(pderiv i u)) = -WeylAlgebra.M (pderiv i u) at hm
    rw [hm]
    abel
  | hadd P Q hP hQ => simp only [map_add, hP, hQ]
  | hmul P Q hP hQ => simp only [map_mul, hP, hQ]

end Gauge

theorem pderiv_homogeneousComponent_succ (i : Fin n) (k : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    pderiv i (homogeneousComponent (k + 1) p) = homogeneousComponent k (pderiv i p) := by
  ext m
  rw [coeff_pderiv, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_pderiv,
    map_add, Finsupp.degree_single]
  split_ifs <;> simp_all

/-- A closed polynomial one-form has a polynomial primitive. -/
theorem exists_polynomial_primitive (g : Fin n → MvPolynomial (Fin n) ℝ)
    (hg : ∀ i j, pderiv i (g j) = pderiv j (g i)) :
    ∃ u : MvPolynomial (Fin n) ℝ, ∀ i, pderiv i u = g i := by
  classical
  let d := ∑ j, (g j).totalDegree
  let q := fun k i => homogeneousComponent k (g i)
  have hq (k : ℕ) (i j : Fin n) : pderiv i (q k j) = pderiv j (q k i) := by
    cases k with
    | zero => simp [q, homogeneousComponent_zero]
    | succ k => simp [q, pderiv_homogeneousComponent_succ, hg i j]
  have hterm (k : ℕ) (i : Fin n) :
      pderiv i (∑ j, X j * q k j) = ((k : ℝ) + 1) • q k i := by
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, pderiv_X]
    rw [Finset.sum_add_distrib]
    have he := (homogeneousComponent_isHomogeneous (n := k) (φ := g i)).sum_X_mul_pderiv
    change ∑ j, X j * pderiv j (q k i) = k • q k i at he
    simp_rw [hq k i]
    rw [he]
    simp [add_smul, Nat.cast_smul_eq_nsmul, add_comm, Pi.single_apply, mul_ite]
  refine ⟨∑ k ∈ Finset.range (d + 1), ((k : ℝ) + 1)⁻¹ • (∑ j, X j * q k j), ?_⟩
  intro i
  simp only [map_sum, (pderiv i).map_smul, hterm, smul_smul]
  have hinv (k : ℕ) : ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1) = 1 :=
    inv_mul_cancel₀ (by positivity)
  simp only [hinv, one_smul, q]
  have hi : (g i).totalDegree ≤ d :=
    Finset.single_le_sum (f := fun j => (g j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi))]
  · exact sum_homogeneousComponent (g i)
  · intro k _ hk
    exact homogeneousComponent_eq_zero k (g i) (by simpa using hk)

theorem exists_polynomial_gauge_of_curvature_eq
    (f f' : Fin n → MvPolynomial (Fin n) ℝ)
    (h : ∀ i j, WeylAlgebra.ω f i j = WeylAlgebra.ω f' i j) :
    ∃ u : MvPolynomial (Fin n) ℝ, ∀ i, pderiv i u = f i - f' i := by
  apply exists_polynomial_primitive
  intro i j
  simp only [map_sub]
  have hij := h i j
  unfold WeylAlgebra.ω at hij
  exact sub_eq_sub_iff_sub_eq_sub.mp hij

end

end MitterLean.CorankOnePolynomial
