module

public import MitterLean.Smooth.Curvature
public import MitterLean.Smooth.Primitive

@[expose] public section

/-!
# Changing the drift and keeping the potential

Conjugation by multiplication by `exp (-u)` changes the drift from `f`
to `f - ∇u`. It fixes *all* smooth multipliers, and in particular the
original potential. Recomputing the potential would lose this property.
-/

namespace MitterLean.SmoothModel

open AbstractDiffAlg CorankOnePolynomial WeylSmooth

noncomputable section

attribute [local instance] WeylSmooth.instLieRingEndSmooth WeylSmooth.instLieAlgebraEndSmooth

variable {n m : ℕ} (u : Fn n)

def expConj : EndOp n ≃ₐ[ℝ] EndOp n := (expGaugeLinear u).conjAlgEquiv ℝ

theorem expConj_M (v : Fn n) : expConj u (M ℝ v) = M ℝ v := by
  apply conj_eq
  intro g
  change gaugeExp (-u) * (v * g) = v * (gaugeExp (-u) * g)
  rw [mul_left_comm]

theorem expConj_D (f : Fin n → Fn n) (i : Fin n) :
    expConj u (D pdDer f i) = D pdDer (fun j => f j - pdDer j u) i := by
  apply conj_eq
  intro g
  change gaugeExp (-u) * (pdDer i g - f i * g) =
    pdDer i (gaugeExp (-u) * g) - (f i - pdDer i u) * (gaugeExp (-u) * g)
  rw [Derivation.leibniz, pdDer_gaugeExp, map_neg]
  simp only [smul_eq_mul]
  ring

theorem expConj_L (f : Fin n → Fn n) (η : Fn n) :
    expConj u (L₀ pdDer f η) = L₀ pdDer (fun j => f j - pdDer j u) η := by
  simp only [L₀, map_smul, map_sub, map_sum, expConj_M, map_pow, expConj_D]

variable {f F : Fin n → Fn n} {η : Fn n} {h : Fin m → Fn n}

theorem gauge_of_equal_curvature (he : ∀ i j, ω pdDer F i j = ω pdDer f i j) :
    ∃ e : EndOp n ≃ₐ[ℝ] EndOp n, (∀ v, e (M ℝ v) = M ℝ v) ∧
      (generated f η h).map e.toLieEquiv.toLieHom = generated F η h := by
  have hc (i j) : pdDer i (f j - F j) = pdDer j (f i - F i) := by
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp (he i j).symm
  obtain ⟨v,hv⟩ := exists_smooth_primitive (fun j => f j - F j) hc
  have hF : (fun j => f j - pdDer j v) = F := by
    funext j
    rw [hv, sub_sub_cancel]
  exact ⟨expConj v, expConj_M v, generated_map _ (by rw [expConj_L, hF])
    (fun j => expConj_M v (h j))⟩

theorem polynomial_drift_reduction
    (hf : Module.Finite ℝ (smoothEstimationAlgebra f h))
    (ha : Aligned (smoothEstimationAlgebra f h)) :
    ∃ F : Fin n → Poly n,
      Module.Finite ℝ (generated (fun i => ev (F i)) (smoothEta f h) h) ∧
      Aligned (generated (fun i => ev (F i)) (smoothEta f h) h) ∧
      ∀ g, M ℝ g ∈ smoothEstimationAlgebra f h ↔
        M ℝ g ∈ generated (fun i => ev (F i)) (smoothEta f h) h := by
  have hω := polynomial_curvature (smooth_order_bound hf) ha smooth_generator_mem
  obtain ⟨F,hF⟩ := exists_polynomial_representative hω
  obtain ⟨e,he,hm⟩ := gauge_of_equal_curvature (η := smoothEta f h) (h := h) hF
  have hmem (g : Fn n) := mem_conj hm (M ℝ g)
  simp_rw [he] at hmem
  exact ⟨F, finite_conj hm hf, (linearMultipliers_eq hmem).symm.trans ha, hmem⟩

end

end MitterLean.SmoothModel
