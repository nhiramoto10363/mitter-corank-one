module

public import MitterLean.Correction.Jacobi
public import MitterLean.Weighted.Hamiltonian

@[expose] public section

/-!
# Excluding a nonzero visible slope of the last column

The ordinary order argument kills the residual matrix and the last
Hessian row. Only one weighted-symbol calculation is needed. A nonzero
symmetric block has an eigenvector with nonzero eigenvalue, producing
elements of arbitrarily high weight.
-/

namespace MitterLean.CorankOnePolynomial.OperatorSystem

open MvPolynomial PolyWeyl PolyWeyl.WeylAlgebra
local notation "ω" => PolyWeyl.WeylAlgebra.ω

noncomputable section

variable {n k : ℕ} {s : OperatorSystem n}
  {G : Matrix (Fin (n - 1 - k)) (Fin (n - 1 - k)) ℝ}
  {d : Fin (n - 1 - k) → ℝ}

/-- The case with nonzero visible slope cannot occur. -/
theorem visible_slope_zero (hn : 3 ≤ n) (he : s.Eligible)
    (hs : s.Normalized) (_hk : 1 ≤ k) (hkn : k ≤ n - 2)
    (hp : s.Canonical k 0) (hr : s.quadraticRank = k)
    (hc : supportedCurvatureConstant s k) (ht : tailComplementForm s k G d) : G = 0 := by
  classical
  by_contra hG
  obtain ⟨y, g, hy, hQ⟩ := corrected_tail_mem hn he hs hkn hp hr ht hG
  obtain ⟨p, _, hQ', hsupport⟩ := normalize_correction hn he hs hkn hp hc hy hQ
  have hF (i : Fin n) (hi : i.val < n - 1) :
      (pderiv i (g - p) - ω s.drift i y).totalDegree ≤ 1 ∧
      pderiv y (pderiv i (g - p) - ω s.drift i y) = 0 :=
    normalized_residual hy hn he hs hkn hp hr hc hQ' hsupport hi
  have hdegree := corrected_degree hn he hs hkn hp hr hQ' (fun i hi => (hF i hi).1)
  have hcompat := corrected_hessian_compatibility hy hn he hs hkn hp hr hQ' hdegree
  have heta (i : Fin n) (hi : i.val < k) :
      pderiv i (homogeneousComponent 4 s.eta) = 0 :=
    quartic_derivative_zero
      (supported_eta_derivative hy he hs hkn hc hi hQ' hdegree)
  obtain ⟨hphi, hlast⟩ := jacobi_vanishing hn he hs hkn hp hr hy hdegree hQ' hF
  have hquartic := phi_zero_quartic hy hc ht hsupport hF hphi hcompat.1 heta
  obtain ⟨u, hu⟩ := phi_zero_gauge hy hc ht hsupport hF hphi hcompat.1
    (by omega) hdegree
  let H : Matrix (Fin n) (Fin n) ℝ := fun i j => (pderiv i (pderiv j (g - p))).coeff 0
  have hH (i j : Fin n) : H i j = H j i := by
    dsimp only [H]
    rw [pderiv_comm]
  have hne : H ≠ 0 := hessian_ne_zero hy ht hG hphi
  obtain ⟨v, hv⟩ := WeightedFlow.gamma_matrix_iterates y H hH hne hlast
  have hγ := phi_zero_gamma_transport hs hy hQ' hu hdegree hcompat.2 hquartic v
  exact weighted_not_finite hγ (fun j => (hv j).1) he.1

end

end MitterLean.CorankOnePolynomial.OperatorSystem
