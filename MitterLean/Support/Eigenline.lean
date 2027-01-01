module

public import MitterLean.Curvature.LastCoefficientGrowth
public import MitterLean.Support.Symbols
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

/-!
# Growth along an invariant eigenline

If the symmetric matrix of the quadratic last coefficient has a nonzero
eigenvalue with an eigenvector transverse to the visible space, the
symbol derivation restricts to a nonzero multiple of t² d/dt.
-/

namespace MitterLean.SymbolEigenline

noncomputable section

open MvPolynomial
open WongTailGen (T hamiltonian restrict)

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `ξᵀHξ / 2`. -/
def halfQuad (H : Matrix σ σ ℝ) : MvPolynomial σ ℝ :=
  C (1 / 2) * ∑ i, ∑ j, C (H i j) * X i * X j

/-- The derivation `𝒱 G = ξ_n (Hξ) ⋅ ∇_ξ G` of (6) in A4. -/
def V (H : Matrix σ σ ℝ) (n : σ) (G : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  X n * ∑ l, (∑ i, C (H l i) * X i) * pderiv l G

/-- The candidate symbols: `wSeq H n k = w_{k+2}`, with `w_2 = ξ_n (ξᵀHξ)` and
`w_{m+1} = 𝒱 w_m`. -/
def wSeq (H : Matrix σ σ ℝ) (n : σ) : ℕ → MvPolynomial σ ℝ
  | 0 => X n * ∑ i, ∑ j, C (H i j) * X i * X j
  | k + 1 => V H n (wSeq H n k)

omit [Fintype σ] [DecidableEq σ] in
private theorem half_two : (C (1 / 2 : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
  rw [← map_ofNat (C : ℝ →+* MvPolynomial σ ℝ) 2, ← C_mul]
  norm_num

/-- `∇(ξᵀHξ/2) = Hξ` for symmetric `H`. -/
theorem pderiv_halfQuad {H : Matrix σ σ ℝ} (hH : H.IsSymm) (l : σ) :
    pderiv l (halfQuad H) = ∑ i, C (H l i) * X i := by
  have hsym : ∀ i, H i l = H l i := fun i => hH.apply l i
  have hterm : ∀ i j, pderiv l (C (H i j) * X i * X j : MvPolynomial σ ℝ) =
      (if i = l then C (H i j) * X j else 0) + (if j = l then C (H i j) * X i else 0) := by
    intro i j
    simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, Pi.single_apply]
    split_ifs <;> ring
  simp only [halfQuad, Derivation.leibniz, pderiv_C, smul_eq_mul, map_sum,
    hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsym]
  rw [← two_mul, ← mul_assoc, half_two, one_mul, mul_zero, add_zero]

/-- `𝒱` is the symbol derivation `T` of `WongTailGen` with `w = ξᵀHξ/2`. -/
theorem V_eq_T {H : Matrix σ σ ℝ} (hH : H.IsSymm) (n : σ) (G : MvPolynomial σ ℝ) :
    V H n G = T n (halfQuad H) G := by
  simp only [V, T, pderiv_halfQuad hH]

/-- `w_{k+2} = 𝒱^{k+1} (|ξ|²/2)`: the sequence of A4 is the one treated in `WongTailGen`. -/
theorem wSeq_eq_iterate {H : Matrix σ σ ℝ} (hH : H.IsSymm) (n : σ) (k : ℕ) :
    wSeq H n k = (T n (halfQuad H))^[k + 1] hamiltonian := by
  induction k with
  | zero =>
    simp only [wSeq, zero_add, Function.iterate_one, T, pderiv_halfQuad hH,
      WongTailGen.pderiv_hamiltonian]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hH.apply j i]
  | succ k ih =>
    rw [wSeq, ih, V_eq_T hH, Function.iterate_succ_apply' (T n (halfQuad H)) (k + 1)]

/-! ## The eigenline `ξ = t v` -/

omit [Fintype σ] [DecidableEq σ] in
private theorem restrict_X (v : σ → ℝ) (n : σ) :
    restrict 0 v (X n) = Polynomial.C (v n) * Polynomial.X := by
  simp [restrict]

omit [DecidableEq σ] in
private theorem restrict_hamiltonian (v : σ → ℝ) :
    restrict 0 v (hamiltonian : MvPolynomial σ ℝ) =
      Polynomial.C ((∑ j, v j ^ 2) / 2) * Polynomial.X ^ 2 := by
  have h : (Polynomial.C ((∑ j, v j ^ 2) / 2) : Polynomial ℝ) =
      Polynomial.C (1 / 2) * ∑ j, Polynomial.C (v j) ^ 2 := by
    simp only [← map_pow, ← map_sum, ← Polynomial.C_mul]
    congr 1
    ring
  rw [h]
  simp only [hamiltonian, restrict, map_mul, map_sum, map_pow, aeval_C, aeval_X, Pi.zero_apply,
    map_zero, zero_add, Polynomial.algebraMap_eq, mul_pow, Finset.sum_mul, mul_assoc]

/-- **The closed form on the eigenline.**  If `H v = μ v`, then
`(𝒱^m (|ξ|²/2))(t v) = ((m+1)!/2) (μ v_n)^m |v|² t^{m+2}`. -/
theorem restrict_iterate {H : Matrix σ σ ℝ} (hH : H.IsSymm) (n : σ) (v : σ → ℝ) (μ : ℝ)
    (hv : H.mulVec v = μ • v) (m : ℕ) :
    restrict 0 v ((T n (halfQuad H))^[m] hamiltonian) =
      Polynomial.C (((m + 1).factorial : ℝ) / 2 * (μ * v n) ^ m * ∑ j, v j ^ 2) *
        Polynomial.X ^ (m + 2) := by
  have hgrad := fun j => WongTailGen.restrict_grad_of_linear H (pderiv_halfQuad hH) 0 v μ
    (by simp) hv j
  induction m with
  | zero =>
    rw [Function.iterate_zero, id, restrict_hamiltonian]
    congr 2
    simp
    ring
  | succ m ih =>
    rw [Function.iterate_succ_apply', WongTailGen.restrict_T n 0 v μ hgrad, ih, restrict_X,
      Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hc : (((m + 1 + 1).factorial : ℝ) / 2 * (μ * v n) ^ (m + 1) * ∑ j, v j ^ 2) =
        v n * μ * ((m + 2 : ℕ) : ℝ) *
          (((m + 1).factorial : ℝ) / 2 * (μ * v n) ^ m * ∑ j, v j ^ 2) := by
      rw [Nat.factorial_succ (m + 1)]
      push_cast
      ring
    rw [hc]
    simp only [Polynomial.C_mul, Nat.add_succ_sub_one]
    ring

/-- **A4, case (a), the displayed formula.**  With `m = k + 2`:
`w_m(t v) = (m!/2) (μ v_n)^{m-1} |v|² t^{m+1}`. -/
theorem restrict_wSeq {H : Matrix σ σ ℝ} (hH : H.IsSymm) (n : σ) (v : σ → ℝ) (μ : ℝ)
    (hv : H.mulVec v = μ • v) (k : ℕ) :
    restrict 0 v (wSeq H n k) =
      Polynomial.C (((k + 2).factorial : ℝ) / 2 * (μ * v n) ^ (k + 1) * ∑ j, v j ^ 2) *
        Polynomial.X ^ (k + 3) := by
  rw [wSeq_eq_iterate hH, restrict_iterate hH n v μ hv (k + 1)]

/-- **A4, case (a), from a given eigenvector.**  If `H v = μ v` with `μ ≠ 0` and `v_n ≠ 0`,
every `w_m` is nonzero. -/
theorem wSeq_ne_zero_of_eigenvector {H : Matrix σ σ ℝ} (hH : H.IsSymm) (n : σ) (v : σ → ℝ)
    (μ : ℝ) (hμ : μ ≠ 0) (hv : H.mulVec v = μ • v) (hvn : v n ≠ 0) (k : ℕ) :
    wSeq H n k ≠ 0 := by
  have hvne : v ≠ 0 := fun h => hvn (by rw [h]; rfl)
  rw [wSeq_eq_iterate hH]
  exact WongTailGen.quadratic_iterate_ne_zero n H (pderiv_halfQuad hH) v μ hμ hvne hv
    (Or.inl hvn) (k + 1)

/-! ## Existence of the eigenvector (spectral theorem) -/

omit [DecidableEq σ] in
/-- For a real symmetric `H` with `H k l ≠ 0` there is an eigenvector `v` for a nonzero
eigenvalue with `v l ≠ 0`.  (In A4 (a): `H e_n ≠ 0`, i.e. `e_n ∉ ker H = (im H)^⊥`.) -/
theorem exists_eigenvector_apply_ne_zero {H : Matrix σ σ ℝ} (hH : H.IsSymm) {k l : σ}
    (hkl : H k l ≠ 0) :
    ∃ (v : σ → ℝ) (μ : ℝ), μ ≠ 0 ∧ H.mulVec v = μ • v ∧ v l ≠ 0 := by
  classical
  have hA : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hH
  by_contra hcon
  push Not at hcon
  have hzero : ∀ i, hA.eigenvalues i * (hA.eigenvectorBasis i) l = 0 := by
    intro i
    by_cases hi : hA.eigenvalues i = 0
    · rw [hi, zero_mul]
    · rw [hcon _ _ hi (hA.mulVec_eigenvectorBasis i), mul_zero]
  apply hkl
  have hspec := congrFun (congrFun hA.spectral_theorem k) l
  rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply]
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id, star_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [mul_assoc, hzero i, mul_zero]

/-! ## The two cases together -/

/-- **A4, case (a).**  If `H` is symmetric and the `n`-th column of `H` is nonzero
(`H e_n ≠ 0`), every `w_m` is nonzero. -/
theorem wSeq_ne_zero_of_column_ne_zero {H : Matrix σ σ ℝ} (hH : H.IsSymm) (n : σ)
    (hcol : H.mulVec (Pi.single n 1) ≠ 0) (k : ℕ) : wSeq H n k ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hcol
  have hin : H i n ≠ 0 := by simpa using hi
  obtain ⟨v, μ, hμ, hv, hvn⟩ := exists_eigenvector_apply_ne_zero hH hin
  exact wSeq_ne_zero_of_eigenvector hH n v μ hμ hv hvn k

/-- **A4, cases (a) and (b).**  For a real symmetric `H ≠ 0`, every `w_m` is nonzero. -/
theorem wSeq_ne_zero {H : Matrix σ σ ℝ} (hH : H.IsSymm) (hne : H ≠ 0) (n : σ) (k : ℕ) :
    wSeq H n k ≠ 0 := by
  by_cases hcol : H.mulVec (Pi.single n 1) = 0
  · have hex : ∃ i j, H i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Matrix.ext h)
    obtain ⟨i, j, hij⟩ := hex
    obtain ⟨v, μ, hμ, hv, hvj⟩ := exists_eigenvector_apply_ne_zero hH hij
    have hvne : v ≠ 0 := fun h => hvj (by rw [h]; rfl)
    rw [wSeq_eq_iterate hH]
    exact WongTailGen.quadratic_iterate_ne_zero n H (pderiv_halfQuad hH) v μ hμ hvne hv
      (Or.inr hcol) (k + 1)
  · exact wSeq_ne_zero_of_column_ne_zero hH n hcol k

omit [DecidableEq σ] in
/-- `w_{k+2}` is homogeneous of degree `k + 3` (no hypothesis on `H`). -/
theorem isHomogeneous_wSeq (H : Matrix σ σ ℝ) (n : σ) (k : ℕ) :
    (wSeq H n k).IsHomogeneous (k + 3) := by
  induction k with
  | zero =>
    have h : (∑ i, ∑ j, C (H i j) * X i * X j : MvPolynomial σ ℝ).IsHomogeneous 2 :=
      IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ =>
        SupportSymbols.isHomogeneous_C_mul_X_mul_X (H i j) i j
    simpa [wSeq, add_comm] using (isHomogeneous_X ℝ n).mul h
  | succ k ih =>
    have hlin : ∀ l, (∑ i, C (H l i) * X i : MvPolynomial σ ℝ).IsHomogeneous 1 := fun l =>
      IsHomogeneous.sum _ _ _ fun i _ => by
        simpa using (isHomogeneous_C σ (H l i)).mul (isHomogeneous_X ℝ i)
    have hsum : (∑ l, (∑ i, C (H l i) * X i) * pderiv l (wSeq H n k)).IsHomogeneous
        (1 + (k + 3 - 1)) :=
      IsHomogeneous.sum _ _ _ fun l _ => (hlin l).mul ih.pderiv
    have := (isHomogeneous_X ℝ n).mul hsum
    rw [show 1 + (1 + (k + 3 - 1)) = k + 1 + 3 by omega] at this
    exact this

/-- **A4, conclusion for symbols.**  For a real symmetric `H ≠ 0` the candidate symbols
`w_2, w_3, …` are linearly independent. -/
theorem wSeq_linearIndependent {H : Matrix σ σ ℝ} (hH : H.IsSymm) (hne : H ≠ 0) (n : σ) :
    LinearIndependent ℝ (wSeq H n) :=
  SupportSymbols.linearIndependent_of_isHomogeneous (d := fun k => k + 3)
    (fun _ _ h => Nat.add_right_cancel h) (isHomogeneous_wSeq H n) (wSeq_ne_zero hH hne n)

/-- Exact total degree: `totalDegree w_{k+2} = k + 3`. -/
theorem wSeq_totalDegree {H : Matrix σ σ ℝ} (hH : H.IsSymm) (hne : H ≠ 0) (n : σ) (k : ℕ) :
    (wSeq H n k).totalDegree = k + 3 :=
  (isHomogeneous_wSeq H n k).totalDegree (wSeq_ne_zero hH hne n k)

/-! ## The same for `SupportSymbols.symbolSeq` (`σ = Fin N`) -/

/-- `SupportSymbols.poissonStep` is `V`. -/
theorem poissonStep_eq_V {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (a : Fin N)
    (G : MvPolynomial (Fin N) ℝ) : SupportSymbols.poissonStep H a G = V H a G := by
  rw [SupportSymbols.poissonStep_apply, V, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]

/-- `SupportSymbols.symbolSeq` is `wSeq`. -/
theorem symbolSeq_eq_wSeq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (a : Fin N) (k : ℕ) :
    SupportSymbols.symbolSeq H a k = wSeq H a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [SupportSymbols.symbolSeq, wSeq, ih, poissonStep_eq_V]

/-- `SupportSymbols.symbolSeq_ne_zero` without the hypothesis `H e_a = 0`. -/
theorem symbolSeq_ne_zero_of_ne_zero {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsSymm)
    (hne : H ≠ 0) (a : Fin N) (k : ℕ) : SupportSymbols.symbolSeq H a k ≠ 0 := by
  rw [symbolSeq_eq_wSeq]
  exact wSeq_ne_zero hH hne a k

/-- `SupportSymbols.symbolSeq_linearIndependent` without the hypothesis `H e_a = 0`. -/
theorem symbolSeq_linearIndependent_of_ne_zero {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsSymm) (hne : H ≠ 0) (a : Fin N) :
    LinearIndependent ℝ (SupportSymbols.symbolSeq H a) := by
  have h : SupportSymbols.symbolSeq H a = wSeq H a := funext (symbolSeq_eq_wSeq H a)
  rw [h]
  exact wSeq_linearIndependent hH hne a

/-- `SupportSymbols.phaseSymbolSeq_ne_zero` without the hypothesis `H e_a = 0`: the phase-space
candidate symbols (iterated Poisson brackets starting from `p_U = F(x) ξ_a`, `F` a quadratic
polynomial with Hessian `H`) are nonzero. -/
theorem phaseSymbolSeq_ne_zero_of_ne_zero {N : ℕ} (f0 : ℝ) (b : Fin N → ℝ)
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsSymm) (hne : H ≠ 0) (a : Fin N) (k : ℕ) :
    SupportSymbols.phaseSymbolSeq f0 b H a k ≠ 0 := by
  rw [SupportSymbols.phaseSymbolSeq_eq f0 b hH a k]
  intro h
  exact symbolSeq_ne_zero_of_ne_zero hH hne a k
    (SupportSymbols.liftXi_injective (h.trans (map_zero SupportSymbols.liftXi).symm))

/-- `SupportSymbols.phaseSymbolSeq_linearIndependent` without the hypothesis `H e_a = 0`. -/
theorem phaseSymbolSeq_linearIndependent_of_ne_zero {N : ℕ} (f0 : ℝ) (b : Fin N → ℝ)
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsSymm) (hne : H ≠ 0) (a : Fin N) :
    LinearIndependent ℝ (SupportSymbols.phaseSymbolSeq f0 b H a) := by
  have hcomp : SupportSymbols.phaseSymbolSeq f0 b H a =
      SupportSymbols.liftXi.toLinearMap ∘ SupportSymbols.symbolSeq H a := by
    funext k
    exact SupportSymbols.phaseSymbolSeq_eq f0 b hH a k
  rw [hcomp]
  exact (symbolSeq_linearIndependent_of_ne_zero hH hne a).map' SupportSymbols.liftXi.toLinearMap
    (LinearMap.ker_eq_bot.mpr SupportSymbols.liftXi_injective)

/-- Non-vacuity of case (a): on `Fin 2` with tail index `1`, `H = [[0,1],[1,0]]`
(`H e_1 = e_0 ≠ 0`, `H_{11} = 0` as in A4). -/
example (k : ℕ) : wSeq (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 k ≠ 0 := by
  refine wSeq_ne_zero_of_column_ne_zero ?_ 1 ?_ k
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  · intro h
    have := congrFun h 0
    simp [Matrix.mulVec, dotProduct] at this

end

end MitterLean.SymbolEigenline
