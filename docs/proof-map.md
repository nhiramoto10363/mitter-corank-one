# Guide to the proof and formalization

[日本語](proof-map.ja.md) · [English PDF](../pdf/mitter-corank-one-en.pdf) · [Repository](../README.md)

Start with [StrongMitter.lean](../MitterLean/StrongMitter.lean). It takes smooth drift, observations and a proposed multiplier on the full state space. The [statement check](../checks/Statement.lean) writes out $L$ and the space of linear multipliers. The [smooth reduction](../MitterLean/Smooth/Reduction.lean) constructs a polynomial operator with the same multipliers. The [action on smooth functions](../MitterLean/SmoothPolynomial.lean) transfers the problem to [Main.lean](../MitterLean/Main.lean), where a maximal quadratic support is constructed and then excluded.

## Proof outline

Start by assuming that a non-affine multiplier exists. The lower half of the diagram follows the manuscript. Lean handles the constant nonzero column by growth of differential order.

~~~mermaid
flowchart TD
    A["A smooth system of rank n−1"] -->|"Main text"| C["§§2–3 · Maximal support and affine Wong matrix"]
    A -->|"Appendix A, Lean"| B["Same multipliers, polynomial operator"]
    B --> C
    C --> D["§4 · Inspect the last column"]
    D -->|"Zero column"| E["§5 · Lie closure"]
    D -->|"G = 0, d ≠ 0"| F["§6 · Dilation"]
    D -->|"G ≠ 0"| G["§§7–8 · Corrected derivative"]
    D -->|"Constant nonzero column"| G
    E --> H["§9 · Every multiplier is affine"]
    F --> H
    G --> H
~~~

## Correspondence

The section numbers link to the shared manuscript source. On GitHub the declaration links open the corresponding lines of Lean source. In a local copy, search the linked file for the declaration name.

| Section | Argument | Lean declarations |
| --- | --- | --- |
| [§1](../proof/sections/01-statement.tex) | Operator model, rank and finite dimensionality | [`smoothEta`](../MitterLean/Smooth/Estimation.lean#L27), [`smoothEstimationAlgebra`](../MitterLean/Smooth/Estimation.lean#L35), [`smoothLinearSpace`](../MitterLean/Smooth/Estimation.lean#L40) |
| [§1](../proof/sections/01-statement.tex) | Affine decomposition and dimension of the multiplier space | [`smoothMultiplierSpace`](../MitterLean/MultiplierSpace.lean#L26), [`smoothMultiplierSpace_eq`](../MitterLean/MultiplierSpace.lean#L84), [`smoothMultiplierDimension`](../MitterLean/MultiplierSpace.lean#L110) |
| [§2](../proof/sections/02-support.tex) | Degree bound in the polynomial model | [`degree_le_two`](../MitterLean/System.lean#L110), [`polynomial_ocone_infinite_dim`](../MitterLean/Operators/PolyWeyl.lean#L1081) |
| [§2](../proof/sections/02-support.tex) | Canonical support and its maximality | [`canonicalSystem`](../MitterLean/Main.lean#L29), [`multiplier_hessian_off_support`](../MitterLean/Support/Multipliers.lean#L28), [`multiplier_tail_zero`](../MitterLean/Support/Multipliers.lean#L78) |
| [§3](../proof/sections/03-curvature.tex) | First-order fields and affine curvature | [`visible_omega_affine`](../MitterLean/Curvature/Affine.lean#L415), [`tailCriterion`](../MitterLean/Curvature/LastCoefficient.lean#L351), [`omega_affine_of_canonical`](../MitterLean/Curvature/LastCoefficient.lean#L404) |
| [§4](../proof/sections/04-splitting.tex) | Support contains the last coordinate, or covers the visible ones | [`withTail_of_criterion`](../MitterLean/Support/WithLastContractions.lean#L544), [`fullVisible_polynomial`](../MitterLean/Support/FullVisible.lean#L220) |
| [§4](../proof/sections/04-splitting.tex) | Nonempty visible complement and the two slopes | [`complementForms_of_criterion`](../MitterLean/Support/VisibleContractions.lean#L394), [`visibleConstant_of_zero_matrix`](../MitterLean/Dilation/VisibleBlock.lean#L145) |
| [§5](../proof/sections/05-decoupled.tex) | Degree estimates and Lie closure | [`family_wle_one`](../MitterLean/Constant/WithLast.lean#L114), [`eta_wle_two`](../MitterLean/Constant/WithLast.lean#L136), [`allAffine_of_omega_tail_zero`](../MitterLean/Constant/Visible.lean#L225) |
| [§6](../proof/sections/06-dilation.tex) | Divided powers, recurrence and exclusion | [`Leads.lie`](../MitterLean/Dilation/DividedPowers.lean#L115), [`even_drops`](../MitterLean/Dilation/DividedPowers.lean#L189), [`exclude_pure_tail_slope`](../MitterLean/Dilation/Exclusion.lean#L72) |
| [§7](../proof/sections/07-correction.tex) | Construction and normalization of the correction | [`corrected_tail_mem`](../MitterLean/Correction/Normalize.lean#L67), [`normalize_correction`](../MitterLean/Correction/Normalize.lean#L142), [`corrected_degree`](../MitterLean/Correction/Normalize.lean#L253) |
| [§7](../proof/sections/07-correction.tex) | The third bracket and the last momentum | [`corrected_jacobi_identity`](../MitterLean/Correction/Jacobi.lean#L110), [`divisible_symbol_zero`](../MitterLean/Correction/OrderNilpotence.lean#L103), [`jacobi_vanishing`](../MitterLean/Correction/Jacobi.lean#L192) |
| [§8](../proof/sections/08-weight.tex) | Compatibility and the fourth homogeneous part | [`corrected_hessian_compatibility`](../MitterLean/Correction/Residual.lean#L90), [`phi_zero_visible_slopes_zero`](../MitterLean/Correction/Compatibility.lean#L285), [`phi_zero_quartic`](../MitterLean/Correction/Quartic.lean#L42) |
| [§8](../proof/sections/08-weight.tex) | Changing the drift and growth along an eigenvector | [`phi_zero_gauge`](../MitterLean/Weighted/Representative.lean#L31), [`gamma_matrix_iterates`](../MitterLean/Weighted/Eigenvector.lean#L181), [`visible_slope_zero`](../MitterLean/Weighted/Exclusion.lean#L29) |
| [§9](../proof/sections/09-conclusion.tex) | Case exhaustion and the smooth theorem | [`noCanonicalSystem`](../MitterLean/Main.lean#L66), [`strongMitterOperator`](../MitterLean/Main.lean#L85), [`strongMitterCorankOne`](../MitterLean/StrongMitter.lean#L47) |
| [§9.1](../proof/sections/09-conclusion.tex) | Dimension and rank of the separated smooth example | [`dimension`](../examples/Separated.lean#L203), [`linear_iff`](../examples/Separated.lean#L211), [`rank`](../examples/Separated.lean#L231), [`sine`](../examples/Separated.lean#L269) |

## Appendix A in Lean

The formal proof uses the appendix **before** the quadratic-support argument. A change of drift by a gradient preserves the potential $\eta$. In the separated case $\eta=P(x')+g_0(y)$, one may then remove $g_0$ without changing the multipliers. The new polynomial potential $\theta$ need not be the expression computed from the new drift. The example in §9.1 illustrates this distinction.

| Section | Argument | Lean declarations |
| --- | --- | --- |
| [A](../proof/sections/10-reduction.tex) | Orthogonal alignment and Proposition A.1 | [`exists_aligned`](../MitterLean/Smooth/Rotation.lean#L169), [`polynomial_data`](../MitterLean/Smooth/Reduction.lean#L57) |
| [A.1](../proof/sections/10-reduction.tex) | Uniform exponent and coordinate commutators | [`generated_order_bound`](../MitterLean/Smooth/Estimation.lean#L70), [`field_top`](../MitterLean/Smooth/Symbols.lean#L75), [`field_mixed`](../MitterLean/Smooth/Symbols.lean#L85) |
| [A.1](../proof/sections/10-reduction.tex) | Pure derivatives and polynomiality | [`isPolynomial_of_pure_partials`](../MitterLean/Smooth/Polynomiality.lean#L114), [`smooth_multiplier_polynomial`](../MitterLean/Smooth/Estimation.lean#L84), [`smooth_field_polynomial`](../MitterLean/Smooth/Estimation.lean#L92) |
| [A.2](../proof/sections/10-reduction.tex) | Polynomial drift with the same curvature | [`exists_polynomial_representative`](../MitterLean/Smooth/Curvature.lean#L105), [`polynomial_drift_reduction`](../MitterLean/Smooth/Gauge.lean#L63) |
| [A.2](../proof/sections/10-reduction.tex) | Scalar parts and visible derivatives of the potential | [`field_scalarPart`](../MitterLean/Smooth/FirstOrder.lean#L112), [`polynomial_visible_eta`](../MitterLean/Smooth/FirstOrder.lean#L143) |
| [A.3](../proof/sections/10-reduction.tex) | A nonzero last coefficient reduces to $ay+b$ | [`VerticalAction`](../MitterLean/Smooth/VerticalAction.lean#L36), [`exists_pure_coefficient`](../MitterLean/Smooth/VerticalAction.lean#L107), [`pure_coefficient_affine`](../MitterLean/Smooth/VerticalGrowth.lean#L101) |
| [A.3](../proof/sections/10-reduction.tex) | Second coefficient and the equation on each line | [`eventual_tail_equation`](../MitterLean/Smooth/SecondCoefficient.lean#L75), [`coupled_potential`](../MitterLean/Smooth/Coupled.lean#L110) |
| [A.4](../proof/sections/10-reduction.tex) | Mixed derivatives and separation | [`horizontal_field_lie_L`](../MitterLean/Smooth/Horizontal.lean#L65), [`uncoupled_mixed`](../MitterLean/Smooth/Horizontal.lean#L102), [`split_potential`](../MitterLean/Smooth/Decoupled.lean#L30) |
| [A.4](../proof/sections/10-reduction.tex) | Replacement of a commuting summand | [`independent_replacement`](../MitterLean/Smooth/Splitting.lean#L95), [`decoupled_potential`](../MitterLean/Smooth/Decoupled.lean#L111) |
| [A.5](../proof/sections/10-reduction.tex) | Integration by parts and translated tests | [`test_bound`](../MitterLean/Energy/TestFunction.lean#L62), [`driftEnergy_bound`](../MitterLean/Energy/TestFunction.lean#L115), [`drop_vertical_bound`](../MitterLean/Smooth/Reduction.lean#L28) |
| [A.5](../proof/sections/10-reduction.tex) | Affine changes, rescaling and degrees | [`BallBound.substitution`](../MitterLean/Energy/Bound.lean#L53), [`limit_nonneg`](../MitterLean/Energy/Rescaling.lean#L78), [`degree_constraint`](../MitterLean/Energy/Degree.lean#L75) |
| [A.5](../proof/sections/10-reduction.tex) | Faithful action and rank | [`ρ_injective`](../MitterLean/Smooth/WeylAction.lean#L385), [`OperatorSystem.map_algebra`](../MitterLean/SmoothPolynomial.lean#L36), [`OperatorSystem.smoothRank_eq`](../MitterLean/SmoothPolynomial.lean#L80) |

For polynomial inputs, the namespace `MitterLean.CorankOnePolynomial` also provides [`strongMitterPolynomial`](../MitterLean/Main.lean#L94) and [`affineSmoothMultiplier`](../MitterLean/SmoothPolynomial.lean#L153). The latter allows the candidate multiplier to be an arbitrary smooth function.

## How the cases fit together

Write $k=|S\cap\{1,\dots,n-1\}|$ and $b=\mathbf 1_{n\in S}$. Lean uses zero-based indices. The last index has value $n-1$, and $i<k$ selects the first $k$ visible indices. The matrix used for the quadratic rank is half the Hessian. These matrices have the same rank.

1. If $b=1$, the support contractions force constant curvature. [The constant case with the last coordinate](../MitterLean/Constant/WithLast.lean) applies.
2. If $b=0$ and $k=n-1$, the visible support is full. The Wong matrix is again constant.
3. Otherwise $1\le k\le n-2$. On the $m=n-1-k$ remaining visible coordinates $u$, the last column has linear part $Gu+dy$. [The weighted argument](../MitterLean/Weighted/Exclusion.lean) gives $G=0$. [Dilation](../MitterLean/Dilation/Exclusion.lean) excludes $d\ne0$ once $G=0$. The curvature is therefore constant.
4. In both visible-support cases, [`visibleSupportExclusion`](../MitterLean/Constant/Visible.lean#L775) finishes the proof. The value $m=1$ requires no separate argument. The third step is empty if $n=2$.

## Where the proofs differ

- **Section 2.** The manuscript bounds the order of differential operators and uses Taylor expansion along lines. Lean takes repeated commutators with each coordinate function, including the last one, which is external to $E$. This gives polynomial multipliers and polynomial first-order coefficients before the change of drift.
- **Section 5.** Both proofs use integration by parts. In Lean, the bound on balls survives changes of drift and the removal of a separate term. The [operator model](../MitterLean/System.lean) admits either this bound or the original formula for the potential. For the latter, polynomial squares also give the degree bounds. When the Wong matrix is constant with nonzero last column, Lean uses [ordinary order growth](../MitterLean/Constant/CoupledGrowth.lean). The manuscript uses the corrected derivative of Sections 7–8.
- **Section 7.** The manuscript evaluates the derivation identity at a phase point before comparing polynomial degrees. The Lean argument uses [the last nonzero iterate of a derivation](../MitterLean/Correction/DerivationOrder.lean) in a polynomial ring, which is an integral domain. In the Lean proof of the Jacobi identity, `Q` denotes the manuscript's $W$ and `K` denotes its $Q$.
- **Section 8.** Changing the drift by a gradient leaves the scalar potential $\eta$ fixed. In Lean the [polynomial gauge](../MitterLean/Operators/PolynomialGauge.lean) acts on the Weyl algebra. The [weighted calculation](../MitterLean/Weighted/Hamiltonian.lean) retains the lower-weight terms until their degrees have been bounded.

The formal theory starts with the differential operator. It makes no assertion about existence of solutions of a stochastic differential equation or the construction of a filter.
