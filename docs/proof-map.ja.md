# 証明と Lean の対応表

[English](proof-map.md) · [日本語版 PDF](../pdf/mitter-corank-one-ja.pdf) · [リポジトリ](../README.ja.md)

まず [StrongMitter.lean](../MitterLean/StrongMitter.lean) を開きます。入力は全空間で滑らかなドリフト、観測関数、乗算元です。[定理の検査](../checks/Statement.lean)では $L$ と線形乗算元の空間を定義から書き下しています。[滑らかな場合の帰着](../MitterLean/Smooth/Reduction.lean)により乗算元を変えずに多項式係数の作用素を構成します。[滑らかな関数への作用](../MitterLean/SmoothPolynomial.lean)を通じて [Main.lean](../MitterLean/Main.lean) に移り、階数最大の二次部の台を構成して、その可能性をすべて排除します。

## 証明の道筋

非アフィンな乗算元を仮定して出発します。図の下半分は本文の分岐です。Lean では非零の定数列を微分階数の増大で排除します。

~~~mermaid
flowchart TD
    A["線形階数 n−1 の滑らかな系"] -->|"本文"| C["第 2–3 節　最大台と Wong 行列のアフィン性"]
    A -->|"付録 A、Lean"| B["乗算元を保つ多項式係数の作用素"]
    B --> C
    C --> D["第 4 節　最終列による場合分け"]
    D -->|"零の列"| E["第 5 節　Lie 括弧による閉包"]
    D -->|"G = 0, d ≠ 0"| F["第 6 節　拡大縮小"]
    D -->|"G ≠ 0"| G["第 7–8 節　補正微分作用素"]
    D -->|"非零の定数列"| G
    E --> H["第 9 節　全乗算元がアフィン"]
    F --> H
    G --> H
~~~

## 節ごとの対応

節番号から日英共通の原稿へ移動できます。GitHub 上で宣言名をクリックすると Lean の該当行が開きます。手元のコピーではリンク先のファイル内で宣言名を検索できます。

| 節 | 議論 | Lean の宣言 |
| --- | --- | --- |
| [§1](../proof/sections/01-statement.tex) | 作用素モデル、線形階数と有限次元性 | [`smoothEta`](../MitterLean/Smooth/Estimation.lean#L27), [`smoothEstimationAlgebra`](../MitterLean/Smooth/Estimation.lean#L35), [`smoothLinearSpace`](../MitterLean/Smooth/Estimation.lean#L40) |
| [§1](../proof/sections/01-statement.tex) | 乗算元のアフィン分解と次元 | [`smoothMultiplierSpace`](../MitterLean/MultiplierSpace.lean#L26), [`smoothMultiplierSpace_eq`](../MitterLean/MultiplierSpace.lean#L84), [`smoothMultiplierDimension`](../MitterLean/MultiplierSpace.lean#L110) |
| [§2](../proof/sections/02-support.tex) | 多項式版の次数上限 | [`degree_le_two`](../MitterLean/System.lean#L110), [`polynomial_ocone_infinite_dim`](../MitterLean/Operators/PolyWeyl.lean#L1081) |
| [§2](../proof/sections/02-support.tex) | 標準形の台と階数の最大性 | [`canonicalSystem`](../MitterLean/Main.lean#L29), [`multiplier_hessian_off_support`](../MitterLean/Support/Multipliers.lean#L28), [`multiplier_tail_zero`](../MitterLean/Support/Multipliers.lean#L78) |
| [§3](../proof/sections/03-curvature.tex) | 一階作用素と曲率のアフィン性 | [`visible_omega_affine`](../MitterLean/Curvature/Affine.lean#L415), [`tailCriterion`](../MitterLean/Curvature/LastCoefficient.lean#L351), [`omega_affine_of_canonical`](../MitterLean/Curvature/LastCoefficient.lean#L404) |
| [§4](../proof/sections/04-splitting.tex) | 最終座標を含む台、または可視座標全体を覆う台 | [`withTail_of_criterion`](../MitterLean/Support/WithLastContractions.lean#L544), [`fullVisible_polynomial`](../MitterLean/Support/FullVisible.lean#L220) |
| [§4](../proof/sections/04-splitting.tex) | 空でない可視補空間と二種類の傾き | [`complementForms_of_criterion`](../MitterLean/Support/VisibleContractions.lean#L394), [`visibleConstant_of_zero_matrix`](../MitterLean/Dilation/VisibleBlock.lean#L145) |
| [§5](../proof/sections/05-decoupled.tex) | 次数評価と Lie 括弧の閉性 | [`family_wle_one`](../MitterLean/Constant/WithLast.lean#L114), [`eta_wle_two`](../MitterLean/Constant/WithLast.lean#L136), [`allAffine_of_omega_tail_zero`](../MitterLean/Constant/Visible.lean#L225) |
| [§6](../proof/sections/06-dilation.tex) | 階乗で正規化したべき、漸化式、矛盾の導出 | [`Leads.lie`](../MitterLean/Dilation/DividedPowers.lean#L115), [`even_drops`](../MitterLean/Dilation/DividedPowers.lean#L189), [`exclude_pure_tail_slope`](../MitterLean/Dilation/Exclusion.lean#L72) |
| [§7](../proof/sections/07-correction.tex) | 補正微分作用素の構成と標準化 | [`corrected_tail_mem`](../MitterLean/Correction/Normalize.lean#L67), [`normalize_correction`](../MitterLean/Correction/Normalize.lean#L142), [`corrected_degree`](../MitterLean/Correction/Normalize.lean#L253) |
| [§7](../proof/sections/07-correction.tex) | 三重交換子と最終方向の運動量 | [`corrected_jacobi_identity`](../MitterLean/Correction/Jacobi.lean#L110), [`divisible_symbol_zero`](../MitterLean/Correction/OrderNilpotence.lean#L103), [`jacobi_vanishing`](../MitterLean/Correction/Jacobi.lean#L192) |
| [§8](../proof/sections/08-weight.tex) | 適合条件と四次斉次部 | [`corrected_hessian_compatibility`](../MitterLean/Correction/Residual.lean#L90), [`phi_zero_visible_slopes_zero`](../MitterLean/Correction/Compatibility.lean#L285), [`phi_zero_quartic`](../MitterLean/Correction/Quartic.lean#L42) |
| [§8](../proof/sections/08-weight.tex) | ドリフトの変換と固有ベクトルに沿った増大 | [`phi_zero_gauge`](../MitterLean/Weighted/Representative.lean#L31), [`gamma_matrix_iterates`](../MitterLean/Weighted/Eigenvector.lean#L181), [`visible_slope_zero`](../MitterLean/Weighted/Exclusion.lean#L29) |
| [§9](../proof/sections/09-conclusion.tex) | 場合分けの完結と滑らかな場合の主定理 | [`noCanonicalSystem`](../MitterLean/Main.lean#L66), [`strongMitterOperator`](../MitterLean/Main.lean#L85), [`strongMitterCorankOne`](../MitterLean/StrongMitter.lean#L47) |
| [§9.1](../proof/sections/09-conclusion.tex) | 分離する滑らかな例の次元と線形階数 | [`dimension`](../examples/Separated.lean#L203), [`linear_iff`](../examples/Separated.lean#L211), [`rank`](../examples/Separated.lean#L231), [`sine`](../examples/Separated.lean#L269) |

## 付録 A と Lean

形式化では二次部の台を選ぶ**前に**付録の帰着を行います。勾配によるドリフトの変換はポテンシャル $\eta$ を保ちます。さらに $\eta=P(x')+g_0(y)$ と分離する場合は、乗算元を変えずに $g_0$ を除けます。得られた多項式ポテンシャル $\theta$ は、新しいドリフトから計算した式と一致する必要がありません。第 9.1 節に具体例があります。

| 節 | 議論 | Lean の宣言 |
| --- | --- | --- |
| [A](../proof/sections/10-reduction.tex) | 直交変換による整列と命題 A.1 | [`exists_aligned`](../MitterLean/Smooth/Rotation.lean#L169), [`polynomial_data`](../MitterLean/Smooth/Reduction.lean#L57) |
| [A.1](../proof/sections/10-reduction.tex) | 共通の指数と座標との交換子 | [`generated_order_bound`](../MitterLean/Smooth/Estimation.lean#L70), [`field_top`](../MitterLean/Smooth/Symbols.lean#L75), [`field_mixed`](../MitterLean/Smooth/Symbols.lean#L85) |
| [A.1](../proof/sections/10-reduction.tex) | 純偏微分と多項式性 | [`isPolynomial_of_pure_partials`](../MitterLean/Smooth/Polynomiality.lean#L114), [`smooth_multiplier_polynomial`](../MitterLean/Smooth/Estimation.lean#L84), [`smooth_field_polynomial`](../MitterLean/Smooth/Estimation.lean#L92) |
| [A.2](../proof/sections/10-reduction.tex) | 曲率を保つ多項式ドリフト | [`exists_polynomial_representative`](../MitterLean/Smooth/Curvature.lean#L105), [`polynomial_drift_reduction`](../MitterLean/Smooth/Gauge.lean#L63) |
| [A.2](../proof/sections/10-reduction.tex) | スカラー項とポテンシャルの可視方向の偏微分 | [`field_scalarPart`](../MitterLean/Smooth/FirstOrder.lean#L112), [`polynomial_visible_eta`](../MitterLean/Smooth/FirstOrder.lean#L143) |
| [A.3](../proof/sections/10-reduction.tex) | 非零の最終係数から $ay+b$ への帰着 | [`VerticalAction`](../MitterLean/Smooth/VerticalAction.lean#L36), [`exists_pure_coefficient`](../MitterLean/Smooth/VerticalAction.lean#L107), [`pure_coefficient_affine`](../MitterLean/Smooth/VerticalGrowth.lean#L101) |
| [A.3](../proof/sections/10-reduction.tex) | 次の係数と直線上の方程式 | [`eventual_tail_equation`](../MitterLean/Smooth/SecondCoefficient.lean#L75), [`coupled_potential`](../MitterLean/Smooth/Coupled.lean#L110) |
| [A.4](../proof/sections/10-reduction.tex) | 混合偏微分と変数の分離 | [`horizontal_field_lie_L`](../MitterLean/Smooth/Horizontal.lean#L65), [`uncoupled_mixed`](../MitterLean/Smooth/Horizontal.lean#L102), [`split_potential`](../MitterLean/Smooth/Decoupled.lean#L30) |
| [A.4](../proof/sections/10-reduction.tex) | 可換な項の置き換え | [`independent_replacement`](../MitterLean/Smooth/Splitting.lean#L95), [`decoupled_potential`](../MitterLean/Smooth/Decoupled.lean#L111) |
| [A.5](../proof/sections/10-reduction.tex) | 部分積分と試験関数の平行移動 | [`test_bound`](../MitterLean/Energy/TestFunction.lean#L62), [`driftEnergy_bound`](../MitterLean/Energy/TestFunction.lean#L115), [`drop_vertical_bound`](../MitterLean/Smooth/Reduction.lean#L28) |
| [A.5](../proof/sections/10-reduction.tex) | アフィン変換、再尺度化、次数 | [`BallBound.substitution`](../MitterLean/Energy/Bound.lean#L53), [`limit_nonneg`](../MitterLean/Energy/Rescaling.lean#L78), [`degree_constraint`](../MitterLean/Energy/Degree.lean#L75) |
| [A.5](../proof/sections/10-reduction.tex) | 忠実な作用と線形階数 | [`ρ_injective`](../MitterLean/Smooth/WeylAction.lean#L385), [`OperatorSystem.map_algebra`](../MitterLean/SmoothPolynomial.lean#L36), [`OperatorSystem.smoothRank_eq`](../MitterLean/SmoothPolynomial.lean#L80) |

多項式データに対しては、名前空間 `MitterLean.CorankOnePolynomial` に [`strongMitterPolynomial`](../MitterLean/Main.lean#L94) と [`affineSmoothMultiplier`](../MitterLean/SmoothPolynomial.lean#L153) もあります。後者の乗算元は任意の滑らかな関数です。

## 場合分けの読み方

$k=|S\cap\{1,\dots,n-1\}|$、$b=\mathbf 1_{n\in S}$ とおきます。Lean の添字は 0 から始まるので、最終添字の値は $n-1$ であり、$i<k$ は最初の $k$ 個の可視座標を選びます。Lean で二次階数に使う行列は Hessian の半分で、階数は同じです。

1. $b=1$ なら、台に関する縮約の消滅から曲率が定数になります。[最終座標を含む定数曲率の場合](../MitterLean/Constant/WithLast.lean)に帰着します。
2. $b=0$ かつ $k=n-1$ なら、台は可視座標全体です。このときも Wong 行列は定数になります。
3. それ以外では $1\le k\le n-2$ です。残りの $m=n-1-k$ 個の可視座標 $u$ に対応する最終列の一次部を $Gu+dy$ と書きます。[重み付きの議論](../MitterLean/Weighted/Exclusion.lean)から $G=0$ が従います。次に[拡大縮小](../MitterLean/Dilation/Exclusion.lean)によって $d\ne0$ を排除します。したがって曲率は定数です。
4. 台が可視座標に含まれる二つの場合は、いずれも [`visibleSupportExclusion`](../MitterLean/Constant/Visible.lean#L775) で証明が完結します。$m=1$ に別の議論は要りません。$n=2$ では第 3 項に該当する場合がありません。

## 証明方法が異なる箇所

- **第 2 節**　本文は微分階数の上限と直線上の Taylor 展開を使います。Lean では、$E$ に属さない最終座標も含め、各座標との交換子を反復します。ドリフトを変換する前に乗算元と一階係数が多項式になります。
- **第 5 節**　どちらの証明も部分積分を用います。Lean ではドリフトの変換や分離項の除去を経ても球上の評価を保ちます。[作用素モデル](../MitterLean/System.lean)ではこの評価またはもとのポテンシャルの定義式を使えます。後者では多項式の平方和からも次数評価を導けます。定数の Wong 行列で最終列が非零のとき、Lean は[微分階数の増大](../MitterLean/Constant/CoupledGrowth.lean)、本文は第 7–8 節の補正微分作用素を使います。
- **第 7 節**　本文は導分の恒等式を相空間の各点で評価してから多項式の次数を比較します。Lean は多項式環が整域であることと、[導分の最後の非零反復](../MitterLean/Correction/DerivationOrder.lean)を使います。Jacobi 恒等式の Lean 証明の `Q` と `K` は、それぞれ本文の $W$ と $Q$ に対応します。
- **第 8 節**　勾配を使ってドリフトを変換する際、スカラー関数 $\eta$ は固定します。Lean では [多項式のゲージ変換](../MitterLean/Operators/PolynomialGauge.lean)を Weyl 代数に作用させます。[重み付きの計算](../MitterLean/Weighted/Hamiltonian.lean)では、低い重みの項も上限を証明するまで保持しています。

形式化は微分作用素から出発します。確率微分方程式の解の存在やフィルタの構成は主張に含めていません。
