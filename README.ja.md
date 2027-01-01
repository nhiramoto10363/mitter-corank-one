# 線形余階数 1 の強形 Mitter 予想

**MfIP 2027** ・ [ポスター PDF](mfip/poster.pdf) ・ [発表概要と再現手順](mfip/README.md) ・ [Lean の検証記録](mfip/verification.md)

[English](README.md) · [日本語版 PDF](pdf/mitter-corank-one-ja.pdf) · [English manuscript](pdf/mitter-corank-one-en.pdf) · [証明と Lean の対応表](docs/proof-map.ja.md)

平元 尚貴のポスター発表「[複数のAIエージェントによる数学研究の自動化の試み](mfip/README.md)」に対応する資料です。日英の論文、Lean による形式証明、記号計算と形式証明の検査コードを収録しています。

[論文草稿](proof/notes.tex)と [Lean 4 の主定理](MitterLean/StrongMitter.lean)は、ともに拡散共分散が単位行列で、**ドリフトと観測関数が $\mathbb R^n$ 全体で滑らかな場合**を扱います。二つの証明は異なる帰着を経て同じ結論を得ます。付録 A では Lean で用いた帰着を説明します。

## 定理 1

$n\ge 2$ とします。ドリフトを $f$、有限個の実成分をもつ観測関数を $h=(h_j)$ とします。$C^\infty(\mathbb R^n)$ 上で $u$ による乗算を $M_u$ と書き、次のようにおきます。

$$
D_i=\partial_i-M_{f_i},\qquad
\eta=\operatorname{div}f+|f|^2+|h|^2,\qquad
L=\tfrac12\left(\sum_i D_i^2-M_\eta\right).
$$

$L$ と各 $M_{h_j}$ が交換子 $[P,Q]=PQ-QP$ で生成する実 Lie 代数を $E$ とします。線形階数 $r$ は $M_{a\cdot x}\in E$ を満たすベクトル $a\in\mathbb R^n$ の空間の次元です。

**$E$ が有限次元で $r=n-1$ ならば、$M_u\in E$ を満たす滑らかな関数 $u$ はすべてアフィンです。** 特に各 $h_j$ はアフィンです。さらに、全乗算元の空間の次元は $n$ です。

形式化は微分作用素の定義から始まります。確率過程の存在やフィルタの構成は対象外です。

## 証明の読み方

| 入口 | 注目する箇所 |
| --- | --- |
| [主定理](MitterLean/StrongMitter.lean) | `MitterLean.strongMitterCorankOne` と、観測関数に関する系 `MitterLean.affineSmoothObservations` です。 |
| [滑らかな系の定義](MitterLean/Smooth/Estimation.lean) | `smoothEta`、`smoothEstimationAlgebra`、`smoothLinearSpace` です。[定理の検査](checks/Statement.lean)では生成作用素と階数を定義から書き下して主定理を適用します。 |
| [乗算元の空間](MitterLean/MultiplierSpace.lean) | `smoothMultiplierSpace_eq` で定数と一次式に分解し、`smoothMultiplierDimension` で次元を計算します。 |
| [付録 A](proof/sections/10-reduction.tex) | すべての滑らかな乗算元を保ったまま[多項式係数の作用素に帰着](MitterLean/Smooth/Reduction.lean)します。[試験関数の平行移動](MitterLean/Energy/TestFunction.lean)により大域的評価を得ます。 |
| [多項式版の証明](MitterLean/Main.lean) | `strongMitterOperator` で二次部の台が空でないすべての場合を排除します。多項式の入力から直接ポテンシャルを計算する場合が `strongMitterPolynomial` です。 |
| [滑らかな関数への作用](MitterLean/SmoothPolynomial.lean) | Weyl 代数の忠実な作用を使い、有限次元性、線形階数、乗算元の所属を両表現の間で移します。 |
| [第 9.1 節の例](examples/Separated.lean) | 最終座標に任意の滑らかなドリフトをもつ系で、次元と線形階数を直接計算した後に主定理を適用します。 |
| [証明と Lean の対応表](docs/proof-map.ja.md) | 節ごとの対応、四つの場合分け、二つの証明が異なる箇所を説明します。 |

## 検証手順

[ツールチェーン](lean-toolchain)は Lean 4.36.0 を指定し、[Lake のマニフェスト](lake-manifest.json)で mathlib とその依存先を固定しています。elan と GNU Make が使える環境で、リポジトリのルートから実行します。

~~~sh
lake exe cache get
make lean
~~~

最初のコマンドでビルド済みの mathlib を取得します。次のコマンドでライブラリをビルドし、定理の適用と公理依存を検査します。[Axioms.lean](checks/Axioms.lean) は対象 10 件のいずれかが `propext`、`Classical.choice`、`Quot.sound` 以外の公理に依存すると失敗します。

[記号計算による検査](checks)には Python 3.10 以降と [SymPy](requirements.txt) を使います。PDF の生成には latexmk、LuaLaTeX、LuaTeX-ja、needspace、原ノ味フォントなどの日本語フォントが必要です。

~~~sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
make verify
~~~

| コマンド | 内容 |
| --- | --- |
| `make lean` | Lean のビルド、定理の適用、公理依存の検査を行います。 |
| `make check` | 本文と付録の具体例を記号計算で検査します。 |
| `make notes` | `build/en.pdf` と `build/ja.pdf` を生成します。 |
| `make standalone` | 日英それぞれに独立した編集用 TeX ファイルを生成します。 |
| `make check-standalone` | 単独版を組版し、共通ソースから得た各 PDF とバイト単位で比較します。 |
| `make audit` | 組版ログ、日英の番号、ローカルリンク、Lean のインポート関係を調べます。 |
| `make verify` | `lean`、`check`、`audit`、`check-standalone` をまとめて実行します。 |
| `make replay` | モジュールごとに別プロセスを起動し、Lean のカーネルで宣言を再検査します。 |
| `make fresh` | 依存ライブラリを含む全宣言を空のカーネル環境で再検査します。 |
| `make release-pdfs` | ビルド結果で [pdf](pdf) 内の日英の PDF を更新します。 |
| `make check-pdfs` | 同じ TeX 環境で、ビルド結果と配布用 PDF のバイト単位の一致を調べます。 |
| `make proof-links` | Lean 宣言の移動後に日英の[対応表](docs/proof-map.ja.md)の行番号を更新します。 |

カーネルによる二つの再検査は任意です。検証に用いた Linux 環境と固定ツールチェーンでは、`lake env leanchecker MitterLean` をデフォルトの一括モードで実行すると終了コード 139 になりました。各モジュールを別プロセスで検査する `make replay` と、空のカーネルから依存先を含めて再検査する `make fresh` は、どちらも正常終了しました。

記号計算は個々の式を具体例で検査します。一般の場合の証明は Lean に収録しています。

## 日英原稿の編集

[英語版](proof/en.tex)と[日本語版](proof/ja.tex)の入口で言語を指定しています。[proof/sections](proof/sections) の各節で `\bi{English}{日本語}` の対を編集し、数式とラベルは可能な限り日英で共有します。[参考文献](proof/references.tex)も共通です。編集後に `make verify`、続いて `make release-pdfs` を実行します。

共著者に一方の言語だけを渡すときは `make standalone` を実行します。[書き出し処理](tools/export_tex.py)が `build/standalone/en.tex` と `build/standalone/ja.tex` を作ります。各ファイルは単体で LuaLaTeX に渡せます。ビルド時に再生成するため、直接編集する場合は別の場所にコピーしてください。
