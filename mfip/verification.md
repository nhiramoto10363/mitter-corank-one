# 配布候補の検証記録

検証日　2027年1月1日

論文・形式証明の基準コミット　`28f116551647900aac2c3c900f9f7056c33aff01`

上記は検証時の元リポジトリのコミットである。この配布用リポジトリには、同じ論文・形式証明にポスターと会場向け資料を加え、独立した履歴で収録した。[オフライン索引](proof-index.html)に内蔵した ZIP は元の基準版を収録する。

Linux上で基準コミットを新しい作業領域に展開し、Mathlibを含む依存パッケージのローカルキャッシュを利用し、全9件のGitリビジョンがマニフェストと一致することを確認した。プロジェクト本体のビルド済みファイルは引き継いでいない。オンラインでの初回取得は今回の試験に含まない。

|検査|確認結果|
|---|---|
|Lean 4.36.0 で lake build|成功|
|checks/Statement.lean、examples/Separated.lean|成功|
|checks/Axioms.lean|10宣言で許可した3公理の範囲内|
|mfip/PrintAxioms.lean|[主定理の型と3宣言の公理](axioms.txt)を記録|
|Python・SymPyによる記号計算|17テスト通過|
|日英の組版と整合性|55ラベル・参考文献7件が一致|
|各言語の共通原稿・単独TeX・収録PDF|言語ごとにバイト単位で一致|

[環境と手順](../README.ja.md)に従って make verify、make check-pdfs を実行。検証結果を比較する場合はリポジトリ直下で次を実行する。

~~~sh
make lean
lake env lean mfip/PrintAxioms.lean > build-axioms.txt
diff -u mfip/axioms.txt build-axioms.txt
~~~

[チェックサム一覧](SHA256SUMS)はリポジトリ直下から sha256sum -c mfip/SHA256SUMS で確認できる。
