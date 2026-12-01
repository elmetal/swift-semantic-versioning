# swift-semantic-versioning

Semantic Versioning 2.0.0 の Swift 実装。振る舞いは `Formal/` の Lean 4 で定義していて、`Sources/` はその定義を 1 対 1 に写している。構成と検証の範囲は `README.ja.md` にある。

## ドキュメント

ドキュメントコメント(`///`)と `Documentation.docc` の記事は、@STYLEGUIDE.md に従って書く。

## 確認

```bash
swift test
swift format lint --strict --recursive Sources Tests Package.swift
Scripts/build-docs.sh .build/docs && swift Scripts/lint-docs.swift .build/docs
```

ドキュメントを変えたら、出力したページの文章を読んで確かめる。ソースを読むだけで済ませない。
