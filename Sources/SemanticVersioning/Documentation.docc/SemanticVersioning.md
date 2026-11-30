# ``SemanticVersioning``

Semantic Versioning 2.0.0 のバージョン文字列を解析し、優先順位を比べ、繰り上げる。

## Overview

``SemanticVersion`` は [Semantic Versioning 2.0.0](https://semver.org/spec/v2.0.0.html) のバージョンを表す。
仕様の BNF で妥当な文字列からだけ作れるので、値があれば、それは妥当なバージョンである。

```swift
import SemanticVersioning

let rc = SemanticVersion("1.0.0-rc.1")!
let release = SemanticVersion("1.0.0")!

rc < release   // true
rc.nextPatch   // 1.0.0
SemanticVersion("1.0")  // nil
```

数値識別子は数字列のまま持つ。桁数に上限がなく、`18446744073709551616.0.0` のような値も解析、比較、繰り上げができる。

振る舞いは Lean 4 で定義し、仕様と一致することを証明している。Swift のコードはその定義を写したもので、
Lean から生成したテストベクタで一致を確かめている。
証明の範囲は[リポジトリの README](https://github.com/elmetal/swift-semantic-versioning/blob/main/README.ja.md) にある。

## Topics

### バージョン

- ``SemanticVersion``
