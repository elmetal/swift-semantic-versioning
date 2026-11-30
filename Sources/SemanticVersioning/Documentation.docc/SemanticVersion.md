# ``SemanticVersioning/SemanticVersion``

## Topics

### バージョンを作る

- ``init(_:)``
- ``init(utf8:)``
- ``init(major:minor:patch:)``

### 文字列に戻す

- ``description``

### 構成要素を読む

- ``major``
- ``minor``
- ``patch``
- ``prereleaseIdentifiers``
- ``buildMetadataIdentifiers``
- ``isPrerelease``

### 優先順位を比べる

- ``<(_:_:)``
- ``==(_:_:)``
- ``isIdentical(to:)``
- ``hash(into:)``

### 繰り上げる

- ``nextPatch``
- ``nextMinor``
- ``nextMajor``
