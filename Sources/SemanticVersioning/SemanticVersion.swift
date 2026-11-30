/// [Semantic Versioning 2.0.0](https://semver.org/spec/v2.0.0.html) のバージョン。
///
/// 仕様の BNF で妥当な文字列からだけ作れる。数値部分に桁数の上限はない。
///
/// ```swift
/// let a = SemanticVersion("1.0.0-rc.1")!
/// let b = SemanticVersion("1.0.0")!
/// a < b  // true
/// ```
///
/// 比較と等価性は仕様 §11 の優先順位に従う。ビルドメタデータは優先順位に影響しないので、
/// `1.0.0+a` と `1.0.0+b` は ``==(_:_:)`` で等しい。ビルドメタデータまで含めて比べるには ``isIdentical(to:)`` を使う。
public struct SemanticVersion: Sendable {
    /// 不変条件: `components.isWellFormed`。
    ///
    /// 入るのは `Parser.parse` の結果か、妥当性を保つと証明済みの操作の結果だけである。
    let components: Components

    /// 妥当な構成要素からバージョンを作る。
    init(wellFormed components: Components) {
        assert(components.isWellFormed)
        self.components = components
    }

    /// 数値からバージョンを作る。
    ///
    /// プレリリースとビルドメタデータは付かない。
    ///
    /// ```swift
    /// SemanticVersion(major: 1, minor: 2, patch: 3).description  // "1.2.3"
    /// ```
    ///
    /// `UInt` に収まらない値は、文字列から作る。
    public init(major: UInt, minor: UInt, patch: UInt) {
        // Lean: `Version.toComponents`(妥当性は `Version.WF.toComponents_wf`)
        self.init(
            wellFormed: Components(
                major: Digits.decimal(major),
                minor: Digits.decimal(minor),
                patch: Digits.decimal(patch),
                preRelease: [],
                build: []))
    }

    /// UTF-8 のバイト列からバージョンを作る。
    ///
    /// 仕様の BNF で妥当でなければ `nil`。受け付ける範囲は ``init(_:)`` と同じ。
    public init?(utf8 bytes: some Sequence<UInt8>) {
        guard let components = Parser.parse(Array(bytes)[...]) else {
            return nil
        }
        self.components = components
    }
}

// MARK: - 文字列との変換

extension SemanticVersion: LosslessStringConvertible {
    /// 文字列からバージョンを作る。
    ///
    /// 仕様の BNF で妥当でなければ `nil`。文法から外れる文字列を緩く解釈することはない。
    ///
    /// ```swift
    /// SemanticVersion("1.2")       // nil: 数値は 3 つ必要
    /// SemanticVersion("v1.2.3")    // nil: 接頭辞は付けられない
    /// SemanticVersion("01.2.3")    // nil: 先頭ゼロは不可
    /// SemanticVersion("1.2.3-01")  // nil: 数値のプレリリース識別子も先頭ゼロは不可
    /// SemanticVersion("1.2.3+01")  // 妥当: ビルド識別子は先頭ゼロを許す
    /// SemanticVersion(" 1.2.3")    // nil: 前後の空白は不可
    /// ```
    public init?(_ description: String) {
        self.init(utf8: description.utf8)
    }

    /// バージョン文字列。
    ///
    /// この文字列を ``init(_:)`` に渡すと、ビルドメタデータまで同じバージョンに戻る。
    /// 文字列から作ったバージョンでは、渡した文字列と一致する。
    public var description: String {
        String(decoding: Parser.render(components), as: UTF8.self)
    }
}

// MARK: - 構成要素

extension SemanticVersion {
    /// メジャーバージョンの 10 進表記。
    ///
    /// 桁数に上限がないので文字列で返す。
    public var major: String {
        String(decoding: components.major, as: UTF8.self)
    }

    /// マイナーバージョンの 10 進表記。
    public var minor: String {
        String(decoding: components.minor, as: UTF8.self)
    }

    /// パッチバージョンの 10 進表記。
    public var patch: String {
        String(decoding: components.patch, as: UTF8.self)
    }

    /// プレリリース識別子。
    ///
    /// プレリリース版でなければ空。
    public var prereleaseIdentifiers: [String] {
        components.preRelease.map { String(decoding: $0, as: UTF8.self) }
    }

    /// ビルドメタデータの識別子。
    ///
    /// なければ空。
    public var buildMetadataIdentifiers: [String] {
        components.build.map { String(decoding: $0, as: UTF8.self) }
    }

    /// プレリリース版かどうか。
    public var isPrerelease: Bool {
        !components.preRelease.isEmpty
    }
}

// MARK: - 繰り上げ

extension SemanticVersion {
    /// パッチの繰り上げ: このバージョンより高い通常バージョンのうち、最も低いもの。
    ///
    /// 通常バージョンならパッチを 1 上げる。プレリリース版なら、対応する通常バージョンになる。
    /// 結果にプレリリースとビルドメタデータは付かない。
    ///
    /// ```swift
    /// SemanticVersion("1.2.3")!.nextPatch       // 1.2.4
    /// SemanticVersion("1.2.3-rc.1")!.nextPatch  // 1.2.3
    /// ```
    public var nextPatch: SemanticVersion {
        // Lean: `Components.WF.nextPatch_wf`
        SemanticVersion(wellFormed: Increment.nextPatch(components))
    }

    /// マイナーの繰り上げ: このバージョンより高く、パッチが 0 である通常バージョンのうち、最も低いもの。
    ///
    /// パッチが 0 のプレリリース版なら、対応する通常バージョンになる。それ以外はマイナーを 1 上げ、パッチを 0 にする。
    /// 結果にプレリリースとビルドメタデータは付かない。
    ///
    /// ```swift
    /// SemanticVersion("1.2.3")!.nextMinor       // 1.3.0
    /// SemanticVersion("1.2.3-rc.1")!.nextMinor  // 1.3.0
    /// SemanticVersion("1.2.0-rc.1")!.nextMinor  // 1.2.0
    /// ```
    public var nextMinor: SemanticVersion {
        // Lean: `Components.WF.nextMinor_wf`
        SemanticVersion(wellFormed: Increment.nextMinor(components))
    }

    /// メジャーの繰り上げ: このバージョンより高く、マイナーとパッチが 0 である通常バージョンのうち、最も低いもの。
    ///
    /// マイナーとパッチが 0 のプレリリース版なら、対応する通常バージョンになる。
    /// それ以外はメジャーを 1 上げ、マイナーとパッチを 0 にする。結果にプレリリースとビルドメタデータは付かない。
    ///
    /// ```swift
    /// SemanticVersion("1.2.3")!.nextMajor       // 2.0.0
    /// SemanticVersion("1.2.0-rc.1")!.nextMajor  // 2.0.0
    /// SemanticVersion("2.0.0-rc.1")!.nextMajor  // 2.0.0
    /// ```
    public var nextMajor: SemanticVersion {
        // Lean: `Components.WF.nextMajor_wf`
        SemanticVersion(wellFormed: Increment.nextMajor(components))
    }
}

// MARK: - 優先順位

extension SemanticVersion: Comparable {
    /// 優先順位が等しい。
    ///
    /// ビルドメタデータは無視する。``hash(into:)`` も同じ範囲をハッシュするので、ビルドメタデータだけが違うバージョンは
    /// `Set` や `Dictionary` で 1 つにまとまる。ビルドメタデータまで比べるには ``isIdentical(to:)`` を使う。
    ///
    /// ```swift
    /// let a = SemanticVersion("1.0.0+linux")!
    /// let b = SemanticVersion("1.0.0+macos")!
    ///
    /// a == b             // true
    /// Set([a, b]).count  // 1
    /// ```
    public static func == (lhs: SemanticVersion, rhs: SemanticVersion) -> Bool {
        Precedence.precedenceEqual(lhs.components, rhs.components)
    }

    /// 左辺の優先順位が右辺より低い。
    ///
    /// 仕様 §11 に従い、メジャー、マイナー、パッチの順に数値として比べる。すべて等しければ、次の規則で決まる。
    ///
    /// - プレリリース版は、対応する通常バージョンより低い。
    /// - プレリリース識別子は左から順に比べ、最初に異なる識別子で決まる。
    /// - 数字だけの識別子どうしは数値として比べ、それ以外の識別子どうしは ASCII 順で比べる。
    ///   数字だけの識別子は、そうでない識別子より低い。
    /// - 先行する識別子がすべて等しければ、識別子が多い方が高い。
    /// - ビルドメタデータは無視する。
    ///
    /// ```swift
    /// let versions = ["1.0.0", "1.0.0-rc.1", "1.0.0-alpha", "1.0.0-beta.11", "1.0.0-beta.2"]
    ///     .compactMap { SemanticVersion($0) }
    ///
    /// versions.sorted().map(\.description)
    /// // ["1.0.0-alpha", "1.0.0-beta.2", "1.0.0-beta.11", "1.0.0-rc.1", "1.0.0"]
    /// ```
    public static func < (lhs: SemanticVersion, rhs: SemanticVersion) -> Bool {
        Precedence.less(lhs.components, rhs.components)
    }
}

extension SemanticVersion {
    /// ビルドメタデータまで含めて同じバージョンかどうか。
    ///
    /// ``description`` が等しいことと同じ。
    ///
    /// ``==(_:_:)`` は優先順位の等しさで、ビルドメタデータを無視する。
    ///
    /// ```swift
    /// let a = SemanticVersion("1.0.0+a")!
    /// let b = SemanticVersion("1.0.0+b")!
    /// a == b                // true
    /// a.isIdentical(to: b)  // false
    /// ```
    public func isIdentical(to other: SemanticVersion) -> Bool {
        // Lean: 構成要素の等しさ(`Components.eq_iff_render_eq`)
        components == other.components
    }
}

extension SemanticVersion: Hashable {
    /// ビルドメタデータを除いてハッシュする。
    ///
    /// ``==(_:_:)`` で等しいバージョンが同じハッシュ値になるようにするためである。
    /// ビルドメタデータだけが違うバージョンは、`Set` や `Dictionary` で同じキーになる。
    public func hash(into hasher: inout Hasher) {
        hasher.combine(components.major)
        hasher.combine(components.minor)
        hasher.combine(components.patch)
        hasher.combine(components.preRelease)
    }
}
