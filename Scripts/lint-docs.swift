#!/usr/bin/env swift
// DocC が出力したページに、段落の途中の改行でできた余分な半角スペースがないことを検査する。
//
// 使い方: swift Scripts/lint-docs.swift <Scripts/build-docs.sh の出力先>
//
// DocC は段落の途中の改行を半角スペースに変える。英語では単語の区切りになるが、日本語では
// 「…比べる。 数字だけの…」のように不要な空きになる。そのため、ドキュメントコメントと記事は
// 1 つの段落を 1 行に書く。
//
// ソースの改行ではなく出力の文章を調べる。コードの直前での改行のように、表示が変わらない
// 書き方を違反にしないためである。

import Foundation

/// 仮名、漢字、全角の記号のように、前後に空きを入れずに続けて書く文字かどうか。
func isFullWidth(_ scalar: Unicode.Scalar) -> Bool {
    switch scalar.value {
    case 0x3001...0x30FF,  // 和文の句読点と括弧、ひらがな、カタカナ
        0x4E00...0x9FFF,  // 漢字
        0xFF01...0xFFEF:  // 全角の英数字と記号
        return true
    default:
        return false
    }
}

/// 文章の中の余分な半角スペースを探し、それぞれの前後を抜き出して返す。
///
/// 余分と見なすのは、句読点の直後のスペースと、全角の文字に挟まれたスペースである。
func straySpaces(in text: String) -> [String] {
    let scalars = Array(text.unicodeScalars)
    var found: [String] = []
    for i in scalars.indices where scalars[i] == " " && i > 0 {
        let previous = scalars[i - 1]
        let afterPunctuation = previous == "。" || previous == "、"
        let betweenFullWidth = isFullWidth(previous) && i + 1 < scalars.count && isFullWidth(scalars[i + 1])
        if afterPunctuation || betweenFullWidth {
            let context = scalars[max(0, i - 12)..<min(scalars.count, i + 13)]
            found.append(String(String.UnicodeScalarView(context)))
        }
    }
    return found
}

/// 段落の中身を、表示される順につなげた 1 つの文章にする。
///
/// DocC は改行を、前後の文とは別の `text` 要素として出力する。要素ごとに調べると見つけられないので、つなげてから調べる。コードとリンクは、中身を調べないよう記号に置き換える。
func flatten(_ inlineContent: [Any]) -> String {
    inlineContent.map { node -> String in
        guard let dictionary = node as? [String: Any] else { return "" }
        switch dictionary["type"] as? String {
        case "text":
            return dictionary["text"] as? String ?? ""
        case "codeVoice", "reference", "image":
            return "`…`"
        default:
            return flatten(dictionary["inlineContent"] as? [Any] ?? [])
        }
    }.joined()
}

/// ページの JSON から、表示される文章を段落ごとに集める。
///
/// コード例は `inlineContent` を持たないので、対象にならない。
func collectParagraphs(_ node: Any, into paragraphs: inout [String]) {
    if let dictionary = node as? [String: Any] {
        if let inlineContent = dictionary["inlineContent"] as? [Any] {
            paragraphs.append(flatten(inlineContent))
        } else {
            for value in dictionary.values {
                collectParagraphs(value, into: &paragraphs)
            }
        }
    } else if let array = node as? [Any] {
        for value in array {
            collectParagraphs(value, into: &paragraphs)
        }
    }
}

func fail(_ message: String, code: Int32) -> Never {
    FileHandle.standardError.write(Data((message + "\n").utf8))
    exit(code)
}

guard CommandLine.arguments.count == 2 else {
    fail("usage: swift Scripts/lint-docs.swift <output-dir>", code: 2)
}

let dataDirectory = URL(fileURLWithPath: CommandLine.arguments[1]).appendingPathComponent("data")
guard let enumerator = FileManager.default.enumerator(at: dataDirectory, includingPropertiesForKeys: nil) else {
    fail("error: \(dataDirectory.path) を読めない。先に Scripts/build-docs.sh を実行する。", code: 2)
}
let pages = enumerator.compactMap { $0 as? URL }
    .filter { $0.pathExtension == "json" }
    .sorted { $0.path < $1.path }
// 出力先を間違えたときに、何も調べずに成功しないようにする。
guard !pages.isEmpty else {
    fail("error: \(dataDirectory.path) にページがない。先に Scripts/build-docs.sh を実行する。", code: 2)
}

var violations: [String] = []
for page in pages {
    guard let root = try JSONSerialization.jsonObject(with: Data(contentsOf: page)) as? [String: Any] else {
        fail("error: \(page.path) を JSON として読めない。", code: 2)
    }
    // `references` には他のページの要約の写しが入っているので、このページ自身の文章だけを調べる。
    var paragraphs = [flatten(root["abstract"] as? [Any] ?? [])]
    if let sections = root["primaryContentSections"] {
        collectParagraphs(sections, into: &paragraphs)
    }
    let name = page.deletingPathExtension().path.dropFirst(dataDirectory.path.count + 1)
    for context in paragraphs.flatMap(straySpaces(in:)) {
        violations.append("\(name): 「…\(context)…」")
    }
}

guard violations.isEmpty else {
    fail(
        violations.joined(separator: "\n") + "\n"
            + "error: \(violations.count) か所に余分な半角スペースがある。"
            + "ドキュメントコメントと記事は、段落の途中で改行せずに 1 つの段落を 1 行に書く。",
        code: 1)
}
print("\(pages.count) ページを検査した。余分な半角スペースはない。")
