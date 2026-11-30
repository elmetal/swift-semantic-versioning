#!/bin/bash
# DocC のドキュメントを、静的ホスティング用のサイトとして出力する。
#
# 使い方: Scripts/build-docs.sh <出力先> [docc convert に渡す追加の引数...]
#
# swift-docc-plugin を使うとパッケージに依存が増えるので、コンパイラにシンボルグラフを
# 出力させて、ツールチェーンの docc に直接渡す。
set -euo pipefail

output=${1:?"usage: Scripts/build-docs.sh <output-dir> [docc convert options...]"}
shift

cd "$(dirname "$0")/.."

# macOS では docc が PATH にないので xcrun で呼ぶ。
if command -v xcrun >/dev/null 2>&1; then
    docc=(xcrun docc)
else
    docc=(docc)
fi

# コンパイラの作業ディレクトリに左右されないよう、絶対パスで渡す。
symbol_graphs=$PWD/.build/symbol-graphs
mkdir -p "$symbol_graphs"
# `!=` や `>` のように標準ライブラリのプロトコルから継承しただけのメンバーは、
# 「Inherited from ...」という定型文のページになるだけなので出力しない。
swift build --target SemanticVersioning \
    -Xswiftc -emit-symbol-graph \
    -Xswiftc -emit-symbol-graph-dir -Xswiftc "$symbol_graphs" \
    -Xswiftc -symbol-graph-skip-synthesized-members

"${docc[@]}" convert Sources/SemanticVersioning/Documentation.docc \
    --additional-symbol-graph-dir "$symbol_graphs" \
    --output-path "$output" \
    --warnings-as-errors \
    --source-service github \
    --source-service-base-url https://github.com/elmetal/swift-semantic-versioning/blob/main \
    --checkout-path "$PWD" \
    "$@"

# サイトのルートを開いたら、モジュールのページへ移す。
cat > "$output/index.html" <<'HTML'
<!doctype html>
<meta charset="utf-8">
<meta http-equiv="refresh" content="0; url=documentation/semanticversioning/">
<title>SemanticVersioning</title>
<a href="documentation/semanticversioning/">SemanticVersioning</a>
HTML
