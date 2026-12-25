#!/usr/bin/env bash
# Build paper.pdf from paper.tex in an isolated directory, check it and copy
# it to the directory given as the first argument, relative to the repository
# root (default: build). The repository tracks no PDF. CI uploads this build
# as the paper-pdf artifact.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p "${1:-build}"
out=$(cd "${1:-build}" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp paper.tex "$build"
inspect_pdf() {
  pdftotext -layout "$1" "$build/text"
  python3 -B - "$build/text" <<'PY'
from pathlib import Path
import sys
s = Path(sys.argv[1]).read_text()
for w in ("Erdős", "Theorem 1", "Band matching", "Assembly over the whole tree",
          "Authorship and AI use", "Changes in v2", "References"):
    if w not in s:
        sys.exit("Missing text: "+w)
if any(w in s for w in ("\0", "\ufffd", "??")):
    sys.exit("Invalid characters or unresolved references")
print("Checked text on", len(s.rstrip("\n\f").split("\f")), "pages.")
PY
}
cd "$build"
if command -v tectonic >/dev/null; then
  tectonic --keep-logs --keep-intermediates paper.tex
else
  for i in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex > console.log || { tail -60 console.log; exit 1; }
    cp paper.log "pass$i.log"
    if grep -E 'Missing character:|^!' "pass$i.log"; then exit 1; fi
  done
fi
if grep -E 'LaTeX Warning:|^!|Missing character:|undefined references' paper.log; then exit 1; fi
grep -E 'Overfull|Underfull' paper.log || true
inspect_pdf paper.pdf
cp paper.pdf "$out/paper.pdf"
if command -v sha256sum >/dev/null; then sha256sum "$out/paper.pdf"; else shasum -a 256 "$out/paper.pdf"; fi
echo "Document build complete: $out/paper.pdf. This does not verify the mathematics."
