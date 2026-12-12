#!/bin/sh
# Build the four anonymous documents with XeLaTeX. Never run Lean here.
set -eu
cd "$(dirname "$0")"
export TZ=UTC
: "${SOURCE_DATE_EPOCH:=1797033600}"
export SOURCE_DATE_EPOCH
case "$*" in
  '') set -- -outdir=.aux ;;
  --portable) set -- -norc -xelatex -outdir=.aux ;;
  *) printf '%s\n' 'Usage: ./build.sh [--portable]' >&2; exit 2 ;;
esac
mkdir -p .aux output/pdf
for name in paper-zh paper-en significance-zh significance-en
do
    latexmk "$@" -interaction=nonstopmode -halt-on-error -file-line-error "$name.tex"
    log=.aux/$name.log
    test -s "$log"
    test -s ".aux/$name.pdf"
    if grep -E '^!|^Overfull|Missing character:|undefined references|Reference .+ undefined|Citation .+ undefined|multiply defined|Rerun to get cross-references right' "$log"
    then
        printf '%s\n' "Review $log before copying the PDFs." >&2
        exit 1
    fi
done
for name in paper-zh paper-en significance-zh significance-en
do
    cp ".aux/$name.pdf" "output/pdf/$name.pdf"
    grep 'Output written on' ".aux/$name.log"
done
