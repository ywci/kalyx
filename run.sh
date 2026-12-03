#!/usr/bin/env bash

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BIN="$ROOT/_build/default/src/ocaml/bin/kalyx_main.exe"

usage() {
  cat <<'USAGE'
Usage: ./run.sh <command> [args]

Commands:
  build           dune build (Coq theory + custom extraction + OCaml)
  test [-v]       run the full test suite (lint + unit + golden + completeness + CLI + config + install + run.sh)
  check-coq       verify Coq proofs are closed (coqchk + Print Assumptions)
  examples [name] run every registered design (or a single <name>) through the binary
  verify-isir     verify ISIR proof obligations with InterScope
  verify-calyx    validate Calyx output (calyx -p well-formed -p papercut -b none)
  verify          full verification (static + test + check-coq + verify-isir + verify-calyx)
  clean           remove all dynamically generated files/folders (incl. third_party/)
  release [ver]   build a release tarball (dist/)

Flags:
  -h, --help      show this help

install.sh is the only installation entry point.
USAGE
}

opam_env() {
  if command -v opam >/dev/null 2>&1; then
    eval "$(opam env --switch=kalyx 2>/dev/null)" || true
  fi
}

cmd_build() {
  opam_env
  command -v dune >/dev/null 2>&1 || { echo "run.sh: dune not found; run ./install.sh" >&2; exit 1; }
  (cd "$ROOT" && dune build)
  echo "build OK: $BIN"
}

cmd_examples() {
  [ -x "$BIN" ] || { echo "run.sh: not built; run ./run.sh build first" >&2; exit 1; }
  if [ $# -eq 0 ]; then
    for name in $("$BIN" --list); do "$BIN" --design "$name"; done
  else
    "$BIN" --design "$1"
  fi
}

cmd_verify_isir() {
  local is_dir="$ROOT/third_party/interscope"
  local py="$is_dir/.venv/bin/python"
  [ -x "$py" ] || { echo "run.sh: interscope not installed; run ./install.sh" >&2; exit 1; }
  opam_env
  export PATH="$HOME/.local/bin:$ROOT/third_party/koika/bin:$PATH"
  command -v coqc >/dev/null 2>&1 || { echo "run.sh: coqc not found; run ./install.sh" >&2; exit 1; }
  command -v sby  >/dev/null 2>&1 || { echo "run.sh: sby not found; run ./install.sh" >&2; exit 1; }
  if [ -x "$BIN" ]; then
    for name in $("$BIN" --list); do
      [ -f "$ROOT/tests/isir/$name.isir" ] \
        || { echo "run.sh: missing ISIR spec: $name.isir" >&2; exit 1; }
    done
  else
    echo "run.sh: warning: binary not built; skipping ISIR spec completeness check" >&2
  fi
  local f
  for f in "$ROOT"/tests/isir/*.isir; do
    [ -e "$f" ] || continue
    (cd "$is_dir" && PYTHONPATH=src "$py" -m isir.cli.verify "$f")
  done
}

cmd_verify_calyx() {
  export PATH="$HOME/.cargo/bin:$PATH"
  command -v calyx >/dev/null 2>&1 || { echo "run.sh: calyx not found; run ./install.sh" >&2; exit 1; }
  local f
  for f in "$ROOT"/tests/golden/calyx/*.futil; do
    [ -e "$f" ] || continue
    calyx "$f" -p well-formed -p papercut -b none
    calyx "$f" -b verilog -o /dev/null
    echo "calyx OK: $(basename "$f")"
  done
}

cmd_verify() {
  "$ROOT/scripts/verify_static.sh"
  "$ROOT/scripts/run_tests.sh"
  "$ROOT/scripts/check_coq.sh"
  cmd_verify_isir
  cmd_verify_calyx
}

clean() {
  echo "Cleaning dynamically generated files and folders..."
  if command -v dune >/dev/null 2>&1; then
    (cd "$ROOT" && dune clean >/dev/null 2>&1) || true
  fi
  rm -rf "$ROOT/_build" "$ROOT/third_party" "$ROOT/.venv" "$ROOT/dist"
  rm -f  "$ROOT/.env" "$ROOT"/*.tar.gz
  rm -f "$ROOT"/wip_semantic_correctness.vo \
        "$ROOT"/wip_semantic_correctness.vok \
        "$ROOT"/wip_semantic_correctness.vos \
        "$ROOT"/wip_semantic_correctness.glob \
        "$ROOT"/.wip_semantic_correctness.aux \
        "$ROOT"/.lia.cache "$ROOT"/.nia.cache
  find "$ROOT" -name '__pycache__' -type d -exec rm -rf {} + 2>/dev/null || true
  echo "Done. Repository is back to a pristine state (third_party/ and build artifacts removed)."
}

cmd_release() {
  local ver="${1:-$(date +%Y%m%d)}"
  mkdir -p "$ROOT/dist"
  tar czf "$ROOT/dist/kalyx-$ver.tar.gz" \
    -C "$ROOT" \
    --exclude='_build' --exclude='third_party' --exclude='dist' --exclude='.git' --exclude='.env' \
    --exclude='wip_semantic_correctness.vo' --exclude='wip_semantic_correctness.vok' \
    --exclude='wip_semantic_correctness.vos' --exclude='wip_semantic_correctness.glob' \
    --exclude='.wip_semantic_correctness.aux' --exclude='.lia.cache' --exclude='.nia.cache' \
    .
  echo "release: $ROOT/dist/kalyx-$ver.tar.gz"
}

if [[ $# -eq 0 ]]; then
  usage
  exit 2
fi
cmd="$1"
shift

case "$cmd" in
  -h|--help) usage ;;
  clean) clean ;;
  build) cmd_build ;;
  test) exec "$ROOT/scripts/run_tests.sh" "$@" ;;
  check-coq) exec "$ROOT/scripts/check_coq.sh" ;;
  examples) cmd_examples "$@" ;;
  verify-isir) cmd_verify_isir ;;
  verify-calyx) cmd_verify_calyx ;;
  verify) cmd_verify ;;
  release) cmd_release "$@" ;;
  *) echo "run.sh: unknown command '$cmd'" >&2; usage >&2; exit 2 ;;
esac
