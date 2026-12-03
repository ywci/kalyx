#!/usr/bin/env bash
# Test entry point invoked by ./run.sh test.
#
# Layers:
#   0. shell lint — bash -n on every project script
#   1. unit tests (dune test) — structural + behavioral cross-check
#   2. golden diffs — emitted .futil vs tests/golden/calyx
#   3. completeness — every registered design has a golden file and an ISIR
#      spec, and there are no stray golden/ISIR files
#   4. CLI behavior — scripts/run_cli_tests.sh
#   5. configuration — scripts/test_read_conf.sh
#   6. install.sh contract — scripts/test_install.sh
#   7. run.sh sandbox — scripts/test_run_sh.sh (clean/release)
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
GOLDEN="$ROOT/tests/golden/calyx"
ISIR="$ROOT/tests/isir"
BIN="$ROOT/_build/default/src/ocaml/bin/kalyx_main.exe"

[ -x "$BIN" ] || { echo "run_tests.sh: not built; run ./run.sh build first" >&2; exit 1; }

VERBOSE=0
for arg in "$@"; do
  case "$arg" in
    -v|--verbose) VERBOSE=1 ;;
    *) echo "run_tests.sh: unknown argument: $arg" >&2; exit 2 ;;
  esac
done
[ "$VERBOSE" -eq 1 ] && set -x

# 0. Shell lint: every project script must parse. (scripts/read_conf is
#    Python and is exercised by layers 5 and 6 instead.)
for f in "$ROOT/install.sh" "$ROOT/run.sh" "$ROOT"/scripts/*.sh; do
  bash -n "$f" || { echo "run_tests.sh: bash -n failed: $f" >&2; exit 1; }
done
echo "lint OK: all shell scripts pass bash -n"

# 1. Unit tests (dune test) exercise the OCaml translation/emitter.
if command -v opam >/dev/null 2>&1; then
  eval "$(opam env --switch=kalyx 2>/dev/null)" || true
fi
(cd "$ROOT" && dune test)

# 2. Golden diffs: every registered design renders exactly its golden file.
# (The registry list is captured once: piping a live producer into `grep -q`
#  lets grep exit early and SIGPIPE the producer, which pipefail reports.)
names="$("$BIN" --list)"
total=0
for name in $names; do
  total=$((total + 1))
  out="$("$BIN" --design "$name")"
  golden="$GOLDEN/$name.futil"
  if [ ! -f "$golden" ]; then
    echo "run_tests.sh: missing golden file: $golden" >&2
    exit 1
  fi
  if ! diff <(printf '%s\n' "$out") "$golden" >/dev/null; then
    echo "run_tests.sh: golden mismatch for '$name':" >&2
    diff <(printf '%s\n' "$out") "$golden" >&2 || true
    exit 1
  fi
  echo "OK: $name"
done

# 3. Completeness: registered designs ⇔ golden files ⇔ ISIR specs.
for name in $names; do
  if [ ! -f "$GOLDEN/$name.futil" ]; then
    echo "run_tests.sh: missing golden file: $name.futil" >&2
    exit 1
  fi
  if [ ! -f "$ISIR/$name.isir" ]; then
    echo "run_tests.sh: missing ISIR spec: $name.isir" >&2
    exit 1
  fi
done
for f in "$GOLDEN"/*.futil; do
  base="$(basename "$f" .futil)"
  if ! printf '%s\n' "$names" | grep -qx "$base"; then
    echo "run_tests.sh: stray golden file without a registered design: $(basename "$f")" >&2
    exit 1
  fi
done
for f in "$ISIR"/*.isir; do
  base="$(basename "$f" .isir)"
  if ! printf '%s\n' "$names" | grep -qx "$base"; then
    echo "run_tests.sh: stray ISIR spec without a registered design: $(basename "$f")" >&2
    exit 1
  fi
done
echo "completeness OK: $total designs each have a golden file and an ISIR spec"

# 4. CLI behavior tests.
"$ROOT/scripts/run_cli_tests.sh"

# 5. Configuration tests.
"$ROOT/scripts/test_read_conf.sh"

# 6. install.sh contract tests.
"$ROOT/scripts/test_install.sh"

# 7. run.sh sandbox tests (clean/release).
"$ROOT/scripts/test_run_sh.sh"

echo "All tests passed: lint + unit + $total golden diffs + completeness + CLI + config + install + run.sh."
