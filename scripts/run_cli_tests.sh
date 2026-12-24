#!/usr/bin/env bash
# CLI behavior tests for the Kalyx binary (kalyx_main.exe).
# Exercises --list, --design (golden equality), error paths, and the run.sh
# usage contract. Requires a prior ./run.sh build.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BIN="$ROOT/_build/default/src/ocaml/bin/kalyx_main.exe"
GOLDEN="$ROOT/tests/golden/calyx"

[ -x "$BIN" ] || { echo "run_cli_tests.sh: not built; run ./run.sh build first" >&2; exit 1; }

EXPECTED_LIST="inputdemo counter alu subdemo anddemo ordemo xordemo nesteddemo tworeg toggle invert fromkoika seqdemo assigndemo dsladd dslseq dslif shiftdemo dsllt dslcat dslneq dslsext dslscmp dslpack dslshl dsllsr dslslice_sel dslslice_islice dslasr dslmul dslgt dslle dslge dslzext"

failures=0
note_ok()   { echo "  ok: $1"; }
note_fail() { echo "  FAIL: $1" >&2; failures=$((failures + 1)); }

errfile="$(mktemp)"
trap 'rm -f "$errfile"' EXIT

# 1. --list prints exactly the registered designs, in registry order.
if [ "$("$BIN" --list)" = "$(printf '%s' "$EXPECTED_LIST" | tr ' ' '\n')" ]; then
  note_ok "--list prints the 34 registered designs in registry order"
else
  note_fail "--list output mismatch (got '$("$BIN" --list)')"
fi

# 2. --design <name> renders each design exactly to its golden file.
for name in $EXPECTED_LIST; do
  out="$("$BIN" --design "$name")"
  if diff <(printf '%s\n' "$out") "$GOLDEN/$name.futil" >/dev/null; then
    note_ok "--design $name matches golden"
  else
    note_fail "--design $name differs from golden"
    diff <(printf '%s\n' "$out") "$GOLDEN/$name.futil" >&2 || true
  fi
done

# 3. Unknown design: exit 1, message on stderr, nothing on stdout.
if "$BIN" --design no_such_design >/dev/null 2>"$errfile"; then
  note_fail "--design no_such_design unexpectedly succeeded"
else
  rc=$?
  if [ "$rc" -eq 1 ] && grep -q "design not found: no_such_design" "$errfile"; then
    note_ok "--design no_such_design exits 1 with a message"
  else
    note_fail "--design no_such_design exit code/message (rc=$rc)"
  fi
fi

# 4. No --design argument: exit 2 with usage on stderr.
if "$BIN" >/dev/null 2>"$errfile"; then
  note_fail "no arguments unexpectedly succeeded"
else
  rc=$?
  if [ "$rc" -eq 2 ] && grep -q "usage" "$errfile"; then
    note_ok "no arguments exits 2 with usage"
  else
    note_fail "no arguments exit code/message (rc=$rc)"
  fi
fi

# 5. Unknown flag: exit 2 with usage on stderr.
if "$BIN" --bogus >/dev/null 2>"$errfile"; then
  note_fail "--bogus unexpectedly succeeded"
else
  rc=$?
  if [ "$rc" -eq 2 ] && grep -q "usage" "$errfile"; then
    note_ok "--bogus exits 2 with usage"
  else
    note_fail "--bogus exit code/message (rc=$rc)"
  fi
fi

# 6. run.sh contract: no command -> usage + exit 2; unknown command -> exit 2.
if "$ROOT/run.sh" >/dev/null 2>&1; then
  note_fail "run.sh with no command unexpectedly succeeded"
else
  rc=$?
  [ "$rc" -eq 2 ] && note_ok "run.sh with no command exits 2" \
                  || note_fail "run.sh with no command exit code (rc=$rc)"
fi
if "$ROOT/run.sh" no-such-command >/dev/null 2>&1; then
  note_fail "run.sh no-such-command unexpectedly succeeded"
else
  rc=$?
  [ "$rc" -eq 2 ] && note_ok "run.sh unknown command exits 2" \
                  || note_fail "run.sh unknown command exit code (rc=$rc)"
fi

if [ "$failures" -eq 0 ]; then
  echo "All CLI tests passed."
else
  echo "$failures CLI test(s) FAILED" >&2
  exit 1
fi
