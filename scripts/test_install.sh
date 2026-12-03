#!/usr/bin/env bash
# Contract tests for install.sh: syntax, usage surface, and exit codes.
# These do NOT run the installer itself (no network/toolchain needed).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
INSTALL="$ROOT/install.sh"

failures=0
note_ok()   { echo "  ok: $1"; }
note_fail() { echo "  FAIL: $1" >&2; failures=$((failures + 1)); }

[ -x "$INSTALL" ] || { echo "test_install.sh: missing $INSTALL" >&2; exit 1; }

# 1. Syntax.
if bash -n "$INSTALL"; then
  note_ok "install.sh passes bash -n"
else
  note_fail "install.sh fails bash -n"
fi

# 2. --help: exit 0, usage on stdout.
if out="$("$INSTALL" --help 2>/dev/null)"; then
  if printf '%s' "$out" | grep -q "Usage: ./install.sh"; then
    note_ok "--help exits 0 with usage"
  else
    note_fail "--help output missing usage"
  fi
else
  note_fail "--help did not exit 0"
fi

# 3. Unknown flag: exit 2, usage on stderr.
errfile="$(mktemp)"
trap 'rm -f "$errfile"' EXIT
if "$INSTALL" --bogus >/dev/null 2>"$errfile"; then
  note_fail "--bogus unexpectedly succeeded"
else
  rc=$?
  if [ "$rc" -eq 2 ] && grep -q "Usage: ./install.sh" "$errfile"; then
    note_ok "--bogus exits 2 with usage"
  else
    note_fail "--bogus exit code/message (rc=$rc)"
  fi
fi

# 4. The configuration reader install.sh depends on parses the real conf.
if "$ROOT/scripts/read_conf" >/dev/null; then
  note_ok "scripts/read_conf parses conf/kalyx.toml"
else
  note_fail "scripts/read_conf failed"
fi

if [ "$failures" -eq 0 ]; then
  echo "All install.sh contract tests passed."
else
  echo "$failures install.sh contract test(s) FAILED" >&2
  exit 1
fi
