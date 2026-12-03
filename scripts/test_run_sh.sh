#!/usr/bin/env bash
# Sandbox tests for run.sh's self-contained commands (clean, release).
# run.sh is copied into a temp tree populated with fake generated files, so
# the real workspace is never touched. No build/toolchain needed.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

failures=0
note_ok()   { echo "  ok: $1"; }
note_fail() { echo "  FAIL: $1" >&2; failures=$((failures + 1)); }

sandbox="$(mktemp -d)"
trap 'rm -rf "$sandbox"' EXIT
cp "$ROOT/run.sh" "$sandbox/run.sh"
cd "$sandbox"

# Fake sources that must survive clean/release.
mkdir -p src tests scripts conf
cp "$ROOT/scripts/check_coq.sh" "$sandbox/scripts/check_coq.sh"
touch README.md wip_semantic_correctness.v conf/kalyx.toml

seed_generated() {
  mkdir -p _build/default/src/ocaml/bin third_party/koika .venv dist \
           __pycache__ src/__pycache__
  touch _build/default/src/ocaml/bin/kalyx_main.exe third_party/koika/x \
        .venv/y dist/z .env old.tar.gz __pycache__/c src/__pycache__/c \
        wip_semantic_correctness.vo wip_semantic_correctness.vok \
        wip_semantic_correctness.vos wip_semantic_correctness.glob \
        .wip_semantic_correctness.aux .lia.cache .nia.cache
}

seed_generated
./run.sh clean >/dev/null
left="$(ls -A | sort | tr '\n' ' ')"
want="README.md conf run.sh scripts src tests wip_semantic_correctness.v"
if [ "$left" = "$want " ]; then
  note_ok "clean removes generated files and keeps the sources"
else
  note_fail "clean leftovers: '$left'"
fi
if [ -d src/__pycache__ ]; then
  note_fail "clean left src/__pycache__"
else
  note_ok "clean sweeps nested __pycache__"
fi

seed_generated
./run.sh release 20000101 >/dev/null
tarball="dist/kalyx-20000101.tar.gz"
[ -f "$tarball" ] || note_fail "release did not create $tarball"
if tar tzf "$tarball" | grep -qE 'wip_semantic_correctness\.vo|\.lia\.cache|_build/|third_party/'; then
  note_fail "release tarball contains generated artifacts"
else
  note_ok "release tarball excludes generated artifacts"
fi
if tar tzf "$tarball" | grep -q './wip_semantic_correctness.v'; then
  note_ok "release tarball includes the tracked .v source"
else
  note_fail "release tarball missing the .v source"
fi

# --- guard paths: every command fails clearly when its tool is missing -------
# (A sanitized PATH/HOME makes these deterministic on machines where the
#  toolchain IS installed: no dune/coqchk/calyx and no ~/.cargo, ~/.local.)
guard_env() { env PATH="/usr/bin:/bin" HOME="$sandbox/fakehome" "$@"; }
mkdir -p "$sandbox/fakehome"

if err="$(guard_env ./run.sh build 2>&1 >/dev/null)"; then
  note_fail "build without dune unexpectedly succeeded"
else
  rc=$?
  if [ "$rc" -eq 1 ] && printf '%s' "$err" | grep -q 'dune not found'; then
    note_ok "build without dune exits 1 with a clear message"
  else
    note_fail "build without dune rc/message (rc=$rc)"
  fi
fi
if err="$(./run.sh examples 2>&1 >/dev/null)"; then
  note_fail "examples without binary unexpectedly succeeded"
else
  rc=$?
  if [ "$rc" -eq 1 ] && printf '%s' "$err" | grep -q 'not built'; then
    note_ok "examples without binary exits 1 with a clear message"
  else
    note_fail "examples without binary rc/message (rc=$rc)"
  fi
fi
if err="$(guard_env ./run.sh check-coq 2>&1 >/dev/null)"; then
  note_fail "check-coq without coqchk unexpectedly succeeded"
else
  rc=$?
  if [ "$rc" -eq 1 ] && printf '%s' "$err" | grep -q 'coqchk not found'; then
    note_ok "check-coq without coqchk exits 1 with a clear message"
  else
    note_fail "check-coq without coqchk rc/message (rc=$rc)"
  fi
fi
if err="$(./run.sh verify-isir 2>&1 >/dev/null)"; then
  note_fail "verify-isir without interscope unexpectedly succeeded"
else
  rc=$?
  if [ "$rc" -eq 1 ] && printf '%s' "$err" | grep -q 'interscope not installed'; then
    note_ok "verify-isir without interscope exits 1 with a clear message"
  else
    note_fail "verify-isir without interscope rc/message (rc=$rc)"
  fi
fi
if err="$(guard_env ./run.sh verify-calyx 2>&1 >/dev/null)"; then
  note_fail "verify-calyx without calyx unexpectedly succeeded"
else
  rc=$?
  if [ "$rc" -eq 1 ] && printf '%s' "$err" | grep -q 'calyx not found'; then
    note_ok "verify-calyx without calyx exits 1 with a clear message"
  else
    note_fail "verify-calyx without calyx rc/message (rc=$rc)"
  fi
fi
if out="$(./run.sh -h 2>/dev/null)"; then
  if printf '%s' "$out" | grep -q "Usage: ./run.sh"; then
    note_ok "-h exits 0 with usage"
  else
    note_fail "-h output missing usage"
  fi
else
  note_fail "-h did not exit 0"
fi

if [ "$failures" -eq 0 ]; then
  echo "All run.sh sandbox tests passed."
else
  echo "$failures run.sh sandbox test(s) FAILED" >&2
  exit 1
fi
