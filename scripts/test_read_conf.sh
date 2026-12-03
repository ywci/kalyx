#!/usr/bin/env bash
# Configuration tests: scripts/read_conf must faithfully expose every value of
# conf/kalyx.toml as KALYX_* shell variables, and the settings must be
# consistent with the rest of the repository (dune theory name, key presence).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CONF="$ROOT/conf/kalyx.toml"

failures=0
check_eq() {
  # check_eq <name> <actual> <expected>
  if [ "$2" = "$3" ]; then
    echo "  ok: $1"
  else
    echo "  FAIL: $1 (expected '$3', got '$2')" >&2
    failures=$((failures + 1))
  fi
}

command -v python3 >/dev/null 2>&1 || { echo "test_read_conf.sh: python3 required" >&2; exit 1; }
[ -f "$CONF" ] || { echo "test_read_conf.sh: missing $CONF" >&2; exit 1; }

eval "$("$ROOT/scripts/read_conf")"

# Every value in conf/kalyx.toml is a single source of truth; pin each one.
check_eq "KALYX_TOOLCHAIN_COQ"              "${KALYX_TOOLCHAIN_COQ:-}"              "8.18.0"
check_eq "KALYX_TOOLCHAIN_OCAML"            "${KALYX_TOOLCHAIN_OCAML:-}"            "4.14.2"
check_eq "KALYX_TOOLCHAIN_DUNE"             "${KALYX_TOOLCHAIN_DUNE:-}"             "3.19.0"
check_eq "KALYX_TOOLCHAIN_OPAM"             "${KALYX_TOOLCHAIN_OPAM:-}"             ">= 2.0"
check_eq "KALYX_MIRROR_GITHUB_PREFIX"       "${KALYX_MIRROR_GITHUB_PREFIX:-}"       "https://gh-proxy.com/"
check_eq "KALYX_MIRROR_PYPI_INDEX"          "${KALYX_MIRROR_PYPI_INDEX:-}"          "https://pypi.tuna.tsinghua.edu.cn/simple"
check_eq "KALYX_PYTHON_UV_VERSION"          "${KALYX_PYTHON_UV_VERSION:-}"          "3.12"
check_eq "KALYX_THIRD_PARTY_KOIKA_REPO"     "${KALYX_THIRD_PARTY_KOIKA_REPO:-}"     "https://github.com/mit-plv/koika"
check_eq "KALYX_THIRD_PARTY_CALYX_REPO"     "${KALYX_THIRD_PARTY_CALYX_REPO:-}"     "https://github.com/calyxir/calyx"
check_eq "KALYX_THIRD_PARTY_INTERSCOPE_REPO" "${KALYX_THIRD_PARTY_INTERSCOPE_REPO:-}" "https://github.com/ywci/interscope"
check_eq "KALYX_LOGIC_PREFIX"               "${KALYX_LOGIC_PREFIX:-}"               "Kalyx"

# The logical prefix must match the dune theory name (both must agree).
if grep -q '(name Kalyx)' "$ROOT/src/coq/dune"; then
  echo "  ok: KALYX_LOGIC_PREFIX matches the dune theory name"
else
  echo "  FAIL: KALYX_LOGIC_PREFIX does not match the dune theory name" >&2
  failures=$((failures + 1))
fi

# Every key install.sh/run.sh consume must exist in the conf file (an unset
# key would silently break a pin).
check_eq "conf has koika_commit key"       "$(grep -c '^koika_commit' "$CONF" || true)"       "1"
check_eq "conf has calyx_version key"      "$(grep -c '^calyx_version' "$CONF" || true)"      "1"
check_eq "conf has interscope_commit key"  "$(grep -c '^interscope_commit' "$CONF" || true)"  "1"

# read_conf error path and the KALYX_CONF override (for testability).
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT
printf 'this line has no equals sign\n' > "$tmp"
if KALYX_CONF="$tmp" "$ROOT/scripts/read_conf" >/dev/null 2>&1; then
  echo "  FAIL: read_conf accepted a malformed conf" >&2
  failures=$((failures + 1))
else
  echo "  ok: read_conf rejects a malformed conf"
fi
printf '[section]\nkey = "value"\n' > "$tmp"
if KALYX_CONF="$tmp" "$ROOT/scripts/read_conf" | grep -q "KALYX_SECTION_KEY='value'"; then
  echo "  ok: KALYX_CONF override is honoured"
else
  echo "  FAIL: KALYX_CONF override not honoured" >&2
  failures=$((failures + 1))
fi

if [ "$failures" -eq 0 ]; then
  echo "All configuration tests passed."
else
  echo "$failures configuration test(s) FAILED" >&2
  exit 1
fi
