#!/usr/bin/env bash

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

log_info()    { echo "[INFO]    $*"; }
log_success() { echo "[SUCCESS] $*"; }
log_warn()    { echo "[WARNING] $*" >&2; }
log_error()   { echo "[ERROR]   $*" >&2; exit 1; }

usage() {
  cat <<'USAGE'
Usage: ./install.sh [--no-external]

  --no-external   Skip third-party checkouts/builds (Kōika, Calyx, InterScope);
                  used by CI. Coq/OCaml/Dune are still installed.
  -h, --help      Show this help.

install.sh is the only installation entry point. All other workflows use ./run.sh.
USAGE
}

NO_EXTERNAL=0
case "${1:-}" in
  -h|--help) usage; exit 0 ;;
  --no-external) NO_EXTERNAL=1 ;;
  "") ;;
  *) echo "install.sh: unknown argument: $1" >&2; usage >&2; exit 2 ;;
esac

command -v python3 >/dev/null 2>&1 || log_error "python3 is required (used by scripts/read_conf)."
eval "$("$ROOT/scripts/read_conf")"

COQ_VERSION="${KALYX_TOOLCHAIN_COQ:-8.18.0}"
OCAML_VERSION="${KALYX_TOOLCHAIN_OCAML:-4.14.2}"
DUNE_VERSION="${KALYX_TOOLCHAIN_DUNE:-3.19.0}"
GITHUB_PREFIX="${KALYX_MIRROR_GITHUB_PREFIX:-}"
PYPI_INDEX="${KALYX_MIRROR_PYPI_INDEX:-}"
SYSTEM_PYTHON3="$(command -v python3)"
UV_PYTHON_VERSION="${KALYX_PYTHON_UV_VERSION:-3.12}"

KOIKA_REPO="${KALYX_THIRD_PARTY_KOIKA_REPO:-https://github.com/mit-plv/koika}"
KOIKA_COMMIT="${KALYX_THIRD_PARTY_KOIKA_COMMIT:-}"
CALYX_REPO="${KALYX_THIRD_PARTY_CALYX_REPO:-https://github.com/calyxir/calyx}"
CALYX_VERSION="${KALYX_THIRD_PARTY_CALYX_VERSION:-}"
INTERSCOPE_REPO="${KALYX_THIRD_PARTY_INTERSCOPE_REPO:-https://github.com/ywci/interscope}"
INTERSCOPE_COMMIT="${KALYX_THIRD_PARTY_INTERSCOPE_COMMIT:-}"

gh() { echo "${GITHUB_PREFIX}${1}"; }

case "$(uname -s)" in
  Darwin) PLATFORM=macos ;;
  Linux)
    if [ -f /etc/os-release ]; then
      . /etc/os-release
      case "$ID" in ubuntu|debian|linuxmint|pop) PLATFORM=ubuntu ;; *) PLATFORM=linux-other ;; esac
    else
      PLATFORM=linux-other
    fi
    ;;
  *) PLATFORM=other ;;
esac
log_info "Platform: $PLATFORM (mirror prefix: '${GITHUB_PREFIX:-<none>}')"

install_opam_script() {
  log_info "Installing opam via the official installer..."
  curl -fsSL "$(gh https://raw.githubusercontent.com/ocaml/opam/2.2.1/shell/install.sh)" \
    | sh -s -- --yes
  export PATH="$HOME/.local/bin:/usr/local/bin:$PATH"
}

ensure_opam() {
  if command -v opam >/dev/null 2>&1; then
    log_info "opam already installed: $(opam --version)"
    return 0
  fi
  log_info "Installing opam..."
  case "$PLATFORM" in
    macos)
      if command -v brew >/dev/null 2>&1; then
        brew install opam || install_opam_script
      else
        install_opam_script
      fi
      ;;
    ubuntu)
      (sudo apt-get update -qq && sudo apt-get install -y opam) || install_opam_script
      ;;
    *)
      install_opam_script
      ;;
  esac
  command -v opam >/dev/null 2>&1 || log_error "opam installation failed"
  log_success "opam installed: $(opam --version)"
}

install_koika() {
  if [ "$NO_EXTERNAL" -eq 1 ]; then
    log_info "Skipping Kōika (--no-external)."
    return 0
  fi
  local koika_dir="$ROOT/third_party/koika"
  mkdir -p "$ROOT/third_party"
  if [ ! -d "$koika_dir/.git" ]; then
    log_info "Cloning Kōika..."
    git clone --depth 1 "$(gh "$KOIKA_REPO")" "$koika_dir"
    if [ -n "$KOIKA_COMMIT" ]; then
      (cd "$koika_dir" && git fetch --depth 1 origin "$KOIKA_COMMIT" && git checkout "$KOIKA_COMMIT")
    fi
  else
    log_info "Kōika already cloned; reusing $koika_dir."
  fi
  log_info "Building + installing Kōika (Coq libraries + OCaml)..."
  for dir in examples tests; do
    if [ -f "$koika_dir/$dir/dune" ] && [ ! -f "$koika_dir/$dir/dune.inc" ]; then
      touch "$koika_dir/$dir/dune.inc"
    fi
  done
  (cd "$koika_dir" && eval "$(opam env --switch="$SWITCH" --set-switch)" \
    && dune build --root=. @install && dune install --root=.)
  mkdir -p "$koika_dir/bin"
  cat > "$koika_dir/bin/koika" <<'WRAP'
#!/bin/bash
# Kōika compiler (cuttlec) wrapper for InterScope.
KOIKA_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
eval "$(opam env --switch=kalyx 2>/dev/null)" || true
exec "$KOIKA_DIR/_build/default/ocaml/cuttlec.exe" "$@"
WRAP
  chmod +x "$koika_dir/bin/koika"
  log_success "Kōika installed into the opam switch's user-contrib."
}

install_calyx() {
  if [ "$NO_EXTERNAL" -eq 1 ]; then
    log_info "Skipping Calyx (--no-external)."
    return 0
  fi
  if command -v calyx >/dev/null 2>&1; then
    log_info "Calyx already installed."
    return 0
  fi
  log_info "Installing Calyx (validation only) via cargo..."
  command -v cargo >/dev/null 2>&1 || log_error "cargo not found; install Rust first"
  if [ -n "$CALYX_VERSION" ]; then
    cargo install calyx --version "$CALYX_VERSION" \
      || log_warn "cargo install calyx --version $CALYX_VERSION failed; verify-calyx unavailable"
  else
    cargo install calyx || log_warn "cargo install calyx failed; verify-calyx unavailable"
  fi
}

install_interscope() {
  if [ "$NO_EXTERNAL" -eq 1 ]; then
    log_info "Skipping InterScope (--no-external)."
    return 0
  fi
  local dir="$ROOT/third_party/interscope"
  mkdir -p "$ROOT/third_party"
  if [ ! -d "$dir/.git" ]; then
    log_info "Cloning InterScope..."
    git clone --depth 1 "$(gh "$INTERSCOPE_REPO")" "$dir"
    if [ -n "$INTERSCOPE_COMMIT" ]; then
      (cd "$dir" && git fetch --depth 1 origin "$INTERSCOPE_COMMIT" && git checkout "$INTERSCOPE_COMMIT")
    fi
  else
    log_info "InterScope already cloned; reusing $dir."
  fi
  case "$PLATFORM" in
    macos)
      if ! command -v python3.12 >/dev/null 2>&1; then
        command -v brew >/dev/null 2>&1 && brew install python@3.12 || true
      fi
      if command -v brew >/dev/null 2>&1; then
        export PATH="$(brew --prefix python@3.12 2>/dev/null)/bin:$PATH"
      fi
      ;;
    ubuntu)
      if ! command -v python3.12 >/dev/null 2>&1; then
        (sudo apt-get update -qq && sudo apt-get install -y python3.12) || true
      fi
      ;;
  esac
  if [ -n "$PYPI_INDEX" ]; then
    export UV_DEFAULT_INDEX="$PYPI_INDEX"
    export UV_INDEX_URL="$PYPI_INDEX"
  fi
  log_info "Running InterScope's installer (uv venv + Python dependencies)..."
  (cd "$dir" && INSTALL_EXTERNAL=false ./install.sh) \
    || log_warn "InterScope install failed; verify-isir will be unavailable."
}

install_symbiyosys() {
  if [ "$NO_EXTERNAL" -eq 1 ]; then
    log_info "Skipping SymbiYosys (--no-external)."
    return 0
  fi
  if command -v sby >/dev/null 2>&1; then
    log_info "SymbiYosys already installed."
    return 0
  fi
  log_info "Installing SymbiYosys + Yosys + Z3 (for ISIR model_checking)..."
  case "$PLATFORM" in
    macos)
      command -v brew >/dev/null 2>&1 && brew install yosys z3 || true
      ;;
    ubuntu)
      (sudo apt-get update -qq && sudo apt-get install -y yosys z3) || true
      ;;
  esac

  local sby_dir="$ROOT/third_party/symbiyosys"
  if [ ! -d "$sby_dir/.git" ]; then
    git clone --depth 1 "$(gh 'https://github.com/YosysHQ/symbiyosys')" "$sby_dir" \
      || log_error "failed to clone symbiyosys (try [mirror] github_prefix in conf/kalyx.toml)"
  fi
  (cd "$sby_dir" && make install PREFIX="$HOME/.local") \
    || log_error "sby build failed (is Yosys installed?)"
  "$SYSTEM_PYTHON3" -m pip install --user click -i "${PYPI_INDEX:-https://pypi.org/simple}" \
    || log_warn "pip install click failed; sby may not run"
  export PATH="$HOME/.local/bin:$PATH"
  if command -v sby >/dev/null 2>&1; then
    log_info "SymbiYosys installed: $(sby --version 2>&1 | head -1)"
  else
    log_warn "sby built but not on PATH; verify-isir expects $HOME/.local/bin on PATH"
  fi
}

install_tool_wrappers() {
  local bin="$HOME/.local/bin"
  mkdir -p "$bin"

  cat > "$bin/coqc" <<'WRAP'
#!/bin/bash
# Kalyx coqc wrapper: source the opam switch env, then exec the real coqc.
eval "$(opam env --switch=kalyx 2>/dev/null)" || true
exec "$(opam var bin --switch=kalyx 2>/dev/null)/coqc" "$@"
WRAP
  chmod +x "$bin/coqc"

  local cuttlec="$ROOT/third_party/koika/_build/default/ocaml/cuttlec.exe"
  if [ -x "$cuttlec" ]; then
    cat > "$bin/koika" <<WRAP
#!/bin/bash
# Kalyx Kōika compiler (cuttlec) wrapper.
eval "\$(opam env --switch=kalyx 2>/dev/null)" || true
exec "$cuttlec" "\$@"
WRAP
    chmod +x "$bin/koika"
  else
    log_warn "cuttlec not built (Kōika skipped?); not installing the koika wrapper"
  fi

  log_info "Verification tool wrappers installed into $bin."
}

for t in git make curl python3; do
  command -v "$t" >/dev/null 2>&1 || log_error "missing prerequisite: $t"
done

# 1b. C/C++ toolchain: Coq's opam package requires a C++ compiler (conf-g++,
# for the VM) and the Kōika/Calyx builds need cc. On macOS this means the
# Xcode Command Line Tools.
if cc --version >/dev/null 2>&1 && c++ --version >/dev/null 2>&1; then
  log_info "C/C++ toolchain found: $(cc --version 2>/dev/null | head -1)"
elif [ "$PLATFORM" = "macos" ]; then
  log_error "Xcode Command Line Tools not found; run 'xcode-select --install' first"
elif [ "$PLATFORM" = "ubuntu" ]; then
  log_info "Installing build-essential (gcc/g++)..."
  sudo apt-get update -qq && sudo apt-get install -y build-essential
else
  log_error "C/C++ compiler not found; install gcc/g++ first"
fi

ensure_opam

if [ ! -d "${OPAMROOT:-$HOME/.opam}" ]; then
  log_info "Initialising opam..."
  opam init --bare --disable-sandboxing -y
fi

SWITCH="kalyx"
if ! opam switch list --short 2>/dev/null | grep -qx "$SWITCH"; then
  log_info "Creating opam switch '$SWITCH' (OCaml $OCAML_VERSION)..."
  opam switch create "$SWITCH" "ocaml-base-compiler.$OCAML_VERSION" -y
fi
eval "$(opam env --switch="$SWITCH" --set-switch)"

log_info "Installing system packages required by Coq/zarith..."
case "$PLATFORM" in
  macos)
    if command -v brew >/dev/null 2>&1; then brew install pkgconf gmp || true; fi
    ;;
  ubuntu)
    sudo apt-get update -qq && sudo apt-get install -y pkg-config libgmp-dev build-essential || true
    ;;
esac

log_info "Installing Coq $COQ_VERSION and Dune..."

opam install -y --assume-depexts "coq.$COQ_VERSION" "dune=$DUNE_VERSION"

if [ "$NO_EXTERNAL" -eq 0 ]; then
  log_info "Installing Kōika OCaml dependencies..."
  opam install -y --assume-depexts "dune=$DUNE_VERSION" base core core_unix stdio parsexp ppx_jane \
    ppx_deriving ppx_compare ppx_hash ppx_sexp_conv hashcons zarith
fi

install_koika
install_calyx
install_interscope
install_symbiyosys
install_tool_wrappers

cat > "$ROOT/.env" <<ENVEOF
INTERSCOPE_DIR=$ROOT/third_party/interscope
OPAM_SWITCH=$SWITCH
ENVEOF

log_info "Building Kalyx (dune build)..."
eval "$(opam env --switch="$SWITCH" --set-switch)"
dune build

log_info "Installation summary:"
check_ok() {
  local label="$1"; shift
  if "$@" >/dev/null 2>&1; then echo "  [ok]    $label"; else echo "  [MISS]  $label"; fi
}
check_ok "dune (build/test)" command -v dune
check_ok "coqc wrapper (verify-isir)" test -x "$HOME/.local/bin/coqc"
check_ok "calyx (verify-calyx)" command -v calyx
check_ok "sby (verify-isir model checking)" command -v sby
check_ok "InterScope venv (verify-isir theorem proving)" test -x "$ROOT/third_party/interscope/.venv/bin/python"

log_success "Kalyx installation complete. Use ./run.sh for all other commands."
