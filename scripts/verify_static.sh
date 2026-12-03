#!/usr/bin/env bash
# Static verification: every check that can be performed without the Coq/OCaml
# toolchain. Complements ./run.sh verify (which requires the full toolchain).
#
# Checks:
#   1. shell lint (bash -n)
#   2. Coq closure: no admit/Admitted/Abort/Axiom/Parameter in the theory
#   3. one semantic lemma per registered design (SemanticProof.v vs Registry.v)
#   4. golden + ISIR artifacts exist for every registered design
#   5. check_coq.sh covers exactly the dune theory modules
#   6. run.sh usage() lists every implemented command
#   7. README command table matches the run.sh command surface
#   8. .gitignore patterns behave as intended (validated with real git)
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
fail=0
ok()  { echo "  ok: $1"; }
bad() { echo "  FAIL: $1" >&2; fail=$((fail + 1)); }

# 1. shell lint -------------------------------------------------------------
for f in "$ROOT/install.sh" "$ROOT/run.sh" "$ROOT"/scripts/*.sh; do
  bash -n "$f" || bad "bash -n failed: $f"
done
ok "shell lint (bash -n on all project scripts)"

# 2. Coq closure ------------------------------------------------------------
violations="$(grep -nE '\badmit\b|Admitted\.|\bAbort\b|^[[:space:]]*(Axiom|Parameter)[[:space:]]' \
  "$ROOT"/src/coq/*.v "$ROOT"/src/coq/designs/*.v "$ROOT"/wip_semantic_correctness.v \
  | grep -v 'no Admitted' || true)"
if [ -z "$violations" ]; then
  ok "Coq closure: no admit/Admitted/Abort/Axiom/Parameter anywhere"
else
  bad "Coq closure violations found:"
  printf '%s\n' "$violations" >&2
fi

# 3. semantic lemmas vs registry --------------------------------------------
regs="$(grep -oE '"[a-z]+"' "$ROOT/src/coq/Registry.v" | tr -d '"' | sort)"
if [ "$(printf '%s\n' "$regs" | wc -l | tr -d ' ')" -eq 16 ]; then
  ok "registry declares 16 designs"
else
  bad "registry design count != 16"
fi
for d in $regs; do
  grep -q "Lemma ${d}_semantic" "$ROOT/src/coq/SemanticProof.v" \
    || bad "SemanticProof.v has no lemma ${d}_semantic"
done
ok "SemanticProof.v proves one equivalence lemma per registered design"

# 4. golden + ISIR artifacts -------------------------------------------------
for d in $regs; do
  [ -f "$ROOT/tests/golden/calyx/$d.futil" ] || bad "missing golden file: $d.futil"
  [ -f "$ROOT/tests/isir/$d.isir" ]           || bad "missing ISIR spec: $d.isir"
done
ok "every registered design has a golden file and an ISIR spec"

# 5. check_coq.sh covers the dune theory -------------------------------------
dune_mods="$(sed -n '/(modules/,/))/p' "$ROOT/src/coq/dune" \
  | sed 's/^[[:space:]]*//' | grep -E '^[A-Za-z]' | grep -v '^(' \
  | tr -d ')' | sed 's/designs\./designs\//' | sort)"
check_mods="$(sed -n '/^MODULES=(/,/)$/p' "$ROOT/scripts/check_coq.sh" \
  | grep -oE '[A-Za-z][A-Za-z0-9/]*' | grep -v '^MODULES$' | sort)"
if [ "$dune_mods" = "$check_mods" ]; then
  ok "check_coq.sh covers exactly the dune theory modules"
else
  bad "check_coq.sh module list differs from the dune theory"
  echo "  dune:      $(printf '%s' "$dune_mods" | tr '\n' ' ')" >&2
  echo "  check_coq: $(printf '%s' "$check_mods" | tr '\n' ' ')" >&2
fi

# 6. run.sh usage() vs implemented commands -----------------------------------
case_cmds="$(grep -oE '^  [a-z-]+\)' "$ROOT/run.sh" | tr -d ' )')"
for cmd in $case_cmds; do
  sed -n '/^Commands:/,/^Flags:/p' "$ROOT/run.sh" | grep -qE "^  $cmd([[:space:]]|\[)" \
    || bad "run.sh usage() missing command: $cmd"
done
ok "run.sh usage() documents every implemented command"

# 7. README table vs run.sh ----------------------------------------------------
readme_cmds="$(grep -oE '`\./run\.sh [a-z-]+' "$ROOT/README.md" | sed 's/`\.\/run\.sh //' | sort -u | grep -v '^-h$')"
case_sorted="$(printf '%s\n' $case_cmds | sort -u)"
if [ "$readme_cmds" = "$case_sorted" ]; then
  ok "README command table matches the run.sh command surface"
else
  bad "README table and run.sh commands differ"
  echo "  README:  $(printf '%s' "$readme_cmds" | tr '\n' ' ')" >&2
  echo "  run.sh:  $(printf '%s' "$case_sorted" | tr '\n' ' ')" >&2
fi

# 8. check_coq.sh gates every Consistency / per-design / WellFormed main lemma
theorems="$(sed -n '/^THEOREMS=(/,/^)$/p' "$ROOT/scripts/check_coq.sh" \
  | grep -oE '"[A-Za-z]+\.[A-Za-z0-9_]+"' | tr -d '"' | sort)"
for lemma in $(grep -E '^Lemma ' "$ROOT/src/coq/Consistency.v" | sed 's/^Lemma \([A-Za-z0-9_]*\).*/\1/'); do
  printf '%s\n' "$theorems" | grep -qx "Consistency.$lemma" \
    || bad "check_coq.sh does not gate Consistency.$lemma"
done
for lemma in $(grep -E '^Lemma .*_semantic' "$ROOT/src/coq/SemanticProof.v" | sed 's/^Lemma \([A-Za-z0-9_]*\).*/\1/'); do
  printf '%s\n' "$theorems" | grep -qx "SemanticProof.$lemma" \
    || bad "check_coq.sh does not gate SemanticProof.$lemma"
done
for lemma in lower_action_groups_done lower_action_control_declared; do
  printf '%s\n' "$theorems" | grep -qx "KalyxWellFormed.$lemma" \
    || bad "check_coq.sh does not gate KalyxWellFormed.$lemma"
done
ok "check_coq.sh gates every Consistency + per-design + WellFormed main lemma"

# 9. .gitignore behavior (validated with real git) -----------------------------
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
(cd "$tmp" && git init -q . && cp "$ROOT/.gitignore" . \
  && touch wip_semantic_correctness.v wip_semantic_correctness.vo \
           wip_semantic_correctness.vok wip_semantic_correctness.vos \
           wip_semantic_correctness.glob .wip_semantic_correctness.aux \
           .lia.cache .nia.cache README.md)
git -C "$tmp" check-ignore -q wip_semantic_correctness.v && bad "gitignore wrongly ignores the .v source"
for f in wip_semantic_correctness.vo wip_semantic_correctness.vok \
         wip_semantic_correctness.vos wip_semantic_correctness.glob \
         .wip_semantic_correctness.aux .lia.cache .nia.cache; do
  git -C "$tmp" check-ignore -q "$f" || bad "gitignore does not ignore: $f"
done
git -C "$tmp" check-ignore -q README.md && bad "gitignore wrongly ignores README.md"
ok ".gitignore ignores the generated Coq artifacts but keeps the sources"

if [ "$fail" -eq 0 ]; then
  echo "All static verification checks passed."
else
  echo "$fail static verification check(s) FAILED" >&2
  exit 1
fi
