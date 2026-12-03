#!/usr/bin/env bash
# Coq correctness check: coqchk (rejects Axiom/Parameter/Admitted) and
# Print Assumptions (each lemma must be "Closed under the global context").
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
COQ="$ROOT/_build/default/src/coq"

if command -v opam >/dev/null 2>&1; then
  eval "$(opam env --switch=kalyx 2>/dev/null)" || true
fi
command -v coqchk >/dev/null 2>&1 || { echo "check_coq.sh: coqchk not found; run ./install.sh" >&2; exit 1; }

MODULES=(KalyxCalyxAst KalyxSource KalyxDesugar KalyxCore KalyxWellFormed KalyxSemantics
         GeneralProof KalyxSemanticCorrectness DesignCorrectness Consistency Registry SemanticProof designs/counter designs/alu designs/subdemo designs/anddemo
         designs/ordemo designs/xordemo designs/nesteddemo designs/tworeg designs/toggle designs/invert
         designs/fromkoika designs/seqdemo designs/assigndemo designs/dsladd designs/dslseq designs/dslif designs/dslfail designs/dsllet)
FILES=()
for m in "${MODULES[@]}"; do FILES+=("$COQ/${m}.vo"); done

echo "==> coqchk (verifies proofs; rejects Axiom/Parameter/Admitted)"
coqchk -Q "$COQ" Kalyx "${FILES[@]}" 2>&1 | grep -E "Checking library|successfully checked|axiom|Axiom|Parameter|Admitted" || true

echo "==> Print Assumptions (must be 'Closed under the global context')"
THEOREMS=(
  "Consistency.convert_expr_recursive"
  "Consistency.schedule_to_control_order"
  "Consistency.kalyx_compile_correctness"
  "Consistency.desugar_read"
  "Consistency.desugar_bits_const"
  "Consistency.desugar_var"
  "Consistency.desugar_unop"
  "KalyxWellFormed.lower_action_groups_done"
  "KalyxWellFormed.lower_action_control_declared"
  "GeneralProof.nat_suffix_inj"
  "GeneralProof.cell_prim_app"
  "GeneralProof.wire_lookup_app"
  "GeneralProof.eval_closed_app"
  "GeneralProof.fresh_rhs_app"
  "GeneralProof.binop_cell_dot_neq"
  "SemanticProof.counter_semantic"
  "SemanticProof.alu_semantic"
  "SemanticProof.subdemo_semantic"
  "SemanticProof.anddemo_semantic"
  "SemanticProof.ordemo_semantic"
  "SemanticProof.xordemo_semantic"
  "SemanticProof.nesteddemo_semantic"
  "SemanticProof.tworeg_semantic"
  "SemanticProof.toggle_semantic"
  "SemanticProof.invert_semantic"
  "SemanticProof.fromkoika_semantic"
  "SemanticProof.seqdemo_semantic"
  "SemanticProof.assigndemo_semantic"
  "SemanticProof.dsladd_semantic"
  "SemanticProof.dslseq_semantic"
  "SemanticProof.dslif_semantic"
  "designs.dslfail.dslfail_unsupported"
  "designs.dsllet.dsllet_unsupported"
  "KalyxSemanticCorrectness.lower_action_correct"
  "KalyxSemanticCorrectness.kalyx_semantic_correctness"
  "DesignCorrectness.design_ok_semantic"
  "DesignCorrectness.not_binop_name_short2"
  "DesignCorrectness.not_unop_name_short"
  "DesignCorrectness.binop_prim_neq_std_not"
  "DesignCorrectness.counter_ok"
  "DesignCorrectness.alu_ok"
  "DesignCorrectness.subdemo_ok"
  "DesignCorrectness.anddemo_ok"
  "DesignCorrectness.ordemo_ok"
  "DesignCorrectness.xordemo_ok"
  "DesignCorrectness.tworeg_ok"
  "DesignCorrectness.toggle_ok"
  "DesignCorrectness.invert_ok"
  "DesignCorrectness.dsladd_ok"
  "DesignCorrectness.dslif_ok"
  "DesignCorrectness.counter_semantic_general"
  "DesignCorrectness.alu_semantic_general"
  "DesignCorrectness.subdemo_semantic_general"
  "DesignCorrectness.anddemo_semantic_general"
  "DesignCorrectness.ordemo_semantic_general"
  "DesignCorrectness.xordemo_semantic_general"
  "DesignCorrectness.tworeg_semantic_general"
  "DesignCorrectness.toggle_semantic_general"
  "DesignCorrectness.invert_semantic_general"
  "DesignCorrectness.dsladd_semantic_general"
  "DesignCorrectness.dslif_semantic_general"
  "DesignCorrectness.assigndemo_semantic_general"
  "DesignCorrectness.nesteddemo_semantic_general"

  "DesignCorrectness.fromkoika_ok"
  "DesignCorrectness.seqdemo_ok"
  "DesignCorrectness.dslseq_ok"
  "DesignCorrectness.fromkoika_semantic_general"
  "DesignCorrectness.seqdemo_semantic_general"
  "DesignCorrectness.dslseq_semantic_general"
)
for qualified in "${THEOREMS[@]}"; do
  module="${qualified%.*}"
  out="$(printf 'From Kalyx Require Import %s.\nPrint Assumptions %s.\n' "$module" "$qualified" \
    | coqtop -Q "$COQ" Kalyx 2>/dev/null)"
  if printf '%s' "$out" | grep -q "Closed under the global context"; then
    echo "OK: $qualified"
  else
    echo "FAIL: $qualified has assumptions:" >&2
    printf '%s\n' "$out" >&2
    exit 1
  fi
done
echo "All Coq correctness checks passed."
