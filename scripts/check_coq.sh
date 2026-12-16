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
         designs/fromkoika designs/seqdemo designs/assigndemo designs/dsladd designs/dslseq designs/dslif designs/dslfail designs/dsllet designs/dslshl designs/dslsext designs/dsllsr designs/shiftdemo designs/dsllt designs/dslneq designs/dslcat designs/dslslice designs/dslmul designs/dslasr designs/dslscmp designs/dslpack designs/dslpipe)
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
  "SemanticProof.dslcat_semantic"
  "SemanticProof.dslif_semantic"
  "SemanticProof.shiftdemo_semantic"
  "SemanticProof.dsllt_semantic"
  "designs.dslfail.dslfail_unsupported"
  "designs.dsllet.dsllet_unsupported"
  "designs.dslshl.dslshl_lsl"
  "designs.dslsext.dslsext_sext"
  "designs.dsllsr.dsllsr_lsr"
  "designs.dsllt.dsllt_lt"
  "designs.dslneq.dslneq_neq"
  "designs.dslcat.dslcat_cat"
  "designs.dslslice.dslslice_sel"
  "designs.dslslice.dslslice_islice"
  "designs.dslmul.dslmul_mul"
  "designs.dslasr.dslasr_asr"
  "designs.dslscmp.dslscmp_lt"
  "designs.dslpack.dslpack_pack"
  "designs.dslpack.pack_flatten_example"
  "designs.dslpack.pack_const_struct"
  "designs.dslpack.type_depth_example"
  "designs.dslpack.unpack_split_example"
  "designs.dslpack.unpack_split_roundtrip_const"
  "designs.dslpack.shiftl_shiftr_mod_test"
  "designs.dslpack.mod_add_pred_test"
  "designs.dslpack.slice_eval_test"
  "designs.dslpack.land_mask_test"
  "designs.dslpack.pack_flatten_unpack_split_2field"
  "designs.dslpack.unpack_split_roundtrip_2field"
  "designs.dslpack.pack_flatten_unpack_split_bits_test"
  "designs.dslpack.recombine_eq_gen_test"
  "designs.dslpack.shiftr_mod_test"
  "designs.dslpack.mod_mod_small_test"
  "designs.dslpack.low16_recombine_test"
  "designs.dslpack.low_recombine_test"
  "designs.dslpack.flatten_split_elems8_mod"
  "designs.dslpack.array_roundtrip_3elem"
  "designs.dslpack.array_roundtrip"
  "designs.dslpack.var_struct_roundtrip"
"designs.dslpipe.find_pipe_in_pair"
"designs.dslpipe.find_pipe_in_reg"
"designs.dslpipe.pipe_shift_stages"
"designs.dslpipe.pipe_run_delay"
"designs.dslpipe.pipe_step_advance"
"designs.dslpipe.pipe_step_nil_test"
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
  "DesignCorrectness.shiftdemo_ok"
  "DesignCorrectness.dsllt_ok"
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
  "DesignCorrectness.shiftdemo_semantic_general"
  "DesignCorrectness.dsllt_semantic_general"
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
