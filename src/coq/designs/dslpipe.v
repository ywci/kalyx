(*! Kalyx | designs/dslpipe: unit tests for the std_mult_pipe pipeline-shift !*)
From Coq Require Import Strings.String Lists.List NArith.
From Kalyx Require Import KalyxCalyxAst KalyxSource KalyxSemantics.
Open Scope string_scope.

(* find_pipe_in detects a .left/.right group (a std_mult_pipe @go group). *)
Lemma find_pipe_in_pair : forall l r,
  find_pipe_in (cons (calyx_Conn (String.append "m" ".left") l) (cons (calyx_Conn (String.append "m" ".right") r) nil))
    = Some ("m", l, r).
Proof. intros. cbn [find_pipe_in find_conn strip_left]. reflexivity. Qed.

(* find_pipe_in is None for a reg.in / reg.write_en group (no .left/.right). *)
Lemma find_pipe_in_reg : forall rhs,
  find_pipe_in (cons (calyx_Conn (String.append "r" ".in") rhs) (cons (calyx_Conn (String.append "r" ".write_en") (calyx_Const 1 1)) nil)) = None.
Proof. intros. cbn [find_pipe_in]. reflexivity. Qed.

(* pipe_shift advances the three internal stages in one cycle. *)
Lemma pipe_shift_stages : forall prod pipe,
  pipe_shift "m" prod pipe (String.append "m" "._internal_0") = prod /\
  pipe_shift "m" prod pipe (String.append "m" "._internal_1") = pipe (String.append "m" "._internal_0") /\
  pipe_shift "m" prod pipe (String.append "m" "._internal_2") = pipe (String.append "m" "._internal_1").
Proof.
  intros. split; [apply pipe_shift_internal_0 | split; [apply pipe_shift_internal_1 | apply pipe_shift_internal_2]].
Qed.

(* After three cycles the oldest product reaches ._internal_2 (the out source). *)
Lemma pipe_run_delay : forall p0 p1 p2 pipe,
  pipe_run "m" (cons p0 (cons p1 (cons p2 nil))) pipe (String.append "m" "._internal_2") = p2.
Proof. intros. apply pipe_run_internal_2. Qed.

(* pipe_step advances the ._internal_0 of each in-flight primitive. *)
Lemma pipe_step_advance : forall base prod rest pipe,
  pipe_step (cons (base, prod) rest) pipe (String.append base "._internal_0") = prod.
Proof. intros. apply pipe_step_cons_internal_0. Qed.

(* The empty pipeline advance is the identity. *)
Lemma pipe_step_nil_test : forall pipe, pipe_step nil pipe = pipe.
Proof. apply pipe_step_nil. Qed.
