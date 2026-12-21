From Kalyx Require Import KalyxCore KalyxCalyxAst KalyxSemantics Registry.
From Kalyx Require Import designs.counter designs.alu designs.subdemo
  designs.anddemo designs.ordemo designs.xordemo designs.nesteddemo
  designs.tworeg designs.toggle designs.invert designs.fromkoika
  designs.seqdemo designs.assigndemo designs.dsladd designs.dslseq
  designs.dslif designs.dslcat designs.dslneq designs.dslsext designs.dslscmp designs.dslpack designs.dslshl designs.dsllsr designs.dslslice designs.dslasr designs.dslmul designs.dslgt designs.dslle designs.dslge designs.dslzext.
From Coq Require Import Lists.List PeanoNat.
From Coq Require Extraction.
From Coq.extraction Require Import ExtrOcamlBasic ExtrOcamlNativeString ExtrOcamlNatInt.
Extraction Language OCaml.

(* Coq's `Nat.modulo` (via `Nat.divmod`) extracts to an O(dividend) recursion,
   which stack-overflows for 32-bit wrap-around values.  Map it to native `rem`. *)
Extract Constant Nat.modulo =>
  "(fun x y -> if y = 0 then 0 else Stdlib.Int.rem x y)".

(* `Nat.pow` extracts to repeated `Nat.mul`, so `Nat.pow 2 32` recurses ~2^31
   times.  Map it to fast repeated squaring. *)
Extract Constant Nat.pow =>
  "(fun n m -> let rec go acc b = function 0 -> acc | e -> go (if e mod 2 = 1 then acc * b else acc) (b * b) (e / 2) in go 1 n m)".

(* `Nat.shiftl` extracts to a `double (shiftl a n')` chain whose `Nat.double`
   is `Nat.add n n` (structural recursion on the value), so a 32-bit operand
   overflows the OCaml stack.  Map it to OCaml's native logical shift (the
   result is always taken modulo `2^width` with width <= 32, and 2^32 | 2^63,
   so the 63-bit wrap is harmless). *)
Extract Constant Nat.shiftl => "(fun a n -> a lsl n)".

(* `Nat.shiftr` extracts to a recursive `div2` chain, so a large shift amount
   (e.g. `r >> r` at r = 2^32-1) overflows the OCaml stack.  Map it to OCaml's
   native logical shift (all operands are < 2^32, so the results match). *)
Extract Constant Nat.shiftr =>
  "(fun a n -> if n >= 63 then 0 else Stdlib.Int.shift_right_logical a n)".

(* `Nat.land/lor/lxor` extract to `bitwise` over the *value*, so a 32-bit
   operand recurses ~2^32 times.  Map them to OCaml's native bitwise ops. *)
Extract Constant Nat.land => "(land)".
Extract Constant Nat.lor => "(lor)".
Extract Constant Nat.lxor => "(lxor)".

(* The raw designs, so the OCaml unit test can run the behavioral cross-check
   `semantic_check d r` (source step vs emitted-Calxy step) per design, and
   `design_next d` (one step from `k_init`, exercising the initial state). *)
Definition design_list : list k_design :=
  cons counter (cons alu (cons subdemo (cons anddemo (cons ordemo (cons xordemo (cons nesteddemo (cons tworeg (cons toggle (cons invert (cons fromkoika (cons seqdemo (cons assigndemo (cons dsladd (cons dslseq (cons dslif (cons dslcat (cons dslneq (cons dslsext (cons dslscmp (cons dslpack (cons dslshl (cons dsllsr (cons dslslice_sel_body (cons dslslice_islice_body (cons dslasr (cons dslmul (cons dslgt (cons dslle (cons dslge (cons dslzext (nil))))))))))))))))))))))))))))))).

Extraction "kalyx_exec.ml" kalyx_registry semantic_check design_list design_next.
