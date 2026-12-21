(*! Kalyx | Design registry (pure Gallina) !*)
From Coq Require Import Strings.String Lists.List.
From Kalyx Require Import KalyxCalyxAst KalyxCore.
From Kalyx Require Import designs.counter designs.alu designs.subdemo
  designs.anddemo designs.ordemo designs.xordemo designs.nesteddemo
  designs.tworeg designs.toggle designs.invert designs.fromkoika
  designs.seqdemo designs.assigndemo designs.dsladd designs.dslseq
  designs.dslif designs.shiftdemo designs.dsllt designs.dslcat designs.dslneq designs.dslsext designs.dslscmp designs.dslpack designs.dslshl designs.dsllsr designs.dslslice designs.dslasr designs.dslmul designs.dslgt designs.dslle designs.dslge designs.dslzext.

Definition kalyx_registry : list (string * calyx_component) :=
  cons ("counter", kalyx_compile counter) (cons ("alu", kalyx_compile alu) (cons ("subdemo", kalyx_compile subdemo) (cons ("anddemo", kalyx_compile anddemo) (cons ("ordemo", kalyx_compile ordemo) (cons ("xordemo", kalyx_compile xordemo) (cons ("nesteddemo", kalyx_compile nesteddemo) (cons ("tworeg", kalyx_compile tworeg) (cons ("toggle", kalyx_compile toggle) (cons ("invert", kalyx_compile invert) (cons ("fromkoika", kalyx_compile fromkoika) (cons ("seqdemo", kalyx_compile seqdemo) (cons ("assigndemo", kalyx_compile assigndemo) (cons ("dsladd", kalyx_compile dsladd) (cons ("dslseq", kalyx_compile dslseq) (cons ("dslif", kalyx_compile dslif) (cons ("shiftdemo", kalyx_compile shiftdemo) (cons ("dsllt", kalyx_compile dsllt) (cons ("dslcat", kalyx_compile dslcat) (cons ("dslneq", kalyx_compile dslneq) (cons ("dslsext", kalyx_compile dslsext) (cons ("dslscmp", kalyx_compile dslscmp) (cons ("dslpack", kalyx_compile dslpack) (cons ("dslshl", kalyx_compile dslshl) (cons ("dsllsr", kalyx_compile dsllsr) (cons ("dslslice_sel", kalyx_compile dslslice_sel_body) (cons ("dslslice_islice", kalyx_compile dslslice_islice_body) (cons ("dslasr", kalyx_compile dslasr) (cons ("dslmul", kalyx_compile dslmul) (cons ("dslgt", kalyx_compile dslgt) (cons ("dslle", kalyx_compile dslle) (cons ("dslge", kalyx_compile dslge) (cons ("dslzext", kalyx_compile dslzext) (nil))))))))))))))))))))))))))))))))).
