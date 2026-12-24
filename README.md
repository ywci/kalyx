# Kalyx

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

A formally verified compiler from **Kōika** to **Calyx**. Kōika designs (written
in the Kōika frontend DSL) are type-checked, desugared to a small source action
language, lowered to a Calyx component.

## 🏭 Pipeline

```
Kōika Frontend DSL ({{ … }})
  → tc_rules          (Koika.TypedSyntax.action)
  → KalyxDesugar.v    (desugar action → k_action)
  → KalyxSource.v     (k_expr / k_action source language)
  → KalyxCore.v       (lower k_action → calyx_component)
  → Extraction.v      (extract kalyx_registry to OCaml)
  → calyx_emitter.ml  (pretty-print → .futil)
```

## Input ports

A design may expose input ports (`k_design.k_inputs`); the emitter prints them
on the component signature, e.g. `component NAME<"toplevel"=1>(in0: 32) -> () {`.
The naming convention is *bare names are inputs*: a port is an input port iff
its name contains no dot (`is_input_port p = negb (has_dot p)`).  For such a
port `eval_port` reads `regs port` directly (an early check, before cells are
consulted), and `closed_port`/`fresh_port` hold trivially; `KInput i` in the
source expression language lowers to `calyx_Sig i`.

## 🛠️ Usage

- `./install.sh`: unique installation entry point (macOS + Ubuntu).
- `./run.sh`: unique task entry point for everything else.

| Command                 | Description                                                                       |
|-------------------------|-----------------------------------------------------------------------------------|
| `./run.sh build`        | dune build (Coq theory + extraction + OCaml)                                      |
| `./run.sh test [-v]`    | full suite: lint + unit + golden + completeness + CLI + config + install + run.sh |
| `./run.sh examples [n]` | emit Calyx for every (or one) registered design                                   |
| `./run.sh check-coq`    | coqchk + Print Assumptions (rejects Axiom/Admitted)                               |
| `./run.sh verify-isir`  | InterScope: Coq theorem-proving + model checking (34 designs)                     |
| `./run.sh verify-calyx` | calyx type-check + compile to synthesizable Verilog                               |
| `./run.sh verify`       | full verification (static + test + check-coq + verify-isir + verify-calyx)        |
| `./run.sh clean`        | remove all generated files                                                        |
| `./run.sh release`      | release tarball (`dist/`)                                                         |
| `./run.sh -h`, `--help` | show usage                                                                        |

## 🧩 Registered designs

| Designs                                   | Covers                                                            |
|-------------------------------------------|-------------------------------------------------------------------|
| `inputdemo`                              | `KInput` reading a bare-name input port (`k_inputs` = `[("ra", 32)]`) |
| `counter`, `alu`                          | `KConst`, `KRead`, `KBinop(add)`, `KWrite`                        |
| `subdemo`, `anddemo`, `ordemo`, `xordemo` | `KBinop(sub/and/or/xor)` → `std_sub`/`std_and`/`std_or`/`std_xor` |
| `nesteddemo`                              | nested binop expression — `add (add r 1) 2`                       |
| `tworeg`                                  | two registers (`ra`, `rb`), two binops in a `KSeq`                |
| `toggle`                                  | `KIf` (conditional control)                                       |
| `invert`                                  | `KUnop(not)`                                                      |
| `fromkoika`                               | real Kōika DSL: `write0` with a constant                          |
| `seqdemo`                                 | `KSeq`                                                            |
| `assigndemo`                              | `KAssign` + `KVar`                                                |
| `dsladd`                                  | real Kōika DSL: `write0` + `read0` + binop `+`                    |
| `dslseq`                                  | real Kōika DSL: sequential writes (`;`)                           |
| `dslif`                                   | real Kōika DSL: `if` with an `==` condition                       |
| `shiftdemo`                               | real Kōika DSL: `<<` (`Lsl` → `std_lsh`)                          |
| `dsllt`                                  | real Kōika DSL: `if` with `<` (unsigned `lt`)                     |
| `dslcat`                                  | real Kōika DSL: `++` (`Concat`) → `std_cat` + `std_slice` cells   |
| `dslneq`                                  | real Kōika DSL: `if` with a `!=` condition (`KBinop neq`)         |
| `dslsext`                                 | real Kōika DSL: `sext(read0(KR), 32)` → `std_signext` cell          |
| `dslscmp`                                 | real Kōika DSL: signed `<s` comparison → `std_slt` cell           |
| `dslpack`                                 | real Kōika DSL: scalar `pack`/`unpack` (identity at scalar)      |
| `dslshl`, `dsllsr`                        | real Kōika DSL: `r << r` (`lsl`) / `r >> r` (`lsr`)               |
| `dslslice_sel`, `dslslice_islice`         | real Kōika DSL: `a[b]` (`Sel`) / `a[b:+8]` (`IndexedSlice`)       |
| `dslasr`                                  | real Kōika DSL: `>>>` (`Asr`) → `std_srsh` cell                    |
| `dslmul`                                  | real Kōika DSL: `*` (`Mul`) via bit-serial shift-add desugar      |
| `dslgt`, `dslle`, `dslge`                 | real Kōika DSL: `>` / `<=` / `>=` unsigned comparisons            |
| `dslzext`                                 | real Kōika DSL: `zeroExtend(a, w)` (`ZExtL`) → `std_pad` cell     |

## ⚡ Supported operators

Kalyx lowers a fixed subset of the Kōika bit-vector operators. Anything outside
this set is desugared to a loud `__UNSUPPORTED__*` marker (never silently
miscompiled to the wrong operation).

Supported (Kōika operator → Calyx primitive):

- `+` (`Plus`) → `std_add`
- `-` (`Minus`) → `std_sub`
- `&&` (`And`) → `std_and`
- `||` (`Or`) → `std_or`
- `^` (`Xor`) → `std_xor`
- `==` (`Eq`) → `std_eq`
- `!` (`Not`) → `std_not`
- `<<` (`Lsl`) → `std_lsh`
- `>>` (`Lsr`) → `std_rsh`
- `<` (`Compare false cLt`) → `std_lt`
- `<=` (`Compare false cLe`) → `std_le`
- `>` (`Compare false cGt`) → `std_gt`
- `>=` (`Compare false cGe`) → `std_ge`
- `!=` (`Eq true`) → `std_neq`
- `++` (`Concat sz1 sz2`) → `std_cat(w−sz2, sz2, w)` cell + two `std_slice` operand cells (truncating each operand to its width; direct lowering, not desugared)
- `a[b]` (`Sel`) → `and (lsr a b) 1`
- `a[b:+c]` (`IndexedSlice`) → `and (lsr a b) (2^c - 1)`
- `zeroExtend(a, w)` (`ZExtL`) → direct lowering via `KPad` to a `std_pad(w, w)` cell (zero-extension is value-preserving in the nat semantics, so the cell matches the design-width wires)
- `ZExtR` (zero-extension at the beginning) → same `KPad` / `std_pad` lowering
- static `Slice` → `and (lsr a off) (2^w - 1)`
- `sext(a, w)` (`SExt`) → direct lowering via `sext` to a `std_signext` cell (`KSext`, widths `[sz; width]`)
- `*` (`Mul`) → bit-serial shift-add `sum_i and (lsl a i) (sub 0 (lsr b i))` (correct, `sz2`-fold cells)
- `>>>` (`Asr`) → direct lowering via `asr` to a `std_srsh` cell (arithmetic shift right; the nat-model semantics is the width-based sign-filling shift)
- `<s <=s >s >=s` (signed `Compare`) → direct lowering via `slt`/`sle`/`sgt`/`sge` to `std_slt`/`std_sle`/`std_sgt`/`std_sge` cells (the nat-model semantics is the XOR-bias signed comparison)
- `SliceSubst` (replace a bit field) → `or (and a (not (lsl (2^w − 1) off))) (lsl v off)` (clear-then-set desugar)

Desugared to `__UNSUPPORTED__*`: the struct/array conversions
`ignore` / `pack` / `unpack` (runtime struct/array values — scalar
`pack`/`unpack` and constant structs are handled), and the
internal/lowered operators `Repeat` / `Lowered`,
plus `fail` / `pass` / `magic` / `Bind` / `ExternalCall` / `InternalCall`.

## ⚙️ Settings

Project configuration lives in `conf/kalyx.toml`.

## 📄 License

Kalyx is distributed under the MIT License. See [LICENSE](LICENSE) for the full text.
