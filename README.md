# Kalyx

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

## 🛠️ Usage

- `./install.sh`: unique installation entry point (macOS + Ubuntu).
- `./run.sh`: unique task entry point for everything else.

| Command                 | Description                                                                       |
|-------------------------|-----------------------------------------------------------------------------------|
| `./run.sh build`        | dune build (Coq theory + extraction + OCaml)                                      |
| `./run.sh test [-v]`    | full suite: lint + unit + golden + completeness + CLI + config + install + run.sh |
| `./run.sh examples [n]` | emit Calyx for every (or one) registered design                                   |
| `./run.sh check-coq`    | coqchk + Print Assumptions (rejects Axiom/Admitted)                               |
| `./run.sh verify-isir`  | InterScope: Coq theorem-proving + model checking (16 designs)                     |
| `./run.sh verify-calyx` | calyx type-check + compile to synthesizable Verilog                               |
| `./run.sh verify`       | full verification (static + test + check-coq + verify-isir + verify-calyx)        |
| `./run.sh clean`        | remove all generated files                                                        |
| `./run.sh release`      | release tarball (`dist/`)                                                         |
| `./run.sh -h`, `--help` | show usage                                                                        |

## 🧩 Registered designs

| Designs                                   | Covers                                                            |
|-------------------------------------------|-------------------------------------------------------------------|
| `counter`, `alu`                          | `KConst`, `KRead`, `KBinop(add)`, `KWrite`                        |
| `subdemo`, `anddemo`, `ordemo`, `xordemo` | `KBinop(sub/and/or/xor)` → `std_sub`/`std_and`/`std_or`/`std_xor` |
| `toggle`                                  | `KIf` (conditional control)                                       |
| `invert`                                  | `KUnop(not)`                                                      |
| `fromkoika`                               | real Kōika DSL: `write0` with a constant                          |
| `seqdemo`                                 | `KSeq`                                                            |
| `assigndemo`                              | `KAssign` + `KVar`                                                |
| `dsladd`                                  | real Kōika DSL: `write0` + `read0` + binop `+`                    |
| `dslseq`                                  | real Kōika DSL: sequential writes (`;`)                           |
| `dslif`                                   | real Kōika DSL: `if` with an `==` condition                       |

## ⚙️ Settings

Project configuration lives in `conf/kalyx.toml`.

## 📜 License

Kalyx is distributed under the MIT License. See [LICENSE](LICENSE) for the full text.
