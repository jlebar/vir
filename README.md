# vir

`vir` is a small Lean proof of concept for verified, LLVM-shaped IR
optimizations.

The first milestone is intentionally narrow:

- straight-line SSA basic blocks indexed by return bit width (`Block w`)
- array-backed value definitions keyed by globally unique numeric `Nat` IDs
- compact syntax values: `Val` is just `Nat`; use sites carry expected widths
- a block-owned value table distinguishes constants from instruction results
- an explicit `insts` array records instruction order
- executable well-formedness checks for ID uniqueness and operand widths
- scalar integer instructions whose operands are `Val`s
- concrete bitvector values plus deferred UB as `poison`
- immediate UB as an evaluation result
- `freeze`, modeled relationally so `freeze poison` may produce any concrete
  bit pattern of the right width
- optimization legality as refinement: every target behavior must be allowed
  by the source

The trusted component is Lean plus the semantics in this repo. An LLM or
optimizer can propose a target block, but the transformation only counts
once Lean accepts the refinement proof.

## Layout

- `Vir.Type`: scalar integer types and arithmetic flags
- `Vir.Value`: `Const`, semantic `RuntimeVal` alias, results, observable
  behaviors, and SSA environments
- `Vir.IR`: `Const`, syntax-level `Val`, `ValDef`, array-backed `ValEntry`
  storage, instruction order, terminators, and blocks
- `Vir.WellFormed`: checks that value IDs are unique and every operand refers
  to an available value of the expected width
- `Vir.Semantics`: relational block semantics, including poison, UB, value
  table execution, and flag-induced poison
- `Vir.Refinement`: `Allows`, `Refines`, and mutual `Equivalent`
- `Vir.Rewrites`: first verified rewrite examples and a flag counterexample

## Current Examples

`Vir.Rewrites` proves:

- `x + 0` refines `x`
- `x * 1` refines `x`
- `freeze (freeze x)` refines `freeze x`
- removing `nuw` from an overflowing constant add is a legal refinement
- adding `nuw` to that same add creates UB where the plain add returns `0`

Build with:

```sh
lake build
```
