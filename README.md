# vir

`vir` is a small Lean proof of concept for verified, LLVM-shaped IR design.

The current milestone is a validation-focused IR skeleton:

- type-safe `ValId` and `BlockId` wrappers for table indexes
- array-backed function tables for values and blocks
- constants and instructions as `Val` definitions
- blocks that store instruction IDs in order
- instruction payload types with local validation predicates
- an aggregate `Instr` type that forwards validation to the payload instance
- a function-level `ValidationCtx` that lets instruction invariants avoid
  importing concrete `Function`
- reusable block and instruction dominator analyses for whole-function
  validation

## Layout

- `Vir.IR.*`: IR types, IDs, constants, values, blocks, instructions, functions,
  and aggregate validation predicates
- `Vir.Analysis.DomTree`: block-level dominator analysis
- `Vir.Analysis.InstrDomTree`: instruction-level dominance analysis
- `Vir.Data.*`: reusable data structures and data-oriented proof helpers
- `Vir.FixedPoint.*`: reusable terminating fixed-point recursion helpers

## Development notes

- Avoid O(n²) algorithms where a small reusable index or analysis can provide
  the same information with clearer asymptotic behavior.

## Tests

Build and test with:

```sh
lake test
lake build
```
