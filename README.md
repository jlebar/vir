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

- `Vir.Ty`: IR types and basic type predicates
- `Vir.Id`: value and block ID wrappers
- `Vir.InstrCore`: core instruction data
- `Vir.ValidationCtx`: abstract value/block lookup context consumed by instruction validation
- `Vir.InstrClass`: shared instruction API
- `Vir.Instrs`: concrete instruction payload structures and their invariants
- `Vir.Instr`: aggregate instruction type and forwarding instance
- `Vir.Const`: constants and constant validation
- `Vir.Val`: function value-table entries
- `Vir.Block`: basic block container
- `Vir.Function`: function tables, lookups, and CFG construction
- `Vir.DomTree`: block-level dominator analysis
- `Vir.InstrDomTree`: instruction-level dominance analysis
- `Vir.Validation`: aggregate validation predicates

## Development notes

- Avoid O(n²) algorithms where a small reusable index or analysis can provide
  the same information with clearer asymptotic behavior.

## Tests

Build and test with:

```sh
lake test
lake build
```
