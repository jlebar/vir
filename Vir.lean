import Vir.Type
import Vir.Value
import Vir.IR
import Vir.Semantics
import Vir.Refinement
import Vir.WellFormed
import Vir.Rewrites

/-!
# `Vir`

This is the top-level library module. Importing `Vir` brings in the whole
proof-of-concept IR: syntax, values, semantics, refinement, and example
rewrite proofs.

For now the project is intentionally small and single-block. Later modules can
extend this import list with multi-block control flow, memory, parsing, or LLVM
interop without changing user code that imports `Vir`.
-/
