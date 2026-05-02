import Vir

/-!
# `Main`

The executable target is deliberately tiny. The interesting artifact in this
repo is the Lean library and its checked theorems; this `main` exists only so
`lake exe vir` has a simple smoke test.
-/

def main : IO Unit := do
  IO.println "vir: Lean verified IR proof of concept"
