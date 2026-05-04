import Lake
open Lake DSL

package vir where
  version := v!"0.1.0"

lean_lib Vir

@[test_driver]
lean_lib VirTests where
  roots := #[
    `Vir.Analysis.DomTreeTest,
    `Vir.IR.ValidationTest,
    `Vir.IR.TextIRTest
  ]

@[default_target]
lean_exe vir where
  root := `Main
