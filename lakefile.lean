import Lake
open Lake DSL

package vir where
  version := v!"0.1.0"

lean_lib Vir

@[default_target]
lean_exe vir where
  root := `Main
