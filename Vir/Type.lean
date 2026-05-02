/-!
# `Vir.Type`

Small type-level definitions shared by the IR.

The PoC starts with only scalar integer types because that is enough to model
many classic compiler rewrites while avoiding memory, vectors, floating point,
and control-flow typing. Arithmetic flags live here too because they are syntax
shared by several operations and their semantics are defined later.
-/

namespace Vir

/-- The first PoC only models scalar integer types. -/
inductive Ty where
  | int (width : Nat)
  deriving DecidableEq, Repr

namespace Ty

def width : Ty → Nat
  | .int w => w

end Ty

/-- Arithmetic flags inspired by LLVM integer operations. -/
structure ArithFlags where
  nuw : Bool := false
  nsw : Bool := false
  deriving DecidableEq, Repr

namespace ArithFlags

def none : ArithFlags := {}
def all : ArithFlags := { nuw := true, nsw := true }

def hasAny (flags : ArithFlags) : Bool :=
  flags.nuw || flags.nsw

end ArithFlags

end Vir
