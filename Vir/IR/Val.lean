import Vir.IR.Const
import Vir.IR.InstrCore

/-!
Function value-table entries.
-/

namespace Vir

inductive Val where
  | const (c : Const)
  | instr (i : Instr)
  deriving Repr

def Val.ty : Val → Ty
  | .const c => c.ty
  | .instr i => i.ty

def Val.void : Val := .const Const.void

end Vir
