import Vir.IR.Const
import Vir.IR.InstrCore

/-!
Function value-table entries.
-/

namespace Vir

inductive Val where
  | const (c : Const)
  | param (index : Nat) (ty : Ty)
  | instr (i : Instr)
  deriving Repr

def Val.ty : Val → Ty
  | .const c => c.ty
  | .param _ ty => ty
  | .instr i => i.ty

def Val.void : Val := .const Const.void

end Vir
