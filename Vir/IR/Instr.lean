import Vir.IR.Instrs

/-!
The generic instruction type in Vir.
-/

namespace Vir

@[simp]
def Instr.withPayload {motive : Sort u}
    (instr : Instr)
    (f : {I : Type} → [InstrClass I] → I → motive) : motive :=
  match instr with
  | .bin instr => f instr
  | .icmp instr => f instr
  | .br instr => f instr
  | .switch instr => f instr
  | .ret instr => f instr

-- `Instr.IsOk` calls `InstrClass.IsOkImpl`, but also adds additional checks.
-- So you should prefer calling `Instr.IsOk` versus `InstrClass.IsOkImpl`.
def Instr.IsOk (instr : Instr) (ctx : ValidationCtx) : Prop :=
  -- It's illegal to use a void instr as an operand.  But void constants are ok.
  (∀ op ∈ instr.withPayload InstrClass.opers,
    ctx.valTy? op ≠ some Ty.void ∨ ctx.val? op = some (.const .void)) ∧
  instr.withPayload fun payload => InstrClass.IsOkImpl payload ctx

def Instr.name? (instr : Instr) : Option String :=
  instr.withPayload InstrClass.name?

instance : InstrClass Instr where
  name? := Instr.name?
  ty := Instr.ty
  opers := Instr.opers
  IsTerminator := fun instr => instr.withPayload InstrClass.IsTerminator
  IsOkImpl := Instr.IsOk

end Vir
