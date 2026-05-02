import Vir.Instrs

/-!
The generic instruction type in Vir.
-/

namespace Vir

inductive Instr where
  | bin (instr : BinInstr)
  | icmp (instr : ICmpInstr)
  | br (instr : BrInstr)
  | switch (instr : SwitchInstr)
  | ret (instr : RetInstr)
  deriving Repr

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

instance : InstrClass Instr where
  ty := fun instr => instr.withPayload InstrClass.ty
  IsTerminator := fun instr => instr.withPayload InstrClass.IsTerminator
  IsOk := fun instr ctx =>
    instr.withPayload fun payload => InstrClass.IsOk payload ctx

end Vir
