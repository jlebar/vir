import Vir.IR.Ids
import Vir.IR.Ty

/-!
Core instruction data.

TODO: Is it possible to merge InstrCore and Instrs?
-/

namespace Vir

inductive BinInstrKind where
  | add
  | sub
  | mul
  | and
  | or
  | xor
  | shl
  | lshr
  | ashr
  deriving DecidableEq, Repr

structure BinInstr where
  name : Option String := none
  ty : Ty
  kind : BinInstrKind
  lhs : ValId
  rhs : ValId

  -- nuw and nsw are only valid on add, sub, mul, and shl.
  nuw : Bool := false
  nsw : Bool := false
  -- Only valid on lshr and ashr.
  exact : Bool := false
  -- Only valid on `or`.
  disjoint : Bool := false

  deriving Repr

namespace ICmpInstr

inductive Pred where
  | eq
  | ne
  | ugt
  | uge
  | ult
  | ule
  | sgt
  | sge
  | slt
  | sle
  deriving DecidableEq, Repr

end ICmpInstr

structure ICmpInstr where
  name : Option String := none
  pred : ICmpInstr.Pred
  lhs : ValId
  rhs : ValId
  -- TODO: Is samesign only allowed for signed comparisons?
  samesign : Bool := false
  deriving Repr

structure BrInstr where
  target : BlockId
  deriving Repr

structure SwitchInstr where
  value : ValId
  defaultTarget : BlockId
  targets : Array (ValId × BlockId)
  deriving Repr

structure RetInstr where
  value : ValId
  deriving Repr

inductive Instr where
  | bin (instr : BinInstr)
  | icmp (instr : ICmpInstr)
  | br (instr : BrInstr)
  | switch (instr : SwitchInstr)
  | ret (instr : RetInstr)
  deriving Repr

def Instr.ty : Instr → Ty
  | .bin instr => instr.ty
  | .icmp _ => Ty.i1
  | .br _ => Ty.void
  | .switch _ => Ty.void
  | .ret _ => Ty.void

def Instr.opers : Instr → List ValId
  | .bin instr => [instr.lhs, instr.rhs]
  | .icmp instr => [instr.lhs, instr.rhs]
  | .br _ => []
  | .switch instr => instr.value :: instr.targets.toList.map (fun pair => pair.1)
  | .ret instr => [instr.value]

end Vir
