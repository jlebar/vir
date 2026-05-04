import Vir

namespace VirTest

open Vir

def val0 : ValId := ⟨0⟩
def val1 : ValId := ⟨1⟩
def val2 : ValId := ⟨2⟩
def val3 : ValId := ⟨3⟩
def val4 : ValId := ⟨4⟩

def i32Const0 : Val := .const (.int (0#32))
def i32Const1 : Val := .const (.int (1#32))

def addI32Instr (lhs rhs : ValId) : Instr :=
  .bin { kind := .add, ty := Ty.i32, lhs, rhs }

def brInstr (target : BlockId) : Instr :=
  .br { target }

def retInstr (value : ValId) : Instr :=
  .ret { value }

def dominatingOperandFunction : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[
      some { name := none, instrs := #[val2, val3] },
      some { name := none, instrs := #[val4] }
    ]
    vals := #[
      some i32Const0,
      some i32Const1,
      some (.instr (addI32Instr val0 val1)),
      some (.instr (brInstr ⟨1⟩)),
      some (.instr (retInstr val2))
    ] }

example :
    dominatingOperandFunction.operandsDominateUses
      (InstrDomTree.buildFromFunction dominatingOperandFunction) = true := by
  native_decide

def dominatingInstrDomTree : InstrDomTree :=
  InstrDomTree.buildFromFunction dominatingOperandFunction

example : dominatingInstrDomTree.dominates val2 val3 = true := by
  native_decide

example : dominatingInstrDomTree.dominates val3 val2 = false := by
  native_decide

example : dominatingInstrDomTree.dominates val2 val4 = true := by
  native_decide

def nonDominatingOperandFunction : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[
      some { name := none, instrs := #[val4] },
      some { name := none, instrs := #[val2, val3] }
    ]
    vals := #[
      some i32Const0,
      some i32Const1,
      some (.instr (addI32Instr val0 val1)),
      some (.instr (retInstr val2)),
      some (.instr (retInstr val2))
    ] }

example :
    nonDominatingOperandFunction.operandsDominateUses
      (InstrDomTree.buildFromFunction nonDominatingOperandFunction) = false := by
  native_decide

end VirTest
