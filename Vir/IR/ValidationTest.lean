import Vir

-- TODO: This syntax is horrible.

namespace VirTest

open Vir

def val0 : ValId := ⟨0⟩
def val1 : ValId := ⟨1⟩
def val2 : ValId := ⟨2⟩
def val3 : ValId := ⟨3⟩
def val4 : ValId := ⟨4⟩

def i32Const0 : Val := .const (.int (0#32))
def i32Const1 : Val := .const (.int (1#32))
def voidPoison : Val := .const (.poison Ty.void)

def retInstr (value : ValId) : Instr :=
  .ret { value }

def addInstr (ty : Ty) (lhs rhs : ValId) : Instr :=
  .bin { kind := .add, ty, lhs, rhs }

def addI32Instr (lhs rhs : ValId) : Instr :=
  addInstr Ty.i32 lhs rhs

def brInstr (target : BlockId) : Instr :=
  .br { target }

def addI32Payload : BinInstr :=
  { kind := .add, ty := Ty.i32, lhs := val0, rhs := val1 }

attribute [local simp]
  Function.IsOk Block.IsOk Val.IsOk
  Function.instr? Function.validationCtx
  Function.val? Function.block?
  Function.entryBlock Function.blockIds
  Function.instrSuccessors Function.blockSuccessors Function.cfg
  InstrDomTree.InstrLocationIndex.find?
  InstrDomTree.build
  InstrDomTree.buildFromFunction
  InstrDomTree.location? InstrDomTree.dominates InstrDomTree.valDominatesInstrUse
  Function.instrOperandsDominateUse
  Function.operandsDominateUsesInBlockFrom Function.operandsDominateUsesInBlock
  Function.operandsDominateUsesInBlocksFrom Function.operandsDominateUses
  DomTree.build DomTree.dominates DomTree.dominatorsOf
  Data.Digraph.fromOutEdgesFn Data.Digraph.insertNode Data.Digraph.insertEdge
  Data.Digraph.empty Data.Digraph.outEdges Data.Digraph.inEdges
  Instr.IsOk Instr.withPayload InstrClass.IsOkImpl InstrClass.opers InstrClass.IsTerminator InstrClass.ty
  Instr.opers Val.ty Const.ty Const.IsOk Ty.IsOk Ty.IsInt
  retInstr addInstr addI32Instr brInstr addI32Payload val0 val1 val2 val3 val4
  i32Const0 i32Const1 voidPoison Val.void

def returnI32Function : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[]
    vals := #[some i32Const0] }

example : (retInstr val0).IsOk returnI32Function.validationCtx := by
  simp [returnI32Function]

def returnI32WithVoidValue : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[]
    vals := #[some Val.void] }

example : ¬ (retInstr val0).IsOk returnI32WithVoidValue.validationCtx := by
  simp [returnI32WithVoidValue]

def returnVoidFunction : Function :=
  { paramTys := []
    returnTy := Ty.void
    blocks := #[]
    vals := #[some Val.void] }

example : (retInstr val0).IsOk returnVoidFunction.validationCtx := by
  simp [returnVoidFunction]

def returnVoidWithPoisonFunction : Function :=
  { paramTys := []
    returnTy := Ty.void
    blocks := #[]
    vals := #[some voidPoison] }

example : ¬ (retInstr val0).IsOk returnVoidWithPoisonFunction.validationCtx := by
  simp [returnVoidWithPoisonFunction]

example : ¬ Const.IsOk (.poison Ty.void) := by
  simp

def addI32Function : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[]
    vals := #[some i32Const0, some i32Const1] }

example : (addInstr Ty.i32 val0 val1).IsOk addI32Function.validationCtx := by
  simp [addI32Function]

example : ¬ (addInstr (.int 0) val0 val1).IsOk addI32Function.validationCtx := by
  simp [addI32Function]

example : InstrClass.opers addI32Payload = [val0, val1] := by
  rfl

example : (Instr.bin addI32Payload).IsOk addI32Function.validationCtx := by
  simp [addI32Function]

example : InstrClass.opers (Instr.bin addI32Payload) = [val0, val1] := by
  rfl

def returnI32Block : Block :=
  { name := none
    instrs := #[val1] }

def returnI32BlockFunction : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[some returnI32Block]
    vals := #[some i32Const0, some (.instr (retInstr val0))] }

def returnI32BlockInstrDomTree : InstrDomTree :=
  { function := returnI32BlockFunction
    domTree := { cfg := returnI32BlockFunction.cfg, dominators := ∅ }
    locations := { entries := #[none, some { block := ⟨0⟩, index := 0 }] } }

example : returnI32Block.IsOk returnI32BlockFunction := by
  simp [returnI32BlockFunction, returnI32Block]
  exact ⟨True, trivial⟩

example : returnI32BlockFunction.IsOk returnI32BlockInstrDomTree := by
  simp [returnI32BlockFunction, returnI32Block, returnI32BlockInstrDomTree]
  constructor
  · rfl
  · exact ⟨True, trivial⟩

def missingTerminatorBlock : Block :=
  { name := none
    instrs := #[val2] }

def addThenRetFunction : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[]
    vals := #[
      some i32Const0,
      some i32Const1,
      some (.instr (addInstr Ty.i32 val0 val1)),
      some (.instr (retInstr val2))
    ] }

example : ¬ missingTerminatorBlock.IsOk addThenRetFunction := by
  simp [addThenRetFunction, missingTerminatorBlock]

def terminatorInMiddleBlock : Block :=
  { name := none
    instrs := #[val3, val2] }

example : ¬ terminatorInMiddleBlock.IsOk addThenRetFunction := by
  simp [addThenRetFunction, terminatorInMiddleBlock]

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
