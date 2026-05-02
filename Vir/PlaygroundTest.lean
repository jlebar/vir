import Vir

-- TODO: This syntax is horrible.

namespace VirTest

open Vir

def val0 : ValId := ⟨0⟩
def val1 : ValId := ⟨1⟩
def val2 : ValId := ⟨2⟩
def val3 : ValId := ⟨3⟩

def i32Const0 : Val := .const (.int (0#32))
def i32Const1 : Val := .const (.int (1#32))

def retInstr (value : ValId) : Instr :=
  .ret { value }

def addInstr (ty : Ty) (lhs rhs : ValId) : Instr :=
  .bin { kind := .add, ty, lhs, rhs }

def addI32Payload : BinInstr :=
  { kind := .add, ty := Ty.i32, lhs := val0, rhs := val1 }

def returnI32Function : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[]
    vals := #[some i32Const0] }

example : returnI32Function.InstrOk (retInstr val0) := by
  simp [returnI32Function, Function.InstrOk, retInstr, InstrClass.IsOk,
    Function.validationCtx, Function.valTy?, Function.val?, val0, i32Const0,
    Val.ty, Const.ty]

def returnI32WithVoidValue : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[]
    vals := #[some Val.void] }

example : ¬ returnI32WithVoidValue.InstrOk (retInstr val0) := by
  simp [returnI32WithVoidValue, Function.InstrOk, retInstr, InstrClass.IsOk,
    Function.validationCtx, Function.valTy?, Function.val?, val0, Val.void,
    Val.ty, Const.ty]

def addI32Function : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[]
    vals := #[some i32Const0, some i32Const1] }

example : addI32Function.InstrOk (addInstr Ty.i32 val0 val1) := by
  simp [addI32Function, Function.InstrOk, addInstr, InstrClass.IsOk,
    Function.validationCtx, Function.valTy?, Function.val?, val0, val1,
    i32Const0, i32Const1, Val.ty, Const.ty, Ty.IsOk, Ty.IsInt]

example : ¬ addI32Function.InstrOk (addInstr (.int 0) val0 val1) := by
  simp [addI32Function, Function.InstrOk, addInstr, InstrClass.IsOk,
    Function.validationCtx, Ty.IsOk]

example : InstrClass.IsOk addI32Payload addI32Function.validationCtx := by
  simp [InstrClass.IsOk, addI32Payload, addI32Function, Function.validationCtx,
    Function.valTy?, Function.val?, val0, val1, i32Const0, i32Const1, Val.ty,
    Const.ty, Ty.IsOk, Ty.IsInt]

example : InstrClass.IsOk (Instr.bin addI32Payload) addI32Function.validationCtx := by
  simp [InstrClass.IsOk, addI32Payload, addI32Function, Function.validationCtx,
    Function.valTy?, Function.val?, val0, val1, i32Const0, i32Const1, Val.ty,
    Const.ty, Ty.IsOk, Ty.IsInt]

def returnI32Block : Block :=
  { name := none
    instrs := #[val1] }

def returnI32BlockFunction : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[]
    vals := #[some i32Const0, some (.instr (retInstr val0))] }

example : returnI32BlockFunction.BlockOk returnI32Block := by
  simp [returnI32BlockFunction, returnI32Block, Function.BlockOk,
    Function.instr?, Function.InstrOk, InstrClass.IsOk, InstrClass.IsTerminator,
    Function.validationCtx, Function.valTy?, Function.val?, retInstr, val0,
    val1, i32Const0, Val.ty, Const.ty]
  exact ⟨True, trivial⟩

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

example : ¬ addThenRetFunction.BlockOk missingTerminatorBlock := by
  simp [addThenRetFunction, missingTerminatorBlock, Function.BlockOk,
    Function.instr?, Function.InstrOk, InstrClass.IsOk, InstrClass.IsTerminator,
    Function.validationCtx, Function.valTy?, Function.val?, addInstr, retInstr,
    val0, val1, val2, i32Const0, i32Const1, Val.ty, Const.ty, Ty.IsOk,
    Ty.IsInt]

def terminatorInMiddleBlock : Block :=
  { name := none
    instrs := #[val3, val2] }

example : ¬ addThenRetFunction.BlockOk terminatorInMiddleBlock := by
  simp [addThenRetFunction, terminatorInMiddleBlock, Function.BlockOk,
    Function.instr?, Function.InstrOk, InstrClass.IsOk, InstrClass.IsTerminator,
    Function.validationCtx, Function.valTy?, Function.val?, addInstr, retInstr,
    val0, val1, val2, val3, i32Const0, i32Const1, Val.ty, Const.ty, Ty.IsOk,
    Ty.IsInt]

end VirTest
