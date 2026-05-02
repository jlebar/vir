import Vir.Playground

-- TODO: This syntax is horrible.

namespace VirPlaygroundTest

open VirPlayground

def val0 : ValId := ⟨0⟩
def val1 : ValId := ⟨1⟩
def val2 : ValId := ⟨2⟩
def val3 : ValId := ⟨3⟩

def i32Const0 : Val := .const (.int (0#32))
def i32Const1 : Val := .const (.int (1#32))

def returnI32Function : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[]
    vals := #[some i32Const0] }

example : returnI32Function.InstOk (.ret val0) := by
  simp [returnI32Function, Function.InstOk, Function.valTy?, Function.val?,
    val0, i32Const0, Val.ty, Const.ty]

def returnI32WithVoidValue : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[]
    vals := #[some Val.void] }

example : ¬ returnI32WithVoidValue.InstOk (.ret val0) := by
  simp [returnI32WithVoidValue, Function.InstOk, Function.valTy?, Function.val?,
    val0, Val.void, Val.ty, Const.ty]

def addI32Function : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[]
    vals := #[some i32Const0, some i32Const1] }

example : addI32Function.InstOk (.add Ty.i32 val0 val1 false false) := by
  simp [addI32Function, Function.InstOk, Function.ValHasTy, Function.val?,
    val0, val1, i32Const0, i32Const1, Val.ty, Const.ty, Ty.IsOk, Ty.IsInt]

example : ¬ addI32Function.InstOk (.add (.int 0) val0 val1 false false) := by
  simp [addI32Function, Function.InstOk, Ty.IsOk]

def returnI32Block : Block :=
  { name := none
    insts := #[val1] }

def returnI32BlockFunction : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[]
    vals := #[some i32Const0, some (.inst (.ret val0))] }

example : returnI32BlockFunction.BlockOk returnI32Block := by
  simp [returnI32BlockFunction, returnI32Block, Function.BlockOk,
    Function.inst?, Function.InstOk, Inst.IsTerminator, Function.valTy?, Function.val?,
    val0, val1, i32Const0, Val.ty, Const.ty]

def missingTerminatorBlock : Block :=
  { name := none
    insts := #[val2] }

def addThenRetFunction : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[]
    vals := #[
      some i32Const0,
      some i32Const1,
      some (.inst (.add Ty.i32 val0 val1 false false)),
      some (.inst (.ret val2))
    ] }

example : ¬ addThenRetFunction.BlockOk missingTerminatorBlock := by
  simp [addThenRetFunction, missingTerminatorBlock, Function.BlockOk,
    Function.inst?, Function.InstOk, Inst.IsTerminator, Function.ValHasTy, Function.val?,
    val0, val1, val2, i32Const0, i32Const1, Val.ty, Const.ty, Ty.IsOk, Ty.IsInt]

def terminatorInMiddleBlock : Block :=
  { name := none
    insts := #[val3, val2] }

example : ¬ addThenRetFunction.BlockOk terminatorInMiddleBlock := by
  simp [addThenRetFunction, terminatorInMiddleBlock, Function.BlockOk,
    Function.inst?, Function.InstOk, Inst.IsTerminator, Function.ValHasTy, Function.valTy?,
    Function.val?, val0, val1, val2, val3, i32Const0, i32Const1, Val.ty, Const.ty,
    Ty.IsOk, Ty.IsInt]

end VirPlaygroundTest
