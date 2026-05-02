import Vir.Block
import Vir.Instr
import Vir.Val

/-!
Functions and validation that needs whole-function lookup.
-/

namespace Vir

structure Function where
  paramTys : List Ty
  returnTy : Ty
  -- We use `Option` here so that you can delete a value or block without
  -- reindexing.
  blocks : Array (Option Block)
  vals : Array (Option Val)
  deriving Repr

namespace Function

def block? (f : Function) (id : BlockId) : Option Block :=
  f.blocks.getD id.toNat Option.none

def val? (f : Function) (id : ValId) : Option Val :=
  f.vals.getD id.toNat Option.none

def instr? (f : Function) (id : ValId) : Option Instr :=
  match f.val? id with
  | some (.instr i) => some i
  | _ => none

def validationCtx (f : Function) : ValidationCtx :=
  { val? := f.val?
    block? := f.block?
    returnTy := f.returnTy }

def InstrOk (f : Function) (instr : Instr) : Prop :=
  instr.IsOk f.validationCtx

end Function

def Val.IsOk (val : Val) (f : Function) : Prop :=
  match val with
  | .const c => c.IsOk
  | .instr i => f.InstrOk i

def Block.IsOk (block : Block) (f : Function) : Prop :=
  let res : Option Prop := do
    let instrs : List Instr ← block.instrs.toList.mapM f.instr?
    let rest : List Instr := instrs.dropLast
    let terminator : Instr ← instrs.getLast?
    (∀ instr ∈ instrs, f.InstrOk instr) ∧
    (∀ instr ∈ rest, ¬ InstrClass.IsTerminator instr) ∧
    InstrClass.IsTerminator terminator

  ∃ ok, res = some ok ∧ ok

def Function.IsOk (f : Function) : Prop :=
  f.returnTy.IsOk ∧
  (∀ ty ∈ f.paramTys, ty.IsOk) ∧
  -- Vals that are `none` represent deleted values; we don't need to check them.
  (∀ val? ∈ f.vals, match val? with
    | some val => val.IsOk f
    | none => True) ∧
  -- TODO: Check for dominance.
  (∀ block? ∈ f.blocks, match block? with
    | some block => block.IsOk f
    | none => True)

end Vir
