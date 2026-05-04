import Vir.Block
import Vir.Instr
import Vir.Val
import Vir.Data.Digraph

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

end Function

def Val.IsOk (val : Val) (f : Function) : Prop :=
  match val with
  | .const c => c.IsOk
  | .instr i => i.IsOk f.validationCtx

def Block.IsOk (block : Block) (f : Function) : Prop :=
  let ctx := f.validationCtx
  match block.instrs with
    -- An empty block is invalid; it must have a terminator.
    | #[] => False
    | instrs =>
      ∀ i : Fin instrs.size,
        let isTerm := (i = instrs.size - 1)
        ∃ instr : Instr,
          f.instr? instrs[i] = some instr ∧
          instr.IsOk ctx ∧
          InstrClass.IsTerminator instr = isTerm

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
