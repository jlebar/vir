import Vir.Instr

/-!
Raw Vir IR containers and function-level validation.
-/

namespace Vir

inductive Const where
  | int {width : Nat} (bits : BitVec width)
  -- Theoretically we could get away without having a type on poison, but then
  -- Const.ty would have to return an Option, which would be annoying.
  | poison (ty : Ty)
  | void
  deriving DecidableEq, Repr

def Const.ty : Const → Ty
  | .int (width := w) _ => .int w
  | .poison ty => ty
  | .void => .void

structure Block where
  name : Option String
  -- All Val's must be Instr's.
  instrs : Array ValId
  deriving Repr

inductive Val where
  | const (c : Const)
  | instr (i : Instr)
  deriving Repr

def Val.ty : Val → Ty
  | .const c => c.ty
  | .instr i => InstrClass.ty i

def Val.void : Val := .const Const.void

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

def valTy? (f : Function) (id : ValId) : Option Ty :=
  (f.val? id).map Val.ty

def BlockIdOk (f : Function) (id : BlockId) : Prop :=
  (f.block? id).isSome

def ValIdOk (f : Function) (id : ValId) : Prop :=
  (f.val? id).isSome

def ValHasTy (f : Function) (id : ValId) (ty : Ty) : Prop :=
  match f.val? id with
  | some val => val.ty = ty
  | none => False

def IsVoidConst (f : Function) (id : ValId) : Prop :=
  f.val? id = Val.void

def validationCtx (f : Function) : ValidationCtx :=
  { valTy? := f.valTy?
    blockIdOk := f.BlockIdOk
    returnTy := f.returnTy
    isVoidConst := f.IsVoidConst }

def InstrOk (f : Function) (instr : Instr) : Prop :=
  InstrClass.IsOk instr f.validationCtx

def BlockOk (f : Function) (block : Block) : Prop :=
  let res : Option Prop := do
    let instrs : List Instr ← block.instrs.toList.mapM f.instr?
    let rest : List Instr := instrs.dropLast
    let terminator : Instr ← instrs.getLast?
    (∀ instr ∈ instrs, f.InstrOk instr) ∧
    (∀ instr ∈ rest, ¬ InstrClass.IsTerminator instr) ∧
    InstrClass.IsTerminator terminator

  ∃ ok, res = some ok ∧ ok

end Function

end Vir
