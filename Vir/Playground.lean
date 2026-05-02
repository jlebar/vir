namespace VirPlayground

structure ValId where
  toNat : Nat
  deriving DecidableEq, Repr

structure BlockId where
  toNat : Nat
  deriving DecidableEq, Repr

inductive Ty where
  | void
  | int (width : Nat)
  deriving DecidableEq, Repr

abbrev Ty.i1 : Ty := .int 1
abbrev Ty.i8 : Ty := .int 8
abbrev Ty.i16 : Ty := .int 16
abbrev Ty.i32 : Ty := .int 32
abbrev Ty.i64 : Ty := .int 64

def Ty.IsOk (t : Ty) : Prop :=
  match t with
  | .void => True
  | .int w => w > 0

def Ty.IsInt (t : Ty) : Prop :=
  match t with
  | .int _ => True
  | _ => False

inductive ICmpPred where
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

/-
Note that we don't need to specify a `ty` for icmp; it can be inferred from the
operands.  You might realize, this implies that we don't need a `ty` for `add`
or most other instructions either.  And that's true, we don't need it.  But then
in order to compute the type of any particular instruction, we'd need to walk
its full dependency chain.  So we keep the return type of each instr, as an
optimization.
-/
inductive Instr where
  | add (ty : Ty) (lhs rhs : ValId) (nuw nsw : Bool)
  | sub (ty : Ty) (lhs rhs : ValId) (nuw nsw : Bool)
  | mul (ty : Ty) (lhs rhs : ValId) (nuw nsw : Bool)
  | and (ty : Ty) (lhs rhs : ValId)
  | or (ty : Ty) (lhs rhs : ValId) (disjoint : Bool)
  | xor (ty : Ty) (lhs rhs : ValId)
  | shl (ty : Ty) (lhs rhs : ValId) (nuw nsw : Bool)
  | lshr (ty : Ty) (lhs rhs : ValId) (exact : Bool)
  | ashr (ty : Ty) (lhs rhs : ValId) (exact : Bool)
  | icmp (pred: ICmpPred) (lhs rhs : ValId) (samesign: Bool)
  | br (target : BlockId)
  | switch (value : ValId) (defaultTarget : BlockId) (targets : Array (ValId × BlockId))
  | ret (value : ValId)
  deriving Repr

def Instr.ty : Instr → Ty
  | .add ty .. => ty
  | .sub ty .. => ty
  | .mul ty .. => ty
  | .and ty .. => ty
  | .or ty .. => ty
  | .xor ty .. => ty
  | .shl ty .. => ty
  | .lshr ty .. => ty
  | .ashr ty .. => ty
  | .icmp .. => Ty.i1
  | .br .. => .void
  | .switch .. => .void
  | .ret .. => .void

def Instr.IsTerminator : Instr → Prop
  | .br ..
  | .switch ..
  | .ret .. => True
  | _ => False

inductive Const where
  | int {width: Nat} (bits : BitVec width)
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
  | instr (i: Instr)
  deriving Repr

def Val.ty : Val → Ty
  | .const c => c.ty
  | .instr i => i.ty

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

def block? (f: Function) (id: BlockId) : Option Block :=
  f.blocks.getD id.toNat (Option.none)

def val? (f: Function) (id: ValId) : Option Val :=
  f.vals.getD id.toNat (Option.none)

def instr? (f: Function) (id: ValId) : Option Instr :=
  match f.val? id with
  | some (Val.instr i) => some i
  | _ => none

def valTy? (f: Function) (id: ValId) : Option Ty :=
  (f.val? id).map Val.ty

def BlockIdOk (f: Function) (id: BlockId) : Prop :=
  (f.block? id).isSome

def ValIdOk (f: Function) (id: ValId) : Prop :=
  (f.val? id).isSome

def ValHasTy (f: Function) (id: ValId) (ty: Ty) : Prop :=
  match f.val? id with
  | some val => val.ty = ty
  | none => False

def InstrOk (f: Function) (instr: Instr) : Prop :=
  match instr with
  | .add ty lhs rhs ..
  | .sub ty lhs rhs ..
  | .mul ty lhs rhs ..
  | .and ty lhs rhs
  | .or ty lhs rhs ..
  | .xor ty lhs rhs ..
  | .shl ty lhs rhs ..
  | .lshr ty lhs rhs ..
  | .ashr ty lhs rhs .. => ty.IsOk ∧ ty.IsInt ∧ f.ValHasTy lhs ty ∧ f.ValHasTy rhs ty
  | .icmp _ lhs rhs .. => ∃ ty : Ty, ty.IsOk ∧ ty.IsInt ∧ f.valTy? lhs = ty ∧ f.valTy? rhs = ty
  | .br target => f.BlockIdOk target
  | .switch value defaultTarget targets =>
      let valTy : Option Ty := f.valTy? value
      (∃ ty : Ty, ty = valTy ∧ ty.IsOk ∧ ty.IsInt) ∧
      f.BlockIdOk defaultTarget ∧
      (∀ pair ∈ targets,
       let (value, target) := pair
       f.valTy? value = valTy ∧ f.BlockIdOk target)
  | .ret value =>
    ∃ ty : Ty,
      ty = f.valTy? value ∧
      ty = f.returnTy ∧
      (ty = Ty.void → f.val? value = Val.void)

def BlockOk (f: Function) (block: Block) : Prop :=
  let res : Option Prop := do
    let instrs : List Instr ← block.instrs.toList.mapM f.instr?
    let rest : List Instr := instrs.dropLast
    let terminator : Instr ← instrs.getLast?
    (∀ instr ∈ instrs, f.InstrOk instr) ∧
    (∀ instr ∈ rest, ¬ instr.IsTerminator) ∧
    terminator.IsTerminator

  ∃ ok, res = some ok ∧ ok

end Function

end VirPlayground
