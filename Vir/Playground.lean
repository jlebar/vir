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

class InstrClass (Instr : Type) where
  ty : Instr → Ty
  IsTerminator: Instr → Prop
  IsOk : Instr → Function → Prop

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
  ty : Ty
  kind: BinInstrKind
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

instance : InstrClass BinInstr where
  ty := fun instr => instr.ty
  IsTerminator := fun _ => False
  -- TODO: Check nuw, nsw, exact, and disjoint.
  IsOk := fun instr f =>
    instr.ty.IsOk ∧
    instr.ty.IsInt ∧
    f.ValHasTy instr.lhs instr.ty ∧
    f.ValHasTy instr.rhs instr.ty

inductive ICmpInstr.Pred where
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

structure ICmpInstr where
  pred: ICmpInstr.Pred
  lhs : ValId
  rhs : ValId
  -- TODO: Is samesign only allowed for signed comparisons?
  samesign: Bool := false
  deriving Repr

instance : InstrClass ICmpInstr where
  ty := fun instr => Ty.i1
  IsTerminator := fun _ => False
  -- TODO: Check samesign.
  IsOk := fun instr f =>
    ∃ ty : Ty, ty.IsOk ∧ ty.IsInt ∧ f.valTy? instr.lhs = ty ∧ f.valTy? instr.rhs = ty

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
  | .bin (instr) .. => instr.ty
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
  | .bin (instr) .. => instr.IsOk f
  | .icmp (instr) .. => instr.IsOk f
  | .br (target := target) => f.BlockIdOk target
  | .switch (value := value) (defaultTarget := defaultTarget) (targets := targets) =>
      let valTy : Option Ty := f.valTy? value
      (∃ ty : Ty, ty = valTy ∧ ty.IsOk ∧ ty.IsInt) ∧
      f.BlockIdOk defaultTarget ∧
      (∀ pair ∈ targets,
       let (value, target) := pair
       f.valTy? value = valTy ∧ f.BlockIdOk target)
  | .ret (value := value) =>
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
