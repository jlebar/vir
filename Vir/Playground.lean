namespace VirPlayground

def ValId := Nat
deriving instance Repr for ValId

def BlockId := Nat
deriving instance Repr for BlockId

inductive Ty where
  | void
  | int (width : Nat)
  deriving DecidableEq, Repr

abbrev Ty.i1 : Ty := .int 1
abbrev Ty.i8 : Ty := .int 8
abbrev Ty.i16 : Ty := .int 16
abbrev Ty.i32 : Ty := .int 32
abbrev Ty.i64 : Ty := .int 64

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
inductive Inst where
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
  | switch (value : ValId) (default : BlockId) (targets : Array (ValId × BlockId))
  deriving Repr

def Inst.ty : Inst → Ty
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

inductive Const where
  | int (bits : BitVec width)
  | poison
  deriving DecidableEq, Repr

structure Block where
  name : Option String
  -- All Val's must be Inst's.
  insts : Array ValId
  deriving Repr

inductive Val where
  | const (const : Const)
  | inst (inst: Inst)
  deriving Repr

structure Function where
  paramTys : List Ty
  returnTy : Ty
  -- We use `Option` here so that you can delete a value or block without
  -- reindexing.
  blocks : Array (Option Block)
  vals : Array (Option Val)
  deriving Repr

end VirPlayground
