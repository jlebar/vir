import Vir.InstrClass

/-!
Specific instruction types in Vir.
-/

namespace Vir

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
  kind : BinInstrKind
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
  IsOk := fun instr ctx =>
    instr.ty.IsOk ∧
    instr.ty.IsInt ∧
    ctx.valTy? instr.lhs = instr.ty ∧
    ctx.valTy? instr.rhs = instr.ty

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
  pred : ICmpInstr.Pred
  lhs : ValId
  rhs : ValId
  -- TODO: Is samesign only allowed for signed comparisons?
  samesign : Bool := false
  deriving Repr

instance : InstrClass ICmpInstr where
  ty := fun _ => Ty.i1
  IsTerminator := fun _ => False
  -- TODO: Check samesign.
  IsOk := fun instr ctx =>
    ∃ ty : Ty, ty.IsOk ∧ ty.IsInt ∧ ctx.valTy? instr.lhs = ty ∧ ctx.valTy? instr.rhs = ty

structure BrInstr where
  target : BlockId
  deriving Repr

instance : InstrClass BrInstr where
  ty := fun _ => Ty.void
  IsTerminator := fun _ => True
  IsOk := fun instr ctx => ctx.blockIdOk instr.target

structure SwitchInstr where
  value : ValId
  defaultTarget : BlockId
  targets : Array (ValId × BlockId)
  deriving Repr

instance : InstrClass SwitchInstr where
  ty := fun _ => Ty.void
  IsTerminator := fun _ => True
  IsOk := fun instr ctx =>
    let valTy : Option Ty := ctx.valTy? instr.value
    (∃ ty : Ty, ty = valTy ∧ ty.IsOk ∧ ty.IsInt) ∧
    ctx.blockIdOk instr.defaultTarget ∧
    (∀ pair ∈ instr.targets,
     let (value, target) := pair
     ctx.valTy? value = valTy ∧ ctx.blockIdOk target)

structure RetInstr where
  value : ValId
  deriving Repr

instance : InstrClass RetInstr where
  ty := fun _ => Ty.void
  IsTerminator := fun _ => True
  IsOk := fun instr ctx =>
    ∃ ty : Ty,
      ty = ctx.valTy? instr.value ∧
      ty = ctx.returnTy ∧
      (ty = Ty.void → ctx.isVoidConst instr.value)

end Vir
