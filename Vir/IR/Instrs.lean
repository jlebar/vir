import Vir.IR.InstrClass

/-!
Specific instruction types in Vir.
-/

namespace Vir

instance : InstrClass BinInstr where
  name? := fun instr => instr.name
  ty := fun instr => instr.ty
  opers := fun instr => [instr.lhs, instr.rhs]
  IsTerminator := fun _ => False
  -- TODO: Check nuw, nsw, exact, and disjoint.
  IsOkImpl := fun instr ctx =>
    instr.ty.IsOk ∧
    instr.ty.IsInt ∧
    ctx.valTy? instr.lhs = some instr.ty ∧
    ctx.valTy? instr.rhs = some instr.ty

instance : InstrClass ICmpInstr where
  name? := fun instr => instr.name
  ty := fun _ => Ty.i1
  opers := fun instr => [instr.lhs, instr.rhs]
  IsTerminator := fun _ => False
  -- TODO: Check samesign.
  IsOkImpl := fun instr ctx =>
    ∃ ty : Ty, ty.IsOk ∧ ty.IsInt ∧
      ctx.valTy? instr.lhs = some ty ∧
      ctx.valTy? instr.rhs = some ty

instance : InstrClass BrInstr where
  name? := fun _ => none
  ty := fun _ => Ty.void
  opers := fun _ => []
  IsTerminator := fun _ => True
  IsOkImpl := fun instr ctx => ctx.blockIdOk instr.target

instance : InstrClass SwitchInstr where
  name? := fun _ => none
  ty := fun _ => Ty.void
  opers := fun instr => instr.value :: instr.targets.toList.map (fun pair => pair.1)
  IsTerminator := fun _ => True
  IsOkImpl := fun instr ctx =>
    let valTy : Option Ty := ctx.valTy? instr.value
    (∃ ty : Ty, valTy = some ty ∧ ty.IsOk ∧ ty.IsInt) ∧
    ctx.blockIdOk instr.defaultTarget ∧
    (∀ pair ∈ instr.targets,
     let (value, target) := pair
     ctx.valTy? value = valTy ∧ ctx.blockIdOk target)

instance : InstrClass RetInstr where
  name? := fun _ => none
  ty := fun _ => Ty.void
  opers := fun instr => [instr.value]
  IsTerminator := fun _ => True
  IsOkImpl := fun instr ctx => ctx.valTy? instr.value = ctx.returnTy

end Vir
