import Vir.IR.Ty

/-!
Constants in Vir.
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

def Const.IsOk : Const → Prop
  | .int (width := w) _ => (Ty.int w).IsOk
  | .poison ty => ty.IsOk ∧ ty ≠ Ty.void
  | .void => True

end Vir
