/-!
Types in Vir.
-/

namespace Vir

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

end Vir
