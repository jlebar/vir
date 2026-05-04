import Init.Data.Order.Ord

/-!
Generic "ID" typeclass.  Implemented e.g. by `ValId`.
-/

namespace Vir.Data

class Id (α : Type) extends Ord α, Std.TransOrd α where
  toNat : α → Nat
  fromNat : Nat → α
  decEq : DecidableEq α

attribute [instance] Id.decEq

end Vir.Data
