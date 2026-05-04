import Vir.Data

/-!
Numeric identifiers used by Vir IR tables.
-/

namespace Vir

structure ValId where
  toNat : Nat
  deriving DecidableEq, Repr

instance : Ord ValId where
  compare := compareOn (fun id => id.toNat)

instance : Std.TransOrd ValId :=
  inferInstanceAs <| Std.TransCmp (compareOn (fun id : ValId => id.toNat))

instance : Vir.Data.Id ValId where
  toNat := fun id => id.toNat
  fromNat := fun n => ⟨n⟩
  decEq := inferInstance

structure BlockId where
  toNat : Nat
  deriving DecidableEq, Repr

instance : Ord BlockId where
  compare := compareOn (fun id => id.toNat)

instance : Std.TransOrd BlockId :=
  inferInstanceAs <| Std.TransCmp (compareOn (fun id : BlockId => id.toNat))

instance : Vir.Data.Id BlockId where
  toNat := fun id => id.toNat
  fromNat := fun n => ⟨n⟩
  decEq := inferInstance

end Vir
