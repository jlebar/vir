/-!
Numeric identifiers used by Vir IR tables.
-/

namespace Vir

structure ValId where
  toNat : Nat
  deriving DecidableEq, Repr

structure BlockId where
  toNat : Nat
  deriving DecidableEq, Repr

end Vir
