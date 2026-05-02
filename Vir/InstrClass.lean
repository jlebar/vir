import Vir.ValidationCtx

/-!
Shared instruction API.
-/

namespace Vir

class InstrClass (I : Type) where
  ty : I → Ty
  IsTerminator : I → Prop
  IsOk : I → ValidationCtx → Prop

export InstrClass (ty IsTerminator IsOk)

end Vir
