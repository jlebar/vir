import Vir.IR.ValidationCtx

/-!
Shared instruction API.
-/

namespace Vir

class InstrClass (I : Type) where
  name? : I → Option String
  ty : I → Ty
  opers : I → List ValId
  IsTerminator : I → Prop
  -- Payload-local validation hook. Prefer `Instr.IsOk` for full validation;
  -- the aggregate `Instr` check adds cross-cutting rules shared by all payloads.
  IsOkImpl : I → ValidationCtx → Prop

export InstrClass (name? ty opers IsTerminator)

end Vir
