import Vir.Id
import Vir.Ty

/-!
Abstract context used by instruction-local validation rules.
-/

namespace Vir

structure ValidationCtx where
  valTy? : ValId → Option Ty
  blockIdOk : BlockId → Prop
  returnTy : Ty
  isVoidConst : ValId → Prop

end Vir
