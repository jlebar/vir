import Vir.IR.Block
import Vir.IR.Val

/-!
Abstract context used by instruction-local validation rules.
-/

namespace Vir

structure ValidationCtx where
  -- Returns none for invalid IDs.
  val? : ValId → Option Val
  block? : BlockId → Option Block
  -- Return type of the current function.
  returnTy : Ty

namespace ValidationCtx

@[simp]
def valTy? (ctx : ValidationCtx) (id : ValId) : Option Ty :=
  (ctx.val? id).map Val.ty

@[simp]
def blockIdOk (ctx : ValidationCtx) (id : BlockId) : Prop :=
  (ctx.block? id).isSome

end ValidationCtx

end Vir
