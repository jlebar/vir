import Vir.IR.Ids

/-!
Basic blocks.
-/

namespace Vir

structure Block where
  name : Option String
  -- All Val's must be Instr's.
  instrs : Array ValId
  deriving Repr

end Vir
