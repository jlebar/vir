import Vir.Data

/-!
Numeric identifiers used by Vir IR tables.
-/

namespace Vir

inductive ValIdTag
inductive BlockIdTag

/-!
The ID of a value in the IR.

ValId's are used like `Value*` in LLVM.  They're basically a "pointer" to a
Value in a function.  A `Function` maintains a table mapping `ValId`s to `Val`s.
-/
abbrev ValId := Data.Id ValIdTag

/-!
The ID of a basic block in the IR.
-/
abbrev BlockId := Data.Id BlockIdTag

end Vir
