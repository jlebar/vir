import Vir.Type
import Vir.Value

/-!
# `Vir.IR`

Syntax for the first real IR fragment.

LLVM has a base `Value` class. Constants and instructions are both values, and
instruction operands are pointers to values. We model that shape here with the
shorter name `Val`, but now `Val` is just a compact numeric reference:

* `Val` is an integer ID.
* `ValDef w` says whether a value is a constant or an instruction.
* `ValEntry` is the block-owned table entry for one ID.
* `Block.insts` stores the instruction IDs in block order.

This matters because real programs have many more operand uses than value
definitions. Constants and instructions should be allocated once in the owning
block/function/program table, while instruction operands should just carry a
small ID.
-/

namespace Vir

/--
An IR value reference.

This is syntax, not runtime semantics. A `Val` is the numeric ID of a value
stored in the block's value table. It does not say whether that value is a const
or an instruction; the value table owns that distinction.

The width is intentionally not part of `Val`. The expected width comes from the
use site, such as `Inst.add (w := 32) lhs rhs` or `Terminator.ret (w := 32) v`.
`Vir.WellFormed` checks that the ID actually names a value with that width.

This is an abbreviation for `Nat`, not a structure. That keeps operands as small
as the underlying Lean representation permits and preserves Lean's built-in
literal support, so `(3 : Val)` works directly. Lean stores small natural
numbers as immediates at runtime; if we later need a fixed-width tagged encoding
for globals, this is the type to change.
-/
abbrev Val := Nat

/--
An instruction.

The operands are all `Val`s, matching the LLVM idea that an instruction reads
base values without caring whether each one is a constant or another
instruction result. The result width is still tracked in the type index because
instruction semantics depend on it.
-/
inductive Inst : Nat → Type where
  | add {w : Nat} (flags : ArithFlags) (lhs rhs : Val) : Inst w
  | sub {w : Nat} (flags : ArithFlags) (lhs rhs : Val) : Inst w
  | mul {w : Nat} (flags : ArithFlags) (lhs rhs : Val) : Inst w
  | udiv {w : Nat} (lhs rhs : Val) : Inst w
  | icmpEq {w : Nat} (lhs rhs : Val) : Inst 1
  | select {w : Nat} (cond : Val) (ifTrue ifFalse : Val) : Inst w
  | freeze {w : Nat} (value : Val) : Inst w
  deriving Repr

/-- The definition of one value: either a constant or an instruction result. -/
inductive ValDef : Nat → Type where
  | const {w : Nat} (c : Const w) : ValDef w
  | inst {w : Nat} (inst : Inst w) : ValDef w
  deriving Repr

namespace ValDef

def isInst : ValDef w → Bool
  | .inst _ => true
  | .const _ => false

end ValDef

/--
Declaration for an externally supplied value.

Parameters are not owned by the block's definition table, but they are valid
IDs that instructions may read from the initial environment.
-/
structure ValDecl where
  width : Nat
  id : Nat
  deriving DecidableEq, Repr

/--
One heterogeneous value-table entry inside a block.

The `width` field is part of the entry because a block can contain values with
different result widths. The actual definition is in `defn`; the entry adds the
numeric ID used by operands.
-/
structure ValEntry where
  width : Nat
  id : Nat
  defn : ValDef width
  deriving Repr

namespace ValEntry

def dummy : ValEntry :=
  { width := 0, id := 0, defn := .const (Const.zero 0) }

/-- Define a constant value-table entry. -/
def mkConst {w : Nat} (id : Nat) (c : Const w) : ValEntry :=
  { width := w, id, defn := .const c }

/-- Define an instruction value-table entry. -/
def mkInst {w : Nat} (id : Nat) (inst : Inst w) : ValEntry :=
  { width := w, id, defn := .inst inst }

end ValEntry

/-- The only terminator in the first PoC: return a value. -/
inductive Terminator : Nat → Type where
  | ret {w : Nat} (value : Val) : Terminator w
  deriving Repr

namespace Terminator

/-- Extract the returned value from the current single terminator form. -/
def value : Terminator w → Val
  | .ret value => value

end Terminator

/--
A straight-line SSA basic block returning an integer of width `w`.

`params` declare values supplied by the caller/initial environment. The `defs`
array is the block-owned value table; well-formed blocks use the value ID as
the array index. `insts` records instruction IDs in block order, separate from
constant entries.
-/
structure Block (w : Nat) where
  params : List ValDecl
  defs : Array ValEntry
  insts : Array Nat
  terminator : Terminator w
  deriving Repr

namespace Block

/-- A block with no local definitions that directly returns a value. -/
def ret (value : Val) : Block w :=
  { params := [], defs := #[], insts := #[], terminator := .ret value }

/-- Lookup by value ID. Well-formed blocks guarantee `id` is in bounds. -/
def getEntryD (block : Block w) (id : Nat) : ValEntry :=
  block.defs.getD id ValEntry.dummy

end Block

end Vir
