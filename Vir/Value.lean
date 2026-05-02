/-!
# `Vir.Value`

Constants, runtime-ish values, and observations for the IR semantics.

This file separates three concepts that are easy to conflate:

* `Const w` is either concrete bits or `poison`.
* `RuntimeVal w` is an alias for `Const w` in this first IR fragment.
* `Result w` is an evaluation result: a value or immediate undefined behavior.
* `Behavior w` is what a whole block can observably do when its terminator is
  treated like a returned program result.

That separation is useful for LLVM-like semantics. Poison is deferred UB and
can flow through computations. Immediate UB is stronger: once the source can
hit UB, refinement allows the target to do anything for that input.
-/

namespace Vir

/--
LLVM-like constants.

Poison is modeled as a constant-like value because LLVM IR can mention poison
directly as an operand. Concrete integer constants carry their bit width in the
type index.
-/
inductive Const : Nat → Type where
  | int {w : Nat} (bits : BitVec w) : Const w
  | poison {w : Nat} : Const w
  deriving DecidableEq, Repr

namespace Const

/--
Lean's `OfNat` machinery lets us write `(0 : Const w)` or `(42 : Const w)`.
The width comes from the expected type.
-/
instance (n : Nat) : OfNat (Const w) n where
  ofNat := .int (BitVec.ofNat w n)

/-- Allows `(0 : Const w)` through Lean's standard zero typeclass. -/
instance : Zero (Const w) where
  zero := .int (BitVec.ofNat w 0)

/-- Allows `(1 : Const w)` through Lean's standard one typeclass. -/
instance : One (Const w) where
  one := .int (BitVec.ofNat w 1)

/-- A width-polymorphic integer zero constant. -/
def zero (w : Nat) : Const w :=
  0

/-- A width-polymorphic integer one constant. -/
def one (w : Nat) : Const w :=
  1

def isPoison : Const w → Bool
  | .poison => true
  | .int _ => false

end Const

/--
Semantic values produced while evaluating constants and instructions.

`poison` is deferred undefined behavior: it can flow through many operations,
but observing it as a return value or branch/select condition causes immediate
undefined behavior.

For now this is exactly `Const`. Keeping the alias gives the semantics a name
that says "this value is being evaluated", while avoiding a duplicate datatype.
-/
abbrev RuntimeVal := Const

namespace RuntimeVal

def isPoison (v : RuntimeVal w) : Bool :=
  Const.isPoison v

end RuntimeVal

/-- Instruction results include immediate undefined behavior. -/
inductive Result (w : Nat) where
  | value (v : RuntimeVal w)
  | ub
  deriving DecidableEq, Repr

/-- Observable program behavior for a block terminator treated as a returned value. -/
inductive Behavior (w : Nat) where
  | ret (bits : BitVec w)
  | ub
  deriving DecidableEq, Repr

/-- A simple value environment. Widths are part of the lookup. -/
abbrev Env := (w : Nat) → Nat → RuntimeVal w

/--
An unknown value ID defaults to poison.

That keeps examples compact and is conservative for this PoC: using an
uninitialized SSA value should not silently become a concrete value.
-/
def emptyEnv : Env :=
  fun _ _ => .poison

/--
Functional update for an environment.

The small dependent cast `h ▸ value` is needed because Lean must be convinced
that the requested width `w'` is the same width as the stored value `w`.
-/
def Env.set (env : Env) (w : Nat) (id : Nat) (value : RuntimeVal w) : Env :=
  fun w' id' =>
    if h : w' = w then
      if id' = id then
        h ▸ value
      else
        env w' id'
    else
      env w' id'

end Vir
