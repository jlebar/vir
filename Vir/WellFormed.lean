import Vir.IR

/-!
# `Vir.WellFormed`

Executable well-formedness checks for the raw IR.

The raw syntax intentionally keeps operands compact: `Val` is just a numeric ID.
That means the type-safety story lives in a validity invariant rather than in
every operand. A well-formed block has:

* globally unique value IDs across parameters and definitions,
* local definitions stored at the array index matching their value ID,
* every instruction operand referring to an already available value, and
* every operand reference matching the width expected by its use site.

This lets the storage stay close to a compiler arena/table representation while
making the invariant explicit and checkable.
-/

namespace Vir

namespace WellFormed

/-- Does the available-value set contain ID `id` at width `w`? -/
def hasVal (available : List ValDecl) (w id : Nat) : Bool :=
  available.any (fun v => v.width == w && v.id == id)

/-- Is `id` unused in the available-value set, regardless of width? -/
def freshId (available : List ValDecl) (id : Nat) : Bool :=
  !available.any (fun v => v.id == id)

def addDecl (available : List ValDecl) (w id : Nat) : List ValDecl :=
  { width := w, id } :: available

/-- Check a value use at expected width `w` against the available-value set. -/
def val (available : List ValDecl) (w : Nat) (v : Val) : Bool :=
  hasVal available w v

/-- Check all operands of an instruction body. -/
def instOk : {w : Nat} → List ValDecl → Inst w → Bool
  | w, available, .add _ lhs rhs =>
      val available w lhs && val available w rhs
  | w, available, .sub _ lhs rhs =>
      val available w lhs && val available w rhs
  | w, available, .mul _ lhs rhs =>
      val available w lhs && val available w rhs
  | w, available, .udiv lhs rhs =>
      val available w lhs && val available w rhs
  | _, available, .icmpEq (w := operandWidth) lhs rhs =>
      val available operandWidth lhs && val available operandWidth rhs
  | w, available, .select cond ifTrue ifFalse =>
      val available 1 cond && val available w ifTrue && val available w ifFalse
  | w, available, .freeze value =>
      val available w value

/-- Check a value definition, assuming earlier values are already available. -/
def valDef : {w : Nat} → List ValDecl → ValDef w → Bool
  | _, _, .const _ => true
  | _, available, .inst inst => instOk available inst

/-- Check and add one definition to the available-value set. -/
def valEntry (available : List ValDecl) (entry : ValEntry) : Bool × List ValDecl :=
  let ok := freshId available entry.id && valDef available entry.defn
  (ok, addDecl available entry.width entry.id)

/-- Check an ordered definition table. Later definitions may use earlier ones. -/
def defs : List ValDecl → List ValEntry → Bool
  | _, [] => true
  | available, entry :: rest =>
      let (ok, available') := valEntry available entry
      ok && defs available' rest

def terminator (available : List ValDecl) (term : Terminator w) : Bool :=
  val available w term.value

def uniqueDecls : List ValDecl → Bool
  | [] => true
  | decl :: rest => freshId rest decl.id && uniqueDecls rest

def idsMatchIndexFrom : Nat → List ValEntry → Bool
  | _, [] => true
  | i, entry :: rest => entry.id == i && idsMatchIndexFrom (i + 1) rest

/-- Check that value ID `i` is stored at array index `i`. -/
def idsMatchIndex (defs : Array ValEntry) : Bool :=
  idsMatchIndexFrom 0 defs.toList

def instId (defs : Array ValEntry) (id : Nat) : Bool :=
  decide (id < defs.size) &&
    let entry := defs.getD id ValEntry.dummy
    entry.id == id && entry.defn.isInst

def instOrder (defs : Array ValEntry) (insts : Array Nat) : Bool :=
  insts.toList.all (instId defs)

/-- Check the whole block. -/
def block (block : Block w) : Bool :=
  uniqueDecls block.params &&
    idsMatchIndex block.defs &&
    defs block.params block.defs.toList &&
    instOrder block.defs block.insts &&
    terminator (block.defs.foldl (fun available entry =>
      addDecl available entry.width entry.id) block.params) block.terminator

end WellFormed

end Vir
