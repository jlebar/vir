import Vir.IR

/-!
# `Vir.Semantics`

Meaning of the SSA block IR.

The syntax-level `Val` in `Vir.IR` is an untyped numeric reference into a value
table. A block owns `ValEntry`s, and each entry contains a `ValDef` saying
whether that value is a constant or an instruction. This file evaluates those
definitions into `RuntimeVal`s, which are the semantic values used during
execution.

There are two layers here:

* `Semantics` contains executable helper functions for arithmetic, overflow
  checks, and primitive operations on `RuntimeVal`.
* `EvalVal`, `EvalInst`, `EvalValDef`, and `Exec` are the actual semantics,
  written as inductive relations rather than deterministic functions.

The relational style matters because `freeze poison` is nondeterministic: it
may choose any concrete bit-pattern of the right width. A function would have
to pick one value, but the relation can describe all legal choices.
-/

namespace Vir

namespace Semantics

/-- Number of concrete bit-patterns available at width `w`. -/
def modulus (w : Nat) : Nat :=
  2 ^ w

/-- Smallest signed integer representable at width `w`, using two's complement. -/
def signedMin (w : Nat) : Int :=
  if w = 0 then
    0
  else
    -Int.ofNat (2 ^ (w - 1))

/-- Largest signed integer representable at width `w`, using two's complement. -/
def signedMax (w : Nat) : Int :=
  if w = 0 then
    0
  else
    Int.ofNat (2 ^ (w - 1)) - 1

/-- Interpret a bitvector as a signed two's-complement integer. -/
def toSigned {w : Nat} (bits : BitVec w) : Int :=
  if w = 0 then
    0
  else
    let n := bits.toNat
    if n < 2 ^ (w - 1) then
      Int.ofNat n
    else
      Int.ofNat n - Int.ofNat (2 ^ w)

/-- True when unsigned addition does not fit in `w` bits. -/
def unsignedAddOverflow {w : Nat} (lhs rhs : BitVec w) : Bool :=
  decide (modulus w ≤ lhs.toNat + rhs.toNat)

/-- True when unsigned subtraction would go below zero. -/
def unsignedSubOverflow {w : Nat} (lhs rhs : BitVec w) : Bool :=
  decide (lhs.toNat < rhs.toNat)

/-- True when unsigned multiplication does not fit in `w` bits. -/
def unsignedMulOverflow {w : Nat} (lhs rhs : BitVec w) : Bool :=
  decide (modulus w ≤ lhs.toNat * rhs.toNat)

/-- True when a mathematical signed result is outside the signed range. -/
def signedOverflow (w : Nat) (result : Int) : Bool :=
  decide (result < signedMin w ∨ signedMax w < result)

def signedAddOverflow {w : Nat} (lhs rhs : BitVec w) : Bool :=
  signedOverflow w (toSigned lhs + toSigned rhs)

def signedSubOverflow {w : Nat} (lhs rhs : BitVec w) : Bool :=
  signedOverflow w (toSigned lhs - toSigned rhs)

def signedMulOverflow {w : Nat} (lhs rhs : BitVec w) : Bool :=
  signedOverflow w (toSigned lhs * toSigned rhs)

/--
LLVM-style no-wrap flags turn overflow into poison, not immediate UB.

That is why these helpers return `Bool`: the primitive arithmetic evaluator
uses the flag result to decide whether the produced `RuntimeVal` is concrete
or poison.
-/
def addFlagPoison {w : Nat} (flags : ArithFlags) (lhs rhs : BitVec w) : Bool :=
  (flags.nuw && unsignedAddOverflow lhs rhs) ||
    (flags.nsw && signedAddOverflow lhs rhs)

def subFlagPoison {w : Nat} (flags : ArithFlags) (lhs rhs : BitVec w) : Bool :=
  (flags.nuw && unsignedSubOverflow lhs rhs) ||
    (flags.nsw && signedSubOverflow lhs rhs)

def mulFlagPoison {w : Nat} (flags : ArithFlags) (lhs rhs : BitVec w) : Bool :=
  (flags.nuw && unsignedMulOverflow lhs rhs) ||
    (flags.nsw && signedMulOverflow lhs rhs)

/--
Shared semantics for binary arithmetic.

Poison operands propagate. Concrete operands compute normally unless the
operation's flag checker says this result should become poison.
-/
def arith2
    (overflow : BitVec w → BitVec w → Bool)
    (op : BitVec w → BitVec w → BitVec w)
    (lhs rhs : RuntimeVal w) : RuntimeVal w :=
  match lhs, rhs with
  | .poison, _ => .poison
  | _, .poison => .poison
  | .int l, .int r =>
      if overflow l r then
        .poison
      else
        .int (op l r)

/--
Unsigned division is the first example where an operation can produce
immediate UB. Poison operands still propagate as poison, but concrete division
by zero is UB.
-/
def udivVal (lhs rhs : RuntimeVal w) : Result w :=
  match lhs, rhs with
  | .poison, _ => .value .poison
  | _, .poison => .value .poison
  | .int l, .int r =>
      if r = 0#w then
        .ub
      else
        .value (.int (l / r))

/-- Equality comparison returns an `i1`; poison inputs produce poison. -/
def eqVal (lhs rhs : RuntimeVal w) : Result 1 :=
  match lhs, rhs with
  | .poison, _ => .value .poison
  | _, .poison => .value .poison
  | .int l, .int r =>
      .value (.int (if l = r then BitVec.ofNat 1 1 else BitVec.ofNat 1 0))

end Semantics

open Semantics

/--
Reading a syntax-level `Val` from the current value environment at an expected
width.

The value itself is just an ID, so this operation is intentionally just a
lookup. Whether the ID came from a constant or instruction is represented in
the block's `ValEntry` table, not at every operand use. The well-formedness
checker is responsible for making sure the same ID is read only at its declared
width.
-/
inductive EvalVal : Env → (w : Nat) → Val → RuntimeVal w → Prop where
  | ref {env : Env} {w : Nat} {id : Nat} :
      EvalVal env w id (env w id)

/--
Relational instruction-body semantics.

Most instructions are deterministic once their operands are known. `freeze` is
the exception: freezing poison may choose any concrete bit-pattern.
-/
inductive EvalInst : Env → Inst w → Result w → Prop where
  | addValue {env : Env} {w : Nat} {flags : ArithFlags} {lhs rhs : Val}
      {lv rv : RuntimeVal w} :
      EvalVal env w lhs lv →
      EvalVal env w rhs rv →
      EvalInst env (.add flags lhs rhs)
        (.value (arith2 (addFlagPoison flags) (· + ·) lv rv))
  | subValue {env : Env} {w : Nat} {flags : ArithFlags} {lhs rhs : Val}
      {lv rv : RuntimeVal w} :
      EvalVal env w lhs lv →
      EvalVal env w rhs rv →
      EvalInst env (.sub flags lhs rhs)
        (.value (arith2 (subFlagPoison flags) (· - ·) lv rv))
  | mulValue {env : Env} {w : Nat} {flags : ArithFlags} {lhs rhs : Val}
      {lv rv : RuntimeVal w} :
      EvalVal env w lhs lv →
      EvalVal env w rhs rv →
      EvalInst env (.mul flags lhs rhs)
        (.value (arith2 (mulFlagPoison flags) (· * ·) lv rv))
  | udivValue {env : Env} {w : Nat} {lhs rhs : Val} {lv rv : RuntimeVal w} :
      EvalVal env w lhs lv →
      EvalVal env w rhs rv →
      EvalInst env (.udiv lhs rhs) (udivVal lv rv)
  | icmpEqValue {env : Env} {w : Nat} {lhs rhs : Val} {lv rv : RuntimeVal w} :
      EvalVal env w lhs lv →
      EvalVal env w rhs rv →
      EvalInst env (.icmpEq lhs rhs) (eqVal lv rv)
  | selectCondPoison {env : Env} {w : Nat} {cond : Val} {ifTrue ifFalse : Val} :
      EvalVal env 1 cond .poison →
      EvalInst env (.select cond ifTrue ifFalse) .ub
  | selectTrue {env : Env} {w : Nat} {cond : Val} {ifTrue ifFalse : Val}
      {v : RuntimeVal w} {c : BitVec 1} :
      EvalVal env 1 cond (.int c) →
      c ≠ 0#1 →
      EvalVal env w ifTrue v →
      EvalInst env (.select cond ifTrue ifFalse) (.value v)
  | selectFalse {env : Env} {w : Nat} {cond : Val} {ifTrue ifFalse : Val}
      {v : RuntimeVal w} :
      EvalVal env 1 cond (.int 0#1) →
      EvalVal env w ifFalse v →
      EvalInst env (.select cond ifTrue ifFalse) (.value v)
  | freezeConcrete {env : Env} {w : Nat} {value : Val} {bits : BitVec w} :
      EvalVal env w value (.int bits) →
      EvalInst env (.freeze value) (.value (.int bits))
  | freezePoison {env : Env} {w : Nat} {value : Val} {bits : BitVec w} :
      EvalVal env w value .poison →
      EvalInst env (.freeze value) (.value (.int bits))

/-- Evaluate one value definition. -/
inductive EvalValDef : Env → ValDef w → Result w → Prop where
  | const {env : Env} {w : Nat} {c : Const w} :
      EvalValDef env (.const c) (.value c)
  | inst {env : Env} {w : Nat} {inst : Inst w} {result : Result w} :
      EvalInst env inst result →
      EvalValDef env (.inst inst) result

/-- Executing definitions either produces an updated environment or hits UB. -/
inductive ExecResult where
  | ok (env : Env)
  | ub

/--
Execute an ordered value-definition table.

Each successful definition extends the environment with its value ID. If an
instruction definition produces immediate UB, the whole block execution is UB.
Constant definitions cannot produce UB in this first model.
-/
inductive Exec : Env → List ValEntry → ExecResult → Prop where
  | nil {env : Env} :
      Exec env [] (.ok env)
  | consUb {env : Env} {entry : ValEntry} {rest : List ValEntry} :
      EvalValDef env entry.defn .ub →
      Exec env (entry :: rest) .ub
  | consValue {env env' : Env} {entry : ValEntry} {rest : List ValEntry}
      {v : RuntimeVal entry.width} :
      EvalValDef env entry.defn (.value v) →
      Exec (env.set entry.width entry.id v) rest (.ok env') →
      Exec env (entry :: rest) (.ok env')
  | consTailUb {env : Env} {entry : ValEntry} {rest : List ValEntry}
      {v : RuntimeVal entry.width} :
      EvalValDef env entry.defn (.value v) →
      Exec (env.set entry.width entry.id v) rest .ub →
      Exec env (entry :: rest) .ub

/--
Convert block execution into whole-program observable behavior.

Returning a concrete value observes that value. Returning poison is immediate
UB, because poison cannot be observed directly. Immediate UB remains UB.
-/
inductive Behaves (env : Env) (block : Block w) : Behavior w → Prop where
  | ret {env' : Env} {bits : BitVec w} :
      Exec env block.defs.toList (.ok env') →
      EvalVal env' w block.terminator.value (.int bits) →
      Behaves env block (.ret bits)
  | poison {env' : Env} :
      Exec env block.defs.toList (.ok env') →
      EvalVal env' w block.terminator.value .poison →
      Behaves env block .ub
  | ub :
      Exec env block.defs.toList .ub →
      Behaves env block .ub

namespace Examples

/-- A tiny concrete environment used for `#eval` experimentation. -/
def env1 : Env :=
  (emptyEnv.set 8 0 (.int (BitVec.ofNat 8 41))).set 8 1 (.int (BitVec.ofNat 8 1))

/-- Sample block: `%2 = add i8 %0, %1; ret i8 %2`. -/
def sampleAddBlock : Block 8 :=
  { params := [{ width := 8, id := 0 }, { width := 8, id := 1 }],
    defs := #[
      ValEntry.mkInst (w := 8) 2 <|
        Inst.add (w := 8) .none 0 1
    ],
    insts := #[2],
    terminator := .ret (2 : Val) }

#eval (BitVec.ofNat 8 41 + BitVec.ofNat 8 1)

end Examples

end Vir
