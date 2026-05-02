import Vir.Refinement

/-!
# `Vir.Rewrites`

Small checked optimization examples over SSA blocks.

This module is meant to be read as a tutorial:

* first prove facts about primitive runtime values,
* lift those facts to instruction-body evaluation,
* execute the value-definition table that defines replacement IDs,
* then package the result as a block refinement theorem.

The examples use the value-table shape from `Vir.IR`: constants and
instructions are defined once, and operands are just `Val` IDs.
-/

namespace Vir

namespace Rewrites

open Semantics

/--
Runtime-value arithmetic fact behind `x + 0 => x`.

This is private because users should rely on the block-level refinement theorem
below, not on this helper's exact shape.
-/
private theorem noflag_add_zero_val (v : RuntimeVal w) :
    arith2 (addFlagPoison ArithFlags.none) (· + ·) v (.int (BitVec.ofNat w 0)) = v := by
  cases v with
  | poison => rfl
  | int bits =>
      simp [arith2, addFlagPoison, ArithFlags.none]

/-- Runtime-value arithmetic fact behind `x * 1 => x`. -/
private theorem noflag_mul_one_val (v : RuntimeVal w) :
    arith2 (mulFlagPoison ArithFlags.none) (· * ·) v (.int (BitVec.ofNat w 1)) = v := by
  cases v with
  | poison => rfl
  | int bits =>
      simp [arith2, mulFlagPoison, ArithFlags.none]

/-- Looking up a value ID immediately after setting it returns the value just set. -/
private theorem eval_set_same {env : Env} {w : Nat} {id : Nat} {v : RuntimeVal w} :
    EvalVal (env.set w id v) w id v := by
  simpa [Env.set] using
    (EvalVal.ref (env := env.set w id v) (w := w) (id := id))

/-- Inverting `eval_set_same`: reading a just-set value ID can only produce that value. -/
private theorem eval_set_same_value {env : Env} {w : Nat} {id : Nat}
    {setValue readValue : RuntimeVal w} :
    EvalVal (env.set w id setValue) w id readValue →
      setValue = readValue := by
  intro h
  cases h
  simp [Env.set]

/-- Setting one value ID does not affect a read from a distinct value ID. -/
private theorem eval_set_other {env : Env} {w : Nat} {readId setId : Nat}
    {setValue readValue : RuntimeVal w} :
    readId ≠ setId →
    EvalVal env w readId readValue →
      EvalVal (env.set w setId setValue) w readId readValue := by
  intro hne h
  cases h
  simpa [Env.set, hne] using
    (EvalVal.ref (env := env.set w setId setValue) (w := w) (id := readId))

/-- Defining `zeroId` as constant zero makes it evaluate to concrete zero. -/
private theorem eval_zero_const {env : Env} {w : Nat} :
    EvalValDef env (.const (Const.zero w)) (.value (.int (BitVec.ofNat w 0))) := by
  exact EvalValDef.const

/-- Defining `oneId` as constant one makes it evaluate to concrete one. -/
private theorem eval_one_const {env : Env} {w : Nat} :
    EvalValDef env (.const (Const.one w)) (.value (.int (BitVec.ofNat w 1))) := by
  exact EvalValDef.const

/-- After defining a zero constant, `x + zero` evaluates like `x`. -/
private theorem eval_add_zero_inst_after_const
    {env : Env} {w : Nat} {x : Val} {zeroId : Nat} {v : RuntimeVal w} :
    EvalVal env w x v →
    x ≠ zeroId →
    EvalInst (env.set w zeroId (.int (BitVec.ofNat w 0)))
      (.add .none x zeroId) (.value v) := by
  intro hx hx_ne_zero
  have hx' : EvalVal (env.set w zeroId (.int (BitVec.ofNat w 0))) w x v := by
    cases hx
    exact eval_set_other hx_ne_zero EvalVal.ref
  have hz : EvalVal (env.set w zeroId (.int (BitVec.ofNat w 0))) w
      (zeroId) (.int (BitVec.ofNat w 0)) := eval_set_same
  simpa [noflag_add_zero_val] using
    (EvalInst.addValue (env := env.set w zeroId (.int (BitVec.ofNat w 0)))
      (flags := ArithFlags.none) (lhs := x) (rhs := zeroId) hx' hz)

/-- After defining a one constant, `x * one` evaluates like `x`. -/
private theorem eval_mul_one_inst_after_const
    {env : Env} {w : Nat} {x : Val} {oneId : Nat} {v : RuntimeVal w} :
    EvalVal env w x v →
    x ≠ oneId →
    EvalInst (env.set w oneId (.int (BitVec.ofNat w 1)))
      (.mul .none x oneId) (.value v) := by
  intro hx hx_ne_one
  have hx' : EvalVal (env.set w oneId (.int (BitVec.ofNat w 1))) w x v := by
    cases hx
    exact eval_set_other hx_ne_one EvalVal.ref
  have ho : EvalVal (env.set w oneId (.int (BitVec.ofNat w 1))) w
      (oneId) (.int (BitVec.ofNat w 1)) := eval_set_same
  simpa [noflag_mul_one_val] using
    (EvalInst.mulValue (env := env.set w oneId (.int (BitVec.ofNat w 1)))
      (flags := ArithFlags.none) (lhs := x) (rhs := oneId) hx' ho)

/-- Source block: `%zero = const 0; %tmp = add %x, %zero; ret %tmp`. -/
def add_zero_source (w : Nat) (x zeroId tmp : Nat) : Block w :=
  { params := [{ width := w, id := x }],
    defs := #[
      ValEntry.mkConst zeroId (Const.zero w),
      ValEntry.mkInst (w := w) tmp <| Inst.add (w := w) .none x zeroId
    ],
    insts := #[tmp],
    terminator := .ret (tmp : Val) }

/-- Target block: `ret %x`. -/
def add_zero_target (w : Nat) (x : Nat) : Block w :=
  { params := [{ width := w, id := x }],
    defs := #[],
    insts := #[],
    terminator := .ret (x : Val) }

/-- Optimization theorem: replacing `%tmp = add %x, 0; ret %tmp` with `ret %x` is legal. -/
theorem add_zero_refines (w : Nat) (x zeroId tmp : Nat) (hx_ne_zero : x ≠ zeroId) :
    Refines (add_zero_target w x) (add_zero_source w x zeroId tmp) := by
  intro env behavior h
  cases h with
  | ret hExec hRet =>
      cases hExec
      left
      apply Behaves.ret
      · apply Exec.consValue
        · exact eval_zero_const
        · apply Exec.consValue
          · apply EvalValDef.inst
            exact eval_add_zero_inst_after_const hRet hx_ne_zero
          · exact Exec.nil
      · exact eval_set_same
  | poison hExec hRet =>
      cases hExec
      left
      apply Behaves.poison
      · apply Exec.consValue
        · exact eval_zero_const
        · apply Exec.consValue
          · apply EvalValDef.inst
            exact eval_add_zero_inst_after_const hRet hx_ne_zero
          · exact Exec.nil
      · exact eval_set_same
  | ub hExec =>
      cases hExec

/-- Source block: `%one = const 1; %tmp = mul %x, %one; ret %tmp`. -/
def mul_one_source (w : Nat) (x oneId tmp : Nat) : Block w :=
  { params := [{ width := w, id := x }],
    defs := #[
      ValEntry.mkConst oneId (Const.one w),
      ValEntry.mkInst (w := w) tmp <| Inst.mul (w := w) .none x oneId
    ],
    insts := #[tmp],
    terminator := .ret (tmp : Val) }

/-- Target block: `ret %x`. -/
def mul_one_target (w : Nat) (x : Nat) : Block w :=
  { params := [{ width := w, id := x }],
    defs := #[],
    insts := #[],
    terminator := .ret (x : Val) }

/-- Optimization theorem: replacing `%tmp = mul %x, 1; ret %tmp` with `ret %x` is legal. -/
theorem mul_one_refines (w : Nat) (x oneId tmp : Nat) (hx_ne_one : x ≠ oneId) :
    Refines (mul_one_target w x) (mul_one_source w x oneId tmp) := by
  intro env behavior h
  cases h with
  | ret hExec hRet =>
      cases hExec
      left
      apply Behaves.ret
      · apply Exec.consValue
        · exact eval_one_const
        · apply Exec.consValue
          · apply EvalValDef.inst
            exact eval_mul_one_inst_after_const hRet hx_ne_one
          · exact Exec.nil
      · exact eval_set_same
  | poison hExec hRet =>
      cases hExec
      left
      apply Behaves.poison
      · apply Exec.consValue
        · exact eval_one_const
        · apply Exec.consValue
          · apply EvalValDef.inst
            exact eval_mul_one_inst_after_const hRet hx_ne_one
          · exact Exec.nil
      · exact eval_set_same
  | ub hExec =>
      cases hExec

/-- Source block: `%a = freeze %x; %r = freeze %a; ret %r`. -/
def freeze_freeze_source (w : Nat) (x a r : Nat) : Block w :=
  { params := [{ width := w, id := x }],
    defs := #[
      ValEntry.mkInst (w := w) a <| Inst.freeze (w := w) x,
      ValEntry.mkInst (w := w) r <| Inst.freeze (w := w) a
    ],
    insts := #[a, r],
    terminator := .ret (r : Val) }

/-- Target block: `%r = freeze %x; ret %r`. -/
def freeze_freeze_target (w : Nat) (x r : Nat) : Block w :=
  { params := [{ width := w, id := x }],
    defs := #[
      ValEntry.mkInst (w := w) r <| Inst.freeze (w := w) x
    ],
    insts := #[r],
    terminator := .ret (r : Val) }

/-- Optimization theorem: collapsing nested `freeze` is legal. -/
theorem freeze_freeze_refines (w : Nat) (x a r : Nat) :
    Refines (freeze_freeze_target w x r) (freeze_freeze_source w x a r) := by
  intro env behavior h
  cases h with
  | ret hExec hRet =>
      cases hExec with
      | consValue hFreeze hTail =>
          cases hTail
          have hv := eval_set_same_value hRet
          subst hv
          left
          apply Behaves.ret
          · apply Exec.consValue
            · simpa [ValEntry.mkInst] using hFreeze
            · apply Exec.consValue
              · simpa [ValEntry.mkInst] using
                  (EvalValDef.inst (EvalInst.freezeConcrete (value := a) eval_set_same))
              · exact Exec.nil
          · exact eval_set_same
  | poison hExec hRet =>
      cases hExec with
      | consValue hFreeze hTail =>
          cases hTail
          have hv := eval_set_same_value hRet
          subst hv
          cases hFreeze
          case inst hFreezeInst =>
            cases hFreezeInst
  | ub hExec =>
      cases hExec with
      | consUb hFreeze =>
          cases hFreeze
          case inst hFreezeInst =>
            cases hFreezeInst
      | consTailUb hFreeze hTail =>
          cases hTail

/-- Plain wrapping block: `%0 = const 1; %1 = add i1 %0, %0; ret %1`, which returns `0`. -/
def overflowPlain : Block 1 :=
  { params := [],
    defs := #[
      ValEntry.mkConst 0 (Const.one 1),
      ValEntry.mkInst (w := 1) 1 <| Inst.add (w := 1) .none 0 0
    ],
    insts := #[1],
    terminator := .ret (1 : Val) }

/-- Same add with `nuw`; unsigned overflow makes `%1` poison, so returning `%1` is UB. -/
def overflowNuw : Block 1 :=
  { params := [],
    defs := #[
      ValEntry.mkConst 0 (Const.one 1),
      ValEntry.mkInst (w := 1) 1 <| Inst.add (w := 1) { nuw := true } 0 0
    ],
    insts := #[1],
    terminator := .ret (1 : Val) }

/--
Specific flag-removal proof.

`overflowNuw` can observe UB, so the unflagged target's concrete behavior is
allowed by the flagged source's UB.
-/
theorem remove_nuw_from_overflowing_add_refines :
    Refines overflowPlain overflowNuw := by
  intro env behavior h
  right
  apply Behaves.poison
  · apply Exec.consValue
    · exact eval_one_const
    · apply Exec.consValue
      · apply EvalValDef.inst
        simpa [overflowNuw, arith2, addFlagPoison, unsignedAddOverflow,
          Semantics.modulus] using
          (EvalInst.addValue
            (env := env.set 1 0 (.int (BitVec.ofNat 1 1)))
            (flags := { nuw := true }) (lhs := (0 : Val)) (rhs := (0 : Val))
            eval_set_same eval_set_same)
      · exact Exec.nil
  · exact eval_set_same

/--
Concrete counterexample showing why adding `nuw` is not generally safe.

This theorem exposes the key semantic difference in a form that is easy to
inspect while learning Lean: flagged `1 + 1 : i1` observes UB, while plain
`1 + 1 : i1` returns `0`.
-/
theorem adding_nuw_counterexample :
    Behaves emptyEnv overflowNuw .ub ∧
      Behaves emptyEnv overflowPlain (.ret (BitVec.ofNat 1 0)) := by
  constructor
  · apply Behaves.poison
    · apply Exec.consValue
      · exact eval_one_const
      · apply Exec.consValue
        · apply EvalValDef.inst
          simpa [overflowNuw, arith2, addFlagPoison, unsignedAddOverflow,
            Semantics.modulus] using
            (EvalInst.addValue
              (env := emptyEnv.set 1 0 (.int (BitVec.ofNat 1 1)))
              (flags := { nuw := true }) (lhs := (0 : Val)) (rhs := (0 : Val))
              eval_set_same eval_set_same)
        · exact Exec.nil
    · exact eval_set_same
  · apply Behaves.ret
    · apply Exec.consValue
      · exact eval_one_const
      · apply Exec.consValue
        · apply EvalValDef.inst
          simpa [overflowPlain, arith2, addFlagPoison, ArithFlags.none] using
            (EvalInst.addValue
              (env := emptyEnv.set 1 0 (.int (BitVec.ofNat 1 1)))
              (flags := ArithFlags.none) (lhs := (0 : Val)) (rhs := (0 : Val))
              eval_set_same eval_set_same)
        · exact Exec.nil
    · exact eval_set_same

end Rewrites

end Vir
