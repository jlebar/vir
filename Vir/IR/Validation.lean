import Vir.Analysis.InstrDomTree

/-!
Aggregate validation predicates for values, blocks, and functions.
-/

namespace Vir

namespace Function

def instrOperandsDominateUse (instrDomTree : InstrDomTree)
    (instrId : ValId) (instr : Instr) : Bool :=
  instr.opers.all fun operand =>
    instrDomTree.valDominatesInstrUse operand instrId

def operandsDominateUsesInBlockFrom (f : Function)
    (instrDomTree : InstrDomTree)
    (blockId : BlockId) : List ValId → Nat → Bool
  | [], _ => true
  | instrId :: rest, instrIndex =>
      (match f.instr? instrId with
       | some instr =>
           -- Check the location as we walk the function so a stale or mismatched
           -- `InstrDomTree` cannot validate operand dominance by accident.
           instrDomTree.location? instrId == some { block := blockId, index := instrIndex } &&
           instrOperandsDominateUse instrDomTree instrId instr
       | none => false) &&
      operandsDominateUsesInBlockFrom f instrDomTree blockId rest (instrIndex + 1)

def operandsDominateUsesInBlock (f : Function)
    (instrDomTree : InstrDomTree)
    (blockId : BlockId) (block : Block) : Bool :=
  f.operandsDominateUsesInBlockFrom instrDomTree blockId block.instrs.toList 0

def operandsDominateUsesInBlocksFrom (f : Function)
    (instrDomTree : InstrDomTree) :
    List (Option Block) → Nat → Bool
  | [], _ => true
  | block? :: rest, blockIndex =>
      (match block? with
       | some block => f.operandsDominateUsesInBlock instrDomTree ⟨blockIndex⟩ block
       | none => true) &&
      operandsDominateUsesInBlocksFrom f instrDomTree rest (blockIndex + 1)

def operandsDominateUses (f : Function) (instrDomTree : InstrDomTree) : Bool :=
  f.operandsDominateUsesInBlocksFrom instrDomTree f.blocks.toList 0

end Function

def Val.IsOk (val : Val) (f : Function) : Prop :=
  match val with
  | .const c => c.IsOk
  | .param index ty => f.paramTys[index]? = some ty ∧ ty.IsOk
  | .instr i => i.IsOk f.validationCtx

def Block.IsOk (block : Block) (f : Function) : Prop :=
  let res : Option Prop := do
    let instrs : List Instr ← block.instrs.toList.mapM f.instr?
    let rest : List Instr := instrs.dropLast
    let terminator : Instr ← instrs.getLast?
    (∀ instr ∈ instrs, instr.IsOk f.validationCtx) ∧
    (∀ instr ∈ rest, ¬ InstrClass.IsTerminator instr) ∧
    InstrClass.IsTerminator terminator

  ∃ ok, res = some ok ∧ ok

def Function.IsOk (f : Function) (instrDomTree : InstrDomTree) : Prop :=
  f.returnTy.IsOk ∧
  (∀ ty ∈ f.paramTys, ty.IsOk) ∧
  f.namesOk ∧
  instrDomTree.function = f ∧
  instrDomTree.domTree.cfg = f.cfg ∧
  -- Vals that are `none` represent deleted values; we don't need to check them.
  (∀ val? ∈ f.vals, match val? with
    | some val => val.IsOk f
    | none => True) ∧
  f.operandsDominateUses instrDomTree = true ∧
  (∀ block? ∈ f.blocks, match block? with
    | some block => block.IsOk f
    | none => True)

end Vir
