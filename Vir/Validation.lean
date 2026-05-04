import Vir.DomTree

/-!
Aggregate validation predicates for values, blocks, and functions.
-/

namespace Vir

namespace Function

structure InstrLocation where
  block : BlockId
  index : Nat
  deriving BEq, DecidableEq, Repr

structure InstrLocationIndex where
  entries : Array (Option InstrLocation)
  deriving Repr

namespace InstrLocationIndex

def find? (index : InstrLocationIndex) (id : ValId) : Option InstrLocation :=
  index.entries.getD id.toNat none

def insert (index : InstrLocationIndex) (id : ValId)
    (location : InstrLocation) : InstrLocationIndex :=
  if h : id.toNat < index.entries.size then
    { entries := index.entries.set id.toNat (some location) h }
  else
    index

end InstrLocationIndex

def addInstrLocationsFrom (blockId : BlockId) :
    InstrLocationIndex → List ValId → Nat → InstrLocationIndex
  | index, [], _ => index
  | index, instrId :: rest, instrIndex =>
      let index := index.insert instrId { block := blockId, index := instrIndex }
      addInstrLocationsFrom blockId index rest (instrIndex + 1)

def addBlockInstrLocationsFrom (f : Function) :
    InstrLocationIndex → List (Option Block) → Nat → InstrLocationIndex
  | index, [], _ => index
  | index, none :: rest, blockIndex =>
      addBlockInstrLocationsFrom f index rest (blockIndex + 1)
  | index, some block :: rest, blockIndex =>
      let index := addInstrLocationsFrom ⟨blockIndex⟩ index block.instrs.toList 0
      addBlockInstrLocationsFrom f index rest (blockIndex + 1)

def instrLocationIndex (f : Function) : InstrLocationIndex :=
  addBlockInstrLocationsFrom f
    { entries := Array.replicate f.vals.size none }
    f.blocks.toList
    0

def operandDominatesUseAt (f : Function) (domTree : DomTree)
    (index : InstrLocationIndex) (operand : ValId) (useBlock : BlockId)
    (useIndex : Nat) : Bool :=
  match f.val? operand with
  | some (.const _) => true
  | some (.instr _) =>
      match index.find? operand with
      | some defLoc =>
          if defLoc.block = useBlock then
            defLoc.index < useIndex
          else
            domTree.dominates defLoc.block useBlock
      | none => false
  | none => false

def instrOperandsDominateUseAt (f : Function) (domTree : DomTree)
    (index : InstrLocationIndex) (instr : Instr) (useBlock : BlockId)
    (useIndex : Nat) : Bool :=
  instr.opers.all fun operand =>
    f.operandDominatesUseAt domTree index operand useBlock useIndex

def operandsDominateUsesInBlockFrom (f : Function)
    (domTree : DomTree) (index : InstrLocationIndex)
    (blockId : BlockId) : List ValId → Nat → Bool
  | [], _ => true
  | instrId :: rest, instrIndex =>
      (match f.instr? instrId with
       | some instr =>
           index.find? instrId == some { block := blockId, index := instrIndex } &&
           f.instrOperandsDominateUseAt domTree index instr blockId instrIndex
       | none => false) &&
      operandsDominateUsesInBlockFrom f domTree index blockId rest (instrIndex + 1)

def operandsDominateUsesInBlock (f : Function)
    (domTree : DomTree) (index : InstrLocationIndex)
    (blockId : BlockId) (block : Block) : Bool :=
  f.operandsDominateUsesInBlockFrom domTree index blockId block.instrs.toList 0

def operandsDominateUsesInBlocksFrom (f : Function)
    (domTree : DomTree) (index : InstrLocationIndex) :
    List (Option Block) → Nat → Bool
  | [], _ => true
  | block? :: rest, blockIndex =>
      (match block? with
       | some block => f.operandsDominateUsesInBlock domTree index ⟨blockIndex⟩ block
       | none => true) &&
      operandsDominateUsesInBlocksFrom f domTree index rest (blockIndex + 1)

def operandsDominateUses (f : Function) (domTree : DomTree) : Bool :=
  f.operandsDominateUsesInBlocksFrom domTree f.instrLocationIndex f.blocks.toList 0

end Function

def Val.IsOk (val : Val) (f : Function) : Prop :=
  match val with
  | .const c => c.IsOk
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

def Function.IsOk (f : Function) (domTree : DomTree) : Prop :=
  f.returnTy.IsOk ∧
  (∀ ty ∈ f.paramTys, ty.IsOk) ∧
  domTree.function = f ∧
  -- Vals that are `none` represent deleted values; we don't need to check them.
  (∀ val? ∈ f.vals, match val? with
    | some val => val.IsOk f
    | none => True) ∧
  f.operandsDominateUses domTree = true ∧
  (∀ block? ∈ f.blocks, match block? with
    | some block => block.IsOk f
    | none => True)

end Vir
