import Vir.Analysis.DomTree

/-!
Instruction-level dominance analysis built on top of a block dominator tree.
-/

namespace Vir

namespace InstrDomTree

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

-- The entries array is sized from `Function.vals`; out-of-range instruction IDs
-- cannot correspond to valid values in the function, so they are ignored here.
private def insert (index : InstrLocationIndex) (id : ValId)
    (location : InstrLocation) : InstrLocationIndex :=
  if h : id.toNat < index.entries.size then
    { entries := index.entries.set id.toNat (some location) h }
  else
    index

end InstrLocationIndex

end InstrDomTree

structure InstrDomTree where
  function : Function
  domTree : DomTree
  locations : InstrDomTree.InstrLocationIndex

instance : Inhabited InstrDomTree where
  default :=
    { function := { paramTys := [], returnTy := Ty.void, blocks := #[], vals := #[] }
      domTree := default
      locations := { entries := #[] } }

namespace InstrDomTree

private def addInstrLocationsFrom (blockId : BlockId) :
    InstrLocationIndex → List ValId → Nat → InstrLocationIndex
  | index, [], _ => index
  | index, instrId :: rest, instrIndex =>
      let index := index.insert instrId { block := blockId, index := instrIndex }
      addInstrLocationsFrom blockId index rest (instrIndex + 1)

private def addBlockInstrLocationsFrom :
    InstrLocationIndex → List (Option Block) → Nat → InstrLocationIndex
  | index, [], _ => index
  | index, none :: rest, blockIndex =>
      addBlockInstrLocationsFrom index rest (blockIndex + 1)
  | index, some block :: rest, blockIndex =>
      let index := addInstrLocationsFrom ⟨blockIndex⟩ index block.instrs.toList 0
      addBlockInstrLocationsFrom index rest (blockIndex + 1)

private def buildLocations (f : Function) : InstrLocationIndex :=
  addBlockInstrLocationsFrom
    { entries := Array.replicate f.vals.size none }
    f.blocks.toList
    0

def build (domTree : DomTree) (f : Function) : InstrDomTree :=
  { function := f
    domTree := domTree
    locations := buildLocations f }

def buildFromFunction (f : Function) : InstrDomTree :=
  build (DomTree.build f) f

def location? (tree : InstrDomTree) (id : ValId) : Option InstrLocation :=
  tree.locations.find? id

def dominates (tree : InstrDomTree) (defId use : ValId) : Bool :=
  match tree.location? defId, tree.location? use with
  | some defLoc, some useLoc =>
      if defLoc.block = useLoc.block then
        -- Within a block, a definition dominates only later instructions.
        defLoc.index < useLoc.index
      else
        tree.domTree.dominates defLoc.block useLoc.block
  | _, _ => false

def valDominatesInstrUse (tree : InstrDomTree) (operand use : ValId) : Bool :=
  match tree.function.val? operand with
  | some (.const _) => true
  | some (.param _ _) => true
  | some (.instr _) => tree.dominates operand use
  | none => false

end InstrDomTree

end Vir
