import Vir.IR.Function
import Vir.FixedPoint.FiniteMeasure
import Std.Data.ExtTreeSet

open Std (ExtTreeMap ExtTreeSet)

/-!
Function dominator analysis.
-/

namespace Vir

structure DomTree where
  cfg : Data.Digraph BlockId
  dominators : ExtTreeMap BlockId (ExtTreeSet BlockId)

instance : Inhabited DomTree where
  default := { cfg := Data.Digraph.empty, dominators := ∅ }

namespace DomTree

private abbrev BuildState :=
  BlockId → List BlockId

-- `BuildState` is a proof-friendly representation of dominator sets. Each
-- iteration only filters a block's candidate list, so the sum of candidate-list
-- lengths is a natural-number measure for the fixed-point recursion.
private def allBlocks (cfg : Data.Digraph BlockId) : List BlockId :=
  cfg.nodes.toList

private def initialStateFor (blocks : List BlockId) : BuildState :=
  fun block =>
    if block = Function.entryBlock then
      [Function.entryBlock]
    else
      blocks

-- Standard dominator transfer over the public `ExtTreeSet` representation.
-- This is used to check that a built tree is stable under the usual equation.
private def transferSet (cfg : Data.Digraph BlockId)
    (state : ExtTreeMap BlockId (ExtTreeSet BlockId))
    (block : BlockId) : ExtTreeSet BlockId :=
  if block = Function.entryBlock then
    (∅ : ExtTreeSet BlockId).insert Function.entryBlock
  else
    let predDoms? :=
      (cfg.inEdges block).foldl
        (fun acc pred =>
          let predDoms := state.getD pred cfg.nodes
          match acc with
          | none => some predDoms
          | some acc => some (acc ∩ predDoms))
        none
    (predDoms?.getD cfg.nodes).insert block

private def clampedTransferSet (cfg : Data.Digraph BlockId)
    (state : ExtTreeMap BlockId (ExtTreeSet BlockId))
    (block : BlockId) : ExtTreeSet BlockId :=
  transferSet cfg state block ∩ state.getD block cfg.nodes

-- Set intersection for candidate lists. Candidate lists are maintained by
-- filtering earlier lists, so preserving order also preserves the decreasing
-- length measure.
private def intersectCandidates (left right : List BlockId) : List BlockId :=
  left.filter fun block => right.contains block

private def transferCandidates (cfg : Data.Digraph BlockId) (blocks : List BlockId)
    (state : BuildState) (block : BlockId) : List BlockId :=
  if block = Function.entryBlock then
    [Function.entryBlock]
  else
    let predDoms? :=
      (cfg.inEdges block).foldl
        (fun acc pred =>
          let predDoms := state pred
          match acc with
          | none => some predDoms
          | some acc => some (intersectCandidates acc predDoms))
        none
    let predDoms := predDoms?.getD blocks
    if predDoms.contains block then
      predDoms
    else
      block :: predDoms

private def listToSet (blocks : List BlockId) : ExtTreeSet BlockId :=
  blocks.foldl (fun set block => set.insert block) ∅

-- Convert the proof-oriented state back to the public representation. Only CFG
-- blocks are inserted, so deleted/nonexistent block IDs are ignored in the final
-- tree.
private def stateToSets (cfg : Data.Digraph BlockId)
    (state : BuildState) : ExtTreeMap BlockId (ExtTreeSet BlockId) :=
  cfg.nodes.foldl
    (fun dominators block => dominators.insert block (listToSet (state block)))
    ∅

private structure ConvergedState (cfg : Data.Digraph BlockId) where
  blocks : List BlockId
  state : BuildState
  stable :
    (blocks.all fun block =>
      state block == (state block).filter
        (fun dom => (transferCandidates cfg blocks state block).contains dom)) = true

private def convergedState (cfg : Data.Digraph BlockId) :
    ConvergedState cfg :=
  let blocks := allBlocks cfg
  let result :=
    FixedPoint.byListFilter
      (keys := blocks)
      (initial := initialStateFor blocks)
      (keep := fun state block dom => (transferCandidates cfg blocks state block).contains dom)
  { blocks := blocks
    state := result.val
    stable := result.property }

private def fixedPoint (cfg : Data.Digraph BlockId) :
    ExtTreeMap BlockId (ExtTreeSet BlockId) :=
  stateToSets cfg (convergedState cfg).state

def isFixedPoint (tree : DomTree) : Bool :=
  tree.cfg.stateEq tree.dominators
    (tree.cfg.stepAll tree.dominators
      (fun block state => clampedTransferSet tree.cfg state block))

def build (f : Function) : DomTree :=
  let cfg := f.cfg
  { cfg := cfg
    dominators := fixedPoint cfg }

def dominatorsOf (tree : DomTree) (block : BlockId) : ExtTreeSet BlockId :=
  tree.dominators.getD block ∅

def dominates (tree : DomTree) (dominates block : BlockId) : Bool :=
  (tree.dominatorsOf block).contains dominates

end DomTree

end Vir
