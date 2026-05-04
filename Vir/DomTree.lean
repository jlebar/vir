import Vir.Function
import Std.Tactic
import Std.Data.ExtTreeSet
import Std.Data.ExtTreeSet.Lemmas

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

-- The builder uses lists as a proof-friendly finite set representation.  Each
-- transfer step filters the current candidate list for a block, so the total
-- candidate count is a natural-number measure that strictly decreases whenever
-- the analysis state changes.
private def singleton (block : BlockId) : ExtTreeSet BlockId :=
  (∅ : ExtTreeSet BlockId).insert block

private def allBlocks (cfg : Data.Digraph BlockId) : List BlockId :=
  cfg.nodes.toList

private def singletonList (block : BlockId) : List BlockId :=
  [block]

private def initialState (cfg : Data.Digraph BlockId) : BuildState :=
  fun block =>
    if block = Function.entryBlock then
      singletonList Function.entryBlock
    else
      allBlocks cfg

private def stepNode (cfg : Data.Digraph BlockId)
    (state : ExtTreeMap BlockId (ExtTreeSet BlockId))
    (block : BlockId) : ExtTreeSet BlockId :=
  if block = Function.entryBlock then
    singleton Function.entryBlock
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

private def clampedStepNode (cfg : Data.Digraph BlockId)
    (state : ExtTreeMap BlockId (ExtTreeSet BlockId))
    (block : BlockId) : ExtTreeSet BlockId :=
  stepNode cfg state block ∩ state.getD block cfg.nodes

private def intersectList (left right : List BlockId) : List BlockId :=
  left.filter fun block => right.contains block

private def rawStepNodeList (cfg : Data.Digraph BlockId)
    (state : BuildState) (block : BlockId) : List BlockId :=
  if block = Function.entryBlock then
    singletonList Function.entryBlock
  else
    let predDoms? :=
      (cfg.inEdges block).foldl
        (fun acc pred =>
          let predDoms := state pred
          match acc with
          | none => some predDoms
          | some acc => some (intersectList acc predDoms))
        none
    let predDoms := predDoms?.getD (allBlocks cfg)
    if predDoms.contains block then
      predDoms
    else
      block :: predDoms

private def stepNodeList (cfg : Data.Digraph BlockId)
    (state : BuildState) (block : BlockId) : List BlockId :=
  (state block).filter fun dom => (rawStepNodeList cfg state block).contains dom

private def stepState (cfg : Data.Digraph BlockId) (state : BuildState) : BuildState :=
  fun block => stepNodeList cfg state block

private def stateEq (cfg : Data.Digraph BlockId)
    (left right : BuildState) : Bool :=
  (allBlocks cfg).all fun block => left block == right block

private def pairCountFrom (blocks : List BlockId) (state : BuildState) : Nat :=
  match blocks with
  | [] => 0
  | block :: rest => (state block).length + pairCountFrom rest state

private def pairCount (cfg : Data.Digraph BlockId) (state : BuildState) : Nat :=
  pairCountFrom (allBlocks cfg) state

private theorem stepNodeList_length_le (cfg : Data.Digraph BlockId)
    (state : BuildState) (block : BlockId) :
    (stepNodeList cfg state block).length ≤ (state block).length := by
  unfold stepNodeList
  exact List.length_filter_le _ _

private theorem filter_length_lt_of_beq_false {α : Type} [BEq α] [LawfulBEq α]
    {p : α → Bool} {items : List α}
    (h : (items.filter p == items) ≠ true) :
    (items.filter p).length < items.length := by
  rw [List.length_filter_lt_length_iff_exists]
  by_cases hex : ∃ item, item ∈ items ∧ ¬p item = true
  · exact hex
  · exfalso
    apply h
    rw [beq_iff_eq]
    rw [List.filter_eq_self]
    intro item hmem
    by_cases hp : p item = true
    · exact hp
    · exfalso
      apply hex
      exact ⟨item, hmem, hp⟩

private theorem stepNodeList_length_lt_of_beq_false (cfg : Data.Digraph BlockId)
    (state : BuildState) (block : BlockId)
    (h : (state block == stepNodeList cfg state block) ≠ true) :
    (stepNodeList cfg state block).length < (state block).length := by
  unfold stepNodeList
  apply filter_length_lt_of_beq_false
  intro hfilter
  apply h
  rw [beq_iff_eq] at hfilter
  rw [beq_iff_eq]
  exact hfilter.symm

private theorem pairCountFrom_step_le (cfg : Data.Digraph BlockId)
    (state : BuildState) (blocks : List BlockId) :
    pairCountFrom blocks (stepState cfg state) ≤ pairCountFrom blocks state := by
  induction blocks with
  | nil =>
    simp [pairCountFrom]
  | cons block rest ih =>
    have hblock := stepNodeList_length_le cfg state block
    simp [pairCountFrom, stepState]
    omega

private theorem pairCountFrom_step_lt_of_stateEq_false
    (cfg : Data.Digraph BlockId) (state : BuildState) :
    ∀ blocks : List BlockId,
      (blocks.all fun block => state block == stepState cfg state block) ≠ true →
      pairCountFrom blocks (stepState cfg state) < pairCountFrom blocks state
  | [] => by
    simp
  | block :: rest => by
    intro h
    by_cases hblock : (state block == stepState cfg state block) = true
    · have hrest :
          (rest.all fun block => state block == stepState cfg state block) ≠ true := by
        intro hrest
        apply h
        simp [List.all, hblock, hrest]
      have ih := pairCountFrom_step_lt_of_stateEq_false cfg state rest hrest
      have hblockEq : state block = stepState cfg state block := by
        exact (beq_iff_eq.mp hblock)
      simp [pairCountFrom, hblockEq]
      omega
    · have hblockLt :
          (stepState cfg state block).length < (state block).length := by
        unfold stepState
        exact stepNodeList_length_lt_of_beq_false cfg state block hblock
      have hrestLe := pairCountFrom_step_le cfg state rest
      simp [pairCountFrom]
      omega

private theorem pairCount_decreases (cfg : Data.Digraph BlockId)
    (state : BuildState)
    (h : stateEq cfg state (stepState cfg state) ≠ true) :
    pairCount cfg (stepState cfg state) < pairCount cfg state := by
  unfold pairCount
  unfold stateEq at h
  exact pairCountFrom_step_lt_of_stateEq_false cfg state (allBlocks cfg) h

private def stepAll (cfg : Data.Digraph BlockId)
    (state : ExtTreeMap BlockId (ExtTreeSet BlockId)) :
    ExtTreeMap BlockId (ExtTreeSet BlockId) :=
  cfg.stepAll state (fun block state => clampedStepNode cfg state block)

private def listToSet (blocks : List BlockId) : ExtTreeSet BlockId :=
  blocks.foldl (fun set block => set.insert block) ∅

private def stateToSets (cfg : Data.Digraph BlockId)
    (state : BuildState) : ExtTreeMap BlockId (ExtTreeSet BlockId) :=
  cfg.nodes.foldl
    (fun dominators block => dominators.insert block (listToSet (state block)))
    ∅

private def fixedPoint (cfg : Data.Digraph BlockId) :
    ExtTreeMap BlockId (ExtTreeSet BlockId) :=
  stateToSets cfg
    (cfg.fixedPointByMeasureState
      (initial := initialState cfg)
      (step := stepState cfg)
      (stateEq := stateEq cfg)
      (measure := pairCount cfg)
      (invariant := fun _ => True)
      (initialInvariant := True.intro)
      (preservesInvariant := fun _ _ => True.intro)
      (decreases := fun state _ => pairCount_decreases cfg state)).val

def isFixedPoint (tree : DomTree) : Bool :=
  tree.cfg.stateEq tree.dominators (stepAll tree.cfg tree.dominators)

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
