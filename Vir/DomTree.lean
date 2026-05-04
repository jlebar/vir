import Vir.Function

open Std (ExtTreeMap ExtTreeSet)

/-!
Function dominator analysis.
-/

namespace Vir

structure DomTree where
  function : Function
  dominators : ExtTreeMap BlockId (ExtTreeSet BlockId)

namespace DomTree

def setSingleton (block : BlockId) : ExtTreeSet BlockId :=
  (∅ : ExtTreeSet BlockId).insert block

def intersect (left right : ExtTreeSet BlockId) : ExtTreeSet BlockId :=
  left.filter fun block => right.contains block

def initial (f : Function) : ExtTreeMap BlockId (ExtTreeSet BlockId) :=
  let cfg := f.cfg
  cfg.nodes.foldl
    (fun state block =>
      state.insert block
        (if block = Function.entryBlock then setSingleton Function.entryBlock else cfg.nodes))
    ∅

def stepNode (f : Function) (state : ExtTreeMap BlockId (ExtTreeSet BlockId))
    (block : BlockId) : ExtTreeSet BlockId :=
  if block = Function.entryBlock then
    setSingleton Function.entryBlock
  else
    let cfg := f.cfg
    let predDoms? :=
      (cfg.inEdges block).foldl
        (fun acc pred =>
          let predDoms := state.getD pred cfg.nodes
          match acc with
          | none => some predDoms
          | some acc => some (intersect acc predDoms))
        none
    (predDoms?.getD cfg.nodes).insert block

def build (f : Function) : DomTree :=
  let cfg := f.cfg
  let fuel := (cfg.nodes.size + 1) * (cfg.nodes.size + 1)
  let dominators :=
    match cfg.fixedPoint fuel (initial f) (fun block state => stepNode f state block) with
    | some state => state
    | none => initial f
  { function := f
    dominators := dominators }

def dominatorsOf (tree : DomTree) (block : BlockId) : ExtTreeSet BlockId :=
  tree.dominators.getD block ∅

def dominates (tree : DomTree) (dominates block : BlockId) : Bool :=
  (tree.dominatorsOf block).contains dominates

end DomTree

end Vir
