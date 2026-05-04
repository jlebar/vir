import Vir.FixedPoint
import Std.Data.ExtTreeMap.Basic
import Std.Data.ExtTreeSet.Basic
open Std (ExtTreeMap ExtTreeSet)

/-!
Data structure for a generic graph.
-/

namespace Vir.Data

/-!
A directed graph.  Allows cycles.
-/
structure Digraph (α : Type) [Ord α] [Std.TransOrd α] where
  nodes : ExtTreeSet α
  -- `outs[a]` is the set of nodes that `a` points to.
  outs : ExtTreeMap α (ExtTreeSet α)
  ins : ExtTreeMap α (ExtTreeSet α)

def Digraph.empty [Ord α] [Std.TransOrd α] : Digraph α :=
  { nodes := ∅
    outs := ∅
    ins := ∅ }

instance [Ord α] [Std.TransOrd α] : EmptyCollection (Digraph α) :=
  ⟨Digraph.empty⟩

def Digraph.insertNode [Ord α] [Std.TransOrd α] (g : Digraph α) (node : α) : Digraph α :=
  { nodes := g.nodes.insert node
    outs := g.outs.insertIfNew node ∅
    ins := g.ins.insertIfNew node ∅ }

def Digraph.insertEdge [Ord α] [Std.TransOrd α] (g : Digraph α) (src dst : α) : Digraph α :=
  let g := g.insertNode src |>.insertNode dst
  { nodes := g.nodes
    outs := g.outs.modify src fun edges => edges.insert dst
    ins := g.ins.modify dst fun edges => edges.insert src }

def Digraph.fromOutEdgesFn [Ord α] [Std.TransOrd α] (nodes : List α) (outEdgesFn : α → List α) : Digraph α :=
  nodes.foldl
    (fun g node =>
      outEdgesFn node |>.foldl
        (fun g dst => g.insertEdge node dst)
        (g.insertNode node))
    ∅

/-!
Edges outgoing from a node.
-/
def Digraph.outEdges [Ord α] [Std.TransOrd α] (g : Digraph α) (a : α) : ExtTreeSet α :=
  g.outs.getD a ∅

def Digraph.hasEdge [Ord α] [Std.TransOrd α] (g : Digraph α) (a b : α) : Bool :=
  g.outEdges a |>.contains b

/-!
Edges incoming to a node.
-/
def Digraph.inEdges [Ord α] [Std.TransOrd α] (g : Digraph α) (a : α) : ExtTreeSet α :=
  g.ins.getD a ∅

def Digraph.reversePostOrderFromMany [Ord α] [Std.TransOrd α] (g : Digraph α) (starts : List α) :
    List α :=
  let fuel := g.nodes.size + 1
  let rec visit (fuel : Nat) (node : α) (acc : ExtTreeSet α compare × List α) :
      ExtTreeSet α compare × List α :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      let (seen, order) := acc
      if seen.contains node then
        acc
      else
        let seen := seen.insert node
        let (seen, order) :=
          (g.outEdges node).foldl
            (fun acc next => visit fuel' next acc)
            (seen, order)
        (seen, node :: order)
  (starts.foldl (fun acc node => visit fuel node acc) ((∅ : ExtTreeSet α), [])).2

def Digraph.reversePostOrderFrom [Ord α] [Std.TransOrd α] (g : Digraph α) (start : α) : List α :=
  g.reversePostOrderFromMany [start]

def Digraph.reversePostOrder [Ord α] [Std.TransOrd α] (g : Digraph α) : List α :=
  g.reversePostOrderFromMany g.nodes.toList

def Digraph.stateEq [Ord α] [Std.TransOrd α] [BEq β] (g : Digraph α)
    (left right : ExtTreeMap α β) : Bool :=
  g.nodes.all fun node => left.get? node == right.get? node

def Digraph.stepAll [Ord α] [Std.TransOrd α] (g : Digraph α)
    (state : ExtTreeMap α β) (stepNode : α → ExtTreeMap α β → β) :
    ExtTreeMap α β :=
  g.reversePostOrder.foldl
    (fun state node => state.insert node (stepNode node state))
    state

private def Digraph.fixedPointFrom [Ord α] [Std.TransOrd α] [BEq β] (g : Digraph α)
    (stepNode : α → ExtTreeMap α β → β) :
    Nat → ExtTreeMap α β → Option (ExtTreeMap α β)
  | 0, _ => none
  | fuel' + 1, state =>
    let next := g.stepAll state stepNode
    if g.stateEq state next then
      some next
    else
      fixedPointFrom g stepNode fuel' next

def Digraph.fixedPoint [Ord α] [Std.TransOrd α] [BEq β] (g : Digraph α) (fuel : Nat)
    (initial : ExtTreeMap α β) (stepNode : α → ExtTreeMap α β → β) :
    Option (ExtTreeMap α β) :=
  fixedPointFrom g stepNode fuel initial

/--
Run `stepNode` until it reaches a stable state. Termination is justified by a
caller-provided measure that strictly decreases on every non-stable step.
-/
def Digraph.fixedPointByMeasure [Ord α] [Std.TransOrd α] [BEq β] (g : Digraph α)
    (initial : ExtTreeMap α β) (stepNode : α → ExtTreeMap α β → β)
    (measure : ExtTreeMap α β → Nat) (invariant : ExtTreeMap α β → Prop)
    (initialInvariant : invariant initial)
    (preservesInvariant :
      ∀ state,
        invariant state →
        invariant (g.stepAll state stepNode))
    (decreases :
      ∀ state,
        invariant state →
        g.stateEq state (g.stepAll state stepNode) ≠ true →
        measure (g.stepAll state stepNode) < measure state) :
    { state : ExtTreeMap α β // g.stateEq state (g.stepAll state stepNode) = true } :=
  Vir.FixedPoint.byMeasureState
    (initial := initial)
    (step := fun state => g.stepAll state stepNode)
    (stateEq := fun left right => g.stateEq left right)
    (measure := measure)
    (invariant := invariant)
    (initialInvariant := initialInvariant)
    (preservesInvariant := preservesInvariant)
    (decreases := decreases)

end Vir.Data
