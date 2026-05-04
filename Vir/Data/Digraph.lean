import Vir.Data.Id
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
structure Digraph (α : Type) [Id α] where
  nodes : ExtTreeSet α
  -- `graph[a]` is the set of nodes that `a` points to.
  outs : ExtTreeMap α (ExtTreeSet α)
  ins : ExtTreeMap α (ExtTreeSet α)

def Digraph.empty [Id α] : Digraph α :=
  { nodes := ∅
    outs := ExtTreeMap.empty
    ins := ExtTreeMap.empty }

def Digraph.insertNode [Id α] (g : Digraph α) (node : α) : Digraph α :=
  { nodes := g.nodes.insert node
    outs := g.outs.insertIfNew node ∅
    ins := g.ins.insertIfNew node ∅ }

def Digraph.insertEdge [Id α] (g : Digraph α) (src dst : α) : Digraph α :=
  let g := g.insertNode src |>.insertNode dst
  { nodes := g.nodes
    outs := g.outs.alter src fun edges? => some ((edges?.getD ∅).insert dst)
    ins := g.ins.alter dst fun edges? => some ((edges?.getD ∅).insert src) }

def Digraph.fromOutEdgesFn [Id α] (nodes : List α) (outEdgesFn : α → List α) : Digraph α :=
  nodes.foldl
    (fun g node =>
      let g := g.insertNode node
      (outEdgesFn node).foldl (fun g dst => g.insertEdge node dst) g)
    Digraph.empty

def Digraph.hasEdge [Id α] (g : Digraph α) (a b : α) : Bool :=
  (g.outs.getD a ∅).contains b

/-!
Edges outgoing from a node.
-/
def Digraph.outEdges [Id α] (g : Digraph α) (a : α) : ExtTreeSet α :=
  g.outs.getD a ∅

/-!
Edges incoming to a node.
-/
def Digraph.inEdges [Id α] (g : Digraph α) (a : α) : ExtTreeSet α :=
  g.ins.getD a ∅

def Digraph.nodeList [Id α] (g : Digraph α) : List α :=
  g.nodes.toList

def Digraph.reversePostOrderFromMany [Id α] (g : Digraph α) (starts : List α) :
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

def Digraph.reversePostOrderFrom [Id α] (g : Digraph α) (start : α) : List α :=
  g.reversePostOrderFromMany [start]

def Digraph.reversePostOrder [Id α] (g : Digraph α) : List α :=
  g.reversePostOrderFromMany g.nodeList

def Digraph.stateEq [Id α] [BEq β] (g : Digraph α)
    (left right : ExtTreeMap α β) : Bool :=
  g.nodes.all fun node => left.get? node == right.get? node

def Digraph.stepAll [Id α] (g : Digraph α)
    (state : ExtTreeMap α β) (stepNode : α → ExtTreeMap α β → β) :
    ExtTreeMap α β :=
  g.reversePostOrder.foldl
    (fun state node => state.insert node (stepNode node state))
    state

def Digraph.fixedPoint [Id α] [BEq β] (g : Digraph α) (fuel : Nat)
    (initial : ExtTreeMap α β) (stepNode : α → ExtTreeMap α β → β) :
    Option (ExtTreeMap α β) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let next := g.stepAll initial stepNode
    if g.stateEq initial next then
      some next
    else
      g.fixedPoint fuel' next stepNode

end Vir.Data
