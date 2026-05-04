import Vir

namespace VirTest

open Vir

def block0 : BlockId := ⟨0⟩
def block1 : BlockId := ⟨1⟩
def block2 : BlockId := ⟨2⟩
def block3 : BlockId := ⟨3⟩
def val0 : ValId := ⟨0⟩
def val1 : ValId := ⟨1⟩
def val2 : ValId := ⟨2⟩
def val3 : ValId := ⟨3⟩
def val4 : ValId := ⟨4⟩

def diamondFunction : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[
      some { name := none, instrs := #[val0] },
      some { name := none, instrs := #[val1] },
      some { name := none, instrs := #[val2] }
    ]
    vals := #[
      some (.instr (.switch
        { value := val3
          defaultTarget := block1
          targets := #[(val3, block2)] })),
      some (.instr (.br { target := block2 })),
      some (.instr (.ret { value := val3 })),
      some (.const (.int (0#32)))
    ] }

def diamondDomTree : DomTree :=
  DomTree.build diamondFunction

def emptyBlockGraph : Data.Digraph BlockId := ∅

example : emptyBlockGraph.nodes.isEmpty = true := by
  native_decide

example : diamondDomTree.dominates block0 block2 = true := by
  native_decide

example : diamondDomTree.isFixedPoint = true := by
  native_decide

example : diamondDomTree.dominates block1 block2 = false := by
  native_decide

example : diamondDomTree.dominates block2 block2 = true := by
  native_decide

def loopFunction : Function :=
  { paramTys := []
    returnTy := Ty.i32
    blocks := #[
      some { name := none, instrs := #[val0] },
      some { name := none, instrs := #[val1] },
      some { name := none, instrs := #[val2] },
      some { name := none, instrs := #[val3] }
    ]
    vals := #[
      some (.instr (.br { target := block1 })),
      some (.instr (.br { target := block2 })),
      some (.instr (.switch
        { value := val4
          defaultTarget := block1
          targets := #[(val4, block3)] })),
      some (.instr (.ret { value := val4 })),
      some (.const (.int (0#32)))
    ] }

def loopDomTree : DomTree :=
  DomTree.build loopFunction

example : loopDomTree.dominates block1 block3 = true := by
  native_decide

example : loopDomTree.isFixedPoint = true := by
  native_decide

example : loopDomTree.dominates block2 block3 = true := by
  native_decide

example : loopDomTree.dominates block2 block1 = false := by
  native_decide

end VirTest
