import Vir

namespace VirTest

open Vir

def block0 : BlockId := ⟨0⟩
def block1 : BlockId := ⟨1⟩
def block2 : BlockId := ⟨2⟩
def val0 : ValId := ⟨0⟩
def val1 : ValId := ⟨1⟩
def val2 : ValId := ⟨2⟩
def val3 : ValId := ⟨3⟩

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

example : diamondDomTree.dominates block0 block2 = true := by
  native_decide

example : diamondDomTree.dominates block1 block2 = false := by
  native_decide

example : diamondDomTree.dominates block2 block2 = true := by
  native_decide

end VirTest
