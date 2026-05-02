import Vir.Semantics

/-!
# `Vir.Refinement`

Optimizer-facing correctness definitions.

The important direction is one-way refinement, not symmetric equality:
`Refines target source` means the optimized target block is legal anywhere the
source block was legal. If the source can hit immediate UB for an input, then
every target behavior is allowed for that input. This matches the usual
compiler intuition: undefined source programs give the optimizer freedom.

Mutual refinement is defined as `Equivalent`, but most optimization proofs
should prove only the one-way relation they actually need.
-/

namespace Vir

/--
`source` allows a behavior if it can produce that behavior, or if it can hit
immediate UB. This captures the optimizer-facing intuition that UB in the
source gives the target freedom for that input.
-/
def Allows (env : Env) (source : Block w) (behavior : Behavior w) : Prop :=
  Behaves env source behavior ∨ Behaves env source .ub

/--
`target` refines `source` when every target behavior is allowed by the source.
This is the direction used for optimization legality.
-/
def Refines (target source : Block w) : Prop :=
  ∀ env behavior, Behaves env target behavior → Allows env source behavior

/-- Symmetric refinement. Useful as a derived notion, but not the main one. -/
def Equivalent (lhs rhs : Block w) : Prop :=
  Refines lhs rhs ∧ Refines rhs lhs

theorem refines_refl (block : Block w) : Refines block block := by
  intro env behavior h
  exact Or.inl h

theorem equivalent_refl (block : Block w) : Equivalent block block := by
  exact ⟨refines_refl block, refines_refl block⟩

end Vir
