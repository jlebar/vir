/-!
Generic fixed-point recursion justified by a decreasing natural-number measure.
-/

namespace Vir

namespace FixedPoint

/--
Run `step` until it reaches a stable state. Termination is justified by a
caller-provided measure that strictly decreases on every non-stable step.
-/
def byMeasureState
    (initial : σ) (step : σ → σ) (stateEq : σ → σ → Bool)
    (measure : σ → Nat) (invariant : σ → Prop)
    (initialInvariant : invariant initial)
    (preservesInvariant : ∀ state, invariant state → invariant (step state))
    (decreases :
      ∀ state,
        invariant state →
        stateEq state (step state) ≠ true →
        measure (step state) < measure state) :
    { state : σ // stateEq state (step state) = true } :=
  let next := step initial
  if h : stateEq initial next then
    ⟨initial, h⟩
  else
    byMeasureState
      (initial := next)
      (step := step)
      (stateEq := stateEq)
      (measure := measure)
      (invariant := invariant)
      (initialInvariant := preservesInvariant initial initialInvariant)
      (preservesInvariant := preservesInvariant)
      (decreases := decreases)
termination_by measure initial
decreasing_by
  exact decreases initial initialInvariant h

end FixedPoint

end Vir
