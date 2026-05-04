import Vir.FixedPoint
import Vir.Data.FiniteMeasure

/-!
Fixed-point specializations whose termination measure is a finite sum of
per-key natural-number measures.
-/

namespace Vir

namespace FixedPoint

/--
Run a fixed-point iteration whose termination measure is the sum of finite
per-key measures. The caller proves only the pointwise facts: every key's value
measure is non-increasing, and if a key changes then that key's value measure
strictly decreases.
-/
def byFiniteMeasure {β : Type} [BEq β] [LawfulBEq β]
    (keys : List κ) (initial : σ) (step : σ → σ)
    (valueAt : σ → κ → β) (measureValue : β → Nat)
    (nonincreasing :
      ∀ state key,
        key ∈ keys →
        measureValue (valueAt (step state) key) ≤ measureValue (valueAt state key))
    (decreases :
      ∀ state key,
        key ∈ keys →
        (valueAt state key == valueAt (step state) key) ≠ true →
        measureValue (valueAt (step state) key) < measureValue (valueAt state key)) :
    { state : σ // (keys.all fun key => valueAt state key == valueAt (step state) key) = true } :=
  byMeasureState
    (initial := initial)
    (step := step)
    (stateEq := fun state next => keys.all fun key => valueAt state key == valueAt next key)
    (measure := Data.finiteMeasure keys valueAt measureValue)
    (invariant := fun _ => True)
    (initialInvariant := True.intro)
    (preservesInvariant := fun _ _ => True.intro)
    (decreases := fun state _ changed =>
      Data.finiteMeasure_lt_of_all_beq_false keys valueAt measureValue state (step state)
        (nonincreasing state)
        (decreases state)
        changed)

/--
Specialization of `byFiniteMeasure` for states whose per-key values are lists
and whose step filters each list. This captures the common finite-descending-set
pattern directly: a filtered list never grows, and if it changes, its length
strictly decreases.
-/
def byListFilter {β : Type} [BEq β] [LawfulBEq β]
    (keys : List κ) (initial : κ → List β)
    (keep : (κ → List β) → κ → β → Bool) :
    { state : κ → List β //
      (keys.all fun key => state key == (state key).filter (keep state key)) = true } :=
  byFiniteMeasure
    (keys := keys)
    (initial := initial)
    (step := fun state key => (state key).filter (keep state key))
    (valueAt := fun state key => state key)
    (measureValue := List.length)
    (nonincreasing := fun _ _ _ => List.length_filter_le _ _)
    (decreases := fun _ _ _ hchanged => List.length_filter_lt_of_beq_false hchanged)

end FixedPoint

end Vir
