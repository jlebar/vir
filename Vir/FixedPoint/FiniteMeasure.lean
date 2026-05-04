import Vir.FixedPoint
import Vir.Data.FiniteMeasure
import Std.Data.ExtTreeSet.Lemmas

open Std (ExtTreeSet)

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

/--
Run a fixed-point iteration over a finite set of keys when each per-key value
is itself a finite set and each step filters that set.
-/
def bySetFilter {β : Type} {cmp : β → β → Ordering}
    {κcmp : κ → κ → Ordering} [Std.TransCmp κcmp]
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (keys : ExtTreeSet κ κcmp) (initial : κ → ExtTreeSet β cmp)
    (keep : (κ → ExtTreeSet β cmp) → κ → β → Bool) :
    { state : κ → ExtTreeSet β cmp //
      (keys.foldl
        (fun stable key => stable && (state key == (state key).filter (keep state key)))
        true) = true } :=
  byMeasureState
    (initial := initial)
    (step := fun state key => (state key).filter (keep state key))
    (stateEq := fun state next =>
      keys.foldl (fun stable key => stable && (state key == next key)) true)
    (measure := fun state =>
      keys.foldl (fun total key => (state key).size + total) 0)
    (invariant := fun _ => True)
    (initialInvariant := True.intro)
    (preservesInvariant := fun _ _ => True.intro)
    (decreases := fun state _ changed => by
      change
        (keys.foldl
          (fun stable key =>
            stable && (state key == (state key).filter (keep state key)))
          true) ≠ true at changed
      change
        keys.foldl
            (fun total key => ((state key).filter (keep state key)).size + total)
            0 <
          keys.foldl (fun total key => (state key).size + total) 0
      rw [Std.ExtTreeSet.foldl_eq_foldl_toList] at changed
      rw [List.foldl_and_true_eq_all] at changed
      rw [Std.ExtTreeSet.foldl_eq_foldl_toList]
      rw [Std.ExtTreeSet.foldl_eq_foldl_toList]
      rw [Data.foldlMeasure_eq_finiteMeasure
        (valueAt := fun state key => state key)
        (measure := ExtTreeSet.size)
        (state := fun key => (state key).filter (keep state key))]
      rw [Data.foldlMeasure_eq_finiteMeasure
        (valueAt := fun state key => state key)
        (measure := ExtTreeSet.size)
        (state := state)]
      exact Data.finiteMeasure_lt_of_all_beq_false _
        (fun state key => state key) ExtTreeSet.size state
        (fun key => (state key).filter (keep state key))
        (fun _ _ => Std.ExtTreeSet.size_filter_le_size)
        (fun _ _ hchanged => Std.ExtTreeSet.size_filter_lt_of_beq_false hchanged)
        changed)

end FixedPoint

end Vir
