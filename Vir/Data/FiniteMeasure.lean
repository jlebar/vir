import Vir.Data.Digraph
import Std.Tactic

/-!
Reusable lemmas for terminating fixed-point iterations over finite key sets.
-/

namespace List

theorem length_filter_lt_of_beq_false {α : Type} [BEq α] [LawfulBEq α]
    {p : α → Bool} {items : List α}
    (h : (items == items.filter p) ≠ true) :
    (items.filter p).length < items.length := by
  apply Nat.lt_of_le_of_ne (List.length_filter_le p items)
  intro hlen
  apply h
  rw [beq_iff_eq, eq_comm, List.filter_eq_self]
  exact List.length_filter_eq_length_iff.mp hlen

end List

namespace Vir.Data

def finiteMeasure (keys : List κ) (valueAt : σ → κ → β)
    (measure : β → Nat) (state : σ) : Nat :=
  match keys with
  | [] => 0
  | key :: rest =>
      measure (valueAt state key) + finiteMeasure rest valueAt measure state

theorem finiteMeasure_le_of_forall_le (keys : List κ)
    (valueAt : σ → κ → β) (measure : β → Nat) (state next : σ)
    (nonincreasing :
      ∀ key, key ∈ keys → measure (valueAt next key) ≤ measure (valueAt state key)) :
    finiteMeasure keys valueAt measure next ≤ finiteMeasure keys valueAt measure state := by
  induction keys with
  | nil =>
    simp [finiteMeasure]
  | cons key rest ih =>
    have hkey : measure (valueAt next key) ≤ measure (valueAt state key) := by
      exact nonincreasing key (by simp)
    have hrest : finiteMeasure rest valueAt measure next ≤
        finiteMeasure rest valueAt measure state := by
      apply ih
      intro restKey hmem
      exact nonincreasing restKey (by simp [hmem])
    simp [finiteMeasure]
    omega

theorem finiteMeasure_lt_of_all_beq_false {β : Type} [BEq β] [LawfulBEq β]
    (keys : List κ) (valueAt : σ → κ → β) (measure : β → Nat)
    (state next : σ)
    (nonincreasing :
      ∀ key, key ∈ keys → measure (valueAt next key) ≤ measure (valueAt state key))
    (decreases :
      ∀ key,
        key ∈ keys →
        (valueAt state key == valueAt next key) ≠ true →
        measure (valueAt next key) < measure (valueAt state key))
    (changed :
      (keys.all fun key => valueAt state key == valueAt next key) ≠ true) :
    finiteMeasure keys valueAt measure next < finiteMeasure keys valueAt measure state := by
  induction keys with
  | nil =>
    simp at changed
  | cons key rest ih =>
    by_cases hkey : (valueAt state key == valueAt next key) = true
    · have hrestChanged :
          (rest.all fun key => valueAt state key == valueAt next key) ≠ true := by
        intro hrest
        apply changed
        simp [List.all, hkey, hrest]
      have hrestLt :
          finiteMeasure rest valueAt measure next <
            finiteMeasure rest valueAt measure state := by
        apply ih
        · intro restKey hmem
          exact nonincreasing restKey (by simp [hmem])
        · intro restKey hmem hchanged
          exact decreases restKey (by simp [hmem]) hchanged
        · exact hrestChanged
      have hkeyEq : valueAt state key = valueAt next key := by
        exact beq_iff_eq.mp hkey
      simp [finiteMeasure, hkeyEq]
      omega
    · have hkeyLt :
          measure (valueAt next key) < measure (valueAt state key) := by
        exact decreases key (by simp) hkey
      have hrestLe :
          finiteMeasure rest valueAt measure next ≤
            finiteMeasure rest valueAt measure state := by
        apply finiteMeasure_le_of_forall_le
        intro restKey hmem
        exact nonincreasing restKey (by simp [hmem])
      simp [finiteMeasure]
      omega

/--
Run a fixed-point iteration whose termination measure is the sum of finite
per-key measures. The caller proves only the pointwise facts: every key's value
measure is non-increasing, and if a key changes then that key's value measure
strictly decreases.
-/
def Digraph.fixedPointByFiniteMeasure [Id α] {β : Type} [BEq β] [LawfulBEq β]
    (g : Digraph α) (keys : List κ) (initial : σ) (step : σ → σ)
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
  g.fixedPointByMeasureState
    (initial := initial)
    (step := step)
    (stateEq := fun state next => keys.all fun key => valueAt state key == valueAt next key)
    (measure := finiteMeasure keys valueAt measureValue)
    (invariant := fun _ => True)
    (initialInvariant := True.intro)
    (preservesInvariant := fun _ _ => True.intro)
    (decreases := fun state _ changed =>
      finiteMeasure_lt_of_all_beq_false keys valueAt measureValue state (step state)
        (nonincreasing state)
        (decreases state)
        changed)

/--
Specialization of `fixedPointByFiniteMeasure` for states whose per-key values
are lists and whose step filters each list. This captures the common
finite-descending-set pattern directly: a filtered list never grows, and if it
changes, its length strictly decreases.
-/
def Digraph.fixedPointByListFilter [Id α] {β : Type} [BEq β] [LawfulBEq β]
    (g : Digraph α) (keys : List κ) (initial : κ → List β)
    (keep : (κ → List β) → κ → β → Bool) :
    { state : κ → List β //
      (keys.all fun key => state key == (state key).filter (keep state key)) = true } :=
  g.fixedPointByFiniteMeasure
    (keys := keys)
    (initial := initial)
    (step := fun state key => (state key).filter (keep state key))
    (valueAt := fun state key => state key)
    (measureValue := List.length)
    (nonincreasing := fun _ _ _ => List.length_filter_le _ _)
    (decreases := fun _ _ _ hchanged => List.length_filter_lt_of_beq_false hchanged)

end Vir.Data
