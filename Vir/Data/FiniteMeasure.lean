import Std.Data.ExtTreeSet.Lemmas
import Std.Tactic

/-!
Reusable lemmas for terminating fixed-point iterations over finite key sets.
-/

namespace List

private theorem foldl_and_false (items : List α) (p : α → Bool) :
    items.foldl (fun acc item => acc && p item) false = false := by
  induction items with
  | nil => rfl
  | cons _ _ ih =>
    simp [List.foldl, ih]

theorem foldl_and_true_eq_all (items : List α) (p : α → Bool) :
    items.foldl (fun acc item => acc && p item) true = items.all p := by
  induction items with
  | nil => rfl
  | cons hd tl ih =>
    simp [List.foldl, List.all]
    by_cases hp : p hd = true
    · simp [hp, ih]
    · simp [hp, foldl_and_false]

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

namespace Std.ExtTreeSet

theorem size_filter_lt_of_beq_false {α : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] {p : α → Bool}
    {items : ExtTreeSet α cmp}
    (h : (items == items.filter p) ≠ true) :
    (items.filter p).size < items.size := by
  apply Nat.lt_of_le_of_ne Std.ExtTreeSet.size_filter_le_size
  intro hsize
  apply h
  rw [beq_iff_eq]
  exact Eq.symm
    ((Std.ExtTreeSet.filter_eq_self_iff).mpr
      ((Std.ExtTreeSet.size_filter_eq_size_iff).mp hsize))

end Std.ExtTreeSet

namespace Vir.Data

def finiteMeasure (keys : List κ) (valueAt : σ → κ → β)
    (measure : β → Nat) (state : σ) : Nat :=
  match keys with
  | [] => 0
  | key :: rest =>
      measure (valueAt state key) + finiteMeasure rest valueAt measure state

theorem foldlMeasure_eq_finiteMeasure (keys : List κ)
    (valueAt : σ → κ → β) (measure : β → Nat) (state : σ) :
    keys.foldl (fun total key => measure (valueAt state key) + total) 0 =
      finiteMeasure keys valueAt measure state := by
  suffices
      ∀ init,
        keys.foldl (fun total key => measure (valueAt state key) + total) init =
          finiteMeasure keys valueAt measure state + init by
    simpa using this 0
  intro init
  induction keys generalizing init with
  | nil =>
    simp [finiteMeasure]
  | cons key rest ih =>
    simp [List.foldl, finiteMeasure, ih]
    omega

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

theorem exists_beq_false_of_all_beq_false {β : Type} [BEq β]
    (keys : List κ) (valueAt : σ → κ → β) (state next : σ)
    (changed :
      (keys.all fun key => valueAt state key == valueAt next key) ≠ true) :
    ∃ key, key ∈ keys ∧ (valueAt state key == valueAt next key) ≠ true := by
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
      rcases ih hrestChanged with ⟨changedKey, hmem, hchanged⟩
      exact ⟨changedKey, by simp [hmem], hchanged⟩
    · exact ⟨key, by simp, hkey⟩

theorem finiteMeasure_lt_of_exists_lt
    (keys : List κ) (valueAt : σ → κ → β) (measure : β → Nat)
    (state next : σ)
    (nonincreasing :
      ∀ key, key ∈ keys → measure (valueAt next key) ≤ measure (valueAt state key))
    (decreases :
      ∃ key, key ∈ keys ∧ measure (valueAt next key) < measure (valueAt state key)) :
    finiteMeasure keys valueAt measure next < finiteMeasure keys valueAt measure state := by
  induction keys with
  | nil =>
    rcases decreases with ⟨key, hmem, _⟩
    simp at hmem
  | cons key rest ih =>
    rcases decreases with ⟨changedKey, hmem, hlt⟩
    simp at hmem
    cases hmem with
    | inl hchangedKey =>
      subst hchangedKey
      have hrestLe :
          finiteMeasure rest valueAt measure next ≤
            finiteMeasure rest valueAt measure state := by
        apply finiteMeasure_le_of_forall_le
        intro restKey hmem
        exact nonincreasing restKey (by simp [hmem])
      simp [finiteMeasure]
      omega
    | inr hchangedKeyMem =>
      have hrestLt :
          finiteMeasure rest valueAt measure next <
            finiteMeasure rest valueAt measure state := by
        apply ih
        · intro restKey hmem
          exact nonincreasing restKey (by simp [hmem])
        · exact ⟨changedKey, hchangedKeyMem, hlt⟩
      have hkeyLe : measure (valueAt next key) ≤ measure (valueAt state key) := by
        exact nonincreasing key (by simp)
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
  apply finiteMeasure_lt_of_exists_lt keys valueAt measure state next nonincreasing
  rcases exists_beq_false_of_all_beq_false keys valueAt state next changed with
    ⟨key, hmem, hchanged⟩
  exact ⟨key, hmem, decreases key hmem hchanged⟩

end Vir.Data
