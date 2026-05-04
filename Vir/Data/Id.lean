import Init.Data.Order.Ord

/-!
Type-safe natural-number IDs.
-/

namespace Vir.Data

structure Id (tag : Type) where
  toNat : Nat

namespace Id

def fromNat (n : Nat) : Id tag :=
  ⟨n⟩

instance : Ord (Id tag) where
  compare := compareOn (fun id => id.toNat)

instance : Std.TransOrd (Id tag) :=
  inferInstanceAs <| Std.TransCmp (compareOn (fun id : Id tag => id.toNat))

instance : Std.LawfulEqCmp (compare : Id tag → Id tag → Ordering) where
  eq_of_compare := by
    intro left right h
    cases left with
    | mk leftNat =>
      cases right with
      | mk rightNat =>
        simp [compare, Ord.compare, compareOn] at h
        exact congrArg Id.mk (Nat.compare_eq_eq.mp h)

instance : DecidableEq (Id tag)
  | ⟨left⟩, ⟨right⟩ =>
      match Nat.decEq left right with
      | isTrue h =>
          isTrue (by
            cases h
            rfl)
      | isFalse h =>
          isFalse (by
            intro idsEq
            cases idsEq
            exact h rfl)

instance : BEq (Id tag) where
  beq left right := left.toNat == right.toNat

instance : LawfulBEq (Id tag) where
  rfl := by
    intro id
    cases id
    simp [BEq.beq]
  eq_of_beq := by
    intro left right h
    cases left with
    | mk leftNat =>
      cases right with
      | mk rightNat =>
        simp [BEq.beq] at h
        cases h
        rfl

instance : Repr (Id tag) where
  reprPrec id prec := reprPrec id.toNat prec

end Id

end Vir.Data
