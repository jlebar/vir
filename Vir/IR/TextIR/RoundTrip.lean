import Vir.IR.TextIR
import Vir.IR.Validation

/-!
First round-trip facts for the Lean-hosted textual IR.

The eventual goal is a semantic equivalence theorem for valid functions:
`Function -> TextIR -> Function` should preserve program meaning while allowing
IDs and compiler-generated names to change.  The definitions here are a smaller
first step: they make the round-trip operation explicit and prove that a
successful run is witnessed by the exact `TextIR.Function` generated from the
original function.
-/

namespace Vir
namespace TextIR
namespace RoundTrip

def throughTextIR (f : Vir.Function) : Except Error Vir.Function := do
  let text ← TextIR.Function.fromIR f
  text.toIR

def TextRoundTripOf (original result : Vir.Function) : Prop :=
  ∃ text,
    TextIR.Function.fromIR original = Except.ok text ∧
    text.toIR = Except.ok result

def Equivalent (original result : Vir.Function) : Prop :=
  TextRoundTripOf original result

/--
The executable round-trip operation produces a function related to the original
by the current formal round-trip relation.

This is deliberately weaker than the final semantic theorem we want: it records
the witness `TextIR.Function` and gives us a concrete target to strengthen into
an ID-insensitive semantic equivalence proof.
-/
theorem equivalent_of_throughTextIR
    {original result : Vir.Function}
    (h : throughTextIR original = Except.ok result) :
    Equivalent original result := by
  unfold Equivalent TextRoundTripOf
  unfold throughTextIR at h
  cases hText : TextIR.Function.fromIR original with
  | error err =>
      rw [hText] at h
      change Except.error err = Except.ok result at h
      cases h
  | ok text =>
      rw [hText] at h
      change text.toIR = Except.ok result at h
      refine ⟨text, rfl, ?_⟩
      exact h

theorem throughTextIR_of_equivalent
    {original result : Vir.Function}
    (h : Equivalent original result) :
    throughTextIR original = Except.ok result := by
  unfold Equivalent TextRoundTripOf at h
  rcases h with ⟨text, hText, hIR⟩
  unfold throughTextIR
  rw [hText]
  change text.toIR = Except.ok result
  exact hIR

theorem throughTextIR_ok_iff_equivalent
    (original result : Vir.Function) :
    throughTextIR original = Except.ok result ↔ Equivalent original result :=
  ⟨equivalent_of_throughTextIR, throughTextIR_of_equivalent⟩

theorem valid_equivalent_of_throughTextIR
    {original result : Vir.Function} {instrDomTree : InstrDomTree}
    (_hValid : original.IsOk instrDomTree)
    (h : throughTextIR original = Except.ok result) :
    Equivalent original result :=
  equivalent_of_throughTextIR h

/--
A stronger ID-insensitive target: two functions have the same canonical textual
view.  Proving `SameCanonicalText original result` for valid round-trips is the
next useful milestone; after that we can replace or refine this with a direct
semantic equivalence relation.
-/
def SameCanonicalText (left right : Vir.Function) : Prop :=
  TextIR.Function.fromIR left = TextIR.Function.fromIR right

end RoundTrip
end TextIR
end Vir
