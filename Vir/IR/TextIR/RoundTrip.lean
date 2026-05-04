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

theorem instr_mapM_exists_of_block_isOk
    {f : Vir.Function} {block : Vir.Block}
    (h : block.IsOk f) :
    ∃ instrs : List Vir.Instr, block.instrs.toList.mapM f.instr? = some instrs := by
  unfold Vir.Block.IsOk at h
  rcases h with ⟨ok, hres, _hok⟩
  cases hmap : block.instrs.toList.mapM f.instr? with
  | none => simp [hmap] at hres
  | some instrs => exact ⟨instrs, rfl⟩

theorem all_instr_exists_of_mapM_some
    {ids : List ValId} {f : Vir.Function} {instrs : List Vir.Instr}
    (h : ids.mapM f.instr? = some instrs) :
    ∀ id ∈ ids, ∃ instr, f.instr? id = some instr := by
  induction ids generalizing instrs with
  | nil => simp
  | cons head rest ih =>
      intro id hid
      rw [List.mapM_cons] at h
      cases hHead : f.instr? head with
      | none => simp [hHead] at h
      | some headInstr =>
          cases hRest : rest.mapM f.instr? with
          | none => simp [hHead, hRest] at h
          | some restInstrs =>
              simp [hHead, hRest] at h
              subst h
              simp at hid
              cases hid with
              | inl hidHead =>
                  subst hidHead
                  exact ⟨headInstr, hHead⟩
              | inr hidRest =>
                  exact ih hRest id hidRest

theorem instrsFromIR_exists_of_all_instrs
    {ids : List ValId} {names : NameEnv} {f : Vir.Function}
    (h : ∀ id ∈ ids, ∃ instr, f.instr? id = some instr) :
    ∃ textInstrs, instrsFromIR names f ids = Except.ok textInstrs := by
  induction ids with
  | nil => exact ⟨[], rfl⟩
  | cons id rest ih =>
      rcases h id (by simp) with ⟨instr, hInstr⟩
      have hRest : ∀ restId ∈ rest, ∃ instr, f.instr? restId = some instr := by
        intro restId hMem
        exact h restId (by simp [hMem])
      rcases ih hRest with ⟨textRest, hTextRest⟩
      refine ⟨Instr.fromIR names f id instr :: textRest, ?_⟩
      rw [instrsFromIR, hInstr, hTextRest]
      rfl

theorem block_fromIR_exists_of_isOk
    {f : Vir.Function} {id : BlockId} {block : Vir.Block} {names : NameEnv}
    (h : block.IsOk f) :
    ∃ textBlock, TextIR.Block.fromIR names f id block = Except.ok textBlock := by
  rcases instr_mapM_exists_of_block_isOk h with ⟨instrs, hmap⟩
  have hAll := all_instr_exists_of_mapM_some hmap
  rcases instrsFromIR_exists_of_all_instrs (names := names) (f := f) hAll with
    ⟨textInstrs, hTextInstrs⟩
  refine ⟨{ name := blockName id, instrs := textInstrs }, ?_⟩
  rw [TextIR.Block.fromIR, hTextInstrs]
  rfl

theorem blocksFromIR_exists_of_all_blocks
    {entries : List (Nat × Vir.Block)} {names : NameEnv} {f : Vir.Function}
    (h : ∀ entry ∈ entries, entry.2.IsOk f) :
    ∃ textBlocks, blocksFromIR names f entries = Except.ok textBlocks := by
  induction entries with
  | nil => exact ⟨[], rfl⟩
  | cons entry rest ih =>
      have hBlock : entry.2.IsOk f := h entry (by simp)
      have hRest : ∀ restEntry ∈ rest, restEntry.2.IsOk f := by
        intro restEntry hMem
        exact h restEntry (by simp [hMem])
      rcases block_fromIR_exists_of_isOk (names := names) (id := ⟨entry.1⟩) hBlock with
        ⟨textBlock, hTextBlock⟩
      rcases ih hRest with ⟨textRest, hTextRest⟩
      refine ⟨textBlock :: textRest, ?_⟩
      rw [blocksFromIR, hTextBlock, hTextRest]
      rfl

theorem some_mem_of_mem_indexedSomesFrom
    {α : Type} {next : Nat} {items : List (Option α)} {entry : Nat × α}
    (h : entry ∈ indexedSomesFrom next items) :
    some entry.2 ∈ items := by
  induction items generalizing next with
  | nil => simp [indexedSomesFrom] at h
  | cons item rest ih =>
      cases item with
      | none =>
          simp [indexedSomesFrom] at h
          have hRest : some entry.2 ∈ rest := ih h
          simpa using hRest
      | some value =>
          simp [indexedSomesFrom] at h
          cases h with
          | inl hHead =>
              subst hHead
              simp
          | inr hRest =>
              have hRestMem : some entry.2 ∈ rest := ih hRest
              simp [hRestMem]

theorem some_mem_of_mem_indexedSomes
    {α : Type} {items : Array (Option α)} {entry : Nat × α}
    (h : entry ∈ indexedSomes items) :
    some entry.2 ∈ items.toList :=
  some_mem_of_mem_indexedSomesFrom h

theorem mem_indexedSomesFrom_of_get?_eq_some
    {α : Type} {items : List (Option α)} {value : α} :
    ∀ (start index : Nat), items[index]? = some (some value) →
      (start + index, value) ∈ indexedSomesFrom start items := by
  induction items with
  | nil =>
      intro _ index h
      cases index <;> simp at h
  | cons item rest ih =>
      intro start index h
      cases index with
      | zero =>
          cases item with
          | none => simp at h
          | some head =>
              simp at h
              subst h
              simp [indexedSomesFrom]
      | succ index =>
          have hRest : (start + 1 + index, value) ∈ indexedSomesFrom (start + 1) rest := by
            apply ih (start + 1) index
            simpa using h
          have hEq : start + (index + 1) = start + 1 + index := by
            rw [Nat.add_assoc, Nat.add_comm index 1, ← Nat.add_assoc]
          cases item with
          | none =>
              simp [indexedSomesFrom]
              simpa [hEq] using hRest
          | some _ =>
              rw [indexedSomesFrom]
              exact List.Mem.tail _ (by simpa [hEq] using hRest)

theorem getElem?_eq_some_of_getD_eq_some
    {α : Type} {items : Array (Option α)} {index : Nat} {value : α}
    (h : items.getD index none = some value) :
    items[index]? = some (some value) := by
  by_cases hlt : index < items.size
  · have hgetD : items.getD index none = items[index] := by
      simp [Array.getD, hlt]
    rw [hgetD] at h
    rw [Array.getElem?_eq_some_iff]
    exact ⟨hlt, h⟩
  · have hgetD : items.getD index none = none := by
      simp [Array.getD, hlt]
    rw [hgetD] at h
    cases h

theorem mem_indexedSomes_of_getD_eq_some
    {α : Type} {items : Array (Option α)} {index : Nat} {value : α}
    (h : items.getD index none = some value) :
    (index, value) ∈ indexedSomes items := by
  have hGet : items[index]? = some (some value) :=
    getElem?_eq_some_of_getD_eq_some h
  unfold indexedSomes
  have hMem :=
    mem_indexedSomesFrom_of_get?_eq_some (items := items.toList) (value := value) 0 index
      (by simpa [Array.getElem?_toList] using hGet)
  simpa using hMem

theorem block_mem_of_blockIdOk
    {f : Vir.Function} {id : BlockId}
    (h : f.validationCtx.blockIdOk id) :
    ∃ block, (id.toNat, block) ∈ indexedSomes f.blocks := by
  unfold ValidationCtx.blockIdOk at h
  unfold Function.validationCtx Function.block? at h
  cases hBlock : f.blocks.getD id.toNat none with
  | none => simp [hBlock] at h
  | some block =>
      exact ⟨block, mem_indexedSomes_of_getD_eq_some hBlock⟩

theorem br_target_mem_of_isOk
    {f : Vir.Function} {instr : BrInstr}
    (h : InstrClass.IsOkImpl instr f.validationCtx) :
    ∃ block, (instr.target.toNat, block) ∈ indexedSomes f.blocks :=
  block_mem_of_blockIdOk h

theorem switch_default_mem_of_isOk
    {f : Vir.Function} {instr : SwitchInstr}
    (h : InstrClass.IsOkImpl instr f.validationCtx) :
    ∃ block, (instr.defaultTarget.toNat, block) ∈ indexedSomes f.blocks :=
  block_mem_of_blockIdOk h.2.1

theorem switch_target_mem_of_isOk
    {f : Vir.Function} {instr : SwitchInstr} {pair : ValId × BlockId}
    (h : InstrClass.IsOkImpl instr f.validationCtx)
    (hMem : pair ∈ instr.targets) :
    ∃ block, (pair.2.toNat, block) ∈ indexedSomes f.blocks := by
  have hPair := h.2.2 pair hMem
  exact block_mem_of_blockIdOk hPair.2

theorem indexed_blocks_ok_of_valid
    {f : Vir.Function} {instrDomTree : InstrDomTree}
    (hValid : f.IsOk instrDomTree) :
    ∀ entry ∈ indexedSomes f.blocks, entry.2.IsOk f := by
  intro entry hMem
  unfold Vir.Function.IsOk at hValid
  rcases hValid with ⟨_, _, _, _, _, _, _, hBlocks⟩
  have hSomeList : some entry.2 ∈ f.blocks.toList :=
    some_mem_of_mem_indexedSomes hMem
  have hSome : some entry.2 ∈ f.blocks := Array.mem_toList_iff.mp hSomeList
  exact hBlocks (some entry.2) hSome

theorem function_fromIR_exists_of_indexed_blocks_ok
    {f : Vir.Function}
    (h : ∀ entry ∈ indexedSomes f.blocks, entry.2.IsOk f) :
    ∃ text, TextIR.Function.fromIR f = Except.ok text := by
  let names := Function.nameEnvFromIR f
  let params := indexedFrom 0 f.paramTys |>.map fun entry =>
    ({ name := names.paramName? entry.1 |>.getD (fallbackParamName entry.1), ty := entry.2 } :
      Param)
  rcases blocksFromIR_exists_of_all_blocks (names := names) (f := f) h with
    ⟨textBlocks, hBlocks⟩
  let mkText : List Block → TextIR.Function := fun blocks => {
    name := f.name
    params := params
    returnTy := f.returnTy
    consts := []
    blocks := blocks
  }
  let text := mkText textBlocks
  refine ⟨text, ?_⟩
  unfold TextIR.Function.fromIR
  change (do
    let blocks ← blocksFromIR names f (indexedSomes f.blocks)
    pure (mkText blocks)) = Except.ok text
  rw [hBlocks]
  change Except.ok text = Except.ok text
  rfl

theorem function_fromIR_exists_of_valid
    {f : Vir.Function} {instrDomTree : InstrDomTree}
    (hValid : f.IsOk instrDomTree) :
    ∃ text, TextIR.Function.fromIR f = Except.ok text :=
  function_fromIR_exists_of_indexed_blocks_ok (indexed_blocks_ok_of_valid hValid)

end RoundTrip
end TextIR
end Vir
