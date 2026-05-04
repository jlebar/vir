import Lean
import Vir.IR.Function

/-!
A Lean-hosted textual format for Vir IR.

The intended authoring surface is the `[vir| ... |]` syntax near the bottom of
this file.  It elaborates to `TextIR.Function`, which lowers to the ordinary
table-based `Vir.Function`.
-/

namespace Vir
namespace TextIR

abbrev ValName := String
abbrev BlockName := String

structure Param where
  name : ValName
  ty : Ty
  deriving Repr, DecidableEq

structure ConstDecl where
  name : ValName
  value : Const
  deriving Repr, DecidableEq

structure BinFlags where
  nuw : Bool := false
  nsw : Bool := false
  exact : Bool := false
  disjoint : Bool := false
  deriving Repr, DecidableEq

structure ICmpFlags where
  samesign : Bool := false
  deriving Repr, DecidableEq

mutual

inductive Expr where
  | bin
      (kind : BinInstrKind) (ty : Ty)
      (lhs rhs : Operand) (flags : BinFlags := {})
  | icmp
      (pred : ICmpInstr.Pred) (ty : Ty)
      (lhs rhs : Operand) (flags : ICmpFlags := {})
  deriving Repr, DecidableEq

inductive Operand where
  | ref (name : ValName)
  | const (value : Const)
  | instr (expr : Expr)
  deriving Repr, DecidableEq

end

inductive Instr where
  | assign (name : ValName) (expr : Expr)
  | br (name : ValName) (target : BlockName)
  | switch
      (name : ValName) (value : Operand)
      (defaultTarget : BlockName) (targets : List (Operand × BlockName))
  | ret (name : ValName) (value : Operand)
  deriving Repr, DecidableEq

namespace Instr

def name : Instr → ValName
  | .assign name _ => name
  | .br name _ => name
  | .switch name .. => name
  | .ret name _ => name

end Instr

structure Block where
  name : BlockName
  instrs : List Instr
  deriving Repr, DecidableEq

structure Function where
  name : Option String := none
  params : List Param
  returnTy : Ty
  consts : List ConstDecl
  blocks : List Block
  deriving Repr, DecidableEq

inductive Error where
  | duplicateValName (name : ValName)
  | duplicateBlockName (name : BlockName)
  | unknownVal (name : ValName)
  | unknownBlock (name : BlockName)
  | expectedInstr (id : ValId)
  | recursionLimit
  deriving Repr, DecidableEq

namespace Error

def message : Error → String
  | .duplicateValName name => s!"duplicate value name {repr name}"
  | .duplicateBlockName name => s!"duplicate block name {repr name}"
  | .unknownVal name => s!"unknown value name {repr name}"
  | .unknownBlock name => s!"unknown block name {repr name}"
  | .expectedInstr id => s!"expected instruction value %{id.toNat}"
  | .recursionLimit => "internal recursion limit exceeded"

instance : ToString Error where
  toString := message

end Error

def firstDuplicate? [BEq α] : List α → Option α
  | [] => none
  | x :: xs =>
      if xs.contains x then
        some x
      else
        firstDuplicate? xs

def lookupVal (env : List (ValName × ValId)) (name : ValName) : Except Error ValId :=
  match env.find? (fun entry => entry.1 == name) with
  | some entry => .ok entry.2
  | none => .error (.unknownVal name)

def lookupBlock
    (env : List (BlockName × BlockId)) (name : BlockName) :
    Except Error BlockId :=
  match env.find? (fun entry => entry.1 == name) with
  | some entry => .ok entry.2
  | none => .error (.unknownBlock name)

def enumerateBlockIdsFrom (next : Nat) : List BlockName → List (BlockName × BlockId)
  | [] => []
  | name :: rest => (name, ⟨next⟩) :: enumerateBlockIdsFrom (next + 1) rest

structure LowerState where
  vals : Array (Option Val)
  env : List (ValName × ValId)
  nextAnon : Nat
  deriving Repr, Inhabited

namespace LowerState

def empty : LowerState :=
  { vals := #[], env := [], nextAnon := 0 }

def nextValId (state : LowerState) : ValId :=
  ⟨state.vals.size⟩

def freshAnon (state : LowerState) (blockName : BlockName) : ValName × LowerState :=
  let name := blockName ++ ".tmp." ++ toString state.nextAnon
  (name, { state with nextAnon := state.nextAnon + 1 })

def addVal
    (state : LowerState) (name? : Option ValName) (val : Val) :
    Except Error (ValId × LowerState) := do
  match name? with
  | some name =>
      match state.env.find? (fun entry => entry.1 == name) with
      | some entry =>
          let id := entry.2
          if h : id.toNat < state.vals.size then
            match state.vals[id.toNat] with
            | none =>
                pure (id, { state with vals := state.vals.set id.toNat (some val) h })
            | some _ => throw <| Error.duplicateValName name
          else
            throw <| Error.duplicateValName name
      | none =>
          let id := state.nextValId
          pure (id, { state with vals := state.vals.push (some val), env := state.env ++ [(name, id)] })
  | none =>
      let id := state.nextValId
      pure (id, { state with vals := state.vals.push (some val) })

def lookupOrReserveVal
    (state : LowerState) (name : ValName) :
    ValId × LowerState :=
  match state.env.find? (fun entry => entry.1 == name) with
  | some entry => (entry.2, state)
  | none =>
      let id := state.nextValId
      (id, { state with vals := state.vals.push none, env := state.env ++ [(name, id)] })

def firstUnresolvedName? (state : LowerState) : Option ValName :=
  state.env.find? (fun entry => (state.vals.getD entry.2.toNat none).isNone) |>.map Prod.fst

end LowerState

def storedValName? (name : ValName) : Option String :=
  if Vir.Function.isNumericName name then none else some name

def addParamsFrom :
    Nat → LowerState → List Param → Except Error LowerState
  | _, state, [] => pure state
  | index, state, param :: rest => do
      let (_, state) ← state.addVal (some param.name) (.param index param.ty)
      addParamsFrom (index + 1) state rest

def addParams (state : LowerState) (params : List Param) : Except Error LowerState :=
  addParamsFrom 0 state params

def addConstDecls :
    LowerState → List ConstDecl → Except Error LowerState
  | state, [] => pure state
  | state, decl :: rest => do
      let (_, state) ← state.addVal (some decl.name) (.const decl.value)
      addConstDecls state rest

def Expr.toIR (expr : Expr) (name? : Option ValName) (lhs rhs : ValId) : Vir.Instr :=
  match expr with
  | .bin kind ty _ _ flags =>
      .bin {
        name := name?,
        ty, kind, lhs, rhs,
        nuw := flags.nuw,
        nsw := flags.nsw,
        exact := flags.exact,
        disjoint := flags.disjoint
      }
  | .icmp pred _ _ _ flags =>
      .icmp { name := name?, pred, lhs, rhs, samesign := flags.samesign }

mutual

def Expr.depth : Expr → Nat
  | .bin _ _ lhs rhs _ => lhs.depth + rhs.depth + 1
  | .icmp _ _ lhs rhs _ => lhs.depth + rhs.depth + 1

def Operand.depth : Operand → Nat
  | .ref _ => 0
  | .const _ => 0
  | .instr expr => expr.depth + 1

end

def addExprVal
    (blockName : BlockName) (state : LowerState)
    (name? : Option ValName) (instr : Vir.Instr) :
    Except Error (ValId × LowerState) :=
  let _ := blockName
  state.addVal name? (.instr instr)

mutual

def Operand.lowerWithFuel
    (fuel : Nat) (blockName : BlockName) (blockEnv : List (BlockName × BlockId))
    (state : LowerState) : Operand → Except Error (ValId × LowerState × List ValId)
  | .ref name => do
      let (id, state) := state.lookupOrReserveVal name
      pure (id, state, [])
  | .const value => do
      let (id, state) ← state.addVal none (.const value)
      pure (id, state, [])
  | .instr expr =>
      match fuel with
      | 0 => throw .recursionLimit
      | fuel + 1 => expr.lowerWithFuel fuel blockName blockEnv state none

def Expr.lowerWithFuel
    (fuel : Nat) (blockName : BlockName) (blockEnv : List (BlockName × BlockId))
    (state : LowerState) (name? : Option ValName) (expr : Expr) :
    Except Error (ValId × LowerState × List ValId) :=
  match fuel with
  | 0 => throw .recursionLimit
  | fuel + 1 =>
      match expr with
      | .bin kind ty lhsOperand rhsOperand flags => do
          let (lhs, state, lhsInstrs) ← lhsOperand.lowerWithFuel fuel blockName blockEnv state
          let (rhs, state, rhsInstrs) ← rhsOperand.lowerWithFuel fuel blockName blockEnv state
          let instr := Expr.bin kind ty lhsOperand rhsOperand flags
          let instrName? := name?.bind storedValName?
          let (id, state) ← addExprVal blockName state name? (instr.toIR instrName? lhs rhs)
          pure (id, state, lhsInstrs ++ rhsInstrs ++ [id])
      | .icmp pred ty lhsOperand rhsOperand flags => do
          let (lhs, state, lhsInstrs) ← lhsOperand.lowerWithFuel fuel blockName blockEnv state
          let (rhs, state, rhsInstrs) ← rhsOperand.lowerWithFuel fuel blockName blockEnv state
          let instr := Expr.icmp pred ty lhsOperand rhsOperand flags
          let instrName? := name?.bind storedValName?
          let (id, state) ← addExprVal blockName state name? (instr.toIR instrName? lhs rhs)
          pure (id, state, lhsInstrs ++ rhsInstrs ++ [id])

end

def Operand.lower
    (blockName : BlockName) (blockEnv : List (BlockName × BlockId))
    (state : LowerState) (operand : Operand) :
    Except Error (ValId × LowerState × List ValId) :=
  operand.lowerWithFuel (operand.depth + 1) blockName blockEnv state

def Expr.lower
    (blockName : BlockName) (blockEnv : List (BlockName × BlockId))
    (state : LowerState) (name? : Option ValName) (expr : Expr) :
    Except Error (ValId × LowerState × List ValId) :=
  expr.lowerWithFuel (expr.depth + 1) blockName blockEnv state name?

def Instr.lower
    (blockName : BlockName) (blockEnv : List (BlockName × BlockId))
    (state : LowerState) : Instr → Except Error (LowerState × List ValId)
  | .assign name expr => do
      let (_, state, instrIds) ← expr.lower blockName blockEnv state (some name)
      pure (state, instrIds)
  | .br _ target => do
      let target ← lookupBlock blockEnv target
      let (id, state) ← state.addVal none (.instr (.br { target }))
      pure (state, [id])
  | .switch _ value defaultTarget targets => do
      let (value, state, valueInstrs) ← value.lower blockName blockEnv state
      let defaultTarget ← lookupBlock blockEnv defaultTarget
      let (state, targetPairs, caseInstrs) ←
        targets.foldlM
          (init := (state, [], []))
          (fun (state, pairs, instrs) pair => do
            let (value, state, valueInstrs) ← pair.1.lower blockName blockEnv state
            let target ← lookupBlock blockEnv pair.2
            pure (state, pairs ++ [(value, target)], instrs ++ valueInstrs))
      let (id, state) ← state.addVal none
        (.instr (.switch { value, defaultTarget, targets := targetPairs.toArray }))
      pure (state, valueInstrs ++ caseInstrs ++ [id])
  | .ret _ value => do
      let (value, state, valueInstrs) ← value.lower blockName blockEnv state
      let (id, state) ← state.addVal none (.instr (.ret { value }))
      pure (state, valueInstrs ++ [id])

def Block.lowerInstrs
    (block : Block) (blockEnv : List (BlockName × BlockId)) :
    LowerState → List Instr → Except Error (LowerState × List ValId)
  | state, [] => pure (state, [])
  | state, instr :: rest => do
      let (state, instrIds) ← instr.lower block.name blockEnv state
      let (state, restIds) ← block.lowerInstrs blockEnv state rest
      pure (state, instrIds ++ restIds)

def Block.lower
    (blockEnv : List (BlockName × BlockId))
    (state : LowerState) (block : Block) :
    Except Error (LowerState × Vir.Block) := do
  let (state, instrIds) ← block.lowerInstrs blockEnv state block.instrs
  pure (state, { name := some block.name, instrs := instrIds.toArray })

def lowerBlocks
    (blockEnv : List (BlockName × BlockId)) :
    LowerState → List Block → Except Error (LowerState × List (Option Vir.Block))
  | state, [] => pure (state, [])
  | state, block :: rest => do
      let (state, block) ← block.lower blockEnv state
      let (state, blocks) ← lowerBlocks blockEnv state rest
      pure (state, some block :: blocks)

def Function.blockNames (f : Function) : List BlockName :=
  f.blocks.map Block.name

def Function.toIR (f : Function) : Except Error Vir.Function := do
  if let some name := firstDuplicate? f.blockNames then
    throw <| .duplicateBlockName name
  let blockEnv := enumerateBlockIdsFrom 0 f.blockNames
  let state ← addParams LowerState.empty f.params
  let state ← addConstDecls state f.consts
  let (state, blocks) ← lowerBlocks blockEnv state f.blocks
  if let some name := state.firstUnresolvedName? then
    throw <| .unknownVal name
  pure {
    name := f.name
    paramTys := f.params.map Param.ty
    paramNames := f.params.map fun param => storedValName? param.name
    returnTy := f.returnTy
    blocks := blocks.toArray
    vals := state.vals
  }

def Function.toFunction (f : Function) : Except Error Vir.Function :=
  f.toIR

def idName (namePrefix : String) (id : Nat) : String :=
  s!"{namePrefix}{id}"

def fallbackParamName (index : Nat) : ValName :=
  toString index

def fallbackInstrName (id : ValId) : ValName :=
  toString id.toNat

def blockName (id : BlockId) : BlockName :=
  idName "bb" id.toNat

def indexedSomesFrom (next : Nat) : List (Option α) → List (Nat × α)
  | [] => []
  | none :: rest => indexedSomesFrom (next + 1) rest
  | some value :: rest => (next, value) :: indexedSomesFrom (next + 1) rest

def indexedSomes (array : Array (Option α)) : List (Nat × α) :=
  indexedSomesFrom 0 array.toList

def indexedFrom (next : Nat) : List α → List (Nat × α)
  | [] => []
  | value :: rest => (next, value) :: indexedFrom (next + 1) rest

def freshNumericNameWithFuel (fuel : Nat) (used : List String) (next : Nat) :
    String :=
  match fuel with
  | 0 => toString next
  | fuel + 1 =>
      let name := toString next
      if used.contains name then
        freshNumericNameWithFuel fuel used (next + 1)
      else
        name

def freshNumericName (used : List String) (next : Nat) : String :=
  freshNumericNameWithFuel (used.length + 1) used next

structure NameEnv where
  params : List (Nat × ValName)
  vals : List (ValId × ValName)
  deriving Repr

namespace NameEnv

def paramName? (env : NameEnv) (index : Nat) : Option ValName :=
  match env.params.find? (fun entry => entry.1 == index) with
  | some entry => some entry.2
  | none => none

def valName? (env : NameEnv) (id : ValId) : Option ValName :=
  match env.vals.find? (fun entry => entry.1.toNat == id.toNat) with
  | some entry => some entry.2
  | none => none

end NameEnv

def Function.paramNameEnvFromIR (f : Vir.Function) :
    List (Nat × ValName) × List String :=
  indexedFrom 0 f.paramTys |>.foldl
    (init := ([], []))
    (fun (names, used) entry =>
      let name :=
        match f.paramName? entry.1 with
        | some name => name
        | none => freshNumericName used used.length
      let used := if Vir.Function.isNumericName name then used ++ [name] else used
      (names ++ [(entry.1, name)], used))

def Function.instrNameEnvFromIR (f : Vir.Function) (used : List String) :
    List (ValId × ValName) × List String :=
  indexedSomes f.vals |>.foldl
    (init := ([], used))
    (fun (names, used) entry =>
      match entry.2 with
      | .instr instr =>
          let id : ValId := ⟨entry.1⟩
          let name :=
            match instr.name? with
            | some name => name
            | none => freshNumericName used used.length
          let used := if Vir.Function.isNumericName name then used ++ [name] else used
          (names ++ [(id, name)], used)
      | _ => (names, used))

def Function.nameEnvFromIR (f : Vir.Function) : NameEnv :=
  let (params, used) := Function.paramNameEnvFromIR f
  let (vals, _) := Function.instrNameEnvFromIR f used
  { params, vals }

def Function.valNameFor (names : NameEnv) (f : Vir.Function) (id : ValId) : ValName :=
  match f.val? id with
  | some (.param index _) =>
      match names.paramName? index with
      | some name => name
      | none => fallbackParamName index
  | some (.instr _) =>
      match names.valName? id with
      | some name => name
      | none => fallbackInstrName id
  | _ => fallbackInstrName id

def Function.valTyFor (f : Vir.Function) (id : ValId) : Ty :=
  match f.val? id with
  | some val => val.ty
  | none => Ty.void

def Function.operandFor (names : NameEnv) (f : Vir.Function) (id : ValId) : Operand :=
  match f.val? id with
  | some (.const c) => .const c
  | _ => .ref (Function.valNameFor names f id)

def Function.blockNameFor (id : BlockId) : BlockName :=
  blockName id

def Instr.fromIR
    (names : NameEnv) (f : Vir.Function) (id : ValId) (instr : Vir.Instr) :
    TextIR.Instr :=
  match instr with
  | .bin instr =>
      .assign (Function.valNameFor names f id) <|
        .bin instr.kind instr.ty
          (Function.operandFor names f instr.lhs) (Function.operandFor names f instr.rhs)
          {
            nuw := instr.nuw,
            nsw := instr.nsw,
            exact := instr.exact,
            disjoint := instr.disjoint
          }
  | .icmp instr =>
      .assign (Function.valNameFor names f id) <|
        .icmp instr.pred (Function.valTyFor f instr.lhs)
          (Function.operandFor names f instr.lhs) (Function.operandFor names f instr.rhs)
          { samesign := instr.samesign }
  | .br instr =>
      .br (Function.valNameFor names f id) (Function.blockNameFor instr.target)
  | .switch instr =>
      .switch (Function.valNameFor names f id) (Function.operandFor names f instr.value)
        (Function.blockNameFor instr.defaultTarget)
        (instr.targets.toList.map fun pair =>
          (Function.operandFor names f pair.1, Function.blockNameFor pair.2))
  | .ret instr =>
      .ret (Function.valNameFor names f id) (Function.operandFor names f instr.value)

def instrsFromIR (names : NameEnv) (f : Vir.Function) : List ValId → Except Error (List Instr)
  | [] => pure []
  | instrId :: rest => do
      let instr ←
        match f.instr? instrId with
        | some instr => pure instr
        | none => throw <| .expectedInstr instrId
      let instrs ← instrsFromIR names f rest
      pure <| Instr.fromIR names f instrId instr :: instrs

def Block.fromIR
    (names : NameEnv) (f : Vir.Function) (id : BlockId) (block : Vir.Block) :
    Except Error TextIR.Block := do
  let instrs ← instrsFromIR names f block.instrs.toList
  pure { name := blockName id, instrs }

def blocksFromIR
    (names : NameEnv) (f : Vir.Function) : List (Nat × Vir.Block) →
    Except Error (List TextIR.Block)
  | [] => pure []
  | entry :: rest => do
      let block ← Block.fromIR names f ⟨entry.1⟩ entry.2
      let blocks ← blocksFromIR names f rest
      pure <| block :: blocks

def Function.fromIR (f : Vir.Function) : Except Error TextIR.Function := do
  let names := Function.nameEnvFromIR f
  let params := indexedFrom 0 f.paramTys |>.map fun entry =>
    { name := names.paramName? entry.1 |>.getD (fallbackParamName entry.1), ty := entry.2 }
  let blocks ← blocksFromIR names f (indexedSomes f.blocks)
  pure { name := f.name, params, returnTy := f.returnTy, consts := [], blocks }

def Function.fromFunction (f : Vir.Function) : Except Error TextIR.Function :=
  Function.fromIR f

def join (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ join sep xs

def tyToText : Ty → String
  | .void => "void"
  | .int width => s!"i{width}"

def valRefToText (name : ValName) : String :=
  "%" ++ name

def blockRefToText (name : BlockName) : String :=
  "^" ++ name

def constToText : Const → String
  | .int (width := width) bits => s!"i{width} {bits.toNat}"
  | .poison ty => s!"poison {tyToText ty}"
  | .void => "void"

def constDeclToText (decl : ConstDecl) : String :=
  s!"const {valRefToText decl.name} = {constToText decl.value};"

def binKindToText : BinInstrKind → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .and => "and"
  | .or => "or"
  | .xor => "xor"
  | .shl => "shl"
  | .lshr => "lshr"
  | .ashr => "ashr"

def icmpPredToText : ICmpInstr.Pred → String
  | .eq => "eq"
  | .ne => "ne"
  | .ugt => "ugt"
  | .uge => "uge"
  | .ult => "ult"
  | .ule => "ule"
  | .sgt => "sgt"
  | .sge => "sge"
  | .slt => "slt"
  | .sle => "sle"

def binFlagsToText (flags : BinFlags) : String :=
  let flags :=
    (if flags.nuw then ["nuw"] else []) ++
    (if flags.nsw then ["nsw"] else []) ++
    (if flags.exact then ["exact"] else []) ++
    (if flags.disjoint then ["disjoint"] else [])
  if flags.isEmpty then "" else " " ++ join " " flags

def icmpFlagsToText (flags : ICmpFlags) : String :=
  if flags.samesign then " samesign" else ""

mutual

def Expr.toText : Expr → String
  | .bin kind ty lhs rhs flags =>
      let flagPrefix := if binFlagsToText flags = "" then "" else "flagged "
      s!"{flagPrefix}{binKindToText kind}{binFlagsToText flags} " ++
      s!"{tyToText ty} {lhs.toText}, {rhs.toText}"
  | .icmp pred ty lhs rhs flags =>
      let flagPrefix := if flags.samesign then "flagged " else ""
      s!"{flagPrefix}icmp{icmpFlagsToText flags} " ++
      s!"{icmpPredToText pred} {tyToText ty} {lhs.toText}, {rhs.toText}"

def Operand.toText : Operand → String
  | .ref name => valRefToText name
  | .const value => constToText value
  | .instr expr => "(" ++ expr.toText ++ ")"

end

def switchCaseToText (pair : Operand × BlockName) : String :=
  s!"{pair.1.toText} => {blockRefToText pair.2}"

def binFlagsBeforeType (flags : BinFlags) : String :=
  let flags :=
    (if flags.nuw then ["nuw"] else []) ++
    (if flags.nsw then ["nsw"] else []) ++
    (if flags.exact then ["exact"] else []) ++
    (if flags.disjoint then ["disjoint"] else [])
  if flags.isEmpty then "" else " " ++ join " " flags

def Instr.toText : Instr → String
  | .assign name (.bin kind ty lhs rhs flags) =>
      let flagPrefix := if binFlagsBeforeType flags = "" then "" else "flagged "
      s!"{flagPrefix}{valRefToText name} = {binKindToText kind}{binFlagsBeforeType flags} " ++
      s!"{tyToText ty} {lhs.toText}, {rhs.toText};"
  | .assign name (.icmp pred ty lhs rhs flags) =>
      let flagPrefix := if flags.samesign then "flagged " else ""
      s!"{flagPrefix}{valRefToText name} = icmp{icmpFlagsToText flags} " ++
      s!"{icmpPredToText pred} {tyToText ty} {lhs.toText}, {rhs.toText};"
  | .br _ target =>
      s!"br {blockRefToText target};"
  | .switch _ value defaultTarget targets =>
      s!"switch {value.toText}, {blockRefToText defaultTarget} " ++
      "[" ++ join ", " (targets.map switchCaseToText) ++ "];"
  | .ret _ value =>
      s!"ret {value.toText};"

def Block.toText (block : Block) : String :=
  blockRefToText block.name ++ ":\n" ++
  join "\n" (block.instrs.map fun instr => "    " ++ instr.toText)

def Param.toText (param : Param) : String :=
  s!"{valRefToText param.name} : {tyToText param.ty}"

def Function.toText (f : Function) : String :=
  "[vir|\n" ++
  "fn" ++ (match f.name with | none => "" | some name => s!" @{name}") ++
  " (" ++ join ", " (f.params.map Param.toText) ++ ") -> " ++
  tyToText f.returnTy ++ " {\n" ++
  join "\n" (f.consts.map fun decl => "  " ++ constDeclToText decl) ++
  (if f.consts.isEmpty then "" else "\n") ++
  join "\n" (f.blocks.map Block.toText) ++ "\n" ++
  "}\n" ++
  "|]"

def Function.toTextFromFunction (f : Vir.Function) : Except Error String := do
  pure <| (← Function.fromFunction f).toText

declare_syntax_cat vir_ty
syntax "void" : vir_ty
syntax "i1" : vir_ty
syntax "i8" : vir_ty
syntax "i16" : vir_ty
syntax "i32" : vir_ty
syntax "i64" : vir_ty

declare_syntax_cat vir_val
syntax "%" ident : vir_val
syntax "%" num : vir_val

declare_syntax_cat vir_block_ref
syntax "^" ident : vir_block_ref

declare_syntax_cat vir_function_name
syntax "@" ident : vir_function_name

declare_syntax_cat vir_param
syntax vir_val ":" vir_ty : vir_param

declare_syntax_cat vir_bin_kind
syntax "add" : vir_bin_kind
syntax "sub" : vir_bin_kind
syntax "mul" : vir_bin_kind
syntax "and" : vir_bin_kind
syntax "or" : vir_bin_kind
syntax "xor" : vir_bin_kind
syntax "shl" : vir_bin_kind
syntax "lshr" : vir_bin_kind
syntax "ashr" : vir_bin_kind

declare_syntax_cat vir_bin_flag
syntax "nuw" : vir_bin_flag
syntax "nsw" : vir_bin_flag
syntax "exact" : vir_bin_flag
syntax "disjoint" : vir_bin_flag

declare_syntax_cat vir_icmp_pred
syntax "eq" : vir_icmp_pred
syntax "ne" : vir_icmp_pred
syntax "ugt" : vir_icmp_pred
syntax "uge" : vir_icmp_pred
syntax "ult" : vir_icmp_pred
syntax "ule" : vir_icmp_pred
syntax "sgt" : vir_icmp_pred
syntax "sge" : vir_icmp_pred
syntax "slt" : vir_icmp_pred
syntax "sle" : vir_icmp_pred

declare_syntax_cat vir_icmp_flag
syntax "samesign" : vir_icmp_flag

declare_syntax_cat vir_expr
declare_syntax_cat vir_operand
syntax vir_bin_kind vir_ty vir_operand "," vir_operand : vir_expr
syntax "icmp" vir_icmp_pred vir_ty vir_operand "," vir_operand : vir_expr
syntax vir_val : vir_operand
syntax vir_ty num : vir_operand
syntax "poison" vir_ty : vir_operand
syntax "void" : vir_operand
syntax "(" vir_expr ")" : vir_operand

declare_syntax_cat vir_switch_case
syntax vir_operand "=>" vir_block_ref : vir_switch_case

declare_syntax_cat vir_const_decl
syntax "const" vir_val "=" vir_ty num ";" : vir_const_decl
syntax "const" vir_val "=" "poison" vir_ty ";" : vir_const_decl
syntax "const" vir_val "=" "void" ";" : vir_const_decl

declare_syntax_cat vir_stmt
syntax "flagged" vir_val "=" vir_bin_kind vir_bin_flag* vir_ty vir_operand "," vir_operand : vir_stmt
syntax "flagged" vir_val "=" "icmp" vir_icmp_flag* vir_icmp_pred vir_ty vir_operand "," vir_operand : vir_stmt
syntax vir_val "=" vir_bin_kind vir_ty vir_operand "," vir_operand : vir_stmt
syntax vir_val "=" "icmp" vir_icmp_pred vir_ty vir_operand "," vir_operand : vir_stmt
syntax "br" vir_block_ref : vir_stmt
syntax "switch" vir_operand "," vir_block_ref "[" vir_switch_case,* "]" : vir_stmt
syntax "ret" vir_operand : vir_stmt

declare_syntax_cat vir_stmt_line
syntax "flagged" vir_val "=" vir_bin_kind vir_bin_flag* vir_ty vir_operand "," vir_operand ";" : vir_stmt_line
syntax "flagged" vir_val "=" "icmp" vir_icmp_flag* vir_icmp_pred vir_ty vir_operand "," vir_operand ";" : vir_stmt_line
syntax vir_stmt ";" : vir_stmt_line

declare_syntax_cat vir_block
syntax vir_block_ref ":" vir_stmt_line* : vir_block

syntax "[vir|" "fn" "(" vir_param,* ")" "->" vir_ty "{" vir_const_decl* vir_block* "}" "|]" : term
syntax "[vir|" "fn" vir_function_name "(" vir_param,* ")" "->" vir_ty "{" vir_const_decl* vir_block* "}" "|]" : term

namespace Macro

open Lean Macro

def strTerm (s : String) : TSyntax `term :=
  Lean.quote s

def natTerm (n : Nat) : TSyntax `term :=
  Lean.quote n

def valNameFrom : Syntax → MacroM String
  | `(vir_val| %$id:ident) => pure id.getId.toString
  | `(vir_val| %$value:num) => pure (toString value.getNat)
  | stx => Macro.throwErrorAt stx "expected value name"

def blockNameFrom : Syntax → MacroM String
  | `(vir_block_ref| ^$id:ident) => pure id.getId.toString
  | stx => Macro.throwErrorAt stx "expected block name"

def functionNameFrom : Syntax → MacroM String
  | `(vir_function_name| @$id:ident) => pure id.getId.toString
  | stx => Macro.throwErrorAt stx "expected function name"

def tyTermAndWidth : Syntax → MacroM (TSyntax `term × Option Nat)
  | `(vir_ty| void) => do pure (← `(Vir.Ty.void), none)
  | `(vir_ty| i1) => do pure (← `(Vir.Ty.i1), some 1)
  | `(vir_ty| i8) => do pure (← `(Vir.Ty.i8), some 8)
  | `(vir_ty| i16) => do pure (← `(Vir.Ty.i16), some 16)
  | `(vir_ty| i32) => do pure (← `(Vir.Ty.i32), some 32)
  | `(vir_ty| i64) => do pure (← `(Vir.Ty.i64), some 64)
  | stx => Macro.throwErrorAt stx "expected Vir type"

def tyTerm (stx : Syntax) : MacroM (TSyntax `term) := do
  pure (← tyTermAndWidth stx).1

def intConstTerm (ty : Syntax) (value : TSyntax `num) : MacroM (TSyntax `term) := do
  let (_, width?) ← tyTermAndWidth ty
  let some width := width?
    | Macro.throwErrorAt ty "integer constant needs an integer type"
  let widthTerm := natTerm width
  let valueTerm := natTerm value.getNat
  `(Vir.Const.int (BitVec.ofNat $widthTerm $valueTerm))

def binKindTerm : Syntax → MacroM (TSyntax `term)
  | `(vir_bin_kind| add) => `(Vir.BinInstrKind.add)
  | `(vir_bin_kind| sub) => `(Vir.BinInstrKind.sub)
  | `(vir_bin_kind| mul) => `(Vir.BinInstrKind.mul)
  | `(vir_bin_kind| and) => `(Vir.BinInstrKind.and)
  | `(vir_bin_kind| or) => `(Vir.BinInstrKind.or)
  | `(vir_bin_kind| xor) => `(Vir.BinInstrKind.xor)
  | `(vir_bin_kind| shl) => `(Vir.BinInstrKind.shl)
  | `(vir_bin_kind| lshr) => `(Vir.BinInstrKind.lshr)
  | `(vir_bin_kind| ashr) => `(Vir.BinInstrKind.ashr)
  | stx => Macro.throwErrorAt stx "expected binary instruction kind"

def icmpPredTerm : Syntax → MacroM (TSyntax `term)
  | `(vir_icmp_pred| eq) => `(Vir.ICmpInstr.Pred.eq)
  | `(vir_icmp_pred| ne) => `(Vir.ICmpInstr.Pred.ne)
  | `(vir_icmp_pred| ugt) => `(Vir.ICmpInstr.Pred.ugt)
  | `(vir_icmp_pred| uge) => `(Vir.ICmpInstr.Pred.uge)
  | `(vir_icmp_pred| ult) => `(Vir.ICmpInstr.Pred.ult)
  | `(vir_icmp_pred| ule) => `(Vir.ICmpInstr.Pred.ule)
  | `(vir_icmp_pred| sgt) => `(Vir.ICmpInstr.Pred.sgt)
  | `(vir_icmp_pred| sge) => `(Vir.ICmpInstr.Pred.sge)
  | `(vir_icmp_pred| slt) => `(Vir.ICmpInstr.Pred.slt)
  | `(vir_icmp_pred| sle) => `(Vir.ICmpInstr.Pred.sle)
  | stx => Macro.throwErrorAt stx "expected icmp predicate"

def binFlagName : Syntax → MacroM String
  | `(vir_bin_flag| nuw) => pure "nuw"
  | `(vir_bin_flag| nsw) => pure "nsw"
  | `(vir_bin_flag| exact) => pure "exact"
  | `(vir_bin_flag| disjoint) => pure "disjoint"
  | stx => Macro.throwErrorAt stx "expected binary instruction flag"

def binFlagsTerm (flagStxs : Array Syntax) : MacroM (TSyntax `term) := do
  let names ← flagStxs.mapM binFlagName
  let hasNuw := Lean.quote (names.contains "nuw")
  let hasNsw := Lean.quote (names.contains "nsw")
  let hasExact := Lean.quote (names.contains "exact")
  let hasDisjoint := Lean.quote (names.contains "disjoint")
  `(Vir.TextIR.BinFlags.mk $hasNuw $hasNsw $hasExact $hasDisjoint)

def icmpFlagName : Syntax → MacroM String
  | `(vir_icmp_flag| samesign) => pure "samesign"
  | stx => Macro.throwErrorAt stx "expected icmp flag"

def icmpFlagsTerm (flagStxs : Array Syntax) : MacroM (TSyntax `term) := do
  let names ← flagStxs.mapM icmpFlagName
  let hasSamesign := Lean.quote (names.contains "samesign")
  `(Vir.TextIR.ICmpFlags.mk $hasSamesign)

def macroFuel : Nat := 1000

mutual

def exprTermWithFuel (fuel : Nat) (stx : Syntax) : MacroM (TSyntax `term) := do
  match fuel with
  | 0 => Macro.throwErrorAt stx "nested expression is too deep"
  | fuel + 1 =>
      match stx with
      | `(vir_expr| $kind:vir_bin_kind $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
          let kindTerm ← binKindTerm kind
          let tyTerm ← tyTerm ty
          let lhsTerm ← operandTermWithFuel fuel lhs
          let rhsTerm ← operandTermWithFuel fuel rhs
          `(Vir.TextIR.Expr.bin $kindTerm $tyTerm $lhsTerm $rhsTerm)
      | `(vir_expr| icmp $pred:vir_icmp_pred $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
          let predTerm ← icmpPredTerm pred
          let tyTerm ← tyTerm ty
          let lhsTerm ← operandTermWithFuel fuel lhs
          let rhsTerm ← operandTermWithFuel fuel rhs
          `(Vir.TextIR.Expr.icmp $predTerm $tyTerm $lhsTerm $rhsTerm)
      | _ => Macro.throwErrorAt stx "expected expression"

def operandTermWithFuel (fuel : Nat) (stx : Syntax) : MacroM (TSyntax `term) := do
  match fuel with
  | 0 => Macro.throwErrorAt stx "nested operand is too deep"
  | fuel + 1 =>
      match stx with
      | `(vir_operand| $name:vir_val) => do
          let nameTerm := strTerm (← valNameFrom name)
          `(Vir.TextIR.Operand.ref $nameTerm)
      | `(vir_operand| $ty:vir_ty $value:num) => do
          let constTerm ← intConstTerm ty value
          `(Vir.TextIR.Operand.const $constTerm)
      | `(vir_operand| poison $ty:vir_ty) => do
          let tyTerm ← tyTerm ty
          `(Vir.TextIR.Operand.const (Vir.Const.poison $tyTerm))
      | `(vir_operand| void) =>
          `(Vir.TextIR.Operand.const Vir.Const.void)
      | `(vir_operand| ($expr:vir_expr)) => do
          let exprTerm ← exprTermWithFuel fuel expr
          `(Vir.TextIR.Operand.instr $exprTerm)
      | _ => Macro.throwErrorAt stx "expected operand"

end

def exprTerm (stx : Syntax) : MacroM (TSyntax `term) :=
  exprTermWithFuel macroFuel stx

def operandTerm (stx : Syntax) : MacroM (TSyntax `term) :=
  operandTermWithFuel macroFuel stx

def paramTerm : Syntax → MacroM (TSyntax `term)
  | `(vir_param| $name:vir_val : $ty:vir_ty) => do
      let nameTerm := strTerm (← valNameFrom name)
      let tyTerm ← tyTerm ty
      `(({ name := $nameTerm, ty := $tyTerm } : Vir.TextIR.Param))
  | stx => Macro.throwErrorAt stx "expected parameter"

def constDeclTerm : Syntax → MacroM (TSyntax `term)
  | `(vir_const_decl| const $name:vir_val = $ty:vir_ty $value:num ;) => do
      let nameTerm := strTerm (← valNameFrom name)
      let valueTerm ← intConstTerm ty value
      `(({ name := $nameTerm, value := $valueTerm } : Vir.TextIR.ConstDecl))
  | `(vir_const_decl| const $name:vir_val = poison $ty:vir_ty ;) => do
      let nameTerm := strTerm (← valNameFrom name)
      let tyTerm ← tyTerm ty
      `(({ name := $nameTerm, value := Vir.Const.poison $tyTerm } : Vir.TextIR.ConstDecl))
  | `(vir_const_decl| const $name:vir_val = void ;) => do
      let nameTerm := strTerm (← valNameFrom name)
      `(({ name := $nameTerm, value := Vir.Const.void } : Vir.TextIR.ConstDecl))
  | stx => Macro.throwErrorAt stx "expected constant declaration"

def switchCaseTerm : Syntax → MacroM (TSyntax `term)
  | `(vir_switch_case| $value:vir_operand => $target:vir_block_ref) => do
      let valueTerm ← operandTerm value
      let targetTerm := strTerm (← blockNameFrom target)
      `(($valueTerm, $targetTerm))
  | stx => Macro.throwErrorAt stx "expected switch case"

def anonInstrName (blockName : String) (index : Nat) : String :=
  blockName ++ ".stmt." ++ toString index

def binAssignTerm
    (dst kind ty lhs rhs : Syntax) (flagsTerm : TSyntax `term) :
    MacroM (TSyntax `term) := do
  let dstTerm := strTerm (← valNameFrom dst)
  let kindTerm ← binKindTerm kind
  let tyTerm ← tyTerm ty
  let lhsTerm ← operandTerm lhs
  let rhsTerm ← operandTerm rhs
  `(Vir.TextIR.Instr.assign $dstTerm
    (Vir.TextIR.Expr.bin $kindTerm $tyTerm $lhsTerm $rhsTerm $flagsTerm))

def icmpAssignTerm
    (dst pred ty lhs rhs : Syntax) (flagsTerm : TSyntax `term) :
    MacroM (TSyntax `term) := do
  let dstTerm := strTerm (← valNameFrom dst)
  let predTerm ← icmpPredTerm pred
  let tyTerm ← tyTerm ty
  let lhsTerm ← operandTerm lhs
  let rhsTerm ← operandTerm rhs
  `(Vir.TextIR.Instr.assign $dstTerm
    (Vir.TextIR.Expr.icmp $predTerm $tyTerm $lhsTerm $rhsTerm $flagsTerm))

def stmtTerm (blockName : String) (index : Nat) : Syntax → MacroM (TSyntax `term)
  | `(vir_stmt| flagged $dst:vir_val = $kind:vir_bin_kind $flags:vir_bin_flag* $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
      binAssignTerm dst kind ty lhs rhs (← binFlagsTerm flags)
  | `(vir_stmt| flagged $dst:vir_val = icmp $flags:vir_icmp_flag* $pred:vir_icmp_pred $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
      icmpAssignTerm dst pred ty lhs rhs (← icmpFlagsTerm flags)
  | `(vir_stmt| $dst:vir_val = $kind:vir_bin_kind $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
      binAssignTerm dst kind ty lhs rhs (← `(Vir.TextIR.BinFlags.mk false false false false))
  | `(vir_stmt| $dst:vir_val = icmp $pred:vir_icmp_pred $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
      icmpAssignTerm dst pred ty lhs rhs (← `(Vir.TextIR.ICmpFlags.mk false))
  | `(vir_stmt| br $target:vir_block_ref) => do
      let nameTerm := strTerm (anonInstrName blockName index)
      let targetTerm := strTerm (← blockNameFrom target)
      `(Vir.TextIR.Instr.br $nameTerm $targetTerm)
  | `(vir_stmt| switch $value:vir_operand, $default:vir_block_ref [$cases:vir_switch_case,*]) => do
      let nameTerm := strTerm (anonInstrName blockName index)
      let valueTerm ← operandTerm value
      let defaultTerm := strTerm (← blockNameFrom default)
      let caseTerms ← cases.getElems.mapM switchCaseTerm
      `(Vir.TextIR.Instr.switch $nameTerm $valueTerm $defaultTerm [$caseTerms,*])
  | `(vir_stmt| ret $value:vir_operand) => do
      let nameTerm := strTerm (anonInstrName blockName index)
      let valueTerm ← operandTerm value
      `(Vir.TextIR.Instr.ret $nameTerm $valueTerm)
  | stx => Macro.throwErrorAt stx "expected instruction"

def stmtLineTerm (blockName : String) (index : Nat) : Syntax → MacroM (TSyntax `term)
  | `(vir_stmt_line| flagged $dst:vir_val = $kind:vir_bin_kind $flags:vir_bin_flag* $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand ;) => do
      binAssignTerm dst kind ty lhs rhs (← binFlagsTerm flags)
  | `(vir_stmt_line| flagged $dst:vir_val = icmp $flags:vir_icmp_flag* $pred:vir_icmp_pred $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand ;) => do
      icmpAssignTerm dst pred ty lhs rhs (← icmpFlagsTerm flags)
  | `(vir_stmt_line| $stmt:vir_stmt ;) => stmtTerm blockName index stmt
  | stx => Macro.throwErrorAt stx "expected instruction line"

def stmtLineTermsFrom (blockName : String) :
    Nat → List Syntax → MacroM (List (TSyntax `term))
  | _, [] => pure []
  | index, line :: rest => do
      let term ← stmtLineTerm blockName index line
      pure <| term :: (← stmtLineTermsFrom blockName (index + 1) rest)

def stmtLineTerms (blockName : String) (lines : Array Syntax) :
    MacroM (Array (TSyntax `term)) := do
  pure (← stmtLineTermsFrom blockName 0 lines.toList).toArray

def blockTerm : Syntax → MacroM (TSyntax `term)
  | `(vir_block| $name:vir_block_ref : $lines:vir_stmt_line*) => do
      let blockName ← blockNameFrom name
      let nameTerm := strTerm blockName
      let instrTerms ← stmtLineTerms blockName lines
      `(({ name := $nameTerm, instrs := [$instrTerms,*] } : Vir.TextIR.Block))
  | stx => Macro.throwErrorAt stx "expected block"

macro_rules
  | `([vir| fn ( $params:vir_param,* ) -> $returnTy:vir_ty {
        $consts:vir_const_decl*
        $blocks:vir_block*
      } |]) => do
      let paramTerms ← params.getElems.mapM paramTerm
      let returnTyTerm ← tyTerm returnTy
      let constTerms ← consts.mapM constDeclTerm
      let blockTerms ← blocks.mapM blockTerm
      `(({
        name := none,
        params := [$paramTerms,*],
        returnTy := $returnTyTerm,
        consts := [$constTerms,*],
        blocks := [$blockTerms,*]
      } : Vir.TextIR.Function))
  | `([vir| fn $name:vir_function_name ( $params:vir_param,* ) -> $returnTy:vir_ty {
        $consts:vir_const_decl*
        $blocks:vir_block*
      } |]) => do
      let nameTerm := strTerm (← functionNameFrom name)
      let paramTerms ← params.getElems.mapM paramTerm
      let returnTyTerm ← tyTerm returnTy
      let constTerms ← consts.mapM constDeclTerm
      let blockTerms ← blocks.mapM blockTerm
      `(({
        name := some $nameTerm,
        params := [$paramTerms,*],
        returnTy := $returnTyTerm,
        consts := [$constTerms,*],
        blocks := [$blockTerms,*]
      } : Vir.TextIR.Function))

end Macro

end TextIR
end Vir
