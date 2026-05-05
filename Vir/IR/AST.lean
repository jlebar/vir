import Lean
import Vir.IR.Function

/-!
AST and concrete-syntax support for Vir IR.

The intended authoring surface is the `[vir| ... |]` syntax near the bottom of
this file.  The parser entrypoints expose `String -> Lean.Syntax -> AST.Function
-> Vir.Function`; rendering keeps `AST.Function`, `Lean.Syntax`, and `String`
as separate stages.
-/

namespace Vir
namespace AST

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
  | syntax (message : String)
  | expectedInstr (id : ValId)
  deriving Repr, DecidableEq

namespace Error

def message : Error → String
  | .syntax message => message
  | .expectedInstr id => s!"expected instruction value %{id.toNat}"

instance : ToString Error where
  toString := message

end Error

def lookupBlock
    (env : List (BlockName × BlockId)) (name : BlockName) :
    Except Error BlockId :=
  match env.find? (fun entry => entry.1 == name) with
  | some entry => .ok entry.2
  | none => .ok ⟨env.length⟩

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
      match state.env.find? (fun entry =>
        entry.1 == name && (state.vals.getD entry.2.toNat none).isNone) with
      | some entry =>
          let id := entry.2
          if h : id.toNat < state.vals.size then
            pure (id, { state with vals := state.vals.set id.toNat (some val) h })
          else
            let id := state.nextValId
            pure (id, { state with vals := state.vals.push (some val), env := (name, id) :: state.env })
      | none =>
          let id := state.nextValId
          pure (id, { state with vals := state.vals.push (some val), env := (name, id) :: state.env })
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

def addExprVal
    (blockName : BlockName) (state : LowerState)
    (name? : Option ValName) (instr : Vir.Instr) :
    Except Error (ValId × LowerState) :=
  let _ := blockName
  state.addVal name? (.instr instr)

mutual

def Operand.lower
    (blockName : BlockName) (blockEnv : List (BlockName × BlockId))
    (state : LowerState) : Operand → Except Error (ValId × LowerState × List ValId)
  | .ref name =>
      let (id, state) := state.lookupOrReserveVal name
      pure (id, state, [])
  | .const value => do
      let (id, state) ← state.addVal none (.const value)
      pure (id, state, [])
  | .instr expr =>
      expr.lower blockName blockEnv state none

def Expr.lower
    (blockName : BlockName) (blockEnv : List (BlockName × BlockId))
    (state : LowerState) (name? : Option ValName) (expr : Expr) :
    Except Error (ValId × LowerState × List ValId) := do
  match expr with
  | .bin kind ty lhsOperand rhsOperand flags =>
      let (lhs, state, lhsInstrs) ← lhsOperand.lower blockName blockEnv state
      let (rhs, state, rhsInstrs) ← rhsOperand.lower blockName blockEnv state
      let instr := Expr.bin kind ty lhsOperand rhsOperand flags
      let instrName? := name?.bind storedValName?
      let (id, state) ← addExprVal blockName state name? (instr.toIR instrName? lhs rhs)
      pure (id, state, lhsInstrs ++ rhsInstrs ++ [id])
  | .icmp pred ty lhsOperand rhsOperand flags =>
      let (lhs, state, lhsInstrs) ← lhsOperand.lower blockName blockEnv state
      let (rhs, state, rhsInstrs) ← rhsOperand.lower blockName blockEnv state
      let instr := Expr.icmp pred ty lhsOperand rhsOperand flags
      let instrName? := name?.bind storedValName?
      let (id, state) ← addExprVal blockName state name? (instr.toIR instrName? lhs rhs)
      pure (id, state, lhsInstrs ++ rhsInstrs ++ [id])

end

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

def exceptGetD [Inhabited α] : Except ε α → α
  | .ok value => value
  | .error _ => default

def Function.toIRRaw (f : Function) : Vir.Function :=
  let blockEnv := enumerateBlockIdsFrom 0 f.blockNames
  let state := exceptGetD <| addParams LowerState.empty f.params
  let state := exceptGetD <| addConstDecls state f.consts
  let (state, blocks) := exceptGetD <| lowerBlocks blockEnv state f.blocks
  {
    name := f.name
    paramTys := f.params.map Param.ty
    paramNames := f.params.map fun param => storedValName? param.name
    returnTy := f.returnTy
    blocks := blocks.toArray
    vals := state.vals
  }

def Function.toIR (f : Function) : Except Error Vir.Function :=
  Except.ok f.toIRRaw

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
  blocks : List (BlockId × BlockName)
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

def blockName? (env : NameEnv) (id : BlockId) : Option BlockName :=
  match env.blocks.find? (fun entry => entry.1.toNat == id.toNat) with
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
  let blocks := indexedSomes f.blocks |>.map fun entry =>
    let id : BlockId := ⟨entry.1⟩
    let name := entry.2.name.getD (blockName id)
    (id, name)
  { params, vals, blocks }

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

def Function.blockNameForEnv (names : NameEnv) (id : BlockId) : BlockName :=
  match names.blockName? id with
  | some name => name
  | none => Function.blockNameFor id

def Instr.fromIR
    (names : NameEnv) (f : Vir.Function) (id : ValId) (instr : Vir.Instr) :
    AST.Instr :=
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
      .br (Function.valNameFor names f id) (Function.blockNameForEnv names instr.target)
  | .switch instr =>
      .switch (Function.valNameFor names f id) (Function.operandFor names f instr.value)
        (Function.blockNameForEnv names instr.defaultTarget)
        (instr.targets.toList.map fun pair =>
          (Function.operandFor names f pair.1, Function.blockNameForEnv names pair.2))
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
    Except Error AST.Block := do
  let instrs ← instrsFromIR names f block.instrs.toList
  pure { name := Function.blockNameForEnv names id, instrs }

def blocksFromIR
    (names : NameEnv) (f : Vir.Function) : List (Nat × Vir.Block) →
    Except Error (List AST.Block)
  | [] => pure []
  | entry :: rest => do
      let block ← Block.fromIR names f ⟨entry.1⟩ entry.2
      let blocks ← blocksFromIR names f rest
      pure <| block :: blocks

def Function.fromIR (f : Vir.Function) : Except Error AST.Function := do
  let names := Function.nameEnvFromIR f
  let params := indexedFrom 0 f.paramTys |>.map fun entry =>
    { name := names.paramName? entry.1 |>.getD (fallbackParamName entry.1), ty := entry.2 }
  let blocks ← blocksFromIR names f (indexedSomes f.blocks)
  pure { name := f.name, params, returnTy := f.returnTy, consts := [], blocks }

def Function.fromFunction (f : Vir.Function) : Except Error AST.Function :=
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

declare_syntax_cat vir_ty
syntax "void" : vir_ty
syntax "i1" : vir_ty
syntax "i8" : vir_ty
syntax "i16" : vir_ty
syntax "i32" : vir_ty
syntax "i64" : vir_ty
syntax ident : vir_ty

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
syntax "flagged" vir_bin_kind vir_bin_flag* vir_ty vir_operand "," vir_operand : vir_expr
syntax "flagged" "icmp" vir_icmp_flag* vir_icmp_pred vir_ty vir_operand "," vir_operand : vir_expr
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

syntax (name := virFunctionAnon) "[vir|" "fn" "(" vir_param,* ")" "->" vir_ty "{" vir_const_decl* vir_block* "}" "|]" : term
syntax (name := virFunctionNamed) "[vir|" "fn" vir_function_name "(" vir_param,* ")" "->" vir_ty "{" vir_const_decl* vir_block* "}" "|]" : term

namespace ConcreteSyntax

open Lean

def syntaxError (message : String) : Except Error α :=
  Except.error (.syntax message)

def valNameFrom : Syntax → Except Error String
  | `(vir_val| %$id:ident) => pure id.getId.toString
  | `(vir_val| %$value:num) => pure (toString value.getNat)
  | _ => syntaxError "expected value name"

def blockNameFrom : Syntax → Except Error String
  | `(vir_block_ref| ^$id:ident) => pure id.getId.toString
  | _ => syntaxError "expected block name"

def functionNameFrom : Syntax → Except Error String
  | `(vir_function_name| @$id:ident) => pure id.getId.toString
  | _ => syntaxError "expected function name"

def tyAndWidthFrom : Syntax → Except Error (Ty × Option Nat)
  | `(vir_ty| void) => pure (.void, none)
  | `(vir_ty| i1) => pure (.i1, some 1)
  | `(vir_ty| i8) => pure (.i8, some 8)
  | `(vir_ty| i16) => pure (.i16, some 16)
  | `(vir_ty| i32) => pure (.i32, some 32)
  | `(vir_ty| i64) => pure (.i64, some 64)
  | `(vir_ty| $id:ident) =>
      match id.getId.toString with
      | "void" => pure (.void, none)
      | name =>
          if name.startsWith "i" then
            match name.drop 1 |>.toNat? with
            | some width => pure (.int width, some width)
            | none => syntaxError "expected integer type width"
          else
            syntaxError "expected Vir type"
  | _ => syntaxError "expected Vir type"

def tyFrom (stx : Syntax) : Except Error Ty := do
  pure (← tyAndWidthFrom stx).1

def intConstFrom (ty : Syntax) (value : TSyntax `num) : Except Error Const := do
  let (_, width?) ← tyAndWidthFrom ty
  let some width := width?
    | syntaxError "integer constant needs an integer type"
  pure (.int (BitVec.ofNat width value.getNat))

def binKindFrom : Syntax → Except Error BinInstrKind
  | `(vir_bin_kind| add) => pure .add
  | `(vir_bin_kind| sub) => pure .sub
  | `(vir_bin_kind| mul) => pure .mul
  | `(vir_bin_kind| and) => pure .and
  | `(vir_bin_kind| or) => pure .or
  | `(vir_bin_kind| xor) => pure .xor
  | `(vir_bin_kind| shl) => pure .shl
  | `(vir_bin_kind| lshr) => pure .lshr
  | `(vir_bin_kind| ashr) => pure .ashr
  | _ => syntaxError "expected binary instruction kind"

def icmpPredFrom : Syntax → Except Error ICmpInstr.Pred
  | `(vir_icmp_pred| eq) => pure .eq
  | `(vir_icmp_pred| ne) => pure .ne
  | `(vir_icmp_pred| ugt) => pure .ugt
  | `(vir_icmp_pred| uge) => pure .uge
  | `(vir_icmp_pred| ult) => pure .ult
  | `(vir_icmp_pred| ule) => pure .ule
  | `(vir_icmp_pred| sgt) => pure .sgt
  | `(vir_icmp_pred| sge) => pure .sge
  | `(vir_icmp_pred| slt) => pure .slt
  | `(vir_icmp_pred| sle) => pure .sle
  | _ => syntaxError "expected icmp predicate"

def binFlagName : Syntax → Except Error String
  | `(vir_bin_flag| nuw) => pure "nuw"
  | `(vir_bin_flag| nsw) => pure "nsw"
  | `(vir_bin_flag| exact) => pure "exact"
  | `(vir_bin_flag| disjoint) => pure "disjoint"
  | _ => syntaxError "expected binary instruction flag"

def binFlagsFrom (flagStxs : Array Syntax) : Except Error BinFlags := do
  let names ← flagStxs.mapM binFlagName
  pure {
    «nuw» := names.contains "nuw",
    «nsw» := names.contains "nsw",
    «exact» := names.contains "exact",
    «disjoint» := names.contains "disjoint"
  }

def icmpFlagName : Syntax → Except Error String
  | `(vir_icmp_flag| samesign) => pure "samesign"
  | _ => syntaxError "expected icmp flag"

def icmpFlagsFrom (flagStxs : Array Syntax) : Except Error ICmpFlags := do
  let names ← flagStxs.mapM icmpFlagName
  pure { «samesign» := names.contains "samesign" }

def syntaxFuel : Nat := 1000

mutual

def exprFromWithFuel (fuel : Nat) (stx : Syntax) : Except Error Expr := do
  match fuel with
  | 0 => syntaxError "nested expression is too deep"
  | fuel + 1 =>
      match stx with
      | `(vir_expr| flagged $kind:vir_bin_kind $flags:vir_bin_flag* $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
          pure <| .bin (← binKindFrom kind) (← tyFrom ty)
            (← operandFromWithFuel fuel lhs) (← operandFromWithFuel fuel rhs)
            (← binFlagsFrom flags)
      | `(vir_expr| flagged icmp $flags:vir_icmp_flag* $pred:vir_icmp_pred $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
          pure <| .icmp (← icmpPredFrom pred) (← tyFrom ty)
            (← operandFromWithFuel fuel lhs) (← operandFromWithFuel fuel rhs)
            (← icmpFlagsFrom flags)
      | `(vir_expr| $kind:vir_bin_kind $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
          pure <| .bin (← binKindFrom kind) (← tyFrom ty)
            (← operandFromWithFuel fuel lhs) (← operandFromWithFuel fuel rhs)
      | `(vir_expr| icmp $pred:vir_icmp_pred $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
          pure <| .icmp (← icmpPredFrom pred) (← tyFrom ty)
            (← operandFromWithFuel fuel lhs) (← operandFromWithFuel fuel rhs)
      | _ => syntaxError "expected expression"

def operandFromWithFuel (fuel : Nat) (stx : Syntax) : Except Error Operand := do
  match fuel with
  | 0 => syntaxError "nested operand is too deep"
  | fuel + 1 =>
      match stx with
      | `(vir_operand| $name:vir_val) => do
          pure <| .ref (← valNameFrom name)
      | `(vir_operand| $ty:vir_ty $value:num) => do
          pure <| .const (← intConstFrom ty value)
      | `(vir_operand| poison $ty:vir_ty) => do
          pure <| .const (.poison (← tyFrom ty))
      | `(vir_operand| void) =>
          pure <| .const .void
      | `(vir_operand| ($expr:vir_expr)) => do
          pure <| .instr (← exprFromWithFuel fuel expr)
      | _ => syntaxError "expected operand"

end

def exprFrom (stx : Syntax) : Except Error Expr :=
  exprFromWithFuel syntaxFuel stx

def operandFrom (stx : Syntax) : Except Error Operand :=
  operandFromWithFuel syntaxFuel stx

def paramFrom : Syntax → Except Error Param
  | `(vir_param| $name:vir_val : $ty:vir_ty) => do
      pure { name := ← valNameFrom name, ty := ← tyFrom ty }
  | _ => syntaxError "expected parameter"

def constDeclFrom : Syntax → Except Error ConstDecl
  | `(vir_const_decl| const $name:vir_val = $ty:vir_ty $value:num ;) => do
      pure { name := ← valNameFrom name, value := ← intConstFrom ty value }
  | `(vir_const_decl| const $name:vir_val = poison $ty:vir_ty ;) => do
      pure { name := ← valNameFrom name, value := .poison (← tyFrom ty) }
  | `(vir_const_decl| const $name:vir_val = void ;) => do
      pure { name := ← valNameFrom name, value := .void }
  | _ => syntaxError "expected constant declaration"

def switchCaseFrom : Syntax → Except Error (Operand × BlockName)
  | `(vir_switch_case| $value:vir_operand => $target:vir_block_ref) => do
      pure (← operandFrom value, ← blockNameFrom target)
  | _ => syntaxError "expected switch case"

def anonInstrName (blockName : String) (index : Nat) : String :=
  blockName ++ ".stmt." ++ toString index

def binAssignFrom (dst kind ty lhs rhs : Syntax) (flags : BinFlags) : Except Error Instr := do
  pure <| .assign (← valNameFrom dst)
    (.bin (← binKindFrom kind) (← tyFrom ty) (← operandFrom lhs) (← operandFrom rhs) flags)

def icmpAssignFrom (dst pred ty lhs rhs : Syntax) (flags : ICmpFlags) : Except Error Instr := do
  pure <| .assign (← valNameFrom dst)
    (.icmp (← icmpPredFrom pred) (← tyFrom ty) (← operandFrom lhs) (← operandFrom rhs) flags)

def stmtFrom (blockName : String) (index : Nat) : Syntax → Except Error Instr
  | `(vir_stmt| flagged $dst:vir_val = $kind:vir_bin_kind $flags:vir_bin_flag* $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
      binAssignFrom dst kind ty lhs rhs (← binFlagsFrom flags)
  | `(vir_stmt| flagged $dst:vir_val = icmp $flags:vir_icmp_flag* $pred:vir_icmp_pred $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
      icmpAssignFrom dst pred ty lhs rhs (← icmpFlagsFrom flags)
  | `(vir_stmt| $dst:vir_val = $kind:vir_bin_kind $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
      binAssignFrom dst kind ty lhs rhs {}
  | `(vir_stmt| $dst:vir_val = icmp $pred:vir_icmp_pred $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand) => do
      icmpAssignFrom dst pred ty lhs rhs {}
  | `(vir_stmt| br $target:vir_block_ref) => do
      pure <| .br (anonInstrName blockName index) (← blockNameFrom target)
  | `(vir_stmt| switch $value:vir_operand, $default:vir_block_ref [$cases:vir_switch_case,*]) => do
      let caseValues ← cases.getElems.mapM switchCaseFrom
      pure <| .switch (anonInstrName blockName index)
        (← operandFrom value) (← blockNameFrom default) caseValues.toList
  | `(vir_stmt| ret $value:vir_operand) => do
      pure <| .ret (anonInstrName blockName index) (← operandFrom value)
  | _ => syntaxError "expected instruction"

def stmtLineFrom (blockName : String) (index : Nat) : Syntax → Except Error Instr
  | `(vir_stmt_line| flagged $dst:vir_val = $kind:vir_bin_kind $flags:vir_bin_flag* $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand ;) => do
      binAssignFrom dst kind ty lhs rhs (← binFlagsFrom flags)
  | `(vir_stmt_line| flagged $dst:vir_val = icmp $flags:vir_icmp_flag* $pred:vir_icmp_pred $ty:vir_ty $lhs:vir_operand, $rhs:vir_operand ;) => do
      icmpAssignFrom dst pred ty lhs rhs (← icmpFlagsFrom flags)
  | `(vir_stmt_line| $stmt:vir_stmt ;) => stmtFrom blockName index stmt
  | _ => syntaxError "expected instruction line"

def stmtLinesFrom (blockName : String) :
    Nat → List Syntax → Except Error (List Instr)
  | _, [] => pure []
  | index, line :: rest => do
      let instr ← stmtLineFrom blockName index line
      pure <| instr :: (← stmtLinesFrom blockName (index + 1) rest)

def stmtLines (blockName : String) (lines : Array Syntax) : Except Error (List Instr) :=
  stmtLinesFrom blockName 0 lines.toList

def blockFrom : Syntax → Except Error Block
  | `(vir_block| $name:vir_block_ref : $lines:vir_stmt_line*) => do
      let blockName ← blockNameFrom name
      pure { name := blockName, instrs := ← stmtLines blockName lines }
  | _ => syntaxError "expected block"

def functionFrom : Syntax → Except Error Function
  | `([vir| fn ( $params:vir_param,* ) -> $returnTy:vir_ty {
        $consts:vir_const_decl*
        $blocks:vir_block*
      } |]) => do
      pure {
        name := none,
        params := (← params.getElems.mapM paramFrom).toList,
        returnTy := ← tyFrom returnTy,
        consts := (← consts.mapM constDeclFrom).toList,
        blocks := (← blocks.mapM blockFrom).toList
      }
  | `([vir| fn $name:vir_function_name ( $params:vir_param,* ) -> $returnTy:vir_ty {
        $consts:vir_const_decl*
        $blocks:vir_block*
      } |]) => do
      pure {
        name := some (← functionNameFrom name),
        params := (← params.getElems.mapM paramFrom).toList,
        returnTy := ← tyFrom returnTy,
        consts := (← consts.mapM constDeclFrom).toList,
        blocks := (← blocks.mapM blockFrom).toList
      }
  | _ => syntaxError "expected [vir| ... |] function"

end ConcreteSyntax

namespace Function

def fromSyntax (stx : Lean.Syntax) : Except Error Function :=
  ConcreteSyntax.functionFrom stx

def syntaxFromString (env : Lean.Environment) (input : String) : Except Error Lean.Syntax :=
  (Lean.Parser.runParserCategory env `term input).mapError Error.syntax

def fromString (env : Lean.Environment) (input : String) : Except Error Function := do
  fromSyntax (← syntaxFromString env input)

def toFunctionFromSyntax (stx : Lean.Syntax) : Except Error Vir.Function := do
  (← fromSyntax stx).toFunction

def toFunctionFromString (env : Lean.Environment) (input : String) : Except Error Vir.Function := do
  (← fromString env input).toFunction

def toSyntax (f : Function) (env : Lean.Environment) : Except Error Lean.Syntax :=
  syntaxFromString env f.toText

def toSyntaxFromFunction (env : Lean.Environment) (f : Vir.Function) : Except Error Lean.Syntax := do
  (← fromFunction f).toSyntax env

def toTextFromSyntax (stx : Lean.Syntax) : Except Error String := do
  pure <| (← fromSyntax stx).toText

def toTextFromFunction (f : Vir.Function) : Except Error String := do
  pure <| (← fromFunction f).toText

end Function

namespace Macro

open Lean Macro

def strTerm (s : String) : TSyntax `term :=
  Lean.quote s

def boolTerm (b : Bool) : TSyntax `term :=
  Lean.quote b

def natTerm (n : Nat) : TSyntax `term :=
  Lean.quote n

def optionStringTerm : Option String → TSyntax `term
  | none => Unhygienic.run `(none)
  | some name => Unhygienic.run `(some $(strTerm name))

def tyTerm : Ty → MacroM (TSyntax `term)
  | .void => `(Vir.Ty.void)
  | .int width => `(Vir.Ty.int $(natTerm width))

def constTerm : Const → MacroM (TSyntax `term)
  | .int (width := width) bits =>
      `(Vir.Const.int (BitVec.ofNat $(natTerm width) $(natTerm bits.toNat)))
  | .poison ty => do
      let tyTerm ← tyTerm ty
      `(Vir.Const.poison $tyTerm)
  | .void => `(Vir.Const.void)

def binKindTerm : BinInstrKind → MacroM (TSyntax `term)
  | .add => `(Vir.BinInstrKind.add)
  | .sub => `(Vir.BinInstrKind.sub)
  | .mul => `(Vir.BinInstrKind.mul)
  | .and => `(Vir.BinInstrKind.and)
  | .or => `(Vir.BinInstrKind.or)
  | .xor => `(Vir.BinInstrKind.xor)
  | .shl => `(Vir.BinInstrKind.shl)
  | .lshr => `(Vir.BinInstrKind.lshr)
  | .ashr => `(Vir.BinInstrKind.ashr)

def icmpPredTerm : ICmpInstr.Pred → MacroM (TSyntax `term)
  | .eq => `(Vir.ICmpInstr.Pred.eq)
  | .ne => `(Vir.ICmpInstr.Pred.ne)
  | .ugt => `(Vir.ICmpInstr.Pred.ugt)
  | .uge => `(Vir.ICmpInstr.Pred.uge)
  | .ult => `(Vir.ICmpInstr.Pred.ult)
  | .ule => `(Vir.ICmpInstr.Pred.ule)
  | .sgt => `(Vir.ICmpInstr.Pred.sgt)
  | .sge => `(Vir.ICmpInstr.Pred.sge)
  | .slt => `(Vir.ICmpInstr.Pred.slt)
  | .sle => `(Vir.ICmpInstr.Pred.sle)

def binFlagsTerm (flags : BinFlags) : MacroM (TSyntax `term) :=
  `(Vir.AST.BinFlags.mk $(boolTerm flags.nuw) $(boolTerm flags.nsw)
    $(boolTerm flags.exact) $(boolTerm flags.disjoint))

def icmpFlagsTerm (flags : ICmpFlags) : MacroM (TSyntax `term) :=
  `(Vir.AST.ICmpFlags.mk $(boolTerm flags.samesign))

mutual

def exprTerm : Expr → MacroM (TSyntax `term)
  | .bin kind ty lhs rhs flags => do
      let kindTerm ← binKindTerm kind
      let tyTerm ← tyTerm ty
      let lhsTerm ← operandTerm lhs
      let rhsTerm ← operandTerm rhs
      let flagsTerm ← binFlagsTerm flags
      `(Vir.AST.Expr.bin $kindTerm $tyTerm $lhsTerm $rhsTerm $flagsTerm)
  | .icmp pred ty lhs rhs flags => do
      let predTerm ← icmpPredTerm pred
      let tyTerm ← tyTerm ty
      let lhsTerm ← operandTerm lhs
      let rhsTerm ← operandTerm rhs
      let flagsTerm ← icmpFlagsTerm flags
      `(Vir.AST.Expr.icmp $predTerm $tyTerm $lhsTerm $rhsTerm $flagsTerm)

def operandTerm : Operand → MacroM (TSyntax `term)
  | .ref name => `(Vir.AST.Operand.ref $(strTerm name))
  | .const value => do
      let valueTerm ← constTerm value
      `(Vir.AST.Operand.const $valueTerm)
  | .instr expr => do
      let exprTerm ← exprTerm expr
      `(Vir.AST.Operand.instr $exprTerm)

end

def paramTerm (param : Param) : MacroM (TSyntax `term) := do
  let tyTerm ← tyTerm param.ty
  `(({ name := $(strTerm param.name), ty := $tyTerm } : Vir.AST.Param))

def constDeclTerm (decl : ConstDecl) : MacroM (TSyntax `term) := do
  let valueTerm ← constTerm decl.value
  `(({ name := $(strTerm decl.name), value := $valueTerm } : Vir.AST.ConstDecl))

def instrTerm : Instr → MacroM (TSyntax `term)
  | .assign name expr => do
      let exprTerm ← exprTerm expr
      `(Vir.AST.Instr.assign $(strTerm name) $exprTerm)
  | .br name target => `(Vir.AST.Instr.br $(strTerm name) $(strTerm target))
  | .switch name value defaultTarget targets => do
      let targetTerms ← targets.mapM fun pair => do
        let valueTerm ← operandTerm pair.1
        pure (← `(($valueTerm, $(strTerm pair.2))))
      let valueTerm ← operandTerm value
      `(Vir.AST.Instr.switch $(strTerm name) $valueTerm $(strTerm defaultTarget)
        [$(targetTerms.toArray),*])
  | .ret name value => do
      let valueTerm ← operandTerm value
      `(Vir.AST.Instr.ret $(strTerm name) $valueTerm)

def blockTerm (block : Block) : MacroM (TSyntax `term) := do
  let instrTerms ← block.instrs.mapM instrTerm
  `(({ name := $(strTerm block.name), instrs := [$(instrTerms.toArray),*] } : Vir.AST.Block))

def functionTerm (f : Function) : MacroM (TSyntax `term) := do
  let paramTerms ← f.params.mapM paramTerm
  let constTerms ← f.consts.mapM constDeclTerm
  let blockTerms ← f.blocks.mapM blockTerm
  let returnTyTerm ← tyTerm f.returnTy
  let nameTerm := optionStringTerm f.name
  let paramTerms := paramTerms.toArray
  let constTerms := constTerms.toArray
  let blockTerms := blockTerms.toArray
  `(({
    name := $nameTerm
    params := [$paramTerms,*]
    returnTy := $returnTyTerm
    consts := [$constTerms,*]
    blocks := [$blockTerms,*]
  } : Vir.AST.Function))

end Macro

open Lean Elab Term in
@[term_elab virFunctionAnon, term_elab virFunctionNamed]
def elabVirFunction : TermElab := fun stx expectedType? => do
  match Function.fromSyntax stx with
  | .ok f =>
      let term ← liftMacroM <| Macro.functionTerm f
      elabTerm term expectedType?
  | .error err =>
      throwErrorAt stx err.message

end AST
end Vir
