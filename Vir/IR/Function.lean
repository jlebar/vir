import Vir.IR.Block
import Vir.IR.Instr
import Vir.IR.Val
import Vir.Data.Digraph

/-!
Functions and whole-function lookup helpers.
-/

namespace Vir

structure Function where
  name : Option String := none
  paramTys : List Ty
  paramNames : List (Option String) := []
  returnTy : Ty
  -- We use `Option` here so that you can delete a value or block without
  -- reindexing.
  blocks : Array (Option Block)
  vals : Array (Option Val)
  deriving Repr

namespace Function

def block? (f : Function) (id : BlockId) : Option Block :=
  f.blocks.getD id.toNat Option.none

def val? (f : Function) (id : ValId) : Option Val :=
  f.vals.getD id.toNat Option.none

def instr? (f : Function) (id : ValId) : Option Instr :=
  match f.val? id with
  | some (.instr i) => some i
  | _ => none

def paramName? (f : Function) (index : Nat) : Option String :=
  match f.paramNames[index]? with
  | some name? => name?
  | none => none

def instrName? (f : Function) (id : ValId) : Option String :=
  match f.instr? id with
  | some instr => instr.name?
  | none => none

def explicitParamNames (f : Function) : List String :=
  f.paramNames.filterMap id

def explicitInstrNames (f : Function) : List String :=
  f.vals.toList.filterMap fun val? =>
    match val? with
    | some (.instr instr) => instr.name?
    | _ => none

def explicitValNames (f : Function) : List String :=
  f.explicitParamNames ++ f.explicitInstrNames

def firstDuplicateName? : List String → Option String
  | [] => none
  | name :: rest =>
      if rest.contains name then
        some name
      else
        firstDuplicateName? rest

def explicitValNamesUnique (f : Function) : Prop :=
  firstDuplicateName? f.explicitValNames = none

def isNumericName (name : String) : Bool :=
  name.toNat?.isSome

def explicitValNamesNonNumeric (f : Function) : Prop :=
  f.explicitValNames.all (fun name => !isNumericName name) = true

def namesOk (f : Function) : Prop :=
  f.paramNames.length ≤ f.paramTys.length ∧
  f.explicitValNamesUnique ∧
  f.explicitValNamesNonNumeric

def validationCtx (f : Function) : ValidationCtx :=
  { val? := f.val?
    block? := f.block?
    returnTy := f.returnTy }

def entryBlock : BlockId := ⟨0⟩

/-! IDs of all basic blocks in the function -/
def blockIds (f : Function) : List BlockId :=
  (f.blocks.mapIdx fun blockIndex block? => block?.map fun _ => ⟨blockIndex⟩)
  |>.filterMap id
  |>.toList

/-! BB successors of an instruction (or `none` if not a branch) -/
def instrSuccessors (f : Function) (id : ValId) : List BlockId :=
  match f.instr? id with
  | some (.br instr) => [instr.target]
  | some (.switch instr) =>
      instr.defaultTarget :: instr.targets.toList.map (fun pair => pair.2)
  | _ => []

def blockSuccessors (f : Function) (id : BlockId) : List BlockId :=
  match f.block? id with
  | some block =>
      match block.instrs.toList.getLast? with
      | some terminatorId => f.instrSuccessors terminatorId
      -- An empty block is not valid IR, but we handle it here because the
      -- Function type doesn't require that its IR is valid.
      | none => []
  | none => []

def cfg (f : Function) : Data.Digraph BlockId :=
  Data.Digraph.fromOutEdgesFn f.blockIds f.blockSuccessors

end Function

end Vir
