import Vir
import Vir.IR.AST

namespace VirASTTest

open Vir

def reprEq [Repr α] (left right : α) : Bool :=
  (repr left).pretty == (repr right).pretty

def addAST : AST.Function := [vir|
fn (%x : i32, %y : i32) -> i32 {
  ^entry:
    %sum = add i32 %x, i32 0;
    ret %sum;
}
|]

def addFunction : Function :=
  { paramTys := [Ty.i32, Ty.i32]
    paramNames := [some "x", some "y"]
    returnTy := Ty.i32
    blocks := #[
      some { name := some "entry", instrs := #[⟨3⟩, ⟨4⟩] }
    ]
    vals := #[
      some (.param 0 Ty.i32),
      some (.param 1 Ty.i32),
      some (.const (.int (0#32))),
      some (.instr (.bin {
        name := some "sum",
        ty := Ty.i32,
        kind := .add,
        lhs := ⟨0⟩,
        rhs := ⟨2⟩
      })),
      some (.instr (.ret { value := ⟨3⟩ }))
    ] }

example :
    reprEq addAST.toFunction (Except.ok addFunction) = true := by
  native_decide

def namedFunctionAST : AST.Function := [vir|
fn @meaning (%input : i32) -> i32 {
  ^entry:
    %result = add i32 %input, i32 1;
    ret %result;
}
|]

example :
    (match namedFunctionAST.toFunction with
    | .ok f =>
        f.name == some "meaning" &&
        f.paramName? 0 == some "input" &&
        f.instrName? ⟨2⟩ == some "result" &&
        f.instrName? ⟨3⟩ == none
    | .error _ => false) = true := by
  native_decide

def expectedNamedFunctionText : String :=
  "[vir|\n" ++
  "fn @meaning (%input : i32) -> i32 {\n" ++
  "^entry:\n" ++
  "    %result = add i32 %input, i32 1;\n" ++
  "    ret %result;\n" ++
  "}\n" ++
  "|]"

example :
    (match (do
      let f ← namedFunctionAST.toFunction
      AST.Function.toTextFromFunction f) with
    | .ok text => text == expectedNamedFunctionText
    | .error _ => false) = true := by
  native_decide

open Lean Elab Command in
run_cmd
  match AST.Function.fromString (← getEnv) expectedNamedFunctionText with
  | .ok ast =>
      if ast == namedFunctionAST then
        pure ()
      else
        throwError "parsed string did not match expected AST"
  | .error err =>
      throwError err.message

def nestedAST : AST.Function := [vir|
fn (%x : i32, %y : i32) -> i32 {
  ^entry:
    ret (add i32 (mul i32 %x, i32 2), (sub i32 %y, i32 1));
}
|]

def nestedFunction : Function :=
  { paramTys := [Ty.i32, Ty.i32]
    paramNames := [some "x", some "y"]
    returnTy := Ty.i32
    blocks := #[
      some { name := some "entry", instrs := #[⟨3⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩] }
    ]
    vals := #[
      some (.param 0 Ty.i32),
      some (.param 1 Ty.i32),
      some (.const (.int (2#32))),
      some (.instr (.bin {
        ty := Ty.i32,
        kind := .mul,
        lhs := ⟨0⟩,
        rhs := ⟨2⟩
      })),
      some (.const (.int (1#32))),
      some (.instr (.bin {
        ty := Ty.i32,
        kind := .sub,
        lhs := ⟨1⟩,
        rhs := ⟨4⟩
      })),
      some (.instr (.bin {
        ty := Ty.i32,
        kind := .add,
        lhs := ⟨3⟩,
        rhs := ⟨5⟩
      })),
      some (.instr (.ret { value := ⟨6⟩ }))
    ] }

example :
    reprEq nestedAST.toFunction (Except.ok nestedFunction) = true := by
  native_decide

def nestedFlaggedAST : AST.Function := [vir|
fn (%x : i32, %y : i32) -> i32 {
  ^entry:
    ret (flagged add nuw i32 %x, %y);
}
|]

example :
    (match nestedFlaggedAST.blocks with
    | [{ name := "entry", instrs := [.ret _ (.instr (.bin .add ty (.ref "x") (.ref "y") flags))] }] =>
        ty == Ty.i32 && flags.nuw && !flags.nsw && !flags.exact && !flags.disjoint
    | _ => false) = true := by
  native_decide

def switchAST : AST.Function := [vir|
fn (%x : i32, %y : i32) -> i32 {
  ^entry:
    %same = icmp eq i32 %x, %y;
    switch i32 0, ^exit [i32 1 => ^exit];
  ^exit:
    ret i32 0;
}
|]

example :
    (match switchAST.toFunction with
    | .ok _ => true
    | .error _ => false) = true := by
  native_decide

def comprehensiveAST : AST.Function := [vir|
fn (%x : i32, %y : i32) -> i32 {
  ^entry:
    %vadd = add i32 %x, i32 1;
    %vsub = sub i32 %vadd, i32 2;
    %vmul = mul i32 %vsub, %y;
    %vand = and i32 %vmul, i32 255;
    %vor = or i32 %vand, i32 256;
    %vxor = xor i32 %vor, poison i32;
    %vshl = shl i32 %vxor, i32 1;
    %vlshr = lshr i32 %vshl, i32 1;
    %vashr = ashr i32 %vlshr, i32 1;
    %cmp = icmp sgt i32 %vashr, (add i32 %x, i32 3);
    switch %cmp, ^exit [i1 1 => ^exit];
  ^exit:
    ret (add i32 %vashr, i32 0);
}
|]

def isBin
    (f : Function) (id : Nat) (kind : BinInstrKind)
    (hasNuw hasNsw hasExact hasDisjoint : Bool) : Bool :=
  match f.instr? ⟨id⟩ with
  | some (.bin instr) =>
      decide (instr.kind = kind) &&
      instr.nuw == hasNuw &&
      instr.nsw == hasNsw &&
      instr.exact == hasExact &&
      instr.disjoint == hasDisjoint
  | _ => false

def isICmp (f : Function) (id : Nat) (pred : ICmpInstr.Pred) (hasSamesign : Bool) : Bool :=
  match f.instr? ⟨id⟩ with
  | some (.icmp instr) =>
      decide (instr.pred = pred) && instr.samesign == hasSamesign
  | _ => false

def isConst (f : Function) (id : Nat) (value : Const) : Bool :=
  match f.val? ⟨id⟩ with
  | some (.const actual) => decide (actual = value)
  | _ => false

def comprehensiveOk (f : Function) : Bool :=
  f.blocks.size == 2 && f.vals.size == 27

example :
    (match comprehensiveAST.toFunction with
    | .ok f => comprehensiveOk f
    | .error _ => false) = true := by
  native_decide

def flaggedAST : AST.Function :=
  { params := [{ name := "x", ty := Ty.i32 }, { name := "y", ty := Ty.i32 }]
    returnTy := Ty.i1
    consts := []
    blocks := [
      { name := "entry"
        instrs := [
          .assign "vadd" (.bin .add Ty.i32 (.ref "x") (.ref "y")
            (AST.BinFlags.mk true true false false)),
          .assign "vor" (.bin .or Ty.i32 (.ref "vadd") (.const (.int (1#32)))
            (AST.BinFlags.mk false false false true)),
          .assign "vlshr" (.bin .lshr Ty.i32 (.ref "vor") (.const (.int (1#32)))
            (AST.BinFlags.mk false false true false)),
          .assign "vashr" (.bin .ashr Ty.i32 (.ref "vlshr") (.const (.int (1#32)))
            (AST.BinFlags.mk false false true false)),
          .assign "cmp" (.icmp .sgt Ty.i32 (.ref "vashr") (.ref "x")
            (AST.ICmpFlags.mk true)),
          .ret "done" (.ref "cmp")
        ] }
    ] }

def flaggedOk (f : Function) : Bool :=
  isBin f 2 .add true true false false &&
  isBin f 4 .or false false false true &&
  isBin f 6 .lshr false false true false &&
  isBin f 8 .ashr false false true false &&
  isICmp f 9 .sgt true

example :
    (match flaggedAST.toFunction with
    | .ok f => flaggedOk f
    | .error _ => false) = true := by
  native_decide

def flaggedSyntaxAST : AST.Function := [vir|
fn (%x : i32, %y : i32) -> i1 {
  ^entry:
    flagged %vadd = add nuw nsw i32 %x, %y;
    flagged %vor = or disjoint i32 %vadd, i32 1;
    flagged %vlshr = lshr exact i32 %vor, i32 1;
    flagged %vashr = ashr exact i32 %vlshr, i32 1;
    flagged %cmp = icmp samesign sgt i32 %vashr, %x;
    ret %cmp;
}
|]

example :
    (match flaggedSyntaxAST.toFunction with
    | .ok f => flaggedOk f
    | .error _ => false) = true := by
  native_decide

def singleFlagAST : AST.Function := [vir|
fn (%x : i32, %y : i32) -> i32 {
  ^entry:
    flagged %v_nuw = add nuw i32 %x, %y;
    flagged %v_nsw = sub nsw i32 %v_nuw, %y;
    ret %v_nsw;
}
|]

example :
    (match singleFlagAST.toFunction with
    | .ok f =>
        isBin f 2 .add true false false false &&
        isBin f 3 .sub false true false false
    | .error _ => false) = true := by
  native_decide

def allICmpPredsAST : AST.Function := [vir|
fn (%x : i32, %y : i32) -> i1 {
  ^entry:
    %p_eq = icmp eq i32 %x, %y;
    %p_ne = icmp ne i32 %x, %y;
    %p_ugt = icmp ugt i32 %x, %y;
    %p_uge = icmp uge i32 %x, %y;
    %p_ult = icmp ult i32 %x, %y;
    %p_ule = icmp ule i32 %x, %y;
    %p_sgt = icmp sgt i32 %x, %y;
    %p_sge = icmp sge i32 %x, %y;
    %p_slt = icmp slt i32 %x, %y;
    %p_sle = icmp sle i32 %x, %y;
    ret %p_sle;
}
|]

example :
    (match allICmpPredsAST.toFunction with
    | .ok f =>
        isICmp f 2 .eq false &&
        isICmp f 3 .ne false &&
        isICmp f 4 .ugt false &&
        isICmp f 5 .uge false &&
        isICmp f 6 .ult false &&
        isICmp f 7 .ule false &&
        isICmp f 8 .sgt false &&
        isICmp f 9 .sge false &&
        isICmp f 10 .slt false &&
        isICmp f 11 .sle false
    | .error _ => false) = true := by
  native_decide

def constDeclAST : AST.Function := [vir|
fn () -> i64 {
  const %answer = i64 42;
  const %small = i8 7;
  const %poisoned = poison i16;
  const %unit = void;
  ^entry:
    ret %answer;
}
|]

example :
    (match constDeclAST.toFunction with
    | .ok f =>
        f.returnTy == Ty.i64 &&
        isConst f 0 (.int (42#64)) &&
        isConst f 1 (.int (7#8)) &&
        isConst f 2 (.poison Ty.i16) &&
        isConst f 3 .void
    | .error _ => false) = true := by
  native_decide

def expectedConstDeclText : String :=
  "[vir|\n" ++
  "fn () -> i64 {\n" ++
  "  const %answer = i64 42;\n" ++
  "  const %small = i8 7;\n" ++
  "  const %poisoned = poison i16;\n" ++
  "  const %unit = void;\n" ++
  "^entry:\n" ++
  "    ret %answer;\n" ++
  "}\n" ++
  "|]"

example :
    constDeclAST.toText == expectedConstDeclText := by
  native_decide

def branchAST : AST.Function := [vir|
fn () -> void {
  ^entry:
    br ^exit;
  ^exit:
    ret void;
}
|]

example :
    (match branchAST.toFunction with
    | .ok f =>
        f.blocks.size == 2 &&
        f.vals.size == 3 &&
        (match f.instr? ⟨0⟩ with
        | some (.br instr) => instr.target == ⟨1⟩
        | _ => false) &&
        (match f.instr? ⟨2⟩ with
        | some (.ret instr) => instr.value == ⟨1⟩
        | _ => false)
    | .error _ => false) = true := by
  native_decide

def flaggedCanonicalOk (f : Function) : Bool :=
  f.blocks.size == 1 &&
  f.vals.size == 11 &&
  isBin f 2 .add true true false false &&
  isBin f 4 .or false false false true &&
  isBin f 6 .lshr false false true false &&
  isBin f 8 .ashr false false true false &&
  isICmp f 9 .sgt true

example :
    (match (do
      let f ← flaggedAST.toFunction
      let text ← AST.Function.fromIR f
      text.toIR) with
    | .ok f => flaggedCanonicalOk f
    | .error _ => false) = true := by
  native_decide

def expectedFlaggedText : String :=
  "[vir|\n" ++
  "fn (%x : i32, %y : i32) -> i1 {\n" ++
  "^entry:\n" ++
  "    flagged %vadd = add nuw nsw i32 %x, %y;\n" ++
  "    flagged %vor = or disjoint i32 %vadd, i32 1;\n" ++
  "    flagged %vlshr = lshr exact i32 %vor, i32 1;\n" ++
  "    flagged %vashr = ashr exact i32 %vlshr, i32 1;\n" ++
  "    flagged %cmp = icmp samesign sgt i32 %vashr, %x;\n" ++
  "    ret %cmp;\n" ++
  "}\n" ++
  "|]"

example :
    (match (do
      let f ← flaggedAST.toFunction
      AST.Function.toTextFromFunction f) with
    | .ok text => text == expectedFlaggedText
    | .error _ => false) = true := by
  native_decide

def canonicalAddFunction : Function :=
  { addFunction with
    paramNames := [some "x", some "y"]
  }

example :
    reprEq (do
      let text ← AST.Function.fromIR addFunction
      text.toIR) (Except.ok canonicalAddFunction) = true := by
  native_decide

def expectedCanonicalText : String :=
  "[vir|\n" ++
  "fn (%x : i32, %y : i32) -> i32 {\n" ++
  "^entry:\n" ++
  "    %sum = add i32 %x, i32 0;\n" ++
  "    ret %sum;\n" ++
  "}\n" ++
  "|]"

example :
    (match AST.Function.toTextFromFunction addFunction with
    | .ok text => text == expectedCanonicalText
    | .error _ => false) = true := by
  native_decide

def fallbackNameCollisionFunction : Function :=
  { paramTys := [Ty.i32]
    paramNames := [some "v2"]
    returnTy := Ty.i32
    blocks := #[
      some { name := some "entry", instrs := #[⟨2⟩, ⟨3⟩] }
    ]
    vals := #[
      some (.param 0 Ty.i32),
      some (.const (.int (0#32))),
      some (.instr (.bin {
        ty := Ty.i32,
        kind := .add,
        lhs := ⟨0⟩,
        rhs := ⟨1⟩
      })),
      some (.instr (.ret { value := ⟨2⟩ }))
    ] }

def expectedFallbackCollisionText : String :=
  "[vir|\n" ++
  "fn (%v2 : i32) -> i32 {\n" ++
  "^entry:\n" ++
  "    %0 = add i32 %v2, i32 0;\n" ++
  "    ret %0;\n" ++
  "}\n" ++
  "|]"

example :
    (match AST.Function.toTextFromFunction fallbackNameCollisionFunction with
    | .ok text => text == expectedFallbackCollisionText
    | .error _ => false) = true := by
  native_decide

example :
    (match (do
      let ast ← AST.Function.fromIR fallbackNameCollisionFunction
      ast.toFunction) with
    | .ok f =>
        f.paramName? 0 == some "v2" &&
        f.instrName? ⟨2⟩ == none
    | .error _ => false) = true := by
  native_decide

def numericValueAST : AST.Function := [vir|
fn (%0 : i32) -> i32 {
  ^entry:
    %1 = add i32 %0, i32 0;
    ret %1;
}
|]

example :
    (match numericValueAST.toFunction with
    | .ok f =>
        f.paramName? 0 == none &&
        f.instrName? ⟨2⟩ == none
    | .error _ => false) = true := by
  native_decide

def unnamedParamAndInstrFunction : Function :=
  { paramTys := [Ty.i32]
    paramNames := []
    returnTy := Ty.i32
    blocks := #[
      some { name := some "entry", instrs := #[⟨2⟩, ⟨3⟩] }
    ]
    vals := #[
      some (.param 0 Ty.i32),
      some (.const (.int (0#32))),
      some (.instr (.bin {
        ty := Ty.i32,
        kind := .add,
        lhs := ⟨0⟩,
        rhs := ⟨1⟩
      })),
      some (.instr (.ret { value := ⟨2⟩ }))
    ] }

def expectedUnnamedParamAndInstrText : String :=
  "[vir|\n" ++
  "fn (%0 : i32) -> i32 {\n" ++
  "^entry:\n" ++
  "    %1 = add i32 %0, i32 0;\n" ++
  "    ret %1;\n" ++
  "}\n" ++
  "|]"

example :
    (match AST.Function.toTextFromFunction unnamedParamAndInstrFunction with
    | .ok text => text == expectedUnnamedParamAndInstrText
    | .error _ => false) = true := by
  native_decide

def duplicateValueAST : AST.Function := [vir|
fn (%x : i32) -> i32 {
  ^entry:
    %x = add i32 %x, i32 0;
    ret %x;
}
|]

example :
    (match duplicateValueAST.toIR with
    | .ok f =>
        f.paramName? 0 == some "x" &&
        f.instrName? ⟨2⟩ == some "x" &&
        (match f.instr? ⟨3⟩ with
        | some (.ret instr) => instr.value == ⟨2⟩
        | _ => false)
    | .error _ => false) = true := by
  native_decide

def unknownValueAST : AST.Function := [vir|
fn () -> i32 {
  ^entry:
    ret %missing;
}
|]

example :
    (match unknownValueAST.toIR with
    | .ok f =>
        f.vals.size == 2 &&
        (match f.val? ⟨0⟩ with
        | none => true
        | some _ => false) &&
        (match f.instr? ⟨1⟩ with
        | some (.ret instr) => instr.value == ⟨0⟩
        | _ => false)
    | .error _ => false) = true := by
  native_decide

def forwardValueRefAST : AST.Function := [vir|
fn () -> i32 {
  ^entry:
    ret %later;
  ^defs:
    %later = add i32 i32 0, i32 1;
    ret %later;
}
|]

example :
    (match forwardValueRefAST.toIR with
    | .ok f =>
        f.vals.size == 5 &&
        (match f.instr? ⟨1⟩ with
        | some (.ret instr) => instr.value == ⟨0⟩
        | _ => false) &&
        f.instrName? ⟨0⟩ == some "later"
    | .error _ => false) = true := by
  native_decide

def duplicateBlockAST : AST.Function := [vir|
fn () -> void {
  ^entry:
    ret void;
  ^entry:
    ret void;
}
|]

example :
    (match duplicateBlockAST.toIR with
    | .ok f =>
        f.blocks.size == 2 &&
        (match f.block? ⟨0⟩, f.block? ⟨1⟩ with
        | some left, some right => left.name == some "entry" && right.name == some "entry"
        | _, _ => false)
    | .error _ => false) = true := by
  native_decide

def unknownBlockAST : AST.Function := [vir|
fn () -> void {
  ^entry:
    br ^missing;
}
|]

example :
    (match unknownBlockAST.toIR with
    | .ok f =>
        (match f.instr? ⟨0⟩ with
        | some (.br instr) => instr.target == ⟨1⟩
        | _ => false)
    | .error _ => false) = true := by
  native_decide

def invalidInstrRefFunction : Function :=
  { paramTys := []
    returnTy := Ty.void
    blocks := #[
      some { name := some "entry", instrs := #[⟨0⟩] }
    ]
    vals := #[] }

example :
    (match AST.Function.fromIR invalidInstrRefFunction with
    | .error (.expectedInstr ⟨0⟩) => true
    | _ => false) = true := by
  native_decide

end VirASTTest
