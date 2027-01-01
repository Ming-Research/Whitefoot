import Lean
import Std.Data.HashMap.Lemmas
import Fixtures.Dedup
import Fixtures.Provisional
import Whitefoot.SourceRowsRealize
import Whitefoot.TypingWalk

/-!
# Part L2's own rows meet chapter 9's realization

One small source, read by part L2's front end (`judgeRecord`, `readSource`) and run by its
rows (`sourceRowWith`) under fixture parameters, with a fixture program, bodies and layout of
chapter 9's view of it. The `example`s prove that every point the layout places realizes its
node (`NodeRealized`), with the evaluation of an operand that the safety theorem's realization has
(`sourceOperand`), and that the rows follow the bodies' structural graph
(`ControlCellsStructural`); the `#guard`s run the failure path on the machine. The source holds:

- `run`'s parameter `buf`, whose value the fixture's release names where it leaves scope at the
  forwarding construct's failure exit;
- `let n = propagate read(flag: flag);`, whose callee returns a failure;
- a `match` on a call's result;
- `match k +wrap 1_u8 { … }` on a `u8` binding `k` read without `move`: a scrutinee that is no
  call and no moved binding, whose evaluation reads `k` and computes before the arm selection,
  so its `ev` is `fun k => withExpr … e k`;
- bodies whose end is unreachable, each end's row not defined for `whyNormalExit`.

The derivation is computed when this file is elaborated (`derived_source%`) and kept as a term,
so a proof reduces the rows over the tree without running the front end. A proof reads no
numeric literal's value, which the model's reading of a literal's text does not give by
reduction: it reads only that the reading fails for no reason chapter 9's judgments exclude
(`literalValue_error`). The inner match has one arm, `else`, whose selection reads no literal.
-/

namespace Probe.RowsRealized

open Kernel Probe.Calls
open Probe.Dedup (siteIn siteIn_mem EachSite eachSite_mem site_at node_source node_ret node_other
  StructuralCtl structural_next structural_end structural_at numbered_of)

/-! ## A source as a term -/

/-- The term of a token shape. -/
def shapeExpr : Shape → Lean.Expr
  | .lower => Lean.mkConst ``Shape.lower
  | .upper => Lean.mkConst ``Shape.upper
  | .label => Lean.mkConst ``Shape.label
  | .opname => Lean.mkConst ``Shape.opname
  | .oper => Lean.mkConst ``Shape.oper
  | .num => Lean.mkConst ``Shape.num
  | .chr => Lean.mkConst ``Shape.chr
  | .str => Lean.mkConst ``Shape.str
  | .punct => Lean.mkConst ``Shape.punct

/-- The term of a list of terms of type `ty`. -/
def listExpr (ty : Lean.Expr) : List Lean.Expr → Lean.Expr
  | [] => Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) ty
  | x :: xs => Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) ty x (listExpr ty xs)

/-- The term of a pair of terms of types `α` and `β`. -/
def pairExpr (α β a b : Lean.Expr) : Lean.Expr :=
  Lean.mkApp4 (Lean.mkConst ``Prod.mk [Lean.Level.zero, Lean.Level.zero]) α β a b

/-- The term of a list of strings. -/
def stringsExpr (xs : List String) : Lean.Expr :=
  listExpr (Lean.mkConst ``String) (xs.map Lean.mkStrLit)

/-- The term of a token. -/
def tokExpr (t : Tok) : Lean.Expr :=
  Lean.mkApp4 (Lean.mkConst ``Tok.mk) (shapeExpr t.shape) (Lean.mkStrLit t.text) (Lean.mkNatLit t.start)
    (Lean.mkNatLit t.stop)

/-- The term of a derivation tree. -/
partial def treeExpr : Tree → Lean.Expr
  | .leaf t => Lean.mkApp (Lean.mkConst ``Tree.leaf) (tokExpr t)
  | .node p kids =>
    Lean.mkApp2 (Lean.mkConst ``Tree.node) (Lean.mkStrLit p) (listExpr (Lean.mkConst ``Tree) (kids.map treeExpr))

/-- The term of a truth value. -/
def boolExpr (b : Bool) : Lean.Expr :=
  if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false

/-- The term of a function of a source. -/
def fnExpr (f : SourceFn) : Lean.Expr :=
  Lean.mkAppN (Lean.mkConst ``SourceFn.mk) #[Lean.mkStrLit f.name, stringsExpr f.params, stringsExpr f.results,
    listExpr (Lean.mkConst ``Tree) (f.body.map treeExpr), boolExpr f.waits, stringsExpr f.refParams,
    stringsExpr f.rangeParams, stringsExpr f.resultTypes, boolExpr f.repeatable]

/-- The term of a source. -/
def sourceExpr (s : Source) : Lean.Expr :=
  let str := Lean.mkConst ``String
  let strs := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) str
  let named := Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero]) str strs
  let variants := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) named
  let namedExpr := fun (x : String × List String) => pairExpr str strs (Lean.mkStrLit x.1) (stringsExpr x.2)
  Lean.mkAppN (Lean.mkConst ``Source.mk) #[listExpr named (s.aliases.map namedExpr),
    listExpr (Lean.mkConst ``SourceFn) (s.fns.map fnExpr),
    listExpr (Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero]) str variants)
      (s.enums.map fun e => pairExpr str variants (Lean.mkStrLit e.1) (listExpr named (e.2.map namedExpr))),
    listExpr named (s.structs.map namedExpr),
    listExpr (Lean.mkConst ``Tree) (s.decls.map treeExpr),
    listExpr (Lean.mkApp2 (Lean.mkConst ``Prod [Lean.Level.zero, Lean.Level.zero]) str
      (Lean.mkConst ``LinkedDecl)) []]

open Lean Elab Term in
/-- The source a text derives, as a term: part L2's front end runs on the text when this file is
elaborated, and the term is the source its derivation tree reads as. -/
elab "derived_source% " text:str : term => do
  match judgeRecord .source (bytesOf text.getString) with
  | .derived t _ => return sourceExpr (readSource t)
  | _ => throwError "the source does not derive"

/-! ## The source and the fixture's parameters -/

/-- The source. -/
def src : Source := derived_source% "enum Res {\n  Ok(value: u8);\n  Err(error: u8);\n}\n\n\
  fn read(flag: u8) -> r: Res pure {\n  return Res::Err(error: flag);\n}\n\n\
  fn run(flag: u8, buf: u8) -> r: Res pure {\n  let n = propagate read(flag: flag);\n  \
  return Res::Ok(value: n);\n}\n\n\
  fn main() -> status: std::process::ExitStatus pure {\n  let k = 7_u8;\n  \
  match run(flag: k, buf: k) {\n    Ok(..) => {\n      return std::process::exit_status(code: k);\n    }\n    \
  Err(..) => {\n      match k +wrap 1_u8 {\n        else => {\n          \
  return std::process::exit_status(code: k);\n        }\n      }\n    }\n  }\n}\n"

/-- Why the fixture's operation rows are not defined at some operands. -/
def whyOperands : String := "operands outside the fixture's two operation rows"

/-- The fixture's operation rows, told apart by their operand count: `+wrap` on two `u8`
values, the inner match's operator, and the host function `exit_status` on one, which the
source's returns call. Any other operands are outside them, for one reason. -/
def fixtureOperation (_ : String) (_ : List String) : List Owned → Except String Owned
  | [.int 8 false a, .int 8 false b] => .ok (.int 8 false ((a + b) % 256))
  | [.int 8 false c] => .ok (Fixture.statusV c)
  | _ => .error whyOperands

/-- Why a callee resolves to none. -/
def whyUnresolved : String := "a callee outside the fixture's resolution"

/-- The fixture's resolution of a callee: the variants of `Res`, alone or after their enum;
the host function `exit_status`; a function of the source by its name. -/
def fixtureCallee (s : Source) : List String → Callee
  | ["Res", "Ok"] | ["Ok"] => .construction 0 ["value"]
  | ["Res", "Err"] | ["Err"] => .construction 1 ["error"]
  | ["std", "process", "exit_status"] => .operation "std::process::exit_status"
  | [n] => if (s.fn? n).isSome then .function n else .unresolved whyUnresolved
  | _ => .unresolved whyUnresolved

/-- The variant of `Res` an arm names, the one enum the source declares. -/
def fixtureArm (_ : Source) (arm : Tree) : Option (Nat × List String) :=
  match arm.kids with
  | .leaf t :: _ =>
    if t.text == "Ok" then some (0, ["value"]) else if t.text == "Err" then some (1, ["error"]) else none
  | _ => none

/-- The fixture's release: on an edge from `run`'s forwarding construct that leaves the scope
of `buf`, its value, whose release ends no handle. -/
def fixtureRelease (pt : SourcePt) (act : ActId) (gone : List String) : List (Place × (Owned → List ObjId)) :=
  if pt.fn = "run" ∧ pt.phase = 1 ∧ "buf" ∈ gone then [(Place.binding act "buf", fun _ => [])] else []

/-- The fixture's parameters: its operations, callees and release, no field step, and the
forwarding construct's reading with the tags `Res` declares. -/
def prm : RowParams where
  operation := fixtureOperation
  callee := fixtureCallee
  release := fixtureRelease
  step := fun _ _ => none
  arm := fixtureArm
  outcome := fun _ => forwardOutcome 0 1
  -- `Res` has no copy here, and the exit status `main` returns has.
  copyResult := fun g _ => some (g.name == "main")

/-- The source's code, with no position data computed ahead, so that a proof looks each
statement up by `posInfo`. -/
def code : SourceCode := { source := src, params := prm, memo := ∅ }

/-! ## Chapter 9's view of the source -/

/-- The type `Res`. -/
def resT : FTy := .result .u8 .u8

/-- The call of `read` in `run`. -/
def readSite : CallSite := { callee := "read", args := [.byValue false (some (loc "flag")) [] "flag"] }

/-- The call of `run` in `main`. -/
def runSite : CallSite :=
  { callee := "run", args := [.byValue false (some (loc "k")) [] "k", .byValue false (some (loc "k")) [] "k"] }

/-- `read`'s body: its return, its return sink and its normal exit. -/
def bodyRead : BodyView FTy :=
  { nodes := [.ret [(.owned, resT)]], statements := [0], entry := 0, normalExit := 2, returnSink := 1, vertices := 3,
    succ := fun i => match i with
      | 0 => [1]
      | _ => [],
    contributes := fun _ => [] }

/-- `run`'s body: the call of `read`, the forwarding construct, the return, the return sink and
the normal exit. -/
def bodyRun : BodyView FTy :=
  { nodes := [.call readSite 1, .propagate .owned resT, .ret [(.owned, resT)], .other], statements := [0, 2],
    entry := 0, normalExit := 4, returnSink := 3, vertices := 5,
    succ := fun i => match i with
      | 0 => [1]
      | 1 => [2, 3]
      | 2 => [3]
      | _ => [],
    contributes := fun _ => [] }

/-- `main`'s body: the binding of `k`, the call of `run`, the match on its result, the success
arm's return, the inner match, its arm's return, the edge into each arm, on which the call's
result leaves scope, the return sink and the normal exit. -/
def bodyMain : BodyView FTy :=
  { nodes := [.other, .call runSite 1, .matchOn resT [[.variant "Ok"], [.variant "Err"]] false,
      .ret [(.owned, .u8)], .matchOn .u8 [] true, .ret [(.owned, .u8)], .other, .other],
    statements := [0, 1, 3, 4, 5], entry := 0, normalExit := 9, returnSink := 8, vertices := 10,
    succ := fun i => match i with
      | 0 => [1]
      | 1 => [2]
      | 2 => [6, 7]
      | 3 => [8]
      | 4 => [5]
      | 5 => [8]
      | 6 => [3]
      | 7 => [4]
      | _ => [],
    contributes := fun _ => [] }

/-- The functions; the fixture's types have no exit status, so `main`'s result is a `u8`. -/
def fnRead : Fn FTy Clause :=
  { name := "read", boundary := bnd [valP "flag" .u8] [] (results := [resT]), body := some bodyRead }

def fnRun : Fn FTy Clause :=
  { name := "run", boundary := bnd [valP "flag" .u8, valP "buf" .u8] [] (results := [resT]),
    body := some bodyRun }

def fnMain : Fn FTy Clause :=
  { name := "main", boundary := bnd [] [] (results := [.u8]), body := some bodyMain }

/-- The program. -/
def prog : Prog FTy Clause := [fnRead, fnRun, fnMain]

/-- Each point of the code at its node: a statement's position and phase, the phase of each arm's
edge out of the match on `run`'s result (`leavePhase`), the forwarding construct's failure return at phase 4 at the return sink, and the position after a body's last
statement at its normal exit. -/
def layout : List (SourcePt × String × Nat) :=
  [(⟨"read", [0], 0, none⟩, "read", 0), (⟨"read", [1], 0, none⟩, "read", 2),
   (⟨"run", [0], 0, none⟩, "run", 0), (⟨"run", [0], 1, none⟩, "run", 1), (⟨"run", [0], 4, none⟩, "run", 3),
   (⟨"run", [1], 0, none⟩, "run", 2), (⟨"run", [2], 0, none⟩, "run", 4),
   (⟨"main", [0], 0, none⟩, "main", 0), (⟨"main", [1], 0, none⟩, "main", 1), (⟨"main", [1], 1, none⟩, "main", 2),
   (⟨"main", [1], leavePhase 0, none⟩, "main", 6), (⟨"main", [1], leavePhase 1, none⟩, "main", 7),
   (⟨"main", [1, 0, 0], 0, none⟩, "main", 3), (⟨"main", [1, 1, 0], 0, none⟩, "main", 4),
   (⟨"main", [1, 1, 0, 0, 0], 0, none⟩, "main", 5), (⟨"main", [2], 0, none⟩, "main", 9)]

/-- `main`'s function of the source. -/
def srcMain : SourceFn := (src.fn? "main").getD default

/-- The inner match's statement. -/
def innerStmt : Tree := ((stmtAt srcMain.body [1, 1, 0]).map Tree.stmt).getD default

/-- What the inner match's row reads of its statement: the bindings in scope by source name, the
bound on its nesting, and its scrutinee. -/
def innerScope : List (String × String) := scopeAt srcMain [1, 1, 0]

def innerFuel : Nat := innerStmt.tokens.length * 4 + 8

def innerExpr : Tree := (innerStmt.kids.find? (·.prod == "expr")).getD default

/-- The hidden slot the result of a statement's call is taken from at phase 1. -/
def resultSlot (pos : SPos) (act : ActId) : Place := Place.binding act (hiddenName "result" pos)

/-- The source as a site code with no site, as the safety theorem takes it. -/
def siteCode : SiteCode := ⟨{ source := src, params := prm }, []⟩

/-- The variant a value of `Res` is, by its tag. -/
def resVariant : FTy → Owned → Option String
  | .result _ _, .agg _ 0 _ => some "Ok"
  | .result _ _, .agg _ 1 _ => some "Err"
  | _, _ => none

/-- The realization: the layout, each function's first point, the tags `Res` declares, and the
evaluation of an operand the safety theorem's realization has (`sourceOperand`). -/
def real : Realization FTy SourcePt where
  site := siteIn layout
  entry n :=
    if n = "main" then some ⟨"main", [0], 0, none⟩
    else if n = "run" then some ⟨"run", [0], 0, none⟩
    else if n = "read" then some ⟨"read", [0], 0, none⟩
    else none
  states _ _ := overlapAt []
  val _ _ _ := 0
  variantOf := resVariant
  okTag := 0
  errTag := 1
  operand := sourceOperand siteCode

/-! ## Rows by reduction -/

theorem rowAt_code (pt : SourcePt) (act : ActId) :
    Code.rowAt code pt act = sourceRowWith (fun q _ => q) prm src (Memo.info (∅ : Memo)) pt act := rfl

/-- With no position data computed ahead, the memo's lookup is `posInfo`, which reduces. -/
theorem info_empty : Memo.info (∅ : Memo) = posInfo := by
  funext f pos
  first
    | simp [Memo.info]
    | (unfold Memo.info; simp)

/-- Rewrite the row at a point of `code` so that its statement and its scope are looked up by
`posInfo`. -/
macro "unmemo" : tactic =>
  `(tactic| (rw [rowAt_code, info_empty]; unfold sourceRowWith))

open Lean Meta Elab Tactic in
/-- Put the row a `RowEnds` or `ReachesWith` goal is about, its last argument, in weak head
normal form, so that the step it begins with, or the match it is stuck at, shows. -/
elab "whnf_row" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOf ``RowEnds || t.isAppOf ``ReachesWith do
    throwError "whnf_row: the goal is about no row"
  let args := t.getAppArgs
  let row ← whnf args.back!
  replaceMainGoal [← g.replaceTargetDefEq (Lean.mkAppN t.getAppFn (args.pop.push row))]

/-- One step of a row's proof: the step the row begins with, or a split of the match it is
stuck at. -/
macro "row_step" : tactic =>
  `(tactic| (whnf_row; first
    | refine ReachesWith.here _ ?_
    | refine RowEnds.read _ _ fun _ => ?_
    | refine RowEnds.consume _ _ fun _ => ?_
    | refine RowEnds.write _ _ _ ?_
    | refine RowEnds.claim _ _ _ fun _ => ?_
    | refine RowEnds.outside _ ?_
    | refine RowEnds.finish _ ?_
    | refine ReachesWith.read _ _ fun _ => ?_
    | refine ReachesWith.consume _ _ fun _ => ?_
    | refine ReachesWith.write _ _ _ ?_
    | refine ReachesWith.claim _ _ _ fun _ => ?_
    | refine ReachesWith.outside _ ?_
    | split))

/-- The fixture's operation rows fail for no reason chapter 9's judgments exclude. -/
theorem operation_error {row : String} {targs : List String} {vs : List Owned} {why : String}
    (h : prm.operation row targs vs = .error why) : ¬ L6Stuck why := by
  change fixtureOperation row targs vs = .error why at h
  unfold fixtureOperation at h
  repeat' (first | split at h | (cases h <;> (unfold L6Stuck; decide)))

/-- A guard's test stops where the row that evaluates it does, or at a step no test has. -/
theorem rowTest_ends {row : Row Bool} (h : RowEnds (fun _ => True) (fun why => ¬ L6Stuck why) row) :
    TestEnds (fun why => ¬ L6Stuck why) (rowTest row) := by
  have other : ¬ L6Stuck "a guard that writes, consumes or claims" := by unfold L6Stuck; decide
  induction h with
  | read p k _ ih => exact .read p _ ih
  | consume _ _ _ _ => exact .outside _ other
  | write _ _ _ _ _ => exact .outside _ other
  | claim _ _ _ _ _ => exact .outside _ other
  | outside why h => exact .outside why h
  | finish c _ =>
    cases c
    case goto b => exact .result b
    all_goals exact .outside _ other

/-- The guard of an atomic statement stops for no reason chapter 9's judgments exclude: its test is
taken apart as the row that evaluates it is. -/
macro "guard_auto" : tactic =>
  `(tactic| (refine fun _ => (?_ : TestEnds _ _)
             first
              | exact TestEnds.result _
              | (refine rowTest_ends ?_
                 (repeat' row_step) <;> first
                  | exact True.intro
                  | (unfold L6Stuck; decide)
                  | exact literalValue_error ‹_›
                  | exact operation_error ‹_›)))

/-- What a row's steps leave: an end's control, or why a step is not defined. -/
macro "row_close" : tactic =>
  `(tactic| first
    | exact True.intro
    | rfl
    | exact ⟨_, rfl, rfl⟩
    | exact ⟨_, _, rfl, Or.inl ⟨rfl, _, _, rfl, rfl⟩⟩
    | exact structural_end rfl rfl
    | exact structural_next _ _ rfl rfl rfl (by decide)
    | exact Or.inl rfl
    | (unfold L6Stuck; decide)
    | contradiction
    | exact literalValue_error ‹_›
    | exact operation_error ‹_›
    | exact Or.inr (by unfold L6Stuck; decide)
    | exact Or.inr (literalValue_error ‹_›)
    | exact Or.inr (operation_error ‹_›)
    | guard_auto)

/-- Prove a row goal: take each of the row's steps, split each match it is stuck at, and close
what is left. -/
macro "row_auto" : tactic => `(tactic| ((repeat' row_step) <;> row_close))

/-- `row_auto` for a match's selection of a value: where no arm selects it, that it selects none is
by computation. -/
macro "no_arm_auto" : tactic =>
  `(tactic| ((repeat' row_step) <;> first
    | exact Or.inl ⟨rfl, _, rfl, rfl⟩
    | row_close))

/-! ## Rows and their ends -/

/-- A row with each return replaced by `k` of its values. -/
def retTo {P : Type} (k : List Owned → Row P) : Row P → Row P
  | .read p j => .read p fun h => retTo k (j h)
  | .consume p j mark => .consume p (fun h => retTo k (j h)) mark
  | .write p v n => .write p v (retTo k n)
  | .claim p u j => .claim p u fun h => retTo k (j h)
  | .outside why => .outside why
  | .finish (.ret rs) => k rs
  | .finish c => .finish c

theorem retTo_ret {P : Type} : ∀ row : Row P, retTo (fun rs => .finish (.ret rs)) row = row
  | .read p j => congrArg (Row.read p) (funext fun h => retTo_ret (j h))
  | .consume p j mark => congrArg (fun f => Row.consume p f mark) (funext fun h => retTo_ret (j h))
  | .write p v n => congrArg (Row.write p v) (retTo_ret n)
  | .claim p u j => congrArg (Row.claim p u) (funext fun h => retTo_ret (j h))
  | .outside _ => rfl
  | .finish c => by cases c <;> rfl

/-- A row each of whose ends is a return of values satisfying `ok` reaches any continuation of
held values put in place of its returns. -/
theorem reaches_retTo {P : Type} {ok : List Held → Prop} {out : String → Prop} {row : Row P}
    (h : RowEnds (fun c => ∃ vs, c = .ret vs ∧ ok (vs.map Held.owned)) out row) (k : List Held → Row P) :
    ReachesWith ok k out (retTo (fun vs => k (vs.map Held.owned)) row) := by
  induction h with
  | read p j _ ih => exact ReachesWith.read p _ ih
  | consume p j _ ih => exact ReachesWith.consume p _ ih
  | write p v n _ ih => exact ReachesWith.write p v _ ih
  | claim p u j _ ih => exact ReachesWith.claim p u _ ih
  | outside why hw => exact ReachesWith.outside why hw
  | finish c hc =>
    obtain ⟨vs, rfl, hvs⟩ := hc
    exact ReachesWith.here (vs.map Held.owned) hvs

theorem rowEnds_mono {P : Type} {ctl ctl' : Control P → Prop} {out out' : String → Prop} {row : Row P}
    (hc : ∀ c, ctl c → ctl' c) (ho : ∀ w, out w → out' w) (h : RowEnds ctl out row) :
    RowEnds ctl' out' row := by
  induction h with
  | read p k _ ih => exact RowEnds.read p k ih
  | consume p k _ ih => exact RowEnds.consume p k ih
  | write p v n _ ih => exact RowEnds.write p v n ih
  | claim p u k _ ih => exact RowEnds.claim p u k ih
  | outside why hw => exact RowEnds.outside why (ho why hw)
  | finish c hc' => exact RowEnds.finish c (hc c hc')

theorem eq_single : ∀ rs : List Held, rs.length = 1 → ∃ x, rs = [x]
  | [x], _ => ⟨x, rfl⟩
  | [], h => absurd h (by decide)
  | _ :: _ :: _, h => absurd (Nat.succ.inj h) (Nat.succ_ne_zero _)

/-- Two bindings of one activation with distinct names do not overlap. -/
theorem bindings_apart {act : ActId} {x y : String} (h : x ≠ y) :
    (Place.binding act x).overlaps (Place.binding act y) = false := by
  have hxy : Root.binding act y ≠ Root.binding act x := fun e => Root.noConfusion e fun _ e2 => h e2.symm
  have hyx : Root.binding act x ≠ Root.binding act y := fun e => Root.noConfusion e fun _ e2 => h e2
  first
    | simp [Place.overlaps, Place.covers, Place.binding, hxy, hyx]
    | (unfold Place.overlaps Place.covers Place.binding
       simp only [beq_eq_false_iff_ne.mpr hxy, beq_eq_false_iff_ne.mpr hyx, Bool.false_and, Bool.or_self])

/-- The construct table's return of one held value. -/
def retList (h : Held) : Row SourcePt :=
  match ownedAll [h] with
  | some vs => .finish (.ret vs)
  | none => .outside whyReturnRef

theorem returnsHeld_list (h : Held) : ReturnsHeld [h] (retList h) := by
  cases h with
  | owned v => exact (rfl : retList (.owned v) = .finish (.ret [v]))
  | ref p => exact (⟨whyReturnRef, rfl, notL6_returnRef⟩ : ∃ why, retList (.ref p) = .outside why ∧ ¬ L6Stuck why)
  | range b es =>
    exact (⟨whyReturnRef, rfl, notL6_returnRef⟩ : ∃ why, retList (.range b es) = .outside why ∧ ¬ L6Stuck why)

/-! ## How a return sink takes a held result [OWN-16]

A result whose type has copy may be read; any other is consumed. -/

/-- A row that reads a held result whose type has copy takes it to the return. -/
example (p : Place) (t : FTy) : TakesToReturn (fun _ => true) [(p, t)] [] (.read p retList) :=
  ⟨retList, Or.inr ⟨rfl, rfl⟩, fun h => returnsHeld_list h⟩

/-- A row that only reads a held result whose type has no copy does not. -/
example (p : Place) (t : FTy) : ¬ TakesToReturn (fun _ => false) [(p, t)] [] (.read p retList) := by
  rintro ⟨_, eq | ⟨copy, _⟩, _⟩
  · cases eq
  · cases copy

/-- The same row consuming that result does. -/
example (p : Place) (t : FTy) : TakesToReturn (fun _ => false) [(p, t)] [] (.consume p retList) :=
  ⟨retList, Or.inl rfl, fun h => returnsHeld_list h⟩

/-! ## The node each row realizes -/

theorem node_exit {f : Fn FTy Clause} {b : BodyView FTy} {pt : SourcePt} {act : ActId} {i : Nat}
    (hi : i = b.normalExit) (h : Code.rowAt code pt act = .outside whyNormalExit) :
    NodeRealized code prog real f b pt act i := by
  unfold NodeRealized
  simp only [ite_eq_left hi]
  exact h

theorem node_sink {f : Fn FTy Clause} {b : BodyView FTy} {pt : SourcePt} {act : ActId} {i : Nat}
    {p : Place} (hi : i ≠ b.normalExit) (hs : i = b.returnSink)
    (hrow : Code.rowAt code pt act = .consume p retList)
    (hone : f.boundary.results.length = 1) :
    NodeRealized code prog real f b pt act i := by
  have hx : ∃ qs : List Place, qs.length = f.boundary.results.length ∧
      TakesToReturn (real.states f.name b.returnSink).tc.copy (qs.zip f.boundary.results) [] (Code.rowAt code pt act) := by
    obtain ⟨t, only⟩ := List.length_eq_one_iff.mp hone
    refine ⟨[p], hone.symm, ?_⟩
    rw [only]
    exact ⟨retList, Or.inl hrow, fun h => returnsHeld_list h⟩
  unfold NodeRealized
  simp only [ite_eq_right hi, ite_eq_left hs]
  exact hx

/-- A return node whose row ends only in returns of one value for each declared result: its
evaluation is the row with its returns left to the continuation, and its return is at once
(`retAll`). -/
theorem node_retEnds {f : Fn FTy Clause} {b : BodyView FTy} {pt : SourcePt} {act : ActId} {i : Nat}
    {w : List (PassMode × FTy)} (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .ret w)
    (h : RowEnds (fun c => ∃ vs, c = .ret vs ∧ (vs.map Held.owned).length = f.boundary.results.length)
      (fun why => ¬ L6Stuck why) (Code.rowAt code pt act)) :
    NodeRealized code prog real f b pt act i :=
  node_ret hi hr hn (fun k => retTo (fun vs => k (vs.map Held.owned)) (Code.rowAt code pt act)) retAll
    ((congrArg (fun k => retTo k (Code.rowAt code pt act)) (funext fun vs => retAll_owned vs)).trans
      (retTo_ret _)).symm
    (fun k => reaches_retTo h k) (fun rs _ => Or.inl (returnsHeld_retAll rs))

/-- The forwarding construct: its row consumes the call's result and dispatches on it. -/
theorem node_propagate {f : Fn FTy Clause} {b : BodyView FTy} {pt : SourcePt} {act : ActId} {i : Nat}
    {m : PassMode} {t : FTy} {place : Place} {rest : Row SourcePt} {onErr : Held → Row SourcePt}
    (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .propagate m t)
    (ho : real.operand pt act = fun k => .consume (resultSlot pt.pos act) fun h => k (none, h))
    (hrow : Code.rowAt code pt act = .consume (resultSlot pt.pos act)
      (propagateCont (forwardOutcome real.okTag real.errTag) (fun x => .write place (.owned x) rest) onErr))
    (hrest : RowEnds ownedByNoKind (fun why => ¬ L6Stuck why) rest)
    (hret : ReturnsWith code real f b act fun rs => onErr (rs.headD (.owned .unit))) :
    NodeRealized code prog real f b pt act i := by
  have hx : ForwardingRow code real f b pt act (fun k => .consume (resultSlot pt.pos act) fun h => k h)
      (fun x => .write place (.owned x) rest) onErr :=
    ⟨hrow, fun _ => ReachesWith.consume _ _ fun h => ReachesWith.here h trivial, ⟨place, rest, fun _ => rfl, hrest⟩,
      fun rs => onErr (rs.headD (.owned .unit)), fun _ => rfl, hret⟩
  unfold NodeRealized
  simp only [ite_eq_right hi, ite_eq_right hr, hn, ho]
  exact ⟨_, _, hx⟩

/-- A match whose scrutinee is a call's result: its row consumes the result and selects. -/
theorem node_matchConsume {f : Fn FTy Clause} {b : BodyView FTy} {pt : SourcePt} {act : ActId} {i : Nat}
    {t : FTy} {arms : List (List Label)} {hasElse : Bool} {sel : Held → Row SourcePt}
    (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .matchOn t arms hasElse)
    (ho : real.operand pt act = fun k => .consume (resultSlot pt.pos act) fun h => k (none, h))
    (hrow : Code.rowAt code pt act = .consume (resultSlot pt.pos act) sel)
    (hends : ∀ h, RowEnds ownedByNoKind (NoArmFor real t arms hasElse h) (sel h)) :
    NodeRealized code prog real f b pt act i := by
  have hx : MatchRow code real pt act t arms hasElse (fun k => .consume (resultSlot pt.pos act) fun h => k (none, h))
      (fun x => sel x.2) :=
    ⟨hrow, fun _ => ReachesWith.consume _ _ fun h => ReachesWith.here (none, h) trivial, fun x => hends x.2⟩
  unfold NodeRealized
  simp only [ite_eq_right hi, ite_eq_right hr, hn, ho]
  exact ⟨_, hx⟩

/-- A match whose scrutinee enters no function: its row is the scrutinee's evaluation by
`withExpr`, handed to the selection, each of whose ends no judgment of chapter 9 excludes. -/
theorem node_matchExpr {f : Fn FTy Clause} {b : BodyView FTy} {pt : SourcePt} {act : ActId} {i : Nat}
    {t : FTy} {arms : List (List Label)} {hasElse : Bool} {sel : Held → Row SourcePt}
    (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .matchOn t arms hasElse)
    (ho : real.operand pt act =
      fun k => withExpr prm src act innerScope innerFuel innerExpr fun h => k (none, h))
    (hrow : Code.rowAt code pt act = withExpr prm src act innerScope innerFuel innerExpr sel)
    (hev : ∀ k : Option Place × Held → Row SourcePt, ReachesWith (fun _ => True) k (fun why => ¬ L6Stuck why)
      (withExpr prm src act innerScope innerFuel innerExpr fun h => k (none, h)))
    (hall : ∀ h, RowEnds ownedByNoKind (fun why => ¬ L6Stuck why) (sel h)) :
    NodeRealized code prog real f b pt act i := by
  have hx : MatchRow code real pt act t arms hasElse
      (fun k => withExpr prm src act innerScope innerFuel innerExpr fun h => k (none, h)) (fun x => sel x.2) :=
    ⟨hrow, hev, fun x => rowEnds_mono (fun _ hc => hc) (fun _ hw => Or.inr hw) (hall x.2)⟩
  unfold NodeRealized
  simp only [ite_eq_right hi, ite_eq_right hr, hn, ho]
  exact ⟨_, hx⟩

/-! ## Each point -/

theorem read_0 (act : ActId) : NodeRealized code prog real fnRead bodyRead ⟨"read", [0], 0, none⟩ act 0 :=
  node_retEnds (by decide) (by decide) rfl (by unmemo; row_auto)

theorem read_1 (act : ActId) : NodeRealized code prog real fnRead bodyRead ⟨"read", [1], 0, none⟩ act 2 :=
  node_exit rfl (by unmemo; rfl)

theorem run_0 (act : ActId) : NodeRealized code prog real fnRun bodyRun ⟨"run", [0], 0, none⟩ act 0 :=
  node_source (by decide) (by decide) rfl rfl rfl (by unmemo; row_auto)

theorem run_0_1 (act : ActId) : NodeRealized code prog real fnRun bodyRun ⟨"run", [0], 1, none⟩ act 1 := by
  apply node_propagate (by decide) (by decide) rfl (by rfl)
  · unmemo; rfl
  · row_auto
  · first | intro rs hlen | (unfold ReturnsWith; intro rs hlen)
    obtain ⟨h, rfl⟩ := eq_single _ (hlen.trans rfl)
    refine Or.inr ⟨[Place.binding act (hiddenName "ret0" [0])],
      [hiddenName "result" [0], "buf", "flag"], [(Place.binding act "buf", fun _ => [])],
      ⟨"run", [0], 4, none⟩, ⟨_, rfl, rfl⟩, ?_, ?_, rfl,
      ⟨retList, Or.inl (by unmemo; rfl), fun h => returnsHeld_list h⟩⟩
    · intro x hx q hq
      simp only [List.mem_singleton] at hx hq
      subst hx hq
      exact bindings_apart (by decide)
    · intro q hq ends
      simp only [List.mem_singleton] at hq
      subst hq
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp ends
      injection (show Root.binding act b = Root.binding act (hiddenName "ret0" [0]) from eq) with _ same
      subst same
      exact absurd hb (by decide)

theorem run_0_4 (act : ActId) : NodeRealized code prog real fnRun bodyRun ⟨"run", [0], 4, none⟩ act 3 :=
  node_sink (by decide) rfl (by unmemo; rfl) rfl

theorem run_1 (act : ActId) : NodeRealized code prog real fnRun bodyRun ⟨"run", [1], 0, none⟩ act 2 :=
  node_retEnds (by decide) (by decide) rfl (by unmemo; row_auto)

theorem run_2 (act : ActId) : NodeRealized code prog real fnRun bodyRun ⟨"run", [2], 0, none⟩ act 4 :=
  node_exit rfl (by unmemo; rfl)

theorem main_0 (act : ActId) : NodeRealized code prog real fnMain bodyMain ⟨"main", [0], 0, none⟩ act 0 :=
  node_other (by decide) (by decide) rfl (by unmemo; row_auto)

theorem main_1 (act : ActId) : NodeRealized code prog real fnMain bodyMain ⟨"main", [1], 0, none⟩ act 1 :=
  node_source (by decide) (by decide) rfl rfl rfl (by unmemo; row_auto)

/-- The match on `run`'s result: a value of neither variant selects no arm, and the value of
each variant goes on in its arm. -/
theorem main_1_1 (act : ActId) : NodeRealized code prog real fnMain bodyMain ⟨"main", [1], 1, none⟩ act 2 := by
  apply node_matchConsume (by decide) (by decide) rfl (by rfl)
  · unmemo; rfl
  · intro h
    cases h
    case owned v =>
      cases v
      case agg hp t ps => rcases t with _ | _ | t <;> no_arm_auto
      all_goals no_arm_auto
    all_goals no_arm_auto

/-- The call's result leaves scope on the edge into each arm, in a row of its own. -/
theorem main_1_leave0 (act : ActId) :
    NodeRealized code prog real fnMain bodyMain ⟨"main", [1], leavePhase 0, none⟩ act 6 :=
  node_other (by decide) (by decide) rfl (by unmemo; row_auto)

theorem main_1_leave1 (act : ActId) :
    NodeRealized code prog real fnMain bodyMain ⟨"main", [1], leavePhase 1, none⟩ act 7 :=
  node_other (by decide) (by decide) rfl (by unmemo; row_auto)

theorem main_1_0_0 (act : ActId) : NodeRealized code prog real fnMain bodyMain ⟨"main", [1, 0, 0], 0, none⟩ act 3 :=
  node_retEnds (by decide) (by decide) rfl (by unmemo; row_auto)

/-- The match on `k +wrap 1_u8`: its evaluation reads `k`, reads the literal and computes, over
every continuation. -/
theorem main_1_1_0 (act : ActId) : NodeRealized code prog real fnMain bodyMain ⟨"main", [1, 1, 0], 0, none⟩ act 4 := by
  apply node_matchExpr (by decide) (by decide) rfl (by rfl)
  · unmemo; rfl
  · intro k
    row_auto
  · intro h
    row_auto

theorem main_1_1_0_0_0 (act : ActId) :
    NodeRealized code prog real fnMain bodyMain ⟨"main", [1, 1, 0, 0, 0], 0, none⟩ act 5 :=
  node_retEnds (by decide) (by decide) rfl (by unmemo; row_auto)

theorem main_2 (act : ActId) : NodeRealized code prog real fnMain bodyMain ⟨"main", [2], 0, none⟩ act 9 :=
  node_exit rfl (by unmemo; rfl)

/-- Every point the layout places realizes its node. -/
theorem nodesRealized : EachSite (fun pt fn i => ∀ (act : ActId) (f : Fn FTy Clause) (b : BodyView FTy),
    prog.fn? fn = some f → f.body = some b → NodeRealized code prog real f b pt act i) layout :=
  ⟨site_at rfl rfl read_0, site_at rfl rfl read_1, site_at rfl rfl run_0, site_at rfl rfl run_0_1,
    site_at rfl rfl run_0_4, site_at rfl rfl run_1, site_at rfl rfl run_2, site_at rfl rfl main_0,
    site_at rfl rfl main_1, site_at rfl rfl main_1_1, site_at rfl rfl main_1_leave0,
    site_at rfl rfl main_1_leave1, site_at rfl rfl main_1_0_0, site_at rfl rfl main_1_1_0, site_at rfl rfl main_1_1_0_0_0, site_at rfl rfl main_2, trivial⟩

example : ∀ (pt : SourcePt) (act : ActId) (fn : String) (i : Nat) (f : Fn FTy Clause) (b : BodyView FTy),
    real.site pt = some (fn, i) → prog.fn? fn = some f → f.body = some b →
      NodeRealized code prog real f b pt act i := by
  intro pt act fn i f b hs hf hb
  exact eachSite_mem _ pt fn i layout nodesRealized (siteIn_mem layout pt (fn, i) hs) act f b hf hb

/-! ## The structural graph -/

theorem entries_placed : ∀ (fn : String) (f : Fn FTy Clause) (b : BodyView FTy) (e : SourcePt),
    prog.fn? fn = some f → f.body = some b → real.entry fn = some e → real.site e = some (fn, b.entry) := by
  intro fn f b e hf hb he
  have hm : f ∈ prog := List.mem_of_find?_eq_some hf
  have hp : (f.name == fn) = true := by
    first
      | exact List.find?_some hf
      | exact (List.find?_eq_some_iff_append.mp hf).1
  simp [prog] at hm
  rcases hm with rfl | rfl | rfl
  all_goals
    have hn := beq_iff_eq.mp hp
    subst hn
    cases hb
    first
      | (cases he; rfl)
      | (obtain rfl := (Option.some.inj he).symm; rfl)

theorem read_0_s (act : ActId) :
    RowEnds (StructuralCtl real "read" bodyRead 0) (fun _ => True) (Code.rowAt code ⟨"read", [0], 0, none⟩ act) := by
  unmemo; row_auto

theorem read_1_s (act : ActId) :
    RowEnds (StructuralCtl real "read" bodyRead 2) (fun _ => True) (Code.rowAt code ⟨"read", [1], 0, none⟩ act) := by
  unmemo; row_auto

theorem run_0_s (act : ActId) :
    RowEnds (StructuralCtl real "run" bodyRun 0) (fun _ => True) (Code.rowAt code ⟨"run", [0], 0, none⟩ act) := by
  unmemo; row_auto

theorem run_0_1_s (act : ActId) :
    RowEnds (StructuralCtl real "run" bodyRun 1) (fun _ => True) (Code.rowAt code ⟨"run", [0], 1, none⟩ act) := by
  unmemo; row_auto

theorem run_0_4_s (act : ActId) :
    RowEnds (StructuralCtl real "run" bodyRun 3) (fun _ => True) (Code.rowAt code ⟨"run", [0], 4, none⟩ act) := by
  unmemo; row_auto

theorem run_1_s (act : ActId) :
    RowEnds (StructuralCtl real "run" bodyRun 2) (fun _ => True) (Code.rowAt code ⟨"run", [1], 0, none⟩ act) := by
  unmemo; row_auto

theorem run_2_s (act : ActId) :
    RowEnds (StructuralCtl real "run" bodyRun 4) (fun _ => True) (Code.rowAt code ⟨"run", [2], 0, none⟩ act) := by
  unmemo; row_auto

theorem main_0_s (act : ActId) :
    RowEnds (StructuralCtl real "main" bodyMain 0) (fun _ => True) (Code.rowAt code ⟨"main", [0], 0, none⟩ act) := by
  unmemo; row_auto

theorem main_1_s (act : ActId) :
    RowEnds (StructuralCtl real "main" bodyMain 1) (fun _ => True) (Code.rowAt code ⟨"main", [1], 0, none⟩ act) := by
  unmemo; row_auto

theorem main_1_1_s (act : ActId) :
    RowEnds (StructuralCtl real "main" bodyMain 2) (fun _ => True) (Code.rowAt code ⟨"main", [1], 1, none⟩ act) := by
  unmemo
  row_step
  rename_i h
  cases h
  case owned v =>
    cases v
    case agg hp t ps => rcases t with _ | _ | t <;> row_auto
    all_goals row_auto
  all_goals row_auto

theorem main_1_leave0_s (act : ActId) :
    RowEnds (StructuralCtl real "main" bodyMain 6) (fun _ => True)
      (Code.rowAt code ⟨"main", [1], leavePhase 0, none⟩ act) := by
  unmemo; row_auto

theorem main_1_leave1_s (act : ActId) :
    RowEnds (StructuralCtl real "main" bodyMain 7) (fun _ => True)
      (Code.rowAt code ⟨"main", [1], leavePhase 1, none⟩ act) := by
  unmemo; row_auto

theorem main_1_0_0_s (act : ActId) :
    RowEnds (StructuralCtl real "main" bodyMain 3) (fun _ => True)
      (Code.rowAt code ⟨"main", [1, 0, 0], 0, none⟩ act) := by
  unmemo; row_auto

theorem main_1_1_0_s (act : ActId) :
    RowEnds (StructuralCtl real "main" bodyMain 4) (fun _ => True)
      (Code.rowAt code ⟨"main", [1, 1, 0], 0, none⟩ act) := by
  unmemo; row_auto

theorem main_1_1_0_0_0_s (act : ActId) :
    RowEnds (StructuralCtl real "main" bodyMain 5) (fun _ => True)
      (Code.rowAt code ⟨"main", [1, 1, 0, 0, 0], 0, none⟩ act) := by
  unmemo; row_auto

theorem main_2_s (act : ActId) :
    RowEnds (StructuralCtl real "main" bodyMain 9) (fun _ => True) (Code.rowAt code ⟨"main", [2], 0, none⟩ act) := by
  unmemo; row_auto

/-- Every point the layout places goes on at its node's successors. -/
theorem structuralSites : EachSite (fun pt fn i => ∀ (act : ActId) (f : Fn FTy Clause) (b : BodyView FTy),
    prog.fn? fn = some f → f.body = some b →
      RowEnds (StructuralCtl real fn b i) (fun _ => True) (Code.rowAt code pt act)) layout :=
  ⟨structural_at rfl rfl read_0_s, structural_at rfl rfl read_1_s, structural_at rfl rfl run_0_s,
    structural_at rfl rfl run_0_1_s, structural_at rfl rfl run_0_4_s, structural_at rfl rfl run_1_s,
    structural_at rfl rfl run_2_s, structural_at rfl rfl main_0_s, structural_at rfl rfl main_1_s,
    structural_at rfl rfl main_1_1_s, structural_at rfl rfl main_1_leave0_s,
    structural_at rfl rfl main_1_leave1_s, structural_at rfl rfl main_1_0_0_s, structural_at rfl rfl main_1_1_0_s,
    structural_at rfl rfl main_1_1_0_0_0_s, structural_at rfl rfl main_2_s, trivial⟩

example : ControlCellsStructural code prog real := by
  refine ⟨⟨"main", fnMain, bodyMain, rfl, rfl, rfl, 0, rfl, .here (by decide)⟩, ?_, ?_, numbered_of prog (by decide)⟩
  · intro fn f b e hf hb he
    refine ⟨_, entries_placed fn f b e hf hb he, .here ?_⟩
    have mem := List.mem_of_find?_eq_some hf
    simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> cases hb <;> decide
  intro pt act fn i f b hs hf hb
  exact eachSite_mem _ pt fn i layout structuralSites (siteIn_mem layout pt (fn, i) hs) act f b hf hb

/-! ## The failure path on the machine -/

/-- The first machine, within `n` steps of the interpreter from `m`, at which the root
context's innermost activation is at `target`. -/
def firstAt (target : SourcePt) : Nat → Machine SourcePt → Option (Machine SourcePt)
  | 0, _ => none
  | n + 1, m =>
    match m.strands.head?.bind (·.frames.head?) with
    | some fr => if fr.point = target then some m else (pick code {} m).bind (firstAt target n)
    | none => none

/-- The machine at which `main` goes on once `run` has returned. -/
def afterRun : Option (Machine SourcePt) := firstAt ⟨"main", [1], 1, none⟩ 200 (Machine.start code)

-- `main` receives the failure `read` returned, unchanged.
#guard match afterRun with
  | some m => m.store.get? (Place.binding ([], 0) (hiddenName "result" [1])) ==
      some (.owned (.agg false 1 (.full (.int 8 false 7) .nil)))
  | none => false

-- `run`'s failure exit released `buf` before `main` went on.
#guard match afterRun with
  | some m => m.trace.any fun e => e.kind == .access { kind := .consume, place := Place.binding ([], 1) "buf" }
  | none => false

-- `main` takes the failure arm and ends with `k`.
#guard match Kernel.run code {} 1000 with
  | .ended h _ => Fixture.resultStatus h == some 7
  | _ => false

-- The end of `main`'s body is not defined, for the reason chapter 9's judgments exclude.
#guard match Code.rowAt code ⟨"main", [2], 0, none⟩ ([], 0) with
  | .outside why => why == whyNormalExit
  | _ => false

end Probe.RowsRealized
