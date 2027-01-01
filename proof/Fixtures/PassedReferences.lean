import Whitefoot.SafetyPremises.Rows
import Whitefoot.StateTypesProof
import Whitefoot.EventReads
import Fixtures.PassedOwnership
import Fixtures.OwnershipCases
import Fixtures.TakenParts
import Fixtures.TemporaryBases
import Fixtures.TwoViews
import Whitefoot.ViewsAgree

/-!
# The references a call passes, along real runs

`RowsPassArguments` (`Whitefoot/EntryReturnStatements.lean`) says of each
reference a call passes that it is live where the arguments have been evaluated
(`LiveReference`), that what it refers to is of its parameter's type in the
store the call's row leaves (`captureTyped`), and that this is what was there
when the arguments had been evaluated. Here the acts that evaluate the arguments
of every call a program's run makes are taken one by one, and each clause is
decided of each reference passed. The two ways a reference is live are told
apart: a reference read from a variable is one a valid binding holds, and one the
statement forms is live by the act that made it alone.

A program is run as it is written, whatever acceptance says of it. The last part
has the programs chapter 7 refuses.
-/

namespace PassedReferences

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

/-! ## The clauses -/

/-- An act that was taken, with the state, the arrival and the valuation before
it. -/
structure Taken (σ : StateSetting) where
  st : State σ
  a : ArrivalAt σ
  v : SValuation
  act : Act σ

/-- The acts taken one after another, and what they lead to. -/
def takeAll {σ : StateSetting} [DecidableEq σ.Ty] (history : HistoryOf σ) (later : SValuation) :
    State σ → List (Act σ) → ArrivalAt σ → SValuation → Option (List (Taken σ) × State σ × ArrivalAt σ × SValuation)
  | st, [], a, v => some ([], st, a, v)
  | st, act :: acts, a, v => do
    let (b, w) ← takeActsWith history later st [act] a v
    let (steps, last) ← takeAll history later (st.perform act) acts b w
    return (⟨st, a, v, act⟩ :: steps, last)

/-- Whether a valid binding of the state holds the reference value. -/
def heldB {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation) (ref : String) : Bool :=
  heldReferenceValid st a v ref && !(st.holdersOf ref).isEmpty

/-- `LiveReference.made`, of a value that holds `h`: one of the acts gave it its
name and none since ends it. What that act starts from is live there, held or
made in turn. -/
def madeB {σ : StateSetting} [DecidableEq σ.Ty] : Nat → List (Taken σ) → String → Held → Bool
  | 0, _, _, _ => false
  | n + 1, steps, x, h =>
    (List.range steps.length).any fun i => (steps[i]?).any fun s =>
      !s.st.has x && (s.st.perform s.act).has x && s.act.givesReference &&
        ((steps.drop (i + 1)).all fun later => !(later.act.ends later.st later.v later.a).any h.endedBy) &&
        s.act.divides.all fun parent => heldB s.st s.a s.v parent ||
          (contentIn (evalAll σ s.v s.st) (s.st.canon parent)).any (madeB n (steps.take i) (s.st.canon parent))

/-- What is found of a reference a call passes. -/
structure Found where
  param : String
  /-- A valid binding holds it. -/
  held : Bool
  /-- An act of the statement made it, and none since ended it. -/
  made : Bool
  /-- What it refers to is of the parameter's type, in the mode of the entry. -/
  typed : Bool
  /-- What it refers to is what was there after the arguments. -/
  same : Bool
  /-- The call passes it under the parameter's name. -/
  passed : Bool
  deriving BEq, Repr

section Effects

open Probe.Calls

/-- The examples have two fields at most and no shadowing. Use the two
field numbers consistently on the reference and on the update target. -/
private def pathOf (q : Place) : Except String CodePath := do
  let root ← match q.root with
    | .binding _ n => pure (SRoot.binding (n.takeWhile (· != '@')).toString)
    | .state _ => pure (.state "value")
    | _ => throw "unexpected argument root"
  let steps ← q.path.mapM fun i => match i with
    | 0 => pure (RStep.field "left")
    | 1 => pure (.field "right")
    | _ => throw s!"unexpected argument field {i}"
  return ⟨root, steps⟩

/-- A part move consumed the owner in the preceding row. Its temporary
holds the part at the call, but EFF-5 compares the original owner. -/
private def consumedPath (m : Machine SourcePt) (f : Frame SourcePt) (events : List RowEvent) :
    Except String CodePath := do
  if f.point.phase == afterPartMove then
    let some p := m.trace.toList.findSome? (fun e => match e.kind with
      | .access a => match a.place.root with
        | .binding act _ => if act == f.act && a.kind == .consume && a.place.path.length == 1 then
            some ({ a.place with path := [] } : Place) else none
        | _ => none
      | _ => none) | throw "missing part move"
    return ← pathOf p
  let [a] := (RowEvent.accesses events).filter (·.kind == .consume) | throw "expected one move"
  pathOf a.place

/-- Read the boundary from the declaration and the argument paths from
the executed row. All effects in this fragment name whole parameters. No pair
depends on comparing the endpoints of two runs. -/
private def effectsAt (prm : RowParams) (src : Source) (m : Machine SourcePt) (f : Frame SourcePt) (fn : String)
    (args : List (String × Held)) (events : List RowEvent) (arrayProbe : Bool) : Except String (Bool × Bool) := do
  let some decl := src.decls.find? (fun d => d.prod == "fn_decl" && (readFn d).name == fn)
    | throw s!"missing declaration {fn}"
  let g := readFn decl
  let reads := writtenEffects decl "reads"
  let writes := writtenEffects decl "writes"
  unless (reads ++ writes).all (·.2.isEmpty) do
    throw "unsupported effect"
  let ps := g.modes.map fun (x, mode) =>
    { name := x, mode, type := if mode == .ref && !arrayProbe then FTy.u64 else .record : BoundaryParam FTy }
  let target := bnd ps ((reads.map fun (x, _) => ent .reads x []) ++
    (writes.map fun (x, _) => ent .writes x [])) g.waits
  let actuals ← g.modes.mapM fun (x, mode) => do
    let some v := args.lookup x | throw s!"missing {fn}.{x}"
    match mode, v with
    | .owned, .owned _ => return CallArg.byValue true (some (← consumedPath m f events)) [] x
    | .ref, .ref p _ => return .ref [← pathOf p]
    | .ref, .range b es _ | .rangeRef, .range b es _ =>
      unless mode == .rangeRef || arrayProbe do throw s!"wrong mode of {fn}.{x}"
      let base ← pathOf b.toPlace
      return .ref [{ base with steps := base.steps ++ [.range "lo" (if es.isEmpty then "lo" else "hi")] }]
    | _, _ => throw s!"wrong mode of {fn}.{x}"
  let some caller := src.fn? f.point.fn | throw "no caller"
  let some statement := stmtAt caller.body f.point.pos | throw "no caller statement"
  let updates := (updateOf prm src statement.stmt).isSome ||
    (targetUpdateOf? prm src caller.name statement.stmt).isSome
  let site : CallSite := { callee := fn, args := actuals, updates }
  let self := bnd [] [] caller.waits
  let prog : Prog FTy Clause := { name := caller.name, boundary := self, body := some (callBody site) } ::
    calleesOf [(fn, target)]
  let state := overlapAt [] (if caller.waits then [("value", FTy.u64)] else [])
  let failure := callCheck prog self state 0 site
  if let some reason := failure then
    unless (match reason with | .eff5 .. => true | _ => false) do throw "unexpected rejection before EFF-5"
  return (failure.isNone, coarseCallsOk prog (fun _ _ => state))

end Effects

/-- Changes a control makes: to the mode the entry reads a parameter in, and to
what the row's store has at a place. -/
structure Change where
  mode : Option RangeMode → Option RangeMode := id
  store : Option Held → Option Held := id
  moved : Option String := none
  judgments : Bool × Bool := (true, true)

/-- What is found of the references each call of a program's run passes, by the
function called. -/
private def passedIn (prm : RowParams) (r : Followed) (change : Change) (arrayProbe : Bool) :
    Except String (List (String × List Found)) := do
  let code : SourceCode := { source := r.src, params := prm }
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) =>
      show Except String (List (String × List Found)) from do
    let some f := atPoint k.prev | return []
    let some (_, before, info) := r.sym.owedCalls.find? (·.1 == SPt.of f.point) | return []
    let some strand := k.prev.strand? [] | return []
    let .ok store events (.call _ args _ _) := execRow strand.reach (Code.rowAt code f.point f.act) k.prev.store [] | return []
    if !info.refs.isEmpty then
      let found ← effectsAt prm r.src k.prev f info.callee args events arrayProbe
      unless found == change.judgments do
        throw s!"{info.callee}: callCheck and coarseCallsOk gave {repr found}"
    let st ← r.stateOf f
    let at_ := s!"{f.point.fn} {f.point.pos} {f.point.phase}"
    let some (k', g) := (r.carries.drop (i + 1)).findSome? (fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | .error s!"{at_} does not go on"
    let some (steps, now, b, w) := takeAll recorded (r.value k' g) st before (r.read k f) (r.value k f)
      | let first := (List.range before.length).find? fun n =>
          (takeAll recorded (r.value k' g) st (before.take (n + 1)) (r.read k f) (r.value k f)).isNone
        .error s!"{at_}: act {first} of {before.length} is not taken"
    if let some param := change.moved.filter (fun _ => !info.refs.isEmpty) then
      let some old := args.lookup param | .error s!"{at_}: missing {param}"
      unless (RowEvent.accesses events).any (fun e => e.kind == .consume && e.place.path.isEmpty &&
          sameHeld (k.prev.store.get? e.place) (some old) && (store.get? e.place).isNone) do
        throw s!"{at_}: no whole binding consumed for {param}"
    let ranges := (((r.src.fn? info.callee).bind r.params.entry).map (·.ranges)).getD []
    let each ← info.refs.mapM fun ((x, ref) : String × String) => show Except String Found from do
      let name := now.canon ref
      let some h := contentIn (evalAll _ w now) name | .error s!"{at_}: {x} has no value"
      let some rty := (now.tyOf name).bind (tracedOf r.d).referent | .error s!"{at_}: {x} is no reference"
      let base := match h with
        | .ref p _ => some p
        | .range p _ _ => some p.toPlace
        | .owned _ => none
      return {
        param := x
        held := heldB now b w ref
        made := madeB 8 steps name h
        typed := base.any fun q => captureTyped (tracedOf r.d) rty (change.mode (ranges.lookup x)) store q h
        same := (heldPlaces h).all fun q => sameHeld (b.store.get? q) (change.store (store.get? q))
        passed := args.any fun (y, u) => y == x && sameHeld (some u) (some h) }
    return if each.isEmpty then [] else [(info.callee, each)]
  return found.flatten

def passed (prm : RowParams) (text : String) (change : Change := {}) : Except String (List (String × List Found)) := do
  passedIn prm (← followRun prm text) change false

/-- A reference a variable holds, and one the statement forms, of which every
other clause holds. -/
def held (x : String) : Found := { param := x, held := true, made := false, typed := true, same := true, passed := true }
def made (x : String) : Found := { held x with held := false, made := true }

/-- Fails the build unless what is found is `want`. -/
def expectPassed (what : String) (want : List (String × List Found))
    (found : Except String (List (String × List Found))) : IO Unit :=
  expectRun what (· == want) found

def here (text : String) := passed DeclaredPlaces.params text

/-! ## Programs -/

def seeDecl := "fn see(slot: &u64) -> made: u64 reads(slot) {\n  let n = slot^;\n  return n;\n}\n\n"
def runDecl := "fn first(run: &[u64]) -> made: u64 pure {\n  return 4_u64;\n}\n\n"
def takeDecl := "fn take(slot: &u64, purse: Purse) -> made: u64 reads(slot) {\n" ++
  "  let Purse(count: c, token: t) = move purse;\n  let Token(number: n, mark: m) = move t;\n  let k = slot^;\n  return k;\n}\n\n"

def pair := "  let s = Pair(left: 1_u64, right: 2_u64);"
def cells := "  let v = array_filled::<u64, 4>(value: 1_u64);"

def variable_ := program (pairDecl ++ seeDecl) [pair, "  let r = &s.left;", "  let a = see(slot: r);", "  let e = a;"]
def temporary := program (pairDecl ++ seeDecl) [pair, "  let a = see(slot: &s.left);", "  let e = a;"]
def below := program (pairDecl ++ seeDecl) [pair, "  let r = &s;", "  let a = see(slot: &r^.right);", "  let e = a;"]
def run_ := program runDecl [cells, "  let a = first(run: &v[1_u64..3_u64]);", "  let e = a;"]
def runBelow := program runDecl [cells, "  let r = &v[0_u64..3_u64];", "  let a = first(run: &r^[1_u64..2_u64]);", "  let e = a;"]
def emptyBeside := program (purseDecl ++
  "fn drain(run: &[u64], purse: Purse) -> made: u64 pure {\n" ++
  "  let Purse(count: c, token: t) = move purse;\n  let Token(number: n, mark: m) = move t;\n  return c;\n}\n\n")
  [cells, "  let s = make_purse(first: 6_u64);",
   "  let a = drain(run: &v[0_u64..0_u64], purse: move s);", "  let e = a;"]

def emptyRun := program runDecl [cells, "  let a = first(run: &v[0_u64..0_u64]);", "  let e = a;"]

/-- An assignment to the place passed, which is no in-place update. -/
def assigned := program (pairDecl ++ seeDecl) [pair, "  set s.left = see(slot: &s.left);", "  let e = s.left;"]

/-- The place a variable referred to is referred to again, once the variable
refers to another. -/
def again := program seeDecl ["  let x = 1_u64;", "  let y = 2_u64;", "  let r = &x;", "  let d = r^;", "  set r = &y;",
  "  let a = see(slot: &x);", "  let e = a;"]

/-- A later argument moves another binding, or the one referred to. -/
def beside (moved : String) := program (purseDecl ++ takeDecl) ["  let s = make_purse(first: 6_u64);",
  "  let o = make_purse(first: 7_u64);", s!"  let a = take(slot: &s.count, purse: move {moved});", "  let e = a;"]

def tokenDecl := "fn keep(slot: &u64, token: Token) -> made: u64 reads(slot) {\n" ++
  "  let Token(number: n, mark: m) = move token;\n  let k = slot^;\n  return k;\n}\n\n"

/-- A later argument moves a part of another binding. -/
def partBeside := program (purseDecl ++ tokenDecl) ["  let s = make_purse(first: 6_u64);",
  "  let o = make_purse(first: 7_u64);", "  let a = keep(slot: &s.count, token: move o.token);", "  let e = a;"]

def renewDecl := "fn renew(old: Token, slot: &u64) -> made: Token reads(slot) {\n  let n = slot^;\n  return move old;\n}\n\n"

/-- An in-place update takes a part of `s` beside a reference to another part of
it, or to another binding. -/
def updated (other : String) := program (purseDecl ++ renewDecl) ["  let s = make_purse(first: 6_u64);", "  let k = 5_u64;",
  s!"  set s.token = renew(old: move s.token, slot: &{other});", "  let e = s.count;"]

def swapDecl := "fn remake(slot: &u64, purse: Purse) -> made: Purse reads(slot) {\n  let n = slot^;\n  return move purse;\n}\n\n"

/-- The result goes to the binding an argument moved. -/
def refilled := program (purseDecl ++ swapDecl) ["  let s = make_purse(first: 6_u64);", "  let k = 5_u64;",
  "  set s = remake(slot: &k, purse: move s);", "  let e = s.count;"]

/-- A call in an atomic block, passed a reference into the object's state. -/
def inAtomic := waiting seeDecl ["  let a = 1_u64;", "  let p = &a;", "  let cell = shared_new::<u64>(value: 3_u64);",
  "  atomic value = &cell {", "    let b = see(slot: &value^);", "    set value^ = b;", "  }", "  let e = a;", "  let z = e;"]

/-! ## Formation, separately from the execution

A successful run alone does not show that the symbolic code is formed.
Check all points and all calls, and require the call under test to have a
state and the expected reference argument. -/

def inspectCall {α : Type} (prm : RowParams) (text callee param : String)
    (readParams : (tree : Tree) → SourceStateParams (tracedOf (typeDeclsOf tree)))
    (inspect : (tree : Tree) → let σ := tracedOf (typeDeclsOf tree); SrcCode σ → List (SPt × State σ) → SPt → State σ →
      List (Act σ) → CallInfo σ → String → Except String α) : Except String α := do
  let some tree := treeOf text | throw "no tree"
  let σ := tracedOf (typeDeclsOf tree)
  let c : SrcCode σ := Kernel.srcCode prm (readParams tree) (readSource tree)
  let derives : State σ → Obligation → Bool := ObligationProblem.derives
  let states := Kernel.statesOf c derives
  let calls := c.owedCalls.filter fun (_, _, info) => info.callee == callee
  let [(p, before, info)] := calls | throw s!"{callee}: {calls.length} calls"
  let some st := states.lookup p | throw s!"{callee}: missing state"
  let some r := info.refs.lookup param | throw s!"{callee}: missing argument {param}"
  inspect tree c states p st before info r

def formation (prm : RowParams) (text callee param : String)
    (readParams : (tree : Tree) → SourceStateParams (tracedOf (typeDeclsOf tree)) := tracedParams) : Except String (List String) := do
  inspectCall prm text callee param readParams fun _ c states _ _ _ _ _ => do
    return (unformedSteps c ObligationProblem.derives states).map (fun q => s!"step {q.fn} {q.pos} {q.phase} {q.tag}") ++
      (unformedCalls c states).map (fun (q, fn) => s!"call {fn} at {q.fn} {q.pos} {q.phase}")

def formed (low : OwnFixture.Lowered) (what text callee : String) (param := "slot") (prm := DeclaredPlaces.params) : IO Unit := do
  unless accepted PassedOwnership.types low.pr low.prog do
    let errors := checkOwnership PassedOwnership.types low.pr low.prog
    throw (IO.userError s!"{what}: {repr (errors.map (·.rule))}")
  let some tree := treeOf text | throw (IO.userError what)
  let some fn := (readSource tree).fn? callee | throw (IO.userError callee)
  let some body := low.prog[1]? | throw (IO.userError what)
  unless body.params.map Prod.fst == fn.params &&
      (body.params.filter (·.2.2 == .ref)).map Prod.fst == fn.refParams do
    throw (IO.userError s!"{what}: chapter 7 parameters")
  expectRun what List.isEmpty (formation prm text callee param)

#eval formed (PassedOwnership.pair true false false) "variable" variable_ "see"
#eval formed (PassedOwnership.pair false false false) "temporary" temporary "see"
#eval formed (PassedOwnership.pair false true false) "below" below "see"
#eval formed (PassedOwnership.run 1 3 false false) "run" run_ "first" "run"
#eval formed (PassedOwnership.run 1 2 true false) "run below" runBelow "first" "run"
#eval formed (PassedOwnership.run 0 0 false true) "empty beside" emptyBeside "drain" "run"
#eval formed (PassedOwnership.run 0 0 false false) "empty" emptyRun "first" "run"
#eval formed (PassedOwnership.pair false false true) "assigned" assigned "see"
#guard let low := TakenParts.updateBeside [.field 0] []
       !accepted PassedOwnership.types low.pr low.prog
#eval formed PassedOwnership.rebound "again" again "see"
#eval formed (PassedOwnership.beside false) "beside" (beside "o") "take"
#eval formed (PassedOwnership.beside true) "part beside" partBeside "keep"
#eval formed (PassedOwnership.update (OwnFixture.at_ "s" [.field 0])) "update sibling" (updated "s.count") "renew"
#eval formed (PassedOwnership.update (OwnFixture.B "k")) "update other" (updated "k") "renew"
#eval formed PassedOwnership.refill "refilled" refilled "remake"
#eval formed PassedOwnership.opened "atomic" inAtomic "see" "slot" atomicParams

def wrongType := program (pairDecl ++ seeDecl) [pair, "  let a = see(slot: &s);", "  let e = a;"]

#eval expectRun "a pair where a number is expected"
  (· == ["step main [1] 0 call 0", "call see at main [1] 0"])
  (formation DeclaredPlaces.params wrongType "see" "slot")

#eval expectPassed "a variable's reference" [("see", [held "slot"])] (here variable_)
#eval expectPassed "a temporary reference" [("see", [made "slot"])] (here temporary)
#eval expectPassed "a part below a reference" [("see", [made "slot"])] (here below)
#eval expectPassed "a run" [("first", [made "run"])] (here run_)
#eval expectPassed "a run of a run" [("first", [made "run"])] (here runBelow)
#eval expectPassed "an empty run beside a move" [("drain", [made "run"])]
  (passed DeclaredPlaces.params emptyBeside { moved := some "purse" })
#eval expectPassed "an empty run" [("first", [made "run"])] (here emptyRun)
#eval expectPassed "an assignment to the place passed" [("see", [made "slot"])] (here assigned)
#eval expectPassed "a reference formed again" [("see", [made "slot"])] (here again)
#eval expectPassed "beside another binding's move" [("take", [made "slot"])] (here (beside "o"))
#eval expectPassed "beside a move of another binding's part" [("keep", [made "slot"])] (here partBeside)
#eval expectPassed "an update beside a sibling" [("renew", [made "slot"])] (here (updated "s.count"))
#eval expectPassed "an update beside another binding" [("renew", [made "slot"])] (here (updated "k"))
#eval expectPassed "a result for the binding moved" [("remake", [made "slot"])] (here refilled)
#eval expectPassed "in an atomic block" [("see", [made "slot"])] (passed atomicParams inAtomic)

/-! ## Controls: each clause is false where it should be -/

-- The binding referred to is moved by a later argument. The callee does not read
-- through its parameter, where the run would stop.
#eval expectPassed "beside its own binding's move"
  [("take", [{ made "slot" with made := false, typed := false }])] (passed DeclaredPlaces.params (argumentEnded "s") { judgments := (false, false) })
#eval expectPassed "beside another's, of the same callee" [("take", [made "slot"])] (here (argumentEnded "o"))
-- A reference to one place is not read as a run.
#eval expectPassed "a place in a run's mode" [("see", [{ made "slot" with typed := false }])]
  (passed DeclaredPlaces.params temporary { mode := fun _ => some .contiguous })
#eval expectPassed "other contents" [("see", [{ made "slot" with same := false }])]
  (passed DeclaredPlaces.params temporary { store := fun _ => none })

/-! ## Probe of the shape of a reference at a source call

The source is deliberately ill-typed. Try a reading of the range expression
as a reference to a two-element array. Its base still has four elements.
TypesRead.runs asks only for the two element types to agree. The source
signature, including its absence of a range marker, is unchanged. -/

def arrayFormal := program
  "fn first(run: &Array<u64, 2>) -> made: u64 pure {\n  return 4_u64;\n}\n\n"
  [cells, "  let a = first(run: &v[1_u64..3_u64]);", "  let e = a;"]

def arrayBorrowOnly (tree : Tree) : SourceStateParams (tracedOf (typeDeclsOf tree)) :=
  let sp := tracedParams tree
  { sp with exprTy := fun f pos e =>
      if (borrowedRun e).isSome then refTy (.array .u64 2) else sp.exprTy f pos e }

/-- The place selected by the range has the referent type of the
borrow, as required by afterRunTy even when no further step follows. -/
def arrayReading (tree : Tree) : SourceStateParams (tracedOf (typeDeclsOf tree)) :=
  let sp := arrayBorrowOnly tree
  { sp with exprTy := fun f pos e =>
      match e.kids with
      | [.node "atom" [p]] =>
        if p.prod == "place" && (runBorrow? p).isSome then some (.array .u64 2)
        else sp.exprTy f pos e
      | _ => sp.exprTy f pos e }

/-- The chapter 7 view. The range table records the shape the caller
gave the parameter. It is not read from the chapter 9 boundary here. -/
def arrayBody : OwnFixture.Lowered :=
  let low := PassedOwnership.run 1 3 false false
  { low with prog := low.prog.map fun b =>
      { b with params := b.params.map fun p =>
          if p.1 == "run" then ("run", "Array<u64>", .ref) else p } }

#guard accepted PassedOwnership.types arrayBody.pr arrayBody.prog
#guard referencesFormed arrayBody.prog (fun i x => if i == 1 && x == "run" then some false else none) []
#guard !referencesFormed arrayBody.prog (fun _ _ => none) []
#guard match arrayBody.prog with
  | [b, cb] => argsTyped PassedOwnership.types b cb
      [.ref (OwnFixture.at_ "v" [.range "Array<u64>" 1 3])] 0
  | _ => false

/-- Compare the runs table at the actual array formal. -/
def arrayTable (recorded : Option Bool) : Except String Bool := do
  let some tree := treeOf arrayFormal | throw "no tree"
  let some g := (readSource tree).fn? "first" | throw "no first"
  let some sig := (arrayReading tree).entry g | throw "no signature"
  let [("run", ty, true)] := sig.params | throw "no run parameter"
  let σ := tracedOf (typeDeclsOf tree)
  let some referent := σ.referent ty | throw "no referent"
  return parameterRunMatches (σ.element referent).isSome (σ.entryElement referent).isSome (sig.ranges.lookup "run") recorded

#eval expectRun "inconsistent array table" Bool.not (arrayTable (some false))
#eval expectRun "ordinary array table" id (arrayTable none)
#guard !parameterRunMatches true false none (some false)
#guard parameterRunMatches false false none (some true)
#guard !parameterRunMatches true false (some .run) none

open OwnFixture in
/-- An ordinary call starts at its first parameter. An update has
already passed its old value there. Compare the same selection at both
offsets so a lookup at the adjacent parameter is observable. -/
def offsetCheck (update : Bool) (rangeName : String) : Bool :=
  let params := if update then [("old", "u64", BindMode.own), ("slice", "Range<u64>", .ref)]
    else [("slice", "Range<u64>", BindMode.ref), ("other", "u64", .ref)]
  let prog : OwnProgram T := [{}, { params }]
  let args := [Arg.ref (at_ "v" [.range "Array<u64>" 0 0])]
  let event : Ev T := if update then .update (B "x") 1 args [] else .call 1 args [] [] false
  event.referencesFormed prog (fun i x => if i == 1 && x == rangeName then some false else none) 0

#guard offsetCheck true "slice"
#guard offsetCheck false "slice"
#guard !offsetCheck true "old"
#guard !offsetCheck false "other"

/-- The table forgets which of the two unkeyed modes was written.
The entry must retain that distinction. The table does tell a map's
selected entries from either. -/
def writtenMode (ty : String) (mode : RangeMode) (entries : Bool) : Bool := Id.run do
  let some tree := treeOf (program (runDecl.replace "&[u64]" ty) []) | return false
  let some decl := (readSource tree).decls.find? (fun d =>
    d.prod == "fn_decl" && (readFn d).name == "first") | return false
  let written := (writtenRanges decl).lookup "run"
  return written == some mode && parameterRunMatches true entries written (some entries) &&
    !parameterRunMatches true entries written none && !parameterRunMatches true entries written (some !entries)

#guard writtenMode "&[u64]" .contiguous false
#guard writtenMode "&Run<u64>" .run false
#guard writtenMode "&Entries<u8>" .run true

/-- Check the declaration and argument equations and the element test
in TypesRead.runs. Do not infer the rest of DescribePremises from this. -/
def arrayChecks : Except String (List String) := do
  let some tree := treeOf arrayFormal | throw "no tree"
  let src := readSource tree
  let some f := src.fn? "main" | throw "no main"
  let some g := src.fn? "first" | throw "no first"
  let some decl := src.decls.find? (fun d => d.prod == "fn_decl" && (readFn d).name == "first")
    | throw "no declaration"
  let sp := arrayReading tree
  let some sig := sp.entry g | throw "no signature"
  let σ := tracedOf (typeDeclsOf tree)
  let runs := (typedExprs f).filterMap fun (pos, e) => (borrowedRun e).map fun run => (pos, e, run)
  if runs.isEmpty then throw "no range expression"
  let info := fnInfos tree src (typeDeclsOf tree)
  let roots := fun (fn : SourceFn) x => (info.find? (·.fn.name == fn.name)).bind (fun fi => fi.tys.lookup x)
  let checks := [
    ("signature", signatureRead sp (fun n => some (tyOfNode n)) decl),
    ("mode", g.modes.lookup "run" == some .ref && (sig.ranges.lookup "run").isNone && (writtenRanges decl).isEmpty),
    ("arguments", fixesB (passedEquations DeclaredPlaces.params sp src f)),
    ("borrow alone", !givesB (typeEquations DeclaredPlaces.params (arrayBorrowOnly tree) src f (roots f) (fun _ => none))),
    ("expressions", givesB (typeEquations DeclaredPlaces.params sp src f (roots f) (fun _ => none))),
    ("borrows", (typedExprs f).all (borrowRead DeclaredPlaces.params src sp f)),
    ("elements", runs.all fun (pos, e, run) =>
      let target := (sp.exprTy f pos e).bind σ.referent
      let base := sp.exprTy f pos (placeExpr run.base)
      (target.bind σ.element).isSome && decide (target.bind σ.element = base.bind σ.element))]
  let equations := typeEquations DeclaredPlaces.params sp src f (roots f) (fun _ => none)
  let failures := equations.zipIdx.filterMap fun (pair, i) =>
    if givesB [pair] then none else some s!"equation {i} ({pair.1.isSome}, {pair.2.isSome})"
  return (checks.filter (!·.2)).map Prod.fst ++ failures

#eval expectRun "array reading: type equations" List.isEmpty arrayChecks

structure ArrayCall where
  point : SPt
  actualArray : Bool
  same : Bool
  formed : Bool
  rejected : Bool
  deriving Repr

def arrayCall (text : String) (reading : (tree : Tree) → SourceStateParams (tracedOf (typeDeclsOf tree))) :
    Except String ArrayCall :=
  inspectCall DeclaredPlaces.params text "first" "run" reading fun tree c states p st before info r => do
    let here := st.applyAll before
    let σ := tracedOf (typeDeclsOf tree)
    let some formal := info.ctx.params.lookup "run" | throw "missing formal"
    let some actual := here.tyOf (here.canon r) | throw "missing actual type"
    unless p.fn == "main" && here.readsVal r && (σ.referent formal).isSome do
      throw "expected a readable reference in main"
    let array := refTy (.array .u64 2)
    unless some formal == array do throw "wrong array formal"
    unless some actual == array || some actual == refTy (runTy (.int .u64)) do
      throw "unexpected actual type"
    return {
      point := p
      actualArray := some actual == array
      same := σ.sameTy formal actual
      formed := info.argumentsFormed here
      rejected := (unformedCalls c states).contains (p, "first") }

def mismatched (a : ArrayCall) := !a.actualArray && !a.same && !a.formed && a.rejected

#eval expectRun "first.run in both readings" (fun ((a, b) : ArrayCall × ArrayCall) =>
    a.point == b.point && mismatched a && b.actualArray && b.same && b.formed && !b.rejected)
  (do return (← arrayCall arrayFormal tracedParams, ← arrayCall arrayFormal arrayReading))

def unrelated := program (pairDecl ++ seeDecl ++
  "fn first(run: &Array<u64, 2>) -> made: u64 pure {\n  return 4_u64;\n}\n\n")
  [cells, "  let a = first(run: &v[1_u64..3_u64]);", pair, "  let b = see(slot: &s);", "  let e = a;"]

#eval expectRun "unrelated error at see" (fun (errors : List String) => errors.any (·.startsWith "call see at main"))
  (formation DeclaredPlaces.params unrelated "first" "run" arrayReading)
#eval expectRun "first.run still formed beside the error at see"
  (fun (a : ArrayCall) => a.actualArray && a.same && a.formed && !a.rejected) (arrayCall unrelated arrayReading)

#eval expectRun "array reading: formation" List.isEmpty
  (formation DeclaredPlaces.params arrayFormal "first" "run" arrayReading)
#eval expectPassed "array reading: a run at an ordinary parameter"
    [("first", [{ made "run" with typed := false }])] (do
  let r ← followRunWith arrayReading DeclaredPlaces.params arrayFormal
  passedIn DeclaredPlaces.params r {} true)

/-! ## Programs that are refused

An update beside a reference to its own target is refused by REF-2. A call that
moves a value, or a part of one, beside a reference into it is refused by EFF-5,
which compares what the call consumes with what the callee's row reads. The part
moved out of a value takes the whole of it [WIN-3], so a sibling field is no
exception, and an empty run is none either. Chapter 7 alone accepts both calls, and
where the row does not name the parameter EFF-5 does too; such calls are outside
`OwnershipPremises`, whose `wholeCallOk` reads each reference parameter whole. -/

open OwnFixture in
/-- `f(r: &v[0..0], x: move v)`, or with `move w`. -/
def runBeside (moved : String) : Lowered :=
  let two := lit (full [strct [strct [u 1], u 2], strct [strct [u 3], u 4]])
  { prog := [{
      locals := [("v", "Array<Outer>", .own), ("w", "Array<Outer>", .own), ("k", "u64", .own)],
      nodes := [
        nd [.init "v" (.leaf two)] [1],
        nd [.init "w" (.leaf two)] [2],
        nd [.call 1 [.ref (at_ "v" [.range "Array<Outer>" 0 0]), .own (mv (B moved))] [] ["k"] false] [3],
        nd [.scopeExit [["v", "w", "k"]]] [4],
        nd [retStatus 0] []] },
    { params := [("r", "Range<Outer>", .ref), ("x", "Array<Outer>", .own)], locals := [("n", "u64", .own)],
      results := ["u64"],
      nodes := [
        nd [.init "n" (.leaf (lit (u 4)))] [1],
        nd [.scopeExit [["r", "x"]]] [2],
        nd [.ret [.leaf (bare (B "n"))] none] []] }],
    facts := [(0, .le 0 0), (0, .leLen 0 (B "v"))] }

open OwnFixture in
/-- `keep(slot: &x.label, token: move y.inner)`, `y` being `x` or another. -/
def partOf (moved : String) : Lowered :=
  { prog := [{
      locals := [("x", "Outer", .own), ("y", "Outer", .own), ("k", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [strct [u 1], u 2])))] [1],
        nd [.init "y" (.leaf (lit (strct [strct [u 1], u 2])))] [2],
        nd [.call 1 [.ref (at_ "x" [.field 1]), .own (mv (at_ moved [.field 0]))] [] ["k"] false] [3],
        nd [.scopeExit [["x", "y", "k"]]] [4],
        nd [retStatus 0] []] },
    { params := [("slot", "u64", .ref), ("token", "Inner", .own)], locals := [("n", "u64", .own)],
      results := ["u64"], row := [rowReads "slot"],
      nodes := [
        nd [.init "n" (.leaf (bare (via "slot")))] [1],
        nd [.scopeExit [["slot", "token"]]] [2],
        nd [.ret [.leaf (bare (B "n"))] none] []] }] }

def expectRules (what : String) (low : OwnFixture.Lowered) (want : List String) : IO Unit :=
  expectRun what (· == want) (.ok (TakenParts.rejectedBy low))

/-- EFF-5 of `f(r: &x.STEPS, owner: move y)`, in the words of chapter 9: with a row
that reads `r`, with an empty one, and with the one `coarseCallsOk` asks of. -/
def eff5Accepts (steps : List RStep) (moved : String) : List Bool :=
  let site : CallSite := { callee := "f", args := [.ref [Probe.Calls.loc "x" steps],
    .byValue true (some (Probe.Calls.loc moved)) [] moved] }
  let callee := fun row => Probe.Calls.bnd [Probe.Calls.refP "r", Probe.Calls.valP "owner"] row
  [(eff5Check (Probe.Calls.overlapAt []) (callee [Probe.Calls.ent .reads "r" []]) site).isNone,
   (eff5Check (Probe.Calls.overlapAt []) (callee []) site).isNone,
   wholeCallOk (callee []) (Probe.Calls.overlapAt []) site]

-- An in-place update beside a reference to its own target.
#eval expectRules "an update beside its target" (TakenParts.updateBeside [.field 0] []) ["REF-2"]
#eval expectRules "an empty run beside a move of another window" (runBeside "w") []
#eval expectRules "an empty run beside a move of its base" (runBeside "v") []
#eval expectRules "a part of another binding moved" (partOf "y") []
#eval expectRules "a sibling moved" (partOf "x") []
#guard eff5Accepts [.range "a" "a"] "y" == [true, true, true]
#guard eff5Accepts [.range "a" "a"] "x" == [false, true, false]
#guard eff5Accepts [.field "value"] "y" == [true, true, true]
#guard eff5Accepts [.field "value"] "x" == [false, true, false]

def ignoreDecl := "fn drop_one(slot: &u64, token: Token) -> made: u64 pure {\n" ++
  "  let Token(number: n, mark: m) = move token;\n  return n;\n}\n\n"

/-- The reference is to a field of the value of which an argument moves another. -/
def siblingMoved (moved : String) := program (purseDecl ++ ignoreDecl) ["  let s = make_purse(first: 6_u64);",
  "  let o = make_purse(first: 7_u64);", s!"  let a = drop_one(slot: &s.count, token: move {moved}.token);",
  "  let e = a;"]

-- As it runs, the first row ends the owner, so the act that then forms the
-- reference to its other field is not taken: that place holds nothing.
#eval expectRun "a sibling moved, as it runs" (· == "main [2] 11: act (some 0) of 3 is not taken")
  (match passed DeclaredPlaces.params (siblingMoved "s") { judgments := (true, false) } with | .error e => .ok e | .ok found => .error s!"{repr found}")
#eval expectPassed "another's part moved, of the same callee" [("drop_one", [made "slot"])] (here (siblingMoved "o"))

/-! ## References to the entries of a map -/

def oneEntry := program
  ("const name: Array<u8, 1> =[97_u8];\n\n" ++
   "fn inspect(slot: &Option<u8>) -> made: u64 pure {\n  return 4_u64;\n}\n\n")
  ["  let table = map_new::<u8>(capacity: 1_u64);", "  let key = &name[0_u64..1_u64];",
   "  let a = inspect(slot: &table[key]);", "  let e = a;"]

def ofEntries := program
  ("const name: Array<u8, 1> =[97_u8];\n\n" ++
   "fn glance(slots: &Entries<u8>) -> made: u64 pure {\n  return 4_u64;\n}\n\n")
  ["  let table = map_new::<u8>(capacity: 1_u64);", "  let keys = key_set_new(capacity: 1_u64);",
   "  let index = key_set_insert(keys: &keys, key: &name[0_u64..1_u64]);",
   "  let a = glance(slots: &table[keys]);", "  let e = a;"]

def firstStop (text : String) : String := Id.run do
  let some tree := treeOf text | return "no tree"
  let code : SourceCode := { source := readSource tree, params := DeclaredPlaces.params }
  for m in machines code do
    let some f := atPoint m | continue
    let some strand := m.strand? [] | continue
    if let .stuck why := execRow strand.reach (Code.rowAt code f.point f.act) m.store [] then
      return s!"{f.point.fn} {f.point.pos} {f.point.phase}: {why}"
  return "no stuck row"

-- The provisional reader resolves the array constructor in run_, but stops
-- before either map selection, even before the key is built.
#guard firstStop run_ == "no stuck row"
#guard firstStop oneEntry == "main [0] 0: the callee map_new is outside the provisional resolution"
#guard firstStop ofEntries == "main [0] 0: the callee map_new is outside the provisional resolution"

/-! ## A temporary write argument followed by a move (#2161)

Replay what State.temporariesKept lets a later act bind (State.nextMade)
without depending on the tracking proof. It forgets even a temporary
spared by a move. The references that a later act may still take a part
of are listed apart (State.nextFormed), and no act binds one of those. -/

private def madeAfter {σ : StateSetting} : State σ → List String → List (Act σ) → List String
  | _, made, [] => made
  | st, made, act :: rest =>
    let next := st.perform act
    madeAfter next (if act.mayEnd then [] else (act.makesReference?.map next.canon).toList ++ made) rest

def writeBeside (moved : String) := program (purseDecl ++
  "fn put(slot: &u64, purse: Purse) -> made: u64 writes(slot) {\n" ++
  "  set slot^ = 9_u64;\n  let Purse(count: c, token: t) = move purse;\n" ++
  "  let Token(number: n, mark: m) = move t;\n  return c;\n}\n\n")
  ["  let s = make_purse(first: 6_u64);", "  let o = make_purse(first: 7_u64);",
   s!"  let a = put(slot: &s.count, purse: move {moved});", "  let e = a;"]

private def forgotten (text fn x : String) : Except String Bool :=
  inspectCall DeclaredPlaces.params text fn x tracedParams fun tree _ _ _ st pre info r => do
    let here := st.applyAll pre
    let name := here.canon r
    if fn == "put" then
      let [w] := (tracedOf (typeDeclsOf tree)).rowWrites info.callee | throw "missing write"
      let some (ref, _) := info.actualWrite here.canon w | throw "no actual write"
      unless ref == name && w.1 == x do throw "wrong write reference"
    let .write _ [] .consumed _ :: rev := pre.reverse | throw "no final consumption"
    unless rev.any (fun a => a.givesReference && a.makesReference? == some r) &&
        (madeAfter st [] rev.reverse).contains name do throw "no temporary before consumption"
    return (here.holdersOf r).isEmpty && (madeAfter st [] pre).isEmpty

private def writtenSlot (moved : String) : Except String (Bool × Bool × Bool × Bool) := do
  let some tree := treeOf (writeBeside moved) | throw "no tree"
  let src := readSource tree
  let code : SourceCode := { source := src, params := DeclaredPlaces.params }
  let ms := machines code
  for m in ms do
    let some f := atPoint m | continue
    let some strand := m.strand? [] | continue
    let .ok _ events (.call pt args _ _) := execRow strand.reach (Code.rowAt code f.point f.act) m.store []
      | continue
    unless pt.fn == "put" do continue
    let some (.ref q ks) := args.lookup "slot" | throw "not one selected place"
    let [a] := (RowEvent.accesses events).filter (·.kind == .consume) | throw "no unique move"
    let (ok, coarse) ← effectsAt code.params src m f "put" args events false
    let ended := (Held.ref q ks).endedBy (.consume a.place)
    unless sameHeld (m.store.get? q) (some (.owned (.int 64 false 8))) do throw "wrong initial slot"
    let wrote := ms.any fun n => n.trace.toList.any fun e => match e.kind with
      | .access acc => acc.kind == .write && acc.place == q &&
          sameHeld (n.store.get? q) (some (.owned (.int 64 false 9)))
      | _ => false
    return (ok, coarse, ended, wrote)
  throw "no call of put"

#eval expectRun "put beside o" (· == (true, true, false, true)) (writtenSlot "o")
#eval expectRun "put beside s" (· == (false, false, true, false)) (writtenSlot "s")
#eval expectRun "slot then move o" id (forgotten (writeBeside "o") "put" "slot")
#eval expectRun "slot then move s" id (forgotten (writeBeside "s") "put" "slot")
#eval expectRun "empty run then move s" id (forgotten emptyBeside "drain" "run")
#eval formed (PassedOwnership.writeBeside "o") "writing beside another owner" (writeBeside "o") "put"
#eval expectRules "writing beside its own owner" (PassedOwnership.writeBeside "s") []
#eval expectRun "writing beside its own owner: formation" List.isEmpty
  (formation DeclaredPlaces.params (writeBeside "s") "put" "slot")
#eval expectRun "writing beside its own owner: stop"
  (· == "put [0] 0: a write of a place that does not exist or does not admit it")
  (.ok (firstStop (writeBeside "s")))
#guard firstStop (writeBeside "o") == "no stuck row"
#eval expectPassed "write a temporary after moving another owner" [("put", [made "slot"])]
  (passed DeclaredPlaces.params (writeBeside "o") { moved := some "purse" })

end PassedReferences
