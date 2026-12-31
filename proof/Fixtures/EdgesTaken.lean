import Fixtures.HiddenSlots
import Whitefoot.RowActsStatements.Forms
import Fixtures.SelectedReferences

/-!
# A step of a strand and the edge it takes

`Reader.EdgeTaken` compares what the acts of an edge leave with the machine
after the one step that executed the row. The programs here are run, and at
each step from a point that is asked for the check takes the acts of the edge
and decides each clause of that statement. The steps are those at which the
machine changes a place no act names: a hidden slot is taken or filled, a
displaced value is kept for its release, an object or a context is made, a
release is owed. The other programs take a value whose parts the row goes on
to bind, go round a loop and dispatch on a length.

As in `StatementInstances.lean`, the acts are taken under the valuation of one
arrival, which has the values of the names they make from the activation's next
arrival. The statement is of every valuation a run admits. The settings here
count every reference as valid, so the clause on validity (`LeavesIn`) is
decided in `ArrivalMoments.lean`, whose setting reads the trace.
-/

namespace EdgesTaken

open Kernel Fixture DeclaredPlaces

/-! ## The last step of main -/

/-- What the machine and the outgoing edges say after one row. -/
structure MainStep where
  calls : Bool
  returns : Bool
  ended : Bool
  samePoint : Bool
  ready : Bool
  exits : Bool
  continues : Bool
  deriving BEq, Repr

/-- Check the frame and step conditions of `GroupTakesEdges.goes` directly.
This checks the machine and the outgoing edges only. It does not instantiate
all the premises on the reading of a source. -/
def mainStep (text : String) (skip : Nat) (group : RowGroup) : Option MainStep := do
  let tree ← treeOf text
  let src := readSource tree
  let prm := DeclaredPlaces.params
  let sp := declaredParams tree none
  let code := siteCodeOf { source := src, params := prm }
  let m ← (List.range skip).foldlM (fun m _ => stepBy code {} m []) (Machine.start code)
  let (s, f) ← (readyOf m).head?
  guard (s.isEmpty && decide (pointGroup prm sp src f.point = group))
  let sym := symOf tree none prm
  let calls := sym.table.any fun p => match p.2 with
    | .continuation from_ _ _ _ => from_ == SPt.of f.point
    | _ => false
  let st ← m.strand? s
  let .ok _ _ ctl := execRow st.reach (Code.rowAt code f.point f.act) m.store [] | none
  let m1 ← stepBy code {} m s
  let st1 ← m1.strand? s
  let g ← st1.goesOn
  guard (m1.members.isEmpty && g.act == f.act)
  let fn ← src.fn? f.point.fn
  let edges := symEdgesOf prm sp src fn f.point
  return {
    calls := calls
    returns := (ctl matches .ret _)
    ended := m1.ended.isSome
    samePoint := g.point == f.point
    ready := !(readyOf m1).isEmpty
    exits := edges.any (·.exit.isSome)
    continues := edges.any fun e => e.dst == g.point && e.call.isNone && e.exit.isNone }

def lastStep : MainStep :=
  { calls := false, returns := true, ended := true, samePoint := true, ready := false, exits := true, continues := false }

-- A direct return of exit_status passes a declared call, so goes excludes it.
#guard mainStep (program "" []) 0 .returning == some { lastStep with calls := true }
-- Bind the status first. The return now passes no call, yet goesOn still
-- reads its frame and no edge meets the destination and exit tests of EdgeTakenBy.
def boundStatus : String :=
  "fn main() -> status: std::process::ExitStatus pure {\n" ++
  "  let done = std::process::exit_status(code: 0_u8);\n  return done;\n}\n"

#guard mainStep boundStatus 1 .returning == some lastStep
-- In the same activation an ordinary binding really does go to another row.
#guard mainStep (program "" ["  let n = 0_u64;"]) 0 .plain == some {
  calls := false, returns := false, ended := false, samePoint := false, ready := true, exits := false, continues := true }

section Check

variable {σ : StateSetting}

/-- Where a strand that executes a row next stands, as an arrival, and the
valuation of the activation's witness there. -/
def readyAt (F : FactsSpec σ) (s : StrandId) (k : FactsCarry) :
    Option (Strand SourcePt × Frame SourcePt × ArrivalAt σ × SValuation) := do
  let st ← k.prev.strand? s
  let f ← st.frames.head?
  guard (st.pending.isEmpty && !st.completed)
  let a := arrivalRead σ F.hist F.referent (some k.records) s f k.prev
  return (st, f, a, witnessValuation F.src a f.act f.point ((k.wits.lookup f.act).getD { last := f.point }))

/-- What one step comes to: the point it leaves and the one it goes on at; the
hidden slots of that point that hold something, and how many releases the
strand owes; whether the state after the acts covers what they leave; and the
clauses of `EdgeTaken`: the roots' places, the roots the state is read under, the versions
and the hidden slots. -/
structure Step where
  from_ : SPos × Nat
  to_ : SPos × Nat
  full : List String
  owed : Nat
  covered : Bool
  places : Bool
  state : Bool
  versions : Bool
  slots : Bool
  deriving BEq, Repr

/-- Whether a store holds what the arrival's does at each root the state is read
under (`ReadUnder`), and has the same activations there. -/
def sameUnder (st : State σ) (b : ArrivalAt σ) (t : Store) : Bool :=
  let named := ((b.store.roots ++ t.roots).map (·.1)).filter fun
    | .constant _ => true
    | _ => false
  ((st.roots.filterMap fun r => (b.place r.1).map (·.root)) ++ named).all fun x =>
    sameHeld (b.store.root? x) (t.root? x) && match x with
      | .binding act _ => b.store.acts.contains act == t.acts.contains act
      | _ => true

variable [DecidableEq σ.Ty]

/-- The step strand `s` makes from the machine of `k`, `later` being the
carries after it: `acts` changes the edge's acts, and `store` what the machine
holds after the step, given the activation. None where the strand executes no
row, or an act is not taken. -/
def step {C : Type} [Code C SourcePt] (code : C) (prm : RowParams) (sp : SourceStateParams σ) (F : FactsSpec σ)
    (s : StrandId) (acts : List (Act σ) → List (Act σ)) (store : ActId → Store → Store)
    (k : FactsCarry) (later : List FactsCarry) : Option Step := do
  let (_, f, a, v) ← readyAt F s k
  let m1 ← stepBy code {} k.prev s
  let st1 ← m1.strand? s
  let g ← st1.goesOn
  guard (g.act == f.act)
  let next ← later.findSome? fun k' => (readyAt F s k').bind fun (st, h, _, w) =>
    if h.act == f.act && (st.mode matches .run) then some w else none
  let fn ← F.src.fn? f.point.fn
  let e ← (symEdgesOf prm sp F.src fn f.point).find? fun e => e.dst == g.point && e.call.isNone && e.exit.isNone
  let st0 ← stateAt F.sym F.derives (SPt.of f.point)
  let (b, w) ← StatementInstances.takeActs next st0 (acts e.acts) a v
  let after := st0.applyAll (acts e.acts)
  let held := store f.act m1.store
  let b1 := { b with store := held.emptied st1.owedPlaces }
  let slots := hiddenSlots prm sp F.src F.sym (Code.rowAt code g.point g.act) g.point g.act
  return {
    from_ := (f.point.pos, f.point.phase), to_ := (g.point.pos, g.point.phase)
    full := (slots.map (·.1)).filter fun x => (held.get? (Place.binding g.act x)).isSome
    owed := st1.owedPlaces.length
    covered := StatementInstances.coversB after b w
    places := ((StatementInstances.namesOf after ++ StatementInstances.namesOf st0).all fun r =>
        e.opens.any (·.1 == r) || b.place r == a.place r) &&
      e.opens.all fun r => st1.holding.any fun o => b.place r.1 == some { root := .state o, path := [] }
    state := sameUnder after b b1.store
    versions := versionsFollow σ after w b1
    slots := slotsAgree σ after w b1 g.act slots }

/-- The steps strand `s` makes in a run from the points `at_` asks for, each
where it executes the point's row or passes its guard: a strand that waits
there for the calls it started makes one more. A step of another strand changes
no count of this one's. -/
def steps {C : Type} [Code C SourcePt] (code : C) (prm : RowParams) (sp : SourceStateParams σ) (F : FactsSpec σ)
    (s : StrandId) (at_ : SourcePt → Bool) (acts : List (Act σ) → List (Act σ)) (store : ActId → Store → Store)
    (run : List FactsCarry) : List (Option Step) :=
  (List.range run.length).filterMap fun i =>
    match run.drop i with
    | k :: k' :: rest =>
      match k.prev.strand? s, k'.prev.strand? s with
      | some st, some st' =>
        if st.steps != st'.steps && !(st.mode matches .joining ..) && st.pending.isEmpty && st'.goesOn.isSome &&
            (st.frames.head?.any fun f => at_ f.point) then
          some (step code prm sp F s acts store k (k' :: rest))
        else none
      | _, _ => none
    | _ => none

end Check

/-- The steps of a program's `main` strand. -/
def stepsOf (prm : RowParams) (text : String) (fn : String) (pos : SPos) (phase : Nat)
    (acts : ∀ {σ : StateSetting}, List (Act σ) → List (Act σ) := id) (store : ActId → Store → Store := fun _ => id) :
    List (Option Step) :=
  (treeOf text).toList.flatMap fun tree =>
    let F : FactsSpec (sourceStateSettingOf (typeDeclsOf tree)) :=
      { src := readSource tree, sym := symOf tree none prm, derives := srcDerives, hist := fun _ => ()
        referent := referentBinding }
    let code : SourceCode := { source := readSource tree, params := prm }
    steps code prm (declaredParams tree none) F [] (· == { fn, pos, phase }) acts store
      (RowActsInstances.Destructuring.carried code F)

/-- The acts without those that write a value. -/
def unwritten {σ : StateSetting} (acts : List (Act σ)) : List (Act σ) :=
  acts.filter fun
    | .write _ _ (.value _) _ => false
    | _ => true

/-- The store with a binding of the activation holding another value. -/
def other (x : String) (act : ActId) (s : Store) : Store := s.setRoot (.binding act x) (some (.owned (.int 64 false 9)))

/-! ## A hidden slot taken -/

def assigned : Step :=
  { from_ := ([1], 1), to_ := ([2], 0), full := [], owed := 0, covered := true, places := true, state := true
    versions := true, slots := true }

-- The row takes the call's result from its slot, whose scope it ends, and
-- writes it. The acts name no slot.
#guard stepsOf DeclaredPlaces.params HiddenSlots.assigned "main" [1] 1 == [some assigned]
-- Another value of the binding the state reads is refused.
#guard stepsOf DeclaredPlaces.params HiddenSlots.assigned "main" [1] 1 (store := other (binderName "x" [0])) ==
  [some { assigned with state := false, versions := false }]
-- So is the edge without its write.
#guard stepsOf DeclaredPlaces.params HiddenSlots.assigned "main" [1] 1 (acts := unwritten) ==
  [some { assigned with state := false, versions := false }]

/-! ## A reference parameter to a part of a caller's value -/

/-- `bump` writes through a reference to one field of `main`'s pair. -/
def partPassed : String := program (pairDecl ++ "fn bump(slot: &u64) -> made: u64 writes(slot) {\n" ++
    "  set slot^ = 9_u64;\n  return 4_u64;\n}\n\n")
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let x = bump(slot: &s.left);", "  let y = x;"]

/-- The store with `main`'s pair holding these fields. -/
def paired (left right : Int) (s : Store) : Store :=
  { s with roots := s.roots.map fun (r, h) => match r with
    | .binding _ x => (r, if x == binderName "s" [0] then
        .owned (.agg false 0 (.full (.int 64 false left) (.full (.int 64 false right) .nil))) else h)
    | _ => (r, h) }

def bumped : Step := { assigned with from_ := ([0], 0), to_ := ([1], 0) }

#guard stepsOf DeclaredPlaces.params partPassed "bump" [0] 0 == [some bumped]
#guard stepsOf DeclaredPlaces.params partPassed "bump" [0] 0 (store := fun _ => paired 9 2) == [some bumped]
-- The parameter's root is placed below the whole pair, and the clause on the
-- roots the state is read under is of that pair. Another value of the field the
-- reference does not select is refused by it, and the versions do not see it.
#guard stepsOf DeclaredPlaces.params partPassed "bump" [0] 0 (store := fun _ => paired 9 3) ==
  [some { bumped with state := false }]
-- Another value of the field it selects is refused by both.
#guard stepsOf DeclaredPlaces.params partPassed "bump" [0] 0 (store := fun _ => paired 8 2) ==
  [some { bumped with state := false, versions := false }]

/-! ## A displaced value -/

/-- The parameters where an assignment's target holds a value, whose release
ends no handle. -/
def displacing : RowParams := { DeclaredPlaces.params with displaced := fun _ _ _ => some (.held fun _ => []) }

/-- An assignment of an expression's value. -/
def replaced : String := program "" ["  let x = 1_u64;", "  set x = 2_u64;", "  let y = x;"]

def displaced : Step := { assigned with from_ := ([1], 0), owed := 1 }

-- The row keeps the old value in a temporary, which no act names, and owes its
-- release.
#guard stepsOf displacing replaced "main" [1] 0 == [some displaced]
-- The old value left in the target is refused.
#guard stepsOf displacing replaced "main" [1] 0 (store := fun act s =>
    s.setRoot (.binding act (binderName "x" [0])) (some (.owned (.int 64 false 1)))) ==
  [some { displaced with state := false, versions := false }]

/-! ## A hidden slot filled, with a release owed -/

def returned : Step :=
  { from_ := ([1], 0), to_ := ([1], 4), full := [hiddenName "ret0" [1]], owed := 1, covered := true, places := true, state := true
    versions := true, slots := true }

-- The row leaves the returned value in its slot, and owes the release of `s`,
-- which the acts consume.
#guard stepsOf (releasing ["s"]) HiddenSlots.released "count_purse" [1] 0 == [some returned]
-- Another value in the slot is refused, and by the last clause alone.
#guard stepsOf (releasing ["s"]) HiddenSlots.released "count_purse" [1] 0 (store := other (hiddenName "ret0" [1])) ==
  [some { returned with slots := false }]

/-- The acts without those that consume a root. -/
def unconsumed {σ : StateSetting} (acts : List (Act σ)) : List (Act σ) :=
  acts.filter fun
    | .write _ _ .consumed _ => false
    | _ => true

/-- Fails the build with what was found, where the steps are not those
expected. -/
def expect (what : String) (found want : List (Option Step)) : IO Unit :=
  unless found == want do throw (IO.userError s!"{what}: found {reprStr found}")

-- Without the act that consumes `s` the state keeps an owner that is gone.
#eval expect "a missing release" (stepsOf (releasing ["s"]) HiddenSlots.released "count_purse" [1] 0 (acts := unconsumed))
  [some { returned with state := false, versions := false }]

def both : Step := { returned with full := [hiddenName "ret0" [1], hiddenName "ret1" [1]] }

#eval expect "two values" (stepsOf (releasing ["s"]) HiddenSlots.listed "read_purse" [1] 0) [some both]
#eval expect "another second value"
  (stepsOf (releasing ["s"]) HiddenSlots.listed "read_purse" [1] 0 (store := other (hiddenName "ret1" [1])))
  [some { both with slots := false }]

/-! ## A return that joins, and one out of an atomic block -/

def idleDecl : String := "fn idle() -> result: unit pure waits {\n  return unit;\n}\n\n"

/-- `go` starts a call as a whole statement and returns. -/
def joined : String := SelectedReferences.waiting
  (idleDecl ++ "fn go(n: u64) -> made: u64 pure waits {\n  spawn idle();\n  return n;\n}\n\n") ["  let x = go(n: 7_u64);"]

/-- `go` does so, and returns out of an atomic block. -/
def leftJoining : String := SelectedReferences.waiting
  (idleDecl ++ "fn go(cell: Shared<u64>, n: u64) -> made: u64 pure waits {\n  spawn idle();\n" ++
    "  atomic value = &cell {\n    return n;\n  }\n  return 1_u64;\n}\n\n")
  ["  let cell = shared_new::<u64>(value: 3_u64);", "  let handle = shared_share::<u64>(shared: &cell);",
   "  let x = go(cell: move handle, n: 7_u64);"]

def leftParams : RowParams := LeavingAtomic.withVariants [("go", "cell"), ("main", binderName "cell" [0])]

/-- A step between two phases of the return at `pos`, whose value is in its
slot. -/
def ending (pos : SPos) (phase next : Nat) (owed : Nat := 0) : Step :=
  { returned with from_ := (pos, phase), to_ := (pos, next), full := [hiddenName "ret0" pos], owed }

#guard stepsOf DeclaredPlaces.params joined "go" [1] 0 != [some (ending [1] 0 9)]
#eval expect "a return before joining" (stepsOf DeclaredPlaces.params joined "go" [1] 0) [some (ending [1] 0 14)]
#eval expect "another value where the calls are joined"
  (stepsOf DeclaredPlaces.params joined "go" [1] 0 (store := other (hiddenName "ret0" [1])))
  [some { ending [1] 0 14 with slots := false }]
#eval expect "the join after saving the result" (stepsOf DeclaredPlaces.params joined "go" [1] 14)
  [some (ending [1] 14 9)]
#eval expect "another saved value after the join"
  (stepsOf DeclaredPlaces.params joined "go" [1] 14 (store := other (hiddenName "ret0" [1])))
  [some { ending [1] 14 9 with slots := false }]
#eval expect "a return to its completion" (stepsOf leftParams leftJoining "go" [1, 0, 0] 0) [some (ending [1, 0, 0] 0 12)]
#eval expect "a return past its completion" (stepsOf leftParams leftJoining "go" [1, 0, 0] 13)
  [some (ending [1, 0, 0] 13 14)]
#eval expect "a join past a completion" (stepsOf leftParams leftJoining "go" [1, 0, 0] 14) [some (ending [1, 0, 0] 14 9)]
#eval expect "a release past a join" (stepsOf leftParams leftJoining "go" [1, 0, 0] 9)
  [some (ending [1, 0, 0] 9 4 (owed := 1))]
#eval expect "another value past a completion"
  (stepsOf leftParams leftJoining "go" [1, 0, 0] 14 (store := other (hiddenName "ret0" [1, 0, 0])))
  [some { ending [1, 0, 0] 14 9 with slots := false }]

/-! ## Both ways of a propagation -/

/-- `go` propagates the outcome a call gives, itself or by a binding, a
failure first and then a success. -/
def propagating (operand : String) : String := program (sumDecl ++ "fn checked(n: u64) -> made: Sum pure {\n" ++
    "  if n == 0_u64 {\n    let o = Overflow();\n    return Err(error: o);\n  }\n  return Ok(value: n);\n}\n\n" ++
    "fn go(n: u64) -> made: Sum pure {\n  let b = 7_u64;\n  let given = checked(n: n);\n" ++
    s!"  let x = propagate {operand};\n" ++ "  return Ok(value: x);\n}\n\n")
  ["  let failed = go(n: 0_u64);", "  let passed = go(n: 4_u64);"]

def failing (phase : Nat) : Step := ending [2] phase 4 (owed := 1)
def passing (phase : Nat) : Step := { returned with from_ := ([2], phase), to_ := ([3], 0), full := [], owed := 0 }

def ofCall : String := propagating "checked(n: n)"

#eval expect "a propagated binding" (stepsOf (releasing ["b"]) (propagating "given") "go" [2] 0)
  [some (failing 0), some (passing 0)]
#eval expect "a propagated call" (stepsOf (releasing ["b"]) ofCall "go" [2] 1) [some (failing 1), some (passing 1)]
#eval expect "another payload" (stepsOf (releasing ["b"]) ofCall "go" [2] 1 (store := other (binderName "x" [2])))
  [some (failing 1), some { passing 1 with state := false, versions := false }]

/-! ## A scope's exit with a release -/

/-- A block whose end releases the binding it made. -/
def blockEnding : String := program purseDecl ["  let one = 1_u64;", "  if one == 1_u64 {",
  "    let s = make_purse(first: 6_u64);", "  }", "  let x = one;"]

def left : Step :=
  { from_ := ([1, 0, 0], 1), to_ := ([2], 0), full := [], owed := 1, covered := true, places := true, state := true
    versions := true, slots := true }

#guard stepsOf (releasing ["s"]) blockEnding "main" [1, 0, 0] 1 == [some left]
-- Another value of a binding that stays in scope is refused.
#guard stepsOf (releasing ["s"]) blockEnding "main" [1, 0, 0] 1 (store := other (binderName "one" [0])) ==
  [some { left with state := false, versions := false }]

/-! ## A binding taken apart -/

/-- A binding moved out of whole and taken apart. -/
def apart : String := program purseDecl ["  let t = Token(number: 6_u64, mark: 4_u64);",
  "  let Token(number: n, mark: m) = move t;", "  let x = n;"]

def parted : Step := { assigned with from_ := ([1], 0) }

-- The row consumes the binding and writes one for each field.
#guard stepsOf DeclaredPlaces.params apart "main" [1] 0 == [some parted]
-- Without the consumption the acts leave a value where the row leaves none.
#guard stepsOf DeclaredPlaces.params apart "main" [1] 0 (acts := unconsumed) ==
  [some { parted with state := false, versions := false }]

/-! ## A propagation that succeeds -/

/-- `go` propagates an outcome it holds, which succeeded. -/
def forwarded : String := program (sumDecl ++ "fn checked(n: u64) -> made: Sum pure {\n  if n == 0_u64 {\n" ++
    "    let o = Overflow();\n    return Err(error: o);\n  }\n  return Ok(value: n);\n}\n\nfn go(n: u64) -> made: Sum pure {\n" ++
    "  let given = checked(n: n);\n  let x = propagate given;\n  return Ok(value: x);\n}\n\n")
  ["  let r = go(n: 6_u64);"]

def succeeded : Step := { assigned with from_ := ([1], 0) }

/-- The acts without those that end a root. -/
def unleft {σ : StateSetting} (acts : List (Act σ)) : List (Act σ) :=
  acts.filter fun
    | .leave _ => false
    | _ => true

-- The acts bind the outcome to a root of their own, read its value there and
-- end the root. The row writes the binding alone.
#guard stepsOf DeclaredPlaces.params forwarded "go" [1] 0 == [some succeeded]
-- With that root left in the state, the machine's store has nothing there.
#guard stepsOf DeclaredPlaces.params forwarded "go" [1] 0 (acts := unleft) ==
  [some { succeeded with state := false, versions := false }]

/-! ## An object, a context and an atomic block -/

/-- The steps of a strand of the first case's run. -/
def firstSteps (s : StrandId) (fn : String) (pos : SPos) (phase : Nat) (store : ActId → Store → Store := fun _ => id) :
    List (Option Step) :=
  steps firstCaseCode firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) firstCaseFactsSpec s
    (· == { fn, pos, phase }) id store RowActsInstances.Guard.carried

def plain (from_ to_ : SPos × Nat) : Step :=
  { from_, to_, full := [], owed := 0, covered := true, places := true, state := true, versions := true, slots := true }

-- `main` makes the shared object, whose state no act puts in the store.
#guard firstSteps [] "main" [0] 0 == [some (plain ([0], 0) ([1], 0))]
-- It starts a context with the handle, which the store then has in the
-- context's activation as well.
#guard firstSteps [] "main" [1, 0, 1] 0 == [some (plain ([1, 0, 1], 0) ([1, 0, 2], 0))]
-- It enters an atomic block that has no guard, and the context enters one
-- after the test that holds. The step of a test that fails goes nowhere.
#guard firstSteps [] "main" [1, 0, 2] 0 == [some (plain ([1, 0, 2], 0) ([1, 0, 2, 0, 0], 0))]
#guard firstSteps [0] "wait_until_set" [0] 0 == [some (plain ([0], 0) ([0, 0, 0], 0))]
-- Another handle in the place of the one it made is refused.
#guard firstSteps [] "main" [0] 0 (store := other (binderName "cell" [0])) ==
  [some { plain ([0], 0) ([1], 0) with state := false, versions := false }]

/-! ## The stages of a returned list -/

/-- The acts without those that make a value of its own. -/
def unmade {σ : StateSetting} (acts : List (Act σ)) : List (Act σ) :=
  acts.filter fun
    | .own _ _ => false
    | _ => true

def listed (from_ to_ : Nat) (full : List String) : Step :=
  { from_ := ([3], from_), to_ := ([3], to_), full, owed := 0, covered := true, places := true, state := true
    versions := true, slots := true }

-- Each stage leaves its value in the slot of its place in the list, beside
-- those of the stages before it. The first has a plain value, and the second
-- makes a handle.
#guard stepsOf handling gaveUp "give_up" [3] 21 == [some (listed 21 22 ["#list0"])]
#guard stepsOf handling gaveUp "give_up" [3] 22 == [some (listed 22 17 ["#list0", "#list1"])]
-- Another value in the slot a stage fills is refused, by the last clause alone,
-- and so is the edge that does not make the handle.
#guard stepsOf handling gaveUp "give_up" [3] 21 (store := other "#list0") ==
  [some { listed 21 22 ["#list0"] with slots := false }]
#guard stepsOf handling gaveUp "give_up" [3] 22 (store := other "#list1") ==
  [some { listed 22 17 ["#list0", "#list1"] with slots := false }]
#guard stepsOf handling gaveUp "give_up" [3] 22 (acts := unmade) ==
  [some { listed 22 17 ["#list0", "#list1"] with slots := false }]

/-! ## The types of whole values kept between rows -/

/-- For each occupied whole slot compare the content of its canonical name
with the slot, then check that content at the node's type and at a wrong
type. A missing node, type or content fails the comparison with the list
of expected slots. A packed result's components have a different test. -/
def slotTypes (prm : RowParams) (text fn : String) (pos : SPos) (phase : Nat) :
    List (String × Bool × Bool × Bool) :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := sourceStateSettingOf (typeDeclsOf tree)
    let code : SourceCode := { source := readSource tree, params := prm }
    let F : FactsSpec σ :=
      { src := code.source, sym := symOf tree none prm, derives := srcDerives, hist := fun _ => ()
        referent := referentBinding }
    (RowActsInstances.Destructuring.carried code F).flatMap fun k =>
      match readyAt F [] k with
      | none => []
      | some (_, f, a, v) =>
        if f.point != { fn, pos, phase } then [] else
        (stateAt F.sym F.derives (SPt.of f.point)).toList.flatMap fun st =>
          let slots := hiddenSlots prm (declaredParams tree none) F.src F.sym (Code.rowAt code f.point f.act) f.point f.act
          slots.filterMap fun (slot, x, part) => do
            guard part.isNone
            let h ← a.store.get? (Place.binding f.act slot)
            let y := st.canon x
            let value ← contentIn (evalAll σ v st) y
            let ty ← st.tyOf y
            return (slot, sameHeld (some h) (some value), typedHeld σ value ty,
              typedHeld σ value (Whitefoot.Ty.int .u8))

def checkedSlot (name : String) : String × Bool × Bool × Bool := (name, true, true, false)

-- The two calls leave an Err and an Ok in the same slot.
#guard slotTypes (releasing ["b"]) ofCall "go" [2] 1 ==
  List.replicate 2 (checkedSlot (hiddenName "result" [2]))
-- The first element keeps its type while the next row makes a handle.
#guard slotTypes handling gaveUp "give_up" [3] 22 == [checkedSlot "#list0"]
#guard slotTypes handling gaveUp "give_up" [3] 17 == [checkedSlot "#list0", checkedSlot "#list1"]
-- Neither part of a packed pair is a whole value at the pair's type.
#guard slotTypes (releasing ["s"]) HiddenSlots.listed "read_purse" [1] 4 == []

/-! ## A match that takes its value, and a loop gone round -/

/-- A match that moves its scrutinee, whose arm takes the payloads. -/
def matched : String := program folderDecl ["  let k = 0_u64;", "  let o = make_ticket(first: 6_u64);", "  match move o {",
  "    Blank() => {", "      set k = 1_u64;", "    }", "    Issued(serial: n, seat: w) => {", "      set k = n;", "    }", "  }",
  "  let e = k;"]

/-- A `for` of two rounds. -/
def counted : String := program "" ["  let k = 0_u64;", "  for (i in 0_u64..2_u64) {", "    set k = i;", "  }", "  let e = k;"]

def taken : Step := plain ([2], 0) ([2, 1, 0], 0)

-- The row takes the scrutinee and binds its payloads.
#guard stepsOf DeclaredPlaces.params matched "main" [2] 0 == [some taken]
-- The edge that leaves the scrutinee its value is refused, and so is another
-- value of a payload.
#guard stepsOf DeclaredPlaces.params matched "main" [2] 0 (acts := unconsumed) ==
  [some { taken with state := false, versions := false }]
#guard stepsOf DeclaredPlaces.params matched "main" [2] 0 (store := other (binderName "n" [2, 1])) ==
  [some { taken with state := false, versions := false }]

/-- The steps from the loop's points of phases 0, 2 and 3. -/
def round (acts : ∀ {σ : StateSetting}, List (Act σ) → List (Act σ) := id) (store : ActId → Store → Store := fun _ => id) :
    List (List (Option Step)) :=
  [0, 2, 3].map fun phase => stepsOf DeclaredPlaces.params counted "main" [1] phase acts store

-- It is entered, goes into its body twice and out once, and ends two rounds.
#guard round == [[some (plain ([1], 0) ([1], 2))],
  [some (plain ([1], 2) ([1, 0, 0], 0)), some (plain ([1], 2) ([1, 0, 0], 0)), some (plain ([1], 2) ([1], 21))],
  List.replicate 2 (some (plain ([1], 3) ([1], 2)))]
-- A round whose edge does not write the counter is refused, and so is each step
-- with another value of a binding that stays.
#guard (round (acts := unwritten))[2]? ==
  some (List.replicate 2 (some { plain ([1], 3) ([1], 2) with state := false, versions := false }))
#guard (round (store := other (binderName "k" [0]))).all (·.all fun
  | some s => !s.state && !s.versions && s.covered && s.places && s.slots
  | none => false)

/-! ## A match on a measure -/

/-- A match on the length of an array a reference names, with an arm of a
literal, and a value match on the array's own. -/
def measuredThrough : String := program "" ["  let k = 0_u64;", "  let items = array_filled::<u64, 3>(value: 6_u64);",
  "  let r = &items;", "  match r^.len {", "    3_u64 => {", "      set k = 1_u64;", "    }", "    else => {", "    }", "  }",
  "  let n = match items.len {", "    3_u64 => {", "      give 5_u64;", "    }", "    else => {", "      give 6_u64;", "    }",
  "  }", "  let m = match r^.len {", "    4_u64 => {", "      give 5_u64;", "    }", "    else => {", "      give 6_u64;",
  "    }", "  }", "  let e = k;"]

-- StatementInstances.takeAct has no case that executes measureAt or
-- measureThrough. Check the edges' order and the result of execution separately.
private def measuredArms (prm : RowParams) (text : String) (pos : SPos) : List Nat :=
  (treeOf text).toList.flatMap fun tree =>
    let src := readSource tree
    (src.fn? "main").toList.flatMap fun fn =>
      (symEdgesOf prm (declaredParams tree none) src fn { fn := "main", pos }).filterMap fun edge =>
        let relevant := edge.acts.filter fun
          | .measureAt .. | .measureThrough .. | .arm .. => true
          | _ => false
        match relevant with
        | [.measureAt x _ _ "len", .arm y _ k _]
        | [.measureThrough x _ _ "len", .arm y _ k _] => if x == y then some k else none
        | _ => none

#guard [[3], [4], [5]].all fun pos => measuredArms DeclaredPlaces.params measuredThrough pos == [0, 1]
#guard endHolds measuredThrough "e" [6] 1
#guard endHolds measuredThrough "n" [4] 5
#guard endHolds measuredThrough "m" [5] 6

-- A window stores its length, capacity and head in three distinct words,
-- as in MissingStepsTesting. Reading the capacity would enter the other arm.
private def windowMatch := program "struct Window {\n  a: u64;\n  b: u64;\n  c: u64;\n  cells: Array<u64, 3>;\n}\n\n"
  ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let w = Window(a: 2_u64, b: 3_u64, c: 1_u64, cells: v);",
   "  let n = match w.len {", "    2_u64 => {", "      give 5_u64;", "    }", "    else => {", "      give 6_u64;",
   "    }", "  }", "  let e = n;"]

private def windowParams (i : Nat) : RowParams :=
  { DeclaredPlaces.params with
    measure := fun _ s => if s.tokens.any (·.text == "len") then some (.word [i]) else none }

private def windowGives (i : Nat) (expected : Int) : Bool :=
  (treeOf windowMatch).any fun tree =>
    (machines { source := readSource tree, params := windowParams i }).any fun m =>
      match m.store.get? (Place.binding ([], 0) (binderName "e" [3])) with
      | some (.owned (.int 64 false z)) => z == expected
      | _ => false

#guard measuredArms (windowParams 0) windowMatch [2] == [0, 1]
#guard windowGives 0 5
#guard windowGives 1 6

end EdgesTaken
