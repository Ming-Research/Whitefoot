import Fixtures.StatementInstances
import Fixtures.DeclaredPlaces
import Fixtures.ArrayLayout
import Fixtures.StateCounterexamples
import Fixtures.FirstCaseExecution
import Whitefoot.FirstCaseProof.FactsClosure
import Whitefoot.DescribeStatements.Rows
import Whitefoot.DescribeStatements.StartedCalls
import Whitefoot.RowActsStatements.Common

/-!
# Instances of the parts of `RowTakesActs`

The statements of `Whitefoot/RowActsStatements.lean` say what a walk, a write
and a statement's form are of the acts of an edge. In two of these instances
the row and the acts go apart: a walk that stops, after which the acts still
read; and a guard, tested when another strand has changed the state since the
statement's row began. In the third they keep one order: a statement that moves
a part reads what the part holds, then consumes it, then binds what it read.
`StatementInstances.lean` has the plain statements.

As there, the acts are taken under the valuation of one arrival, and
`takeActs_sound` says what a passing check proves of them.
-/

namespace RowActsInstances

open Kernel

/-! ## A walk that stops -/

section Stops

variable {σ : StateSetting}

/-- Whether an act selects an element past the end of a run, by an offset that
holds a value of its type. -/
def pastRun (st : State σ) (v : SValuation) (act : Act σ) : Bool :=
  act.place?.any fun p =>
    match p.path with
    | .index i :: _ =>
      st.startsInRun p.base && (runElements st (evalAll σ v st) p.base).any fun es =>
        match contentIn (evalAll σ v st) (st.canon i) with
        | some (.owned (.int 64 false z)) =>
          (st.tyOf (st.canon i)).any (typedHeld σ (.owned (.int 64 false z))) && decide ((es.length : Int) ≤ z)
        | _ => false
    | _ => false

theorem pastRun_sound {st : State σ} {v : SValuation} {act : Act σ} (h : pastRun st v act = true) :
    ∃ names, PastRun σ st v act names := by
  simp only [pastRun, Option.any_eq_true] at h
  obtain ⟨p, hp, h⟩ := h
  split at h
  · rename_i i rest path
    simp only [Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨starts, es, run, h⟩ := h
    split at h
    · rename_i z offset
      simp only [Bool.and_eq_true, Option.any_eq_true] at h
      obtain ⟨⟨ty, hty, typed⟩, past⟩ := h
      exact ⟨_, p, i, rest, es, z, hp, path, rfl, starts, run, ⟨offset, ty, hty, typed⟩, of_decide_eq_true past⟩
    · cases h
  · cases h

end Stops

namespace Subscripts

open ArrayLayoutProbe Fixture

/-- The probes' setting, whose arrays hold arrays. -/
abbrev nested : StateSetting := StateCounter.cx

instance : DecidableEq nested.Ty := inferInstanceAs (DecidableEq RelProbe.T)

def text : String :=
  "fn pick(p: &[Array<u8, 2>], b: Array<u64, 2>, i: u64, k: u64) -> result: u8 reads(p) {\n" ++
    "  let x = p^[i][b[k]];\n  return x;\n}\n"

def source : Option Source :=
  match judgeRecord .source (bytesOf text) with
  | .derived tree _ => some (readSource tree)
  | _ => none

/-- `pick`'s entry: `p` a reference to a run of arrays. -/
def sig : EntrySig nested :=
  { fn := "pick", ranges := [("p", .contiguous)],
    params := [("p", RelProbe.T.ref (.projection (.arr (.int 8 false))), true),
      ("b", RelProbe.T.arr RelProbe.u64, false), ("i", RelProbe.u64, false), ("k", RelProbe.u64, false)],
    contract := { params := ["p", "b", "i", "k"], result := "result", requires := [], ensures := [] }, ctx := {} }

/-- The store as `pick` begins: `p` refers to the two arrays of `table`, the
second first, and `b` holds 1 and 0. -/
def entering (i k : Nat) : Store :=
  [("k", Held.owned (u64V k)), ("i", .owned (u64V i)),
    ("b", .owned (OwnFixture.storage 2 2 0 [some (u64V 1), some (u64V 0)])), ("p", Nested.capture)].foldl
      (fun s x => s.setRoot (.binding act x.1) (some x.2)) (Nested.atByte 169)

def arrival (i k : Nat) : ArrivalAt nested :=
  { store := entering i k, entry := entering i k, history := [base.root, .binding act "p"],
    place := placesAt (entering i k) [] act referentBinding, took := fun _ => none }

def valuation (i k : Nat) : SValuation :=
  { base := entryBaseOf (entering i k) act ["b", "i", "k"] ["p"], own := entryRunOf (entering i k) act ["p"],
    took := fun _ => none, place := (arrival i k).place }

/-- What the walk of `p^[i][b[k]]` and its acts come to: whether the state at
the entry covers the arrival; how the row ends, its place compared with the
one the acts name; whether every act is taken, a read of `b` among them; and
whether an act that uses the place is then undefined, through the reference and
at the root it refers to. -/
structure Walked where
  covered : Bool
  row : String
  taken : Bool
  readsB : Bool
  undefined : List Bool
  deriving BEq, Repr

def walked (i k : Nat) : Option Walked := do
  let src ← source
  let f ← src.fn? "pick"
  let s ← stmtAt f.body [0]
  let p ← s.stmt.own.find? fun t => t.prod == "place" && t.tokens.any (·.text == "^")
  let rd : ActReads nested :=
    { names := scopeAt f [0], referent := referentAt f [0], place := referentPlaceAt f [0],
      litTy := fun _ => none, exprTy := fun _ => none }
  let (acts, q) ← placeActs rd "x" 60 p
  let st := stateAtEntry nested sig
  let (a, v) := (arrival i k, valuation i k)
  let named := (q.root.bind fun r => placeUnder nested (st.applyAll acts) v r q.path)
  let through := q.through.bind fun ref =>
    match ((st.applyAll acts).targetsOf (st.applyAll acts).nodes.length ref).filter
        (RefTarget.selected v (evalAll nested v (st.applyAll acts))) with
    | [t] => throughPlace nested (st.applyAll acts) v a.store ref t q.path
    | _ => none
  let row : Row SourcePt := withPlace Fixture.params src act rd.names 60 p fun place =>
    .outside (if named == some place.place && through == some place.place then "found" else "elsewhere")
  return {
    covered := StatementInstances.coversB st a v
    row := (match execRow {} row a.store [] with | .stuck why => why | _ => "goes on")
    taken := (StatementInstances.takeActs v st acts a v).isSome
    readsB := (acts.any fun | .read _ "b" _ => true | _ => false)
    undefined := q.paths.map fun path =>
      pastRun (st.applyAll acts) v (match path.base with
        | .root r => .read "used" r path.path
        | .through ref => .readThrough "used" ref path.path) }

/-- What the row says where it stops. -/
def past : String := "a subscript past the elements of a range reference"

#guard stuckOwner past == some .operations

-- The row stops at `i` and does not read `b[k]`. Every act is taken, that
-- read among them, and the act that uses the place is undefined.
#guard walked 5 1 == some { covered := true, row := past, taken := true, readsB := true, undefined := [true, true] }
-- With `i` in the run both find one place, and nothing is undefined.
#guard walked 0 1 == some { covered := true, row := "found", taken := true, readsB := true, undefined := [false, false] }
-- Where `k` is past `b` too, the row stops at `i` all the same, and the acts
-- are not all taken. The walk asks only for those up to the value of `i`
-- (`UnreachedReads.lean`).
#guard walked 5 9 == some { covered := true, row := past, taken := false, readsB := true, undefined := [true, true] }

end Subscripts

/-! ## A guard tested after another strand's write -/

namespace Guard

open FirstCaseProbe

/-- What the facts check carries at each machine of the first schedule: the
started context waits at zero, then `main` sets the state. -/
def carried : List FactsCarry :=
  match firstMachines with
  | [] => []
  | m :: rest => (rest.foldl (init := [factsStart firstCaseFactsSpec m]) fun ks m =>
      match ks with
      | k :: _ => factsStep firstCaseFactsSpec k m :: ks
      | [] => []).reverse

/-- What the test of the started context's guard at one machine and the acts
of its edge come to: the test's value; whether the state at the statement
covers what that machine holds; whether the acts before the branch give the
guard that value; whether the edge into the block is taken; and whether the
store the acts leave holds what the machine's does, and is the same list. -/
structure Tested where
  value : Bool
  covered : Bool
  agrees : Bool
  enters : Bool
  sameContents : Bool
  sameList : Bool
  deriving BEq, Repr

/-- The guard's test in a store. -/
def testIn (o : ObjId) (h : Atomic) (s : Store) : Option Bool :=
  match evalTest (h.held o) (h.test []) s [] with
  | .ok (b, _) => some b
  | .error _ => none

-- The guard may read fired only while the statement holds the cancellation.
#guard
  let stop : ObjId := ([], 1)
  let store : Store := { roots := [(.state stop, .owned (.agg false 0 (.full (Owned.bool false) .nil)))] }
  let fired : Place := ⟨.state stop, [0]⟩
  let header : Atomic := { beside := [stop], test := fun _ => .read fired fun v => .result (v == .owned (Owned.bool true)) }
  testIn ([], 0) header store == some false &&
    (testIn ([], 0) { header with beside := [] } store).isNone

def tested (k : FactsCarry) : Option Tested := do
  let strand ← k.prev.strand? [0]
  let .atomic o header _ _ := strand.mode | none
  let f ← strand.frames.head?
  let value ← guardValue k.prev [0]
  let a := arrivalRead firstCaseStateSetting ValidityDigest.ofTrace referentBinding (some k.records) [0] f k.prev
  let v := witnessValuation firstCaseSource a f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
  let .step p acts := SymCode.into firstCaseSym (SPt.of (sp "wait_until_set" [0, 0, 0])) | none
  guard (p = SPt.of f.point)
  let st ← stateAt firstCaseSym firstCaseDerives p
  let some (.branch cond true _) := acts.getLast? | none
  let (root, ver) ← acts.findSome? fun | .atomic root ver _ _ => some (root, ver) | _ => none
  -- The state's place is the object the row's header names, and its version
  -- is what the machine that tests holds there.
  let state : Place := { root := .state o, path := [] }
  let later : SValuation :=
    { base := fun _ => none, own := fun x => if x == ver then k.prev.store.get? state else none, took := a.took,
      place := fun r => if r == root then some state else a.place r }
  let (b, w) ← StatementInstances.takeActs later st acts.dropLast a v
  let after := st.applyAll acts.dropLast
  return {
    value
    covered := StatementInstances.coversB st a v
    agrees := sameHeld (contentIn (evalAll firstCaseStateSetting w after) (after.canon cond))
        (some (.owned (Owned.bool value))) && testIn o header b.store == some value
    enters := (StatementInstances.takeActs later st acts a v).isSome
    sameContents := (k.prev.store.roots ++ b.store.roots).all fun (r, _) =>
      sameHeld (b.store.root? r) (k.prev.store.root? r)
    sameList := b.store.roots.map (·.1) == k.prev.store.roots.map (·.1) }

/-- The tests at the machines where the started context waits. -/
def tests : List Tested := carried.filterMap tested

-- At every machine the acts, taken in what it holds, give the guard the value
-- the test has there, and the edge into the block is taken where it is true.
#guard !tests.isEmpty && tests.all fun t => t.covered && t.agrees && t.sameContents && t.enters == t.value
-- The guard is false until `main` writes the state and true at the test that
-- lets the context in, with no arrival of the context between them.
#guard (tests.map (·.value)).eraseDups == [false, true]
-- The act that binds the reference puts there what the statement's row did,
-- so the store has the same contents in another order.
#guard tests.any fun t => t.value && !t.sameList

/-- What `GuardedStates` says at one machine of the object the started
context waits for: none where the context does not wait or another strand holds
the object; else the integer its state is there, and whether the state, with
`content` read in its place, is a value of the type the statement's act names
and satisfies the clauses `carried` over it. -/
def guarded (content : Owned → Owned) (carried : List (String × Stated)) (k : FactsCarry) : Option (Int × Bool) := do
  let strand ← k.prev.strand? [0]
  let .atomic o _ _ _ := strand.mode | none
  guard (k.prev.strands.all fun y => y.id == [0] || !y.holding.contains o)
  let .step _ acts := SymCode.into firstCaseSym (SPt.of (sp "wait_until_set" [0, 0, 0])) | none
  let ty ← acts.findSome? fun | .atomic _ _ ty _ => some ty | _ => none
  let some (.owned w) := k.prev.store.get? { root := .state o, path := [] } | none
  let z ← intOf w
  let w := content w
  return (z, typedHeld firstCaseStateSetting (.owned w) ty && carried.all fun (x, clause) =>
    decideStated firstCaseStateSetting.toRelSetting
      { entry := k.prev.store, now := k.prev.store, history := ValidityDigest.ofTrace k.prev.trace,
        roots := [{ name := x, root := .state o, held := .owned w, ty }] } clause)

def guardedAt (content : Owned → Owned) (carried : List (String × Stated)) : List (Int × Bool) :=
  (Guard.carried.filterMap (guarded content carried)).eraseDups

-- The state is a `u64` at each machine where the context waits, before `main`
-- writes it and after.
#guard guardedAt id [] == [(0, true), (1, true)]
-- A content that is no `u64` is refused.
#guard guardedAt (fun _ => Owned.bool true) [] == [(0, false), (1, false)]
-- Were the type to carry that the state is zero, `main`'s write would break it.
#guard guardedAt id [("w", .rel (.cmp .eq (.name "w") (.lit 64 false 0)))] == [(0, true), (1, false)]

end Guard

/-! ## A statement that moves a part -/

namespace Destructuring

open Fixture

/-- A part moved out of its owner and taken apart. -/
def text : String := DeclaredPlaces.program DeclaredPlaces.purseDecl ["  let s = make_purse(first: 6_u64);",
  "  let Token(number: n, mark: m) = move s.token;", "  let x = n;"]

/-- What the facts check carries at each machine of a run of `main`. -/
def carried {σ : StateSetting} (code : SourceCode) (F : FactsSpec σ) : List FactsCarry :=
  match DeclaredPlaces.machines code with
  | [] => []
  | m :: rest => (rest.foldl (init := [factsStart F m]) fun ks m =>
      match ks with
      | k :: _ =>
        let arrivals := stepArrivals k.prev m
        factsFrom F k.records (DeclaredPlaces.withReturns code F.sym k arrivals) k.problems arrivals m :: ks
      | [] => []).reverse

/-- For each step of the run from a phase of the statement at `[1]`, whether
the acts of the edges `change` gives are taken, and whether what they leave is
what the machine holds. -/
def stepsOf (change : ∀ {σ : StateSetting}, List (Act σ) → List (Act σ)) : List (Option Bool) :=
  (DeclaredPlaces.treeOf text).toList.flatMap fun tree =>
    let c := DeclaredPlaces.symOf tree
    let altered : SrcCode (sourceStateSettingOf (typeDeclsOf tree)) :=
      { c with table := c.table.map fun (q, i) => (q, match i with
        | .step p acts => .step p (if p.fn == "main" && p.pos == [1] then change acts else acts)
        | i => i) }
    let F : FactsSpec (sourceStateSettingOf (typeDeclsOf tree)) :=
      { src := readSource tree, sym := c, derives := srcDerives, hist := fun _ => (), referent := referentBinding }
    -- Between the two rows the machine ends the part's owner, at no point.
    let ks := (carried { source := readSource tree, params := DeclaredPlaces.params } F).filter fun k =>
      (StatementInstances.atPoint k.prev).isSome
    let read := fun (k : FactsCarry) (f : Frame SourcePt) =>
      arrivalRead (sourceStateSettingOf (typeDeclsOf tree)) F.hist F.referent (some k.records) [] f k.prev
    let value := fun (k : FactsCarry) (f : Frame SourcePt) =>
      witnessValuation F.src (read k f) f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
    (ks.zip ks.tail).filterMap fun (k, k') => do
      let f ← StatementInstances.atPoint k.prev
      let f' ← StatementInstances.atPoint k'.prev
      guard (f.point.fn == "main" && f.point.pos == [1] && f.act == f'.act)
      return (StatementInstances.reach altered srcDerives (fun _ _ => none) none (value k' f') (SPt.of f.point)
          (read k f) (value k f) 6 (SPt.of f'.point)).bind fun (b, _) =>
        (stateAt c srcDerives (SPt.of f'.point)).map fun st =>
          (StatementInstances.namesOf st).all fun r => b.place r == (read k' f').place r &&
            (b.place r).all fun p => sameHeld (b.store.get? p) ((read k' f').store.get? p)

/-- The acts with each consumption before every read. -/
def consumedFirst {σ : StateSetting} (acts : List (Act σ)) : List (Act σ) :=
  let consumes : Act σ → Bool := fun | .write _ _ .consumed _ => true | _ => false
  acts.filter consumes ++ acts.filter (!consumes ·)

/-- The acts with the first of several bindings given the value of the last. -/
def otherValue {σ : StateSetting} (acts : List (Act σ)) : List (Act σ) :=
  let values := acts.filterMap fun | .declare _ _ x _ => some x | _ => none
  match values, values.getLast? with
  | first :: _ :: _, some last => acts.map fun
    | .declare y root x ver => .declare y root (if x == first then last else x) ver
    | act => act
  | _, _ => acts

-- The part is held, then taken apart: two steps, each its symbolic step.
#guard stepsOf id == [some true, some true]
-- With the consumption before the reads, nothing is left to read.
#guard stepsOf consumedFirst == [none, none]
-- With `n` given `mark`'s value, the acts are taken and leave what the machine
-- does not hold.
#guard stepsOf otherValue == [some true, some false]

end Destructuring

end RowActsInstances
