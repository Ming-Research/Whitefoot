import Fixtures.SelectedReferences

/-!
# The arrival after a wait, with two strands

A strand that waits lets the others run, so the machine at its next arrival can
hold another state of an object than the one that ran its row. One program is
run by two schedules here.

- The started context comes to a guard that is false and waits. `main` then
  writes the object, the guard holds and the context enters its block. The way
  to its arrival begins at the reading of the machine that tested the guard,
  not of the one that ran the row (`Reader.Begins`, `guarded`).
- `main` comes to its return first and waits for the context, which writes the
  object `main` does not hold. The arrivals on `main`'s way agree with the
  machine right after the row, whose moment `Reader.Moment` takes for a row
  that joins, and have its states of the objects. The machine in which `main`
  goes on has another state of the object.

Each way is walked by `ArrivalMoments.walk` and compared with the moment as
there. At the guard a way from the other machine, one with a changed store and
one over a changed edge are refused: an act of each is not taken. At the join
the way agrees with both machines, by `Reader.ValidIn`: no root of the states on
`main`'s way is placed at the object's state, so `Reader.holdsAt` does not
compare it. The check there says that the two machines differ, and in what. It
does not refuse the later one as the moment.
-/

namespace WaitingArrivals

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

/-- `main` starts a context that waits until the cell is not zero and then
writes 2, writes 1 itself, and returns. The status is bound before, so that the
way of the return has no call's end on it, whose store would stand for the
arrival's. -/
def guarded : String :=
  "fn wait_until_set(cell: Shared<u64>) -> result: unit pure waits {\n  atomic value = &cell when value^ != 0_u64 {\n" ++
    "    set value^ = 2_u64;\n  }\n  return unit;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure waits {\n" ++
  "".intercalate (["  let cell = shared_new::<u64>(value: 0_u64);",
    "  let handle = shared_share::<u64>(shared: &cell);",
    "  spawn wait_until_set(cell: move handle);", "  atomic value = &cell {", "    set value^ = 1_u64;", "  }",
    "  let done = std::process::exit_status(code: 0_u8);", "  return done;", "}"].map (· ++ "\n"))

def guardedParams : RowParams :=
  LeavingAtomic.withVariants [("main", binderName "cell" [0]), ("wait_until_set", "cell")]

/-- The machines of the run in which the first strand of `order` that can step
does. -/
def machinesBy (code : SourceCode) (order : List StrandId) : Nat → Machine SourcePt → List (Machine SourcePt)
  | 0, m => [m]
  | n + 1, m => match order.findSome? fun s => stepBy code {} m s with
    | some next => m :: machinesBy code order n next
    | none => [m]

/-- A way walked from one reading to the arrival after a wait, compared with a
trace and a store.

- `agrees`: every arrival on it is one `Reader.ValidIn` allows.
- `settles`: the last one has the places of the machine's arrival, and holds
  the same there at each root of the state.
- `states`: the last one's store has what the moment's does at the state of
  every object. -/
structure Compared where
  agrees : Bool
  settles : Bool
  states : Bool
  deriving BEq, Repr

/-- The arrival of a strand after a wait. `atGuard` says that it waited at a
guard, and otherwise it waited for the contexts it started. `changed` says
whether another strand changed the state of an object during the wait. `right`
is the way `Reader.ReachedFrom` asks for. `other` is the one from the other
machine for a guard, and the comparison with the other machine for a join. None
is a way an act of which is not taken. `store` is the way from a reading with
another state in the objects, and `edge` the way over the edge whose branches
are taken the other way. -/
structure Waited where
  atGuard : Bool
  changed : Bool
  right : Option Compared
  other : Option Compared
  store : Option Compared
  edge : Option Compared
  deriving BEq, Repr

/-- The store with 7 in the state of every object. -/
def otherStates (s : Store) : Store :=
  { s with roots := s.roots.map fun (r, h) => match r with
    | .state _ => (r, .owned (.int 64 false 7))
    | _ => (r, h) }

/-- Whether two stores have the same in the state of every object. -/
def sameStates (s t : Store) : Bool :=
  ((s.roots ++ t.roots).map (·.1)).all fun
    | .state o => sameHeld (s.root? (.state o)) (t.root? (.state o))
    | _ => true

/-- The code whose transfer into one point has each branch the other way. -/
def branched {σ : StateSetting} (c : SrcCode σ) (at_ : SPt) : SrcCode σ :=
  let flip : List (Act σ) → List (Act σ) := fun acts => acts.map fun
    | .branch x truth site => .branch x (!truth) site
    | act => act
  { c with table := c.table.map fun (q, into) => (q, if q == at_ then match into with
      | .step r acts => .step r (flip acts)
      | into => into
    else into) }

/-- The arrivals of strand `s` after a wait at a guard or at a join of every
context it started, in the run by `order`. -/
def waitsOf (prm : RowParams) (text : String) (order : List StrandId) (s : StrandId) : List Waited :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := tracedOf (typeDeclsOf tree)
    let src := readSource tree
    let code : SourceCode := { source := src, params := prm }
    let sym : SrcCode σ := Kernel.srcCode prm (tracedParams tree) src
    let derives : State σ → Obligation → Bool := ObligationProblem.derives
    let F : FactsSpec σ := { src, sym, derives, hist := fun t => t, referent := referentBinding }
    let ks : List FactsCarry := match machinesBy code order 200 (Machine.start code) with
      | [] => []
      | m :: rest => (rest.foldl (init := [factsStart F m]) fun ks m =>
          match ks with
          | k :: _ =>
            let arrivals := stepArrivals k.prev m
            factsFrom F k.records (withReturns code sym k arrivals) k.problems arrivals m :: ks
          | [] => []).reverse
    let read := fun (k : FactsCarry) (f : Frame SourcePt) =>
      arrivalRead σ F.hist F.referent (some k.records) s f k.prev
    let value := fun (k : FactsCarry) (f : Frame SourcePt) =>
      witnessValuation src (read k f) f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
    let ready := ks.zipIdx.filterMap fun (k, i) => ((readyOf k.prev).lookup s).map fun f => (k, i, f)
    (ready.zip (ready.drop 1)).filterMap fun ((n, i, g), (m, j, f)) => do
      guard (i + 1 < j && g.act == f.act)
      let strand ← n.prev.strand? s
      let .ok _ _ c := execRow strand.reach (Code.rowAt code g.point g.act) n.prev.store [] | none
      let atGuard ← match c with
        | .atomicBegin .. => some true
        | .join _ => some false
        | _ => none
      let first ← ks[i + 1]?
      let last ← ks[j - 1]?
      let way := fun (c : SrcCode σ) (k : FactsCarry) (alter : Store → Store) (t : Machine SourcePt) => do
        let a0 := read k g
        let (b, _, seen) ← (walk id recorded c derives (t.store, t.trace) (value m f) (read m f).took (SPt.of g.point)
          { a0 with store := alter a0.store } (value k g) 8 (SPt.of f.point)).toOption
        let there ← stateAt sym derives (SPt.of f.point)
        let agrees ← seen.mapM fun (q, x) => (stateAt sym derives q).map fun st =>
          Reader.bindingsPlaced st f.act x && Reader.validAt st f.act t.trace [] x && Reader.holdsAt st t.store x
        return ({ agrees := agrees.all id, settles := sameAt there b (read m f),
                  states := sameStates b.store t.store } : Compared)
      let flipped := branched sym (SPt.of f.point)
      return if atGuard then
        { atGuard, changed := !sameStates n.prev.store last.prev.store, right := way sym last id m.prev
          other := way sym n id m.prev, store := way sym last otherStates m.prev, edge := way flipped last id m.prev }
      else
        { atGuard, changed := !sameStates first.prev.store m.prev.store, right := way sym n id first.prev
          other := way sym n id m.prev, store := way sym n otherStates first.prev, edge := way flipped n id first.prev }

/-- What a way that ends as it should comes to. -/
def same : Compared := { agrees := true, settles := true, states := true }

-- The context waits while the cell is 0, and `main` sets it. The way from the
-- machine that tested the guard agrees with the arrival. The row's own machine
-- has 0 in the cell, so the acts of the edge into the block are not taken from
-- it; nor are they from a reading with another state, or where the edge is that
-- of a false test.
#eval expectRun "guard" (fun
    | [x] => x.atGuard && x.changed && x.right == some same && x.other.isNone && x.edge.isNone &&
        x.store.isNone
    | _ => false)
  (.ok (waitsOf guardedParams guarded [[0], []] [0]) : Except String (List Waited))
-- `main`'s own atomic statement has no guard, and the cell is as it was when it
-- enters its block. It waits at its return while the context writes the cell.
-- The way has the state of the machine right after the row at every object, and
-- not that of the one in which `main` goes on. Nor has a way from a reading with
-- another state. `ValidIn` allows all three, since no state on the way has a
-- root there.
#eval expectRun "join" (fun
    | [first, x] => first.atGuard && !first.changed && first.right == some same &&
        !x.atGuard && x.changed && x.right == some same &&
        x.other == some { same with states := false } && x.store == some { same with states := false }
    | _ => false)
  (.ok (waitsOf guardedParams guarded [[], [0]] []) : Except String (List Waited))

/-! ## A loop whose body begins with an invariant -/

/-- A loop gone round twice, whose header has an invariant and whose body begins
with an invariant statement. -/
def led : String := program "" ["  let n = 0_u64;", "  loop (", "    invariant bounded: n <= 1_u64",
  "  ) {", "    invariant steady: n <= 1_u64;", "    set n = 1_u64;", "  }"]

def ledSteps : List (Except String ArrivalMoments.Step) := stepsOf DeclaredPlaces.params led 10

/-- The tags of the points between machines the steps pass, and the steps that
do not agree with their moment. -/
def ledSeen : List (List String) × List String :=
  ((okSteps ledSteps).map fun s => (s.seen.map (·.tag)).filter (!·.isEmpty),
    failing (fun x => x.moment && x.held && x.placed) ledSteps)

/-- Whether a header of the code has an invariant. -/
def ledStated : Bool :=
  (treeOf led).any fun tree => (Kernel.srcCode DeclaredPlaces.params (tracedParams tree) (readSource tree)).table.any
    fun (_, into) => match into with
      | .header _ _ h => !h.stated.isEmpty
      | _ => false

#guard ledStated
-- The header and the statement are passed as the loop is entered and as it is
-- gone round.
#eval expectRun "led" (fun (tags, failed) => failed.isEmpty &&
    (tags.filter fun ts => ts.contains "header" && ts.length ≥ 2).length ≥ 3)
  (.ok ledSeen : Except String (List (List String) × List String))

end WaitingArrivals
