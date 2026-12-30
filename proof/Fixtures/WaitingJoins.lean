import Fixtures.SelectedReferences

/-!
# The arrival after a wait for one started call

A binding takes the result of a started call [WAIT-3], and the caller waits for
that call alone. Its moment is the first machine after the join's row at which
the caller goes on (`Reader.Moment`, a row that is no `.join`). In between,
other strands can write objects the caller does not hold.

In `marked` the caller comes to the join first, and the call it waits for then
writes an object the caller has a handle to and does not hold. The arrival after the
call has the store of the machine that made the join's row (`StoreKept`), where
the object has its old state. A reference the caller counts as valid leads to
no object it does not hold, so the arrivals on the way agree with the moment
(`Reader.ValidIn`). An arrival with another value at the binding that took the
result, or at any other binding of the caller, does not.
-/

namespace WaitingJoins

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

def marked : String :=
  "fn mark(cell: Shared<u64>) -> out: u8 pure waits {\n  atomic value = &cell {\n    set value^ = 2_u64;\n  }\n" ++
    "  return 5_u8;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure waits {\n" ++
  "".intercalate (["  let cell = shared_new::<u64>(value: 0_u64);",
    "  let handle = shared_share::<u64>(shared: &cell);", "  let a = spawn mark(cell: move handle);",
    "  let k = 3_u8;", "  let p = &k;", "  let t = a;", "  let u = p^;",
    "  return std::process::exit_status(code: 0_u8);", "}"].map (· ++ "\n"))

def markedParams : RowParams :=
  LeavingAtomic.withVariants [("main", binderName "cell" [0]), ("mark", "cell")]

/-- The machines of the run in which the first strand of `order` that can step
does. -/
def machinesBy (code : SourceCode) (order : List StrandId) : Nat → Machine SourcePt → List (Machine SourcePt)
  | 0, m => [m]
  | n + 1, m => match order.findSome? fun s => stepBy code {} m s with
    | some next => m :: machinesBy code order n next
    | none => [m]

/-- Whether two stores have the same in the state of every object. -/
def sameStates (s t : Store) : Bool :=
  ((s.roots ++ t.roots).map (·.1)).all fun
    | .state o => sameHeld (s.root? (.state o)) (t.root? (.state o))
    | _ => true

/-- What is seen of a join of one started call.

- `changed`: another strand changed the state of an object during the wait.
- `agrees`: every arrival on the way from the call's end is one
  `Reader.ValidIn` allows.
- `settles`: the last has the places of the machine's arrival, and holds the
  same there at each root of the state.
- `result`, `binding`: `agrees` where the last arrival has another value at the
  binding that took the result, and at another binding of the caller. -/
structure Joined where
  changed : Bool
  agrees : Bool
  settles : Bool
  result : Bool
  binding : Bool
  deriving BEq, Repr

/-- The joins of the first strand in the run by `order`, `other` being the
binding whose value is changed. -/
def joinsOf (prm : RowParams) (text : String) (order : List StrandId) (other : String) : List (Except String Joined) :=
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
      arrivalRead σ F.hist F.referent (some k.records) [] f k.prev
    let value := fun (k : FactsCarry) (f : Frame SourcePt) =>
      witnessValuation src (read k f) f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
    ks.zipIdx.filterMap fun (k, i) => do
      let g ← (readyOf k.prev).lookup []
      let strand ← k.prev.strand? []
      let .ok _ _ (.joinOne dest _) :=
        execRow strand.reach (Code.rowAt code g.point g.act) k.prev.store [] | none
      let later := ks.drop (i + 1)
      return (do
        let some moment := later.find? fun n => runsIn n.prev g.act | .error "the caller does not go on"
        let some (next, f) := later.findSome? fun n => ((readyOf n.prev).lookup []).map fun f => (n, f)
          | .error "the caller executes no row"
        let (last, _, seen) ← ArrivalMoments.walk id recorded sym derives (k.prev.store, k.prev.trace) (value next f) (read next f).took
          (SPt.of g.point) (read k g) (value k g) 8 (SPt.of f.point)
        let some there := stateAt sym derives (SPt.of f.point) | .error "no state at the arrival"
        let valid := fun (st : State σ) (x : ArrivalAt σ) =>
          Reader.bindingsPlaced st f.act x && Reader.validAt st f.act moment.prev.trace [] x &&
            Reader.holdsAt st moment.prev.store x
        let agrees ← seen.mapM fun (q, x) => match stateAt sym derives q with
          | none => Except.error s!"no state at {q.tag}"
          | some st => .ok (valid st x)
        let changedAt := fun (r : Root) =>
          valid there { last with store := last.store.setRoot r (some (.owned (.int 8 false 9))) }
        return { changed := !sameStates k.prev.store moment.prev.store, agrees := agrees.all id
                 settles := sameAt there last (read next f), result := changedAt dest.root
                 binding := changedAt (.binding f.act other) })

def seen (order : List StrandId) : Except String (List Joined) :=
  (joinsOf markedParams marked order (binderName "k" [3])).mapM id

/-- An arrival the moment allows, with either change refused. -/
def agreeing (changed : Bool) : Joined := { changed, agrees := true, settles := true, result := false, binding := false }

-- `main` comes to the join first and waits while the call writes the object.
#eval expectRun "the call runs during the wait" (· == [agreeing true]) (seen [[], [0]])
-- The call has ended before `main` comes to the join.
#eval expectRun "the call runs before the join" (· == [agreeing false]) (seen [[0], []])

end WaitingJoins
