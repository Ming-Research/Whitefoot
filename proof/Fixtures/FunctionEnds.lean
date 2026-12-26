import Fixtures.ArrivalMoments
import Fixtures.RowActsInstances
import Fixtures.SelectedReferences

/-!
# What a function's end reads of its parameters

`Reader.EndsAt` places a row that returns at an end of the symbolic code and
says what that end reads (`Reader.EndReads`): the place of each parameter, the
store where a parameter's reference leads, and whether the reference is valid
there, each as the machine has it after the row's own events. The program here
is run in a setting that reads validity of the trace, and at the last row of
the function asked for the check takes the acts of its edge from the machine's
arrival and compares what they leave with that machine.

`fill` is the function of the second whole program that writes through a
reference it is given. A store changed where the reference leads, a history
under which the reference is not valid and another result are each refused, by
the clause that speaks of it alone.

The other programs end by each further way a row returns: a propagation that
fails, a return that releases an owner first, one of several values, one that
moves a part out of an owner, one out of an atomic block, one that joins the
calls the function started, and a list that makes an object. Each function is
given a reference, so each end has one to read.
-/

namespace FunctionEnds

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments

/-- What an end comes to: its position and phase; how many parameters were given a reference; whether
the parameters' places and entry contents, the store where the references lead
and their validity are the machine's; whether what each root of the state was
passed on entry, where it is a parameter, is as valid as it is in the machine
(`EntriesValidAs`); whether the state at the end covers the arrival; and whether
it names the value returned. -/
structure Ended where
  at_ : SPos × Nat
  refs : Nat
  places : Bool
  store : Bool
  valid : Bool
  entries : Bool
  covered : Bool
  value : Bool
  deriving BEq, Repr

/-- What the check changes before it compares. -/
structure Change where
  /-- The machine's store after the row, given the places the references lead to. -/
  store : List Place → Store → Store := fun _ s => s
  /-- The history of the arrival at the end, given the same places. -/
  history : List Place → History → History := fun _ t => t
  result : List Owned → List Owned := id

/-- The ends of a function's activations in a run of `main`, or why one cannot
be checked. -/
def endsOf (text fn : String) (change : Change := {}) (prm : RowParams := DeclaredPlaces.params) : List (Except String Ended) :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := tracedOf (typeDeclsOf tree)
    let src := readSource tree
    let code : SourceCode := { source := src, params := prm }
    let sym : SrcCode σ := Kernel.srcCode prm (tracedParams tree) src
    let derives : State σ → Obligation → Bool := ObligationProblem.derives
    let F : FactsSpec σ := { src, sym, derives, hist := fun t => t, referent := referentBinding }
    (RowActsInstances.Destructuring.carried code F).filterMap fun k => do
      let f ← atPoint k.prev
      guard (f.point.fn == fn)
      let strand ← k.prev.strand? []
      let .ok store events (.ret rs) := execRow strand.reach (Code.rowAt code f.point f.act) k.prev.store [] | none
      return (do
        let atEnd := k.prev.afterRow [] store events
        let a := arrivalRead σ F.hist F.referent (some k.records) [] f k.prev
        let v := witnessValuation src a f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
        let some x := sym.exits.find? fun x => ({ x.point with tag := "" } : SPt) == SPt.of f.point
          | .error "the row is at no end of the code"
        let (last, w, _) ← walk id recorded sym derives (atEnd.store, atEnd.trace) v a.took (SPt.of f.point) a v 8
          x.point
        let some st := stateAt sym derives x.point | .error "no state at the end"
        let entry : Option (EntrySig σ) := sym.table.findSome? fun (q, i) =>
          match i with
          | .entry sig => if q.fn == fn then some sig else none
          | _ => none
        let some sig := entry | .error "the function has no entry"
        let params := sig.params.map (·.1)
        let content := fun (b : ArrivalAt σ) (x : String) => (b.place x).bind b.entry.get?
        let refs := params.filter fun x => match content last x with
          | some (.owned _) | none => false
          | some _ => true
        let led := refs.flatMap fun x => ((content last x).map heldPlaces).getD []
        let there := change.store led atEnd.store
        let history := change.history led last.history
        return {
          at_ := (f.point.pos, f.point.phase)
          refs := refs.length
          places := params.all fun x => last.place x == a.place x && sameHeld (content last x) (content a x)
          store := !led.isEmpty && led.all fun p => sameHeld (last.store.get? p) (there.get? p)
          valid := refs.all fun x => σ.refValid history (.binding f.act (entryName x)) &&
            σ.refValid atEnd.trace (.binding f.act (entryName x))
          entries := st.roots.all fun r => σ.refValid history (.binding f.act (entryName r.1)) ==
            σ.refValid atEnd.trace (.binding f.act (entryName r.1))
          covered := coversB st last w
          value := sameHeld (contentIn (evalAll σ w st) (st.canon x.value))
            (some (.owned (packResults (change.result rs)))) } : Except String Ended)

/-- The second whole program's `fill`, which gives back its count. -/
def filled : String := program ("fn fill(values: &Array<u64, 4>, count: u64, base: u64) -> done: u64 " ++
    "writes(values) contract {\n  requires count <= 4_u64;\n  ensures count <= 4_u64;\n} {\n" ++
    "  for (i in 0_u64..count) {\n" ++
    "    let v = base +wrap i;\n    set values^[i] = v;\n  }\n  return count;\n}\n\n")
  ["  let values = array_filled::<u64, 4>(value: 0_u64);",
   "  let done = fill(values: &values, count: 4_u64, base: 3_u64);", "  let x = done;"]

def shown (ends : List (Except String Ended)) : List String :=
  ends.map fun | .error e => e | .ok s => reprStr s

/-- Fails the build with what was found, where it is not the one end expected. -/
def expect (what : String) (ends : List (Except String Ended)) (want : Ended) : IO Unit :=
  match ends with
  | [.ok got] => unless got == want do throw (IO.userError s!"{what}: found {repr got}")
  | _ => throw (IO.userError s!"{what}: found {shown ends}")

def fillEnd : Ended :=
  { at_ := ([1], 0), refs := 1, places := true, store := true, valid := true, entries := true, covered := true,
    value := true }

#eval expect "fill's end" (endsOf filled "fill") fillEnd

/-- The store with another value at the roots of the places given. -/
def overwritten (ps : List Place) (s : Store) : Store :=
  ps.foldl (fun s p => s.setRoot p.root (some (.owned (.int 64 false 9)))) s

/-- The history after the roots of the places given leave their scope. -/
def endedAfter (ps : List Place) (t : History) : History :=
  t.push ⟨[], .scopeEnd (ps.map (·.root)), [], false⟩

-- The machine's store changed where `values` leads.
#eval expect "another store" (endsOf filled "fill" { store := overwritten }) { fillEnd with store := false }
-- A history in which what `values` refers to has left its scope.
#eval expect "a history that ends the reference" (endsOf filled "fill" { history := endedAfter })
  { fillEnd with valid := false, entries := false }
-- Another value returned.
#eval expect "another result" (endsOf filled "fill" { result := fun _ => [.int 64 false 9] })
  { fillEnd with value := false }

/-! ## The other ways a row returns -/

/-- An end of a function given one reference, at which each clause holds. -/
def endAt (pos : SPos) (phase : Nat) : Ended := { fillEnd with at_ := (pos, phase) }

/-- A program whose `main` calls `go` with a reference to `k`. -/
def going (decls signature : String) (body : List String) (call : String := "go(slot: &k)") : String :=
  program (decls ++ "fn go(" ++ signature ++ " {\n" ++ "".intercalate (body.map fun l => "  " ++ l ++ "\n") ++ "}\n\n")
    ["  let k = 1_u64;", s!"  let x = {call};"]

def checkedDecl : String := sumDecl ++ "fn checked(n: u64) -> made: Sum pure {\n  if n == 0_u64 {\n" ++
  "    let o = Overflow();\n    return Err(error: o);\n  }\n  return Ok(value: n);\n}\n\n"

/-- `go` propagates the failure a binding holds, or that of a call. -/
def failedWith (operand : String) : String := going checkedDecl "slot: &u64) -> made: Sum writes(slot)"
  ["let b = 7_u64;", "let given = checked(n: 0_u64);", "set slot^ = 5_u64;", s!"let y = propagate {operand};",
   "return Ok(value: y);"]

#eval expect "a failure of a binding" (endsOf (failedWith "given") "go") (endAt [3] 0)
#eval expect "a failure of a call" (endsOf (failedWith "checked(n: 0_u64)") "go") (endAt [3] 1)
#eval expect "a failure that releases" (endsOf (failedWith "given") "go" (prm := releasing ["b"])) (endAt [3] 4)
#eval expect "another failure" (endsOf (failedWith "given") "go" { result := fun _ => [.agg false 0 .nil] })
  { endAt [3] 0 with value := false }

def releasedText : String := going "" "slot: &u64) -> made: u64 reads(slot)" ["let b = 7_u64;", "return slot^;"]

#eval expect "a return that releases" (endsOf releasedText "go" (prm := releasing ["b"])) (endAt [1] 4)
#eval expect "another value after a release"
  (endsOf releasedText "go" { result := fun _ => [.int 64 false 9] } (prm := releasing ["b"]))
  { endAt [1] 4 with value := false }
#eval expect "a reference ended by a release's return"
  (endsOf releasedText "go" { history := endedAfter } (prm := releasing ["b"])) { endAt [1] 4 with valid := false, entries := false }

/-- `go` returns two values, which `main` takes apart. -/
def severalText : String := program ("fn go(slot: &u64) -> (one: u64, two: u64) reads(slot) {\n  let b = 7_u64;\n" ++
  "  return b, slot^;\n}\n\n") ["  let k = 1_u64;", "  let (x, y) = go(slot: &k);"]

/-- The returned values with the last another. -/
def lastChanged (rs : List Owned) : List Owned := rs.dropLast ++ [.int 64 false 9]

#eval expect "several values" (endsOf severalText "go") (endAt [1] 0)
#eval expect "several values after a release" (endsOf severalText "go" (prm := releasing ["b"])) (endAt [1] 4)
#eval expect "another second value" (endsOf severalText "go" { result := lastChanged }) { endAt [1] 0 with value := false }
#eval expect "another second value after a release"
  (endsOf severalText "go" { result := lastChanged } (prm := releasing ["b"])) { endAt [1] 4 with value := false }

/-- `go` moves a part out of an owner of its own and returns it. -/
def partText : String := program (purseDecl ++ "fn go(slot: &u64) -> made: Token reads(slot) {\n" ++
    "  let s = make_purse(first: slot^);\n  return move s.token;\n}\n\n")
  ["  let k = 1_u64;", "  let t = go(slot: &k);", "  let Token(number: n, mark: m) = move t;"]

/-- `go` rebinds the reference it is given, and its end consumes what it
returns. The postcondition reads through what `slot` was passed. -/
def reboundText : String := program (purseDecl ++ "fn go(slot: &u64) -> made: Purse reads(slot) contract {\n" ++
    "  requires slot^ == 1_u64;\n  ensures slot^ == 1_u64;\n} {\n  let s = make_purse(first: slot^);\n" ++
    "  let other = 1_u64;\n  set slot = &other;\n  return move s;\n}\n\n")
  ["  let k = 1_u64;", "  let p = go(slot: &k);"]

#eval expect "a return that consumes after a parameter was rebound" (endsOf reboundText "go") (endAt [3] 0)
#eval expect "what the rebound parameter was passed, ended" (endsOf reboundText "go" { history := endedAfter })
  { endAt [3] 0 with valid := false, entries := false }

#eval expect "a return that moves a part" (endsOf partText "go") (endAt [1] 11)
#eval expect "a return that moves a part and releases" (endsOf partText "go" (prm := releasing ["k", "slot"])) (endAt [1] 4)

/-- `go` returns out of an atomic block, after it started a call as a whole
statement where `starts` says so. -/
def atomicText (starts : Bool) : String := SelectedReferences.waiting
  ("fn idle() -> result: unit pure waits {\n  return unit;\n}\n\n" ++
    "fn go(cell: Shared<u64>, slot: &u64) -> made: u64 reads(slot) waits {\n" ++ (if starts then "  spawn idle();\n" else "") ++
    "  atomic value = &cell {\n    return slot^;\n  }\n  return 1_u64;\n}\n\n")
  ["  let cell = shared_new::<u64>(value: 3_u64);", "  let handle = shared_share::<u64>(shared: &cell);",
   "  let k = 7_u64;", "  let x = go(cell: move handle, slot: &k);"]

def atomicParams : RowParams := LeavingAtomic.withVariants [("go", "cell"), ("main", binderName "cell" [0])]

#eval expect "a return out of an atomic block" (endsOf (atomicText false) "go" (prm := atomicParams)) (endAt [0, 0, 0] 4)
#eval expect "one that joins" (endsOf (atomicText true) "go" (prm := atomicParams)) (endAt [1, 0, 0] 4)

/-- `go` starts a call as a whole statement and returns, and so joins it. -/
def joinedText : String := SelectedReferences.waiting
  ("fn idle() -> result: unit pure waits {\n  return unit;\n}\n\n" ++
    "fn go(slot: &u64) -> made: u64 reads(slot) waits {\n  spawn idle();\n  return slot^;\n}\n\n")
  ["  let k = 7_u64;", "  let x = go(slot: &k);"]

#eval expect "a return that joins" (endsOf joinedText "go") (endAt [1] 9)

/-- `go` returns a value and an object it makes. -/
def madeText : String := SelectedReferences.waiting
  ("fn go(slot: &u64) -> (one: u64, made: Shared<u64>) reads(slot) {\n" ++
    "  return slot^, shared_new::<u64>(value: 3_u64);\n}\n\n")
  ["  let k = 7_u64;", "  let (x, cell) = go(slot: &k);"]

#eval expect "a list that makes an object" (endsOf madeText "go" (prm := LeavingAtomic.withVariants [])) (endAt [0] 17)

end FunctionEnds
