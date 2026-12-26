import Fixtures.ArrivalMoments
import Fixtures.RowActsInstances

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
-/

namespace FunctionEnds

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments

/-- What an end comes to: how many parameters were given a reference; whether
the parameters' places and entry contents, the store where the references lead
and their validity are the machine's; whether the state at the end covers the
arrival; and whether it names the value returned. -/
structure Ended where
  refs : Nat
  places : Bool
  store : Bool
  valid : Bool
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
def endsOf (text fn : String) (change : Change := {}) : List (Except String Ended) :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := tracedOf (typeDeclsOf tree)
    let src := readSource tree
    let code : SourceCode := { source := src, params := DeclaredPlaces.params }
    let sym : SrcCode σ := Kernel.srcCode DeclaredPlaces.params (tracedParams tree) src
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
          refs := refs.length
          places := params.all fun x => last.place x == a.place x && sameHeld (content last x) (content a x)
          store := !led.isEmpty && led.all fun p => sameHeld (last.store.get? p) (there.get? p)
          valid := refs.all fun x => σ.refValid history (.binding f.act (entryName x)) &&
            σ.refValid atEnd.trace (.binding f.act (entryName x))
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

def fillEnd : Ended := { refs := 1, places := true, store := true, valid := true, covered := true, value := true }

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
  { fillEnd with valid := false }
-- Another value returned.
#eval expect "another result" (endsOf filled "fill" { result := fun _ => [.int 64 false 9] })
  { fillEnd with value := false }

end FunctionEnds
