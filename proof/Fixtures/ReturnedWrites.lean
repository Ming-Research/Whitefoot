import Fixtures.ArrivalMoments
import Fixtures.BodyReturns
import Fixtures.SelectedRuns

/-!
# Where an update writes its call's result

`CallsWriteBack` (`Whitefoot/EntryReturnStatements.lean`) says that after the
call of an in-place update the act that writes the result writes at the place
the machine saved before the call (`WritesBackAt`), and that the result has the
type there (`Act.WritesTyped`). The programs here are run, and both are checked
at the return of each update: of a binding, of a field behind a reference of
the same function, and of one behind a reference parameter.

The regions of a reference parameter's observations (`TargetRegions`) are not
decided: `regions` says whether the target's root is no parameter's referent,
where the condition asks nothing.

An update refuses a callee that writes above its target [OP-12], so no program
here has a callee that changes the window its target stands in.
-/

namespace ReturnedWrites

open Kernel Fixture DeclaredPlaces StatementInstances
open ArrivalMoments (tracedOf tracedParams recorded)
open SelectedRuns (referentThereB)

/-- What is seen of an update whose callee returned.

- `place`: the act writes at the place the machine saved, by the path from the
  binding or by the one target the reference has there.
- `valid`: the reference the act writes through is valid and leads to storage
  of its type. A binding asks nothing.
- `typed`: `Act.WritesTyped`.
- `regions`: the target's root is no reference parameter's referent. -/
structure Update where
  pos : SPos
  place : Bool
  valid : Bool
  typed : Bool
  regions : Bool
  deriving BEq, Repr

/-- `WritesBackAt` and `Act.WritesTyped`, decided but for the regions. -/
def updateAt {σ : StateSetting} [DecidableEq σ.Ty] (pos : SPos) (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (q : Place) : Act σ → Option Update
  | .write root path (.value x) _ => some {
      pos, valid := true, regions := true
      place := (referentBinding root).isNone && decide (placeUnder σ st v root path = some q)
      typed := (st.versionType root path).all fun ty => decide (st.tyOf (st.canon x) = some ty) }
  | .through ref path (.value x) _ =>
    let ty := (st.tyOf (st.canon ref)).bind σ.referent
    match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) with
    | [t] => some {
        pos, regions := (st.formal? t.root).isNone
        place := decide (throughPlace σ st v a.store ref t path = some q)
        valid := referenceValid st a v ref && resolvesB st v a ref &&
          match contentIn (evalAll σ v st) (st.canon ref), ty with
          | some h, some rty => referentThereB σ a.store rty h
          | _, _ => false
        typed := (ty.bind (pathTy σ · path)).all fun ty => decide (st.tyOf (st.canon x) = some ty) }
    | _ => some { pos, place := false, valid := false, typed := false, regions := false }
  | _ => none

/-- The updates of a run whose callee returned. `saved` changes the place the
machine saved. -/
def updates (text : String) (saved : Place → Place := id) : List Update :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := tracedOf (typeDeclsOf tree)
    let src := readSource tree
    let code : SourceCode := { source := src, params := DeclaredPlaces.params }
    let sym : SrcCode σ := Kernel.srcCode DeclaredPlaces.params (tracedParams tree) src
    let derives : State σ → Obligation → Bool := ObligationProblem.derives
    let F : FactsSpec σ := { src, sym, derives, hist := fun t => t, referent := referentBinding }
    let ks := RowActsInstances.Destructuring.carried code F
    let read := fun (k : FactsCarry) (g : Frame SourcePt) => arrivalRead σ F.hist F.referent (some k.records) [] g k.prev
    let valued := fun (k : FactsCarry) (g : Frame SourcePt) =>
      witnessValuation src (read k g) g.act g.point ((k.wits.lookup g.act).getD { last := g.point })
    ks.zipIdx.filterMap fun (k, i) => do
      let g ← atPoint k.prev
      let strand ← k.prev.strand? []
      let .ok _ _ (.call _ _ [q] _) :=
        execRow strand.reach (Code.rowAt code g.point g.act) k.prev.store [] | none
      let later := ks.drop (i + 1)
      let (_, rs, atEnd) ← BodyReturns.calleeEnd code g.act later
      let (next, f) ← later.findSome? fun k' => do
        let f ← atPoint k'.prev
        guard (f.act == g.act)
        return (k', f)
      let .continuation _ before info (act :: _) := SymCode.into sym
          ((List.range 6).foldl (fun q _ => match SymCode.into sym q with
            | .step r _ => if r.tag == "" then q else r
            | _ => q) (SPt.of f.point)) | none
      let st0 ← stateAt sym derives (SPt.of g.point)
      let a := read k g
      let (a1, v1) ← takeActsWith recorded (valued next f) st0 before a (valued k g)
      let st := st0.applyAll before
      let store ← ((callPlaces σ st info v1 a1.store).map (·.2)).foldlM (fun s p => s.put p (atEnd.store.get? p)) a1.store
      let a2 := { a1 with store, history := atEnd.trace }
      let v2 := placed ((renewed st v1 (valued next f)).supply [(info.result, some (.owned (packResults rs)))]) a2
      updateAt g.point.pos (callContinuation σ st info) a2 v2 (saved q) act

/-! ## The programs -/

/-- `set t = f(move t)`. -/
def binding : String := BodyReturns.moved

private def holderDecl := BodyReturns.tokenDecl ++ "nocopy struct Holder {\n  count: u64;\n  token: Token;\n}\n\n"

/-- `set r^.a = f(move r^.a)`, `r` being a reference of `main`. -/
def reference : String := program holderDecl ["  let made = Token(number: 1_u64, mark: 2_u64);",
  "  let p = Holder(count: 8_u64, token: move made);", "  let r = &p;",
  "  set r^.token = bump(old: move r^.token);", "  let n = p.count;"]

/-- The same in a function that is passed the reference. -/
def parameter : String := program (holderDecl ++
    "fn edit(r: &Holder) -> made: u64 writes(r.token) {\n  set r^.token = bump(old: move r^.token);\n" ++
    "  return 1_u64;\n}\n\n")
  ["  let made = Token(number: 1_u64, mark: 2_u64);", "  let p = Holder(count: 8_u64, token: move made);",
   "  let n = edit(r: &p);"]

/-- A row that saved the first field of the target's binding instead. -/
def beside (q : Place) : Place := { q with path := [0] }

#eval StartedArguments.expect "the runs"
  ([binding, reference, parameter].flatMap (problems "updated")) []
#eval StartedArguments.expect "an update of a binding" (updates binding)
  [{ pos := [2], place := true, valid := true, typed := true, regions := true }]
#eval StartedArguments.expect "an update through a reference" (updates reference)
  [{ pos := [3], place := true, valid := true, typed := true, regions := true }]
#eval StartedArguments.expect "an update through a parameter" (updates parameter)
  [{ pos := [0], place := true, valid := true, typed := true, regions := false }]

-- The machine's write is elsewhere: only the place is refused.
#eval StartedArguments.expect "a write beside the target"
  ([binding, reference, parameter].map fun t => (updates t beside).map fun u => (u.place, u.valid, u.typed))
  [[(false, true, true)], [(false, true, true)], [(false, true, true)]]

end ReturnedWrites
