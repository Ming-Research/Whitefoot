import Fixtures.StatementInstances
import Fixtures.DeclaredPlaces
import Whitefoot.RowActsStatements

/-!
# The history where a row releases an owner that stays in scope

A return releases the owners in scope before it ends the activation, and a
statement that moves a part releases what is left of the part's owner. The
row says so in its control, the strand consumes them after it, and the edge
consumes them by acts of its own. A reference to such an owner is still a root
of the state at the next point. So the trace the arrivals on the way read has
those consumptions (`Reader.Moment`, `owedConsumes`), and so do the records
`InRow` and `WritesTake.takes` are given for the later of these acts
(`RowReleases`).

The steps here are of real runs, in a setting that reads validity of the
trace. `main` calls `go`, whose return releases two owners:

    let c = 8_u64;
    let b = 7_u64;
    let r = &b;
    return 0_u64;

and `parted` moves a part out of an owner that `r` refers into. The releases of
`u64` bindings are the stand-in `releasing` gives; what they are of does not
bear on which references they end.
-/

namespace ReleasedOwners

open Kernel Fixture DeclaredPlaces

/-- The setting of a source's types with REF-2's validity over the trace. -/
abbrev tracedOf (d : TypeDecls) : StateSetting := (sourceStateSettingOf d).withOwnership

instance (d : TypeDecls) : DecidableEq (tracedOf d).Ty := inferInstanceAs (DecidableEq Whitefoot.Ty)

/-- What the setting's code of a tree is made from, in that setting. No
contract is formed here, so the contexts of the signatures are empty. -/
def tracedParams (tree : Tree) : SourceStateParams (tracedOf (typeDeclsOf tree)) :=
  let sp := declaredParams tree none
  { entry := fun f => (sp.entry f).map fun e =>
      { fn := e.fn, params := e.params, contract := e.contract, ranges := e.ranges, ctx := {} }
    declared := fun x => (sp.declared x).map fun f =>
      { params := f.params, contract := f.contract, resultTy := f.resultTy }
    litTy := sp.litTy
    exprTy := sp.exprTy
    refOf := sp.refOf
    stateOf := sp.stateOf
    headerInvariants := sp.headerInvariants
    localInvariant := sp.localInvariant
    rowReading := fun _ _ _ => none }

/-- The history after an act of these edges: the event the machine records for
it. The places written and consumed here are whole bindings. -/
def recorded {d : TypeDecls} (act : ActId) : Act (tracedOf d) → History → History
  | .write root _ kind _, t =>
    t.push ⟨[], .access { kind := match kind with | .consumed => .consume | _ => .write,
                          place := Place.binding act root }, [], false⟩
  | .declare _ root _ _, t => t.push ⟨[], .access { kind := .write, place := Place.binding act root }, [], false⟩
  | _, t => t

/-- What a step whose row releases owners that stay in scope comes to.

- `placed`: the strand owes the consumptions the edge's acts make, in their
  order.
- `moment`: the arrival the acts leave counts as valid the references that the
  moment's trace does.
- `withoutOwed`: it would do so of the trace without the releases.
- `partWay`: before each of these acts, whether `keepsValid` holds of the
  records with the releases made so far, and of the row's records alone. -/
structure Step where
  placed : Bool
  moment : Bool
  withoutOwed : Bool
  partWay : List (Bool × Bool)
  deriving BEq, Repr

/-- The steps of a run of `main` whose row releases an owner that stays in
scope. -/
def stepsOf (prm : RowParams) (text : String) : List (Option Step) :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := tracedOf (typeDeclsOf tree)
    let src := readSource tree
    let code : SourceCode := { source := src, params := prm }
    let sym : SrcCode σ := Kernel.srcCode prm (tracedParams tree) src
    let derives : State σ → Obligation → Bool := IntervalTheory.derives σ
    let F : FactsSpec σ := { src, sym, derives, hist := fun t => t, referent := referentBinding }
    let carried : List FactsCarry := match machines code with
      | [] => []
      | m :: rest => (rest.foldl (init := [factsStart F m]) fun ks m =>
          match ks with
          | k :: _ =>
            let arrivals := stepArrivals k.prev m
            factsFrom F k.records (withReturns code sym k arrivals) k.problems arrivals m :: ks
          | [] => []).reverse
    let ks := carried.filter fun k => (StatementInstances.atPoint k.prev).isSome
    let read := fun (k : FactsCarry) (f : Frame SourcePt) =>
      arrivalRead σ F.hist F.referent (some k.records) [] f k.prev
    let value := fun (k : FactsCarry) (f : Frame SourcePt) =>
      witnessValuation src (read k f) f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
    (ks.zip ks.tail).filterMap fun (k, k') => do
      let f ← StatementInstances.atPoint k.prev
      let f' ← StatementInstances.atPoint k'.prev
      let strand ← k.prev.strand? []
      let .ok store events (.scopeExit gone rel _) :=
        execRow strand.reach (Code.rowAt code f.point f.act) k.prev.store [] | none
      let owed := owedConsumes strand.reach gone rel
      guard (!owed.isEmpty && f.act == f'.act)
      return do
        let .step from_ acts := SymCode.into sym (SPt.of f'.point) | none
        guard (from_ == SPt.of f.point)
        let st ← stateAt sym derives from_
        let to_ ← stateAt sym derives (SPt.of f'.point)
        let traceWith := fun (es : List RowEvent) => (k.prev.afterRow [] store (events ++ es)).trace
        let taken := fun (acts : List (Act σ)) =>
          StatementInstances.takeActsWith (recorded f.act) (value k' f') st acts (read k f) (value k f)
        let (b, _) ← taken acts
        let releases : List (String × Nat) := acts.zipIdx.filterMap fun (act, i) =>
          match act with
          | .write root _ .consumed _ => some (root, i)
          | _ => none
        let partWay ← releases.zipIdx.mapM fun ((_, i), n) => do
          let (x, _) ← taken (acts.take i)
          let keeps := fun (es : List RowEvent) => keepsValid (st.applyAll (acts.take i)) f.act (traceWith es) x
          return (keeps (owed.take n), keeps [])
        return {
          placed := (RowEvent.accesses owed).map (·.place) == releases.map fun (root, _) => Place.binding f.act root
          moment := Reader.validAt to_ f.act (traceWith owed) gone b
          withoutOwed := Reader.validAt to_ f.act (traceWith []) gone b
          partWay }

def released : String := program ("fn go() -> made: u64 pure {\n  let c = 8_u64;\n  let b = 7_u64;\n" ++
  "  let r = &b;\n  return 0_u64;\n}\n\n") ["  let x = go();"]

def parted : String := program purseDecl ["  let s = make_purse(first: 6_u64);", "  let r = &s.count;",
  "  let Token(number: n, mark: m) = move s.token;", "  let x = n;"]

-- Both owners are released, `b` first. Before the act for `c`, the arrival has
-- ended `r`, and the row's records alone have not.
#guard stepsOf (releasing ["b", "c"]) released ==
  [some { placed := true, moment := true, withoutOwed := false, partWay := [(true, true), (true, false)] }]
-- The row that takes `s.token` out leaves the release of the rest of `s`.
def sFirst : String := program purseDecl ["  let s = make_purse(first: 6_u64);", "  let r = &s;",
  "  let Token(number: n, mark: m) = move s.token;", "  let x = n;"]
def apart : String := program purseDecl ["  let c = 1_u64;", "  let s = make_purse(first: 6_u64);", "  let r = &c;",
  "  let Token(number: n, mark: m) = move s.token;", "  let x = n;"]
def diagOf (prm : RowParams) (text : String) : List String :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := tracedOf (typeDeclsOf tree)
    let src := readSource tree
    let code : SourceCode := { source := src, params := prm }
    let sym : SrcCode σ := Kernel.srcCode prm (tracedParams tree) src
    let derives : State σ → Obligation → Bool := IntervalTheory.derives σ
    let F : FactsSpec σ := { src, sym, derives, hist := fun t => t, referent := referentBinding }
    let carried : List FactsCarry := match machines code with
      | [] => []
      | m :: rest => (rest.foldl (init := [factsStart F m]) fun ks m =>
          match ks with
          | k :: _ =>
            let arrivals := stepArrivals k.prev m
            factsFrom F k.records (withReturns code sym k arrivals) k.problems arrivals m :: ks
          | [] => []).reverse
    let ks := carried.filter fun k => (StatementInstances.atPoint k.prev).isSome
    let read := fun (k : FactsCarry) (f : Frame SourcePt) =>
      arrivalRead σ F.hist F.referent (some k.records) [] f k.prev
    let value := fun (k : FactsCarry) (f : Frame SourcePt) =>
      witnessValuation src (read k f) f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
    (ks.zip ks.tail).filterMap fun (k, k') => do
      let f ← StatementInstances.atPoint k.prev
      let f' ← StatementInstances.atPoint k'.prev
      let strand ← k.prev.strand? []
      let .ok store events (.scopeExit gone rel _) :=
        execRow strand.reach (Code.rowAt code f.point f.act) k.prev.store [] | none
      let owed := owedConsumes strand.reach gone rel
      guard (!owed.isEmpty && f.act == f'.act)
      return Id.run do
        let head := s!"{f.point.pos} {f.point.phase} -> {f'.point.pos} {f'.point.phase} accesses {(RowEvent.accesses (events ++ owed)).length} owed {owed.length}"
        let .step from_ acts := SymCode.into sym (SPt.of f'.point) | return head ++ " no into"
        let some st := stateAt sym derives from_ | return head ++ " no state"
        let some to_ := stateAt sym derives (SPt.of f'.point) | return head ++ " no state to"
        let traceWith := fun (es : List RowEvent) => (k.prev.afterRow [] store (events ++ es)).trace
        let taken := fun (acts : List (Act σ)) =>
          StatementInstances.takeActsWith (recorded f.act) (value k' f') st acts (read k f) (value k f)
        let kinds := acts.map fun act => match act with
          | .write root _ .consumed _ => s!"consume {root}"
          | .write root _ _ _ => s!"write {root}"
          | .declare x root _ _ => s!"declare {x} {root}"
          | _ => "other"
        let upto := (List.range (acts.length + 1)).map fun i => (taken (acts.take i)).isSome
        let from' := toString (from_ == SPt.of f.point)
        let some (b, _) := taken acts | return s!"{head} from {from'} {kinds} taken {upto}"
        let vals := [traceWith owed, traceWith []].map fun t => Reader.validAt to_ f.act t gone b
        return s!"{head} from {from'} {kinds} taken {upto} vals {vals}"

run_cmd do
  let texts := [parted, sFirst, apart].map fun t => (stepsOf DeclaredPlaces.params t |> repr |> toString) ++ "\n" ++ "\n".intercalate (diagOf DeclaredPlaces.params t)
  let pts := (treeOf parted).toList.map fun t => ((machines { source := readSource t, params := DeclaredPlaces.params }).map
    fun m => (readyOf m).map fun (_, f) => (f.point.fn, f.point.pos, f.point.phase))
  let msg : String := "\n----\n".intercalate (texts ++ [toString (DeclaredPlaces.problems "parted" parted), toString pts])
  Lean.logError (Lean.MessageData.ofFormat (Std.Format.text msg))

end ReleasedOwners
