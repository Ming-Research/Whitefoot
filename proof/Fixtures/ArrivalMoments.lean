import Fixtures.StatementInstances
import Fixtures.DeclaredPlaces
import Whitefoot.DescribeStatements.StartedCalls
import Whitefoot.RowActsStatements.Forms

/-!
# The references and the store at the arrivals on the way to a machine's

A setting that reads validity of the trace (REF-2) is run over the steps of
real runs. For each step of an activation, from one of its points to the next,
the edge's acts are taken from the machine's arrival, each act that changes the
store or ends a scope adding the event it stands for. At every point on the
way, invariant statements and a loop's header among them, the arrival must
count the same references valid as the trace of the step's moment does
(`Reader.Moment`, `Reader.validAt`). Traces that leave out part of the moment
are compared too, so that each part is seen to matter.

The programs have ordinary steps, a call that writes through a reference it is
given, a loop entered, gone round and left, a row that ends two blocks with an
invariant statement between the ends, a propagation that fails and one that does
not, and rows that release an owner the next state still has. A return's row
ends its scopes and leaves the releases of their owners, while the state at the
point that gives its value back has them all; and a statement that moves a part
releases what is left of the part's owner. The strand consumes these after the
row (`owedConsumes`) and the edge by acts of its own, so the records `InRow`
and `WritesTake.takes` are given for the later of these acts have them too
(`RowReleases`). The releases of `u64` bindings are the stand-in `releasing`
gives; what they are of does not bear on which references they end.

The store at each arrival on the way is compared with the moment's too
(`Reader.holdsAt`), and so is the store before the roots leave that an edge's
end takes away. The references alone do not tell an arrival whose outer binding
is emptied, or one of an earlier round of a loop, from the step's. Four more
runs serve this: an outer owner whose release is still owed at an invariant
statement between two block ends, a call that ends a block before one, a
conditional's arm with one alone, and a loop gone round. Neither tells an
arrival that has a binding elsewhere, where the edge binds it and leaves it on
one way: what tells it is where the binding is placed
(`Reader.bindingsPlaced`), which a fifth run shows.

Three last runs take parts of owners, in a row that goes on to use what it took:
a call given parts of two owners, a returned list, and an in-place update.
-/

namespace ArrivalMoments

open Kernel Fixture DeclaredPlaces StatementInstances

/-- The setting of a source's types with REF-2's validity over the trace. -/
abbrev tracedOf (d : TypeDecls) : StateSetting := (sourceStateSettingOf d).withOwnership

instance (d : TypeDecls) : DecidableEq (tracedOf d).Ty := inferInstanceAs (DecidableEq Whitefoot.Ty)

/-- What the setting's code of a tree is made from, in that setting. No
contract is formed here, so a signature's context has its parameters alone. -/
def tracedParams (tree : Tree) : SourceStateParams (tracedOf (typeDeclsOf tree)) :=
  let sp := declaredParams tree none
  { entry := fun f => (sp.entry f).map fun e =>
      { fn := e.fn, params := e.params, contract := e.contract, ranges := e.ranges, ctx := { params := e.ctx.params } }
    declared := fun x => (sp.declared x).map fun f =>
      { params := f.params, contract := f.contract, ctx := { params := f.ctx.params }, resultTy := f.resultTy }
    litTy := sp.litTy
    exprTy := sp.exprTy
    refOf := sp.refOf
    stateOf := sp.stateOf
    headerInvariants := sp.headerInvariants
    localInvariant := sp.localInvariant
    separation := sp.separation
    rowReading := fun _ _ _ => none }

/-- The history after an act: the events the machine records for the write, the
consumption or the scope's end it stands for. -/
def recordedWith {σ : StateSetting} (step : σ.History → Event → σ.History) : HistoryOf σ := fun act place content t =>
  let push := fun (t : σ.History) (kinds : List EvKind) => kinds.foldl (fun t e => step t ⟨[], e, [], false⟩) t
  match act, place, content with
  | .leave _, some p, _ => push t [.scopeEnd [p.root]]
  | .write _ _ .consumed _, some p, _ => push t [.access { kind := .consume, place := p }]
  | _, some p, some h => push t (EvKind.ofWrite { kind := .write, place := p } p h)
  | _, some p, none => push t [.access { kind := .write, place := p }]
  | _, none, _ => t

def recorded {d : TypeDecls} : HistoryOf (tracedOf d) :=
  recordedWith (σ := tracedOf d) (fun t e => t.push e)

section Walk

/-- The arrivals passed on a way, the last first. -/
abbrev Passing (σ : StateSetting) := List (SPt × ArrivalAt σ)

/-- The arrival after a point's acts, with its valuation, those passed before
it and the state there, or why the acts are not taken. -/
abbrev Along (σ : StateSetting) := Except String (ArrivalAt σ × SValuation × Passing σ × State σ)

variable {σ : StateSetting} [DecidableEq σ.Ty]

/-- The arrivals on the edge from the point `p` to a point, found from the
latter backwards: the last one with its valuation, and all of them, the last
first. Only invariant statements, headers and the points after calls are
passed. `ended` is the store and the history a call on the edge ends with,
`later` the valuation of the machine's arrival after the edge and `took` the
choices it has at joins. `change` changes the acts of each part of the way. -/
def walk (change : List (Act σ) → List (Act σ)) (history : HistoryOf σ) (c : SrcCode σ) (derives : State σ → Obligation → Bool)
    (ended : Store × σ.History) (later : SValuation) (took : String → Option Nat) (p : SPt)
    (a0 : ArrivalAt σ) (v0 : SValuation) :
    Nat → SPt → Except String (ArrivalAt σ × SValuation × Passing σ)
  | 0, _ => .error "the edge has too many points"
  | n + 1, q =>
    let along : SPt → List (Act σ) → Along σ := fun r acts =>
      (if r == p then .ok (a0, v0, []) else if r.tag.isEmpty then .error s!"another point, {r.pos} {r.phase}"
        else walk change history c derives ended later took p a0 v0 n r).bind fun (a, v, seen) =>
      match stateAt c derives r with
      | none => .error s!"no state at {r.pos} {r.phase} {r.tag}"
      | some st =>
        let acts := change acts
        match takeActsWith history later st acts a v with
        | some (b, w) => .ok (b, w, seen, st.applyAll acts)
        | none =>
          let first := (List.range acts.length).find? fun i =>
            (takeActsWith history later st (acts.take (i + 1)) a v).isNone
          .error s!"act {first} of {acts.length} from {r.pos} {r.phase} {r.tag} is not taken"
    let oneOf : List (SPt × List (Act σ)) → Along σ := fun inputs =>
      let tried : List (Along σ) := inputs.map fun (r, acts) => along r acts
      match tried.findSome? (·.toOption) with
      | some x => .ok x
      | none => .error ("; ".intercalate (tried.map fun | .error e => e | .ok _ => ""))
    match SymCode.into c q with
    | .step r acts => (along r acts).map fun (b, w, seen, _) => (b, placed w b, (q, b) :: seen)
    | .invariant r acts _ _ => (along r acts).map fun (b, w, seen, _) => (b, placed w b, (q, b) :: seen)
    | .join j _ inputs => (oneOf inputs).map fun (b, w, seen, _) =>
        let b := { b with took := fun x => if x == j then took j else b.took x }
        (b, placed w b, (q, b) :: seen)
    | .header e eacts _ => (oneOf (SymCode.nextInputs c q ++ [(e, eacts)])).bind fun (b, w, seen, _) =>
        match stateAt c derives e with
        | none => .error "no state where the loop is entered"
        | some entering => .ok (b, placed (renewed (entering.applyAll eacts) w later) b, (q, b) :: seen)
    | .continuation r before info after => (along r before).bind fun (b, w, seen, st) =>
        let a2 : ArrivalAt σ := { b with store := ended.1, history := ended.2 }
        match takeActsWith history later (callContinuation σ st info) (change after) a2 (placed (renewed st w later) a2) with
        | some (z, u) => .ok (z, placed u z, (q, z) :: seen)
        | none => .error "an act after the call is not taken"
    | .entry _ => .error "the activation's entry"

end Walk

/-- An arrival on the way: the point's tag, empty at a machine's point, and
whether it counts the same references valid as

- `moment`: the trace of the moment does with the ends so far;
- `before`: the trace before the row;
- `row`: the trace with the row's own events alone, without a callee's and
  without the releases the row leaves;
- `noEnds`: the moment's trace without the scopes left;
- `allEnds`: that trace with every scope the row leaves ended.

And whether its store holds, at each ordinary root the state there has, what
these do:

- `held`: the store of the moment;
- `released`: the row's store with every place it left a release of emptied,
  also those whose roots the state still has and no act consumes.

`emptied` has, for each ordinary root that holds something at a point no
machine stands at, whether the arrival with that root's place emptied is told
from the moment by its references and by its store.

`placed` is whether each binding is where the machine has it, and `moved` has,
for each binding that holds something at such a point, whether the arrival that
has its value at another place still agrees with the moment by its references
and its store, and whether it does by where its bindings are. -/
structure Seen where
  tag : String
  held : Bool
  referred : Nat
  released : Bool
  emptied : List (Bool × Bool)
  placed : Bool
  moved : List (Bool × Bool)
  moment : Bool
  before : Bool
  row : Bool
  noEnds : Bool
  allEnds : Bool

/-- What a step whose row releases owners the next state still has comes to.

- `placed`: the strand owes the consumptions the edge's acts make, in their
  order.
- `partWay`: before each of these acts, whether `keepsValid` holds of the
  records with the releases made so far, and of the row's records alone. -/
structure Releases where
  placed : Bool
  partWay : List (Bool × Bool)
  deriving BEq, Repr

/-- The same way taken from the first arrival of the activation at the step's
first point, where the step is a later one from there.

- `references`: every arrival counts the references valid that the moment does.
- `settles`: the last settles into the machine's.
- `held`: every arrival's store is the moment's at the roots there.
- `begins`: it starts where the step did (`Reader.Begins`): at the reading of
  the machine that ran the row. -/
structure Earlier where
  references : Bool
  settles : Bool
  held : Bool
  begins : Bool
  deriving BEq, Repr

/-- A step of an activation, from one of its points to the next, with the
arrivals on the way, the last first. `leaving` has the arrivals `LeavesIn`
speaks of, which are on no point: that after the edge's acts up to the roots
that leave scope at its end, and that after each root. Of each it says whether
the arrival counts the same references valid as the moment's trace does with
the ends so far, and as it does without the ends. `made` says whether the store
there, before any of these roots leaves, is the moment's. `completing` has as
much of those after the edge's last act of another kind and before the
completion of an atomic statement, the leaving of a root placed at an object's
state, which `EdgeTaken` has among the acts before. `early` says whether a root
leaves on the edge before its last act of another kind. `apart` says whether
each root that leaves by the acts `EdgeTaken` has before, the completed
statement's state among them, is none in scope before a statement of the
function (`rootsBefore`), and whether that holds of every root the edge leaves.
`remain` has, for each binding the row ended that the state after the edge's
acts still has, whether the state at the next point has it. -/
structure Step where
  text : String
  seen : List Seen
  releases : Option Releases
  leaving : List (Bool × Bool)
  made : Bool
  completing : List (Bool × Bool)
  early : Bool
  apart : Bool × Bool
  remain : List Bool
  earlier : Option Earlier

/-- Whether two arrivals have the same places and hold the same at each root of
a state. -/
def sameAt {σ : StateSetting} (st : State σ) (a b : ArrivalAt σ) : Bool :=
  st.roots.all fun r => a.place r.1 == b.place r.1 &&
    (a.place r.1).all fun p => sameHeld (a.store.get? p) (b.store.get? p)

/-- Whether the one strand runs in an activation. -/
def runsIn (m : Machine SourcePt) (act : ActId) : Bool :=
  match m.strand? [] with
  | some { mode := .run, frames := g :: _, .. } => g.act == act
  | _ => false

/-- The steps of the activations of a run of `main` up to its machine `most`,
each checked, or why one cannot be. `change` changes the acts of each edge. -/
def stepsOf (prm : RowParams) (text : String) (most : Nat := 900)
    (change : ∀ {σ : StateSetting}, List (Act σ) → List (Act σ) := id) : List (Except String Step) :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := tracedOf (typeDeclsOf tree)
    let src := readSource tree
    let code : SourceCode := { source := src, params := prm }
    let sym : SrcCode σ := Kernel.srcCode prm (tracedParams tree) src
    let derives : State σ → Obligation → Bool := ObligationProblem.derives
    let F : FactsSpec σ := { src, sym, derives, hist := fun t => t, referent := referentBinding }
    let ks : List FactsCarry := match (machines code).take most with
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
    let rowAt := fun (k : FactsCarry) (f : Frame SourcePt) => (k.prev.strand? []).bind fun strand =>
      match execRow strand.reach (Code.rowAt code f.point f.act) k.prev.store [] with
      | .ok store events c => some (strand.reach, store, events, c)
      | _ => none
    ks.zipIdx.filterMap fun (k', j) => do
      let f' ← atPoint k'.prev
      let earlier := (ks.take j).zipIdx.reverse
      let (k, i, f) ← earlier.findSome? fun (k, i) =>
        (atPoint k.prev).bind fun f => if f.act == f'.act then some (k, i, f) else none
      let head := s!"{f.point.fn} {f.point.pos} {f.point.phase} to {f'.point.pos} {f'.point.phase}"
      return (do
        let some (reach, store, events, c) := rowAt k f | .error "the row does not complete"
        let after := fun (es : List RowEvent) => k.prev.afterRow [] store es
        let some resumed := (ks.drop (i + 1)).find? fun (k : FactsCarry) => runsIn k.prev f.act
          | .error "the activation does not go on"
        let ended : Option (Machine SourcePt) := match c with
          | .call _ _ _ _ => earlier.findSome? fun ((k : FactsCarry), _) => (atPoint k.prev).bind fun g =>
              (rowAt k g).map fun (_, store, events, _) => k.prev.afterRow [] store events
          | _ => some (after events)
        let some atEnd := ended | .error "the callee's last row does not complete"
        let some next := ks[i + 1]? | .error "the row is the run's last"
        let (owed, trace, ends, stood, bare) : List RowEvent × History × List Root × Store × Store := match c with
          | .scopeExit names rel _ =>
            let gone := names.map (Root.binding f.act)
            let left := (stateAt sym derives (SPt.of f'.point)).elim gone (endedIn · f'.act gone)
            let owed := owedConsumes reach left rel
            (owed, (after (events ++ owed)).trace, gone, store.emptied ((RowEvent.accesses owed).map (·.place)),
              store.emptied (rel.map (·.1)))
          | .join _ => ([], next.prev.trace, [], next.prev.store, next.prev.store)
          | _ => ([], resumed.prev.trace, [], resumed.prev.store, resumed.prev.store)
        let wayFrom := fun (k : FactsCarry) (f : Frame SourcePt) =>
          walk change recorded sym derives (atEnd.store, atEnd.trace) (value k' f') (read k' f').took
            (SPt.of f.point) (read k f) (value k f) 8 (SPt.of f'.point)
        let earlier : Option Earlier ← match (ks.take i).findSome? fun (k0 : FactsCarry) =>
            (atPoint k0.prev).bind fun f0 => if f0.act == f.act && f0.point == f.point then some (k0, f0) else none with
          | none => .ok none
          | some (k0, f0) => match wayFrom k0 f0 with
            -- That arrival takes another branch.
            | .error _ => .ok none
            | .ok (last, v, seen) => do
              let some st := stateAt sym derives (SPt.of f'.point) | .error "no state at the step's end"
              let some st0 := stateAt sym derives (SPt.of f.point) | .error "no state at the step's start"
              let states ← seen.mapM fun (q, b) => match stateAt sym derives q with
                | none => Except.error s!"no state at {q.tag}"
                | some st => .ok (st, b)
              .ok (some {
                references := states.all fun (st, b) => Reader.validAt st f.act trace ends b
                settles := sameAt st last (read k' f') && untouchedB σ st v last (read k' f')
                held := states.all fun (st, b) => Reader.holdsAt st stood b
                begins := sameAt st0 (read k0 f0) (read k f) })
        let (_, _, seen) ← wayFrom k f
        let seen : List Seen ← seen.mapM fun (q, b) => match stateAt sym derives q with
          | none => Except.error s!"no state at {q.tag}"
          | some st =>
            let valid := fun (t : History) (ends : List Root) => Reader.validAt st f.act t ends b
            let emptied : List (Bool × Bool) := if q.tag.isEmpty then [] else st.roots.filterMap fun (r, _) => do
              if (st.formal? r).isSome then none
              let p ← b.place r
              let _ ← b.store.get? p
              let b' := { b with store := b.store.emptied [p] }
              return (Reader.validAt st f.act trace ends b', Reader.holdsAt st stood b')
            let moved : List (Bool × Bool) := if q.tag.isEmpty then [] else st.roots.filterMap fun (r, _) => do
              if (referentBinding r).isSome then none
              let p ← b.place r
              let h ← b.store.get? p
              let away := Place.binding f.act (r ++ " elsewhere")
              let store ← b.store.put away (some h)
              let b' := { b with place := fun x => if x == r then some away else b.place x, store }
              return (Reader.validAt st f.act trace ends b' && Reader.holdsAt st stood b',
                Reader.bindingsPlaced st f.act b')
            let tag := match SymCode.into sym q with
              | .join .. => if q.tag.isEmpty then "" else "join before invariant"
              | _ => q.tag
            .ok { tag, held := Reader.holdsAt st stood b
                  placed := Reader.bindingsPlaced st f.act b, moved
                  referred := (st.roots.filter fun (r, _) => (b.place r).any fun p =>
                    refValid b.history p.root && (b.store.get? p).any fun h => !(heldPlaces h).isEmpty).length
                  released := Reader.holdsAt st bare b, emptied,
                  moment := valid trace ends, before := valid k.prev.trace ends,
                  row := valid (after events).trace ends, noEnds := valid trace [],
                  allEnds := valid (trace.push ⟨[], .scopeEnd ends, [], false⟩) [] }
        let releases : Option Releases ← if owed.isEmpty then .ok none else do
          let .step from_ acts := SymCode.into sym (SPt.of f'.point) | .error "the releases are not on one step"
          let some st := stateAt sym derives from_ | .error "no state before the releases"
          let acts := change acts
          let consumed : List (String × Nat) := acts.zipIdx.filterMap fun ((act : Act σ), i) =>
            match act with
            | .write root _ .consumed _ => some (root, i)
            | _ => none
          let some partWay := consumed.zipIdx.mapM fun ((_, i), n) => do
              let (x, _) ← takeActsWith recorded (value k' f') st (acts.take i) (read k f) (value k f)
              let keeps := fun (es : List RowEvent) =>
                keepsValid (st.applyAll (acts.take i)) f.act (after (events ++ es)).trace x
              return (keeps (owed.take n), keeps [])
            | .error "an act before a release is not taken"
          let owedPlaces : List Place := (RowEvent.accesses owed).map (·.place)
          let placed := owedPlaces == consumed.map fun (root, _) => Place.binding f.act root
          .ok (some { placed, partWay })
        let left : List (Bool × Bool) × Bool × List (Bool × Bool) × Bool × (Bool × Bool) × List Bool ←
            match (src.fn? f.point.fn).bind fun fn =>
            (symEdgesOf prm (tracedParams tree) src fn f.point).find? fun (e : SymEdge σ) =>
              e.dst == f'.point && e.call.isNone && e.exit.isNone with
          | none => .ok ([], true, [], false, (true, true), [])
          | some e => do
            let some st := stateAt sym derives (SPt.of f.point) | .error "no state before the edge"
            let e := { e with acts := change e.acts }
            let isLeave := fun (act : Act σ) => match act with
              | .leave _ => true
              | _ => false
            let made := e.acts.length - (e.acts.reverse.takeWhile isLeave).length
            let some (b, _) := takeActsWith recorded (value k' f') st (e.acts.take made) (read k f) (value k f)
              | .error "an act of the edge is not taken"
            -- As `EdgeTaken` splits the edge: every binding that leaves at its
            -- end, after the last completion of an atomic statement.
            let last := (e.acts.drop made).reverse.findIdx? fun (act : Act σ) => match act with
              | .leave root => match b.place root with
                | some { root := .state _, path := [] } => true
                | _ => false
              | _ => false
            let completions := last.elim 0 (e.acts.length - made - ·)
            let arrivals ← (List.range (e.acts.length + 1 - made)).mapM fun i =>
              let acts := e.acts.take (made + i)
              match takeActsWith recorded (value k' f') st acts (read k f) (value k f) with
              | some (b, _) =>
                let there := st.applyAll acts
                let valid := fun (ends : List Root) => Reader.validAt there f.act trace ends b
                Except.ok ((valid ends, valid []), Reader.holdsAt there stood b)
              | none => .error "an act of the edge is not taken"
            let remain := ends.filterMap fun x =>
              ((st.applyAll e.acts).roots.find? fun r => x == .binding f.act r.1).map fun r =>
                (stateAt sym derives (SPt.of f'.point)).any fun next => (next.rootVer r.1).isSome
            let ends := arrivals.drop completions
            let scopes := ((src.fn? f.point.fn).toList.flatMap fun fn =>
              (positionsIn 20 fn.body []).flatMap (rootsBefore fn)).eraseDups
            let outside := fun (acts : List (Act σ)) => acts.all fun
              | .leave root => !scopes.contains root
              | _ => true
            .ok (ends.map (·.1), (ends.head?.map (·.2)).getD false, (arrivals.take completions).map (·.1),
              (e.acts.take made).any isLeave,
              (outside (e.acts.take (made + completions)), outside e.acts), remain)
        return ({ text := head, seen, releases, leaving := left.1, made := left.2.1, completing := left.2.2.1,
                  early := left.2.2.2.1, apart := left.2.2.2.2.1,
                  remain := left.2.2.2.2.2, earlier } : Step) : Except String Step).mapError
          fun e => s!"{head}: {e}"

/-- The arrivals of a run for which a comparison fails, and the steps that
cannot be checked. -/
def failing (comparison : Seen → Bool) (steps : List (Except String Step)) : List String :=
  steps.flatMap fun
    | .error e => [e]
    | .ok s => (s.seen.filter fun x => !comparison x).map fun x =>
        s.text ++ (if x.tag.isEmpty then "" else s!", {x.tag}")

def releasesOf (steps : List (Except String Step)) : List Releases :=
  steps.filterMap fun
    | .ok s => s.releases
    | .error _ => none

/-! ## The programs -/

/-- A row that ends a reference by a write of its own, and a call whose callee
ends one by a write through the reference it is given. -/
def stepped : String := program (pairDecl ++ "fn reset(slot: &Pair) -> made: u64 writes(slot) {\n" ++
    "  set slot^ = Pair(left: 5_u64, right: 6_u64);\n  return 4_u64;\n}\n\n")
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let r = &s.left;", "  set s = Pair(left: 3_u64, right: 4_u64);",
   "  set r = &s.right;", "  let x = reset(slot: &s);", "  let y = x;"]

/-- A loop whose body puts a reference to a binding of its own into `p`. -/
def looped : String := program "" ["  let k = 1_u64;", "  let p = &k;", "  let q = &k;", "  for (i in 0_u64..2_u64) {",
  "    let t = i;", "    set p = &t;", "  }", "  let e = k;"]

/-- The row that writes `p` ends two blocks. The invariant statement between
the ends stands in the outer one, which binds `o`. -/
def between : String := program "" ["  let a = 1_u64;", "  let p = &a;", "  let q = &a;", "  if a == 1_u64 {",
  "    let o = 2_u64;", "    set q = &o;", "    if a == 1_u64 {", "      let t = 3_u64;", "      set p = &t;", "    }",
  "    invariant bounded: o <= 2_u64;", "  }", "  let e = a;"]

/-- A return that releases two owners, the later one referred to. `q` refers to
a binding that needs no release. -/
def released : String := program ("fn go() -> made: u64 pure {\n  let c = 8_u64;\n  let b = 7_u64;\n" ++
  "  let r = &b;\n  let k = 1_u64;\n  let q = &k;\n  return 0_u64;\n}\n\n") ["  let x = go();"]

/-- A move out of an owner that `r` refers into. -/
def parted : String := program purseDecl ["  let s = make_purse(first: 6_u64);", "  let r = &s.count;",
  "  let Token(number: n, mark: m) = move s.token;", "  let x = n;"]

/-- `go` propagates the outcome it is given. A failure ends the root that holds
the outcome, constructs what `go` returns, and releases two owners, the later
one referred to; a success goes on to the return, which releases them. `q` refers
to a binding that needs no release. -/
def propagated : String := program (sumDecl ++ "fn checked(n: u64) -> made: Sum pure {\n  if n == 0_u64 {\n" ++
  "    let o = Overflow();\n    return Err(error: o);\n  }\n  return Ok(value: n);\n}\n\n" ++
  "fn go(n: u64) -> made: Sum pure {\n  let c = 8_u64;\n  let b = 7_u64;\n  let r = &b;\n  let k = 1_u64;\n" ++
  "  let q = &k;\n  let given = checked(n: n);\n  let x = propagate given;\n  return Ok(value: x);\n}\n\n")
  ["  let failed = go(n: 0_u64);", "  let passed = go(n: 4_u64);"]

/-- A call that ends a block, with an invariant statement after the block's end
that reads what the call wrote through its reference and a binding of the block
around. -/
def called : String := program ("fn bump(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 5_u64;\n" ++
    "  return 4_u64;\n}\n\n")
  ["  let a = 1_u64;", "  let k = 2_u64;", "  let r = &k;", "  if a == 1_u64 {", "    let o = 3_u64;",
   "    if a == 1_u64 {", "      let u = bump(slot: &k);", "    }", "    invariant bounded: k <= 5_u64 + o;", "  }",
   "  let e = a;"]

/-- A conditional whose arm holds an invariant statement and nothing else: the
row at the arm's own point (`leavePhase`) passes it and ends no scope. -/
def armed : String := program "" ["  let a = 1_u64;", "  let q = &a;", "  if a == 1_u64 {",
  "    invariant bounded: a <= 2_u64;", "  }", "  let e = a;"]

/-- A loop that is gone round without end. Its first round leaves `n` as every
later one does, and only `o`, which leaves scope with the body, differs. The
inner block ends before the invariant statement and the body after it. -/
def rounds : String := program "" ["  let n = 0_u64;", "  loop {", "    let o = n;", "    set n = 1_u64;",
  "    if n == 1_u64 {", "      let t = 3_u64;", "    }", "    invariant bounded: o <= 1_u64;", "  }"]

/-- A block whose last binding the invariant statement at its end reads: one
edge binds `z`, passes the statement and leaves `z`. -/
def dropped : String := program "" ["  let a = 1_u64;", "  if a == 1_u64 {", "    let z = 5_u64;",
  "    invariant bounded: z <= 5_u64;", "  }", "  let e = a;"]

/-- A `match` on a call's result, whose value a root of its own holds while the
arm's payloads are read, and one on a reference, whose arm binds references to
the payloads. -/
def dispatched : String := program folderDecl ["  let k = 0_u64;", "  let r = &k;",
  "  match make_ticket(first: 6_u64) {", "    Blank() => {", "      set k = 1_u64;", "    }",
  "    Issued(serial: n, seat: w) => {", "      let x = n;", "    }",
  "  }", "  let o = make_ticket(first: 7_u64);", "  match &o {", "    Blank() => {", "      set k = 1_u64;", "    }",
  "    Issued(serial: n, seat: w) => {", "      let x = n^;", "    }", "  }", "  let e = r^;"]

/-- A return, and a propagation that fails, of a part of an owner that `r`
refers into. The second row of each has the ending of the part's owner behind
it, and releases `b`, which `q` refers to. -/
def partReturned : String := program (purseDecl ++ "fn go(n: u64) -> made: Token pure {\n  let b = 7_u64;\n" ++
    "  let q = &b;\n  let s = make_purse(first: n);\n  let r = &s.count;\n  return move s.token;\n}\n\n")
  ["  let t = go(n: 6_u64);", "  let Token(number: n, mark: m) = move t;"]

def partPropagated : String := program (sumDecl ++ "nocopy struct Kept {\n  count: u64;\n  sum: Sum;\n}\n\n" ++
    "fn keep(n: u64) -> made: Kept pure {\n  let o = Overflow();\n  let e = Err(error: o);\n" ++
    "  return Kept(count: n, sum: e);\n}\n\n" ++
    "fn go(n: u64) -> made: Sum pure {\n  let b = 7_u64;\n  let q = &b;\n  let s = keep(n: n);\n  let r = &s.count;\n" ++
    "  let x = propagate move s.sum;\n  return Ok(value: x);\n}\n\n")
  ["  let t = go(n: 6_u64);"]

/-- A call given a part of each of two owners, of which the second holds an
array with a slot that has no value (`sparing`). `r` refers into the first
part taken, `a` and `d` to the remaining fields, and `q` to a binding that stays. -/
def twoParted : String := program (purseDecl ++ stockDecl ++
    "fn joined(old: Token, other: Shelf) -> made: u64 pure {\n  return old.number;\n}\n\n")
  ["  let s = make_purse(first: 6_u64);", "  let b = make_stock(first: 2_u64);", "  let k = 1_u64;", "  let r = &s.token.number;",
   "  let d = &b.count;", "  let q = &k;", "  let a = &s.count;",
   "  let t = joined(old: move s.token, other: move b.shelf);", "  let e = q^;"]

/-- An in-place update that is given another part of the target's owner. `r`
refers to that part, and `n` into the target, which the update writes. -/
def updated : String := program (purseDecl ++ "fn raise(old: Token, by: u64) -> made: Token pure {\n" ++
    "  let n = old.number +wrap by;\n  let next = Token(number: n, mark: 6_u64);\n  return move next;\n}\n\n")
  ["  let s = make_purse(first: 6_u64);", "  let r = &s.count;", "  let n = &s.token.number;",
   "  set s.token = raise(old: move s.token, by: s.count);", "  let e = r^;"]

def steppedSteps := stepsOf DeclaredPlaces.params stepped
def loopedSteps := stepsOf DeclaredPlaces.params looped
def betweenSteps := stepsOf DeclaredPlaces.params between
def releasedSteps := stepsOf (releasing ["b", "c"]) released
def partedSteps := stepsOf DeclaredPlaces.params parted
def propagatedSteps := stepsOf (releasing ["b", "c"]) propagated

/-- `between`, where the outer block's `o` is an owner that is released. -/
def keptSteps := stepsOf (releasing ["o"]) between
def calledSteps := stepsOf DeclaredPlaces.params called
def armedSteps := stepsOf DeclaredPlaces.params armed
/-- Its first two rounds, and a part of the third. -/
def roundsSteps := stepsOf DeclaredPlaces.params rounds 14
def droppedSteps := stepsOf DeclaredPlaces.params dropped
def dispatchedSteps := stepsOf DeclaredPlaces.params dispatched

def partReturnedSteps := stepsOf (releasing ["b"]) partReturned
def partPropagatedSteps := stepsOf (releasing ["b"]) partPropagated

/-- The steps of the twelve runs. -/
def allSteps := [steppedSteps, loopedSteps, betweenSteps, releasedSteps, partedSteps, propagatedSteps, keptSteps,
  calledSteps, armedSteps, roundsSteps, droppedSteps, dispatchedSteps]

/-! ## The trace of the moment

Every step of every run is checked, and each arrival on its way counts the
references valid that the moment's trace does. -/

#guard (allSteps.take 6).map (·.length) == [7, 15, 10, 7, 6, 20]
#guard allSteps.flatMap (failing (·.moment)) == []
-- The loop's header is passed as the loop is entered and twice going round.
#guard (loopedSteps.flatMap fun | .ok s => s.seen.map (·.tag) | .error _ => []).count "header" == 3

/-- The comparisons that fail of a run's arrivals and of what its edges make,
and whether the run steps from the points asked for. -/
def problemsOf (steps : List (Except String Step)) (points : List String) : List String :=
  failing (fun x => x.moment && x.held && x.placed) steps ++
    (steps.flatMap fun
      | .ok s => if s.made && s.remain.all id then [] else [s!"{s.text}: what the edge makes"]
      | .error _ => []) ++
    points.filter fun p => !steps.any fun
      | .ok s => s.text == p
      | .error _ => false

/-- Fails the build with the problems found. -/
def expectMoments (what : String) (found : List String) : IO Unit :=
  unless found.isEmpty do throw (IO.userError s!"{what}: {found}")

#eval expectMoments "a returned part" (problemsOf partReturnedSteps ["go [4] 0 to [4] 11", "go [4] 11 to [4] 4"])
#eval expectMoments "a propagated part" (problemsOf partPropagatedSteps ["go [4] 0 to [4] 11", "go [4] 11 to [4] 4"])

def leavingOf (steps : List (Except String Step)) : List (List (Bool × Bool)) :=
  steps.filterMap fun
    | .ok s => some s.leaving
    | .error _ => none

-- Each edge's arrivals between the roots that leave at its end do too.
#guard allSteps.all fun steps =>
  (leavingOf steps).all (·.all (·.1))
-- One edge ends two blocks. Without the ends the arrival after the first, whose
-- end `p` does not outlive, does not.
#guard (leavingOf betweenSteps).any fun arrivals => arrivals.length ≥ 3 && arrivals.any (!·.2)

def earlyOf (steps : List (Except String Step)) : List String :=
  steps.filterMap fun
    | .ok s => if s.early then some s.text else none
    | .error _ => none

-- Of all these edges the failed propagation's alone has a root that leaves
-- before other acts: the outcome's, before the construction and the releases.
-- What follows the first root that leaves is there not roots that leave alone.
#guard allSteps.flatMap earlyOf == ["go [6] 0 to [6] 4"]
-- That root is in scope before no statement, so an invariant statement on the
-- way delays the leaving of those at the edge's end alone; these mostly are.
#guard allSteps.all fun steps => steps.all fun
  | .ok s => s.apart.1
  | .error _ => true
#guard allSteps.any fun steps => steps.any fun
  | .ok s => !s.apart.2
  | .error _ => false

-- What a row ended and its edge has not left is in the state at the next point.
-- A return's row ends such bindings, and a failed propagation's.
#guard allSteps.all fun steps => steps.all fun
  | .ok s => s.remain.all id
  | .error _ => true
#guard (allSteps.flatMap fun steps => steps.filterMap fun
  | .ok s => if s.remain.isEmpty then none else some s.text
  | .error _ => none).eraseDups == ["go [5] 0 to [5] 4", "go [6] 0 to [6] 4", "go [7] 0 to [7] 4"]

/-! ## Traces that leave out a part of it -/

-- Without the row: its binding of a reference, or its write of what one
-- refers into, is missing.
#guard failing (·.before) steppedSteps == ["main [1] 0 to [2] 0", "main [2] 0 to [3] 0", "main [3] 0 to [4] 0",
  "main [4] 0 to [5] 0", "main [4] 0 to [5] 0, call 0"]
-- Without the callee: `reset`'s write ended `r`.
#guard failing (·.row) steppedSteps == ["main [4] 0 to [5] 0", "main [4] 0 to [5] 0, call 0"]
-- Without the ends: the block of the loop's body ended `p`, in each round.
#guard failing (·.noEnds) loopedSteps == ["main [3, 0, 1] 0 to [3] 3", "main [3, 0, 1] 0 to [3] 3"]
-- At the invariant statement the inner block has ended `p`, and the outer
-- one, which stands, has not ended `q`: neither no end nor both will do.
#guard failing (·.noEnds) betweenSteps ==
  ["main [3, 0, 2, 0, 1] 0 to [4] 0", "main [3, 0, 2, 0, 1] 0 to [4] 0, edge 0 invariant 0",
    "main [3, 0, 2, 0, 1] 0 to [4] 0, join before invariant"]
#guard failing (·.allEnds) betweenSteps == ["main [3, 0, 2, 0, 1] 0 to [4] 0, edge 0 invariant 0",
    "main [3, 0, 2, 0, 1] 0 to [4] 0, join before invariant"]
-- Without the releases the row leaves.
#guard failing (·.row) releasedSteps == ["go [5] 0 to [5] 4"]
-- The return's row ends every scope of the body, and the state it goes on to
-- has all of them: there `q` is still valid.
#guard failing (·.allEnds) releasedSteps == ["go [5] 0 to [5] 4"]
#guard failing (·.row) partedSteps == ["main [2] 0 to [2] 11"]
#guard failing (·.row) propagatedSteps == ["go [6] 0 to [6] 4", "go [7] 0 to [7] 4"]

/-! ## Between the releases -/

-- Both owners are released, `b` first. Before the act for `c`, the arrival has
-- ended `r`, and the row's records alone have not.
#guard releasesOf releasedSteps == [{ placed := true, partWay := [(true, true), (true, false)] }]
-- The row that takes `s.token` out leaves the release of the rest of `s`.
#guard releasesOf partedSteps == [{ placed := true, partWay := [(true, true)] }]
-- The failed propagation and the return after the other each release both.
#guard releasesOf propagatedSteps == List.replicate 2 { placed := true, partWay := [(true, true), (true, false)] }

/-! ## The store of the moment

Every arrival on a way holds what the moment's store does at the roots its
state has, and so does an edge's arrival before the roots leave that leave at
its end. -/

def okSteps (steps : List (Except String Step)) : List Step := steps.filterMap (·.toOption)

#guard allSteps.flatMap (failing (·.held)) == []
#guard allSteps.all fun steps => (okSteps steps).all (·.made)
-- The places a reference parameter refers to are among those compared.
#guard (okSteps steppedSteps).any fun s => s.text == "reset [0] 0 to [1] 0" && s.seen.all (·.referred == 1)
-- A call ends a block here, by a row of its own after the return. An arm that
-- runs no statement is left from a point of its own, by a row that passes the
-- invariant statement and ends no scope.
#guard [calledSteps, armedSteps].map (fun steps => (okSteps steps).filterMap fun s =>
    if s.seen.any (·.tag == "edge 0 invariant 0") then some s.text else none) ==
  [["main [3, 0, 1, 0, 0] 1 to [4] 0"], ["main [2] 20 to [3] 0"]]
-- At the invariant statement `o` still has the value the row left the release
-- of, so a store with every released place emptied is not the moment's.
#guard allSteps.flatMap (failing (·.released)) == ["main [3, 0, 2, 0, 1] 0 to [4] 0, edge 0 invariant 0",
    "main [3, 0, 2, 0, 1] 0 to [4] 0, join before invariant"]

/-- At the points no machine stands at, whether the arrivals with one root's
place emptied are told from the moment, as `told` says of the comparison of the
references and of the stores. -/
def emptiedTold (told : Bool → Bool → Bool) : Bool :=
  allSteps.all fun steps => (okSteps steps).all fun s => s.seen.all fun x => x.emptied.all fun (r, h) => told r h

-- The references tell none of them, and the last arrival settles whatever the
-- root that left held. The store tells each.
#guard allSteps.any fun steps => (okSteps steps).any fun s => s.seen.any fun x => !x.emptied.isEmpty
#guard emptiedTold fun references _ => references
#guard emptiedTold fun _ held => !held

/-- The way of the second round of `rounds` past the invariant statement, taken
from the arrival of the first. -/
def earlierRound : List Earlier :=
  (okSteps roundsSteps).filterMap fun s => if s.text == "main [1, 0, 2, 0, 0] 0 to [1, 0, 0] 0" then s.earlier else none

-- It has the references of the moment and settles into the machine's arrival.
-- What tells it is where it begins, and what `o` holds.
#guard earlierRound == [{ references := true, settles := true, held := false, begins := false }]

/-! ## Where the bindings are -/

#guard allSteps.flatMap (failing (·.placed)) == []
-- One edge binds `z`, passes the invariant statement and leaves `z`.
#guard (okSteps droppedSteps).any fun s => s.seen.any fun x => x.tag == "edge 0 invariant 0" && x.moved.length ≥ 2
-- An arrival that has a binding's value at another place agrees with the moment
-- by its references and its store. Where the binding is placed tells each.
#guard allSteps.all fun steps => (okSteps steps).all fun s => s.seen.all fun x => x.moved.all (· == (true, false))

/-! ## Parts taken in one row

A call given parts of two owners, a returned list whose first expression is a
part and whose second makes a handle, and an in-place update. The edge writes
each owner whose part is taken as consumed, and the update's target when the
call returns. -/

/-- The acts without those that end a whole owner. -/
def unended {σ : StateSetting} (acts : List (Act σ)) : List (Act σ) :=
  acts.filter fun
    | .write _ [] .consumed _ => false
    | _ => true

/-- The acts without those that write a value to a part. -/
def unwritten {σ : StateSetting} (acts : List (Act σ)) : List (Act σ) :=
  acts.filter fun
    | .write _ (_ :: _) (.value _) _ => false
    | _ => true

/-- Validity in the machine before and immediately after the first consume.
The next operand has not been read and neither owner has been released. -/
private def firstMove : Option (List Bool × List Bool) := do
  let tree ← treeOf twoParted
  let code : SourceCode := { source := readSource tree, params := sparing }
  (machines code).findSome? fun m => do
    let f ← atPoint m
    guard (f.point.fn == "main" && f.point.pos == [7] && f.point.phase == 0)
    let strand ← m.strand? []
    let .ok _ events _ := execRow strand.reach (Code.rowAt code f.point f.act) m.store [] | none
    let .access first _ :: .access save _ :: .access second _ :: _ := events | none
    guard (first.kind == .consume && first.place == ⟨.binding f.act (binderName "s" [0]), [1]⟩ &&
      save.kind == .write && second.kind == .consume && second.place == ⟨.binding f.act (binderName "b" [1]), [1]⟩)
    let refs := [binderName "r" [3], binderName "a" [6], binderName "d" [4], binderName "q" [5]]
    let valid := fun (t : History) => refs.map fun x => refValid t (.binding f.act x)
    return (valid m.trace, valid (m.emit [] ((events.take 1).map RowEvent.toEvKind)).trace)

-- Only r ends. The sibling fields and the unrelated binding remain live.
#guard firstMove == some ([true, true, true, true], [false, true, true, true])

def twoPartedSteps := stepsOf sparing twoParted
def gaveUpSteps := stepsOf handling gaveUp
def updatedSteps := stepsOf DeclaredPlaces.params updated

def takingSteps := [twoPartedSteps, gaveUpSteps, updatedSteps]

#guard takingSteps.map (·.length) == [13, 12, 8]
#guard takingSteps.flatMap (failing (·.moment)) == []
#guard takingSteps.flatMap (failing (·.held)) == []
#guard takingSteps.flatMap (failing (·.placed)) == []
#guard takingSteps.all fun steps => (okSteps steps).all (·.made)
#guard takingSteps.all fun steps => (leavingOf steps).all (·.all (·.1))
-- The row leaves the release of the rest of each owner it took a part of. It
-- owes both of the call's, in the order of the edge's acts, and the returned
-- list's one, by its seventh step.
#guard releasesOf twoPartedSteps == [{ placed := true, partWay := [(true, true), (true, false)] }]
#guard releasesOf (gaveUpSteps.take 7) == [{ placed := true, partWay := [(true, true)] }]
#guard failing (·.row) twoPartedSteps == ["main [7] 0 to [7] 11"]
#guard failing (·.row) gaveUpSteps == ["give_up [3] 0 to [3] 21"]
-- Without the ends of the owners, an owner still has what the machine released,
-- and the reference into it is still valid.
#guard failing (·.held) (stepsOf sparing twoParted (change := unended)) == ["main [7] 0 to [7] 11"]
#guard failing (·.moment) (stepsOf sparing twoParted (change := unended)) == ["main [7] 0 to [7] 11"]
#guard failing (·.held) (stepsOf handling gaveUp (change := unended)) == ["give_up [3] 0 to [3] 21"]
#guard failing (·.moment) (stepsOf handling gaveUp (change := unended)) == ["give_up [3] 0 to [3] 21"]
-- The in-place update takes a part whose owner stays, and the write after the
-- call fills it. Without that write the store alone tells the arrival.
#guard failing (·.held) (stepsOf DeclaredPlaces.params updated (change := unwritten)) ==
  ["main [3] 0 to [4] 0", "main [3] 0 to [4] 0, call 0"]
#guard failing (·.moment) (stepsOf DeclaredPlaces.params updated (change := unwritten)) == []

end ArrivalMoments
