import Fixtures.StatementInstances
import Fixtures.DeclaredPlaces
import Whitefoot.RowActsStatements

/-!
# The references valid at the arrivals on the way to a machine's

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
    rowReading := fun _ _ _ => none }

/-- The history after an act: the events the machine records for the write, the
consumption or the scope's end it stands for. -/
def recorded {d : TypeDecls} : HistoryOf (tracedOf d) := fun act place content (t : History) =>
  let push := fun (t : History) (kinds : List EvKind) => kinds.foldl (fun t e => t.push ⟨[], e, [], false⟩) t
  match act, place, content with
  | .leave _, some p, _ => push t [.scopeEnd [p.root]]
  | .write _ _ .consumed _, some p, _ => push t [.access { kind := .consume, place := p }]
  | _, some p, some h => push t (EvKind.ofWrite { kind := .write, place := p } p h)
  | _, some p, none => push t [.access { kind := .write, place := p }]
  | _, none, _ => t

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
choices it has at joins. -/
def walk (history : HistoryOf σ) (c : SrcCode σ) (derives : State σ → Obligation → Bool)
    (ended : Store × σ.History) (later : SValuation) (took : String → Option Nat) (p : SPt)
    (a0 : ArrivalAt σ) (v0 : SValuation) :
    Nat → SPt → Except String (ArrivalAt σ × SValuation × Passing σ)
  | 0, _ => .error "the edge has too many points"
  | n + 1, q =>
    let along : SPt → List (Act σ) → Along σ := fun r acts =>
      (if r == p then .ok (a0, v0, []) else if r.tag.isEmpty then .error s!"another point, {r.pos} {r.phase}"
        else walk history c derives ended later took p a0 v0 n r).bind fun (a, v, seen) =>
      match stateAt c derives r with
      | none => .error s!"no state at {r.pos} {r.phase} {r.tag}"
      | some st =>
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
    | .join _ _ inputs => (oneOf inputs).map fun (b, w, seen, _) =>
        let b := { b with took }
        (b, placed w b, (q, b) :: seen)
    | .header e eacts _ => (oneOf (SymCode.nextInputs c q ++ [(e, eacts)])).bind fun (b, w, seen, _) =>
        match stateAt c derives e with
        | none => .error "no state where the loop is entered"
        | some entering => .ok (b, placed (renewed (entering.applyAll eacts) w later) b, (q, b) :: seen)
    | .continuation r before info after => (along r before).bind fun (b, w, seen, st) =>
        let a2 : ArrivalAt σ := { b with store := ended.1, history := ended.2 }
        match takeActsWith history later (callContinuation σ st info) after a2 (placed (renewed st w later) a2) with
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
- `allEnds`: that trace with every scope the row leaves ended. -/
structure Seen where
  tag : String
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

/-- A step of an activation, from one of its points to the next, with the
arrivals on the way, the last first. `leaving` has the arrivals `LeavesIn`
speaks of, which are on no point: that after the edge's acts up to the roots
that leave scope at its end, and that after each root. Of each it says whether
the arrival counts the same references valid as the moment's trace does with
the ends so far, and as it does without the ends. `completing` has as much of
those after the edge's last act of another kind and before the completion of an
atomic statement, the leaving of a root placed at an object's state, which
`EdgeTaken` has among the acts before. `early` says whether a root leaves on the
edge before its last act of another kind. -/
structure Step where
  text : String
  seen : List Seen
  releases : Option Releases
  leaving : List (Bool × Bool)
  completing : List (Bool × Bool)
  early : Bool

/-- Whether the one strand runs in an activation. -/
def runsIn (m : Machine SourcePt) (act : ActId) : Bool :=
  match m.strand? [] with
  | some { mode := .run, frames := g :: _, .. } => g.act == act
  | _ => false

/-- The steps of the activations of a run of `main`, each checked, or why one
cannot be. -/
def stepsOf (prm : RowParams) (text : String) : List (Except String Step) :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := tracedOf (typeDeclsOf tree)
    let src := readSource tree
    let code : SourceCode := { source := src, params := prm }
    let sym : SrcCode σ := Kernel.srcCode prm (tracedParams tree) src
    let derives : State σ → Obligation → Bool := ObligationProblem.derives
    let F : FactsSpec σ := { src, sym, derives, hist := fun t => t, referent := referentBinding }
    let ks : List FactsCarry := match machines code with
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
        let (owed, trace, ends) : List RowEvent × History × List Root := match c with
          | .scopeExit names rel _ =>
            let gone := names.map (Root.binding f.act)
            let left := (stateAt sym derives (SPt.of f'.point)).elim gone (endedIn · f'.act gone)
            let owed := owedConsumes reach left rel
            (owed, (after (events ++ owed)).trace, gone)
          | _ => ([], resumed.prev.trace, [])
        let (_, _, seen) ← walk recorded sym derives (atEnd.store, atEnd.trace) (value k' f') (read k' f').took
          (SPt.of f.point) (read k f) (value k f) 8 (SPt.of f'.point)
        let seen : List Seen ← seen.mapM fun (q, b) => match stateAt sym derives q with
          | none => Except.error s!"no state at {q.tag}"
          | some st =>
            let valid := fun (t : History) (ends : List Root) => Reader.validAt st f.act t ends b
            .ok { tag := q.tag, moment := valid trace ends, before := valid k.prev.trace ends,
                  row := valid (after events).trace ends, noEnds := valid trace [],
                  allEnds := valid (trace.push ⟨[], .scopeEnd ends, [], false⟩) [] }
        let releases : Option Releases ← if owed.isEmpty then .ok none else do
          let .step from_ acts := SymCode.into sym (SPt.of f'.point) | .error "the releases are not on one step"
          let some st := stateAt sym derives from_ | .error "no state before the releases"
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
        let left : List (Bool × Bool) × List (Bool × Bool) × Bool ← match (src.fn? f.point.fn).bind fun fn =>
            (symEdgesOf prm (tracedParams tree) src fn f.point).find? fun (e : SymEdge σ) =>
              e.dst == f'.point && e.call.isNone && e.exit.isNone with
          | none => .ok ([], [], false)
          | some e => do
            let some st := stateAt sym derives (SPt.of f.point) | .error "no state before the edge"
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
                let valid := fun (ends : List Root) => Reader.validAt (st.applyAll acts) f.act trace ends b
                Except.ok (valid ends, valid [])
              | none => .error "an act of the edge is not taken"
            .ok (arrivals.drop completions, arrivals.take completions, (e.acts.take made).any isLeave)
        return ({ text := head, seen, releases, leaving := left.1, completing := left.2.1, early := left.2.2 } : Step) : Except String Step).mapError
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

def steppedSteps := stepsOf DeclaredPlaces.params stepped
def loopedSteps := stepsOf DeclaredPlaces.params looped
def betweenSteps := stepsOf DeclaredPlaces.params between
def releasedSteps := stepsOf (releasing ["b", "c"]) released
def partedSteps := stepsOf DeclaredPlaces.params parted
def propagatedSteps := stepsOf (releasing ["b", "c"]) propagated

/-- The steps of the six runs. -/
def allSteps := [steppedSteps, loopedSteps, betweenSteps, releasedSteps, partedSteps, propagatedSteps]

/-! ## The trace of the moment

Every step of every run is checked, and each arrival on its way counts the
references valid that the moment's trace does. -/

#guard allSteps.map (·.length) == [7, 15, 10, 7, 6, 20]
#guard allSteps.flatMap (failing (·.moment)) == []
-- The loop's header is passed as the loop is entered and twice going round.
#guard (loopedSteps.flatMap fun | .ok s => s.seen.map (·.tag) | .error _ => []).count "header" == 3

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
  ["main [3, 0, 2, 0, 1] 0 to [4] 0", "main [3, 0, 2, 0, 1] 0 to [4] 0, edge 0 invariant 0"]
#guard failing (·.allEnds) betweenSteps == ["main [3, 0, 2, 0, 1] 0 to [4] 0, edge 0 invariant 0"]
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

end ArrivalMoments
