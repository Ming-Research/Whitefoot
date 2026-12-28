import Whitefoot.ArgumentPaths
import Whitefoot.DescribeProof.MeasureRanges
import Whitefoot.DescribeProof.Runs
import Fixtures.Lowering
import Fixtures.States
import Whitefoot.SecondCaseWalk
import Whitefoot.SiteStates
import Whitefoot.StateProof.PlainMeasures
import Whitefoot.StateProof.ReadMap.Measured
import Whitefoot.StateProof.ReturnMeasures
import Whitefoot.StateProof.HeaderMeasures
import Whitefoot.StateProof.ActMeasures
import Whitefoot.StateProof.AtomicMeasures
import Whitefoot.DescribeProof.EdgeMeasures
import Whitefoot.DescribeProof.TransferShapes
import Whitefoot.DescribeProof.SourceEdgeShapes
import Whitefoot.DescribeProof.MeasureCells

/-! A local invariant first measures the value of an earlier binding [STATE-2, STATE-3].
The control changes only what the invariant reads. -/

namespace FirstPlainMeasure
open Kernel

private abbrev S := State secondCaseStateSetting

private def program (measure : Bool) : Option Source := do
  let lhs := if measure then "values.len" else "count"
  let lines := secondCaseLines.take 2 ++ [
    "fn main() -> status: ExitStatus pure {",
    "  let values = array_filled::<u64, 4>(value: 7_u64);",
    "  let count = 4_u64;",
    "  invariant four: " ++ lhs ++ " == 4_u64;",
    "  return exit_status(code: 0_u8);",
    "}"]
  let .derived tree _ := judgeRecord .source (linesBytes lines) | none
  return readSource tree

private def atPoint (spec : FactsSpec secondCaseStateSetting) (k : FactsCarry) (pos : SPos) :
    Option (ActId × S × SValuation) := do
  guard k.problems.isEmpty
  let [s] := k.prev.strands | none
  let [f] := s.frames | none
  guard (f.point == ({ fn := "main", pos } : SourcePt))
  let w ← k.wits.lookup f.act
  guard (w.last == f.point)
  let a := arrivalRead secondCaseStateSetting spec.hist spec.referent (some k.records) s.id f k.prev
  let st ← stateAt spec.sym spec.derives (SPt.of f.point)
  return (f.act, st, witnessValuation spec.src a f.act f.point w)

private def holdsArray (k : FactsCarry) (act : ActId) (st : S) (v : SValuation) (name : String) : Bool :=
  let expected := Held.owned (OwnFixture.storage 4 4 0 (List.replicate 4 (some (u64V 7))))
  let actual := k.prev.store.get? (Place.binding act (binderName "values" [0]))
  let value := contentIn (evalAll secondCaseStateSetting v st) name
  sameHeld actual (some expected) && sameHeld value actual &&
    match value, st.tyOf name with
    | some (.owned c), some ty => secondCaseTyped c ty
    | _, _ => false

private def probe (measure : Bool) : Option Bool := do
  let src ← program measure
  let code : SourceCodeK := { source := src, params := secondCaseParams }
  let params := { secondCaseStateParams src with localInvariant := localRead secondCaseParams src }
  let sym := srcCode secondCaseParams params src
  let spec := { SecondCaseWalk.spec sym with src }
  let start := factsStart spec (Machine.start code)
  let (act, entry, _) ← atPoint spec start [0]
  let first := factsStep spec start (← pick code {} start.prev)
  let (a, st, v) ← atPoint spec first [1]
  let root ← st.names.lookup "values"
  let ver ← st.rootVer root
  let someNode ← st.node? ver
  let .ver (.value name) := someNode.kind | none
  let pair := (name, "len")
  guard (a == act && st.isVal name && st.canon name == name && holdsArray first a st v name)
  guard (!(plainMeasures entry.facts).contains pair && !(plainMeasures st.facts).contains pair)
  let last := factsStep spec first (← pick code {} first.prev)
  let (b, done, w) ← atPoint spec last [3]
  guard (b == act && holdsArray last b done w name)
  let [edge] := sym.arrive { fn := "main", pos := [1] } { fn := "main", pos := [3] } | none
  let [site] := edge.reads | none
  let input := (← stateAt sym spec.derives site.input.1).applyAll site.input.2
  guard (!(plainMeasures input.facts).contains pair && holdsArray last b input w name)
  let (_, rule) ← sym.table.find? fun (_, rule) => match rule with
    | .invariant .. => true
    | _ => false
  let raw ← transferRule secondCaseStateSetting spec.derives (stateAt sym spec.derives) rule
  let [fact] := raw.facts.filter (·.source == .invariant) | none
  guard (fact.plain && holdsArray last b raw w name)
  let found := (plainMeasures [fact]).contains pair
  guard ((plainMeasures done.facts).contains pair == found)
  return found

#guard probe false == some false
#guard probe true == some true

section
open StateProbe RelProbe

-- Both inputs pass the entry version of a. Only the second has read it.
private def afterJoin (otherReads : Bool) : Option String := do
  let fork := stateAtEntry stSetting (sig [("a", T.arr u64, false)])
  let acts : List (Act stSetting) := if otherReads then [.read "other" "a" []] else []
  let other := fork.applyAll acts
  let inputs := [fork, other]
  let joined := Kernel.join stSetting "J" fork inputs
  guard (fork.actsFormed acts && joinFormed "J" fork inputs)
  guard (fork.WellFormed && other.WellFormed && joined.WellFormed)
  let a := arrive [("a", .owned (arrV [7, 9]))]
  let v := witness a [("entry a", arrV [7, 9])]
  let w := v.atJoin fork a "J" 0
  let taken := { a with took := w.took }
  guard (covered fork a v && covered joined taken w && !fork.has "other")
  guard (joined.has "other" == otherReads && (plainMeasures joined.facts).isEmpty)
  let t := len (n "a")
  let raw := joined.localInvariant StateProbe.derives ⟨"same", .cmp .eq t t, none⟩ "same"
  let [fact] := raw.facts.filter (·.id == "same") | none
  let [(y, m)] := (plainMeasures [fact]).eraseDups | none
  guard (m == "len" && raw.isVal y && raw.WellFormed && covered raw taken w)
  guard (sameHeld (contentIn (evalAll stSetting w raw) y) (some (.owned (arrV [7, 9]))))
  return y

#guard afterJoin false == some "v entry a"
#guard afterJoin true == some "other"

end
open StateProof.Extend ReadMapProof

variable {σ : StateSetting}

-- An old occurrence can survive a change of valuation and of facts.
example {s t : State σ} {v w : SValuation} (hs : WF s) (ht : WF t)
    (nodes : ∀ n ∈ s.nodes, n ∈ t.nodes) (kept : KeepsInputs s v w)
    (typed : MeasuresTyped σ s v) (old : ∀ p, PlainlyRead t p → PlainlyRead s p) :
    MeasuresTyped σ t w := by
  intro p hp
  exact typed.inherited hs ht nodes kept (old p hp)

-- Only actual uses without a range projection need a typed base.
example {m : ReadMap} {r out : Rel} {avoid : List String} (P : String → Prop)
    (shape : RelShaped [] r)
    (checked : (Stated.rel r).checkedValues σ m avoid = some (.rel out))
    (names : ∀ u ∈ r.readUses [], u.selection = none → P ((u.mapped m).getD u.root))
    (selected : ∀ u ∈ r.readUses [], u.selection.isSome = true → m.length u.root = none →
      ∀ y, u.mapped m = some y → P y) :
    ∀ p ∈ out.valueMeasures, P p.1 :=
  ReadMapProof.measured_names P shape checked names selected

open StateProof

example {sig : EntrySig σ} {a : ArrivalAt σ} (laws : StateLaws σ) (entry : EntryArrival σ sig a) :
    let st := entryRoots σ sig
    let pair := st.valuesFor (entryNames σ sig) st.rootVer (some (entryUses σ sig))
    let initial := entryValuation σ sig a
    let w := initial.supply (pair.2.batch σ (pointFrame σ st initial a))
    CoversUnder σ (stateAtEntry σ sig) a w ∧ MeasuresTyped σ (stateAtEntry σ sig) w :=
  StateProof.entry_measures laws entry

example {P : Type} {s : State σ} {v : SValuation} {a : ArrivalAt σ}
    {derive : State σ → Obligation → Bool} {lookup : P → Option (State σ)} {edge : Into σ P}
    (laws : StateLaws σ) (src : MeasureSources σ) (raw : transferRule σ derive lookup edge = some s)
    (wf : s.WellFormed = true) (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v) :
    transfer σ derive lookup edge = some s.readMeasures ∧
      CoversUnder σ s.readMeasures a v ∧ MeasuresTyped σ s.readMeasures v :=
  StateProof.transfer_measures laws src raw wf cov typed

example {s : State σ} {v : SValuation} {a : ArrivalAt σ} {out : SValuation → Prop}
    {derive : State σ → Obligation → Bool} {inv : LocalInvariant} {site : String}
    (laws : StateLaws σ) (sound : DerivesSound σ derive) (wf : s.WellFormed = true)
    (apart : s.bindingsApart (Stated.rel inv.rel).names = true)
    (available : ReadsAvailable σ s a [.rel inv.rel] out)
    (held : ReadsHeld σ s a (s.readsFor [.rel inv.rel])) (fold : StoresFold a)
    (input : out v) (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v)
    (bases : PointValues.SingleBases s v) :
    ∃ w, FromInput s a out w ∧ KeepsInputs s v w ∧
      CoversUnder σ (s.localInvariant derive inv site) a w ∧
      MeasuresTyped σ (s.localInvariant derive inv site) w :=
  StateProof.invariant_measures laws sound wf apart available held fold input cov typed bases

example {s : State σ} {v : SValuation} {a b : ArrivalAt σ} {out : SValuation → Prop}
    (laws : StateLaws σ) (wf : s.WellFormed = true) (input : out v)
    (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v)
    (carry : CarriedHold σ s v a.entry a.store a.history)
    (entry : b.entry = a.entry) (place : b.place = a.place) (took : b.took = a.took)
    (away : Untouched σ s v a b) :
    out v ∧ CoversUnder σ s b v ∧ MeasuresTyped σ s v ∧ CarriedHold σ s v b.entry b.store b.history :=
  StateProof.untouched_measures laws wf input cov typed carry entry place took away

example {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ}
    {v : SValuation} {prior : SValuation → Prop} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (input : prior v) (covered : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a a' params result)
    (args : ReturnArgs σ st info v params) (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (typed : MeasuresTyped σ st v) :
    ∃ w, FromCall st info a a' result.held prior w ∧ KeepsInputs st v w ∧
      CoversUnder σ (callContinuation σ st info) a' w ∧ MeasuresTyped σ (callContinuation σ st info) w :=
  StateProof.call_measures laws wf formed input covered returned args res posts invs typed

example {st s : State σ} {h : HeaderInfo} {nexts : List (State σ)} {prior : SValuation → Prop}
    {derive : State σ → Obligation → Bool} {a : ArrivalAt σ} {v : SValuation}
    (sound : DerivesSound σ derive) (arrived : ArrivesAtHeader σ st h nexts s a v)
    (apart : (headerValues σ derive st h).bindingsApart (h.stated.flatMap Stated.names).eraseDups = true)
    (accepted : headerRejection derive h st nexts = none) (input : prior v)
    (available : ReadsAvailable σ (headerValues σ derive st h) a h.stated (FromHeader st s h a prior))
    (typed : MeasuresTyped σ st v) :
    ∃ mid w, FromHeader st s h a prior w ∧ KeepsInputs st v w ∧
      CoversUnder σ (headerValues σ derive st h) a mid ∧
      CoversUnder σ (header σ derive st h) a w ∧
      (PointValues.SingleBases (headerValues σ derive st h) mid → MeasuresTyped σ (header σ derive st h) w) :=
  StateProof.header_measures sound arrived apart accepted input available typed

-- Writes do not provide NewNodesTaken. Retain the trace for the next read.
example {s : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    {v : SValuation} {root ver : String} {path : SPath} {edit : WriteKind}
    (laws : StateLaws σ)
    (taken : ActsTaken σ s [.write root path edit ver] a b prior out)
    (wf : s.WellFormed = true) (formed : s.actsFormed [.write root path edit ver] = true)
    (input : prior v) (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v) :
    ∃ w, out w ∧ KeepsInputs s v w ∧
      ((s.perform (.write root path edit ver)).WellFormed = true ∧
        CoversUnder σ (s.perform (.write root path edit ver)) b w) ∧
      MeasuresTyped σ (s.perform (.write root path edit ver)) w ∧
      ActInputs σ s [.write root path edit ver] a b v w :=
  StateProof.write_measures laws taken wf formed input cov typed

-- A source range includes evaluation of its base and both endpoints.
example {rd : ActReads secondCaseStateSetting} {name : String} {fuel : Nat}
    {run : RunBorrow} {e : Tree} {acts : List (Act secondCaseStateSetting)} {src : RunSource}
    (read : runActs rd name fuel run e = some (acts, src)) :
    ∀ act ∈ acts, ActDemands act :=
  StateProof.run_demands StateProof.secondCaseCells read

example (laws : StateLaws secondCaseStateSetting) (x ver site : String)
    (ty : secondCaseStateSetting.Ty) :
    ActDemands (σ := secondCaseStateSetting) (.atomic x ver ty site) :=
  StateProof.atomic_demands laws x ver ty site

section Edges
variable {C P : Type} [BEq P] [SymCode C P σ] {c : C} {derive : State σ → Obligation → Bool}
    {p q : P} {s : State σ} {v : SValuation} {a b : ArrivalAt σ} {prior out : SValuation → Prop}

-- Only the selected predecessor supplies a valuation.
example {j : String} {fork : P} {inputs : List (P × List (Act σ))} {i : Nat} {acts : List (Act σ)}
    (laws : StateLaws σ) (cells : SourceCells σ) (forms : TransfersFormed σ c derive)
    (edge : SymCode.into c q = .join j fork inputs) (selected : inputs[i]? = some (p,acts))
    (atP : stateAt c derive p = some s) (taken : ActsTaken σ s acts a b prior out)
    (source : ∀ act ∈ acts, EdgeShape act) (wf : s.WellFormed = true)
    (input : prior v) (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v) :
    ∃ w, out w ∧ KeepsInputs s v w ∧ (s.applyAll acts).namesJoin j = false ∧
      CoversUnder σ (s.applyAll acts) b w ∧ MeasuresTyped σ (s.applyAll acts) w ∧
      ActInputs σ s acts a b v w :=
  StateProof.selected_measures laws cells forms edge selected atP taken source wf input cov typed

example {before after : List (Act σ)} {info : CallInfo σ} {a1 a2 : ArrivalAt σ}
    {args : SValuation → Prop} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (laws : StateLaws σ) (cells : SourceCells σ) (forms : TransfersFormed σ c derive)
    (edge : SymCode.into c q = .continuation p before info after) (atP : stateAt c derive p = some s)
    (start : ActsTaken σ s before a a1 prior args)
    (returned : ∀ u, args u → CoversUnder σ (s.applyAll before) a1 u →
      CallReturned σ (s.applyAll before) info u a1 a2 params result ∧ ReturnArgs σ (s.applyAll before) info u params)
    (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a1.store a2.store a2.history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a1.store a2.store a2.history))
    (finish : ActsTaken σ (callContinuation σ (s.applyAll before) info) after a2 b
      (FromCall (s.applyAll before) info a1 a2 result.held args) out)
    (source : ∀ act ∈ before ++ after, EdgeShape act) (wf : s.WellFormed = true)
    (input : prior v) (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v) :
    ∃ u z w, ActInputs σ s before a a1 v u ∧
      FromCall (s.applyAll before) info a1 a2 result.held args z ∧
      ActInputs σ (callContinuation σ (s.applyAll before) info) after a2 b z w ∧
      out w ∧ KeepsInputs s v w ∧
      CoversUnder σ ((callContinuation σ (s.applyAll before) info).applyAll after) b w ∧
      MeasuresTyped σ ((callContinuation σ (s.applyAll before) info).applyAll after) w :=
  StateProof.continuation_measures laws cells forms edge atP start returned res posts invs finish source wf input cov typed

end Edges

example (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt)
    (edge : SymEdge σ) (mem : edge ∈ symEdgesOf prm sp src f pt) :
    (∀ act ∈ edge.acts, EdgeShape act) ∧
      ∀ call, edge.call = some call → ∀ act ∈ call.after, EdgeShape act :=
  StateProof.symEdges_shape prm sp src f pt edge mem

-- Include actions split off at local invariants and later header arrivals.
example (R : Reader) (src : SourceProgram) (reads : R.Reads src) (q : SPt) :
    (∀ pair ∈ SymCode.nextInputs (R.symbolic src) q, ∀ act ∈ pair.2, EdgeShape act) ∧
      ∀ p before info after, SymCode.into (R.symbolic src) q = .continuation p before info after →
        ∀ act ∈ before ++ after, EdgeShape act :=
  StateProof.source_call_and_next R src reads q

-- The history is exactly the recorded turns in newest-first order.
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {n : Nat} {strand : StrandId} {act : ActId}
    {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (run : RunTo (R.started src start received) env ms n) (none_ : NoneTaken (ms n))
    (trace : R.Traced src strand act (ms n :: (List.range n).reverse.map ms) p a inputs) :
    Execution (R.started src start received) env (ms n :: (List.range n).reverse.map ms) ∧
      (∀ i ≤ n, NoneTaken (ms i)) ∧
      TransferShape (SymCode.into (R.symbolic src) p) ∧
      ∃ st, stateAt (R.symbolic src) (R.derives src) p = some st ∧ st.WellFormed = true :=
  StateProof.measure_prefix accepts reads laws run none_ trace

#print axioms Kernel.StateProof.call_measure_inputs
#print axioms Kernel.StateProof.header_measure_inputs
#print axioms Kernel.StateProof.continuation_measures
#print axioms Kernel.StateProof.source_transfer_shape
#print axioms Kernel.StateProof.measure_prefix

end FirstPlainMeasure
