module

public import Whitefoot.CallProof.IncomingPaths
public import Whitefoot.Prelude.LinkedPoints
public import Whitefoot.DescribeStatements.Premises
public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.ViewsAgree

/-! # One supplied entry for the path, declaration and waiting proofs -/

@[expose] public section


namespace Kernel.CallProof.Incoming

open Prelude Prelude.LinkedPoints DescribeProof.EntryCalls DescribeProof.EntryArguments

abbrev Point := CallPoint SourcePt

variable {T K C : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C Point]
  {prog : Prog T K} {r : Realization T Point} {prm : RowParams} {src : Source}
  {c : C} {env : Env} {e : Edge T K Point} {σ : StateSetting}

attribute [local instance] PointReading.own

/-- The token is a coordinate of the read, not a search for any matching
declaration. The ordinary vector is exactly what the region reader uses. -/
structure Reading (σ : StateSetting) (c : C) (prog : Prog T K) (r : Realization T Point)
    (prm : RowParams) (src : Source) (e : Edge T K Point) where
  point : SourcePt
  caller : e.frame.point = .source point
  offset : Nat
  path : List String
  token : AtToken prm src point offset path
  target : CallTarget
  found : prm.target point.fn offset = some target
  index : Nat
  kind : target.kind = .supplied (suppliedPt index)
  entry : r.entry target.name = some (.enter index)
  mark : r.supplied (.enter index) = some target.name
  actual : Fn T K
  lookup : prog.fn? target.name = some actual
  supplied : actual.body = none
  nonhost : actual.host = false
  formal : Boundary T K
  written : boundaryOf prog e.written.callee = some formal
  binding : SuppliedBinding path target.name e.written actual.boundary formal
  describes : DescribesCall target actual e.written
  names : (formal.params.map (·.name)).Nodup
  values : List Held
  params : List (RootEntry σ.toRelSetting)
  pass : passArgs target.params values = .ok (params.map fun a => (a.name, a.held))
  passed : List (String × Held)
  exactArgs : passed = boundArgs target.referenceParams (params.map fun a => (a.name, a.held))
  distinct : (passed.map Prod.fst).Nodup
  plain : ∀ x, entryName x ∉ target.params.map Prod.fst
  evaluated : Store
  fresh : ∀ x, evaluated.root? (.binding e.activation x) = none
  events : List RowEvent
  resume : Point
  dests : List Place
  control :
    (e.written.starts = false ∧ e.activation = (e.frame.origin, (e.prior.counts e.frame.origin).acts) ∧
      execRow e.caller.reach (Code.rowAt c e.frame.point e.frame.act) e.prior.store [] =
        .ok evaluated events (.call (.enter index) passed dests resume)) ∨
    (e.written.starts = true ∧ e.activation = (e.frame.origin ++ [(e.prior.counts e.frame.origin).started], 0) ∧
      dests = dests.head?.toList ∧ target.referenceParams = [] ∧
      execRow e.caller.reach (Code.rowAt c e.frame.point e.frame.act) e.prior.store [] =
        .ok evaluated events (.start (.enter index) passed dests.head? resume
          (if dests.isEmpty then some target.release else none)))
  overlap : OverlapAt T
  val : Valuation
  ch : String → CodePath
  paths : DirectPaths r e.prior e.frame e.fn e.node e.written actual.boundary overlap val ch
    (targetOf (σ := σ) params)
  mode : ∀ x ps, actual.boundary.argument e.written.args x = some (.ref ps) → x ∈ target.referenceParams
  keeps : ∀ x ps l y, actual.boundary.argument e.written.args x = some (.ref ps) →
    ParamKept e.next actual.boundary x → (r.states e.fn e.node).resolve (ch x) = some l →
    LocStands (r.states e.fn e.node).tc (r.val e.prior e.frame) e.prior.store e.frame.act
      (r.targets e.prior e.frame) l y →
    LocStands (r.states e.fn e.node).tc (r.val e.prior e.frame) (e.prior.store.recall e.next.store e.frame.act)
      e.frame.act (r.targets e.prior e.frame) l y

/-- Check the lookup and complete vector inside the edge obligation.
The lookup and the executed control are supplied by the same reading. -/
def EntryPaths (prog : Prog T K) (r : Realization T Point) (selected : Option CallTarget)
    (values : List Held) (passed : List (String × Held)) (index : Nat) (e : Edge T K Point) : Prop :=
  ∃ t actual, selected = some t ∧ t.kind = .supplied (suppliedPt index) ∧
    r.entry t.name = some (.enter index) ∧ prog.fn? t.name = some actual ∧
    t.bindsValues values passed = true ∧
    PassedPathsStand r e.prior e.frame e.fn e.node actual.boundary e.written.args e.next e.activation

namespace Reading

variable (d : Reading σ c prog r prm src e)

theorem selected : Selected prm src d.point (suppliedPt d.index) d.target :=
  ⟨d.offset, d.path, d.token, d.found, d.kind⟩

theorem unique {t : CallTarget} (h : prm.target d.point.fn d.offset = some t) : t = d.target :=
  Option.some.inj (h.symm.trans d.found)

theorem shape :
    d.actual.boundary.params.map (fun p => (p.mode, p.type)) = d.formal.params.map (fun p => (p.mode, p.type)) ∧
    d.actual.boundary.results = d.formal.results := by
  have h := d.binding
  unfold SuppliedBinding at h
  split at h
  · rw [h]
    exact ⟨rfl, rfl⟩
  · have eq := h.2
    simp only [StateProof.SuppliedComparison.agrees, Bool.and_eq_true, decide_eq_true_eq] at eq
    exact eq.1.1

theorem stored (edge : Edge.Eligible c env prog r e) :
    e.next.store = bindArgs d.evaluated e.activation d.passed := by
  rcases d.control with ⟨_, act, ran⟩ | ⟨_, act, _, _, ran⟩
  · rw [act]
    exact (push edge.1.running ran edge.1.step).1
  · rw [act]
    exact (spawn edge.1.running ran edge.1.step).1

/-- The two coordinates of the source projection, and the installed
argument check of the declaration proof, on the same incoming row. -/
theorem projected (edge : Edge.Eligible c env prog r e) :
    (Prelude.LinkedPoints.frameOf e.frame).point = d.point ∧
    pointOf (.enter d.index) = suppliedPt d.index ∧
    pointOf (.resume d.index) ≠ suppliedPt d.index ∧
    d.target.bindsValues d.values d.passed = true ∧
    (d.passed.all fun (x, v) =>
      (machineOf e.next).store.root? (.binding e.activation x) == some v) = true := by
  refine ⟨?_, rfl, ?_, CallTarget.bindsValues_iff.mpr ⟨_, d.pass, d.exactArgs⟩, ?_⟩
  · change pointOf e.frame.point = d.point
    rw [d.caller]
    rfl
  · intro eq
    have bad : (1 : Nat) = 0 := congrArg SourcePt.phase eq
    cases bad
  · apply List.all_eq_true.mpr
    rintro ⟨x,v⟩ mem
    exact beq_iff_eq.mpr ((installed (d.stored edge) d.distinct d.fresh x v).mpr mem)

/-- Reference validity is an independent obligation of the trace proof.
All other fields of the Reader's Bound come from this row. -/
theorem bound (edge : Edge.Eligible c env prog r e)
    (valid : ∀ x v ts, (x,v) ∈ d.passed → v.targets = some ts →
      refValid e.next.trace (.binding e.activation x) = true) :
    DescribeProof.EntryRows.Bound (machineOf e.next) d.evaluated e.activation d.passed :=
  ⟨d.stored edge, d.distinct, d.fresh, valid⟩

theorem standing (edge : Edge.Eligible c env prog r e) :
    PassedPaths r e.prior e.frame e.fn e.node d.actual.boundary e.written.args e.next e.activation d.ch ∧
    PassedPathsStand r e.prior e.frame e.fn e.node d.actual.boundary e.written.args e.next e.activation := by
  have stored := d.stored edge
  exact stand d.pass d.exactArgs stored d.distinct d.fresh d.plain
    ⟨d.paths, d.mode, read_operand (σ := σ) (params := d.params) rfl d.exactArgs stored d.distinct, d.keeps⟩

theorem entryPaths (edge : Edge.Eligible c env prog r e) :
    EntryPaths prog r (prm.target d.point.fn d.offset) d.values d.passed d.index e :=
  ⟨d.target, d.actual, d.found, d.kind, d.entry, d.lookup,
    CallTarget.bindsValues_iff.mpr ⟨_, d.pass, d.exactArgs⟩, (d.standing edge).2⟩

/-- A start installs just the ordinary arguments. A result with no binder
keeps the selected implementation's release walk on the child. -/
theorem started (edge : Edge.Eligible c env prog r e) (start : e.written.starts = true) :
    d.passed = d.params.map (fun a => (a.name, a.held)) ∧
    (∀ x v, (x,v) ∈ d.passed ↔ e.next.store.root? (.binding e.activation x) = some v) ∧
    ∃ callers, e.caller.frames = e.frame :: callers ∧
      e.next.strands = Strands.setL (e.prior.strands ++
        [{ id := e.activation.1, frames := [{ point := .enter d.index, act := e.activation, origin := e.activation.1 }],
           resultTo := d.dests.head?,
           resultRelease := if d.dests.isEmpty then some d.target.release else none }])
        { e.caller with steps := e.caller.steps + 1, frames :=
          { e.frame with point := d.resume, children := e.frame.children ++ [e.activation.1] } :: callers } := by
  rcases d.control with ⟨no, _⟩ | ⟨_, act, _, refs, ran⟩
  · simp [no] at start
  · refine ⟨?_, fun x v => (installed (d.stored edge) d.distinct d.fresh x v).symm, ?_⟩
    · simp [d.exactArgs, refs, boundArgs]
    · rw [act]
      exact (spawn edge.1.running ran edge.1.step).2

/-- Each saved root has a formal argument at exactly the same index. -/
theorem reverse (edge : Edge.Eligible c env prog r e) {x : String} {u : Sel}
    (root : rootSel e.next.store e.activation (.refParam x) = some u) :
    ∃ (ps : List CodePath) (i : Nat) (a b : BoundaryParam T), d.actual.boundary.params[i]? = some a ∧
      d.formal.params[i]? = some b ∧ a.name = x ∧ (a.mode, a.type) = (b.mode, b.type) ∧
      e.written.args[i]? = some (.ref ps) ∧ d.formal.argument e.written.args b.name = some (.ref ps) := by
  obtain ⟨ps, arg⟩ := (d.standing edge).2.2 x u root
  exact ⟨ps, ordinal d.shape.1 d.names arg⟩

theorem forward (edge : Edge.Eligible c env prog r e) {x : String} {ps : List CodePath}
    (arg : d.actual.boundary.argument e.written.args x = some (.ref ps)) :
    d.ch x ∈ ps ∧ ∃ u y, r.selectedAt e.prior e.frame e.fn e.node (d.ch x) = some y ∧
      rootSel e.next.store e.activation (.refParam x) = some u ∧ u.IsPrefix y :=
  (d.standing edge).1 x ps arg

/-- Success is in the conclusion, so absence of a token lookup or a
binding cannot make a scoped obligation hold. -/
def Arrived (σ : StateSetting) (c : C) (prog : Prog T K) (r : Realization T Point)
    (prm : RowParams) (src : Source) (target : Point → CallSite → String) (e : Edge T K Point) : Prop :=
  ∃ d : Reading σ c prog r prm src e, target e.frame.point e.written = d.target.name ∧
    At prog r (.enter d.index) d.target.name ∧
    EntryPaths prog r (prm.target d.point.fn d.offset) d.values d.passed d.index e

theorem arrival {target : Point → CallSite → String}
    (edge : Edge.Eligible c env prog r e) (choice : target e.frame.point e.written = d.target.name) :
    Arrived σ c prog r prm src target e :=
  ⟨d, choice, .supplied d.lookup d.supplied d.nonhost d.mark, d.entryPaths edge⟩

theorem began {target : Point → CallSite → String} {ms : Nat → Machine Point} {j : Nat}
    (edge : Edge.Eligible c env prog r e) (choice : target e.frame.point e.written = d.target.name)
    (prior : e.prior = ms j) (next : e.next = ms (j+1)) (reachable : e.node ∈ reachableVertices e.body)
    (before : BeganWith target prog r c env ms j e.frame.act e.fn) :
    BeganWith target prog r c env ms (j+1) e.activation d.target.name ∧
    At prog r (.enter d.index) d.target.name ∧ Arrived σ c prog r prm src target e := by
  have begins := edge.1
  rw [prior, next] at begins
  have h := history before begins edge.2.1 reachable edge.2.2 choice d.lookup d.supplied d.nonhost d.mark d.entry
  exact ⟨h.1, h.2.1, d.arrival edge choice⟩

/-- The source event fixes the destinations. For an update its first
operand and its single write-back use the same concrete place. -/
def WaitingEvent (ctx : Ctx T) (input : AState T) (node : Node T) (formal : Nat) : Prop :=
  (∃ args ws ds, node.evs.getLast? = some (.call formal args ws ds false) ∧
    d.dests = ds.map (Place.binding e.frame.act)) ∨
  (∃ p args ws q v vs l, node.evs.getLast? = some (.update p formal args ws) ∧
    l ∈ resolve (stateBeforeLast ctx input node.evs) p ∧
    concretizesB ctx.tc (r.val e.prior e.frame) e.prior.store e.frame.act l q = true ∧
    l.stored ctx.tc (r.val e.prior e.frame) e.prior.store e.frame.act q = true ∧
    e.prior.store.get? q = some v ∧ d.values = v :: vs ∧ d.dests = [q])

/-- The indices supplied to WaitEdge are read at the caller, the last
event, and the linked entry respectively. The resume edge is checked only
at that caller. No waiting or ownership conclusion is assumed. -/
structure Waiting (d : Reading σ c prog r prm src e) (vm : ViewMap) (nodes : NodeMap Point T)
    (bodies : OwnProgram T) (ctx : Ctx T) (input : AState T) where
  fn : Nat
  node : Nat
  formal : Nat
  upper : SuppliedPoint T
  back : Nat
  row : Node T
  caller : nodes e.frame.point = some (fn, node)
  name : vm.name fn = e.fn
  site : vm.node fn node = e.node
  body : bodies[fn]? = some ctx.body
  here : ctx.body.nodes[node]? = some row
  called : vm.name formal = e.written.callee
  declared : bodies[formal]?.isSome = true
  selected : nodes.supplied (.enter d.index) = some upper
  sourceless : nodes (.enter d.index) = none
  first : upper.entry = true
  instanceName : vm.name upper.fn = d.target.name
  installedNames : (bodies[upper.fn]?).map Body.boundNames = some (d.passed.map Prod.fst)
  event : d.WaitingEvent ctx input row formal
  ordinary : e.written.starts = false
  continuation : nodes d.resume = some (fn, back)
  follows : (row.succ.contains back || row.back == some back) = true

/-- The edge a waiting caller records for this entry. -/
def Waiting.edge {d : Reading σ c prog r prm src e} {vm : ViewMap} {nodes : NodeMap Point T}
    {bodies : OwnProgram T} {ctx : Ctx T} {input : AState T} (w : d.Waiting vm nodes bodies ctx input) : WaitEdge :=
  ⟨w.node, w.formal, w.upper.fn⟩

theorem waiting {vm : ViewMap} {nodes : NodeMap Point T}
    {bodies : OwnProgram T} {ctx : Ctx T} {input : AState T}
    (edge : Edge.Eligible c env prog r e) (w : d.Waiting vm nodes bodies ctx input) :
    nodes e.frame.point = some (w.fn, w.edge.node) ∧ vm.name w.edge.formal = e.written.callee ∧
    vm.name w.edge.actual = d.target.name ∧ nodes.functionAt (.enter d.index) = some w.edge.actual ∧
    nodes d.resume = some (w.fn, w.back) ∧
    (w.row.succ.contains w.back || w.row.back == some w.back) = true ∧
    ∃ callers, e.caller.frames = e.frame :: callers ∧
      e.next.strand? e.strand = some { e.caller with steps := e.caller.steps + 1, frames :=
        { point := .enter d.index, act := e.activation, dests := d.dests, origin := e.frame.origin } ::
          { e.frame with point := d.resume } :: callers } := by
  refine ⟨w.caller, w.called, w.instanceName, ?_, w.continuation, w.follows, ?_⟩
  · simp [NodeMap.functionAt, w.sourceless, w.selected, Waiting.edge]
  rcases d.control with ⟨_, act, ran⟩ | ⟨start, _⟩
  · rw [act]
    exact (push edge.1.running ran edge.1.step).2
  · simp [w.ordinary] at start

end Reading

namespace Edge

variable {target : Point → CallSite → String} {ms : Nat → Machine Point} {i : Nat}

/-- In a selected prefix retain the scheduler choice as well as both
machines. Restriction from a standing proof uses only the prefix. -/
def Chosen (ms : Nat → Machine Point) (turn : Nat → StepSource) (i : Nat) (e : Edge T K Point) : Prop :=
  ∃ j < i, e.prior = ms j ∧ e.next = ms (j+1) ∧ turn j = .strand e.strand

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem at_turn {turn : Nat → StepSource} {claim : Edge T K Point → Prop}
    (run : RunTo c env ms i) (all : On c env prog r (fun e => Reaches c env e.next (ms i)) claim) :
    On c env prog r (Chosen ms turn i) claim := by
  apply restrict (on_prefix run all)
  rintro edge ⟨j, lt, a, b, _⟩
  exact ⟨j, lt, a, b⟩

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem at_arrival {m : Machine Point} {claim : Edge T K Point → Prop}
    (all : On c env prog r (fun e => Reaches c env e.next m) claim) :
    On c env prog r (fun e => e.next = m) claim := by
  apply restrict all
  intro edge eq
  rw [eq]
  exact .refl _

end Edge

#print axioms Reading.began
#print axioms Reading.reverse
#print axioms Reading.waiting
#print axioms Reading.started
#print axioms Reading.projected
#print axioms Reading.bound

end Kernel.CallProof.Incoming
