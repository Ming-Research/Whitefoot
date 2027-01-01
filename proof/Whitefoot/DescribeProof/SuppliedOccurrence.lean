module

public import Whitefoot.DescribeProof.EntryArguments
public import Whitefoot.SuppliedRows

/-! # One supplied entry, independently of the realization of other rows -/

@[expose] public section


namespace Kernel.DescribeProof.EntryArguments

open StateProof RootsLive _root_.Kernel.DescribeProof.Formed EntryRows

variable {R : Reader} {src : SourceProgram} {w : Witness R} {env : Env}
  {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
  {earlier : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {sig : EntrySig (R.setting src)}

/-- Local input from the entry history and the two views. The caller
node, token, execution and installation share the very same row. -/
structure Incoming (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (m made : Machine SourcePt) (earlier : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (sig : EntrySig (R.setting src)) where
  sid : StrandId
  g : Frame SourcePt
  strand : Strand SourcePt
  store : Store
  events : List RowEvent
  c : Control SourcePt
  args : List (String × Held)
  st : State (R.setting src)
  before : List (Act (R.setting src))
  info : CallInfo (R.setting src)
  inputs : SValuation → Prop
  a1 : ArrivalAt (R.setting src)
  values : SValuation → Prop
  row : EntryRows.PassedTo R src made earlier sid g strand store events c f.point args st before info inputs a1 values
  step : stepBy (R.started src start received) env made sid = some m
  ready : Ready m s f
  arrives : Reader.Arrives (m :: made :: earlier) s f
  first : R.lastPoint src (made :: earlier) s f = none
  read : f.readAct = f.act
  bound : EntryRows.Bound m store f.act args
  caller : g.point.caller = none
  k : Nat
  j : Nat
  location : w.nodeOf.node g.point = some (k, j)
  mapped : (R.layout src).site g.point = some (w.views.name k, w.views.node k j)
  b : Body R.BodyTy
  n : Node R.BodyTy
  e : Ev R.BodyTy
  body : (R.bodies src)[k]? = some b
  node : b.nodes[j]? = some n
  last : n.evs.getLast? = some e
  initial : AState R.BodyTy
  analysis : ((analyzeBody (R.cells src) (R.answers src k) b).pass.ins[j]?).bind id = some initial
  site : CallSite
  starts : Bool
  kind : if starts then
      (match e with | .start .. => True | _ => False) ∧
        ∃ dest next walk, c = .start f.point args dest next walk
    else substitutesRow e = true ∧ ∃ dests resume, c = .call f.point args dests resume
  offset : Nat
  path : List String
  t : CallTarget
  token : EntryCalls.AtToken (R.params src) (R.source src) g.point offset path
  lookup : (R.params src).target g.point.fn offset = some t
  selected : t.kind = .supplied f.point
  named : info.callee = t.name
  entry : (R.layout src).entry t.name = some f.point
  mark : (R.layout src).supplied f.point = some t.name
  declaration : ∃ ty written, R.declaration src t.name = some (sig, ty, written)
  actual : Boundary R.BodyTy R.Clause
  formal : Boundary R.BodyTy R.Clause
  implementation : boundaryOf (R.functions src) t.name = some actual
  signature : boundaryOf (R.functions src) site.callee = some formal
  binding : letI := R.bodyTypes src
            SuppliedBinding (((R.params src).formal g.point.fn offset).map (·.name)) t.name site actual formal
  operands : List Held
  resolver : String → OverlapAt R.BodyTy
  checked : letI := R.bodyTypes src
            let ctx : Ctx R.BodyTy :=
              { tc := R.cells src, pr := R.answers src k, body := b, node := j, counted := countedAt b j }
            let atEvent := n.evs.dropLast.foldl (fun a ev => (evStep ctx a ev).1) initial
            suppliedAt (σ := R.setting src) (R.cells src) (R.bodies src) (R.functions src)
              (R.nodeStates src) w.views resolver k j (R.answers src k) atEvent site (R.params src)
              g.point offset (fun x => (R.declaration src x).map Prod.fst) f.point starts
              operands args m.store f.act = true

/-- The selected instance binds exactly the operand vector supplied to
the executed row, in the fresh activation. -/
theorem Incoming.installed (a : Incoming w src env start received m made earlier s f sig) :
    (∃ xs, passArgs a.t.params a.operands = .ok xs ∧ a.args = boundArgs a.t.referenceParams xs) ∧
    ∀ x h, (x, h) ∈ a.args → m.store.root? (.binding f.act x) = some h := by
  have ok := a.checked
  simp only [suppliedAt, a.lookup, Option.any_some, Bool.and_eq_true] at ok
  have binds := ok.1.2
  constructor
  · unfold installedArgs at binds
    cases eq : passArgs a.t.params a.operands with
    | error why => rw [eq] at binds; cases binds
    | ok xs =>
      rw [eq] at binds
      exact ⟨xs, rfl, of_decide_eq_true (Bool.and_eq_true_iff.mp binds).1⟩
  · intro x h mem
    rw [a.bound.stored]
    exact bindArgs_lookup a.store f.act a.args a.bound.distinct mem

/-- A call or update records the declaration's writes and includes the
writes of the implementation. -/
theorem Incoming.writes (a : Incoming w src env start received m made earlier s f sig)
    (call : a.starts = false) :
    ∃ sub ws row, a.e.calledRow (R.bodies src) = some (sub, ws) ∧
      a.e.declaredEffects (R.bodies src) a.n.formalRow = some row ∧
      (ws.all ((substitutedWrites row).contains ·) = true ∧
        (substitutedWrites row).all (ws.contains ·) = true) ∧
      writesCoveredBy sub row = true := by
  letI := R.bodyTypes src
  have ok := a.checked
  simp only [suppliedAt, Bool.and_eq_true] at ok
  apply event_writes ok.1.1.1.1.1.2 a.body a.node a.last
  have kind := a.kind
  rw [ite_eq_right (by simp [call])] at kind
  exact kind.1

private theorem empty_of_valueRow {T K : Type} [TypeSys T] {b : Boundary T K}
    (h : valueRow b = true) : b.row = [] := by
  obtain ⟨all, formed⟩ := Bool.and_eq_true_iff.mp h
  exact start_row_empty (fun p hp => by simpa using List.all_eq_true.mp all p hp)
    (Option.isNone_iff_eq_none.mp formed)

/-- The start passes its values in order. Neither declaration contributes
a reference effect, even when the two declarations have different names. -/
theorem Incoming.started (a : Incoming w src env start received m made earlier s f sig)
    (launch : a.starts = true) :
    a.args.map Prod.snd = a.operands ∧ (∀ h ∈ a.operands, h.targets = none) ∧
    a.actual.row = [] ∧ a.formal.row = [] := by
  letI := R.bodyTypes src
  have ok := a.checked
  simp only [suppliedAt, Bool.and_eq_true] at ok
  have values := ok.2
  have rows := ok.1.1.2
  have marked := of_decide_eq_true ok.1.1.1.2
  simp only [launch, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at values
  simp only [suppliedSelection, marked, launch, Bool.not_true, Bool.false_or, a.lookup, Option.any_some,
    a.implementation, a.signature, Bool.and_eq_true] at rows
  exact ⟨values.1, fun h hh => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp values.2 h hh),
    empty_of_valueRow rows.2.1, empty_of_valueRow rows.2.2⟩

/-- The local reading is required only after obtaining the actual ordered
parameters and captures. It does not assert either store equality. -/
def Incoming.Reading (a : Incoming w src env start received m made earlier s f sig) : Prop :=
  letI := R.bodyTypes src
  let fn := w.views.name a.k
  let i := w.views.node a.k a.j
  ∀ params : List (RootEntry (R.setting src).toRelSetting),
    sig.params = params.map (fun e => (e.name, e.ty, ((R.setting src).referent e.ty).isSome)) →
    (∀ e ∈ params, (e.name, e.held) ∈ a.args) → Captures sig made.store params →
    ∃ tyOf resolve, CallReading (R.source src) (R.stateParams src) tyOf (R.functions src) ∧
      SuppliedRegions sig tyOf a.actual { R.nodeStates src fn i with resolve := resolve } ∧
      ReadAt (w.realization src) made a.g fn i a.site a.actual a.formal sig tyOf
        { R.nodeStates src fn i with resolve := resolve } params

/-- Before any entry clause is read, use the caller's prefix and the local
conclusion of RowsPassArguments. No realization identifying the two names
or running-frame premise for a supplied point occurs here. -/
theorem Incoming.apart (a : Incoming w src env start received m made earlier s f sig)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (ex : Execution (R.started src start received) env (m :: made :: earlier))
    (passes : RowPassesArguments R src env start made earlier)
    (prior : R.Described src env start (made :: earlier))
    (valid : sig.formed = true) (order : a.info.sig.params = sig.params)
    (plain : ∀ x ty mode, (x, ty, mode) ∈ sig.params → referentBinding x = none)
    (lawful : LawfulCells (R.nodeStates src (w.views.name a.k) (w.views.node a.k a.j)).tc)
    (judged : letI := R.bodyTypes src
              ArgumentsApart (w.realization src) made a.g (w.views.name a.k) (w.views.node a.k a.j)
                a.site a.formal a.args)
    (reading : a.Reading) :
    let arrival := R.reading src m (made :: earlier) s f
    comparedApart (R.setting src) sig arrival.entry (entryFrame (R.setting src) sig arrival).roots = true := by
  letI := R.bodyTypes src
  by_cases values : ∀ x ty, (x, ty, true) ∉ sig.params
  · dsimp only
    unfold comparedApart
    rw [values_only values]
    rfl
  have row := a.row
  have gives := passes prior a.sid a.g a.strand row.ready row.found a.st a.before a.info a.inputs row.state
    row.owed row.traced a.store a.events a.c f.point a.args row.ran row.enters a.a1 a.values row.taken
  obtain ⟨v, hv, cov⟩ := row.covers
  obtain ⟨params, ordered, mem⟩ : ∃ params, ReturnArgs (R.setting src) (a.st.applyAll a.before) a.info v params ∧
      ∀ e ∈ params, (e.name, e.held) ∈ a.args := by
    have taken := row.taken.2.2.2.2.2
    rcases row.enters with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, eq⟩ <;> rw [eq] at taken <;> exact taken v hv cov
  have keeps : ∀ rel, a.c ≠ .tail f.point a.args rel := by
    intro rel eq
    have kind := a.kind
    split at kind
    · obtain ⟨_, _, _, _, is⟩ := kind
      cases is.symm.trans eq
    · obtain ⟨_, _, _, is⟩ := kind
      cases is.symm.trans eq
  obtain ⟨_, whole⟩ := reference_operands accepts reads row keeps a.caller hv cov ordered (by rwa [order])
  have signed : R.SignatureOf src f.point a.info.callee sig := by
    rw [a.named]
    obtain ⟨ty, written, decl⟩ := a.declaration
    exact .inr ⟨ty, written, a.entry, a.mark, decl⟩
  have acts := transfers_formed R src accepts reads _ _ _ (owed_transfer reads row.owed row.state)
  obtain ⟨captures, moves, installed⟩ := supplied_stores reads ex a.arrives a.first a.read a.bound
    signed order plain (owed_formed accepts row.owed row.state) rfl row.given acts whole row.taken.1
    gives hv cov ordered mem
  have orderedParams : sig.params = params.map
      (fun e => (e.name, e.ty, ((R.setting src).referent e.ty).isSome)) := by
    rw [← order]
    simp only [CallInfo.sig, ← ordered.1, List.map_map, Function.comp_def]
  obtain ⟨tr, res, _, regions, read⟩ := reading params orderedParams mem captures
  exact read_installed_of_laws (arrival := R.reading src m (made :: earlier) s f) (evaluated := a.a1.store)
    (o := { R.nodeStates src (w.views.name a.k) (w.views.node a.k a.j) with resolve := res })
    (params := params) laws lawful valid regions captures judged read moves installed

end Kernel.DescribeProof.EntryArguments
