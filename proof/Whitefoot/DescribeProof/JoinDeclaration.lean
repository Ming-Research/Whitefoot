module

public import Whitefoot.DescribeProof.CallWay
public import Whitefoot.DescribeProof.JoinStore
public import Whitefoot.DescribeProof.JoinWrite
public import Whitefoot.DescribeProof.ResultDeclaration

/-!
# Declaring the result at the end of a wait (part L8, #2187)

The arrival keeps the store from the start of the wait except at the
result binding. Other strands can have changed the machine's store.
Agreement on the caller's readable roots suffices for the declaration,
including every place a still valid reference selects.
-/

@[expose] public section


namespace Kernel.DescribeProof.Arrivals

open StateProof StateProof.Extend FormsProof StrandLocal ResultDeclaration

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ}

/-- As a started call passes only values,
its continuation adds nodes and facts but changes no version. -/
theorem join_quiet (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (refs : info.refs = []) : QuietWF st (callContinuation σ st info) := by
  have q := callContinuation_quiet laws (wellFormed_iff.1 wf) formed
  have same : callValued σ st info = st := by
    cases body : σ.rowOp info.callee <;>
      simp [callValued, body, callWritten, InPlaceCalls.writes_none refs, InPlaceCalls.windows_none refs]
  rw [same] at q
  exact q

/-- A reference the caller still holds was already there before the
owned result was written. -/
private theorem previous_ref {Z : Root → Prop} {u v : Store} {r : Root} {value : Owned}
    (same : SameOn Z (u.setRoot r (some (.owned value))) v)
    {p : Place} (reads : Z p.root) {h : Held} (there : v.get? p = some h)
    (refers : h.targets.isNone = false) : u.get? p = some h := by
  have before : (u.setRoot r (some (.owned value))).get? p = some h := (same.get? p.path reads).symm.trans there
  by_cases eq : p.root = r
  · have held := (OwnWriteHistory.holds_whole before refers).2
    rw [eq, Store.root?_setRoot_self] at held
    cases held
    cases refers
  · rw [Store.get?_setRoot_other _ _ eq] at before
    exact before

variable {R : Reader} {src : SourceProgram} {m made : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}

/-- The caller's roots and valid references before the wait. -/
structure JoinPlaces (R : Reader) (src : SourceProgram) (made : Machine SourcePt) (earlier : List (Machine SourcePt))
    (s : StrandId) (g : Frame SourcePt) (Z : Root → Prop) (st : State (R.setting src)) (root : String) : Prop where
  fresh : (∀ r ∈ st.roots, r.1 ≠ root) →
    FreshPlacement st (R.reading src made earlier s g) (.binding g.readAct root)
  placed : ∀ r ∈ st.roots, ∀ p, (R.reading src made earlier s g).place r.1 = some p → Z p.root
  refs : RefsLast st g.readAct made.trace (R.reading src made earlier s g)
  within : ∀ x held, made.store.get? (Place.binding g.readAct x) = some held →
    refValid made.trace (.binding g.readAct x) = true → ∀ q ∈ held.places, Z q.root

/-- The jump out of a join site and a further join both start without
reading a hidden value. -/
theorem join_slots (plain : f.point.caller = none) (phase : f.point.phase = 5 ∨ f.point.phase = 6) :
    hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) f.point f.act)
      f.point f.readAct = [] := by
  refine SitePlaces.no_slots_early (by omega) ?_
  show FirstReads.Begins _ ((R.code src).rowAt f.point f.act)
  have noSite : (R.code src).siteAt f.point = none := by
    cases site : (R.code src).siteAt f.point with
    | none => rfl
    | some z =>
      have at_ := List.find?_some site
      cases form : z.form <;> simp [form, plain] at at_
      omega
  have header : (f.point.phase == 2) = false ∧ (f.point.phase == loopLaunchPhase) = false ∧ (f.point.phase == runLeavePhase) = false := by
    rcases phase with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl⟩
  simp only [SiteCode.rowAt, noSite, plain, SiteTargets.plainRow_source header.1 header.2.1 header.2.2]
  exact FirstReads.phase_begins plain (by omega) _

/-- Both a body and a join deliver one owned result this way. Only
references in the state before the declaration matter to its history. -/
theorem declare_return {hist : History → σ.History} (trace : ReadsTrace σ hist)
    (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    {a1 a : ArrivalAt σ} {args : SValuation → Prop} {x root ver : String}
    {act : ActId} {t t' : History} {Z : Root → Prop} {result : RootEntry σ.toRelSetting} {value : Owned}
    (decl : (Act.declare x root info.result ver : Act σ).formedIn (callContinuation σ st info) = true)
    (typed : ResultEntry σ info result) (held : result.held = .owned value)
    (place : a.place root = some (.binding act root))
    (fresh : FreshPlacement (callContinuation σ st info) a (.binding act root))
    (history : a.history = hist t) (write : JoinWrite Z t t' (Place.binding act root))
    (last : RefsLast (callContinuation σ st info) act t a) (own : ∀ y, Z (.binding act y))
    (within : ∀ r ∈ (callContinuation σ st info).roots, ∀ h, a.store.get? (Place.binding act r.1) = some h →
      refValid t (.binding act r.1) = true → ∀ q ∈ h.places, Z q.root) :
    let b := { a with store := a.store.setRoot (.binding act root) (some (.owned value)), history := hist t', saved := none }
    let S := callContinuation σ st info
    let d : Act σ := .declare x root info.result ver
    let prior := FromCall st info a1 a result.held args
    a.sameBut b ∧ ActsTaken σ S [d] a b prior (FromAct S d a b prior) := by
  intro b S d prior
  let p := Place.binding act root
  have put : a.store.put p (some result.held) = some b.store := by rw [held]; rfl
  have alike : a.sameBut b := ⟨rfl, rfl, rfl, OwnWriteTaken.kept_constants put rfl⟩
  refine ⟨alike, take_result laws wf formed decl typed place fresh put alike rfl ?_⟩
  rw [held]
  exact write.history trace history rfl last own within value

theorem join_declaration (accepts : R.Accepts src) (reads : R.Reads src) (known : CodeKnown R src)
    (trace : ReadsTrace (R.setting src) (R.history src)) (logged : ExitHistory.Logged m.store m.trace)
    (own : g.readAct = f.readAct) (mine : g.readAct.1 = s)
    {x ver : String} {q : SPt} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    {inputs : SValuation → Prop}
    (at_ : ArgumentsAt R src made earlier s g q [] info
      [.declare x (binderName x g.point.pos) info.result ver] st inputs (R.reading src made earlier s g) inputs)
    (follows : VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
      (R.reading src made earlier s g) inputs)
    (refs : info.refs = [])
    {result : RootEntry (R.setting src).toRelSetting} (typed : ResultEntry (R.setting src) info result)
    {value : Owned} (held : result.held = .owned value) {holding : List ObjId}
    (same : SameOn (Readable ActOrder.machine.home s holding)
      (made.store.setRoot (.binding g.readAct (binderName x g.point.pos)) (some (.owned value))) m.store)
    (write : JoinWrite (Readable ActOrder.machine.home s holding) made.trace m.trace (Place.binding g.readAct (binderName x g.point.pos)))
    (plain : f.point.caller = none) (phase : f.point.phase = 5 ∨ f.point.phase = 6)
    (places : JoinPlaces R src made earlier s g (Readable ActOrder.machine.home s holding) st (binderName x g.point.pos)) :
    let a := R.reading src made earlier s g
    let acts : List (Act (R.setting src)) := [.declare x (binderName x g.point.pos) info.result ver]
    let S := callContinuation (R.setting src) st info
    ∃ b out, ActsTaken (R.setting src) S acts a b (FromCall st info a a result.held inputs) out ∧
      a.sameBut b ∧ TakenResult R src m prior s f (S.applyAll acts).readMeasures [] b out := by
  intro a acts S
  let root := binderName x g.point.pos
  let d : Act (R.setting src) := .declare x root info.result ver
  let p := Place.binding g.readAct root
  let b : ArrivalAt (R.setting src) :=
    { a with store := made.store.setRoot p.root (some (.owned value)), history := R.history src m.trace, saved := none }
  have wf := known.states _ _ at_.state
  obtain ⟨_, _, formed, decl⟩ := continuation_formed accepts reads known at_
  have decl : (Act.declare x root info.result ver : Act (R.setting src)).formedIn S = true :=
    (Bool.and_eq_true_iff.1 decl).1
  have quiet : QuietWF st S := join_quiet known.laws wf formed refs
  have fresh : FreshPlacement S a p := by
    have new := OwnWriteTaken.declared_new decl
    rw [quiet.1.roots] at new
    unfold FreshPlacement
    rw [quiet.1.roots]
    exact places.fresh new
  have last : RefsLast S g.readAct made.trace a := by
    unfold RefsLast
    rw [quiet.1.roots]
    exact places.refs
  obtain ⟨alike, taken⟩ := declare_return (args := inputs) (a1 := a) (a := a) trace known.laws wf formed
    decl typed held (reading_place (binder_own x g.point.pos)) fresh rfl write last (fun _ => mine)
    (fun r _ => places.within r.1)
  let out := FromAct S d a b (FromCall st info a a result.held inputs)
  refine ⟨b, out, taken, alike, ?_⟩
  have roots : (S.perform d).readMeasures.roots = (root, ver) :: st.roots.filter (·.1 != root) := by
    obtain ⟨_, _, _, roots, _⟩ := declare_state decl
    rw [(readMeasures_kept _).roots, roots, quiet.1.roots]
  have placed : ∀ r ∈ (S.perform d).readMeasures.roots, ∀ z, b.place r.1 = some z → Readable ActOrder.machine.home s holding z.root := by
    rw [roots]
    intro r mem z hz
    rcases List.mem_cons.1 mem with rfl | old
    · have loc : a.place root = some p := reading_place (binder_own _ _)
      obtain rfl := Option.some.inj (loc.symm.trans hz)
      exact mine
    · exact places.placed r (List.mem_filter.1 old).1 z hz
  refine taken_result (S := (S.perform d).readMeasures) (gone := []) (out := out) (b := b)
    trace (fun _ _ => (trace _ _).1) logged same (fun _ => trivial) placed ?_ ?_ (fun _ h => absurd h List.not_mem_nil) ?_ ?_
  · intro r mem z hz h there refers
    have old := previous_ref same (placed r mem z hz) there refers
    rw [roots] at mem
    rw [← own]
    rcases List.mem_cons.1 mem with rfl | oldMem
    · have loc : a.place root = some p := reading_place (binder_own _ _)
      obtain rfl := Option.some.inj (loc.symm.trans hz)
      rfl
    · exact (places.refs r (List.mem_filter.1 oldMem).1 z hz h old refers).1
  · rw [← own]
    intro name h there valid z hz
    have refers : h.targets.isNone = false := by
      cases h with
      | owned _ => cases hz
      | ref | range => rfl
    have old := previous_ref same (p := Place.binding g.readAct name) mine there refers
    have was := write.before (r := .binding g.readAct name) mine valid
    exact places.within name h old was z (List.mem_append_left _ (by cases h <;> exact hz))
  · intro u hu cov
    refine declaration_follows known.laws quiet.2.wellFormed decl ?_ hu cov
    rintro v ⟨⟨u, hu, before, keeps⟩, _⟩ cover
    exact follows_same wf quiet.2.wellFormed quiet.1.adds.nodes quiet.1.roots quiet.1.known keeps
      (follows st at_.state u hu before) cover
  · intro _ _ _
    rw [join_slots (R := R) (src := src) plain phase]
    rfl

end Kernel.DescribeProof.Arrivals
