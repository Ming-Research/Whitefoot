module

public import Whitefoot.DescribeProof.ReferentVersions.RunCases
public import Whitefoot.DescribeProof.WaysKept.CallActs
public import Whitefoot.SafetyProof.ArgumentWindows
public import Whitefoot.SafetyProof.EdgeInstallations
public import Whitefoot.SafetyProof.ReaderAnswers
public import Whitefoot.SafetyProof.RunCovered

/-! # Window evidence at the calling turn, before the return -/

@[expose] public section


namespace Kernel.JointInduction.ReaderCalls
open PrefixInduction StateProof DescribeProof ReferentVersions

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {track : ActId → FormalTracking}
  {m : Machine SourcePt} {xs : List (Machine SourcePt)}

/-- Choose the function by its actual row. Only the prefix up to the
argument evaluation is in scope for the reference and act providers. -/
def ArgumentInputs (w : Witness R) (src : SourceProgram) (m : Machine SourcePt)
    (xs : List (Machine SourcePt)) : Prop :=
  ∀ s g, Ready m s g → ∀ strand, m.strand? s = some strand →
    ∀ store events entry given dests resume,
    execRow strand.reach (Code.rowAt (R.code src) g.point g.act) m.store [] =
      .ok store events (.call entry given dests resume) →
    ∀ q before info after st inputs a1 args,
    ArgumentsAt R src m xs s g q before info after st inputs a1 args →
    ∃ fn body known used, FnRow R w src fn body ∧ fn ∈ (R.source src).fns ∧
      (SPt.of g.point).fn = fn.name ∧
      TraceCases R src s g.readAct (SPt.of g.point).fn body.row known used (m :: xs) ∧
      ActsSupport body.row g.readAct st before (R.reading src m xs s g) inputs

/-- The whole argument prefix can only write by consuming a binding.
No indirect write or result from the pending call is needed. -/
theorem argument_support (rules : MeasureRules R src)
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src)
    {s : StrandId} {g : Frame SourcePt} {q : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)} (call : ArgumentsAt R src m xs s g q before info after st inputs a1 args)
    {fn : SourceFn} {body : Body R.BodyTy} (row : FnRow R w src fn body)
    (member : fn ∈ (R.source src).fns) (name : (SPt.of g.point).fn = fn.name)
    (startRow : RowStart (knownOf R src fn) body g.readAct st (R.reading src m xs s g)) :
    ActsSupport body.row g.readAct st before (R.reading src m xs s g) inputs := by
  obtain ⟨listed, formed, _⟩ := call_transfer rules.accepts rules.reads call.into call.state
  refine startRow.support rules.laws formed ?_ ?_
  · intro pre post eq
    rw [eq] at listed
    exact ⟨(known_along_source rules.accepts rules.reads rules.laws member listed name).2,
      row.selected_of_regions rules.accepts rules.reads rules.laws ends entries member listed name⟩
  · intro pre action post eq writes c d out taken x batch given fresh cover one
    have mem : action ∈ before := by
      rw [eq]
      exact List.mem_append_right _ List.mem_cons_self
    have operand := WaysKept.call_operands rules.reads call.into action mem
    have names := listed_names rules.accepts rules.reads rules.laws member name listed action mem
    rw [eq] at listed
    cases action with
    | write root path wk ver =>
      exact ⟨names.2, write_beside rules.accepts rules.reads rules.laws member name listed names.1⟩
    | through => cases operand
    | _ => cases writes

/-- Identify the caller from the state at the source. The installation and
trace evidence concern that frame on this history, including member frames
whose reads belong to the enclosing activation. -/
theorem argumentInputs_of_trace (rules : MeasureRules R src)
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src)
    (atFrame : ∀ s g, Ready m s g → ∀ st inputs,
      R.stateAt src (SPt.of g.point) = some st →
      R.Traced src s g.readAct (m :: xs) (SPt.of g.point) (R.reading src m xs s g) inputs →
      ∀ fn ∈ (R.source src).fns, (SPt.of g.point).fn = fn.name →
      ∃ body, FnRow R w src fn body ∧
        RowStart (knownOf R src fn) body g.readAct st (R.reading src m xs s g) ∧
        TraceCases R src s g.readAct fn.name body.row (knownOf R src fn) (UsedIn R src fn.name) (m :: xs)) :
    ArgumentInputs w src m xs := by
  intro s g ready _ _ _ _ _ _ _ _ _ q before info after st inputs a1 args call
  obtain ⟨_, mem⟩ := Formed.stated_entry rules.reads call.state
  rw [Formed.symbolic_table] at mem
  obtain ⟨fn, member, part⟩ := List.mem_flatMap.1 mem
  have name : (SPt.of g.point).fn = fn.name := Formed.part_named R src rules.reads member _ part
  obtain ⟨body, row, startRow, cases_⟩ := atFrame s g ready st inputs call.state call.traced fn member name
  refine ⟨fn, body, knownOf R src fn, UsedIn R src fn.name, row, member, name, ?_,
    argument_support rules ends entries call row member name startRow⟩
  rw [name]
  exact cases_

/-- Each trace supplies its own installation. The entry node identifies
the same body for the current call and for every earlier trace of its
function, even when the activation number alone would be ambiguous. -/
theorem argumentInputs_on (rules : MeasureRules R src) (sound : DerivesSound (R.setting src) (R.derives src))
    (ex : Execution (R.started src start received) env (m :: xs))
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src)
    (filled : ∀ n later, n :: later <:+ m :: xs → ThroughWritesFilled R src env start n later)
    (begins : ∀ s g, Ready m s g → ∀ ms p a inputs, ms <:+ m :: xs →
      R.Traced src s g.readAct ms p a inputs → ∀ fn ∈ (R.source src).fns, (SPt.of g.point).fn = fn.name → p.fn = fn.name →
      ∃ body, FnRow R w src fn body ∧ ∀ st, R.stateAt src p = some st →
        RowStart (knownOf R src fn) body g.readAct st a)
    (cuts : ∀ s g, Ready m s g → ∀ fn ∈ (R.source src).fns, (SPt.of g.point).fn = fn.name →
      ∀ body, FnRow R w src fn body →
        RunCuts R src s g.readAct fn.name body.row (knownOf R src fn) (UsedIn R src fn.name) (m :: xs)) :
    ArgumentInputs w src m xs := by
  have know := FormalsApart.runsKnown_of_rules runsCovered acceptedCodeFormed
    rules.accepts rules.reads rules.laws sound
  apply argumentInputs_of_trace rules ends entries
  intro s g ready st inputs state trace fn member name
  obtain ⟨body, row, here⟩ := begins s g ready _ _ _ _ (List.suffix_refl _) trace fn member name name
  refine ⟨body, row, here st state, trace_cases_on know rules.accepts ex ends entries filled row member ?_
    (cuts s g ready fn member name body row)⟩
  intro ms p a prior sub walked named
  obtain ⟨_, other, origin⟩ := begins s g ready ms p a prior sub walked fn member name named
  obtain rfl := row.unique other
  exact origin

#print axioms argumentInputs_on

/-- For a pending call it suffices to supply the entry evidence once,
at the first reading of the calling trace. Other traces used by the
window proof recover the same installation from their history. -/
theorem argumentInputs_of_installation (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src))
    (ex : Execution (R.started src start received) env (m :: xs))
    (none_ : NoneTaken m) (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src)
    (filled : ∀ n later, n :: later <:+ m :: xs → ThroughWritesFilled R src env start n later)
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (earlier : ∀ u ys, u :: ys <:+ xs → ¬ Race u.trace)
    (installed : ∀ s g, Ready m s g → ∀ n ys f e,
      BeganWith R src s g.readAct (m :: xs) (SPt.of g.point) (R.reading src m xs s g) n ys f e →
      ∀ fn ∈ (R.source src).fns, (SPt.of g.point).fn = fn.name →
      f.point = entryOf fn ∧ EntryRowFacts w src fn n.store g.readAct)
    (cuts : ∀ s g, Ready m s g → ∀ fn ∈ (R.source src).fns, (SPt.of g.point).fn = fn.name →
      ∀ body, FnRow R w src fn body →
        RunCuts R src s g.readAct fn.name body.row (knownOf R src fn) (UsedIn R src fn.name) (m :: xs)) :
    ArgumentInputs w src m xs := by
  have know := FormalsApart.runsKnown_of_rules runsCovered acceptedCodeFormed
    rules.accepts rules.reads rules.laws sound
  apply argumentInputs_of_trace rules ends entries
  intro s g ready st inputs state trace fn member name
  obtain ⟨n, ys, f, e, began⟩ := (traced_places know rules.accepts ex trace (List.suffix_refl _)).1
  obtain ⟨point, body, row, apart, elements, copies⟩ :=
    installed s g ready n ys f e began fn member name
  have starts := starts_at_installation know ex none_ rules.accepts formed texts once ends entries
    began member name point row places earlier apart elements copies
  exact ⟨body, row, starts _ _ _ _ (List.suffix_refl _) trace name st state,
    trace_cases_on know rules.accepts ex ends entries filled row member starts
      (cuts s g ready fn member name body row)⟩

#print axioms argumentInputs_of_installation

/-- Once the cases on this history are known, the recorded source run
suffices to obtain the value comparison for every covered argument input.
There is no need for evidence about the outgoing edge at this machine. -/
theorem argument_values (rules : MeasureRules R src) (sound : DerivesSound (R.setting src) (R.derives src))
    {s : StrandId} {g : Frame SourcePt} {q : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)} (call : ArgumentsAt R src m xs s g q before info after st inputs a1 args)
    {row : List RowEntry} {known : List (String × FormalReads)} {used : String → Prop}
    (steps : TraceCases R src s g.readAct (SPt.of g.point).fn row known used (m :: xs))
    (support : ActsSupport row g.readAct st before (R.reading src m xs s g) inputs) :
    ValuesUnder row (fun _ => False) (st.applyAll before) a1 args := by
  have know := FormalsApart.runsKnown_of_rules runsCovered acceptedCodeFormed
    rules.accepts rules.reads rules.laws sound
  have values := steps.traced (alive := fun _ => False) know call.traced (List.suffix_refl _) rfl
    (fun _ _ impossible => False.elim impossible)
  have formed := (call_transfer rules.accepts rules.reads call.into call.state).2.1
  exact support.apply rules.laws (know.states _ _ call.state) formed call.taken (values st call.state)

#print axioms argument_values
#print axioms argumentInputs_of_trace

def FrameWindows (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (xs : List (Machine SourcePt)) (s : StrandId) (g : Frame SourcePt) : Prop :=
    ∀ q before info after st inputs a1 args,
    ArgumentsAt R src m xs s g q before info after st inputs a1 args →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ op, (R.setting src).rowOp info.callee = some op →
    ∀ t ∈ (tableCall (st.applyAll before) info op).targets, ∀ p path,
      t.place v (evalAll (R.setting src) v (st.applyAll before)) = some (p, path) →
      (contentValue (evalAll (R.setting src) v (st.applyAll before)) t.before).bind (·.at? path) =
        ownedAt a1.store p

/-- Store this with the outgoing row, for every valuation compatible
with its argument arrival. No suffix after the call is quantified. -/
def AtArguments (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (xs : List (Machine SourcePt)) : Prop :=
  ∀ s g, Ready m s g → ∀ strand, m.strand? s = some strand →
    ∀ store events entry given dests resume,
    execRow strand.reach (Code.rowAt (R.code src) g.point g.act) m.store [] =
      .ok store events (.call entry given dests resume) →
    FrameWindows R src m xs s g

theorem atArguments (rules : MeasureRules R src) (h : StaticPremises w permits src env start received)
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (past : Before (R.started src start received) env
      (Histories (R.started src start received) env (EdgeFacts R src track)) m)
    (now : EdgeFacts R src track m xs) (argsAt : ArgumentInputs w src m xs) :
    AtArguments R src m xs := by
  intro s g ready strand found store events entry given dests resume ran q before info after st inputs a1 args call
  obtain ⟨_, _, _, _, row, member, name, cases_, support⟩ :=
    argsAt s g ready strand found store events entry given dests resume ran q before info after st inputs a1 args call
  exact argument_windows rules call h.sound ex none_ past now h row member name cases_ support

def RowWindows (R : Reader) (src : SourceProgram) (xs : List (Machine SourcePt)) : Prop :=
  ∀ s act made ys g strand store events entry given dests resume,
    CallRow R src xs s act made ys g strand store events (.call entry given dests resume) →
    FrameWindows R src made ys s g

/-- Match a continuation to the calling machine by its suffix. The
returning machine contributes no evidence about the window contents. -/
theorem windowsAtRow (earlier : ∀ u ys, (u :: ys) <:+ xs → AtArguments R src u ys) :
    RowWindows R src xs := by
  intro s act made ys g strand store events entry given dests resume row
  exact earlier made ys row.before s g row.ready strand row.running store events entry given dests resume row.row

theorem writesAtReturn (before : CallWriteApartBefore R src env start m xs)
    (after : CallWriteApartAfter R src env start m xs) : CallWriteApart R src env start m xs := by
  intro s f ready arrives made ys g strand store events c row q pre info post st inputs a1 args call v hv cover
  exact ⟨before s f ready arrives made ys g strand store events c row q pre info post st inputs a1 args call v hv cover,
    after s f ready arrives made ys g strand store events c row q pre info post st inputs a1 args call v hv cover⟩

#print axioms atArguments
#print axioms windowsAtRow

end Kernel.JointInduction.ReaderCalls

namespace Kernel.SafetyAssembly.Input

open DescribeProof ReferentVersions StateProof JointInduction.ReaderCalls

theorem Initial.installed_on {R : Reader} {i : Input R} {d : Reading R}
    (initial : i.Initial d) {m : Event} {xs : Path} {read : Event → Store}
    (ex : Execution i.code i.env (m :: xs)) (none_ : NoneTaken m) (past : i.Past d read m)
    (views : letI := R.bodyTypes i.src;
      ViewsAgree (R.cells i.src) (R.answers i.src) (R.bodies i.src) (R.functions i.src)
        (R.nodeStates i.src) d.views)
    (formed : SitesFormed (R.code i.src))
    (texts : ReaderTexts (R.code i.src).base.params (R.code i.src).base.source)
    (once : (R.typing i.src).SettlesAsRows (R.code i.src).base.params (R.code i.src).base.source)
    (reads : R.Reads i.src) (laws : StateLaws (R.setting i.src))
    (sound : DerivesSound (R.setting i.src) (R.derives i.src))
    (places : RowsNameTheirPlaces (P := SourcePt) i.code i.env)
    (plain : i.Plain m xs) (members : i.MemberEntryRows d xs)
    (decls : DeclarationsAgree R i.src)
    (listed : ∀ pt k j, d.nodes pt = some (k, j) → k < (R.bodies i.src).length)
    (nodes : ∀ n u ys, n :: u :: ys <:+ m :: xs → (i.real d).run.EntryNodes n)
    (compared : ∀ u ys, u :: ys <:+ xs → ∀ {s st h rest store events ctl entry args},
      RanRow i.code u s st h rest store events ctl → Compares ctl entry args →
      ∀ k b, d.nodes entry = some (k, 0) → (R.bodies i.src)[k]? = some b → PassedRowsApart b args)
    {s : StrandId} {act : ActId} {p e : SPt} {a : ArrivalAt (R.setting i.src)}
    {n : Event} {prior : Path} {f : Frame SourcePt}
    (began : BeganWith R i.src s act (m :: xs) p a n prior f e)
    {fn : SourceFn} (member : fn ∈ (R.source i.src).fns) (name : p.fn = fn.name) :
    f.point = entryOf fn ∧ EntryRowFacts d.witness i.src fn n.store act := by
  have earlier := Past.earlier_race_free past ex
  cases prior with
  | nil => exact initial.installed views reads ex began member name
  | cons u ys =>
    obtain ⟨role, own, _⟩ := first_outside (start := i.start) (received := i.base.entry.2.formed)
      ex none_ i.accepts formed texts once places earlier began
    have sub : u :: ys <:+ xs := by
      rcases List.suffix_cons_iff.mp began.sub with eq | shorter
      · rw [(List.cons.inj eq).2]
        exact List.suffix_refl _
      exact (List.suffix_cons _ _).trans shorter
    have know := FormalsApart.runsKnown_of_rules runsCovered acceptedCodeFormed i.accepts reads laws sound
    have settle := siteCode_rowsSettle (c := i.code) i.accepts.contexts formed
      (sitesFollow_of_formed formed) texts once
    have step := first_installed_on (R := R) (src := i.src) (start := i.start)
      (received := i.base.entry.2.formed) settle ⟨R.typing i.src, i.accepts.contexts, texts, once⟩
      (execution_suffix _ _ _ ex began.sub) (noneTaken_suffix _ _ _ _ ex none_ began.sub)
      began.ready role began.first
    have bound : ∃ v zs k st h rest store events ctl args, v :: zs <:+ u :: ys ∧
        RanRow i.code v k st h rest store events ctl ∧ EntryRows.Entering ctl f.point args ∧
        ∀ x, n.store.root? (.binding f.act x) = (bindArgs store f.act args).root? (.binding f.act x) := by
      rcases step with direct | ⟨_, _, path⟩
      · cases direct with
        | call row stored _ => exact ⟨_, _, _, _, _, _, _, _, _, _, List.suffix_refl _, row,
            .inl ⟨_, _, rfl⟩, fun x => by rw [stored]⟩
        | start row stored _ => exact ⟨_, _, _, _, _, _, _, _, _, _, List.suffix_refl _, row,
            .inr (.inl ⟨_, _, _, rfl⟩), fun x => by rw [stored]⟩
      have run := execution_suffix _ n (u :: ys) ex began.sub
      obtain ⟨⟨source, taken⟩, before⟩ := execution_tail run
      have rows := places u n source (newest_reached before) (earlier u ys sub) taken
      obtain ⟨_, _, _, _, _, _, _, _, _, within, row, stored, _⟩ :=
        clearing_bindings path run began.ready.1 rows
      exact ⟨_, _, _, _, _, _, _, _, _, _, within, row, .inr (.inr ⟨_, rfl⟩), stored⟩
    obtain ⟨v, zs, _, _, _, _, _, _, _, _, within, row, enters, stored⟩ := bound
    have part := within.trans sub
    obtain ⟨_, _, _, real⟩ := Past.entering_row past ex plain members part row enters
    have point := Past.entered_function past ex plain know formed settle decls part row enters member
      (began.fn.symm.trans name)
    rw [point] at enters
    refine ⟨point, ?_⟩
    rw [← own]
    refine installed_of_frame (w := d.witness) (src := i.src) (m := n)
      views initial.program initial.names enters real stored ?_
    intro k node
    rw [← point] at node
    have inside := listed _ _ _ node
    let b := (R.bodies i.src)[k]
    have code : (R.bodies i.src)[k]? = some b := List.getElem?_eq_getElem inside
    obtain ⟨live, st, found, _, empty, mode, rest, frames⟩ := began.ready
    refine ⟨b, code, nodes n u ys began.sub live found empty mode frames node code, ?_⟩
    intro passes
    rw [← point] at passes
    exact compared v zs part row passes k b node code

/-- Each trace on this one history uses the row of its installation.
Keep the body for the argument and return proofs, even after choosing
the shared tracking function. -/
def HistoryRows {R : Reader} (w : Witness R) (src : SourceProgram)
    (history : List (Machine SourcePt)) (track : ActId → FormalTracking) : Prop :=
  ∀ s act ms p a inputs, ms <:+ history → R.Traced src s act ms p a inputs →
    ∀ st, R.stateAt src p = some st →
    ∃ fn body, fn ∈ (R.source src).fns ∧ p.fn = fn.name ∧ FnRow R w src fn body ∧
      track act = ⟨body.row, knownOf R src fn, UsedIn R src fn.name⟩ ∧
      RowStart (knownOf R src fn) body act st a ∧
      TraceCases R src s act fn.name body.row (knownOf R src fn) (UsedIn R src fn.name) history ∧
      RunCuts R src s act fn.name body.row (knownOf R src fn) (UsedIn R src fn.name) history

theorem HistoryRows.arguments {R : Reader} {src : SourceProgram} {w : Witness R}
    {history : Path} {track : ActId → FormalTracking} (rows : HistoryRows w src history track)
    (rules : MeasureRules R src)
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src) {m : Event} {xs : Path} (sub : m :: xs <:+ history) :
    ArgumentInputs w src m xs := by
  apply argumentInputs_of_trace rules ends entries
  intro s g _ st inputs state trace fn member name
  obtain ⟨other, body, mem, named, row, _, start, steps, _⟩ := rows _ _ _ _ _ _ sub trace st state
  obtain rfl := Formed.function_same rules.reads mem member (named.symm.trans name)
  refine ⟨body, row, start, ?_⟩
  exact {
    params := fun ms p a prior within => steps.params ms p a prior (within.trans sub)
    acts := fun ms p a prior within => steps.acts ms p a prior (within.trans sub)
    settled := fun ms p a prior b within => steps.settled ms p a prior b (within.trans sub)
    header := fun L ms p a prior within => steps.header L ms p a prior (within.trans sub)
    returned := fun ms p a prior within => steps.returned ms p a prior (within.trans sub)
  }

theorem Initial.history_rows {R : Reader} {i : Input R} {d : Reading R}
    (initial : i.Initial d) {m : Event} {xs : Path} {read : Event → Store}
    (ex : Execution i.code i.env (m :: xs)) (none_ : NoneTaken m) (past : i.Past d read m)
    (views : letI := R.bodyTypes i.src;
      ViewsAgree (R.cells i.src) (R.answers i.src) (R.bodies i.src) (R.functions i.src)
        (R.nodeStates i.src) d.views)
    (formed : SitesFormed (R.code i.src))
    (texts : ReaderTexts (R.code i.src).base.params (R.code i.src).base.source)
    (once : (R.typing i.src).SettlesAsRows (R.code i.src).base.params (R.code i.src).base.source)
    (reads : R.Reads i.src) (laws : StateLaws (R.setting i.src))
    (sound : DerivesSound (R.setting i.src) (R.derives i.src))
    (places : RowsNameTheirPlaces (P := SourcePt) i.code i.env)
    (ends : RegionReads.AllSelectionsEnd (R.setting i.src) ((R.symbolic i.src).transfers (R.derives i.src)))
    (entries : EntryRowsListed d.witness i.src)
    (filled : ∀ n later, n :: later <:+ m :: xs → ThroughWritesFilled R i.src i.env i.start n later)
    (plain : i.Plain m xs) (members : i.MemberEntryRows d xs)
    (decls : DeclarationsAgree R i.src)
    (listed : ∀ pt k j, d.nodes pt = some (k, j) → k < (R.bodies i.src).length)
    (nodes : ∀ n u ys, n :: u :: ys <:+ m :: xs → (i.real d).run.EntryNodes n)
    (compared : ∀ u ys, u :: ys <:+ xs → ∀ {s st h rest store events ctl entry args},
      RanRow i.code u s st h rest store events ctl → Compares ctl entry args →
      ∀ k b, d.nodes entry = some (k, 0) → (R.bodies i.src)[k]? = some b → PassedRowsApart b args)
    (cuts : ∀ s act ms p a inputs, ms <:+ m :: xs → R.Traced i.src s act ms p a inputs →
      ∀ fn ∈ (R.source i.src).fns, p.fn = fn.name → ∀ body, FnRow R d.witness i.src fn body →
        RunCuts R i.src s act fn.name body.row (knownOf R i.src fn) (UsedIn R i.src fn.name) (m :: xs)) :
    ∃ track, TracksHistory R d.witness i.src (m :: xs) track ∧
      HistoryRows d.witness i.src (m :: xs) track := by
  have know := FormalsApart.runsKnown_of_rules runsCovered acceptedCodeFormed i.accepts reads laws sound
  obtain ⟨track, tracks⟩ := tracking i d formed texts once reads laws sound ex none_
  refine ⟨track, tracks, ?_⟩
  intro s act ms p a inputs sub trace st state
  obtain ⟨_, mem⟩ := Formed.stated_entry reads state
  rw [Formed.symbolic_table] at mem
  obtain ⟨fn, member, part⟩ := List.mem_flatMap.mp mem
  have name : p.fn = fn.name := Formed.part_named R i.src reads member _ part
  obtain ⟨_, _, _, _, began⟩ := (traced_places know i.accepts ex trace sub).1
  obtain ⟨point, body, row, apart, elements, copies⟩ :=
    initial.installed_on ex none_ past views formed texts once reads laws sound places
      plain members decls listed nodes compared began member name
  have starts := starts_at_installation know ex none_ i.accepts formed texts once ends entries
    began member name point row places (Past.earlier_race_free past ex) apart elements copies
  have localCuts := cuts s act ms p a inputs sub trace fn member name body row
  exact ⟨fn, body, member, name, row, tracks s act ms p a inputs sub trace fn member name body row,
    starts ms p a inputs sub trace name st state,
    trace_cases_on know i.accepts ex ends entries filled row member starts localCuts, localCuts⟩

#print axioms Initial.history_rows
#print axioms HistoryRows.arguments

/-- At the local edge input the program entry needs no incoming row.
For later first readings ask only about the step that actually entered
the function. No argument of the pending call has to return. -/
theorem Initial.argumentInputs {R : Reader} {i : Input R} {d : Reading R}
    (initial : i.Initial d) {m : Event} {xs : Path} {read : Event → Store}
    (ex : Execution i.code i.env (m :: xs)) (none_ : NoneTaken m) (past : i.Past d read m)
    (views : letI := R.bodyTypes i.src;
      ViewsAgree (R.cells i.src) (R.answers i.src) (R.bodies i.src) (R.functions i.src)
        (R.nodeStates i.src) d.views)
    (formed : SitesFormed (R.code i.src))
    (texts : ReaderTexts (R.code i.src).base.params (R.code i.src).base.source)
    (once : (R.typing i.src).SettlesAsRows (R.code i.src).base.params (R.code i.src).base.source)
    (reads : R.Reads i.src) (laws : StateLaws (R.setting i.src))
    (sound : DerivesSound (R.setting i.src) (R.derives i.src))
    (places : RowsNameTheirPlaces (P := SourcePt) i.code i.env)
    (ends : RegionReads.AllSelectionsEnd (R.setting i.src) ((R.symbolic i.src).transfers (R.derives i.src)))
    (entries : EntryRowsListed d.witness i.src)
    (filled : ∀ n later, n :: later <:+ m :: xs → ThroughWritesFilled R i.src i.env i.start n later)
    (plain : i.Plain m xs) (members : i.MemberEntryRows d xs)
    (decls : DeclarationsAgree R i.src)
    (listed : ∀ pt k j, d.nodes pt = some (k, j) → k < (R.bodies i.src).length)
    (nodes : ∀ n u ys, n :: u :: ys <:+ m :: xs → (i.real d).run.EntryNodes n)
    (compared : ∀ u ys, u :: ys <:+ xs → ∀ {s st h rest store events ctl entry args},
      RanRow i.code u s st h rest store events ctl → Compares ctl entry args →
      ∀ k b, d.nodes entry = some (k, 0) → (R.bodies i.src)[k]? = some b → PassedRowsApart b args)
    (cuts : ∀ s g, Ready m s g → ∀ fn ∈ (R.source i.src).fns, (SPt.of g.point).fn = fn.name →
      ∀ body, FnRow R d.witness i.src fn body →
        RunCuts R i.src s g.readAct fn.name body.row (knownOf R i.src fn) (UsedIn R i.src fn.name) (m :: xs)) :
    ArgumentInputs d.witness i.src m xs := by
  have earlier := Past.earlier_race_free past ex
  refine argumentInputs_of_installation (start := i.start) (received := i.base.entry.2.formed)
    ⟨i.accepts, reads, laws⟩ sound ex none_ formed texts once ends entries filled places earlier ?_ cuts
  intro s g _ n prior f e began fn member name
  exact initial.installed_on ex none_ past views formed texts once reads laws sound places
    plain members decls listed nodes compared began member name

#print axioms Initial.argumentInputs

end Kernel.SafetyAssembly.Input
