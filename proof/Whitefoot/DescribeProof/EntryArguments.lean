module

public import Whitefoot.DescribeProof.BoundEntry

/-!
# The arguments a row passes are apart at the entry of the function (part L8, #2165)

`entryArgumentsApart` proves `EntryArgumentsApart`. A caller compares the places the
row and the contract of the function it calls select from the arguments, and finds
them apart where one is written (`comparedApart`). For a signature with only value parameters, `values_only` gives an empty comparison.
For source functions the proof reads reference parameters where the
activation begins, at the node of the function's first point: what chapter 9 says
there of the function's own row holds in that machine's store (`NodeRow`), and
`StateProof.EntryApart.comparedApart_entry` takes it to the places the states compare.

For a supplied function, `incoming` recovers the actual declaration, the
caller's comparison and the arguments it passed. `read_installed` derives
the observations there and transfers the list through evaluation and binding.
A bound call uses the formal comparison and the actual declaration.
The reading owes the types, positions and operand paths at the call.
No site inside the library is used.

What it needs of each reference parameter is its `EntryAt`:

- the row that entered the function gave it a reference to values of its type
  (`passed_meets`), and binds the same reference again under the name chapter 9 reads
  (`entering_copies`);
- the regions of its row and its contract are paths chapter 9 compares
  (`DescribePremises.entries`), where no entry goes on after a selection of many
  elements (`entry_ends`);
- the positions of those regions have one value in both readings, and what it leads to
  has its type (`DescribePremises.entered`).

A position of a requirement that a read gives may have no value. The region then
selects no element, and the requirement says nothing of one [REL-4], so the proof
takes no premise that the read is defined.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.EntryArguments

open StateProof RootsLive _root_.Kernel.DescribeProof.Formed

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits}

open EntryRows

/-- Recover the actual instance from the expression that ran. In particular,
two bindings in one caller need not choose the same instance. -/
theorem supplied_token (accepts : R.Accepts src) (reads : R.Reads src)
    {p entry : SourcePt} (caller : p.caller = none) (outside : ¬ R.InSource src entry)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st)
    {act : ActId} {reach : StrandReach} {store store' : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {args : List (String × Held)}
    (ran : execRow reach (Code.rowAt (R.code src) p act) store [] = .ok store' events ctl)
    (enters : Entering ctl entry args) :
    ∃ offset path t, EntryCalls.AtToken (R.params src) (R.source src) p offset path ∧
      (R.params src).target p.fn offset = some t ∧ t.kind = .supplied entry ∧ t.Binds args := by
  have begins : ¬ BeginsNone 0 ctl := by
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact fun no => no
  obtain ⟨f, hf, named, s, stands, fired⟩ :=
    EntryCalls.row_fired accepts reads caller state (source_begins caller begins ran)
  obtain ⟨_, e, entered, placed⟩ : ∃ marked e,
      Enters (R.params src) (R.source src) f.name marked e entry args ∧
        EntryCalls.Placed (R.params src) (R.source src) f p s e := by
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨e, h, pl⟩ := fired
      exact ⟨false, e, h, pl⟩
    · obtain ⟨e, h, s, rowed, start⟩ := fired
      exact ⟨true, e, h, .inl ⟨s, rowed, start.call⟩⟩
    · obtain ⟨eq, _⟩ := fired
      refine absurd ?_ outside
      show ((R.source src).fn? entry.fn).isSome = true
      rw [eq, (Formed.entry_point f).1]
      exact Option.isSome_iff_exists.2 ⟨f, Formed.found_fn reads hf⟩
  obtain ⟨ck, kids, -, ⟨_, g, -, found, eq⟩ | ⟨_, t, -, inst, kind, binds⟩⟩ := entered
  · exfalso
    apply outside
    show ((R.source src).fn? entry.fn).isSome = true
    rw [eq, (Formed.entry_point g).1]
    exact Option.isSome_iff_exists.2 ⟨g, Formed.found_fn reads (List.mem_of_find?_eq_some found)⟩
  obtain ⟨tok, head, lookup⟩ := Option.bind_eq_some_iff.1 inst
  obtain ⟨c, callee, first⟩ := Option.bind_eq_some_iff.1 head
  exact ⟨tok.start, _, t, ⟨f, s, e, ck, c, tok, by rw [named]; exact Formed.found_fn reads hf,
    stands, placed, kids, callee, first, rfl, rfl⟩, by rw [named]; exact lookup, kind, binds⟩

/-- The current chapter 9 control uses the written name for the entry
lookup, even at a start. This is specific to this realization of the
caller. A reading with distinct formal and actual lookups must use
the refinement proof instead. No node is needed at the marked point. -/
theorem realized_target (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    {pt entry : SourcePt} {act : ActId} {reach : StrandReach} {s store : Store}
    {events : List RowEvent} {ctl : Control SourcePt} {args : List (String × Held)}
    {fn name : String} {i : Nat} {f : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy} {site : CallSite}
    (loc : (R.layout src).site pt = some (fn, i)) (found : (R.functions src).fn? fn = some f)
    (code : f.body = some b) (call : (b.node i).callSite? = some site)
    (ran : execRow reach (Code.rowAt (R.code src) pt act) s [] = .ok store events ctl)
    (enters : Entering ctl entry args) (mark : (R.layout src).supplied entry = some name) :
    site.callee = name := by
  have node := (h.calls.realizes free).1 pt act fn i f b loc found code
  have passed := enters.passes
  unfold NodeRealized at node
  dsimp only at node
  split at node
  · change Code.rowAt (R.code src) pt act = _ at node
    rw [node] at ran
    have bad : (RowResult.stuck whyNormalExit : RowResult SourcePt) = .ok store events ctl := ran
    cases bad
  split at node
  · obtain ⟨_, _, takes⟩ := node
    rw [takes_pass_none takes ran] at passed
    cases passed
  cases n : b.node i with
  | tail =>
    -- A transfer enters a body, and a marked point is of no body.
    rw [n] at node
    obtain ⟨e, _, _, eq, atEntry⟩ := RowEnds.exec node ran
    have point : e = entry := by
      rw [eq] at enters
      rcases enters with ⟨_, _, same⟩ | ⟨_, _, _, same⟩ | ⟨_, same⟩ <;> cases same <;> rfl
    have own : f.name = fn := by simpa using List.find?_some found
    rw [point, own] at atEntry
    obtain ⟨_, placed, _⟩ := h.calls.structural.2.1 _ _ _ entry found code atEntry
    have absent := h.base.supplied.1 entry (by simp [mark])
    cases absent.symm.trans placed
  | call site' _ =>
    rw [n] at node call
    have eq : site' = site := Option.some.inj call
    subst site
    dsimp only at node
    cases lookup : (R.functions src).fn? site'.callee with
    | none => rw [lookup] at node; exact False.elim node
    | some callee =>
      rw [lookup] at node
      cases host : callee.host with
      | true =>
        simp only [host, ite_true] at node
        rcases RowEnds.exec node ran with ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ <;>
          rw [eq] at passed <;> cases passed
      | false =>
        simp only [host, Bool.false_eq_true, ite_false] at node
        obtain ⟨e, bindings, atEntry, ends⟩ := RowEnds.exec node ran
        have eq : e = entry := by
          rcases ends with ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ <;>
            rw [eq] at enters <;>
            rcases enters with ⟨_, _, same⟩ | ⟨_, _, _, same⟩ | ⟨_, same⟩ <;> cases same <;> rfl
        subst e
        cases body : callee.body with
        | none =>
          exact Option.some.inj (((h.base.supplied.2 _ _ lookup body host).1 entry atEntry).symm.trans mark)
        | some body' =>
          obtain ⟨_, placed, _⟩ := h.calls.structural.2.1 _ _ _ entry lookup body atEntry
          have absent := h.base.supplied.1 entry (by simp [mark])
          cases absent.symm.trans placed
  | _ => rw [n] at call; simp [NodeView.callSite?] at call

/-- Operand evidence for the bound case of SuppliedReading. The token,
execution and selected declaration are identified before asking for a
reading. A comparison result is never an input. -/
def BoundReading (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) : Prop :=
  letI := R.bodyTypes src
  ∀ m sid strand fr, NoneTaken m → RunningFrame (R.started src start received) env m sid strand fr →
  ∀ fn i f body site, (R.layout src).site fr.point = some (fn, i) →
    (R.functions src).fn? fn = some f → f.body = some body → (body.node i).callSite? = some site →
  ∀ offset path target, EntryCalls.AtToken (R.params src) (R.source src) fr.point offset path →
    (R.params src).target fr.point.fn offset = some target →
  ∀ entry, target.kind = .supplied entry → (R.layout src).supplied entry = some target.name →
  ∀ sig ty written, R.declaration src target.name = some (sig, ty, written) →
  ∀ actual formal, boundaryOf (R.functions src) target.name = some actual →
    boundaryOf (R.functions src) site.callee = some formal →
    SuppliedBinding path target.name site actual formal → site.callee ≠ target.name →
  ∀ store events args dests resume, target.Binds args →
    execRow strand.reach (Code.rowAt (R.code src) fr.point fr.act) m.store [] =
      .ok store events (.call entry args dests resume) →
  ∀ params : List (RootEntry (R.setting src).toRelSetting),
    sig.params = params.map (fun e => (e.name, e.ty, ((R.setting src).referent e.ty).isSome)) →
    (∀ e ∈ params, (e.name, e.held) ∈ args) → Captures sig m.store params →
    ∃ tyOf resolve, CallReading (R.source src) (R.stateParams src) tyOf (R.functions src) ∧
      SuppliedRegions sig tyOf actual { R.nodeStates src fn i with resolve := resolve } ∧
      ReadAt (w.realization src) m fr fn i site actual formal sig tyOf
        { R.nodeStates src fn i with resolve := resolve } params

/-- The legacy direct realization identifies the static and entered names. -/
theorem directReading (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) :
    BoundReading w src env entryStart received := by
  intro m sid strand fr _ _ fn i f body site loc found code call offset path target _ _
    entry _ mark sig ty written _ actual formal _ _ _ ne store events args dests resume _ ran
  exact absurd (realized_target h free loc found code call ran
    (args := args) (entry := entry) (.inl ⟨dests, resume, rfl⟩) mark) ne

/-- The caller compared the boundary at this occurrence. The entry marker
identifies the declaration of the actual, even at a renamed formal. -/
theorem supplied_comparison (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    (ordered : NoneTaken m) {sid : StrandId} {strand : Strand SourcePt} {fr : Frame SourcePt}
    (running : RunningFrame (R.started src entryStart received) env m sid strand fr)
    (caller : fr.point.caller = none) {entry : SourcePt} (outside : ¬ R.InSource src entry)
    {name : String} (mark : (R.layout src).supplied entry = some name)
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    (decl : R.declaration src name = some (sig, ty, written))
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of fr.point) = some st)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (given : CallEdges.Given (R.stateParams src) before info)
    (owed : (SPt.of fr.point, before, info) ∈ (R.symbolic src).owedCalls)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt} {args : List (String × Held)}
    (ran : execRow strand.reach (Code.rowAt (R.code src) fr.point fr.act) m.store [] = .ok store events ctl)
    (enters : Entering ctl entry args) :
    letI := R.bodyTypes src
    ∃ fn i, ∃ site : CallSite, ∃ actual formal path tyOf resolve,
      (R.layout src).site fr.point = some (fn, i) ∧ info.callee = name ∧
      sig.formed = true ∧ info.sig.params = sig.params ∧
      (∀ x ty mode, (x, ty, mode) ∈ sig.params → referentBinding x = none) ∧
      (∃ offset t, EntryCalls.AtToken (R.params src) (R.source src) fr.point offset path ∧
        (R.params src).target fr.point.fn offset = some t ∧ t.name = name ∧ t.kind = .supplied entry ∧ t.Binds args) ∧
      boundaryOf (R.functions src) name = some actual ∧
      boundaryOf (R.functions src) site.callee = some formal ∧
      SuppliedBinding path name site actual formal ∧
      (∃ f b, (R.functions src).fn? fn = some f ∧ f.body = some b ∧ (b.node i).callSite? = some site) ∧
      SuppliedRegions sig tyOf actual { R.nodeStates src fn i with resolve := resolve } ∧
      (R.nodeStates src fn i).tc = R.cells src ∧
      SuppliedEvaluation w src env entryStart received fr.point entry name fn i site actual sig tyOf
        { R.nodeStates src fn i with resolve := resolve } ∧
      ArgumentsApart (w.realization src) m fr fn i site formal args := by
  letI := R.bodyTypes src
  obtain ⟨offset, path, t, token, lookup, kind, binds⟩ := supplied_token h.accepts h.reads caller outside state ran enters
  obtain ⟨_, _, _, d, foundDecl, symbolic, agrees⟩ := h.declarations fr.point.fn offset t lookup
  obtain rfl : t.name = name := Option.some.inj ((agrees.entered entry kind).2.1.symm.trans mark)
  rw [decl] at foundDecl
  cases foundDecl
  obtain ⟨tyOf, -, read⟩ := h.suppliedRead
  obtain ⟨fn, i, f, body, site, actual, formal, resolve, loc, found, code, call, named, selected, judged,
    binding, cells, regions, evaluation⟩ := read fr.point offset path t token lookup entry kind sig ty written decl before info owed
  have passed : ctl.passed = some args := by
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  obtain ⟨_, declared, -, ctx, -⟩ := given.contract
  rw [named, symbolic] at declared
  cases declared
  have order : info.sig.params = sig.params := by
    show (info.ctx.params.map fun (x, ty) => (x, ty, ((R.setting src).referent ty).isSome)) = sig.params
    rw [ctx, agrees.types, List.map_map]
    conv => rhs; rw [← List.map_id sig.params]
    refine List.map_congr_left fun p hp => ?_
    show (p.1, p.2.1, ((R.setting src).referent p.2.1).isSome) = p
    rw [agrees.referents p hp]
  have plain : ∀ x ty mode, (x, ty, mode) ∈ sig.params → referentBinding x = none := fun x ty mode hp =>
    (agrees.plain x (by rw [← agrees.params.1]; exact List.mem_map.mpr ⟨_, hp, rfl⟩)).1
  exact ⟨fn, i, site, actual, formal, path, tyOf, resolve, loc, named, agrees.formed, order, plain,
    ⟨offset, t, token, lookup, rfl, kind, binds⟩,
    selected, judged, binding, ⟨f, body, found, code, call⟩, regions, cells, evaluation,
    h.compared free m ordered sid strand fr fn i site formal store events ctl args running loc
      ⟨f, body, found, code, call⟩ judged ran passed⟩

/-- Evaluation moves whole bindings. A place that still holds a captured
value afterwards therefore held that value before evaluation. Installation
only adds fresh bindings. Both equalities use the actual signature. -/
theorem supplied_stores (reads : R.Reads src)
    {m made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: made :: earlier))
    {s : StrandId} {f : Frame SourcePt} (arrives : Reader.Arrives (m :: made :: earlier) s f)
    (first : R.lastPoint src (made :: earlier) s f = none) (read : f.readAct = f.act)
    {store : Store} {args : List (String × Held)} (bound : EntryRows.Bound m store f.act args)
    {sig : EntrySig (R.setting src)} {info : CallInfo (R.setting src)}
    (signed : R.SignatureOf src f.point info.callee sig) (order : info.sig.params = sig.params)
    (plain : ∀ x ty mode, (x, ty, mode) ∈ sig.params → referentBinding x = none)
    {st : State (R.setting src)} {before : List (Act (R.setting src))}
    {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    (argsFormed : info.argumentsFormed (st.applyAll before) = true)
    (initial : a.store = made.store) (given : CallEdges.Given (R.stateParams src) before info)
    (formed : st.actsFormed before = true)
    (whole : ∀ x ver p, Act.write x [] .consumed ver ∈ before → a.place x = some p → p.path = [])
    (taken : ActsTaken (R.setting src) st before a a1 inputs values)
    (passed : ArgumentsPassed R src st before info a inputs store f.point args a1 values)
    {v : SValuation} (hv : values v) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (ordered : ReturnArgs (R.setting src) (st.applyAll before) info v params)
    (mem : ∀ e ∈ params, (e.name, e.held) ∈ args) :
    let arrival := R.reading src m (made :: earlier) s f
    Captures sig made.store params ∧
      comparisonParts (R.setting src) sig made.store params = comparisonParts (R.setting src) sig a1.store params ∧
      comparisonParts (R.setting src) sig a1.store params =
        comparisonParts (R.setting src) sig arrival.entry (entryFrame (R.setting src) sig arrival).roots := by
  have kept : ∀ e ∈ params, FramesAlike.HeldAgree made.store a1.store e.held ∧
      FramesAlike.HeldAgree a1.store m.store e.held := by
    intro e he
    rcases (ordered.2.2 e he).2 with ⟨_, _, _, own, _⟩ | ⟨r, ty, ref, content, tp, refers, _⟩
    · rw [own]
      constructor <;> intro q hq <;> cases hq
    obtain ⟨-, typed, same⟩ := passed.references v hv cov e.name r e.held e.ty ty ref content tp refers
    obtain ⟨_, cap⟩ := typed sig signed
    constructor
    · intro q hq
      obtain ⟨w, held⟩ := EntryFrame.captured_present cap q hq
      have after := (same q hq).trans held
      rw [← initial, after]
      exact PassedLive.operands_back given.evaluated.1 formed taken ⟨v, hv⟩ whole after
    · intro q hq
      obtain ⟨_, held⟩ := EntryFrame.captured_present cap q hq
      exact (same q hq).trans (bound.kept held)
  have constants : ∀ x ty k, (R.setting src).constant x = some (ty, k) →
      made.store.get? ⟨.constant x, []⟩ = a1.store.get? ⟨.constant x, []⟩ := by
    intro x ty k hk
    rw [← initial]
    exact (acts_keepConstants taken hv).2.2 x ty k hk
  obtain ⟨same, places⟩ := first_places ex arrives first
  constructor
  · intro x ty hp t ref
    rw [← order] at hp
    simp only [CallInfo.sig, ← ordered.1, List.map_map, Function.comp_def] at hp
    obtain ⟨e, he, eq⟩ := List.mem_map.mp hp
    obtain rfl : e.name = x := congrArg Prod.fst eq
    obtain rfl : e.ty = ty := congrArg (fun a => a.2.1) eq
    obtain ⟨r, one⟩ := (EntryFrame.given argsFormed ordered).2 e he
    rcases one.kind with ⟨no, -⟩ | ⟨-, lookup, shape⟩
    · cases no.symm.trans ref
    obtain ⟨-, typed, same⟩ := passed.references v hv cov e.name r e.held e.ty t lookup one.content one.type ref
    obtain ⟨q, cap⟩ := typed sig signed
    have back := EntryFrame.captured_agree (s2 := made.store)
      (fun z hz => (((kept e he).1 z hz).trans (same z hz)).symm) cap
    obtain ⟨y, sel⟩ : ∃ y, e.held.sel? = some y := by
      rcases shape with ⟨_, _, isRef⟩ | ⟨_, _, _, isRef⟩ <;> rw [isRef] <;> exact ⟨_, rfl⟩
    refine ⟨e, y, q, ?_, rfl, back, sel⟩
    cases found : params.find? (fun a => a.name == e.name) with
    | none => exact absurd (by simp : (e.name == e.name) = true) (List.find?_eq_none.mp found e he)
    | some other =>
      have hit := List.find?_some found
      exact congrArg some (eq_of_name (·.name) (List.nodup_cons.mp ordered.2.1).2
        (List.mem_of_find?_eq_some found) he (eq_of_beq hit))
  refine ⟨Returns.comparison_same sig (fun e he => (kept e he).1) constants, ?_⟩
  apply Returns.comparison_installed same
  · rw [← order]
    simp only [CallInfo.sig, ← ordered.1, List.map_map, Function.comp_def]
  · intro e he
    have listed : (e.name, e.ty, ((R.setting src).referent e.ty).isSome) ∈ sig.params := by
      rw [← order]
      simp only [CallInfo.sig, ← ordered.1, List.map_map, Function.comp_def]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    refine ⟨Place.binding f.act e.name, ?_, ?_⟩
    · rw [places, read]
      exact parameter_place (plain e.name e.ty _ listed)
    · change m.store.get? _ = _
      rw [bound.stored]
      exact bindArgs_lookup store f.act args bound.distinct (mem e he)
  · exact fun e he => (kept e he).2
  · intro x ty k hk
    obtain ⟨_, there, -⟩ := constant_there (env := env) (received := received) reads hk
    exact ((constants x ty k hk).symm.trans (there made (newest_reached (execution_tail ex).2))).trans
      (there m (newest_reached ex)).symm

/-- A consumed argument is placed at a whole binding, independently
of how the callee receives the arguments. -/
theorem whole_operands {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {sid : StrandId}
    {g : Frame SourcePt} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {names : List (String × String)} {place : String → Option ReferentPlace} {dc : DeclaredCall (R.setting src)}
    (own : FormsProof.ScopeOwn names)
    (byCall : CallEdges.GivenBy (R.params src) (R.source src) names place (R.stateParams src) dc before info) :
    ∀ x ver p, Act.write x [] .consumed ver ∈ before →
      (R.reading src made earlier sid g).place x = some p → p.path = [] := by
  intro x ver p mem at_
  obtain ⟨_, _, moves⟩ := byCall.2.2.1 x ⟨ver, mem⟩
  obtain ⟨_, inScope⟩ := moves.1.2.2.1
  have plain := (own _ (StateProof.mem_of_lookup _ inScope)).1
  have eq : p = Place.binding g.readAct x := Option.some.inj (at_.symm.trans (FormsProof.reading_place plain))
  rw [eq]
  rfl

/-- A reference parameter rules out a start by the actual control's
value-only arguments, and `keeps` a transfer. In a call every consumed operand is an ordinary
binding, even if the result will be put back at a different place. -/
theorem reference_operands (accepts : R.Accepts src) (reads : R.Reads src)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {sid : StrandId}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {c : Control SourcePt} {entry : SourcePt} {args : List (String × Held)} {st : State (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {inputs values : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)}
    (row : EntryRows.PassedTo R src made earlier sid g strand store events c entry args st before info inputs a1 values)
    (keeps : ∀ rel, c ≠ .tail entry args rel)
    (caller : g.point.caller = none) {v : SValuation} (hv : values v)
    (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (ordered : ReturnArgs (R.setting src) (st.applyAll before) info v params)
    (refs : ¬ ∀ x ty, (x, ty, true) ∉ info.sig.params) :
    (∃ dests resume, c = .call entry args dests resume) ∧
      ∀ x ver p, Act.write x [] .consumed ver ∈ before →
        (R.reading src made earlier sid g).place x = some p → p.path = [] := by
  have formed := owed_formed accepts row.owed row.state
  obtain ⟨e, he, ref⟩ : ∃ e ∈ params, ((R.setting src).referent e.ty).isSome = true := by
    apply Classical.byContradiction
    intro no
    apply refs
    intro x ty mem
    simp only [CallInfo.sig, ← ordered.1, List.map_map, Function.comp_def] at mem
    obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
    exact no ⟨e, he, congrArg (fun t => t.2.2) eq⟩
  obtain ⟨y, one⟩ := (EntryFrame.given formed ordered).2 e he
  rcases one.kind with ⟨none_, -⟩ | ⟨-, lookup, -⟩
  · rw [none_] at ref
    cases ref
  obtain ⟨pt, dests, resume, ctl⟩ : ∃ pt dests resume, c = .call pt args dests resume := by
    rcases (reference_call row.ran row.enters.passes row.taken
      formed hv cov lookup one.content one.type).2.2.2 with there | ⟨pt, rel, ctl⟩
    · exact there
    have same := Entering.unique (.inr (.inr ⟨rel, ctl⟩)) row.enters
    rw [same] at ctl
    exact (keeps rel ctl).elim
  subst c
  obtain rfl : pt = entry := Entering.unique (.inl ⟨dests, resume, rfl⟩) row.enters
  obtain ⟨_, _, _, _, _, _, own, byCall⟩ := EntryCalls.call_given accepts reads caller row.state
    (show ¬ MovedRows.NoCall (.call pt args dests resume) from fun no => no)
    (source_begins (ph := 0) caller (by exact fun no => no) row.ran) row.owed
  exact ⟨⟨dests, resume, rfl⟩, whole_operands own byCall⟩

/-- At first arrival recover the comparison at the actual calling row,
and the exact list it must establish in the caller's store. -/
theorem incoming (extra : BoundReading w src env entryStart received) (passes : RowsPassArguments) (covered : RunsCovered)
    (formed : AcceptedCodeFormed) (typed : SourceRootsTyped) (others : OthersAndAtomic) (rows : RowTakesActs)
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env entryStart received m (made :: earlier))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: made :: earlier) s f)
    (first : R.lastPoint src (made :: earlier) s f = none) {sig : EntrySig (R.setting src)}
    {name : String} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    (entry : (R.layout src).entry name = some f.point) (mark : (R.layout src).supplied f.point = some name)
    (decl : R.declaration src name = some (sig, ty, written))
    (refs : ¬ ∀ x ty, (x, ty, true) ∉ sig.params) :
    letI := R.bodyTypes src
    let arrival := R.reading src m (made :: earlier) s f
    ∃ sid g strand store events c args st before info inputs a1 values v params fn i,
    ∃ site : CallSite, ∃ actual formal path tyOf resolve,
      EntryRows.PassedTo R src made earlier sid g strand store events c f.point args st before info inputs a1 values ∧
      (∃ dests resume, c = .call f.point args dests resume) ∧
      ArgumentsPassed R src st before info (R.reading src made earlier sid g) inputs store f.point args a1 values ∧
      values v ∧ CoversUnder (R.setting src) (st.applyAll before) a1 v ∧
      ReturnArgs (R.setting src) (st.applyAll before) info v params ∧
      (∀ e ∈ params, (e.name, e.held) ∈ args) ∧
      (R.layout src).site g.point = some (fn, i) ∧ info.callee = name ∧
      sig.formed = true ∧ info.sig.params = sig.params ∧
      (∃ offset t, EntryCalls.AtToken (R.params src) (R.source src) g.point offset path ∧
        (R.params src).target g.point.fn offset = some t ∧ t.name = name ∧ t.kind = .supplied f.point ∧ t.Binds args) ∧
      boundaryOf (R.functions src) name = some actual ∧
      boundaryOf (R.functions src) site.callee = some formal ∧
      SuppliedBinding path name site actual formal ∧
      SuppliedRegions sig tyOf actual { R.nodeStates src fn i with resolve := resolve } ∧
      LawfulCells (R.nodeStates src fn i).tc ∧
      ReadAt (w.realization src) made g fn i site actual formal sig tyOf
        { R.nodeStates src fn i with resolve := resolve } params ∧
      ArgumentsApart (w.realization src) made g fn i site formal args ∧
      Captures sig made.store params ∧
      comparisonParts (R.setting src) sig made.store params = comparisonParts (R.setting src) sig a1.store params ∧
      comparisonParts (R.setting src) sig a1.store params =
        comparisonParts (R.setting src) sig arrival.entry (entryFrame (R.setting src) sig arrival).roots := by
  letI := R.bodyTypes src
  have lands := h.lands free so.execution
  have prior := soFar_before so (List.suffix_refl _)
  have runs := h.runsAt free (newest_reached prior.execution)
  have calls := (rows covered formed typed others R w permits src env entryStart received h free made earlier prior).calls
  have outside := h.placed.supplied f.point (by rw [mark]; rfl)
  -- A transfer enters the source function whose row it is.
  have never : ∀ {n older sid st g callers store events args rel}, (n :: older) <:+ (made :: earlier) →
      ¬ RanRow (R.started src entryStart received) n sid st g callers store events (.tail f.point args rel) := by
    intro n older sid st g callers store events args rel sub row
    obtain ⟨g', hg, eq, _⟩ := transfer_entry (lands.earlier so.execution sub) covered (so.before _ sub) row
    refine absurd ?_ outside
    show ((R.source src).fn? f.point.fn).isSome = true
    rw [eq, (Formed.entry_point g').1]
    exact Option.isSome_iff_exists.2 ⟨g', Formed.found_fn h.reads hg⟩
  have began := (first_origin lands so.execution ready first).resolve_right (by
    rintro ⟨y, _, path⟩
    obtain ⟨past, older, _, _, _, _, _, _, _, _, _, sub, row, _⟩ :=
      clearing_received path lands so.execution ready.1
        (h.frozenUnread free _ (newest_reached so.execution)).1
    exact never sub row)
  obtain ⟨sid, g, strand, store, events, c, args, st, before, info, inputs, a1, values, bound, row⟩ :=
    began_with lands covered so calls (fun r _ => SiteCode.has_of_ran h.contexts.sites
      (Others.ready_plain runs r.ready) r.ran) began
  have caller := Others.ready_plain runs row.ready
  have run : RunningFrame (R.started src entryStart received) env made sid strand g := by
    obtain ⟨live, strand', found, _, pending, mode, frames⟩ := row.ready
    obtain rfl := Option.some.inj (found.symm.trans row.found)
    exact ⟨runs.reaches, live, found, pending, mode, frames⟩
  have keeps : ∀ rel, c ≠ .tail f.point args rel := by
    intro rel eq
    obtain ⟨_, _, _, _, _, callers, frames⟩ := run
    exact never (List.suffix_refl _) ⟨row.ready, row.found, frames, by rw [← eq]; exact row.ran⟩
  obtain ⟨fn, i, site, actual, formal, path, tyOf, resolve, loc, named, valid, order, plain, token,
    selected, compared, binding, ⟨f0, body, found, code, siteAt⟩, regions, cells, evaluation, judged⟩ :=
      supplied_comparison h free prior.inOrder run caller outside mark decl
      row.state row.given row.owed row.ran row.enters
  have gives := passes covered formed typed others rows R w permits src env entryStart received h free made earlier
    prior (so.before _ (List.suffix_refl _)) sid g strand row.ready row.found st before info inputs row.state row.owed
    row.traced store events c f.point args row.ran row.enters a1 values row.taken
  obtain ⟨v, hv, cov⟩ := row.covers
  obtain ⟨params, ordered, mem⟩ : ∃ params, ReturnArgs (R.setting src) (st.applyAll before) info v params ∧
      ∀ e ∈ params, (e.name, e.held) ∈ args := by
    have taken := row.taken.2.2.2.2.2
    rcases row.enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact taken v hv cov
  obtain ⟨call, whole⟩ := reference_operands h.accepts h.reads row keeps caller hv cov ordered (by rwa [order])
  have signed : R.SignatureOf src f.point info.callee sig := by
    rw [named]
    exact .inr ⟨ty, written, entry, mark, decl⟩
  have acts := transfers_formed R src h.accepts h.reads _ _ _ (owed_transfer h.reads row.owed row.state)
  have stores := supplied_stores h.reads so.execution arrives first (Others.read_ready lands ready) bound
    signed order plain (owed_formed h.accepts row.owed row.state) rfl row.given acts whole row.taken.1
    gives hv cov ordered mem
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, lawful⟩ := runs.source.1
  have orderedParams : sig.params = params.map
      (fun e => (e.name, e.ty, ((R.setting src).referent e.ty).isSome)) := by
    rw [← order]
    simp only [CallInfo.sig, ← ordered.1, List.map_map, Function.comp_def]
  obtain ⟨dests, resume, rfl⟩ := call
  have reading : ∃ translate resolve', SuppliedRegions sig translate actual
        { R.nodeStates src fn i with resolve := resolve' } ∧
      ReadAt (w.realization src) made g fn i site actual formal sig translate
        { R.nodeStates src fn i with resolve := resolve' } params := by
    by_cases direct : site.callee = name
    · have same : formal = actual := by simpa only [SuppliedBinding, direct, ite_true] using binding
      obtain ⟨rt, val, ch, positions, operands, paths⟩ :=
        evaluation direct free made sid strand g prior.inOrder run rfl store events args dests resume row.ran
          params orderedParams mem stores.1
      exact ⟨tyOf, resolve, regions, rt, val, ch, positions, operands, paths, .inl same⟩
    · obtain ⟨offset, t, atToken, lookup, rfl, kind, binds⟩ := token
      obtain ⟨tr, res, _, reg, read⟩ := extra made sid strand g prior.inOrder run fn i f0 body site loc found code
        siteAt offset path t atToken lookup f.point kind mark sig ty written decl actual formal selected compared
        binding direct store events args dests resume binds row.ran params orderedParams mem stores.1
      exact ⟨tr, res, reg, read⟩
  obtain ⟨tr, res, reg, read⟩ := reading
  exact ⟨sid, g, strand, store, events, _, args, st, before, info, inputs, a1, values, v, params, fn, i, site,
    actual, formal, path, tr, res, row, ⟨dests, resume, rfl⟩, gives, hv, cov, ordered, mem, loc, named, valid,
    order, token, selected, compared, binding, reg, by rw [cells]; exact lawful, read, judged, stores⟩

/-! ## The entries of the function's row -/

/-- A way of one step that comes to another point begins with a step. -/
theorem way_begins {passes : SPt → ArrivalAt (R.setting src) → Prop} {p q : SPt} {a b : ArrivalAt (R.setting src)}
    {before after : SValuation → Prop} (way : R.StepWay src passes p a before q b after) :
    p = q ∨ ∃ r c out, SymStep (R.symbolic src) (R.derives src) p a before r c out := by
  cases way with
  | here => exact .inl rfl
  | last _ _ _ _ _ _ step _ => exact .inr ⟨_, _, _, step⟩
  | more _ _ _ _ _ _ _ _ _ step _ _ _ => exact .inr ⟨_, _, _, step⟩

/-- An edge from a function's entry is among the transfers. -/
theorem edge_listed (reads : R.Reads src) {p q : SPt} {sig : EntrySig (R.setting src)}
    (begins : SymCode.into (R.symbolic src) p = .entry sig) (edge : R.EdgeTo src p q) {st : State (R.setting src)}
    (state : R.stateAt src p = some st) :
    ∃ acts, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) := by
  have listed : ∃ acts, Kernel.DescribeProof.Formed.Listed (R.symbolic src).table (R.symbolic src).nexts (p, acts) := by
    rcases edge with mem | ⟨acts, mem⟩
    · generalize is : SymCode.into (R.symbolic src) q = i at mem
      have there : (q, i) ∈ (R.symbolic src).table := into_listed reads is fun eq => by
        subst eq
        have same : p = q := List.mem_singleton.1 mem
        rw [← same, begins] at is
        cases is
      cases i with
      | entry => cases mem
      | step p' acts =>
        obtain rfl : p = p' := List.mem_singleton.1 mem
        exact ⟨acts, .inl ⟨_, there, List.mem_singleton.2 rfl⟩⟩
      | header p' acts =>
        obtain rfl : p = p' := List.mem_singleton.1 mem
        exact ⟨acts, .inl ⟨_, there, List.mem_singleton.2 rfl⟩⟩
      | invariant p' acts =>
        obtain rfl : p = p' := List.mem_singleton.1 mem
        exact ⟨acts, .inl ⟨_, there, List.mem_singleton.2 rfl⟩⟩
      | continuation p' acts =>
        obtain rfl : p = p' := List.mem_singleton.1 mem
        exact ⟨acts, .inl ⟨_, there, List.mem_singleton.2 rfl⟩⟩
      | join _ _ ins =>
        obtain ⟨⟨p', acts⟩, one, rfl⟩ := List.mem_map.1 mem
        exact ⟨acts, .inl ⟨_, there, one⟩⟩
    · have mem : (p, acts) ∈ ((R.symbolic src).nexts.lookup q).getD [] := mem
      cases found : (R.symbolic src).nexts.lookup q with
      | none =>
        rw [found] at mem
        cases mem
      | some l =>
        rw [found] at mem
        exact ⟨acts, .inr ⟨(q, l), Formed.mem_of_lookup _ _ _ found, mem⟩⟩
  obtain ⟨acts, listed⟩ := listed
  have one := listed_transfer (R.symbolic src) (R.derives src) listed
  rw [show (statesOf (R.symbolic src) (R.derives src)).lookup p = some st from state] at one
  exact ⟨acts, one⟩

/-- No entry of the row of a function that has a point goes on after a selection of many
elements, since none of a state's does (`AllSelectionsEnd`). -/
theorem entry_ends (h : StaticPremises w permits src env entryStart received) {g : SourceFn}
    (hg : g ∈ (R.source src).fns) {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig)
    (formed : sig.formed = true) {passes : SPt → ArrivalAt (R.setting src) → Prop} {pt : SourcePt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (way : R.StepWay src passes (entryPt g) a before (SPt.of pt) b after) {x : String} {ty : (R.setting src).Ty}
    (mem : (x, ty, true) ∈ sig.params) : RegionReads.SelectionsEnd (formalReads (R.setting src) sig x) = true := by
  have tag : (entryPt g).tag ≠ (SPt.of pt).tag := by
    simp only [entryPt, SPt.of]
    split <;> simp
  rcases way_begins way with same | ⟨_, _, _, step⟩
  · exact absurd (congrArg SPt.tag same) tag
  · obtain ⟨st, state⟩ := symStep_state step
    have into := entry_into h.reads hg entry
    obtain ⟨acts, taken⟩ := edge_listed h.reads into (edge_of_step step) state
    have made := FormsProof.state_made (acceptedCodeFormed R src h.accepts h.reads).1 state
    rw [into] at made
    simp only [transfer, transferRule, Option.map_some, Option.some.injEq] at made
    have like : Extend.QuietWF (entryRoots (R.setting src) sig) st := made ▸ entry_state h.laws formed
    exact h.ends _ st [] acts taken _ _ ((like.1.formal? _).trans (entry_formal formed mem).2)

end Source

end DescribeProof.EntryArguments

open DescribeProof DescribeProof.EntryRows DescribeProof.EntryArguments DescribeProof.OwnWriteApart StateProof in
/-- Where a row entered a function of the source, the node its activation begins in reads
each parameter's regions as the state does, with the arguments the row passed. -/
theorem DescribeProof.EntryArguments.entry_node (passes : RowsPassArguments) (covered : RunsCovered)
    (formed : AcceptedCodeFormed) (typed : SourceRootsTyped) (others : OthersAndAtomic) (rows : RowTakesActs)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect) {R : Reader} {w : Witness R}
    {permits : HostPermits} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env entryStart received m (made :: earlier))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: made :: earlier) s f)
    (first : R.lastPoint src (made :: earlier) s f = none) {g : SourceFn} (hg : g ∈ (R.source src).fns)
    (point : f.point = entryOf g) {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig) :
    letI := R.bodyTypes src
    ∃ i j body fn b n o, NodeRow R w src m f i j body fn b n o ∧
      ∃ rt, ∀ r d, (r, d) ∈ (entryRoots (R.setting src) sig).known → ∃ e ty t u x,
        (entryFrame (R.setting src) sig (R.reading src m (made :: earlier) s f)).roots.find?
          (fun y => y.name == d.parameter) = some e ∧ (R.setting src).referent e.ty = some ty ∧
        StateProof.EntryApart.EntryAt (R.setting src) o.tc rt (w.callVal m f) fn.boundary o m.store f.act
          (RegionReads.entryIndex (R.setting src) sig m.store
            (entryFrame (R.setting src) sig (R.reading src m (made :: earlier) s f)).roots d) d ty t u e.held x := by
  letI := R.bodyTypes src
  have runs := h.runsAt free (newest_reached so.execution)
  obtain ⟨i, j, body, fn, b, n, o, K⟩ := nodeRow_of runs (h.rowsApart free so.inOrder) ready
  have source : R.InSource src f.point := by
    show ((R.source src).fn? f.point.fn).isSome = true
    rw [point, (Formed.entry_point g).1]
    exact Option.isSome_iff_exists.2 ⟨g, DescribeProof.Formed.found_fn h.reads hg⟩
  obtain ⟨atRow, past, caller, k, strand, store, events, c, fn', args, st, acts, info, inputs, a1, values, sub, point', bound, passed⟩ :=
    EntryRows.entered runs.toLandsAt (h.frozenUnread free _ (newest_reached so.execution)).1 covered so (fun n prior sub =>
      (rows covered formed typed others R w permits src env entryStart received h free n prior
        (soFar_before so sub)).calls) ready source first
  have before := soFar_before so sub
  obtain rfl : fn' = g := Formed.function_same h.reads passed.mem hg (by
    have same := congrArg SourcePt.fn (point'.symm.trans point)
    rwa [(Formed.entry_point fn').1, (Formed.entry_point g).1] at same)
  have gives := passes covered formed typed others rows R w permits src env entryStart received h free atRow past
    before (so.before _ sub) caller k strand passed.ready passed.found st acts info inputs
    passed.state passed.owed passed.traced store events c (entryOf fn') args passed.ran passed.enters a1 values passed.taken
  have signed := source_signed h.accepts h.reads passed.mem entry passed.given passed.callee
  obtain ⟨given, -, -⟩ := passed_meets runs.toLandsAt so.execution sub
    (references covered formed ways R w permits src env entryStart received h free atRow past before) bound passed.toPassedTo
    gives ready arrives first signed
  have reach := newest_reached so.execution
  have read : f.readAct = f.act := Others.read_ready runs.toLandsAt ready
  obtain ⟨atEntry, places⟩ := first_places so.execution arrives first
  have signature := entry_formed h.accepts h.reads hg entry
  have entersAs := signed.entered
  -- The way from the entry, of which the states' premises speak.
  obtain ⟨_, _, ⟨_, _, _, way⟩, -⟩ := entry_way h.laws h.validity h.accepts h.reads hg entry signature so.execution
    first point atEntry (by
      rw [read]
      exact hidden_empty h.reads bound.bindings hg entry signature
        (fun b hb => by rw [← entersAs.named]; exact gives.names b hb) _ _)
  -- What the caller's row bound.
  obtain ⟨-, _, found, -, -, -, callers, frames⟩ := passed.ready
  obtain rfl := Option.some.inj (found.symm.trans passed.found)
  have row : RanRow (R.started src entryStart received) atRow caller _ k callers store events c :=
    ⟨passed.ready, found, frames, passed.ran⟩
  obtain ⟨_, _, _, real⟩ := row.realized (runs.toLandsAt.earlier so.execution sub)
  -- What chapters 7 and 9 say where the activation begins.
  obtain ⟨reads, rt, leads⟩ := h.entered free m (made :: earlier) so.execution so.inOrder
    (List.cons_ne_nil _ _) s f ready arrives first _ hg point sig entry i j body fn b n o K.node K.code K.view
  obtain ⟨sig', entry', -, names, -⟩ := h.reads.entry fn' hg
  rw [entry] at entry'
  cases entry'
  refine ⟨i, j, body, fn, b, n, o, K, rt, fun r d known => ?_⟩
  obtain ⟨x, ty, rty, mem, referent, rfl⟩ := known_param signature known
  obtain ⟨p, held, place, there, -, -, refs⟩ := given x ty true mem
  obtain ⟨-, _, rty', -, referent', captured⟩ := refs rfl
  obtain rfl := Option.some.inj (referent.symm.trans referent')
  rw [atEntry] at captured
  have inFrame := entryFrame_lookup signature mem place there
  obtain ⟨t, param, listed⟩ := h.entries f.point sig
    (List.mem_filterMap.2 ⟨fn', hg, by simp only [entry, Option.map_some, point]⟩) i j K.node body fn b n o K.code
    K.view x ty rty mem referent (entry_ends h.static hg entry signature way mem)
  obtain ⟨v, one, two⟩ := entering_copies (i := i) (k := j) passed.enters real
    (by rw [← point]; exact K.node) K.code param
  have copy : m.store.root? (.binding f.act (entryName x)) = some v := by
    exact bound.bindings.placed _ _ two
  obtain rfl : v = held := by
    have own : m.store.get? (Place.binding f.act x) = some v := by
      exact bound.bindings.placed _ _ one
    have plain := (h.reads.parameters fn' hg x (by rw [← names]; exact List.mem_map.2 ⟨_, mem, rfl⟩)).1
    rw [places, parameter_place plain, read] at place
    cases place
    exact Option.some.inj (own.symm.trans there)
  have mode : heldRange v = (formalReads (R.setting src) sig x).mode.isSome := by
    have mode := Writes.capture_mode captured
    cases v <;> exact mode
  obtain ⟨y, sel, root⟩ : ∃ y, v.sel? = some y ∧ rootSel m.store f.act (.refParam x) = some y := by
    cases v with
    | owned => cases captured
    | ref q ks => exact ⟨_, rfl, by simp only [rootSel, copy]⟩
    | range b es ks => exact ⟨_, rfl, by simp only [rootSel, copy]⟩
  obtain ⟨u, shape, below⟩ := leads x t param y root
  refine ⟨_, rty, t, u, y, inFrame, referent, ?_⟩
  rw [K.cells]
  refine ⟨listed, reads.positions _ _ known, reads.counted _ _ known, reads.known _ _ known, sel, root, mode, ?_, ?_,
    fun q hq => (below q hq).2, fun q hq => ?_, there_of_captured captured⟩
  · cases v with
    | owned => cases sel
    | ref q ks =>
      cases sel
      rw [← mode, ite_eq_right (show ¬ heldRange (.ref q ks) = true from Bool.false_ne_true)]
      exact shape
    | range b es ks =>
      cases sel
      rw [← mode, ite_eq_left (show heldRange (.range b es ks) = true from rfl)]
      exact shape.1
  · intro b es ks is
    have is : v = .range b es ks := is
    subst is
    cases sel
    exact shape.2
  · rcases (below q hq).1 with addr | leaf
    · exact .inl addr
    · exact .inr (.inr leaf)

/-- What a parameter selects is in no frozen value, where no reference of the store leads
into one. -/
theorem ReferencesOrdinary.selected {store : Store} (plain : ReferencesOrdinary store) {act : ActId}
    {y : String} {x : Sel} (root : rootSel store act (.refParam y) = some x) :
    ∀ q ∈ x.places, q.root.isFrozen = false := by
  simp only [rootSel] at root
  split at root
  · rename_i p ks stored
    cases root
    exact fun q hq => plain _ _ stored q (ref_places.mpr (.inl (List.mem_singleton.mp hq)))
  · rename_i b es ks stored
    cases root
    exact fun q hq => plain _ _ stored q (range_places.mpr (.inl hq))
  · cases root

open DescribeProof DescribeProof.EntryRows DescribeProof.EntryArguments DescribeProof.OwnWriteApart StateProof in
/-- The places the row and the contract of a function select from the arguments a row
passed it are apart where one is written. -/
theorem entryArgumentsApartWith
    (reading : ∀ (R : Reader) (w : Witness R) permits src env start received,
      DescribePremises w permits src env start received → RaceFreeRuns (R.started src start received) env →
      BoundReading w src env start received) : RowsPassArguments → BeforeReads EntryComparedApart := by
  intro passes covered formed typed others rows ways references R w permits src env entryStart received h free m
    prior so more s f ready arrives first sig entered
  letI := R.bodyTypes src
  by_cases values : ∀ x ty, (x, ty, true) ∉ sig.params
  · unfold comparedApart
    rw [values_only values]
    rfl
  cases prior with
  | nil => exact absurd rfl more
  | cons made earlier =>
    rcases entered with ⟨g, hg, point, entry⟩ | ⟨name, ty, written, entry, mark, decl⟩
    · obtain ⟨_, _, _, _, _, _, _, K, _, each⟩ := entry_node passes covered formed typed others rows ways references
        h free so ready arrives first hg point entry
      rw [(first_places so.execution arrives first).1]
      exact EntryApart.comparedApart_entry h.laws (by rw [K.cells]; exact K.lawful) K.whole K.below K.own
        (fun _ _ => ReferencesOrdinary.selected (h.frozenUnread free m (newest_reached so.execution)).1) each
    · obtain ⟨sid, caller, strand, store, events, c, args, st, before, info, inputs, a1, vs, v, params,
        fn, i, site, actual, formal, path, tyOf, resolve, row, call, gives, hv, cov, ordered, mem, loc, named,
        valid, order, token, selected, compared, binding, regions, lawful, read, judged, captures, moves, installed⟩ :=
          incoming (reading R w permits src env entryStart received h free) passes covered formed typed others rows h free so ready arrives first entry mark decl values
      exact read_installed_of_laws (arrival := R.reading src m (made :: earlier) s f) (evaluated := a1.store)
        (o := { R.nodeStates src fn i with resolve := resolve }) (params := params)
        h.laws lawful valid regions captures judged read moves installed

theorem entryArgumentsApart : EntryArgumentsApart :=
  entryArgumentsApartWith fun _ _ _ _ _ _ _ h free => DescribeProof.EntryArguments.directReading h free

/-- What entries and returns are, with both statements of the entries proved. -/
theorem DescribeProof.entriesAndReturns_of_passed (ways : WaysKept) (references : ReferencesSelect)
    (passed : RowsPassArguments) (entered : SuppliedEntriesMeet)
    (suppliedReads : SuppliedReturnsReadThere) (closed : ClosedStatesHold)
    (writes : CallWritesApart) (frames : FramesAgree) (reach : ParametersReachStorage)
    (led : CallPlacesLed) (named : Returns.ArgumentPlacesNamed)
    (resolve : Returns.WrittenPartsResolve) (lengths : Returns.LengthsFollowed)
    (store : ReturnsKeepStore)
    (guarantees : ReturnsGiveGuarantees) (windows : CallsHoldWindows) (back : CallsWriteBack)
    (rowCalls : RowCallsDescribed) (hosts : HostCallsDescribed)
    (hostBack : HostCallsWriteBack) (targets : ReferentsTyped)
    (alike : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (written : EveryDescribed WritesTake)
    (expressions : ExpressionsTakeActs) (started : StartedCallsPrecede) : EntriesAndReturns :=
  entriesAndReturns ways references passed entryArgumentsApart entered suppliedReads closed entriesDescribed writes frames
    reach led named resolve lengths store guarantees windows back rowCalls hosts hostBack targets alike keys written
    expressions started

end Kernel
