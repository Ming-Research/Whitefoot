module

public import Whitefoot.CallProof.StrandTurns
public import Whitefoot.DescribeProof.SiteLaunch
public import Whitefoot.DescribeProof.Since
public import Whitefoot.OwnProofs.BegunFrames
public import Whitefoot.OwnProofs.FrameSteps
public import Whitefoot.ViewsProof.Realized
public import Whitefoot.DescribeProof.Others
public import Whitefoot.DescribeProof.SiteRows
public import Whitefoot.SafetyProof.MemberResults
public import Whitefoot.SafetyProof.MemberTurns
public import Whitefoot.DescribeProof.Forms.Routes
public import Whitefoot.DescribeProof.HeldReferences.ReturnedValid
public import Whitefoot.ConcurrencyProof.ObjectEvents
public import Whitefoot.SafetyProof.ReaderWindows
public import Whitefoot.SafetyProof.HostPrefix
public import Whitefoot.SafetyProof.SelectedLanding

/-! # Validity at the last machine or moment of a walk

A walk can have been extended by several machines without taking an
edge. Locate the actual earlier reading before comparing validity.
A machine at a call member's return may itself name a continuation. -/

@[expose] public section

namespace Kernel.SafetyAssembly.Input

open DescribeProof Formed ReferentVersions StateProof

variable {R : Reader} {src : SourceProgram} {m : Event} {xs : Path}
  {s : StrandId} {f : Frame SourcePt} {act : ActId} {p : SPt}
  {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}

/-- A call member can run a call or return, but cannot end a
scope. Preparing a launch outside a member keeps the frame's act. -/
theorem scope_exit_owner {start : EntryStart} {received : start.Formed} {env : Env}
    (accepts : R.Accepts src) (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (calls : m.CallsOrLaunch (R.code src))
    {ys earlier : Path} {strand store events names rel next}
    (row : CallRow R src ys s act m earlier f strand store events (.scopeExit names rel next)) :
    f.act = act := by
  obtain ⟨_, st, look, _, _, _, _, frames⟩ := row.ready
  have eq : st = strand := Option.some.inj (look.symm.trans row.running)
  subst st
  have mem := List.mem_of_find?_eq_some row.running
  have head : f ∈ strand.frames := by rw [frames]; exact List.mem_cons_self
  rcases (calls strand mem f head).1 with plain | ⟨caller, role⟩ | ⟨refs, launch⟩
  · exact (MemberStacks.readAct_of_none (f := f) (MemberStacks.memberOf_plain plain)).symm.trans row.own
  · have settle := siteCode_rowsSettle (c := R.started src start received)
      accepts.contexts formed (sitesFollow_of_formed formed) texts once
    have good : (R.code src).Good f.point :=
      (SourceStops.settled settle reach strand mem).1 f head
    rcases MemberStacks.call_row (c := R.code src) (ty := R.typing src)
        (pt := f.point) (act := f.act) (ctl := .scopeExit names rel next)
        accepts.contexts texts once good role row.row with
      ret | ⟨_, _, _, call, _⟩
    · cases ret
    · cases call
  · have bare : f.point.memberOf = none := by
      simp [SourcePt.memberOf, SourcePt.callAct?, SourcePt.inside, launch]
    exact (MemberStacks.readAct_of_none bare).symm.trans row.own

#print axioms scope_exit_owner

/-- The symbolic source identifies the statement even if the frame
uses a member phase. A body call there ends the row. -/
def ExcludesInPlace (R : Reader) (src : SourceProgram) (q : SPt) : Prop :=
  ∀ (g : Frame SourcePt), SPt.of g.point = q → ∀ made s callee targs called own r,
    ¬ CalledInPlace R src made s g callee targs called own r

private theorem body_ends_row {h k : SourceFn} {pos : SPos} {t c : Tree} {rest args}
    (lookup : (R.source src).fn? h.name = some h) (at_ : stmtAt h.body pos = some t)
    (kind : t.stmt.prod = "expr_stmt") (moved : partMove? (scopeAt h pos) t.stmt = none)
    (kids : t.stmt.kids = c :: rest)
    (call : callOf (R.params src) (R.source src) (.node "expr" [c]) = some (k, args)) {g : Frame SourcePt}
    (name : g.point.fn = h.name) (same : g.point.pos = pos) {made s callee targs called own r} :
    ¬ CalledInPlace R src made s g callee targs called own r := by
  rintro ⟨_, fn_, stmt, scope, fuel, e, _, _, found, read, first, ⟨dc, decl, inside, _⟩, _⟩
  rw [name, lookup] at found
  cases found
  have listed : listStage? (R.params src) (R.source src) g.point.fn t.stmt g.point.phase = none :=
    by simp [listStage_eq, kind]
  have actual : statementRead (R.params src) (R.source src) h g.point =
      some (t.stmt, scopeAt h pos, t.stmt.tokens.length * 4 + 8) := by
    simp [statementRead, posInfo, same, at_, listed, moved, stagedList?, kind]
  rw [actual] at read
  cases read
  have head : (rowExprs t.stmt).head? = some (.node "expr" [c]) := by simp [rowExprs, kind, kids]
  rw [head] at first
  cases first
  rw [(declared_body call decl).2.2] at inside
  cases inside

/-- A call member stands at a call of a body, which ends the row. So the row
makes no call in place, at the member's entry and at its return alike. -/
theorem call_member_enters {g : Frame SourcePt} (good : (R.code src).Good g.point) {starter : ActId}
    (role : g.point.caller = some (.call starter)) {made s callee targs called own r} :
    ¬ CalledInPlace R src made s g callee targs called own r := by
  simp only [SiteCode.Good, role] at good
  obtain ⟨pi, found, held⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp good.2).2
  obtain ⟨h, fn_, info⟩ := Option.bind_eq_some_iff.mp found
  unfold posInfo at info
  obtain ⟨t, at_, rfl⟩ := Option.map_eq_some_iff.mp info
  simp only [callStatement, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at held
  obtain ⟨⟨kind, call⟩, moved⟩ := held
  obtain ⟨⟨k, args⟩, call⟩ := Option.isSome_iff_exists.mp call
  obtain ⟨c, head, call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨rest, kids⟩ : ∃ rest, t.stmt.kids = c :: rest := by
    cases eq : t.stmt.kids with
    | nil =>
      rw [eq] at head
      cases head
    | cons x rest =>
      rw [eq] at head
      cases head
      exact ⟨rest, rfl⟩
  have name : g.point.fn = h.name :=
    (beq_iff_eq.mp (List.find?_some (p := fun k : SourceFn => k.name == g.point.fn) fn_)).symm
  have lookup : (R.source src).fn? h.name = some h := by
    rw [← name]
    exact fn_
  exact body_ends_row lookup at_ kind moved kids call name rfl

open MemberStacks in
theorem member_empty (accepts : R.Accepts src) (reads : R.Reads src)
    (formed : SitesFormed (R.code src)) (good : (R.code src).Good f.point)
    (policy : ResultKept (R.code src) f.point)
    (member : (f.point.callAct?.isSome && f.point.phase == memberReturnPhase) = true)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of f.point) = some st)
    {q pre info post}
    (into : SymCode.into (R.symbolic src) (SPt.of f.point) = .continuation q pre info post) :
    post = [] ∧ ExcludesInPlace R src q := by
  obtain ⟨called, phase⟩ := Bool.and_eq_true_iff.mp member
  obtain ⟨a, role⟩ := Option.isSome_iff_exists.mp called
  obtain ⟨k, ⟨h, t, c, rest, args, fn_, at_, kids, call⟩, keep⟩ :=
    policy a role (beq_iff_eq.mp phase)
  have fn_ : (R.source src).fn? f.point.fn = some h := fn_
  have hf : h ∈ (R.source src).fns := List.mem_of_find?_eq_some fn_
  have named : f.point.fn = h.name :=
    (beq_iff_eq.mp (List.find?_some (p := fun k : SourceFn => k.name == f.point.fn) fn_)).symm
  simp only [SiteCode.Good, called_role role] at good
  obtain ⟨run, held⟩ := Bool.and_eq_true_iff.mp good.2
  have kind : t.stmt.prod = "expr_stmt" ∧ partMove? (scopeAt h f.point.pos) t.stmt = none := by
    have lookup : (R.code src).base.source.fn? f.point.fn = some h := fn_
    simp only [lookup, Option.bind_some, posInfo, at_, Option.map_some, Option.any_some,
      callStatement, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at held
    exact ⟨held.1.1, held.2⟩
  obtain ⟨site, hs, placed⟩ := List.any_eq_true.mp run
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at placed
  have found : (R.code src).base.source.fn? site.fn = some h := by rw [placed.1.1]; exact fn_
  obtain ⟨before, after, split⟩ := List.append_of_mem placed.2
  have follows : ∃ target, followingWith h.body f.point.pos = some target := by
    cases after with
    | nil =>
      obtain ⟨h', lookup, _, ok⟩ := formed site hs
      obtain rfl := Option.some.inj (lookup.symm.trans found)
      simp only [placed.1.2] at ok
      have last : site.positions.getLast? = some f.point.pos := by simp [split]
      have end_ := ok.2.2.2
      rw [last, Option.bind_some] at end_
      exact Option.isSome_iff_exists.mp end_
    | cons next tail =>
      obtain ⟨target, link, _⟩ := Option.map_eq_some_iff.mp
        (run_leads formed hs placed.1.2 split found)
      exact ⟨target, link⟩
  obtain ⟨target, next⟩ := follows
  have point : SPt.of f.point = { fn := h.name, pos := f.point.pos, tag := "call 0" } := by
    unfold SPt.of
    simp only [member, ite_true, named]
  rw [point] at state into
  rw [named] at keep
  obtain ⟨e, he, made, i, given⟩ := SiteResume.call_point reads hf at_ kind.1
    kind.2 kids call keep next state
  have route := (call_route accepts reads hf he given).1
  unfold SymEdge.callPoint at route
  rw [made.src, made.k, SiteResume.call_zero] at route
  have eq := route.symm.trans into
  cases eq
  rw [named] at fn_
  exact ⟨rfl, fun g point _ _ _ _ _ _ _ => body_ends_row fn_ at_ kind.1 kind.2 kids call
    (congrArg SPt.fn point) (congrArg SPt.pos point)⟩

#print axioms member_empty

/-- Only the kinds of the row events matter. Other strands may
have run before the replay and other roots may have been rebound. -/
def ReturnAccesses (n m : Event) (events : List RowEvent) : Prop :=
  ∀ ev ∈ events, ∃ e ∈ stepEvents n m, e.kind = ev.toEvKind

open OtherSteps in
private theorem valid_row_subset {r : Root} {new : List Kernel.Event}
    (quiet : ∀ e ∈ new, ∀ q ts b, e.kind = .refBind q ts b → q ≠ r)
    {i ts base}
    (kept : ∀ e ∈ new, Unbinding e → Spares r ts base e ∧ completesState r ts base e = false)
    (more : List Kernel.Event) (t : History) (old : Kernel.refValid t r = true)
    (last : lastBind t r = some (i, ts, base))
    (logged : ∀ e ∈ more, ∃ x ∈ new, ∃ ev : RowEvent, e.kind = ev.toEvKind ∧ x.kind = ev.toEvKind) :
    Kernel.refValid (t ++ more.toArray) r = true := by
  induction more generalizing t with
  | nil => simpa using old
  | cons e more ih =>
    obtain ⟨x, hx, ev, kind, same⟩ := logged e List.mem_cons_self
    rw [ConsumeKeeps.append_cons_toArray]
    have next : Kernel.refValid (t.push e) r = true ∧ lastBind (t.push e) r = some (i, ts, base) := by
      cases ev with
      | refBind q us b =>
        have ne := quiet x hx q us b same
        refine ⟨(valid_after_bind (q := q) (ts := us) (b := b) kind ne).trans old, ?_⟩
        rw [Creation.last_push, kind]
        simp [RowEvent.toEvKind, ne, last]
      | access a v =>
        change e.kind = .access a at kind
        change x.kind = .access a at same
        have un : Unbinding e := by intro q us b; rw [kind]; simp
        have ux : Unbinding x := by intro q us b; rw [same]; simp
        have eq : lastBind (t.push e) r = lastBind t r := last_unbinding un
        refine ⟨Creation.valid_push last old e eq ?_ (by simp [completesState, kind]), eq.trans last⟩
        intro event invalid
        apply (kept x hx ux).1 event
        simpa only [invEvOf, kind, same] using invalid
    exact ih _ next.1 next.2 fun y hy => logged y (List.mem_cons_of_mem _ hy)

theorem ReturnAccesses.valid {n : Event} {events : List RowEvent}
    (accesses : ReturnAccesses n m events) (record : n.record = true)
    {r : Root} {new : List Kernel.Event}
    (grows : m.trace = n.trace ++ new.toArray)
    (quiet : ∀ e ∈ new, ∀ q ts b, e.kind = .refBind q ts b → q ≠ r)
    (now : Kernel.refValid m.trace r = true) (store : Store) (y : StrandId) :
    Kernel.refValid (n.afterRow y store events).trace r = true := by
  have appended : m.trace.toList = n.trace.toList ++ new := by
    rw [grows, FrameStep.trace_toList_append]
  rw [grows] at now
  obtain ⟨old, kept⟩ := valid_since new n.trace quiet now
  obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid old
  obtain ⟨more, eq, logged⟩ := ExitSeparate.afterRow_new n y store events record
  rw [eq]
  apply valid_row_subset quiet (kept i ts base last) more n.trace old last
  intro e mem
  obtain ⟨ev, he, kind⟩ := logged e mem
  obtain ⟨x, hx, same⟩ := accesses ev he
  rw [StepCounts.stepEvents_append appended] at hx
  exact ⟨x, hx, ev, kind, same⟩

#print axioms ReturnAccesses.valid

/-- The continuation and the execution can be checked once per member
return, independently of the parameters whose validity is needed. -/
structure MemberReturns (R : Reader) (src : SourceProgram)
    (m : Event) (xs : Path)
    (s : StrandId) (f : Frame SourcePt) : Prop where
  finish : ∀ u prior, u :: prior <:+ m :: xs →
    ∀ made earlier g strand store events ctl params atEnd,
    CallRow R src prior s f.readAct made earlier g strand store events ctl →
    CallEnds R src (u :: prior) s made earlier g store events params atEnd ctl →
    ∀ pre info, SymCode.into (R.symbolic src) (SPt.of f.point) =
      .continuation (SPt.of g.point) pre info [] →
    (∀ ys, ¬ (ctl.goesOnFrom made atEnd :: ys) <:+ m :: xs) →
    ∀ entry passed dests resume, ctl = .call entry passed dests resume →
    u :: prior <:+ xs → ∀ n later, prior = n :: later → u.strand? s = n.strand? s →
    ∀ under k rs, FrameReturns R src prior s under n later k rs atEnd →
    ∀ t evs, execRow under.reach (Code.rowAt (R.code src) k.point k.act) n.store [] =
      .ok t evs (.ret rs) → atEnd = n.afterRow s t evs →
    ∀ v w ys, w :: v :: ys <:+ m :: xs → StillRunning s under (n :: later) (v :: ys) →
    w.strand? s ≠ v.strand? s → ReturnSeparation n v w s evs

/-- Use the return row in the strict past, even if the next step
was by another strand. No ownership facts at the current machine
or at the eventual replay are needed. -/
theorem MemberReturns.of_earlier {env : Env} {start : EntryStart} {received : start.Formed}
    (wit : Witness R) {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {limit : Nat}
    (earlier :
      letI := R.bodyTypes src
      let Q := (wit.realized src env start received).selected ms ss limit
      ∀ u n later, u :: n :: later <:+ xs → u.strand? s = n.strand? s →
        ∀ under k rs atEnd, FrameReturns R src (n :: later) s under n later k rs atEnd →
        Q.Arrived n ∧ Q.RealizesAt n ∧ DecisionEndsAt Q n k) :
    MemberReturns R src m xs s f := by
  letI := R.bodyTypes src
  let Q := (wit.realized src env start received).selected ms ss limit
  constructor
  intro u prior _ _ _ _ _ _ _ _ _ atEnd _ _ _ _ _ _ _ _ _ _ _ prev n later eq same
    under k rs ret t evs ran _ v w ys _ _ _
  subst prior
  obtain ⟨arrived, row, tail⟩ := earlier u n later prev same under k rs atEnd ret
  have reach : Q.ReachedWith (fun _ => True) n :=
    arrived.source row trivial (fun _ _ _ _ _ _ => trivial)
  obtain ⟨live, st, lookup, _, pending, mode, fs, frames⟩ := ret.ready
  have eqSt := Option.some.inj (lookup.symm.trans ret.running)
  subst st
  have run : Q.Running n s under k :=
    ⟨⟨reach.2.2.1, rfl, fun _ _ _ _ _ => rfl⟩, live, ret.running, pending, mode, fs, frames⟩
  exact ReturnSeparation.of_running reach run (rs := rs) (t := t) ran tail

#print axioms MemberReturns.of_earlier

open PrefixInduction in
/-- The unchanged successor is itself in the strict past. Thus even
the last earlier turn needs no row comparison, and no capture proof
is used for the step out of the pending frame. -/
theorem MemberReturns.of_selected {env : Env} {start : EntryStart} {received : start.Formed}
    (wit : Witness R) {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {limit : Nat}
    (path : SelectedPrefix (R.started src start received) env ms ss limit) :
    letI := R.bodyTypes src
    let A := wit.realized src env start received
    let Q := A.selected ms ss limit
    Q.Static → constantsHeld A.tc A.prog (Machine.start A.code).store = true →
    (∀ i, i + 1 < limit → Q.RealizesAt (ms i)) →
    (∀ i, i + 2 < limit → Q.Carries (ms i) (ss i) (ms (i+1))) →
    (∀ i, i + 1 < limit → (ms (i+1)).strand? s = (ms i).strand? s →
      ∀ under k rs atEnd,
        FrameReturns R src (ms i :: prior ms i) s under (ms i) (prior ms i) k rs atEnd →
        DecisionEndsAt Q (ms i) k) →
    MemberReturns R src (ms limit) (prior ms limit) s f := by
  letI := R.bodyTypes src
  intro A Q checks constants rows edges tails
  refine MemberReturns.of_earlier (env := env) (received := received)
    (ms := ms) (ss := ss) (limit := limit) wit
    (fun u n later sub same under k rs atEnd ret => ?_)
  obtain ⟨j, lt, rfl, eq⟩ := SelectedPrefix.strictSuffix sub
  cases j with
  | zero => simp [prior] at eq
  | succ i =>
    rw [prior] at eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact ⟨Realized.Selected.arrivedFrom (Q := A) path (i := i) (by omega)
      checks constants (fun j hj => rows j (by omega)) (fun j hj => edges j (by omega)),
      rows i lt, tails i lt same under k rs atEnd ret⟩

#print axioms MemberReturns.of_selected

/-- Both the entry and the comparison rules refer to this reading.
No execution or return evidence is used for these checks. -/
theorem Initial.source_checks {i : Input R} {d : Reading R} (entry : i.Initial d)
    (views : letI := R.bodyTypes i.src;
      ViewPremises (R.cells i.src) (R.answers i.src) (R.bodies i.src) (R.functions i.src)
        (R.nodeStates i.src) d.views) :
    letI := R.bodyTypes i.src
    (i.real d).run.Static := by
  letI := R.bodyTypes i.src
  obtain ⟨apart, typed, tails, cover, writes, refs⟩ := views.ownership_checks i.accepts.calls
  exact ⟨⟨⟨i.accepts.ownership, entry.program, entry.names⟩, entry.entry,
    entry.received.realized entry.program entry.stack, entry.first⟩,
    apart, typed, tails, cover, writes, refs, entry.cells⟩

#print axioms Initial.source_checks

private theorem Past.rows_before {i : Input R} {d : Reading R} {read : Event → Store}
    (past : i.Past d read m) (ex : Execution i.code i.env (m :: xs)) (plain : i.Plain m xs)
    (members : ∀ u ys, u :: ys <:+ xs →
      (∃ y st g act, RunningFrame i.code i.env u y st g ∧ g.point.caller = some (.call act)) →
      RowEvidence i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src) d.nodes d.ownVal u) :
    letI := R.bodyTypes i.src
    let A := i.real d
    ∀ u ys, u :: ys <:+ xs → RowsRealize A.code A.env A.tc A.pr A.prog A.nodeOf A.val u := by
  letI := R.bodyTypes i.src
  intro A u ys sub
  apply rowEvidence_iff.mp
  by_cases active : ∃ y st g act, RunningFrame i.code i.env u y st g ∧ g.point.caller = some (.call act)
  · exact members u ys sub active
  exact Past.ordinary_rows past ex plain sub active

private theorem entry_reads_act {start : EntryStart} {received : start.Formed} :
    ∀ a, PointReading.act (Code.entry (P := SourcePt) (R.started src start received)) a = a := by
  intro a
  let pt : SourcePt := Code.entry (R.code src)
  change pt.callAct?.getD ((pt.inside.map (·.base)).getD a) = a
  simp [pt, SourcePt.callAct?, SourcePt.inside, (R.code src).entry_caller]

/-- Read a pending return through the ownership projection, including
when a call member on another strand prevents a plain stack reading. -/
theorem MemberReturns.of_projected {i : Input R} {d : Reading R} {read : Event → Store}
    (past : i.Past d read m) (ex : Execution i.code i.env (m :: xs))
    (plain : i.Plain m xs) (none_ : NoneTaken m)
    (initial : i.Initial d)
    (views : letI := R.bodyTypes i.src;
      ViewPremises (R.cells i.src) (R.answers i.src) (R.bodies i.src) (R.functions i.src)
        (R.nodeStates i.src) d.views)
    (constants : letI := R.bodyTypes i.src;
      constantsHeld (R.cells i.src) (R.bodies i.src) (Machine.start i.code : Machine SourcePt).store = true)
    (kept :
      letI := R.bodyTypes i.src
      let A := i.real d
      ∀ u v ys src, v :: u :: ys <:+ xs → stepAt A.code A.env u src = some v →
        CapturesKeptOn A.code A.env A.tc A.pr A.prog A.nodeOf A.val u v src)
    (members : ∀ u ys, u :: ys <:+ xs →
      (∃ y st g act, RunningFrame i.code i.env u y st g ∧ g.point.caller = some (.call act)) →
      RowEvidence i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src) d.nodes d.ownVal u)
    (localChecks :
      letI := R.bodyTypes i.src
      let A := i.real d
      ∀ y zs, y :: zs <:+ xs →
        CutEntriesApartAt A.code A.env A.tc A.pr A.prog A.nodeOf A.val y ∧
        CreationsWalkAt A.code A.env A.tc A.prog A.nodeOf y ∧
        HostValuesFitAt A.code A.env A.tc A.pr A.prog A.nodeOf A.val y)
    (earlier :
      letI := R.bodyTypes i.src
      ∀ u n later, u :: n :: later <:+ xs → u.strand? s = n.strand? s →
        ∀ under k rs atEnd, FrameReturns R i.src (n :: later) s under n later k rs atEnd →
          DecisionEndsAt (i.real d).run n k) :
    MemberReturns R i.src m xs s f := by
  letI := R.bodyTypes i.src
  let A := i.real d
  have atRow := past.rows_before ex plain members
  have entry := entry_reads_act (R := R) (src := i.src) (start := i.start)
    (received := i.base.entry.2.formed)
  obtain ⟨sizes, timed, boundaries⟩ := member_boundaries (A := A) entry ex none_ atRow
  constructor
  intro u prior _ _ _ _ _ _ _ _ _ atEnd _ _ _ _ _ _ _ _ _ _ _ prev n later eq same
    under k rs ret t evs ran _ v w ys _ _ _
  subst prior
  have tail := earlier u n later prev same under k rs atEnd ret
  have before := (List.suffix_cons u (n :: later)).trans prev
  have sub := before.trans (List.suffix_cons m xs)
  have reach := InOrder.history_reached A sizes n later (execution_suffix _ n later ex sub)
    (timed.suffix sub) (fun y zs part => boundaries y zs (part.trans before))
    (initial.source_checks views) constants (fun y z zs source part => kept y z zs source (part.trans before))
    (by
      intro y zs part
      have subY := part.trans before
      have row := atRow y zs subY
      obtain ⟨cuts, walks, host⟩ := localChecks y zs subY
      exact ⟨row, views.grounded_at (nodeOf := A.nodeOf) (fun _ => row) cuts, walks, host⟩)
  have boundary := boundaries n later before
  have startAt := InOrder.originalPath A sizes boundary.path
  have rows := atRow n later before
  obtain ⟨live, st, lookup, _, pending, mode, fs, frames⟩ := ret.ready
  have eqSt := Option.some.inj (lookup.symm.trans ret.running)
  subst st
  have running : OrderedFrame A.code A.env n s under k :=
    ⟨⟨startAt, live, ret.running, pending, mode, fs, frames⟩, boundary.limit⟩
  exact ReturnSeparation.of_projected reach running rows boundary.stacks (rs := rs) (t := t) ran tail

#print axioms MemberReturns.of_projected

private theorem trace_before {env : Env} {start : EntryStart} {received : start.Formed}
    (ex : Execution (R.started src start received) env (m :: xs))
    {n : Event} {ys : Path} (sub : n :: ys <:+ m :: xs) :
    n.trace.toList <+: m.trace.toList :=
  ObjectPlaces.tracePrefix (newest_reached (execution_suffix _ n ys ex sub))
    (ObjectsMade.reaches_between xs m ex sub)

theorem pending_accesses {env : Env} {start : EntryStart} {received : start.Formed}
    (ex : Execution (R.started src start received) env (m :: xs))
    (ready : Ready m s f ∨ Reader.WaitsAtGuard m s f)
    (member : (f.point.callAct?.isSome && f.point.phase == memberReturnPhase) = true)
    {n atEnd : Event} {prior later : Path} (sub : n :: later <:+ m :: xs)
    {under k rs saved rest} (ret : FrameReturns R src prior s under n later k rs atEnd)
    (stack : under.frames = k :: saved :: rest) {t evs}
    (ran : execRow under.reach (Code.rowAt (R.code src) k.point k.act) n.store [] = .ok t evs (.ret rs))
    (free : ¬ Race m.trace)
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (agree : ∀ v w ys, w :: v :: ys <:+ m :: xs → StillRunning s under (n :: later) (v :: ys) →
      w.strand? s ≠ v.strand? s →
        ReturnSeparation n v w s evs) :
    ReturnAccesses n m evs := by
  rcases first_strand_change ex sub ret.running with still | ⟨v, w, ys, _, seen, waits, step, changed⟩
  · have here := still.2 _ _ sub (List.suffix_refl _)
    have empty := unchanged_return_empty (R := R) (src := src) (n := n) here ready member stack ran
    subst evs
    exact fun _ mem => by cases mem
  exact replay_return_logs ex seen waits step changed ret stack ran free places
    (agree v w ys seen waits changed)

#print axioms pending_accesses

/-- A joined call resumes from the joining row. The last row of a
callee comes after the call even when it returns immediately. A waiting
host's production belongs to the path, whereas immediate writes can
end inside a machine step. -/
theorem call_history_start {env : Env} {start : EntryStart} {received : start.Formed}
    (ex : Execution (R.started src start received) env (m :: xs))
    {made atEnd : Event} {earlier : Path} {g strand store events ctl params}
    (row : CallRow R src xs s act made earlier g strand store events ctl)
    (ends : CallEnds R src (m :: xs) s made earlier g store events params atEnd ctl) :
    made.trace.toList <+: (ctl.goesOnFrom made atEnd).trace.toList := by
  have reach := newest_reached (execution_suffix _ made earlier ex
    (row.before.trans (List.suffix_cons _ _)))
  have record := (FrameReach.struct_reaches reach).inv.record
  have later : ∀ n ys, n :: ys <:+ xs → earlier.length < ys.length →
      made.trace.toList <+: n.trace.toList := by
    intro n ys sub lt
    exact trace_before (execution_suffix _ n ys ex (sub.trans (List.suffix_cons _ _)))
      (List.suffix_of_suffix_length_le row.before sub (Nat.succ_le_succ (Nat.le_of_lt lt)))
  cases ends with
  | joined => exact List.prefix_refl _
  | body _ _ _ _ _ _ body _ =>
    obtain ⟨_, n, ys, _, _, ret, lt, _⟩ := body.returns
    obtain ⟨t, evs, _, rfl⟩ := ret.row
    have recN := (FrameReach.struct_reaches (newest_reached
      (execution_suffix _ n ys ex (ret.before.trans (List.suffix_cons m xs))))).inv.record
    exact (later n ys ret.before lt).trans (HeldReferences.afterRow_grows
      (s := s) (t := t) (evs := evs) recN)
  | host fn args waits dest writes next st v values found _ wrote =>
    cases waits
    · simp only [HostWrote, Bool.false_eq_true, ↓reduceIte] at wrote
      obtain ⟨_, _, run⟩ := wrote
      obtain ⟨es, eq, _⟩ :=
        (WaysKept.immediate_writes ((Machine.afterRow_record _ _ _ _).trans record) run).logs
      exact (HeldReferences.afterRow_grows (s := s) (t := store) (evs := events) record).trans
        ⟨es, eq.symm⟩
    · simp only [HostWrote, ↓reduceIte, List.tail_cons] at wrote
      obtain ⟨before, ys, _, _, sub, lt, _⟩ := wrote
      exact later atEnd (before :: ys) sub (Nat.lt_succ_of_lt lt)
  | inPlace _ _ _ _ _ _ _ noJoin _ _ eq _ =>
    rw [InPlaceCalls.goes_on noJoin, eq]
    exact HeldReferences.afterRow_grows record

/-- Only bindings of fixed parameters need to be followed. A return
with a plain point cannot end a walk at that point. -/
structure BindingCuts (R : Reader) (src : SourceProgram) (m : Event) (xs : Path)
    (s : StrandId) (f : Frame SourcePt) (x : String) : Prop where
  member : (f.point.callAct?.isSome && f.point.phase == memberReturnPhase) = true →
    ∀ ms, ms <:+ m :: xs → ∀ q b before, R.Walked src s f.readAct ms q b before →
    ∀ a1 args a2 c out,
      SymReturn (R.symbolic src) (R.derives src) q b before a1 args a2 (SPt.of f.point) c out →
      R.CallEnded src s f.readAct ms q (SPt.of f.point) b a1 args a2 →
      Kernel.refValid m.trace (.binding f.readAct x) = true →
      (R.setting src).refValid c.history (.binding f.readAct x) = true

/-- A step is relevant only after an actual trace for this activation
has begun. Its number has already been allocated at the source. -/
def FixedSteps (R : Reader) (src : SourceProgram) (m : Event) (xs : Path)
    (s : StrandId) (act : ActId) (x : String) : Prop :=
  ∀ v u ys, v :: u :: ys <:+ m :: xs →
    (∃ p a inputs, R.Traced src s act (u :: ys) p a inputs) →
    FrameStep.Allocated u act →
    ∀ e ∈ stepEvents u v, ∀ ts b, e.kind ≠ .refBind (.binding act x) ts b

private theorem source_in_past {v u : Event} {ys : Path}
    (sub : v :: u :: ys <:+ m :: xs) : u :: ys <:+ xs := by
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · rw [(List.cons.inj eq).2]
    exact List.suffix_refl _
  exact (List.suffix_cons _ _).trans shorter

/-- Only a strand with no outstanding releases needs a binding check.
A delayed host write is checked at the source of this step. -/
theorem step_unbinding (w : Witness R) {env : Env} {start : EntryStart} {received : start.Formed}
    {x : String} {v u : Event} {ys : Path} (apart : ¬ Race u.trace)
    (ex : Execution (R.started src start received) env (v :: u :: ys))
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (strand : ∀ t st, stepBy (R.started src start received) env u t = some v → u.strand? t = some st →
      st.pending = [] → ∀ e ∈ stepEvents u v, ∀ ts b, e.kind ≠ .refBind (.binding act x) ts b) :
    ∀ e ∈ stepEvents u v, ∀ ts b, e.kind ≠ .refBind (.binding act x) ts b := by
  obtain ⟨⟨source, step⟩, earlier⟩ := execution_tail ex
  have reach := newest_reached earlier
  have record := (FrameReach.struct_reaches reach).inv.record
  have unbound : (∃ new : List Kernel.Event, v.trace = u.trace ++ new.toArray ∧
      ∀ e ∈ new, OtherSteps.Unbinding e) →
      ∀ e ∈ stepEvents u v, ∀ ts b, e.kind ≠ .refBind (.binding act x) ts b := by
    rintro ⟨new, growth, quiet⟩
    have eq : v.trace.toList = u.trace.toList ++ new := by
      rw [growth, FrameStep.trace_toList_append]
    rw [StepCounts.stepEvents_append eq]
    exact fun e he ts b => quiet e he _ ts b
  cases source with
  | strand t =>
    have taken : stepBy (R.started src start received) env u t = some v := step
    obtain ⟨_, _, raw, _⟩ := ConsumeKeeps.stepBy_commit taken
    obtain ⟨z, found, _⟩ := (stepStrand_next_shape raw).2.1
    by_cases due : z.pending = []
    · exact strand t z taken found due
    exact unbound (Others.owed_unbinding (R := (w.realized src env start received).run) record found due taken)
  | host t =>
    apply unbound
    apply Others.production_unbinding_of (R := (w.realized src env start received).run) (s := t) step
    intro z k dest writes next found mode
    have rows := places u v (.host t) reach apart step
    have id : z.id = t := by simpa using List.find?_some found
    subst t
    exact rows.2.1 u v z k dest writes next reach step (.refl _) found mode
  | terminate =>
    obtain ⟨status, _, _, _, _, _, _, logged⟩ := stepAt_terminate step
    apply unbound
    refine ⟨[{ strand := [], kind := .hostTermination status, origin := [], byHost := true }],
      ?_, fun e he q ts b kind => ?_⟩
    · rw [logged record]
      simp
    · rw [List.mem_singleton.mp he] at kind
      cases kind

#print axioms step_unbinding

theorem trace_append_of_list {t u : History} {events : List Kernel.Event}
    (append : t.toList ++ events = u.toList) : u = t ++ events.toArray := by
  rw [← FrameStep.trace_toList_append] at append
  have roundtrip (a : History) : a.toList.toArray = a := by simp
  simpa only [roundtrip] using congrArg List.toArray append.symm

/-- A later bind cannot restore the old last binding, even with
identical targets and support, since its event index is new. -/
private theorem no_new_bind {t : History} {r : Root} (events : List Kernel.Event)
    (same : lastBind (t ++ events.toArray) r = lastBind t r) :
    ∀ e ∈ events, ∀ ts b, e.kind ≠ .refBind r ts b := by
  suffices aux : ∀ l : List Kernel.Event, lastBind (t ++ l.reverse.toArray) r = lastBind t r →
      ∀ e ∈ l, ∀ ts b, e.kind ≠ .refBind r ts b by
    intro e mem
    exact aux events.reverse (by simpa using same) e (by simpa using mem)
  intro l
  induction l with
  | nil => simp
  | cons e l ih =>
    intro kept
    have push : t ++ (e :: l).reverse.toArray = (t ++ l.reverse.toArray).push e := by
      apply Array.ext'
      simp
    rw [push, Creation.last_push] at kept
    have quiet : ∀ ts b, e.kind ≠ .refBind r ts b := by
      intro ts b kind
      have last : lastBind t r = some ((t ++ l.reverse.toArray).size, ts, b) := by
        simpa [kind] using kept.symm
      have lt := OtherSteps.last_below last
      simp only [Array.size_append] at lt
      omega
    intro z mem
    rcases List.mem_cons.mp mem with eq | tail
    · exact eq.symm ▸ quiet
    refine ih ?_ z tail
    split at kept
    · rename_i q ts b kind
      have ne : q ≠ r := fun eq => quiet ts b (eq ▸ kind)
      simpa [ne] using kept
    · exact kept

private theorem reserved_at_site {u : Event} (o : StrandId)
    (allocated : FrameStep.Allocated u act) :
    Lineage.Reserved (u.setCounts o { u.counts o with sites := (u.counts o).sites + 1 }) act.1 := by
  intro y i pre
  have lt := allocated.2 y i pre
  by_cases eq : y = o
  · subst y
    rw [StepWalk.counts_setCounts]
    exact lt
  rw [StepWalk.counts_setCounts_other _ _ eq]
  exact lt

/-- Events that bind the arguments of frames outside an activation
keep every last binding of it. The machine is arbitrary, so checking
this does not unfold the launch that produced the frames. -/
private theorem frames_quiet (x : Event) (sid : StrandId)
    (pairs : List (Frame SourcePt × SourcePt × List (String × Held)))
    (fresh : ∀ z ∈ pairs, z.1.act ≠ act) :
    FrameSteps.Quiet act x.trace
      (x.emit sid (pairs.flatMap fun (f, (_, args)) => bindEvents f.act args)).trace := by
  apply FrameSteps.emit_quiet rfl
  intro k hk r ts b kind name same
  obtain ⟨z, mem, bound⟩ := List.mem_flatMap.mp hk
  obtain ⟨v, _, made⟩ := List.mem_filterMap.mp bound
  obtain ⟨us, _, rfl⟩ := Option.map_eq_some_iff.mp made
  simp only [EvKind.refBind.injEq] at kind
  exact fresh z mem (Root.binding.inj (kind.1.trans same)).1

private theorem ordered_bindings (start : Event) (sid o : StrandId) (site : Nat)
    (ms : List (SourcePt × List (String × Held))) (old : Lineage.Reserved start act.1)
    (x : Event) (fs : List (Frame SourcePt)) (made : inOrderMembers start o site 0 ms = (x, fs)) :
    FrameSteps.Quiet act start.trace (x.emit sid
      ((fs.zip ms).flatMap fun (f, (_, args)) => bindEvents f.act args)).trace := by
  have base := MemberStacks.inOrder_trace o site ms start 0
  have new := CallProof.inOrder_new o site ms start 0
  rw [made] at base new
  dsimp only at base new
  rw [← base]
  apply frames_quiet
  intro z mem eq
  have fresh := (new z.1 (List.of_mem_zip mem).1).1
  rw [eq] at fresh
  exact fresh old

private theorem launch_trace (u : Event) (o : StrandId) (site : Nat) (pt : SourcePt) :
    (u.noteLaunch o site pt).trace = u.trace := rfl

/-- A site can push many frames in one step. Every binding event
in the batch names one of their new origins, even when the argument
names and the reference targets agree with an older parameter. -/
theorem launch_bindings {env : Env} {u v : Event} {st : Strand SourcePt}
    {g : Frame SourcePt} {rest ms cells next accs eff effects}
    (allocated : FrameStep.Allocated u act)
    (raw : applyControl env u st g rest (.overlap ms cells next) accs eff = .next v effects)
    (none_ : NoneTaken v) : FrameSteps.Quiet act u.trace v.trace := by
  let count := u.counts g.origin
  let start := u.setCounts g.origin { count with sites := count.sites + 1 }
  simp only [applyControl] at raw
  split at raw
  · cases ms with
    | nil =>
      cases raw
      exact fun _ => rfl
    | cons item tail =>
      cases raw
      obtain ⟨w, mem, taken⟩ := MemberStacks.startMembers_taken st.id g.origin count.sites cells
        st.reach (List.cons_ne_nil item tail) start 0
      exact (Bool.false_ne_true ((none_ w mem).symm.trans taken)).elim
  · cases made : inOrderMembers start g.origin count.sites 0 ms with
    | mk x fs =>
      have quiet := ordered_bindings (act := act) start st.id g.origin count.sites ms
        (reserved_at_site g.origin allocated) x fs made
      change inOrderMembers (u.setCounts g.origin
        { u.counts g.origin with sites := (u.counts g.origin).sites + 1 })
        g.origin (u.counts g.origin).sites 0 ms = (x, fs) at made
      rw [made] at raw
      cases raw
      rw [FrameSteps.installed_trace, launch_trace]
      exact quiet

#print axioms launch_bindings

/-- Even when a member runs in a separate frame, the row records
bindings in the activation used for the node check. A member handover
has no row events. -/
private theorem binding_reader {Ty : Type} [DecidableEq Ty]
    {A : Realized (Started SiteCode) SourcePt Ty} {u : Event} {t : StrandId}
    {st : Strand SourcePt} {g : Frame SourcePt} {rest store events ctl x ts b}
    (rows : RowsRealize A.code A.env A.tc A.pr A.prog A.nodeOf A.val u)
    (run : RunningFrame A.code A.env u t st g) (stack : st.frames = g :: rest)
    (res : execRow st.reach (Code.rowAt A.code g.point g.act) u.store [] = .ok store events ctl)
    (mem : RowEvent.refBind (.binding act x) ts b ∈ events) :
    act = g.readAct ∧ ∃ fn j, A.nodeOf g.point = some (fn, j) := by
  rcases (rows t st g rest run stack).2 with ⟨fn, j, at_, checked, _⟩ | ⟨below, tail, _, ends⟩
  · refine ⟨?_, fn, j, at_⟩
    rw [res] at checked
    unfold frameRealizes frameRealizesAt at checked
    obtain ⟨⟨c, a, node⟩, _, seen⟩ := (Option.any_eq_true _ _).mp checked
    obtain ⟨result, saw, valid⟩ := (Option.any_eq_true _ _).mp seen
    obtain ⟨ctl', _, rfl⟩ := seenResult_ok saw
    simp only [stepRealizesAt, Bool.and_eq_true] at valid
    have recs := (stepLeaves_parts valid.1.2).refBindsMatch
    simp only [refBindsMatch, Bool.and_eq_true] at recs
    rcases matchRefRecords_origin recs.2 mem with ⟨_, _, eq, _⟩ | extra
    · exact (Root.binding.inj eq).1
    obtain ⟨_, _, _, _, eq⟩ := atomicBindMatches_root extra
    exact (Root.binding.inj eq).1
  · rw [(MemberControl.handover ends).1, execRow] at res
    cases res
    cases mem

/-- For a strand with no pending work, only running a row can
introduce a binding. Join cells are excluded by earlier rows and
the results at join and host resume are plain by frame reachability. -/
theorem step_bindings (w : Witness R) {env : Env} {start : EntryStart} {received : start.Formed}
    {x : String} {v u : Event} {ys : Path} (apart : ¬ Race u.trace)
    (ex : Execution (R.started src start received) env (v :: u :: ys)) (none_ : NoneTaken v)
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (realized :
      letI := R.bodyTypes src
      let A := w.realized src env start received
      ∀ z zs, z :: zs <:+ u :: ys → RowsRealize A.code A.env A.tc A.pr A.prog A.nodeOf A.val z)
    (allocated : FrameStep.Allocated u act)
    (row : ∀ t st, stepBy (R.started src start received) env u t = some v → u.strand? t = some st →
      st.pending = [] → st.mode = .run → ∀ g rest, st.frames = g :: rest → act = g.readAct →
      ∀ fn j, w.nodeOf.node g.point = some (fn, j) → ∀ store events ctl,
      execRow st.reach (Code.rowAt (R.started src start received) g.point g.act) u.store [] = .ok store events ctl →
      ∀ ts b, RowEvent.refBind (.binding act x) ts b ∉ events) :
    ∀ e ∈ stepEvents u v, ∀ ts b, e.kind ≠ .refBind (.binding act x) ts b := by
  letI := R.bodyTypes src
  apply step_unbinding w apart ex places
  intro t st taken found due
  have earlier := (execution_tail ex).2
  have reach := newest_reached earlier
  have step : stepAt (R.started src start received) env u (.strand t) = some v := taken
  obtain ⟨events, append⟩ := StateOrder.step_pre reach step
  rw [StepCounts.stepEvents_append append.symm]
  apply no_new_bind (t := u.trace)
  rw [← trace_append_of_list append]
  have localRows := places u v _ reach apart step
  by_cases runs : st.mode = .run
  · have check := row t st taken found due runs
    have id : st.id = t := by simpa using List.find?_some found
    subst t
    obtain ⟨n, effects, raw, rfl⟩ := ConsumeKeeps.stepBy_commit taken
    refine FrameSteps.running_last (n := n) (name := x) (FrameReach.struct_reaches reach).inv.record
      allocated found due runs raw ?_
    intro g rest stack store evs ctl res
    have sources := localRows.1 u st g rest store evs ctl ⟨reach, _, taken, .refl _⟩
      (List.mem_of_find?_eq_some found) runs due stack res
    obtain ⟨live, ⟨z, look, active⟩, _⟩ := stepStrand_next_shape raw
    obtain rfl := Option.some.inj (found.symm.trans look)
    refine ⟨sources.1, ?_, ?_⟩
    · intro ms cells next overlap
      subst ctl
      have ready : Ready u st.id g := ⟨live, st, found, active, due, runs, rest, stack⟩
      obtain ⟨_, _, _, callers, eff, w, es, control, eq⟩ := DescribeProof.row_step ready found res taken
      have limit := none_
      change lastBind (commit n effects).trace (.binding act x) = _
      rw [eq] at limit ⊢
      have old := BegunFrames.allocated_counts (m := u.afterRow st.id store evs)
        (fun o => (Machine.afterRow_counts u st.id store evs o).symm) allocated
      exact launch_bindings (v := w) old control limit x
    · intro ts b mem
      have run : RunningFrame (R.started src start received) env u st.id st g :=
        ⟨reach, live, found, due, runs, rest, stack⟩
      obtain ⟨eq, fn, j, at_⟩ := binding_reader (A := w.realized src env start received)
        (realized u ys (List.suffix_refl _)) run stack res mem
      exact check g rest stack eq fn j at_ store evs ctl res ts b mem
  have refs := FrameReach.refs_reaches
    (MemberRestriction.localRows (.step _ _ _ _ step (.refl _)) localRows) reach
  have limit := none_.before reach (.step _ _ _ _ step (.refl _))
  have joins := (stood_on_history (A := w.realized src env start received) entry_reads_act earlier limit
    (fun z zs part => realized z zs (part.trans (List.suffix_cons u ys)))).2
  have mem : st ∈ u.strands := List.mem_of_find?_eq_some found
  obtain ⟨n, effects, raw, rfl⟩ := ConsumeKeeps.stepBy_commit taken
  exact FrameSteps.waiting_silent found due runs (joins st mem) refs.result (refs.host st mem) raw _

#print axioms step_bindings

/-- The steps of a history that bind no reference to a parameter. -/
theorem FixedSteps.of_rows (w : Witness R) {env : Env} {start : EntryStart} {received : start.Formed}
    {x : String} (apart : ∀ u ys, u :: ys <:+ xs → ¬ Race u.trace)
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (realized :
      letI := R.bodyTypes src
      let A := w.realized src env start received
      ∀ u ys, u :: ys <:+ xs → RowsRealize A.code A.env A.tc A.pr A.prog A.nodeOf A.val u)
    (row : ∀ v u ys, v :: u :: ys <:+ m :: xs →
      (∃ p a inputs, R.Traced src s act (u :: ys) p a inputs) →
      FrameStep.Allocated u act →
      ∀ t st, stepBy (R.started src start received) env u t = some v → u.strand? t = some st → st.pending = [] →
      st.mode = .run → ∀ g rest, st.frames = g :: rest → act = g.readAct →
      ∀ fn j, w.nodeOf.node g.point = some (fn, j) → ∀ store events ctl,
      execRow st.reach (Code.rowAt (R.started src start received) g.point g.act) u.store [] = .ok store events ctl →
      ∀ ts b, RowEvent.refBind (.binding act x) ts b ∉ events) :
    FixedSteps R src m xs s act x := by
  intro v u ys sub trace allocated
  have prior := source_in_past sub
  have here := execution_suffix _ v (u :: ys) ex sub
  exact step_bindings w (apart u ys prior) here
    (none_.before (newest_reached here) (ObjectsMade.reaches_between xs m ex sub)) places
    (fun z zs part => realized z zs (part.trans prior)) allocated (row v u ys sub trace allocated)

#print axioms FixedSteps.of_rows

private theorem fixed_extension {env : Env} {start : EntryStart} {received : start.Formed}
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    {x : String} (steps : FixedSteps R src m xs s act x)
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    {u : Event} {ys : Path} (sub : u :: ys <:+ m :: xs)
    (trace : R.Traced src s act (u :: ys) p a inputs) :
    ∃ new : List Kernel.Event, m.trace = u.trace ++ new.toArray ∧
      ∀ e ∈ new, ∀ q ts b, e.kind = .refBind q ts b → q ≠ .binding act x := by
  induction xs generalizing m with
  | nil =>
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · cases eq
      exact ⟨[], by simp, by simp⟩
    exact (List.cons_ne_nil _ _ (List.suffix_nil.mp shorter)).elim
  | cons n zs ih =>
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · cases eq
      exact ⟨[], by simp, by simp⟩
    have prev := noneTaken_suffix (n :: zs) m n zs ex none_ (List.suffix_cons _ _)
    obtain ⟨⟨_, step⟩, earlier⟩ := ex
    have atSource : R.Traced src s act (n :: zs) p a inputs := by
      obtain ⟨more, eq⟩ := shorter
      rw [← eq]
      exact traced_later trace more
    have allocated := traced_allocated know earlier prev accepts formed texts once atSource
    have quiet := steps m n zs (List.suffix_refl _) ⟨_, _, _, atSource⟩ allocated
    obtain ⟨events, append⟩ := StateOrder.step_pre (newest_reached earlier) step
    rw [StepCounts.stepEvents_append append.symm] at quiet
    have grows := trace_append_of_list append
    obtain ⟨prevEvents, prior, safe⟩ := ih
      (fun v w rest sub' => steps v w rest (sub'.trans (List.suffix_cons _ _))) earlier prev shorter
    refine ⟨prevEvents ++ events, ?_, ?_⟩
    · rw [grows, prior, Array.append_assoc]
      simp
    intro e mem q ts b bind eq
    rcases List.mem_append.mp mem with old | recent
    · exact safe e old q ts b bind eq
    exact quiet e recent ts b (eq ▸ bind)

private theorem valid_between {first mid last : History} {r : Root}
    {new : List Kernel.Event} (grows : last = first ++ new.toArray)
    (quiet : ∀ e ∈ new, ∀ q ts b, e.kind = .refBind q ts b → q ≠ r)
    (lo : first.toList <+: mid.toList) (hi : mid.toList <+: last.toList)
    (now : Kernel.refValid last r = true) : Kernel.refValid mid r = true := by
  obtain ⟨left, l⟩ := lo
  obtain ⟨right, h⟩ := hi
  have split : left ++ right = new := by
    rw [← l, List.append_assoc, grows, FrameStep.trace_toList_append] at h
    exact List.append_cancel_left h
  rw [trace_append_of_list h] at now
  exact (valid_since right mid (fun e mem => quiet e (by
    rw [← split]
    exact List.mem_append.mpr (.inr mem))) now).1

private theorem fixed_since {env : Env} {start : EntryStart} {received : start.Formed}
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    {x : String} (steps : FixedSteps R src m xs s act x)
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    {u : Event} {ys : Path} (sub : u :: ys <:+ m :: xs)
    (trace : R.Traced src s act (u :: ys) p a inputs)
    (now : Kernel.refValid m.trace (.binding act x) = true) :
    Kernel.refValid u.trace (.binding act x) = true := by
  obtain ⟨new, grows, quiet⟩ :=
    fixed_extension know accepts formed texts once steps ex none_ sub trace
  rw [grows] at now
  exact (valid_since new u.trace quiet now).1

/-- The first reading of this trace precedes every ready frame
reading that activation on the same history. Restrict just the entry,
without moving any later transfer to an earlier machine. -/
private theorem entry_before_ready {env : Env} {start : EntryStart} {received : start.Formed}
    (ex : Execution (R.started src start received) env (m :: xs))
    {n : Event} {ys : Path} (sub : n :: ys <:+ m :: xs) {g : Frame SourcePt}
    (ready : Ready n s g) (same : g.readAct = act)
    {ms : Path} (trace : R.Traced src s act ms p a inputs) (within : ms <:+ m :: xs) :
    ∃ q b before, R.Traced src s act (n :: ys) q b before := by
  induction trace with
  | entry ms p sig a into arrival machine began =>
    obtain ⟨u, zs, h, last, out, earlier, runs, arrives, first, own, eq, way⟩ := began
    have origin := earlier.trans within
    have before : u :: zs <:+ n :: ys := by
      by_cases le : (u :: zs).length ≤ (n :: ys).length
      · exact List.suffix_of_suffix_length_le origin sub le
      have shorter := List.suffix_of_suffix_length_le sub origin (Nat.le_of_lt (Nat.lt_of_not_ge le))
      rcases List.suffix_cons_iff.mp shorter with e | old
      · cases e; exact List.suffix_refl _
      exact (arrived_before (execution_suffix _ u zs ex origin) old ready
        (same.trans own.symm) first).elim
    obtain ⟨_, _, _, _, places⟩ := machine
    refine ⟨p, a, _, .entry _ p sig a into arrival ?_
      ⟨u, zs, h, last, out, before, runs, arrives, first, own, eq, way⟩⟩
    exact ⟨u, before.subset List.mem_cons_self, congrArg (fun z : ArrivalAt (R.setting src) => z.store) eq,
      congrArg (fun z : ArrivalAt (R.setting src) => z.history) eq, places⟩
  | along _ _ _ _ _ _ _ _ _ _ ih => exact ih within
  | returned _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih within
  | later _ _ _ _ _ _ ih => exact ih ((List.suffix_cons _ _).trans within)
  | settles _ _ _ _ _ _ _ _ _ _ _ ih => exact ih within

open OtherSteps in
private theorem empty_end {σ : StateSetting} (st : State σ) {x : String}
    (old : Kernel.refValid m.trace (.binding act x) = true) :
    Kernel.refValid (m.trace.push ⟨[], .scopeEnd (endedIn st act []), [], false⟩)
      (.binding act x) = true := by
  obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid old
  have silent : Unbinding (⟨[], .scopeEnd [], [], false⟩ : Kernel.Event) :=
    fun _ _ _ kind => by cases kind
  exact Creation.valid_push last old _ (last_unbinding silent) (spares_none rfl)
    (Creation.completes_none fun _ kind => by cases kind)

structure BindingHistory (R : Reader) (src : SourceProgram) (m : Event) (xs : Path)
    (s : StrandId) (f : Frame SourcePt) (x : String) : Prop extends BindingCuts R src m xs s f x where
  atMoment : ∀ u ys, u :: ys <:+ m :: xs → ∀ g, Ready u s g → Reader.Arrives (u :: ys) s g →
    g.readAct = f.readAct → (∃ p a inputs, R.Traced src s f.readAct (u :: ys) p a inputs) →
    ∀ t ends, R.Moment src u ys s g t ends →
    ∀ st, R.stateAt src (SPt.of f.point) = some st →
    Kernel.refValid m.trace (.binding f.readAct x) = true →
    Kernel.refValid (t.trace.push ⟨[], .scopeEnd (endedIn st g.readAct ends), [], false⟩)
      (.binding g.readAct x) = true
  since : ∀ u ys, u :: ys <:+ xs → ∀ g, Ready u s g ∨ Reader.WaitsAtGuard u s g →
    g.readAct = f.readAct → (∃ p a inputs, R.Traced src s f.readAct (u :: ys) p a inputs) →
    Kernel.refValid m.trace (.binding f.readAct x) = true →
    Kernel.refValid u.trace (.binding f.readAct x) = true

theorem BindingHistory.of_steps {env : Env} {start : EntryStart} {received : start.Formed}
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (calls : ∀ u ∈ m :: xs, u.CallsOrLaunch (R.code src))
    (validity : ReadsTrace (R.setting src) (R.history src))
    (free : ¬ Race m.trace)
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (readyNow : Ready m s f ∨ Reader.WaitsAtGuard m s f)
    (returns : (f.point.callAct?.isSome && f.point.phase == memberReturnPhase) = true →
      MemberReturns R src m xs s f)
    {x : String}
    (steps : FixedSteps R src m xs s f.readAct x) : BindingHistory R src m xs s f x := by
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · intro member ms within q b before walk a1 args a2 c out ret ended now
    have returned : R.Traced src s f.readAct ms (SPt.of f.point) c out :=
      .returned ms q _ b c before out a1 args a2 walk.traced ret ended
    obtain ⟨_, _, state, _⟩ := know.covered _ _ _ (traced_run returned)
    obtain ⟨st, mem, fs, frames⟩ : ∃ st ∈ m.strands, ∃ fs, st.frames = f :: fs := by
      rcases readyNow with ⟨_, st, found, _, _, _, fs, eq⟩ | ⟨st, fs, _, _, _, _, found, _, _, eq⟩
      all_goals exact ⟨st, List.mem_of_find?_eq_some found, fs, eq⟩
    have reach := newest_reached ex
    have policy := MemberStacks.result_kept (b := R.started src start received)
      accepts.contexts formed texts once reach none_ mem frames
    have settle := siteCode_rowsSettle (c := R.started src start received)
      accepts.contexts formed (sitesFollow_of_formed formed) texts once
    have good : (R.code src).Good f.point := (SourceStops.settled settle reach st mem).1 f
      (by rw [frames]; exact List.mem_cons_self)
    have same : c = a2 ∧ ExcludesInPlace R src q ∧ ∃ pre info, SymCode.into (R.symbolic src) (SPt.of f.point) =
        .continuation q pre info [] := by
      cases ret with
      | mk _ _ _ post _ _ _ _ _ _ _ _ _ _ _ _ into _ _ _ _ _ _ taken _ =>
        obtain ⟨empty, excludes⟩ := member_empty accepts know.reads formed good policy member state into
        subst post
        cases taken
        exact ⟨rfl, excludes, _, _, into⟩
    obtain ⟨u, prior, made, earlier, g, strand, store, events, ctl, atEnd, params,
      sub, row, point, _, ends, _, leaves, _⟩ := ended
    have path := sub.trans within
    have origin := row.before.trans ((List.suffix_cons u prior).trans path)
    obtain ⟨pt, arr, inputsN, trace⟩ := entry_before_ready ex origin row.ready row.own walk.traced within
    obtain ⟨_, grows, quiet⟩ :=
      fixed_extension know accepts formed texts once steps ex none_ origin trace
    have lo := call_history_start (execution_suffix _ u prior ex path) row ends
    obtain ⟨same, excludes, pre, info, into⟩ := same
    rw [← point] at into
    rw [same, leaves.1, (validity _ _).1]
    by_cases logged : (ctl.goesOnFrom made atEnd).trace.toList <+: m.trace.toList
    · exact valid_between grows quiet lo logged now
    have unseen : ∀ ys, ¬ (ctl.goesOnFrom made atEnd :: ys) <:+ m :: xs :=
      fun _ seen => logged (trace_before ex seen)
    cases ends with
    | joined => exact (unseen earlier origin).elim
    | host _ _ _ _ _ _ st _ _ found _ wrote =>
      have eq := Option.some.inj (found.symm.trans row.running)
      subst st
      have prefix_ := host_return_prefix (execution_suffix _ u prior ex path) row wrote
      exact (logged (prefix_.trans (trace_before ex path))).elim
    | inPlace _ _ _ _ _ _ _ _ call _ _ _ =>
      exact (excludes g point _ _ _ _ _ _ _ call).elim
    | body entry passed dests resume k rs body paramsAt =>
      obtain ⟨under, n, later, _, _, ret, _, stack, _⟩ := body.returns
      rcases return_prefix_or_pending ex path readyNow member ret stack with done | ⟨earlier_, last, equal⟩
      · exact (logged done).elim
      change prior = n :: later at last
      obtain ⟨t, evs, ran, finish⟩ := ret.row
      have agree := (returns member).finish u prior path made earlier g strand store events
        (.call entry passed dests resume) params atEnd row
        (.body entry passed dests resume k rs body paramsAt) pre info into unseen
        entry passed dests resume rfl earlier_ n later last (equal.trans ret.running.symm)
        under k rs ret t evs ran finish
      have subN := ret.before.trans ((List.suffix_cons u prior).trans path)
      have accesses := pending_accesses ex readyNow member subN ret stack ran free places agree
      have record := (FrameReach.struct_reaches (newest_reached
        (execution_suffix _ n later ex subN))).inv.record
      have traceN : R.Traced src s f.readAct (n :: later) pt arr inputsN := by
        rw [← last]
        obtain ⟨more, eq⟩ := row.before
        rw [← eq]
        exact traced_later trace more
      obtain ⟨_, growth, fixed⟩ := fixed_extension know accepts formed texts once steps ex none_ subN traceN
      subst atEnd
      exact accesses.valid record growth fixed now t s
  · rintro u ys sub g ready arrives same ⟨p, a, inputs, trace⟩ t ends moment st state now
    have old := fixed_since know accepts formed texts once steps ex none_ sub trace now
    rw [← same] at old
    rcases moment with ⟨_, rfl, rfl⟩ | ⟨n, earlier, h, strand, store, events, c, row, what⟩
    · exact empty_end st old
    obtain ⟨q, b, before, entry⟩ := entry_before_ready ex
      (row.before.trans ((List.suffix_cons u ys).trans sub)) row.ready
      (row.own.trans same) trace sub
    have atMachine : ∀ v zs, v :: zs <:+ u :: ys → earlier.length < zs.length →
        Kernel.refValid v.trace (.binding g.readAct x) = true := by
      intro v zs within later
      have under : n :: earlier <:+ v :: zs :=
        List.suffix_of_suffix_length_le (row.before.trans (List.suffix_cons _ _)) within
          (Nat.succ_le_succ (Nat.le_of_lt later))
      obtain ⟨more, eq⟩ := under
      have startTrace := traced_later entry more
      rw [eq] at startTrace
      rw [same]
      exact fixed_since know accepts formed texts once steps ex none_ (within.trans sub) startTrace now
    by_cases exits : ∃ names rel next, c = .scopeExit names rel next
    · obtain ⟨names, rel, next, rfl⟩ := exits
      obtain ⟨rfl, rfl⟩ := what
      have run := execution_suffix _ u ys ex sub
      have atRow := row.before.trans ((List.suffix_cons u ys).trans sub)
      have reach := newest_reached (execution_suffix _ n earlier ex atRow)
      have own := scope_exit_owner accepts formed texts once reach
        (calls n (atRow.subset List.mem_cons_self)) row
      obtain ⟨v, source, within, step, live, changed⟩ :=
        left_changed run ⟨row.before, row.ready, row.own, row.last⟩ (arrives_any arrives) ready.1
      have mine : source.concerns = s := by
        apply Classical.byContradiction
        intro other
        exact changed ((StrandSteps.otherKeeps reach step row.running (Ne.symm other)).trans row.running.symm)
      have turn := MemberStacks.readyStep row.ready step mine live
      have record := (FrameReach.struct_reaches reach).inv.record
      obtain ⟨y, _, found, mode, _, due, _, scopes, growth, silent, ends⟩ :=
        exit_step record (reached_bare reach) row.ready row.running row.row turn
      have path := ObjectsMade.reaches_between ys u run within
      have localSteps : FixedSteps R src u ys s f.readAct x :=
        fun v' w zs under => steps v' w zs (under.trans sub)
      obtain ⟨new, grows, quiet⟩ := fixed_extension know accepts formed texts once localSteps
        run (noneTaken_suffix xs m u ys ex none_ sub) within
        (.later v _ _ _ _ entry)
      rw [← same] at quiet
      refine exit_valid (strand := strand) (rel := rel) record growth grows silent quiet ends (fun _ => own) ?_
        st ((R.stateAt src (SPt.of g.point)).elim (names.map (Root.binding g.readAct))
          (endedIn · g.readAct (names.map (Root.binding g.readAct)))) old
      intro z hz
      refine released_before_ready (reach.tail step) path found mode (walk := z.2) ?_ ready grows
      rw [due]
      exact List.mem_map.mpr ⟨z, hz, rfl⟩
    by_cases joins : ∃ next, c = .join next
    · obtain ⟨next, rfl⟩ := joins
      obtain ⟨rfl, v, within, rfl⟩ := what
      exact empty_end st (atMachine v _ within (Nat.lt_succ_self _))
    split at what
    · exact absurd ⟨_, _, _, rfl⟩ exits
    · exact absurd ⟨_, rfl⟩ joins
    · obtain ⟨rfl, v, zs, within, later, _, _, rfl⟩ := what
      exact empty_end st (atMachine v zs within later)
  · rintro u ys sub _ _ _ ⟨p, a, inputs, trace⟩
    exact fixed_since know accepts formed texts once steps ex none_
      (sub.trans (List.suffix_cons _ _)) trace

#print axioms BindingHistory.of_steps

private theorem BindingHistory.at_reading {x : String} (h : BindingHistory R src m xs s f x)
    {u : Event} {ys : Path} (sub : u :: ys <:+ m :: xs) {g : Frame SourcePt}
    (ready : Ready u s g ∨ Reader.WaitsAtGuard u s g) (same : g.readAct = f.readAct)
    (trace : ∃ p a inputs, R.Traced src s f.readAct (u :: ys) p a inputs)
    (now : Kernel.refValid m.trace (.binding f.readAct x) = true) :
    Kernel.refValid u.trace (.binding f.readAct x) = true := by
  rcases List.suffix_cons_iff.mp sub with eq | earlier
  · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact now
  exact h.since u ys earlier g ready same trace now

theorem BindingHistory.at_walk {x : String} (h : BindingHistory R src m xs s f x)
    (reads : R.Reads src) (validity : ReadsTrace (R.setting src) (R.history src))
    {ms : Path} (walk : R.Walked src s act ms p a inputs)
    (same : act = f.readAct) (point : p = SPt.of f.point) (sub : ms <:+ m :: xs)
    {st : State (R.setting src)} (state : R.stateAt src p = some st)
    {ver : String} (root : (x, ver) ∈ st.roots)
    (now : Kernel.refValid m.trace (.binding f.readAct x) = true) :
    (R.setting src).refValid a.history (.binding f.readAct x) = true := by
  subst act
  induction walk with
  | entry ms p sig a into _ _ _ =>
    obtain ⟨fn, mem, _, part⟩ := RootsLive.in_function reads into (fun eq => by cases eq)
    obtain ⟨_, table, _, _⟩ := part_nexts R src fn
    obtain ⟨_, entry, _⟩ := reads.entry fn mem
    rw [table] at part
    have tag := entry_class entry part
    rw [point] at tag
    unfold SPt.of at tag
    dsimp only at tag
    exfalso
    split at tag <;> revert tag <;> decide
  | later u ys p a inputs _ ih =>
    exact ih point ((List.suffix_cons _ _).trans sub) state
  | settles u ys g a inputs prev ready eq _ _ _ _ =>
    exact (validity u.trace (.binding f.readAct x)).1.trans (h.at_reading sub ready eq ⟨_, _, _, prev.traced⟩ now)
  | edge u ys g p q a b before after prev ready arrives eq _ way _ _ =>
    obtain ⟨_, t, ends, moment, _, valid, _⟩ := way
    subst q
    have back := h.atMoment u ys sub g ready arrives eq ⟨_, _, _, prev.traced⟩ t ends moment st state now
    rw [← eq]
    exact (beq_iff_eq.mp (List.all_eq_true.mp (valid st state).2.1 (x, ver) root)).trans back
  | returned ms q p b c before out a1 args a2 prev ret ended _ =>
    subst p
    by_cases member : (f.point.callAct?.isSome && f.point.phase == memberReturnPhase) = true
    · exact h.member member ms sub q b before prev a1 args a2 c out ret ended now
    cases ret with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ into _ _ _ _ _ _ _ _ =>
      obtain ⟨fn, mem, _, part⟩ := RootsLive.in_function reads into (fun eq => by cases eq)
      obtain ⟨_, table, _, _⟩ := part_nexts R src fn
      obtain ⟨_, entry, _⟩ := reads.entry fn mem
      rw [table] at part
      exact (continuation_class entry part (by unfold SPt.of; dsimp only; rw [ite_eq_right member]; rfl)).elim

/-- Settling uses the named binding only for a parameter that cannot
be rebound. The walk determines which history to compare. -/
theorem HistoryRows.settlement {w : Witness R} {track : ActId → FormalTracking}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {n : Event} {ys : Path} (rows : HistoryRows w src (m :: xs) track)
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (ex : Execution (R.started src start received) env (m :: xs))
    (validity : ReadsTrace (R.setting src) (R.history src))
    (sub : n :: ys <:+ m :: xs)
    (walk : R.Walked src s f.readAct (n :: ys) (SPt.of f.point) a inputs)
    (place : (R.reading src n ys s f).place = a.place)
    (bindings : ∀ r d, (track f.readAct).used r → (track f.readAct).known.lookup r = some d →
      BindingHistory R src n ys s f d.parameter) :
    (track f.readAct).before a (R.reading src n ys s f) := by
  obtain ⟨st, _, state, _⟩ := know.covered _ _ _ (traced_run walk.traced)
  obtain ⟨fn, _, member, name, _, eq, _⟩ := rows _ _ _ _ _ _ sub walk.traced st state
  rw [eq] at bindings ⊢
  intro r d used found live
  have lookup : (knownOf R src fn).lookup r = some d := found
  obtain ⟨wf, known⟩ := known_state accepts know.reads know.laws state member name
  obtain ⟨⟨ver, root⟩, _⟩ := parameter_roots accepts know.reads know.laws state r d (by
    rw [KnownReferents.formal_known wf, known]
    exact lookup)
  have now := (unended_iff know accepts ex walk.traced sub member name place lookup).mp live
  apply (unended_iff know accepts ex walk.traced sub member name (b := a) rfl lookup).mpr
  exact (bindings r d used found).at_walk know.reads validity walk rfl rfl
    (List.suffix_refl _) state root ((validity n.trace (.binding f.readAct d.parameter)).1.symm.trans now)

#print axioms HistoryRows.settlement

end Kernel.SafetyAssembly.Input
