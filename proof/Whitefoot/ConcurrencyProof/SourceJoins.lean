import Whitefoot.ConcurrencyProof.OwedRows
import Whitefoot.ConcurrencyProof.SourceTails
import Whitefoot.SourceSitesFollow

/-!
# No strand of an accepted source is stuck for a start's join

Each point an execution of a source's code reaches is one of the source's own,
whose phase fits its statement, or a member's entry or return at its site
(`SiteCode.Good`). At each of them the row changes what is owed a join as its
control changes the contexts started and not joined (`rowAt_onward`): in an
accepted source by the construct table's rows, and at an overlap site because
no join stands between two of its members (`SitesFollow`). So the invariant of
`JoinsOwed.lean` holds along every execution, and a reason of chapter 12 a
strand is stuck for is of an atomic statement's beginning, of its guard or of
a member that waits (`siteCode_contextStops`): never of a join, nor of a start
of a host function (`siteCode_joinsDefined`) [WAIT-3].

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel

open DescribeProof.Formed OwedJoins OwedRows RowReasons

variable {c : SiteCode} {ty : SourceTyping} {pt : SourcePt} {act : ActId}

/-- A point an execution of a source's code reaches. -/
def SiteCode.Good (c : SiteCode) (pt : SourcePt) : Prop :=
  Steady c.base.source pt ∨ (∃ s, c.siteAt pt = some s) ∧ pt.caller ≠ none

theorem SiteCode.Good.placed (h : c.Good pt) : c.Placed pt := h.elim (fun h => .inl h.1) fun h => .inr h.1

namespace SourceJoins

theorem onto_mono {P : Type} {G G' : P → Prop} (more : ∀ p, G p → G' p) {ctl : Control P} (h : ctl.Onto G) :
    ctl.Onto G' := by
  cases ctl <;> first
    | exact more _ h
    | exact ⟨more _ h.1, more _ h.2⟩
    | exact ⟨fun e he => more _ (h.1 e he), more _ h.2⟩
    | exact trivial

/-- A row that settles over one set of points and goes on at another's settles
over that. -/
theorem settles_onto {P : Type} {G G' : P → Prop} {row : Row P} (ends : RowEnds (Control.Settled G) RowFine row) :
    RowFinishes (Control.Onto G') row → RowEnds (Control.Settled G') RowFine row := by
  induction ends with
  | read p k _ ih =>
    intro goes
    cases goes with
    | read _ _ g => exact .read p k fun h => ih h (g h)
  | consume p k _ ih =>
    intro goes
    cases goes with
    | consume _ _ g => exact .consume p k fun h => ih h (g h)
  | write p v n _ ih =>
    intro goes
    cases goes with
    | write _ _ _ g => exact .write p v n (ih g)
  | claim p u k _ ih =>
    intro goes
    cases goes with
    | claim _ _ _ g => exact .claim p u k fun h => ih h (g h)
  | outside why fine => exact fun _ => .outside why fine
  | finish ctl h =>
    intro goes
    cases goes with
    | finish _ g =>
      refine .finish ctl ?_
      cases ctl <;> first
        | exact g
        | exact h
        | exact ⟨g.1, h.2.1, g.2⟩
        | exact ⟨h.1, g⟩

/-! ## The rows of a site -/

/-- The members of a site owe what its first statement does. -/
theorem member_owed (formed : SitesFormed c) (follow : SitesFollow c) {s : SourceSite} (hs : s ∈ c.sites)
    {f : SourceFn} (fn : c.base.source.fn? s.fn = some f) : ∀ j, j < s.count →
      (∃ t, stmtAt f.body (s.member j) = some t ∧ spawnBinding? t = none) ∧
        ∀ x, Owed f.body (s.member j) 0 x ↔ Owed f.body s.first 0 x := by
  obtain ⟨_, _, f', fn', entries⟩ := formed s hs
  rw [fn] at fn'
  cases fn'
  have at_ : ∀ j, j < s.count → ∃ t, stmtAt f.body (s.member j) = some t ∧ spawnBinding? t = none := by
    intro j lt
    obtain ⟨e, ok⟩ := entries ([], 0) (s.member j) (List.mem_map.2 ⟨j, List.mem_range.2 lt, rfl⟩)
    obtain ⟨_, pi, _, _, _, info, _, kind, _⟩ := siteMember_call ok
    unfold posInfo at info
    obtain ⟨t, there, eq⟩ := Option.map_eq_some_iff.1 info
    subst eq
    have kind : t.stmt.prod = "expr_stmt" := kind
    exact ⟨t, there, not_start (by rw [kind]; decide)⟩
  intro j
  induction j with
  | zero => exact fun lt => ⟨at_ 0 lt, fun x => by simp [Owed, SourceSite.member]⟩
  | succ j ih =>
    intro lt
    refine ⟨at_ _ lt, fun x => ?_⟩
    obtain ⟨⟨t, there, other⟩, same⟩ := ih (by omega)
    obtain ⟨a, next, eq⟩ := Option.map_eq_some_iff.1 (follow s hs f fn j lt)
    have owed : Owed f.body a.1.1 a.1.2 x ↔ Owed f.body (s.member j) 0 x :=
      (following_owed there next).trans (after_other there other)
    rw [eq] at owed
    exact owed.trans (same x)

theorem entry_good {s : SourceSite} (hs : s ∈ c.sites) {caller : ActId} {p : SPos} (hp : p ∈ s.positions) :
    c.Good (s.entry caller p) := by
  rcases entry_placed hs (caller := caller) hp with plain | site
  · cases plain
  · exact .inr ⟨site, fun none_ => by cases none_⟩

theorem site_onward (formed : SitesFormed c) (follow : SitesFollow c) {s : SourceSite} (hs : s ∈ c.sites)
    (fnEq : s.fn = pt.fn) (first : s.first = pt.pos) (zero : pt.phase = 0) (plain : pt.caller = none) :
    RowFinishes (fun ctl => (sourceOwing c.base.source).Keeps pt act ctl ∧ ctl.Onto c.Good)
      (siteRow c.base.params c.base.source s act) := by
  obtain ⟨_, _, f, fn, entries⟩ := formed s hs
  obtain ⟨ms, launch, each⟩ := mapM_ok_each (entries act)
  have members := member_owed formed follow hs fn
  simp only [siteRow, fn, launch]
  split
  · exact .outside _
  · rename_i last target found
    obtain ⟨p, end_, eq⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨a, next, eq⟩ := Option.map_eq_some_iff.1 eq
    cases eq
    obtain ⟨j, lt, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? end_)
    obtain ⟨⟨t, there, other⟩, same⟩ := members j (List.mem_range.1 lt)
    have goes : Goes f.body (s.member j) (stmtContinuation posInfo f (s.member j) target).1 := by
      unfold stmtContinuation
      split
      · exact goes_next there other next
      · refine goes_own (fun t' at'' => ?_) (own_quiet (.inl rfl))
        rw [there] at at''
        cases at''
        exact other
    have fn' : c.base.source.fn? pt.fn = some f := by
      rw [← fnEq]
      exact fn
    have ten : pt.phase ≠ memberReturnPhase := by
      rw [zero]
      decide
    refine .finish _ ⟨⟨fun e he => ?_, fun k => ?_, fun whole => ?_, fnEq⟩, fun e he => ?_, .inl ⟨rfl,
      goes.runs.2.2.1, fun f' found => ?_⟩⟩
    · obtain ⟨p, _, ok⟩ := each e he
      rw [(siteMember_call ok).1]
      rintro k ⟨none_, _⟩
      cases none_
    · refine Iff.trans (owes_point fn rfl goes.runs.2.2.1) (Iff.trans ?_ (owes_point fn' plain ten).symm)
      refine and_congr_left fun _ => ?_
      rw [zero, ← first]
      exact (goes.owed k.1).trans (same k.1)
    · obtain ⟨_, _, _, _, _, f', found, starts⟩ := whole
      rw [fn'] at found
      cases found
      exact ⟨rfl, goes.runs.2.2.1, goes.runs.1, goes.runs.2.1, goes.runs.2.2.2, f, fn, starts⟩
    · obtain ⟨p, hp, ok⟩ := each e he
      rw [(siteMember_call ok).1]
      exact entry_good hs hp
    · have found : c.base.source.fn? s.fn = some f' := found
      rw [fn] at found
      cases found
      exact goes.fits

theorem member_onward (formed : SitesFormed c) {s : SourceSite} (hs : s ∈ c.sites) (fnEq : s.fn = pt.fn)
    (hp : pt.pos ∈ s.positions) {caller : ActId} (called : pt.caller = some caller) :
    RowFinishes (fun ctl => (sourceOwing c.base.source).Keeps pt act ctl ∧ ctl.Onto c.Good)
      (memberCallRow c.base.params c.base.source pt caller) := by
  obtain ⟨_, _, f, fn, entries⟩ := formed s hs
  obtain ⟨e, eq⟩ := entries caller pt.pos hp
  obtain ⟨_, pi, call, rest, ⟨g, args⟩, info, kids, kind, callee, moves⟩ := siteMember_call eq
  rw [fnEq] at fn
  simp only [memberCallRow, fn, Option.bind_some, info, kind, moves, kids, List.head?_cons, callee, beq_self_eq_true,
    ↓reduceIte]
  refine callRow_ends_at fun e ps args r entry resumed => ?_
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp resumed
  have none_ : ∀ k, ¬ (sourceOwing c.base.source).owes pt k := by
    rintro k ⟨plain, _⟩
    rw [called] at plain
    cases plain
  refine ⟨⟨entry_clear (callOf_fn callee) entry, fun k => ⟨?_, fun h => absurd h (none_ k)⟩, ?_, rfl⟩,
    .inl (entry_steady entry), .inr ⟨?_, fun none_ => by cases none_⟩⟩
  · rintro ⟨plain, _⟩
    have plain : some caller = none := plain
    cases plain
  · rintro ⟨plain, _⟩
    rw [called] at plain
    cases plain
  · refine Option.isSome_iff_exists.mp ?_
    unfold SiteCode.siteAt
    rw [List.find?_isSome]
    refine ⟨s, hs, ?_⟩
    rw [memberReturn_returns]
    simp [memberReturn, fnEq, hp]

/-! ## The rows of the code -/

/-- Each row of an accepted source's code changes what is owed a join as its
control says, and goes on at points of the source. -/
theorem rowAt_onward (accepts : sourceRejections c.base.params c.base.source ty = []) (formed : SitesFormed c)
    (follow : SitesFollow c) (texts : ReaderTexts c.base.params c.base.source) (good : c.Good pt) :
    RowFinishes (fun ctl => (sourceOwing c.base.source).Keeps pt act ctl ∧ ctl.Onto c.Good) (Code.rowAt c pt act) := by
  show RowFinishes _ (c.rowAt pt act)
  cases site : c.siteAt pt with
  | none =>
    have steady : Steady c.base.source pt := by
      rcases good with steady | ⟨⟨s, found⟩, _⟩
      · exact steady
      · rw [site] at found
        cases found
    simp only [SiteCode.rowAt, site]
    exact (sourceRow_onward accepts texts steady).mono fun _ h => ⟨h.1, onto_mono (fun _ => .inl) h.2⟩
  | some s =>
    have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
    have at_ := List.find?_some site
    cases called : pt.caller with
    | some caller =>
      by_cases returns : pt.returnsMember = true
      · simp only [SiteCode.rowAt, site, called, returns, ↓reduceIte]
        have inside : pt.caller ≠ none := fun plain => by
          rw [called] at plain
          cases plain
        exact .finish _ ⟨⟨fun k owes => inside owes.1, fun whole => inside whole.1⟩, trivial⟩
      · simp only [SiteCode.rowAt, site, called, returns, Bool.false_eq_true, ↓reduceIte]
        simp only [called, Option.isSome_some, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at at_
        exact member_onward formed hs at_.1 at_.2.2 called
    | none =>
      simp only [SiteCode.rowAt, site, called]
      simp only [called, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at at_
      exact site_onward formed follow hs at_.1 at_.2.1 at_.2.2 called

theorem entry_kept : c.Good (Code.entry c) ∧ (sourceOwing c.base.source).Clear (Code.entry c) := by
  show c.Good c.base.source.entryPt ∧ (sourceOwing c.base.source).Clear c.base.source.entryPt
  unfold Source.entryPt
  cases main : c.base.source.fn? "main" with
  | none =>
    refine ⟨.inl ⟨rfl, by show (0 : Nat) ≠ 10; decide, fun f found => ?_⟩, ?_⟩
    · have found : c.base.source.fn? "main" = some f := found
      rw [main] at found
      cases found
    · rintro k ⟨_, _, f, found, _⟩
      have found : c.base.source.fn? "main" = some f := found
      rw [main] at found
      cases found
  | some f =>
    exact ⟨.inl (entry_steady (ps := (entryWith f).2) rfl), entry_clear (ps := (entryWith f).2) (fn_self main) rfl⟩

theorem kept {c : Started SiteCode} (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source) :
    (sourceOwing c.code.base.source).Kept c c.code.Good :=
  ⟨(entry_kept (c := c.code)).2, fun _ _ good =>
    (rowAt_onward (c := c.code) accepts formed follow texts good).mono fun _ h => h.1⟩

/-- A point's phase fits the statement its row carries out, so a join point's
row finds the start it joins; and acceptance leaves no start of a host
function, which takes a reference where it waits, and no self-tail call inside
an atomic block; and where the rows read which states settle once as the
judgment does, no atomic statement on two that may change more than once
[WAIT-3, SHARE-2]. -/
theorem rows_stand (accepts : sourceRejections c.base.params c.base.source ty = [])
    (texts : ReaderTexts c.base.params c.base.source) (once : ty.SettlesAsRows c.base.params c.base.source)
    (good : c.Good pt) (plain : pt.caller = none) {f : SourceFn}
    {pi : PosInfo} {s : Tree} (fn : c.base.source.fn? pt.fn = some f) (info : posInfo f pt.pos = some pi)
    (rows : s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) :
    RowStands c.base.params c.base.source f pt s := by
  have fits : Fits f.body pt.pos pt.phase := by
    rcases good with steady | ⟨_, member⟩
    · exact steady.2.2 f fn
    · exact absurd plain member
  obtain ⟨t, at', stmt⟩ : ∃ t, stmtAt f.body pt.pos = some t ∧ pi.stmt = t.stmt := by
    unfold posInfo at info
    obtain ⟨t, at', eq⟩ := Option.map_eq_some_iff.1 info
    exact ⟨t, at', by rw [← eq]⟩
  have carried : SourceStarts.Carries pi.scope t.stmt s := by
    rw [stmt] at rows
    exact rows
  have hf : f ∈ c.base.source.fns := List.mem_of_find?_eq_some fn
  have name : f.name = pt.fn := by simpa using List.find?_some fn
  refine ⟨fun h => ?_, fits.whole, ?_, ?_, ?_⟩
  · obtain ⟨t', ⟨x, ck⟩, there, start⟩ := fits.joins h
    rw [at'] at there
    cases there
    obtain ⟨a, y, b, d, ck', shape, _, form, _, marked⟩ := carried_binding carried start
    have there := stmtAt_snoc pt.pos.dropLast f.body (pt.pos.getLast?.getD 0) (statement_even at')
    rw [← (snoc_of_statement at').1, at'] at there
    obtain ⟨ss, block, _⟩ := Option.bind_eq_some_iff.1 there.symm
    refine ⟨?_, by rw [block]; rfl⟩
    rw [shape] at form ⊢
    rw [SourceStarts.letCall_binding form marked]
    rfl
  · intro e target as here given fn' writes ends kind
    obtain ⟨ck, g, call, callee, at_⟩ := SourceStarts.instanceOf_marked given
    have startable : SourceStarts.Startable c.base.params c.base.source f.name (.node "call" ck) := by
      rcases here with ⟨prod, rhs, right, expr⟩ | ⟨prod, d, rest, kids, rfl⟩
      · exact (SourceStarts.let_start accepts hf at' carried prod right expr call).2
      · exact SourceStarts.whole_startable accepts hf at' carried prod kids call
    rcases startable with ⟨g', gf, names, _⟩ | ⟨g', target', _, same, waits, refs⟩
    · rw [callee] at names
      cases names
    · rw [name, at_] at same
      cases same
      obtain ⟨tok, from'⟩ := instanceOf?_target given
      exact texts.host _ _ _ _ _ _ from' kind waits refs
  · intro prod e as one tail around
    rw [SourceTails.tail_outside accepts (fn_self fn) at' carried prod one tail] at around
    cases around
  · intro kind ph
    rcases rows with rfl | ⟨m, moves, rfl⟩
    · have one := SourceTails.changing_one accepts hf at' (by rw [← stmt]; exact kind)
      rw [name, ← stmt] at one
      exact SourceTails.objects_one once one
    · exact absurd kind (partMove_not_atomic moves)

end SourceJoins

open SourceJoins

variable {c : Started SiteCode}

theorem siteCode_rowsSettle (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) :
    RowsSettle c c.code.Good :=
  ⟨(entry_kept (c := c.code)).1, fun _ act good => settles_onto
    (SiteCode.rowAt_ends (c := c.code) formed texts good.placed (fun plain _ _ _ => rows_stand accepts texts once good plain) act)
    ((rowAt_onward (c := c.code) accepts formed follow texts good).mono fun _ h => h.2)⟩

variable {env : Env} {m : Machine SourcePt} {s : StrandId} {why : String}

/-- Each reason a strand of an execution of an accepted source's code is stuck
for has an owner, and is none of those the code excludes, where the strand is
no member that waits. -/
theorem siteCode_stops (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source)
    (reach : Reaches c env (Machine.start c) m) (free : ¬ MemberWaits c m s)
    (h : stepStrand c env m s = .stop (.stuck why)) : Fine why :=
  SourceStops.fine (siteCode_rowsSettle accepts formed follow texts once) reach free h

private theorem contextReasons (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source)
    (reach : Reaches c env (Machine.start c) m) (h : stepStrand c env m s = .stop (.stuck why))
    (owner : stuckOwner why = some .contexts) :
    (MemberWaits c m s ∧ why = whyMemberHost) ∨ why ∈ statementStops ∨ why ∈ guardStops := by
  have settle := siteCode_rowsSettle accepts formed follow texts once
  rcases SourceStops.stopped settle reach h with fine | stop
  · have text := context_text owner
    simp only [contextTexts, List.mem_append] at text
    have own : why ∉ machineStops := fine.2
    simp only [machineStops, List.mem_append, not_or] at own
    rcases text with ((code | join) | statement) | guard
    · exact absurd code fine.1.2
    · exact absurd join own.2
    · exact absurd statement own.1.1
    · exact absurd guard own.1.2
  · exact Owing.joined (kept accepts formed follow texts) settle reach stop

/-- A strand of an execution of an accepted source's code stuck for a reason of
chapter 12's is so for one of an atomic statement's beginning or of its guard,
where it is no member that waits. -/
theorem siteCode_contextStops (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source)
    (reach : Reaches c env (Machine.start c) m) (free : ¬ MemberWaits c m s)
    (h : stepStrand c env m s = .stop (.stuck why)) (owner : stuckOwner why = some .contexts) :
    why ∈ statementStops ∨ why ∈ guardStops :=
  (contextReasons accepts formed follow texts once reach h owner).resolve_left fun member => free member.1

/-- WAIT-3: each context an accepted source starts is joined where the rows
say, before its activation leaves, and has a result for the binding that waits
for one; and no statement starts a host function. -/
theorem siteCode_joinsDefined (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) :
    JoinsAreDefined c env := by
  intro _ m s why reach stuck join
  have owner : ∀ w ∈ joinStops, stuckOwner w = some .contexts := by decide +kernel
  have apart : ∀ w ∈ joinStops, w ≠ whyMemberHost ∧ w ∉ statementStops ∧ w ∉ guardStops := by decide +kernel
  rcases contextReasons accepts formed follow texts once reach stuck (owner why join) with ⟨_, member⟩ | statement | guard
  · exact (apart why join).1 member
  · exact (apart why join).2.1 statement
  · exact (apart why join).2.2 guard

end Kernel
