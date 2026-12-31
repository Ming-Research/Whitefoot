module

public import Whitefoot.DescribeProof.SiteOnward
public import Whitefoot.DescribeProof.SiteReturn
public import Whitefoot.DescribeProof.SiteTargets
public import Whitefoot.CleanupTransfers
public import Whitefoot.OwnProofs.Common

/-!
# The steps of an overlap site (part L8, #2024)

A member's return leads on from the point after its statement's call to the
next member's statement or to the point the site goes on at (`returns`). With
the step that begins the members (`launches`) that is all an overlap site does
of its own, where its members run in order (`siteStepsTaken`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace SiteSteps

open _root_.Kernel.DescribeProof.Formed ReadyArrivalsProof FormsProof SitePlaces Others StrandLocal

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- What a test of an optional value asks: that each value there passes it. -/
private theorem all_of_some {α : Type} {p : α → Bool} : ∀ {o : Option α}, (∀ x, o = some x → p x = true) → o.all p = true
  | none, _ => rfl
  | some x, h => h x rfl

/-- The arrival a machine gives places each binding of a state at the
activation's own. -/
theorem reading_placed {σ : StateSetting} (st : State σ) {hist : Array Event → σ.History}
    {w : Option (ArrivalState SourcePt)} {s : StrandId} {f : Frame SourcePt} {m : Machine SourcePt} :
    Reader.bindingsPlaced st f.readAct (arrivalRead σ hist referentBinding w s f m) = true := by
  refine List.all_eq_true.2 fun x _ => ?_
  show ((referentBinding x.1).isSome || placesAt _ _ f.readAct referentBinding x.1 == _) = true
  unfold placesAt
  cases referentBinding x.1 with
  | some _ => rfl
  | none => exact beq_self_eq_true _

/-- An arrival has what a later store holds, where that store is kept at the
bindings above the activation's origin and the arrival places each root at one. -/
theorem reading_holds {σ : StateSetting} (st : State σ) {o : StrandId} {a : ArrivalAt σ} {t : Store}
    (kept : SameOn (AboveOrigin o) a.store t) (ok : Lineage.Roots t)
    (placed : ∀ r p, a.place r = some p → AboveOrigin o p.root) : Reader.holdsAt st t a = true := by
  refine List.all_eq_true.2 fun x _ => (Bool.or_eq_true _ _).mpr (.inr ?_)
  refine all_of_some fun p at_ => all_of_some fun h held => ?_
  have near := placed x.1 p at_
  refine (Bool.and_eq_true _ _).mpr ⟨?_, (Bool.or_eq_true _ _).mpr (.inr (List.all_eq_true.2 fun q mem => ?_))⟩
  · have eq : t.get? p = a.store.get? p := kept.get? p.path near
    show sameHeld (a.store.get? p) (some h) = true
    rw [← eq, held]
    exact sameHeld_self _
  · have above : AboveOrigin o q.root := by
      have among : q ∈ h.places := by
        cases h with
        | ref _ _ => exact ref_places.2 (.inl (List.mem_singleton.1 mem))
        | range _ _ _ => exact range_places.2 (.inl mem)
        | owned _ => exact absurd mem List.not_mem_nil
      have root : t.root? p.root = some h := by
        obtain ⟨root, path⟩ := p
        cases path with
        | nil => exact held
        | cons e rest =>
          exfalso
          unfold Store.get? at held
          cases found : t.root? root with
          | none => simp [found] at held
          | some v =>
            cases v with
            | owned v =>
              simp only [found, Option.map_eq_some_iff] at held
              obtain ⟨_, _, rfl⟩ := held
              exact absurd mem List.not_mem_nil
            | ref _ _ => simp [found] at held
            | range _ _ _ => simp [found] at held
      obtain ⟨b, name, eq, inside⟩ := ok.lookup root q among
      intro c other eq'
      exact (inside c other eq').trans (near b name eq)
    have eq : t.get? q = a.store.get? q := kept.get? q.path above
    show sameHeld (a.store.get? q) (t.get? q) = true
    rw [eq]
    exact sameHeld_self _

/-- `SiteStepsTake.returns`: a member's return leads on by its statement's
edge, which makes no act. -/
theorem returns {m : Machine SourcePt} {prior : List (Machine SourcePt)} (accepts : R.Accepts src) (reads : R.Reads src)
    (known : MemberStacks.SourceRowsTo (R.started src start received) env m)
    (rows : ∀ n ∈ m :: prior, RowsStayLocalIn (R.started src start received) env n) (laws : StateLaws (R.setting src))
    (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (validity : ReadsTrace (R.setting src) (R.history src))
    (so : DescribedSoFar (R := R) src env start received m prior) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {p : SourcePt} (point : R.lastPoint src prior s f = some p)
    (member : p.returnsMember = true) : R.ReachedFrom src m prior s f (SPt.of p) := by
  have ex := so.execution
  have wf := accepted_wellFormed R src accepts reads laws
  obtain ⟨made, earlier, g, rfl, left, rfl, called, below, frame, stored, valid⟩ :=
    MemberStacks.returned known rows ex so.inOrder ready arrives point member
  have own : g.readAct = f.readAct := left.2.2.1
  have resumed := SiteTargets.resumes accepts reads called member below frame
  -- The record before the step, which is that of the machine the return left.
  obtain ⟨r, record, last⟩ : ∃ r, recordOf R src (made :: earlier) s f.readAct = some r ∧ r.last = g.point :=
    Option.map_eq_some_iff.mp point
  obtain ⟨r', record', took'⟩ := member_record ex arrives record (by rw [last]; exact resumed.apart)
  obtain ⟨place, entry⟩ := places_kept ex arrives point resumed.closed made earlier left fun _ h => h
  have tookBefore := took_left (R := R) (src := src) (g := g) own record record
  -- The run where the member returned.
  obtain ⟨inputs, walked, follow, _, started⟩ :=
    (so.before (made :: earlier) (List.suffix_refl _)).1 s g left.2.1 resumed.source
  rw [own] at walked
  have state := run_stated accepts reads (traced_run walked.traced)
  obtain ⟨st, at_⟩ := state
  -- The arrivals on the way have the machine's bindings and contents, and count
  -- the references valid that it does.
  have same : ∀ q (took : String → Option Nat), R.ValidIn src f.readAct m.view [] q
      { R.reading src made earlier s g with took := took } := by
    intro q took T _
    have placed : Reader.bindingsPlaced T f.readAct (R.reading src made earlier s g) = true := by
      rw [← own]
      exact reading_placed T
    have holds : Reader.holdsAt T m.store (R.reading src made earlier s g) = true := by
      refine reading_holds T stored (stores_local rows ex m List.mem_cons_self) fun _ q found => ?_
      have near := placed_local (R := R) (src := src) (stores_local (fun n hn => rows n (List.mem_cons_of_mem _ hn)) (execution_tail ex).2) s g found
      rw [own] at near
      exact near
    refine ⟨placed, List.all_eq_true.2 fun x _ => beq_iff_eq.2 ?_, holds⟩
    show (R.setting src).refValid (R.history src made.trace) (.binding f.readAct x.1) =
      refValid (m.trace.push ⟨[], .scopeEnd [], [], false⟩) (.binding f.readAct x.1)
    rw [(validity made.trace _).1, SiteHistory.valid_nothing rfl, valid]
  obtain ⟨took, to_, way, follows, joined⟩ := goes_way laws formed wf parts same (resumed.goes st at_) ⟨st, at_⟩ follow
  rw [← resumed.point] at way follows
  -- The machine's arrival is the way's last.
  have tookOne : (R.reading src m (made :: earlier) s f).took = took := by
    funext x
    show (recordOf R src (m :: made :: earlier) s f.readAct).bind (·.took.lookup x) = took x
    have before : (R.reading src made earlier s g).took x = r.took.lookup x := by
      rw [tookBefore]
      show (recordOf R src (made :: earlier) s f.readAct).bind (·.took.lookup x) = _
      rw [record, Option.bind_some]
    rw [record', Option.bind_some, took']
    rcases joined with ⟨alone, same⟩ | ⟨j, i, join, index, same⟩
    · rw [alone, same, before]
    · rw [join, last, index, same]
      show (setTook r.took j (some i)).lookup x = if x == j then some i else (R.reading src made earlier s g).took x
      rw [before]
      exact took_lookup j i x r.took
  have earlierRun := (execution_tail ex).2
  obtain ⟨settles, _, keeps⟩ := kept_reading (Z := AboveOrigin f.readAct.1) (c := R.symbolic src)
    (derives := R.derives src) (q := SPt.of f.point) (a := { R.reading src made earlier s g with took := took })
    (a' := R.reading src m (made :: earlier) s f) (inputs := to_) (fun state found => wf _ state found) entry place
    tookOne stored (constants_kept (newest_reached earlierRun) (newest_reached ex))
    fun _ _ _ _ q found => by
      have near := placed_local (R := R) (src := src) (stores_local (fun n hn => rows n (List.mem_cons_of_mem _ hn)) earlierRun) s g found
      rw [own] at near
      exact near
  -- The row the activation left by.
  obtain ⟨strand, running⟩ : ∃ strand, made.strand? s = some strand := by
    obtain ⟨_, x, found, _⟩ := left.2.1
    exact ⟨x, found⟩
  obtain ⟨store, events, ctl, ran⟩ := left_row ex left (arrives_any arrives) ready.1 running
  obtain rfl := (MemberStacks.return_row (c := R.code src) called member ran).2.2
  have row : CallRow R src (made :: earlier) s f.readAct made earlier g strand store events (.ret []) :=
    { before := left.1, ready := left.2.1, own, last := left.2.2.2, running, row := ran }
  have moment : R.Moment src m (made :: earlier) s f m.view [] := by
    refine .inr ⟨made, earlier, g, strand, store, events, .ret [], row, rfl, m, made :: earlier,
      List.suffix_refl _, Nat.lt_succ_self _, ?_, fun x between _ lo hi => ?_, rfl⟩
    · obtain ⟨_, x, found, _, _, mode, callers, frames⟩ := ready
      exact ⟨x, f, callers, found, mode, frames, rfl⟩
    · simp only [List.length_cons] at hi
      omega
  refine ⟨R.reading src made earlier s g, inputs, _, to_, .later m _ _ _ _ walked,
    .row made earlier g strand store events (.ret []) inputs row, tookBefore,
    ⟨m.view, [], moment, way, fun n later g' args acts info start within => .inl ?_⟩, settles, keeps follows, ?_⟩
  · refine started n later g' args acts info ?_ (by rw [own]; exact inReach_within within (List.suffix_cons _ _))
    rw [own]
    obtain ⟨⟨n', sub, changed⟩, there, mine, begun, given⟩ := start
    refine ⟨⟨n', ?_, changed⟩, there, mine, begun, given⟩
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · exfalso
      obtain ⟨_, back⟩ := List.cons.inj eq
      obtain ⟨atMade, _⟩ := List.cons.inj back
      subst atMade
      obtain rfl := ready_frame left.2.1 there
      obtain ⟨_, _, _, _, _, _, _, _, ran'⟩ := begun
      cases (MemberStacks.return_row (c := R.code src) called member ran').2.2
    · exact shorter
  · intro state _ v _ _
    rw [resumed.slots]
    rfl

/-- Each row that leads to `last` names only places its frame may name, where
the machines one step before it have no race. A machine no step leads to took
no row. -/
theorem rows_local_at {C P : Type} [Code C P] {c : C} {env : Env} (places : RowsNameTheirPlaces (P := P) c env)
    (last : Machine P) (quiet : ∀ (u : Machine P) (from_ : StepSource), Reaches c env (Machine.start c) u →
      stepAt c env u from_ = some last → ¬ Race u.trace) : RowsStayLocalIn c env last := by
  by_cases stepped : ∃ (u : Machine P) (from_ : StepSource), Reaches c env (Machine.start c) u ∧
      stepAt c env u from_ = some last
  · obtain ⟨u, from_, reach, step⟩ := stepped
    exact places u last from_ reach (quiet u from_ reach step) step
  · have never : ∀ {m0 m1 : Machine P} {from_ : StepSource}, Reaches c env (Machine.start c) m0 →
        stepAt c env m0 from_ = some m1 → Reaches c env m1 last → False := by
      intro m0 m1 from_ reach step rest
      rcases rest.last with rfl | ⟨u, from', reach', step'⟩
      · exact stepped ⟨m0, from_, reach, step⟩
      · exact stepped ⟨u, from', reaches_append (reach.tail step) reach', step'⟩
    refine ⟨fun m0 st _ _ _ _ _ taken => ?_, fun m0 m1 st _ _ _ _ reach step rest => (never reach step rest).elim,
      fun m0 st _ _ _ _ _ _ _ taken => ?_, fun m0 st _ _ _ _ _ _ _ _ passes mem mode => ?_⟩
    · obtain ⟨reach, m1, step, rest⟩ := taken
      exact (never (from_ := .strand st.id) reach step rest).elim
    · obtain ⟨reach, m1, step, rest⟩ := taken
      exact (never (from_ := .strand st.id) reach step rest).elim
    · exfalso
      obtain ⟨reach, rest⟩ := passes
      rcases rest.last with rfl | ⟨u, from', reach', step'⟩
      · rcases reach.last with rfl | ⟨u, from', reach', step'⟩
        · obtain rfl := List.mem_singleton.mp mem
          cases mode
        · exact stepped ⟨u, from', reach', step'⟩
      · exact stepped ⟨u, from', reaches_append reach reach', step'⟩

theorem rows_local {C P : Type} [Code C P] {c : C} {env : Env} (places : RowsNameTheirPlaces (P := P) c env)
    (free : RaceFreeRuns c env) (last : Machine P) : RowsStayLocalIn c env last :=
  rows_local_at places last fun u _ reach _ => free u reach

/-- The steps that begin and end a site's members at one history. The rows are
those whose steps it took, the places are those of its machines, and no answer,
realization or absence of a race is read of any other machine. -/
theorem site_members {m : Machine SourcePt} {prior : List (Machine SourcePt)} (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (validity : ReadsTrace (R.setting src) (R.history src))
    (sites : SitesFormed (R.code src)) (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (known : MemberStacks.SourceRowsTo (R.started src start received) env m)
    (rows : ∀ n ∈ m :: prior, RowsStayLocalIn (R.started src start received) env n)
    (so : DescribedSoFar (R := R) src env start received m prior) : SiteMembersTake R src env start m prior where
  launches := fun _ _ ready launch =>
    launches reads known sites rows (accepted_wellFormed R src accepts reads laws) validity so.execution so.inOrder ready launch
  returns := fun _ _ ready arrives _ point member =>
    returns accepts reads known rows laws formed parts validity so ready arrives point member

/-- The same with the step that reads what a site's members are given, which is
`prepares` in `SitePrepares.lean`. -/
theorem site_steps {m : Machine SourcePt} {prior : List (Machine SourcePt)} (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (validity : ReadsTrace (R.setting src) (R.history src))
    (sites : SitesFormed (R.code src)) (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (known : MemberStacks.SourceRowsTo (R.started src start received) env m)
    (rows : ∀ n ∈ m :: prior, RowsStayLocalIn (R.started src start received) env n)
    (prepares : ∀ s f, Ready m s f → Reader.Prepares (m :: prior) s f → StepKeepsArrival R src m prior s f)
    (so : DescribedSoFar (R := R) src env start received m prior) : SiteStepsTake R src env start m prior :=
  ⟨site_members accepts reads laws validity sites formed parts known rows so, prepares⟩

/-- Where an overlap site's members run in order, the steps that begin and end
them are those of the activation that reached it. -/
theorem _root_.Kernel.siteStepsTaken : SiteStepsTaken := by
  intro formed parts R w permits src env start received h sites free m prior so
  have rows := rows_local (P := SourcePt) h.contexts.places free
  exact site_members h.accepts h.reads h.laws h.validity h.contexts.sites (formed R src h.accepts h.reads)
    (fun p q e eacts acts info est st T => parts formed R src h.accepts h.reads h.laws q e p eacts acts info est st T)
    ((sourceRows h sites).to m) (fun n _ => rows n) so

end SiteSteps
end DescribeProof
end Kernel
