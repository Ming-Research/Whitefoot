import Whitefoot.DescribeProof.SiteOnward
import Whitefoot.DescribeProof.SiteReturn
import Whitefoot.DescribeProof.SiteTargets
import Whitefoot.CleanupTransfers
import Whitefoot.OwnProofs.Common

/-!
# The steps of an overlap site (part L8, #2024)

A member's return leads on from the point after its statement's call to the
next member's statement or to the point the site goes on at (`returns`). With
the step that begins the members (`launches`) that is all an overlap site does
of its own, where its members run in order (`siteStepsTaken`).
-/

namespace Kernel
namespace DescribeProof
namespace SiteSteps

open _root_.Kernel.DescribeProof.Formed ReadyArrivalsProof FormsProof SitePlaces Others

variable {R : Reader} {src : SourceProgram} {env : Env}

/-- `SiteStepsTake.returns`: a member's return leads on by its statement's
edge, which makes no act. -/
theorem returns (accepts : R.Accepts src) (reads : R.Reads src)
    (known : MemberStacks.SourceRows (R.code src)) (sites : SitesFormed (R.code src))
    (rows : ∀ last : Machine SourcePt, RowsStayLocalIn (R.code src) env last) (laws : StateLaws (R.setting src))
    (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (validity : ReadsTrace (R.setting src) (R.history src)) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env m prior) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {p : SourcePt} (point : R.lastPoint src prior s f = some p)
    (member : p.returnsMember = true) : R.ReachedFrom src m prior s f (SPt.of p) := by
  have ex := so.execution
  have wf := accepted_wellFormed R src accepts reads laws
  obtain ⟨made, earlier, g, rfl, left, rfl, called, below, frame, stored, valid⟩ :=
    MemberStacks.returned known rows ex so.inOrder ready arrives point member
  have own : g.readAct = f.readAct := left.2.2.1
  have resumed := SiteTargets.resumes accepts reads sites called member below frame
  -- The record before the step, which is that of the machine the return left.
  obtain ⟨r, record, last⟩ : ∃ r, recordOf R src (made :: earlier) s f.readAct = some r ∧ r.last = g.point :=
    Option.map_eq_some_iff.mp point
  obtain ⟨r', record', took'⟩ := member_record ex arrives record (by rw [last]; exact resumed.apart)
  obtain ⟨place, entry⟩ := places_kept ex arrives point resumed.closed made earlier left fun _ h => h
  have tookBefore := took_left (R := R) (src := src) (g := g) own record record
  -- The run where the member returned.
  obtain ⟨inputs, traced, follow, _, started⟩ := (so.before (made :: earlier) (List.suffix_refl _)).1 s g left.2.1
  rw [own] at traced
  have state := run_stated accepts reads (traced_run traced)
  obtain ⟨st, at_⟩ := state
  -- The arrivals on the way count the references valid that the machine does.
  have same : ∀ q (took : String → Option Nat), R.ValidIn src f.readAct m.trace [] q
      { R.reading src made earlier s g with took := took } := by
    intro q took st _
    refine List.all_eq_true.2 fun x _ => beq_iff_eq.2 ?_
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
    fun x q found => by
      have near := placed_local (R := R) (src := src) (stores_local rows earlierRun) s g found
      rw [own] at near
      exact near
  -- The row the activation left by.
  obtain ⟨strand, running⟩ : ∃ strand, made.strand? s = some strand := by
    obtain ⟨_, x, found, _⟩ := left.2.1
    exact ⟨x, found⟩
  obtain ⟨store, events, ctl, ran⟩ := left_row ex left (arrives_any arrives) ready.1 running
  obtain rfl := (MemberStacks.return_row called member ran).2.2
  have row : CallRow R src (made :: earlier) s f.readAct made earlier g strand store events (.ret []) :=
    { before := left.1, ready := left.2.1, own, last := left.2.2.2, running, row := ran }
  have moment : R.Moment src m (made :: earlier) s f m.trace [] := by
    refine .inr ⟨made, earlier, g, strand, store, events, .ret [], row, rfl, m, made :: earlier,
      List.suffix_refl _, Nat.lt_succ_self _, ?_, fun x between _ lo hi => ?_, rfl⟩
    · obtain ⟨_, x, found, _, _, mode, callers, frames⟩ := ready
      exact ⟨x, f, callers, found, mode, frames, rfl⟩
    · simp only [List.length_cons] at hi
      omega
  refine ⟨R.reading src made earlier s g, inputs, _, to_, .later m _ _ _ _ traced, tookBefore,
    ⟨m.trace, [], moment, way, fun n later g' args acts info start within => .inl ?_⟩, settles, keeps follows, ?_⟩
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
      cases (MemberStacks.return_row called member ran').2.2
    · exact shorter
  · intro state _ v _ _
    rw [resumed.slots]
    rfl

/-- Each row of a race-free execution names only places its frame may name: a
machine no step leads to took none. -/
theorem rows_local {C P : Type} [Code C P] {c : C} {env : Env} (places : RowsNameTheirPlaces (P := P) c env)
    (free : RaceFreeRuns c env) (last : Machine P) : RowsStayLocalIn c env last := by
  by_cases stepped : ∃ (u : Machine P) (from_ : StepSource), Reaches c env (Machine.start c) u ∧
      stepAt c env u from_ = some last
  · obtain ⟨u, from_, reach, step⟩ := stepped
    exact places u last from_ reach (free u reach) step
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

/-- Where an overlap site's members run in order, the site's own steps are
those of the activation that reached it. -/
theorem _root_.Kernel.siteStepsTaken : SiteStepsTaken := by
  intro formed parts R w permits src env h free m prior so
  have code := formed R src h.accepts h.reads
  have rows := rows_local (P := SourcePt) h.contexts.places free
  have known : MemberStacks.SourceRows (R.code src) := .of h.accepts.contexts h.contexts.sites h.rows.texts
  have wf := accepted_wellFormed R src h.accepts h.reads h.laws
  exact {
    launches := fun s f ready launch =>
      launches h.reads known h.contexts.sites rows wf h.validity so.execution so.inOrder ready launch
    returns := fun s f ready arrives p point member =>
      returns h.accepts h.reads known h.contexts.sites rows h.laws code
        (fun p q e eacts acts info est st T => parts formed R src h.accepts h.reads h.laws q e p eacts acts info est st T)
        h.validity so ready arrives point member }

end SiteSteps
end DescribeProof
end Kernel
