import Whitefoot.ReferenceListing

/-! # Reference inputs along actual steps

A step without a row keeps the ledger. A run site may still be
preparing its inputs. Only a ready launch creates
members and starts their delivery intervals.
-/

namespace Kernel.ReferenceChecks

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {s : SourceSite}

/-- A run site preserves the listing for either preparation or launch.
The function, readiness, members and successor all come from the row. -/
theorem runSite (checks : ReferenceChecks c.code)
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (here : c.code.siteAt f.point = some s) (form : s.form = .run) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  cases found : c.code.base.source.fn? s.fn with
  | none =>
    simp only [SiteCode.rowAt, here, siteRow, found, execRow] at row
    cases row
  | some fn =>
    cases ready : s.ready fn f.point with
    | false =>
      simp only [SiteCode.rowAt, here, siteRow, found, form, ready, Bool.false_eq_true, ↓reduceIte] at row
      have prep : ∃ refs, ctl = .goto { f.point with caller := some (.launch none refs f.point.inside) } :=
        own_execRow_finishes (Q := fun k => ∃ refs,
          k = .goto { f.point with caller := some (.launch none refs f.point.inside) }) t.reach
          (readRefs_finishes (homeIn f.point.inside f.act)
            (k := fun refs => .finish (.goto { f.point with caller := some (.launch none refs f.point.inside) }))
            (fun refs => .finish _ ⟨refs, rfl⟩) (usedRefs fn s.positions) []) row
      obtain ⟨refs, rfl⟩ := prep
      apply listed.preparation past run step live here form
      intro w flow
      have name := List.find?_some here
      simp only [Bool.and_eq_true, beq_iff_eq] at name
      unfold flowOf at flow
      rw [← name.1.1, found] at flow
      cases flow
      rw [RefFlow.of_reads]
      exact ready
    | true =>
      simp only [SiteCode.rowAt, here, siteRow, found, form, ready, ↓reduceIte] at row
      split at row
      · cases row
      · split at row
        · cases row
        · simp only [execRow] at row
          cases row
          exact checks.launchRun listed past run step live here found form ready

/-- The listing at every run site, with the actual list of sites fixed
by the code. The start, strand, store and control are unrestricted. -/
def RunSteps (code : SiteCode) : Prop :=
  ∀ {start : EntryStart} {formed : start.Formed} {env : Env} {m n : Machine SourcePt} {L : Ledger}
    {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {s : SourceSite},
    let c : Started SiteCode := ⟨code, start, formed⟩
    RefersAsListed c env m L → Followed c env m L → Launch.Running c env m t f fs store evs ctl →
    stepBy c env m t.id = some n → n.ended = none → code.siteAt f.point = some s →
    RefersAsListed c env n (L.step code m (.strand t.id) n)

theorem runSteps {code : SiteCode} (checks : ReferenceChecks code)
    (runs : code.sites.all (fun site => site.form == .run) = true) : RunSteps code := by
  intro start formed env m n L t f fs store evs ctl s c listed past run step live here
  have form := eq_of_beq (List.all_eq_true.mp runs s (List.mem_of_find?_eq_some here))
  exact checks.runSite listed past run step live here form

#print axioms runSite
#print axioms runSteps

end Kernel.ReferenceChecks

namespace Kernel

/-- An actual step with a row frame supplies the row outcome. A stuck
row cannot occur in a Followed prefix. -/
theorem Followed.runningAt {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
    {src : StepSource} {f : Frame SourcePt} (frame : rowFrame? m src = some f)
    (step : stepAt c env m src = some n) :
    ∃ t : Strand SourcePt, ∃ fs store evs ctl, src = .strand t.id ∧
      Launch.Running c env m t f fs store evs ctl ∧ stepBy c env m t.id = some n := by
  cases src with
  | host | terminate => cases frame
  | strand id =>
    change stepBy c env m id = some n at step
    obtain ⟨_, _, raw⟩ := stepBy_next step
    obtain ⟨live, ⟨t, lookup, active⟩, room⟩ := stepStrand_next_shape raw
    have key := strand?_id lookup
    cases empty : t.pending with
    | cons => simp [rowFrame?, lookup, empty] at frame
    | nil =>
      cases mode : t.mode <;> try simp [rowFrame?, lookup, empty, mode] at frame
      cases frames : t.frames with
      | nil => simp [frames] at frame
      | cons g fs =>
        have head : g = f := by simpa [frames] using frame
        subst g
        cases row : execRow t.reach (Code.rowAt c f.point f.act) m.store [] with
        | stuck why =>
          rw [stepStrand_row live lookup active room empty mode] at raw
          simp only [rowStep, frames, Strand.reach] at row raw
          rw [row] at raw
          cases raw
        | ok store evs ctl =>
          exact ⟨t, fs, store, evs, ctl, by rw [key],
            ⟨live, by rw [key]; exact lookup, active, room, empty, mode, frames, row⟩,
            by rw [key]; exact step⟩

#print axioms Followed.runningAt

end Kernel

namespace Kernel

/-- Induct on the same execution prefix as the ledger. Only rows away
from sites remain for the ordinary and hand-back cases. -/
theorem Followed.listedOfRows {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (past : Followed c env m L) (live : m.ended = none)
    (sites : ReferenceChecks.RunSteps c.code)
    (away : ∀ {u v : Machine SourcePt} {R : Ledger}
      {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
      {store : Store} {evs : List RowEvent} {ctl : Control SourcePt},
      Followed c env u R → RefersAsListed c env u R →
      Launch.Running c env u t f fs store evs ctl →
      stepBy c env u t.id = some v → v.ended = none → c.code.siteAt f.point = none →
      RefersAsListed c env v (R.step c.code u (.strand t.id) v)) :
    RefersAsListed c env m L := by
  induction past with
  | start => exact .start c env
  | @step u v R src before step ih =>
    cases frame : rowFrame? u src with
    | none =>
      have active : u.ended = none := by
        cases ended : u.ended with
        | none => rfl
        | some value =>
          exfalso
          cases src <;> simp [stepAt, stepBy, stepStrand, Machine.hostMay, ended] at step
      exact (ih active).noRow before step live frame
    | some f =>
      obtain ⟨t, fs, store, evs, ctl, rfl, run, move⟩ := Followed.runningAt frame step
      cases here : c.code.siteAt f.point with
      | none => exact away before (ih run.live) run move live here
      | some site =>
        exact sites (start := c.start) (formed := c.formed) (ih run.live) before run move live here

/-- Recover the candidate of a named reference at a launch, including
a launch still observable when the execution has ended. -/
theorem Followed.outerCandidate {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (past : Followed c env m L)
    (listed : ∀ {u R}, Followed c env u R → u.ended = none → RefersAsListed c env u R)
    {f : Frame SourcePt} (launch : LaunchingAt c env m f)
    {s : SourceSite} (site : c.code.siteAt f.point = some s)
    {x : String × List (Option ResolvedPlace)} (mem : x ∈ c.code.outerReferences s) :
    ∃ w, flowOf c.code.base.params c.code.base.source f.point = some w ∧
      (none ∈ x.2 ∨ ∃ q : ResolvedPlace, some q ∈ x.2 ∧ some q.toTargetPlace =
        ((L.atLaunch c.code.base.params c.code.base.source f).now w.reads f.act x.1).target.place) := by
  obtain ⟨u, prior, live, atSite⟩ := past.launchPrefix launch
  obtain ⟨rooted, input⟩ := (listed prior live).launchInput atSite site mem
  exact Ledger.outerListed site rooted mem input

#print axioms Followed.listedOfRows
#print axioms Followed.outerCandidate

end Kernel
