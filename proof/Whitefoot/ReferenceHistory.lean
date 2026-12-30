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

namespace Kernel

def SiteCode.hasRunRows (code : SiteCode) : Bool :=
  code.sites.all fun s => s.form == .run && (code.base.source.fn? s.fn).any fun fn =>
    s.positions.all fun p => (stmtAt fn.body p).isSome

theorem SiteCode.hasRunRows.rows {code : SiteCode} (ok : code.hasRunRows = true) :
    ∀ s ∈ code.sites, s.HasRows code.base.source := by
  intro s mem fn found
  obtain ⟨form, rows⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok s mem)
  rw [found] at rows
  rw [eq_of_beq form]
  intro p atPos
  exact Option.isSome_iff_exists.mp (List.all_eq_true.mp
    (show (s.positions.all fun q => (stmtAt fn.body q).isSome) = true from rows) p atPos)

open FollowedRefs

/-- At a point with no unused copies the ordinary flow proof applies
even if other rows of this function launch writers. -/
theorem RefersAsListed.ordinaryMoves {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
    {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl) (live : n.ended = none)
    (away : c.code.siteAt f.point = none)
    (ends : ∀ v, f.point.caller = some (.member v) → f.point.phase ≠ memberReturnPhase)
    (rows : ∀ s ∈ c.code.sites, s.HasRows c.code.base.source)
    (texts : OwedRows.TargetEntries c.code.base.params c.code.base.source)
    (used : ∀ w, flowOf c.code.base.params c.code.base.source f.point = some w → w.closed = true →
      ∀ r, ¬ UnusedAt c env m L f.act f.point w r) :
    StandingFrames.LeadsAt (ListedFrame c env n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl := by
  apply StandingFrames.leadsAt_of_leadsTo
  refine own_execRow_finishes t.reach ?_ run.row
  cases known : c.code.base.source.fn? f.point.fn with
  | none => exact unknown_row (c := c.code) known trivial
  | some fn =>
    have present := List.mem_of_find?_eq_some run.lookup
    have facing : f ∈ t.facing := by
      unfold Strand.facing
      rw [run.mode, run.frames]
      exact List.mem_cons_self
    have before : FollowedRefs.Listed c.code.base.params c.code.base.source L f.act f.point :=
      ⟨(listed t present f facing).1, fun calls last w found closed r =>
        (listed.running past run calls last found closed r).resolve_right (used w found closed r)⟩
    have frame : rowFrame? m (.strand t.id) = some f := by
      simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
    have alive : f.act ∈ m.store.acts := by
      apply (FrameReach.struct_reaches past.reached).alive t present
      apply List.mem_append_left
      simp only [FrameReach.keys, run.frames, List.map_cons, FrameReach.key]
      exact List.mem_cons_self
    have ordinary : ∀ w, L.row c.code w f m.store = L.ordinary w f m.store := by
      intro w
      cases role : f.point.caller with
      | none => simp [Ledger.row, away, role]
      | some who =>
        cases who with
        | member v => simp [Ledger.row, away, role, ends v role]
        | call | launch => simp [Ledger.row, away, role]
    have move := Moves.ordinaryStep (c := c.code) (L := L) live frame alive known (ordinary _)
    have weaken : ∀ {a p}, FollowedRefs.Listed c.code.base.params c.code.base.source (L.step c.code m (.strand t.id) n) a p →
        ListedFrame c env n (L.step c.code m (.strand t.id) n) a p :=
      fun h => ⟨h.1, fun calls last w found closed r => .inl (h.2 calls last w found closed r)⟩
    refine (move.of_rowAtWith (c := c.code) rows (fun _ site => by rw [away] at site; cases site)
      rfl rfl texts before).mono fun _ h => ?_
    exact h.mono (fun _ now => weaken now) (fun _ new_ a x y => weaken (new_ a ⟨x, y⟩))
      (fun _ new_ a x y => weaken (new_ a ⟨x, y⟩))

#print axioms RefersAsListed.ordinaryMoves

end Kernel

namespace Kernel

/-- A frame outside a member cannot hold a stale member copy. -/
theorem RefersAsListed.outerContinuation {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
    {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (goes : ReferenceDelivery.Continues ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (outer : f.point.inside = none)
    (rows : c.code.hasRunRows = true)
    (texts : OwedRows.TargetEntries c.code.base.params c.code.base.source) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  have ends : ∀ v, f.point.caller = some (.member v) → f.point.phase ≠ memberReturnPhase := by
    intro v role
    simp [SourcePt.inside, role] at outer
  refine listed.continuation past run step live ends goes
    (listed.ordinaryMoves past run live away ends (SiteCode.hasRunRows.rows rows) texts ?_)
  intro _ _ _ _ unused
  obtain ⟨_, _, _, _, inside, _⟩ := unused
  rw [outer] at inside
  cases inside

#print axioms RefersAsListed.outerContinuation

end Kernel

namespace Kernel.RefersAsListed

/-- Use the outgoing source edge while it is still visible. Even if
the control now points to hand-back, the record in the new ledger is
the result of this edge, including its captured numbers. -/
theorem exitRecord {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
    {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}
    {v : MemberAt} {w : RefFlow} {s : SourceSite} {member : SoloMember} {r : String} {edge : FlowNode}
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (ordinary : f.point.phase ≠ memberReturnPhase)
    (flow : flowOf c.code.base.params c.code.base.source f.point = some w) (closed : w.closed = true)
    (checked : w.transfers s = true) (atSite : member ∈ s.solo)
    (out : r ∈ w.reads.outputs member) (bound : r ∈ v.bound)
    (inside : member.region.isPrefixOf (w.nodeAt f.point).1 = true)
    (go : edge ∈ w.reads.flowEdges (w.nodeAt f.point))
    (leaves : member.region.isPrefixOf edge.1 = false) :
    Followed c env n (L.step c.code m (.strand t.id) n) ∧
    ∃ q, w.resume s = some q ∧
      let result := w.binds (w.nodeAt f.point) m.store f (L.now w.reads f.act) r
      (L.step c.code m (.strand t.id) n).refs f.act r = some result ∧
      result.target ∈ w.at_ q r ∧ w.outsideRoot member result.target = true := by
  have calls : ∀ b, f.point.caller ≠ some (.call b) := by simp [role]
  have ends : ∀ x, f.point.caller = some (.member x) → f.point.phase ≠ memberReturnPhase :=
    fun _ _ => ordinary
  have used : ¬ UnusedAt c env m L f.act f.point w r := by
    intro unused
    exact unused.excludes.2.2.1 v (by simp [SourcePt.inside, role]) bound
  have present : (w.at_ (w.nodeAt f.point) r).isEmpty = false := by
    have mem := (listed.running past run calls ends flow closed r).resolve_right used
    cases h : w.at_ (w.nodeAt f.point) r with
    | nil => rw [h] at mem; cases mem
    | cons => rfl
  have inputs := listed.inputs past run calls ends flow closed present (fun _ => used)
  obtain ⟨_, q, _, resume, _, exits⟩ := RefFlow.transfers.writer checked atSite out
  refine ⟨.step (s := .strand t.id) past step, q, resume, ?_, RefFlow.exitsTo.at_edge (now := L.now w.reads f.act)
    exits inside go leaves inputs m.store f⟩
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  have alive : f.act ∈ m.store.acts := by
    apply (FrameReach.struct_reaches past.reached).alive t (List.mem_of_find?_eq_some run.lookup)
    apply List.mem_append_left
    simp only [FrameReach.keys, run.frames, List.map_cons, FrameReach.key]
    exact List.mem_cons_self
  simp [Ledger.step, Ledger.stepIn, live, frame, flow, alive, Ledger.row, away, role, ordinary,
    Ledger.ordinary]

#print axioms exitRecord

end Kernel.RefersAsListed

namespace Kernel

/-- A launch always installs an explicit record, even if the starter
was using an entry default. Its captured prefix fits the passed target. -/
theorem InheritedReference.captured {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {L : Ledger} {a : ActId} {member : SoloMember} {r : String} {input : Option LastBound}
    (copy : InheritedReference c env r m L a member input) :
    ∃ x, input = some x ∧ x.values.length ≤ (x.target.place.map (·.offsets.length)).getD 0 := by
  induction copy with
  | keep _ _ _ ih => exact ih
  | @entry m n L t f fs store evs es cells next j e site fn member past run step live entry here found source =>
    have name := List.find?_some here
    simp only [Bool.and_eq_true, beq_iff_eq] at name
    have flow : flowOf c.code.base.params c.code.base.source f.point =
        some (RefFlow.of (.of c.code.base.params c.code.base.source fn)) := by
      unfold flowOf
      rw [← name.1.1, found]
      rfl
    simp only [Ledger.atLaunch, flow, Ledger.leave, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [RefFlow.leaves, List.length_take]
    exact Nat.min_le_left _ _

/-- A discarded copy keeps its entire binding through an ordinary row.
In particular no truncation occurs when the holder has captured indices. -/
theorem UnusedAt.ordinary {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {L : Ledger} {f : Frame SourcePt} {w : RefFlow} {r : String}
    (unused : UnusedAt c env m L f.act f.point w r) :
    (L.ordinary w f m.store).refs f.act r = L.refs f.act r := by
  obtain ⟨member, _, _, inherited, _, _, pos, _, stable, _⟩ := unused
  obtain ⟨x, eq, size⟩ := inherited.captured
  have record := inherited.record.trans eq
  have quiet := FnReads.copyStable.step stable pos w.names (w.nodeAt f.point).2
  have unchanged : w.binds (w.nodeAt f.point) m.store f (L.now w.reads f.act) r =
      w.leaves (w.nodeAt f.point) (L.now w.reads f.act) r := by
    cases formed : (w.reads.stepAt w.names (w.nodeAt f.point)).forms with
    | none => simp only [RefFlow.binds, formed]
    | some pair =>
      obtain ⟨name, value⟩ := pair
      have other : name ≠ r := by
        intro same
        subst name
        exact quiet.1 value formed
      simp only [RefFlow.binds, formed, ite_eq_right other]
  have header : (w.reads.stepAt w.names (w.nodeAt f.point)).header = none := quiet.2
  change (if f.act = f.act then some (w.binds (w.nodeAt f.point) m.store f (L.now w.reads f.act) r)
    else L.refs f.act r) = _
  rw [ite_eq_left rfl, unchanged]
  have now : L.now w.reads f.act r = x := by simp [Ledger.now, record]
  simp only [RefFlow.leaves, FlowStep.passed, header, now, record, List.take_of_length_le size]

#print axioms InheritedReference.captured
#print axioms UnusedAt.ordinary

end Kernel

namespace Kernel.RefersAsListed

/-- Transfer each name separately on an ordinary edge inside a member.
A sibling's discarded copy can stay at the same statement through its
intermediate phases without ever entering the statement's input table. -/
theorem memberEdge {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
    {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt} {q : SourcePt}
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (ordinary : f.point.phase ≠ memberReturnPhase)
    (rooted : q.Rooted) (same : q.fn = f.point.fn)
    (edge : ∀ w, flowOf c.code.base.params c.code.base.source f.point = some w →
      w.nodeAt q ∈ w.reads.flowEdges (w.nodeAt f.point))
    (within : ∀ w, flowOf c.code.base.params c.code.base.source f.point = some w →
      ∀ r, UnusedAt c env m L f.act f.point w r →
        q.pos = f.point.pos ∧ q.caller = f.point.caller) :
    ListedFrame c env n (L.step c.code m (.strand t.id) n) f.act q := by
  refine ⟨rooted, ?_⟩
  intro _ _ w found closed r
  have flow : flowOf c.code.base.params c.code.base.source f.point = some w := by
    simpa only [flowOf, same] using found
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  have alive : f.act ∈ m.store.acts := by
    apply (FrameReach.struct_reaches past.reached).alive t (List.mem_of_find?_eq_some run.lookup)
    apply List.mem_append_left
    simp only [FrameReach.keys, run.frames, List.map_cons, FrameReach.key]
    exact List.mem_cons_self
  have record : (L.step c.code m (.strand t.id) n).refs f.act r =
      (L.ordinary w f m.store).refs f.act r := by
    simp [Ledger.step, Ledger.stepIn, live, frame, flow, alive, Ledger.row, away, role, ordinary]
  by_cases unused : UnusedAt c env m L f.act f.point w r
  · obtain ⟨pos, caller⟩ := within w flow r unused
    have kept := record.trans (UnusedAt.ordinary (f := f) unused)
    have inside : q.inside = f.point.inside := by simp [SourcePt.inside, caller]
    obtain ⟨member, holder, input, copy, holds, keeps, mem, safe, stable, tag, region⟩ := unused
    exact .inr (.inr ⟨member, holder, input, copy.keep (src := .strand t.id) step kept,
      inside.trans holds, keeps, pos.symm ▸ mem, safe, stable, caller.trans tag, region.trans pos.symm⟩)
  have calls : ∀ b, f.point.caller ≠ some (.call b) := by simp [role]
  have ends : ∀ x, f.point.caller = some (.member x) → f.point.phase ≠ memberReturnPhase :=
    fun _ _ => ordinary
  have present : (w.at_ (w.nodeAt f.point) r).isEmpty = false := by
    have mem := (listed.running past run calls ends flow closed r).resolve_right unused
    cases h : w.at_ (w.nodeAt f.point) r with
    | nil => rw [h] at mem; cases mem
    | cons => rfl
  have closes : w.Closes := by
    unfold flowOf at flow
    cases fn : c.code.base.source.fn? f.point.fn with
    | none => rw [fn] at flow; cases flow
    | some body =>
      rw [fn] at flow
      cases flow
      exact RefFlow.of_closes closed
  left
  unfold Ledger.now
  rw [record]
  exact goes (m := m) (f := f) (L := L) closes
    (listed.inputs past run calls ends flow closed present (fun _ => unused)) (edge w flow)

#print axioms memberEdge

end Kernel.RefersAsListed

namespace Kernel.RefersAsListed

/-- The machine hides an outgoing edge at hand-back. Inside the region
the original edge still determines the listing of the next frame. -/
theorem memberNext {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
    {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt} {q : SourcePt}
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (ordinary : f.point.phase ≠ memberReturnPhase)
    (transfer : ctl = .goto (v.next q) ∨ ∃ ends rel, ctl = .scopeExit ends rel (v.next q))
    (plain : q.caller = none)
    (edge : ∀ w, flowOf c.code.base.params c.code.base.source f.point = some w →
      w.nodeAt q ∈ w.reads.flowEdges (w.nodeAt f.point)) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have fn := (listed t (List.mem_of_find?_eq_some run.lookup) f facing).1.1 v
    (by simp [SourcePt.inside, role])
  have after : ListedFrame c env n (L.step c.code m (.strand t.id) n) f.act (v.next q) := by
    unfold MemberAt.next
    split
    · rename_i inside
      rw [plain]
      have stays : ∀ w, flowOf c.code.base.params c.code.base.source f.point = some w →
          ∀ r, UnusedAt c env m L f.act f.point w r → q.pos = f.point.pos := by
        intro w flow r unused
        obtain ⟨member, holder, _, _, _, _, mem, _, stable, tag, region⟩ := unused
        rw [role] at tag
        cases tag
        rw [region] at inside
        have check := List.all_eq_true.mp stable f.point.pos mem
        simp only [Bool.and_eq_true] at check
        exact FnReads.staysAt.edge (q := w.nodeAt q) (k := (w.nodeAt f.point).2)
          check.1.1.1 (edge w flow) inside
      refine listed.memberEdge (q := { q with fn := v.fn, caller := some (.member v) })
        past run step live away role ordinary ?_ fn
        (fun w flow => edge w flow) (fun w flow r unused => ⟨stays w flow r unused, role.symm⟩)
      simp [SourcePt.Rooted, SourcePt.inside]
    · refine ⟨?_, fun _ ends => (ends v rfl rfl).elim⟩
      simp [SourcePt.Rooted, SourcePt.inside]
  have ends : ∀ x, f.point.caller = some (.member x) → f.point.phase ≠ memberReturnPhase :=
    fun _ _ => ordinary
  rcases transfer with rfl | ⟨gone, rel, rfl⟩
  · exact listed.continuation past run step live ends (.inl ⟨_, rfl⟩) after
  · exact listed.continuation past run step live ends (.inr (.inr ⟨_, _, _, rfl⟩)) after

#print axioms memberNext

end Kernel.RefersAsListed

namespace Kernel.SiteCode

/-- Recover the original source edges for a plain row.
At the end of a nested run the frame resumes at the special leave phase. -/
theorem plainFlows {prm : RowParams} {code : SiteCode} {pt : SourcePt} {fn : SourceFn} {a : ActId}
    (stages : listStage? code.base.params = listStage? prm)
    (rows : code.hasRunRows = true)
    (texts : OwedRows.TargetEntries code.base.params code.base.source)
    (known : code.base.source.fn? pt.fn = some fn) :
    let reads := FnReads.of prm code.base.source fn
    RowFinishes (FlowRows.Flows reads code.base.source (reads.node pt.pos pt.phase))
      (code.plainRow { pt with caller := none } a) := by
  let reads := FnReads.of prm code.base.source fn
  have noLoop : code.isLoop pt.fn pt.pos = false := by
    cases h : code.isLoop pt.fn pt.pos with
    | false => rfl
    | true =>
      obtain ⟨s, mem, test⟩ := List.any_eq_true.mp h
      have form := eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows s mem)).1
      simp [form] at test
  have source := FlowRows.sourceRow_flows_of_entries (c := reads) (act := a)
    (pt := { pt with caller := none }) (prm := code.base.params) texts stages known
  change RowFinishes (FlowRows.Flows reads code.base.source (reads.node pt.pos pt.phase)) _
  unfold plainRow
  have found : code.base.source.fn? pt.fn = some fn := known
  simp only [found, noLoop, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i leaving
    obtain ⟨phase, run⟩ := Bool.and_eq_true_iff.mp leaving
    obtain ⟨s, mem, test⟩ := List.any_eq_true.mp run
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    obtain ⟨⟨same, form⟩, pos⟩ := test
    have positions := hasRunRows.rows rows s mem fn (by rw [same]; exact known)
    rw [form] at positions
    obtain ⟨t, atPos⟩ := positions _ (List.mem_of_elem_eq_true pos)
    have node : reads.node pt.pos pt.phase = (pt.pos, 4) := by
      rw [eq_of_beq phase, FlowRows.node_plain (by decide)]
      rfl
    rw [node]
    exact FlowRows.of_edge (c := reads) (f := fn) (p := pt.pos)
      (target := followingWith fn.body pt.pos) rfl (FlowRows.to_other atPos)
      (fun _ eq => FlowRows.to_after atPos eq)
  · exact source

/-- Recover the original source edges for the row a member executes.
At the end of a nested run the frame resumes at the special leave phase. -/
theorem markingFlows {code : SiteCode} {pt : SourcePt} {fn : SourceFn} {a : ActId}
    (rows : code.hasRunRows = true)
    (texts : OwedRows.TargetEntries code.base.params code.base.source)
    (known : code.base.source.fn? pt.fn = some fn) :
    let reads := FnReads.of code.base.params code.base.source fn
    RowFinishes (FlowRows.Flows reads code.base.source (reads.node pt.pos pt.phase))
      (code.marking.plainRow { pt with caller := none } a) := by
  exact plainFlows (prm := code.base.params) (code := code.marking) (pt := pt) (a := a) rfl rows ⟨texts.supplied⟩ known

end Kernel.SiteCode

namespace Kernel.RefersAsListed

/-- The preimage of a member's local control supplies the real outgoing
edge, even when the member replaces the destination with its return tag. -/
theorem memberRowEdge {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt} {fn : SourceFn}
    (rows : c.code.hasRunRows = true)
    (texts : OwedRows.TargetEntries c.code.base.params c.code.base.source)
    (known : c.code.base.source.fn? f.point.fn = some fn)
    (run : Launch.Running c env m t f fs store evs ctl)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (member : c.code.hasMember v = true) (ordinary : f.point.phase ≠ memberReturnPhase)
    (localStep : (∃ p, ctl = .goto p) ∨ ∃ ends rel p, ctl = .scopeExit ends rel p) :
    ∃ q, (ctl = .goto (v.next q) ∨ ∃ ends rel, ctl = .scopeExit ends rel (v.next q)) ∧
      q.caller = none ∧ ∀ w, flowOf c.code.base.params c.code.base.source f.point = some w →
        w.nodeAt q ∈ w.reads.flowEdges (w.nodeAt f.point) := by
  let reads := FnReads.of c.code.base.params c.code.base.source fn
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  simp [SiteCode.rowAt, away, role, member, ordinary] at row
  have original : ∃ raw, ctl = v.control f.act raw ∧
      FlowRows.Flows reads c.code.base.source (reads.node f.point.pos f.point.phase) raw :=
    own_execRow_finishes (Q := fun k => ∃ raw, k = v.control f.act raw ∧
      FlowRows.Flows reads c.code.base.source (reads.node f.point.pos f.point.phase) raw)
      t.reach (v.row_finishes f.act (fun raw flows => ⟨raw, rfl, flows⟩)
        (SiteCode.markingFlows (pt := f.point) (a := f.act) rows texts known)) row
  obtain ⟨raw, rfl, flows⟩ := original
  have liftEdge : ∀ q, reads.LeadsFrom (reads.node f.point.pos f.point.phase) q →
      q.caller = none ∧ ∀ w, flowOf c.code.base.params c.code.base.source f.point = some w →
        w.nodeAt q ∈ w.reads.flowEdges (w.nodeAt f.point) := by
    intro q h
    refine ⟨h.1, ?_⟩
    intro w flow
    unfold flowOf at flow
    rw [known] at flow
    cases flow
    unfold RefFlow.nodeAt
    rw [RefFlow.of_reads]
    exact h.2.2
  cases raw <;> try simp [MemberAt.control] at localStep
  case goto q => exact ⟨q, .inl rfl, liftEdge q flows⟩
  case scopeExit ends rel q => exact ⟨q, .inr ⟨_, _, rfl⟩, liftEdge q flows⟩

#print axioms SiteCode.markingFlows
#print axioms memberRowEdge

end Kernel.RefersAsListed
