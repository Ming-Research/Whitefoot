module

public import Whitefoot.SoloOffsets
public import Whitefoot.LaunchHistory
public import Whitefoot.CallProof.Climb
public import Whitefoot.ConcurrencyProof.FrameSample
public import Whitefoot.SafetyProof.SelectedPrefix
public import Whitefoot.SafetyProof.MemberLaunch
public import Whitefoot.SafetyProof.LaunchValues

/-! # Reading a member on a chosen launch history [PAR-1, PAR-2] -/

@[expose] public section


namespace Kernel.SoloOffset.Visit
open CallProof

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
  {f : Frame SourcePt} {k : Nat} {p : SitePlace} {history : Ledger}

/-- Identify the launcher on the supplied run. Its frame is fixed by the
lookup that produced the visit, including its activation and arguments. -/
theorem indexed {ms : Nat → Machine SourcePt} {n j : Nat}
    (a : Visit c env (ms j) f k p history) (run : RunTo c env ms n) (lt : j < n)
    (first : a.first = ms (j+1)) :
    ∃ key : MemberKey, ∃ st es cs next, key.index = k ∧ MemberEntry.Entry a.first a.strand key ∧
      MemberLaunch c env ms n j st f es cs next a.strand key := by
  obtain ⟨launcher, lookup, top, step⟩ := a.begins.launch
  obtain ⟨key, listed, fresh, taken, index⟩ := a.begins.member
  have reach := run.started (Nat.le_of_lt lt)
  have birth : MemberStart c env a.first a.strand key a.first :=
    ⟨ms j, launcher.id, reach, step, .refl _, fresh, listed, taken⟩
  rw [first] at step listed
  obtain ⟨st, g, es, cs, next, launch, id⟩ :=
    MemberEntry.atCut run lt step fresh listed taken
  obtain ⟨_, _, same, _, _, rest, frames⟩ := launch.begins.begins.running
  rw [id, lookup] at same
  cases Option.some.inj same
  rw [frames] at top
  cases Option.some.inj top
  exact ⟨key, _, es, cs, next, index, MemberEntry.entry birth, launch⟩

variable (a : Visit c env m f k p history) {launch : Ledger} {i v : Nat}

/-- A local header uses the pending arrival in the member's ledger,
even at the first statement of a plain loop. -/
theorem local_header {loop : SPos} {holder : String} {root : SRoot} {pos : Nat}
    (inside : p.localHeader loop = true)
    (read : a.observed launch i (.header loop holder root pos) = some v) :
    ∃ g, rowFrame? a.last (.strand a.strand) = some g ∧
      ∃ e, (a.ledger.atLaunch c.code.base.params c.code.base.source g).headers (a.strand, 0)
        (targetName loop holder) = some e ∧
        e.target.place.map (·.place.root) = some root ∧ e.values[pos]?.join = some v := by
  simp only [observed, SitePlace.localOffset, inside, memberOffset, SiteOffset.isRead,
    Bool.false_eq_true, ite_false, ite_true] at read
  obtain ⟨g, frame, saved⟩ := Option.bind_eq_some_iff.mp read
  unfold launchOffset at saved
  obtain ⟨e, lookup, value⟩ := Option.bind_eq_some_iff.mp saved
  split at value
  · rename_i eq
    exact ⟨g, frame, e, lookup, eq, value⟩
  · cases value

/-- Direct offsets may be observed before a pending row becomes ready.
Keep the store at the successful observation and its whole suffix. -/
theorem value_source {root : String} {pos : SPos}
    (hit : p.offsets[i]? = some (.value root pos))
    (read : a.observed launch i (.value root pos) = some v) :
    ∃ u prior l, OffsetsSeen c env a.strand p.fn p.offsets a.first
      (history.handoff c.code m f a.first) u prior l ∧
      OffsetsSeen.Unchanged c env a.strand p.fn (.value root pos) u l a.last a.ledger ∧
      ∃ st g rest z, u.strand? a.strand = some st ∧ st.frames = g :: rest ∧
        st.frames.all (·.point.caller.isSome) = true ∧ g.point.fn = p.fn ∧
        g.point.pos = pos ∧ g.point.phase = 0 ∧
        u.store.get? (memberBinding g root) = some (.owned (.int 64 false z)) ∧ z.toNat = v := by
  obtain ⟨u, prior, l, path, found, suffix⟩ := a.origin hit rfl read
  unfold offsetAt at found
  obtain ⟨st, lookup, got⟩ := Option.bind_eq_some_iff.mp found
  cases frames : st.frames with
  | nil => simp [frames] at got
  | cons g rest =>
    simp only [frames] at got
    split at got
    · rename_i point
      simp only [Bool.and_eq_true, beq_iff_eq] at point
      obtain ⟨⟨⟨own, fn⟩, here⟩, phase⟩ := point
      unfold countIn at got
      split at got
      · rename_i z stored
        exact ⟨u, prior, l, path, suffix, st, g, rest, z, lookup, frames, by rw [frames]; exact own,
          fn, here, phase, stored, Option.some.inj got⟩
      · cases got
    · cases got

theorem capture_source {root holder : String} {formed : SPos}
    (read : a.observed launch i (.captured root formed holder) = some v) :
    ∃ e, launch.refs f.act holder = some e ∧ e.offset root formed = some v := by
  exact Option.bind_eq_some_iff.mp read

#print axioms indexed
#print axioms value_source
#print axioms local_header

end Kernel.SoloOffset.Visit

namespace Kernel.SoloOffset.Visit
open CallProof

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {ss : Nat → StepSource} {j : Nat} {f : Frame SourcePt} {p q : SitePlace}
    {h : Ledger} {k l : Nat}

/-- A frame may run on a strand other than its origin. The ownership
of its activation still determines a unique launching strand. -/
theorem same_first {m : Machine SourcePt} (a : Visit c env m f k p h)
    (reach : Reaches c env (Machine.start c) m) (b : Visit c env m f l q h) :
    a.first = b.first := by
  obtain ⟨x, hx, fx, left⟩ := a.begins.launch
  obtain ⟨y, hy, fy, right⟩ := b.begins.launch
  obtain ⟨_, xs⟩ := List.head?_eq_some_iff.mp fx
  obtain ⟨_, ys⟩ := List.head?_eq_some_iff.mp fy
  have same := ((FrameReach.struct_reaches reach).apart x (List.mem_of_find?_eq_some hx)
    y (List.mem_of_find?_eq_some hy) f.act (List.mem_append_left _ (head_framed xs))).1
    f.act (List.mem_append_left _ (head_framed ys)) rfl
  rw [same] at left
  exact Option.some.inj (left.symm.trans right)

/-- Preserve the old choices even if another step from the same machine
could reach the same successor. Extend by the actual launch only. -/
theorem extend_pair (a : Visit c env (ms j) f k p h) (prior : SelectedPrefix c env ms ss j)
    (b : Visit c env (ms j) f l q h) :
    ∃ path choices, SelectedPrefix c env path choices (j+1) ∧
      (∀ i ≤ j, path i = ms i) ∧ (∀ i < j, choices i = ss i) ∧
      a.first = path (j+1) ∧ b.first = path (j+1) ∧
      ∃ st : Strand SourcePt, choices j = .strand st.id ∧
        (ms j).strand? st.id = some st ∧ st.frames.head? = some f := by
  obtain ⟨st, look, top, step⟩ := a.begins.launch
  let path := fun i => if i ≤ j then ms i else a.first
  let choices := fun i => if i < j then ss i else StepSource.strand st.id
  have old (i) (le : i ≤ j) : path i = ms i := ite_eq_left le
  have taken (i) (lt : i < j) : choices i = ss i := ite_eq_left lt
  have next : path (j+1) = a.first := ite_eq_right (Nat.not_succ_le_self j)
  refine ⟨path, choices, ?_, old, taken, next.symm, (a.same_first prior.reaches b).symm.trans next.symm,
    st, ite_eq_right (Nat.lt_irrefl _), look, top⟩
  have cut : SelectedPrefix c env path choices j := by
    refine ⟨(old 0 (Nat.zero_le _)).trans prior.start, fun i lt => ?_⟩
    rw [old i (Nat.le_of_lt lt), taken i lt, old (i+1) lt]
    exact prior.taken i lt
  apply cut.extend
  rw [old j (Nat.le_refl _), next, show choices j = .strand st.id from ite_eq_right (Nat.lt_irrefl _)]
  exact step

#print axioms extend_pair

end Kernel.SoloOffset.Visit

namespace Kernel.SoloOffset.Visit
open CallProof MemberEntry

private theorem indexed_at {c : Started SiteCode} {env : Env} {path : Nat → Machine SourcePt}
    {j : Nat} {m : Machine SourcePt} {f : Frame SourcePt} {k : Nat} {p : SitePlace} {h : Ledger}
    (a : Visit c env m f k p h) (run : RunTo c env path (j+1))
    (atCut : path j = m) (first : a.first = path (j+1)) :
    ∃ key : MemberKey, ∃ st es cs next, key.index = k ∧ MemberEntry.Entry a.first a.strand key ∧
      MemberLaunch c env path (j+1) j st f es cs next a.strand key := by
  subst m
  exact a.indexed run (Nat.lt_succ_self j) first

/-- Both installations use the very same launch row. Each side needs
only the preparation and origins for its own indexed entry. -/
theorem paired {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {permits : HostPermits} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
    {j : Nat} {f : Frame SourcePt} {p q : SitePlace} {h : Ledger} {k l : Nat}
    (prior : SelectedPrefix (R.started src start received) env ms ss j)
    (a : SoloOffset.Visit (R.started src start received) env (ms j) f k p h)
    (b : SoloOffset.Visit (R.started src start received) env (ms j) f l q h)
    (w : Witness R) (accepted : R.Accepts src) (base : R.TrustedBase permits src env start) :
    ∃ path choices, ∃ cut : SelectedPrefix (R.started src start received) env path choices (j+1),
      (∀ i ≤ j, path i = ms i) ∧ (∀ i < j, choices i = ss i) ∧
      a.first = path (j+1) ∧ b.first = path (j+1) ∧
      ∃ st es cs next ka kb,
        ∃ left : MemberLaunch (R.started src start received) env path (j+1) j st f es cs next a.strand ka,
        ∃ right : MemberLaunch (R.started src start received) env path (j+1) j st f es cs next b.strand kb,
        choices j = .strand st.id ∧
        ka.index = k ∧ kb.index = l ∧ MemberEntry.Entry a.first a.strand ka ∧ MemberEntry.Entry b.first b.strand kb ∧
        (LaunchInputs w src start received cut.run left → BirthValues w src start received cut.run left) ∧
        (LaunchInputs w src start received cut.run right → BirthValues w src start received cut.run right) := by
  obtain ⟨path, choices, cut, history, selection, first, second, actor, chosen, look, top⟩ := a.extend_pair prior b
  have atCut := history j (Nat.le_refl _)
  obtain ⟨ka, st, es, cs, next, ia, ea, left⟩ := indexed_at a cut.run atCut first
  obtain ⟨kb, st', es', cs', next', ib, eb, right⟩ := indexed_at b cut.run atCut second
  obtain ⟨x, _, _, ⟨_, xs⟩, _, _, row⟩ := left.site
  obtain ⟨y, _, _, ⟨_, ys⟩, _, _, row'⟩ := right.site
  obtain ⟨_, frames⟩ := List.head?_eq_some_iff.mp top
  rw [← atCut] at look
  have executing := ((FrameReach.struct_reaches (cut.run.started (Nat.le_succ j))).apart
    actor (List.mem_of_find?_eq_some look) st (List.mem_of_find?_eq_some x)
    f.act (List.mem_append_left _ (head_framed frames))).1 f.act
    (List.mem_append_left _ (head_framed xs)) rfl
  rw [executing] at chosen
  have same := ((FrameReach.struct_reaches (cut.run.started (Nat.le_succ j))).apart
    st (List.mem_of_find?_eq_some x) st' (List.mem_of_find?_eq_some y)
    f.act (List.mem_append_left _ (head_framed xs))).1 f.act
    (List.mem_append_left _ (head_framed ys)) rfl
  rw [same] at x
  cases Option.some.inj (x.symm.trans y)
  cases row.symm.trans row'
  exact ⟨path, choices, cut, history, selection, first, second, _, _, _, _, ka, kb, left, right,
    chosen, ia, ib, ea, eb, launchValues w accepted base cut.run left, launchValues w accepted base cut.run right⟩

#print axioms paired

end Kernel.SoloOffset.Visit

namespace Kernel.CallProof.MemberLaunch

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {n j : Nat} {st : Strand SourcePt} {f : Frame SourcePt}
    {es : List (SourcePt × List (String × Held))} {cs : List Cell} {next : SourcePt}
    {y : StrandId} {k : MemberKey}

/-- One strand runs a frame, so looking for its activation finds that one. -/
theorem runner_eq {m : Machine SourcePt} {rest : List (Frame SourcePt)}
    (reach : Reaches c env (Machine.start c) m) (lookup : m.strand? st.id = some st) (frames : st.frames = f :: rest) :
    m.runner f = st.id := by
  unfold Machine.runner
  cases found : m.strands.find? fun st => st.frames.head?.any (·.act == f.act) with
  | none =>
    have no := List.find?_eq_none.mp found st (List.mem_of_find?_eq_some lookup)
    simp [frames] at no
  | some x =>
    have on := List.find?_some found
    cases eq : x.frames with
    | nil => simp [eq] at on
    | cons g gs =>
      have same : g.act = f.act := by simpa [eq] using on
      exact ((FrameReach.struct_reaches reach).apart x (List.mem_of_find?_eq_some found)
        st (List.mem_of_find?_eq_some lookup) g.act (List.mem_append_left _ (head_framed eq))).1
        f.act (List.mem_append_left _ (head_framed frames)) (congrArg Prod.fst same)

theorem handoff_eq (L : MemberLaunch c env ms n j st f es cs next y k) (h : Ledger) :
    h.handoff c.code (ms j) f (ms (j+1)) = h.step c.code (ms j) (.strand st.id) (ms (j+1)) := by
  obtain ⟨lookup, _, _, ⟨_, frames⟩, _⟩ := L.site
  unfold Ledger.handoff
  rw [runner_eq L.begins.begins.running.1 lookup frames]

/-- A launch executes the row of its frame, and the execution goes on. -/
theorem runs (L : MemberLaunch c env ms n j st f es cs next y k) :
    (ms (j+1)).ended = none ∧ rowFrame? (ms j) (.strand st.id) = some f := by
  refine ⟨Ledger.launchLive L.site L.begins.begins.step, ?_⟩
  obtain ⟨lookup, pending, mode, ⟨_, frames⟩, _⟩ := L.site
  simp [rowFrame?, lookup, pending, mode, frames]

theorem child_record (L : MemberLaunch c env ms n j st f es cs next y k) :
    (y, 0) ∉ (ms j).store.acts ∧
      firstAmong ((ms (j+1)).members.drop (ms j).members.length) (y, 0) = true := by
  have entry := L.installed.entry k.index _ (List.getElem?_eq_getElem L.index)
  obtain ⟨_, store, evs, run⟩ := L.running
  obtain ⟨_, batch, _, members, _⟩ := (Launch.takenExact run L.choice L.begins.begins.step).batch
  have base : (Launch.prepare (ms j) st.id f.origin store evs).members = (ms j).members :=
    FrameSample.afterRow_members _ _ _ _
  rw [L.id]
  refine ⟨entry.2.1, ?_⟩
  rw [members, batch.members, base, List.drop_left, Launch.preparedCount]
  simp only [firstAmong, beq_self_eq_true, Bool.true_and, List.any_eq_true, beq_iff_eq]
  exact ⟨_, List.mem_of_getElem? (Launch.recordAt _ _ _ _ _ _ _ L.index), rfl⟩

theorem inheritsLedger (L : MemberLaunch c env ms n j st f es cs next y k)
    (h : Ledger) {w : RefFlow} (flow : flowOf c.code.base.params c.code.base.source f.point = some w) :
    let post := h.handoff c.code (ms j) f (ms (j+1))
    post.refs (y, 0) = (h.leave w f).refs f.act ∧
      post.headers (y, 0) = (h.leave w f).headers f.act := by
  obtain ⟨fresh, added⟩ := L.child_record
  obtain ⟨live, row⟩ := L.runs
  dsimp only
  rw [L.handoff_eq]
  constructor <;> funext name <;>
    simp only [Ledger.step, Ledger.stepIn, live, row, flow, fresh, added, ↓reduceIte]

/-- No activation before the launch, and of the new ones only the member's
own first, has an origin at or below the member's. A sibling's origin ends
in another number. -/
theorem below (L : MemberLaunch c env ms n j st f es cs next y k) {b : ActId} (under : y <+: b.1) :
    b ∉ (ms j).store.acts ∧
      (firstAmong ((ms (j+1)).members.drop (ms j).members.length) b = true → b = (y, 0)) := by
  constructor
  · intro old
    have known := (FrameStep.inv_reaches L.begins.begins.running.1 (FrameStep.inv_start c)).acts b old
    have low := known.2 f.origin (((ms j).counts f.origin).started + k.index) (by rw [← L.id]; exact under)
    omega
  · intro added
    obtain ⟨_, store, evs, run⟩ := L.running
    obtain ⟨_, batch, _, members, _⟩ := (Launch.takenExact run L.choice L.begins.begins.step).batch
    have base : (Launch.prepare (ms j) st.id f.origin store evs).members = (ms j).members :=
      FrameSample.afterRow_members _ _ _ _
    rw [members, batch.members, base, List.drop_left] at added
    obtain ⟨zero, any⟩ := Bool.and_eq_true_iff.mp added
    obtain ⟨pair, mem, matchesId⟩ := List.any_eq_true.mp any
    obtain ⟨i, pos⟩ := List.mem_iff_getElem?.mp mem
    have bound := (List.getElem?_eq_some_iff.mp pos).1
    rw [Launch.recordSize] at bound
    rw [Launch.recordAt _ _ _ _ _ _ _ bound] at pos
    cases Option.some.inj pos
    have origin := eq_of_beq matchesId
    have size : y.length = b.1.length := by
      rw [← origin, L.id]
      simp only [List.length_append, List.length_cons, List.length_nil]
    exact Prod.ext (under.eq_of_length size).symm (eq_of_beq zero)

/-- So what a record of such an activation holds at the start is the
launcher's, once its row has left the point. -/
theorem inheritedOnly (L : MemberLaunch c env ms n j st f es cs next y k) (h : Ledger) {b : ActId}
    (under : y <+: b.1) {name : String} {e : LastBound} :
    ((h.handoff c.code (ms j) f (ms (j+1))).refs b name = some e →
      ∃ w, flowOf c.code.base.params c.code.base.source f.point = some w ∧
        (h.leave w f).refs f.act name = some e) ∧
    ((h.handoff c.code (ms j) f (ms (j+1))).headers b name = some e →
      ∃ w, flowOf c.code.base.params c.code.base.source f.point = some w ∧
        (h.leave w f).headers f.act name = some e) := by
  obtain ⟨fresh, _⟩ := L.below under
  obtain ⟨live, row⟩ := L.runs
  rw [L.handoff_eq]
  cases flow : flowOf c.code.base.params c.code.base.source f.point with
  | none =>
    constructor <;> intro saved <;>
      simp only [Ledger.step, Ledger.stepIn, live, row, flow, fresh, ↓reduceIte] at saved <;> cases saved
  | some w =>
    constructor <;> intro saved <;>
      simp only [Ledger.step, Ledger.stepIn, live, row, flow, fresh, ↓reduceIte] at saved <;> split at saved <;>
        first | exact ⟨w, rfl, saved⟩ | cases saved

/-- State roots are snapshots of the last atomic entry. They follow the
launching activation, independently of the current reference bindings. -/
theorem inheritsOpened (L : MemberLaunch c env ms n j st f es cs next y k)
    (h : Ledger) {w : RefFlow} (flow : flowOf c.code.base.params c.code.base.source f.point = some w) :
    (h.handoff c.code (ms j) f (ms (j+1))).opened (y, 0) =
      h.opened f.act := by
  obtain ⟨fresh, added⟩ := L.child_record
  obtain ⟨live, row⟩ := L.runs
  rw [L.handoff_eq]
  simp only [Ledger.step, Ledger.stepIn, live, row, flow, fresh, added, ↓reduceIte]

#print axioms inheritsOpened
#print axioms handoff_eq
#print axioms inheritsLedger
#print axioms inheritedOnly

end Kernel.CallProof.MemberLaunch

namespace Kernel.SoloOffset.Visit
open CallProof

/-- The records are indexed by turn. Only the old turn is read from
the pre-launch assignment. The successor equation is the recurrence of
the ledger on the extended path. -/
theorem recorded_path {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {ss : Nat → StepSource} {j : Nat} {st f es cs next key p h k}
    (a : Visit c env (ms j) f k p h)
    (L : MemberLaunch c env ms (j+1) j st f es cs next a.strand key)
    (chosen : ss j = .strand st.id) (first : a.first = ms (j+1))
    (records : Nat → Ledger) (before : h = records j)
    (extend : records (j+1) = (records j).step c.code
      (ms j) (ss j) (ms (j+1))) :
    OffsetsSeen c env a.strand p.fn p.offsets a.first (records (j+1)) a.last a.seen a.ledger := by
  have post : records (j+1) = h.handoff c.code (ms j) f a.first := by
    rw [extend, chosen, ← before, first, L.handoff_eq]
  rw [post]
  exact a.path

end Kernel.SoloOffset.Visit

namespace Kernel.OffsetsSeen

/-- The integer observations ignore the initial ledger. The final
ledger is existential because a local header can see the difference. -/
theorem replay_values {c : Started SiteCode} {env : Env} {y : StrandId} {fn : String}
    {os : List SiteOffset} {start last : Machine SourcePt} {initial final : Ledger}
    {seen : List (Option Nat)}
    (path : OffsetsSeen c env y fn os start initial last seen final) (other : Ledger) :
    ∃ ledger, OffsetsSeen c env y fn os start other last seen ledger := by
  induction path with
  | start => exact ⟨_, .start⟩
  | step _ step ih =>
    obtain ⟨_, prior⟩ := ih
    exact ⟨_, .step prior step⟩

end Kernel.OffsetsSeen

namespace Kernel.Ledger

variable {L : Ledger} {w : RefFlow} {f : Frame SourcePt} {key r : String}
    {loop : SPos} {rs : List String} {e : LastBound}

theorem header_repeat
    (header : (w.reads.stepAt w.names (w.nodeAt f.point)).header = some (loop, rs))
    (holder : rs.find? (fun x => targetName loop x == key) = some r)
    (same : (L.now w.reads f.act r).target.loop = some loop) :
    (L.leave w f).headers f.act key = L.headers f.act key := by
  simp [leave, RefFlow.arrives, header, holder, same]

theorem header_rebound
    (header : (w.reads.stepAt w.names (w.nodeAt f.point)).header = some (loop, rs))
    (holder : rs.find? (fun x => targetName loop x == key) = some r)
    (binding : L.refs f.act r = some e) (changed : e.target.loop ≠ some loop) :
    (L.leave w f).headers f.act key = some e := by
  simp [leave, RefFlow.arrives, header, holder, now, binding, changed]

/-- A saved integer rules out the fallback to atEntry. Recover the
actual holder selected by the flow at this arrival. -/
theorem arrival_source {i z : Nat}
    (arrived : w.arrives (w.nodeAt f.point) (L.now w.reads f.act) key = some e)
    (value : e.values[i]?.join = some z) :
    ∃ loop rs r, (w.reads.stepAt w.names (w.nodeAt f.point)).header = some (loop, rs) ∧
      rs.find? (fun x => targetName loop x == key) = some r ∧
      L.refs f.act r = some e ∧ e.target.loop ≠ some loop := by
  unfold RefFlow.arrives at arrived
  obtain ⟨⟨loop, rs⟩, header, found⟩ := Option.bind_eq_some_iff.mp arrived
  obtain ⟨r, holder, used⟩ := Option.bind_eq_some_iff.mp found
  split at used
  · cases used
  · rename_i changed
    cases Option.some.inj used
    refine ⟨loop, rs, r, header, holder, ?_, changed⟩
    cases binding : L.refs f.act r with
    | none => simp [now, binding] at value
    | some saved => simp [now, binding]

/-- The current row's arrival has priority, followed by the previous
ledger only when this row supplies no new entry. -/
theorem pending_source {prm : RowParams} {src : Source} {act : ActId} {i z : Nat}
    (observed : (L.atLaunch prm src f).headers act key = some e)
    (value : e.values[i]?.join = some z) :
    L.headers act key = some e ∨
    ∃ w loop rs r, flowOf prm src f.point = some w ∧ act = f.act ∧
      (w.reads.stepAt w.names (w.nodeAt f.point)).header = some (loop, rs) ∧
      rs.find? (fun x => targetName loop x == key) = some r ∧
      L.refs f.act r = some e ∧ e.target.loop ≠ some loop := by
  unfold atLaunch at observed
  split at observed
  · rename_i w flow
    by_cases owner : act = f.act
    · subst act
      simp only [leave] at observed
      cases arr : w.arrives (w.nodeAt f.point) (L.now w.reads f.act) key with
      | none => rw [arr] at observed; exact .inl observed
      | some saved =>
        rw [arr] at observed
        have eq : saved = e := Option.some.inj observed
        subst saved
        obtain ⟨loop, rs, r, details⟩ := arrival_source arr value
        exact .inr ⟨w, loop, rs, r, flow, rfl, details⟩
    · exact .inl (by simpa only [leave, ite_eq_right owner] using observed)
  · exact .inl observed

end Kernel.Ledger

namespace Kernel.SoloOffset.Visit
open CallProof

variable {c : Started SiteCode} {env : Env} {ms path : Nat → Machine SourcePt}
    {choices : Nat → StepSource} {j : Nat} {f : Frame SourcePt} {p q : SitePlace} {k l : Nat}

/-- A visit is indexed by the old machine, whereas the actual member
installation is indexed by the extended sequence. Relate just the two
turns at the cut, without changing the visit or its observation list. -/
theorem at_extension {st es cs next key} {h post : Ledger}
    (a : Visit c env (ms j) f k p h)
    (launch : MemberLaunch c env path (j+1) j st f es cs next a.strand key)
    (atCut : path j = ms j) (first : a.first = path (j+1))
    (chosen : choices j = .strand st.id)
    (step : post = h.step c.code (ms j) (choices j) (path (j+1))) :
    OffsetsSeen c env a.strand p.fn p.offsets a.first post a.last a.seen a.ledger := by
  have handoff := launch.handoff_eq h
  rw [atCut] at handoff
  rw [step, chosen, ← handoff, ← first]
  exact a.path

/-- The successor has a strictly later turn than every old machine,
so assigning its ledger preserves the whole selected prefix. This
extends any supplied assignment. Its validity before the launch stays
with the provider of the prefix. -/
theorem extend_records {st es cs next ka kb}
    (cut : SelectedPrefix c env path choices (j+1)) (old : ∀ i ≤ j, path i = ms i)
    (history : Machine SourcePt → Ledger)
    (a : Visit c env (ms j) f k p (history (ms j)))
    (b : Visit c env (ms j) f l q (history (ms j)))
    (left : MemberLaunch c env path (j+1) j st f es cs next a.strand ka)
    (right : MemberLaunch c env path (j+1) j st f es cs next b.strand kb)
    (chosen : choices j = .strand st.id) (first : a.first = path (j+1)) (second : b.first = path (j+1)) :
    ∃ later : Machine SourcePt → Ledger,
      (∀ i ≤ j, later (path i) = history (ms i)) ∧
      later (path (j+1)) = (history (ms j)).step c.code
        (ms j) (choices j) (path (j+1)) ∧
      OffsetsSeen c env a.strand p.fn p.offsets a.first (later (path (j+1))) a.last a.seen a.ledger ∧
      OffsetsSeen c env b.strand q.fn q.offsets b.first (later (path (j+1))) b.last b.seen b.ledger := by
  classical
  let post := (history (ms j)).step c.code (ms j) (choices j) (path (j+1))
  let later := fun m => if m = path (j+1) then post else history m
  have step : later (path (j+1)) = post := ite_eq_left rfl
  have atCut := old j (Nat.le_refl _)
  refine ⟨later, ?_, step, a.at_extension left atCut first chosen step,
    b.at_extension right atCut second chosen step⟩
  intro i le
  have fresh : path i ≠ path (j+1) := by
    intro eq
    have same := ArrivalValues.index_eq cut.run (Nat.le_refl _) (Nat.le_succ_of_le le) eq
    exact (Nat.ne_of_lt (Nat.lt_succ_of_le le)) same
  have kept : later (path i) = history (path i) := ite_eq_right fresh
  exact kept.trans (congrArg history (old i le))

#print axioms extend_records

end Kernel.SoloOffset.Visit

namespace Kernel.SoloOffset.Visit

/-- Identify the extension with any replay of the selected steps. The
old recurrence stops before the launch. At the new turn use the source
of the extension, with no constraint on the old source there. -/
theorem records_agree {c : Started SiteCode} {ms path : Nat → Machine SourcePt}
    {ss choices : Nat → StepSource} {j : Nat} {history later : Machine SourcePt → Ledger}
    (old : ∀ i ≤ j, path i = ms i) (selected : ∀ i < j, choices i = ss i)
    (initial : history (ms 0) = {})
    (prior : ∀ i < j, history (ms (i+1)) = (history (ms i)).step
      c.code (ms i) (ss i) (ms (i+1)))
    (kept : ∀ i ≤ j, later (path i) = history (ms i))
    (added : later (path (j+1)) = (history (ms j)).step c.code
      (ms j) (choices j) (path (j+1)))
    (records : Nat → Ledger) (zero : records 0 = {})
    (step : ∀ i < j+1, records (i+1) = (records i).step c.code
      (path i) (choices i) (path (i+1))) :
    ∀ i ≤ j+1, later (path i) = records i := by
  intro i le
  induction i with
  | zero => exact (kept 0 (Nat.zero_le _)).trans (initial.trans zero.symm)
  | succ i ih =>
    have bound := Nat.le_of_succ_le_succ le
    rw [step i le, ← ih (Nat.le_succ_of_le bound), kept i bound]
    rcases Nat.lt_or_eq_of_le bound with earlier | last
    · rw [kept (i+1) earlier, old i bound, selected i earlier, old (i+1) earlier]
      exact prior i earlier
    · subst i
      rw [old j (Nat.le_refl _)]
      exact added

#print axioms records_agree

end Kernel.SoloOffset.Visit

namespace Kernel.SoloOffset.Visit
open CallProof MemberEntry

/-- Extend the selected history by the actual launch. Both children
start from its recorded successor, while fixed offsets still use the
pending frame at the old cut. The assignment need not predict the
ledger of any machine outside the original prefix. -/
theorem paired_recorded {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {permits : HostPermits} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
    {j : Nat} {f : Frame SourcePt} {p q : SitePlace} {k l : Nat} {history : Machine SourcePt → Ledger}
    (prior : Ledger.OnPrefix (R.started src start received) env ms ss j history)
    (a : Visit (R.started src start received) env (ms j) f k p (history (ms j)))
    (b : Visit (R.started src start received) env (ms j) f l q (history (ms j)))
    (w : Witness R) (accepted : R.Accepts src) (base : R.TrustedBase permits src env start) :
    let c := R.started src start received
    ∃ path choices later, ∃ cut : SelectedPrefix c env path choices (j+1),
      Ledger.OnPrefix c env path choices (j+1) later ∧
      (∀ i ≤ j, path i = ms i) ∧ (∀ i < j, choices i = ss i) ∧
      (∀ i ≤ j, later (path i) = history (ms i)) ∧
      launchLedger c env (path j) f later = launchLedger c env (ms j) f history ∧
      a.first = path (j+1) ∧ b.first = path (j+1) ∧
      OffsetsSeen c env a.strand p.fn p.offsets a.first (later (path (j+1))) a.last a.seen a.ledger ∧
      OffsetsSeen c env b.strand q.fn q.offsets b.first (later (path (j+1))) b.last b.seen b.ledger ∧
      ∃ st es cs next ka kb,
        ∃ left : MemberLaunch c env path (j+1) j st f es cs next a.strand ka,
        ∃ right : MemberLaunch c env path (j+1) j st f es cs next b.strand kb,
        choices j = .strand st.id ∧ ka.index = k ∧ kb.index = l ∧
        MemberEntry.Entry a.first a.strand ka ∧ MemberEntry.Entry b.first b.strand kb ∧
        (LaunchInputs w src start received cut.run left → BirthValues w src start received cut.run left) ∧
        (LaunchInputs w src start received cut.run right → BirthValues w src start received cut.run right) := by
  let c := R.started src start received
  obtain ⟨path, choices, cut, old, selected, first, second, st, es, cs, next, ka, kb, left, right,
    chosen, ia, ib, ea, eb, va, vb⟩ := a.paired ⟨prior.start, prior.taken⟩ b w accepted base
  obtain ⟨later, kept, added, pa, pb⟩ :=
    extend_records cut old history a b left right chosen first second
  refine ⟨path, choices, later, cut, ⟨cut.start, cut.taken, ?_⟩, old, selected, kept, ?_, first, second,
    pa, pb, st, es, cs, next, ka, kb, left, right, chosen, ia, ib, ea, eb, va, vb⟩
  · apply records_agree (c := c) old selected (prior.recorded 0 (Nat.zero_le _)) _ kept added
      (Ledger.along c path choices) rfl (fun _ _ => rfl)
    intro i lt
    rw [prior.recorded (i+1) lt, prior.recorded i (Nat.le_of_lt lt)]
    rfl
  · unfold launchLedger
    rw [kept j (Nat.le_refl _)]

#print axioms paired_recorded
end Kernel.SoloOffset.Visit
