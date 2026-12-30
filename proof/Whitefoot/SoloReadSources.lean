import Whitefoot.SoloOffsets
import Whitefoot.CallProof.Climb
import Whitefoot.SafetyProof.SelectedPrefix
import Whitefoot.SafetyProof.MemberLaunch

/-! # Reading a member on a chosen launch history [PAR-1, PAR-2] -/

namespace Kernel.SoloOffset.Visit
open CallProof

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
  {f : Frame SourcePt} {k : Nat} {p : SitePlace} {history : Ledger}

/-- Identify the launcher on the supplied run. Its frame is fixed by the
lookup that produced the visit, including its activation and arguments. -/
theorem indexed {ms : Nat → Machine SourcePt} {n j : Nat}
    (a : Visit c env (ms j) f k p history) (run : RunTo c env ms n) (lt : j < n)
    (first : a.first = ms (j+1)) :
    ∃ (key : MemberKey) st es cs next, key.index = k ∧ MemberEntry.Entry a.first a.strand key ∧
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
    exact ⟨g, frame, e, lookup, eq_of_beq eq, value⟩
  · cases value

/-- Direct offsets may be observed before a pending row becomes ready.
Keep the store at the successful observation and its whole suffix. -/
theorem value_source {root : String} {pos : SPos}
    (hit : p.offsets[i]? = some (.value root pos))
    (read : a.observed launch i (.value root pos) = some v) :
    ∃ u prior l, OffsetsSeen c env a.strand p.fn p.offsets a.first
      (history.step c.code.base.params c.code.base.source m (.strand f.act.1) a.first) u prior l ∧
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
      a.first = path (j+1) ∧ b.first = path (j+1) := by
  obtain ⟨st, _, _, step⟩ := a.begins.launch
  let path := fun i => if i ≤ j then ms i else a.first
  let choices := fun i => if i < j then ss i else StepSource.strand st.id
  have old (i) (le : i ≤ j) : path i = ms i := ite_eq_left le
  have taken (i) (lt : i < j) : choices i = ss i := ite_eq_left lt
  have next : path (j+1) = a.first := ite_eq_right (Nat.not_succ_le_self j)
  refine ⟨path, choices, ?_, old, taken, next.symm, (a.same_first prior.reaches b).symm.trans next.symm⟩
  have cut : SelectedPrefix c env path choices j := by
    refine ⟨(old 0 (Nat.zero_le _)).trans prior.start, fun i lt => ?_⟩
    rw [old i (Nat.le_of_lt lt), taken i lt, old (i+1) lt]
    exact prior.taken i lt
  apply cut.extend
  rw [old j (Nat.le_refl _), next, show choices j = .strand st.id from ite_eq_right (Nat.lt_irrefl _)]
  exact step

#print axioms extend_pair

end Kernel.SoloOffset.Visit
