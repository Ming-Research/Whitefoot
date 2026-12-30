import Whitefoot.SoloOffsets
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
