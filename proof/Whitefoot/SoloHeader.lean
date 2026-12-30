import Whitefoot.SoloReadSources
import Whitefoot.ConcurrencyProof.ReplaySteps
import Whitefoot.SafetyMachine

/-! # Header records along a member's own steps [PAR-1, PAR-2] -/

namespace Kernel.OffsetsSeen

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
    {y : StrandId} {f : Frame SourcePt}

/-- The executing frame's origin extends the strand id. The new members
of an ordered launch extend that origin by one more component. -/
theorem not_reinstalled (valid : Launch.Valid m)
    (step : stepBy c env.solo m y = some n) (frame : rowFrame? m (.strand y) = some f) :
    firstAmong (n.members.drop m.members.length) (y, 0) = false := by
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨st, lookup, active⟩, room⟩ := stepStrand_next_shape raw
  have id : st.id = y := eq_of_beq (List.find?_some
    (show m.strands.find? (·.id == y) = some st from lookup))
  subst y
  cases empty : st.pending with
  | cons => simp [rowFrame?, lookup, empty] at frame
  | nil =>
    have mode : st.mode = .run := by
      cases eq : st.mode <;> first | rfl | simp [rowFrame?, lookup, empty, eq] at frame
    have top : st.frames.head? = some f := by
      simpa [rowFrame?, lookup, empty, mode] using frame
    obtain ⟨fs, frames⟩ := List.head?_eq_some_iff.mp top
    obtain ⟨store, evs, ctl, out, eff, row, control, done⟩ :=
      ReplaySteps.rowNext step lookup empty mode frames
    by_cases site : ∃ es cs next, ctl = .overlap es cs next
    · obtain ⟨es, cs, next, rfl⟩ := site
      have run : Launch.Running c env.solo m st f fs store evs (.overlap es cs next) :=
        ⟨live, lookup, active, room, empty, mode, frames, row⟩
      obtain ⟨_, batch, _, members, _⟩ := (Launch.orderedExact run rfl step).batch
      have base : (Launch.prepare m st.id f.origin store evs).members = m.members :=
        FrameSample.afterRow_members _ _ _ _
      have below := ((valid.strands st (List.mem_of_find?_eq_some lookup)).2 f
        (by rw [frames]; exact List.mem_cons_self)).2
      rw [members, batch.members, base, List.drop_left]
      apply Bool.eq_false_iff.mpr
      intro added
      obtain ⟨pair, mem, matchesId⟩ := List.any_eq_true.mp (Bool.and_eq_true.mp added).2
      obtain ⟨i, pos⟩ := List.mem_iff_getElem?.mp mem
      have bound := (List.getElem?_eq_some_iff.mp pos).1
      rw [Launch.recordSize] at bound
      rw [Launch.recordAt _ _ _ _ _ _ _ bound] at pos
      cases Option.some.inj pos
      have size := congrArg List.length (eq_of_beq matchesId)
      simp only [List.length_append, List.length_cons, List.length_nil] at size
      have le := below.length_le
      omega
    · have same : out.members = m.members :=
        (congrArg (·.2.1) (EndOf.applyControl_sites control site)).trans
          (FrameSample.afterRow_members _ _ _ _)
      rw [done]
      change firstAmong (out.members.drop m.members.length) _ = false
      rw [same, List.drop_length]
      rfl

end Kernel.OffsetsSeen

namespace Kernel.OffsetsSeen

variable {c : Started SiteCode} {env : Env} {y : StrandId} {fn : String} {os : List SiteOffset}
    {start last : Machine SourcePt} {initial final : Ledger} {seen : List (Option Nat)}
    {key : String} {e : LastBound} {i z : Nat}

private theorem valid_at (path : OffsetsSeen c env y fn os start initial last seen final)
    (valid : Launch.Valid start) : Launch.Valid last := by
  induction path with
  | start => exact valid
  | step _ step ih => exact (Launch.progress ih step).valid

/-- A completed step can keep this member's header or record the
current arrival. A new ordered child only inherits its own entries. -/
private theorem previous {u v : Machine SourcePt} {l : Ledger}
    (valid : Launch.Valid u) (step : stepBy c env.solo u y = some v)
    (lookup : (l.step c.code.base.params c.code.base.source u (.strand y) v).headers
      (y, 0) key = some e) :
    l.headers (y, 0) key = some e ∨
    ∃ f, rowFrame? u (.strand y) = some f ∧
      (l.atLaunch c.code.base.params c.code.base.source f).headers (y, 0) key = some e := by
  unfold Ledger.step Ledger.stepIn at lookup
  cases frame : rowFrame? u (.strand y) with
  | none => rw [frame] at lookup; exact .inl lookup
  | some f =>
    have absent := not_reinstalled valid step frame
    refine .inr ⟨f, frame, ?_⟩
    rw [frame] at lookup
    cases flow : flowOf c.code.base.params c.code.base.source f.point <;>
      by_cases live : (y, 0) ∈ u.store.acts <;>
      simp [Ledger.atLaunch, Ledger.stepFrame, flow, absent, live] at lookup ⊢ <;>
      exact lookup

/-- A saved integer has an actual incoming binding at a prefix or the
same entry at birth. Keep the selected holder, position and flow together. -/
theorem header_origin (path : OffsetsSeen c env y fn os start initial last seen final)
    (valid : Launch.Valid start) (lookup : final.headers (y, 0) key = some e)
    (value : e.values[i]?.join = some z) :
    initial.headers (y, 0) key = some e ∨
    ∃ u prior l, OffsetsSeen c env y fn os start initial u prior l ∧
      ∃ f w loop rs r, rowFrame? u (.strand y) = some f ∧ f.act = (y, 0) ∧
        flowOf c.code.base.params c.code.base.source f.point = some w ∧
        (w.reads.stepAt w.names (w.nodeAt f.point)).header = some (loop, rs) ∧
        rs.find? (fun x => targetName loop x == key) = some r ∧
        l.refs f.act r = some e ∧ e.target.loop ≠ some loop := by
  induction path with
  | start => exact .inl lookup
  | @step u v prior l cut step ih =>
    rcases previous (cut.valid_at valid) step lookup with old | ⟨f, frame, pending⟩
    · exact ih old
    rcases Ledger.pending_source pending value with old | ⟨w, loop, rs, r, flow, own, details⟩
    · exact ih old
    exact .inr ⟨u, prior, l, cut, f, w, loop, rs, r, frame, own.symm, flow, details⟩

end Kernel.OffsetsSeen

namespace Kernel.SoloOffset.Visit
open CallProof

/-- The pending row is part of the observation, but may not have
executed. The inherited alternative uses the launcher's pending header
before the launching row binds any variable. -/
theorem header_source {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {n j : Nat} {st f es cs next k p h key} (a : Visit c env (ms j) f k p h)
    (L : MemberLaunch c env ms n j st f es cs next a.strand key)
    (first : a.first = ms (j+1))
    {launch : Ledger} {i v pos : Nat} {loop : SPos} {holder : String} {root : SRoot}
    (inside : p.localHeader loop = true)
    (read : a.observed launch i (.header loop holder root pos) = some v) :
    ∃ e : LastBound, e.target.place.map (·.place.root) = some root ∧ e.values[pos]?.join = some v ∧
      ((h.atLaunch c.code.base.params c.code.base.source f).headers f.act
        (targetName loop holder) = some e ∨
      ∃ u prior l, OffsetsSeen c env a.strand p.fn p.offsets a.first
        (h.handoff c.code.base.params c.code.base.source (ms j) f a.first) u prior l ∧
        ∃ g w q rs r, rowFrame? u (.strand a.strand) = some g ∧ g.act = (a.strand, 0) ∧
          flowOf c.code.base.params c.code.base.source g.point = some w ∧
          (w.reads.stepAt w.names (w.nodeAt g.point)).header = some (q, rs) ∧
          rs.find? (fun x => targetName q x == targetName loop holder) = some r ∧
          l.refs g.act r = some e ∧ e.target.loop ≠ some q) := by
  obtain ⟨g, frame, e, found, target, value⟩ := a.local_header inside read
  refine ⟨e, target, value, ?_⟩
  rcases Ledger.pending_source found value with old | ⟨w, q, rs, r, flow, own, details⟩
  · have valid : Launch.Valid a.first := by
      rw [first]
      exact (Launch.progress (Launch.reachedValid L.begins.begins.running.1)
        L.begins.begins.step).valid
    rcases a.path.header_origin valid old value with inherited | localSource
    · left
      rw [first] at inherited
      cases flow : flowOf c.code.base.params c.code.base.source f.point with
      | none =>
        have fresh := L.child_record.1
        simp [Ledger.handoff, Ledger.stepFrame, flow, fresh] at inherited
      | some w =>
        have kept := (L.inheritsLedger h flow).2
        rw [kept] at inherited
        simpa only [Ledger.atLaunch, flow] using inherited
    · exact .inr localSource
  · exact .inr ⟨a.last, a.seen, a.ledger, a.path, g, w, q, rs, r, frame, own.symm, flow, details⟩

#print axioms header_source

end Kernel.SoloOffset.Visit
