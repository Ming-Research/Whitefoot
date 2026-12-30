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
  | none =>
    rw [frame] at lookup
    exact .inl ⟨by simp [NoBinding, frame], lookup⟩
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

namespace Kernel.RefFlow

variable (w : RefFlow) {L : Ledger} {f : Frame SourcePt} {st : Store}
    {r : String} {i z : Nat}

theorem leaves_source {n : FlowNode} {act : ActId}
    (hit : (w.leaves n (L.now w.reads act) r).values[i]?.join = some z) :
    ∃ e, L.refs act r = some e ∧ e.values[i]?.join = some z := by
  unfold leaves at hit
  dsimp only at hit
  rw [List.getElem?_take] at hit
  split at hit
  · cases old : L.refs act r with
    | none => simp [now, old] at hit
    | some e => exact ⟨e, rfl, by simpa [now, old] using hit⟩
  · cases hit

/-- The newly evaluated suffix starts immediately after the prefix
retained through the incoming holder. Its indices still refer to the
whole resolved place. -/
def EvaluatedOffset (L : Ledger) (f : Frame SourcePt) (st : Store)
    (r : String) (i z : Nat) : Prop :=
  let n := w.nodeAt f.point
  let step := w.reads.stepAt w.names n
  let base := step.through.map (w.leaves n (L.now w.reads f.act))
  ∃ t q, step.forms = some (r, some t) ∧
    w.reads.readFrom n.1 t (base.bind (·.target.place)) = some q ∧
    ((base.map (·.values)).getD []).length ≤ i ∧
    (q.offsets[i]? = some (.lit z) ∨ ∃ root here v,
      q.offsets[i]? = some (.value root here) ∧
      st.get? (memberBinding f root) = some (.owned (.int 64 false v)) ∧ v.toNat = z)

/-- A rebind takes its prefix only from the indicated source. The
lookup after leaves excludes positions removed by truncation. -/
def Retains (n : FlowNode) (now : String → LastBound) (r : String) (i z : Nat)
    (x : String) : Prop :=
  let step := w.reads.stepAt w.names n
  (w.leaves n now x).values[i]?.join = some z ∧
    (if step.forms.map (·.1) = some r then step.through = some x else x = r)

theorem binding_source
    (hit : (w.binds (w.nodeAt f.point) st f (L.now w.reads f.act) r).values[i]?.join = some z) :
    (∃ x, w.Retains (w.nodeAt f.point) (L.now w.reads f.act) r i z x ∧
      ∃ e, L.refs f.act x = some e ∧ e.values[i]?.join = some z) ∨
    w.EvaluatedOffset L f st r i z := by
  let n := w.nodeAt f.point
  let step := w.reads.stepAt w.names n
  let base := step.through.map (w.leaves n (L.now w.reads f.act))
  let kept := (base.map (·.values)).getD []
  have unchanged (h : (w.leaves n (L.now w.reads f.act) r).values[i]?.join = some z) :=
    w.leaves_source h
  cases forms : step.forms with
  | none =>
    simp only [binds, show (w.reads.stepAt w.names (w.nodeAt f.point)).forms = none from forms] at hit
    exact .inl ⟨r, ⟨hit, by
      change if step.forms.map (·.1) = some r then step.through = some r else r = r
      simp [forms]⟩, unchanged hit⟩
  | some pair =>
    obtain ⟨x, t⟩ := pair
    simp only [binds, show (w.reads.stepAt w.names (w.nodeAt f.point)).forms = some (x, t) from forms] at hit
    by_cases same : x = r
    · subst x
      simp only [ite_eq_left rfl] at hit
      rcases Nat.lt_or_ge i kept.length with short | suffix
      · rw [List.getElem?_append_left short] at hit
        change kept[i]?.join = some z at hit
        cases through : step.through with
        | none => simp [kept, base, through] at hit
        | some src =>
          have saved : (w.leaves n (L.now w.reads f.act) src).values[i]?.join = some z := by
            simpa only [kept, base, through, Option.map_some, Option.getD_some] using hit
          refine .inl ⟨src, ⟨saved, ?_⟩, w.leaves_source saved⟩
          change if step.forms.map (·.1) = some r then step.through = some src else src = r
          simp [forms, through]
      · rw [List.getElem?_append_right suffix, List.getElem?_map] at hit
        cases t with
        | none => simp at hit
        | some tree =>
          let selected := w.reads.readFrom n.1 tree (base.bind (·.target.place))
          change (((((selected.map (·.offsets.drop kept.length)).getD [])[i - kept.length]?).map
            (fun | .lit v => some v | .value root _ => countIn st f root | _ => none))).join = some z at hit
          cases found : selected with
          | none => simp [found] at hit
          | some q =>
            refine .inr ⟨tree, q, forms, found, suffix, ?_⟩
            rw [found, Option.map_some, Option.getD_some, List.getElem?_drop, Nat.add_sub_of_le suffix] at hit
            cases offset : q.offsets[i]? with
            | none => simp [offset] at hit
            | some o =>
              rw [offset, Option.map_some] at hit
              cases o with
              | lit v =>
                have eq : v = z := Option.some.inj hit
                exact .inl (by rw [eq])
              | value root here =>
                change countIn st f root = some z at hit
                unfold countIn at hit
                split at hit
                · rename_i v stored
                  exact .inr ⟨root, here, v, rfl, stored, Option.some.inj hit⟩
                · cases hit
              | captured | header => cases hit
    · simp only [ite_eq_right same] at hit
      exact .inl ⟨r, ⟨hit, by
        change if step.forms.map (·.1) = some r then step.through = some r else r = r
        simp [forms, same]⟩, unchanged hit⟩

end Kernel.RefFlow

namespace Kernel.OffsetsSeen

variable {c : Started SiteCode} {env : Env} {y : StrandId} {fn : String} {os : List SiteOffset}
    {start last : Machine SourcePt} {initial final : Ledger} {seen : List (Option Nat)}
    {r : String} {e : LastBound} {i z : Nat}

def NoBinding (c : Started SiteCode) (u : Machine SourcePt) (y : StrandId) : Prop :=
  ∀ f, rowFrame? u (.strand y) = some f → f.act = (y, 0) →
    flowOf c.code.base.params c.code.base.source f.point = none

private theorem reference_step {u v : Machine SourcePt} {l : Ledger}
    (valid : Launch.Valid u) (step : stepBy c env.solo u y = some v)
    (lookup : (l.step c.code.base.params c.code.base.source u (.strand y) v).refs (y, 0) r = some e) :
    (NoBinding c u y ∧ l.refs (y, 0) r = some e) ∨
    ∃ f w, rowFrame? u (.strand y) = some f ∧ f.act = (y, 0) ∧
      flowOf c.code.base.params c.code.base.source f.point = some w ∧
      w.binds (w.nodeAt f.point) u.store f (l.now w.reads f.act) r = e := by
  unfold Ledger.step Ledger.stepIn at lookup
  cases frame : rowFrame? u (.strand y) with
  | none =>
    rw [frame] at lookup
    exact .inl ⟨by simp [NoBinding, frame], lookup⟩
  | some f =>
    have absent := not_reinstalled valid step frame
    rw [frame] at lookup
    cases flow : flowOf c.code.base.params c.code.base.source f.point with
    | none =>
      refine .inl ⟨by simp [NoBinding, frame, flow], ?_⟩
      by_cases live : (y, 0) ∈ u.store.acts <;>
        simp [Ledger.stepFrame, flow, live] at lookup <;> exact lookup
    | some w =>
      by_cases live : (y, 0) ∈ u.store.acts
      · by_cases own : (y, 0) = f.act
        · refine .inr ⟨f, w, frame, own.symm, flow, ?_⟩
          simpa only [Ledger.stepFrame, flow, ite_eq_left live, ite_eq_left own, Option.some.injEq]
            using lookup
        · refine .inl ⟨?_, ?_⟩
          · intro g atRow act
            rw [frame] at atRow
            cases Option.some.inj atRow
            exact False.elim (own act.symm)
          · simpa only [Ledger.stepFrame, flow, ite_eq_left live, ite_eq_right own] using lookup
      · simp [Ledger.stepFrame, flow, live, absent] at lookup

/-- Each link records the full incoming and outgoing bindings. A fresh
suffix ends the backwards walk at the row that evaluated it. -/
inductive ReferenceTrace (c : Started SiteCode) (env : Env) (y : StrandId) (fn : String)
    (os : List SiteOffset) (start : Machine SourcePt) (initial : Ledger) (i z : Nat) :
    Machine SourcePt → Ledger → String → LastBound → Prop where
  | saved {r e} : initial.refs (y, 0) r = some e → e.values[i]?.join = some z →
      ReferenceTrace c env y fn os start initial i z start initial r e
  | unchanged {u v l r e} :
      ReferenceTrace c env y fn os start initial i z u l r e →
      NoBinding c u y →
      stepBy c env.solo u y = some v →
      (l.step c.code.base.params c.code.base.source u (.strand y) v).refs (y, 0) r = some e →
      ReferenceTrace c env y fn os start initial i z v
        (l.step c.code.base.params c.code.base.source u (.strand y) v) r e
  | retained {x old u v prior l r e f w} :
      OffsetsSeen c env y fn os start initial u prior l →
      stepBy c env.solo u y = some v →
      rowFrame? u (.strand y) = some f → f.act = (y, 0) →
      flowOf c.code.base.params c.code.base.source f.point = some w →
      w.binds (w.nodeAt f.point) u.store f (l.now w.reads f.act) r = e →
      (l.step c.code.base.params c.code.base.source u (.strand y) v).refs (y, 0) r = some e →
      w.Retains (w.nodeAt f.point) (l.now w.reads f.act) r i z x →
      l.refs (y, 0) x = some old →
      ReferenceTrace c env y fn os start initial i z u l x old →
      ReferenceTrace c env y fn os start initial i z v
        (l.step c.code.base.params c.code.base.source u (.strand y) v) r e
  | formed {u v prior l r e f w} :
      OffsetsSeen c env y fn os start initial u prior l →
      stepBy c env.solo u y = some v →
      rowFrame? u (.strand y) = some f → f.act = (y, 0) →
      flowOf c.code.base.params c.code.base.source f.point = some w →
      w.binds (w.nodeAt f.point) u.store f (l.now w.reads f.act) r = e →
      (l.step c.code.base.params c.code.base.source u (.strand y) v).refs (y, 0) r = some e →
      w.EvaluatedOffset l f u.store r i z →
      ReferenceTrace c env y fn os start initial i z v
        (l.step c.code.base.params c.code.base.source u (.strand y) v) r e

theorem reference_trace (path : OffsetsSeen c env y fn os start initial last seen final)
    (valid : Launch.Valid start) (lookup : final.refs (y, 0) r = some e)
    (value : e.values[i]?.join = some z) :
    ReferenceTrace c env y fn os start initial i z last final r e := by
  induction path generalizing r e with
  | start => exact .saved lookup value
  | @step u v prior l cut step ih =>
    rcases reference_step (cut.valid_at valid) step lookup with old | ⟨f, w, frame, own, flow, eq⟩
    · exact .unchanged (ih old.2 value) old.1 step lookup
    rw [← eq] at value
    rcases w.binding_source value with ⟨x, kept, old, found, hit⟩ | made
    · rw [own] at found
      exact .retained cut step frame own flow eq lookup kept found (ih found hit)
    · exact .formed cut step frame own flow eq lookup made

#print axioms reference_trace

theorem ReferenceTrace.origin
    (trace : ReferenceTrace c env y fn os start initial i z last final r e) :
    (∃ x old, initial.refs (y, 0) x = some old ∧ old.values[i]?.join = some z) ∨
    ∃ u prior l, OffsetsSeen c env y fn os start initial u prior l ∧
      ∃ f w x, rowFrame? u (.strand y) = some f ∧ f.act = (y, 0) ∧
        flowOf c.code.base.params c.code.base.source f.point = some w ∧
        w.EvaluatedOffset l f u.store x i z := by
  induction trace with
  | saved old hit => exact .inl ⟨_, _, old, hit⟩
  | unchanged _ _ _ _ ih => exact ih
  | retained _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | formed cut _ frame own flow _ _ made =>
    exact .inr ⟨_, _, _, cut, _, _, _, frame, own, flow, made⟩

/-- Copying through another holder may change the name but cannot
change the index of a retained number. Only a formation can add it. -/
theorem reference_origin (path : OffsetsSeen c env y fn os start initial last seen final)
    (valid : Launch.Valid start) (lookup : final.refs (y, 0) r = some e)
    (value : e.values[i]?.join = some z) :
    (∃ x old, initial.refs (y, 0) x = some old ∧ old.values[i]?.join = some z) ∨
    ∃ u prior l, OffsetsSeen c env y fn os start initial u prior l ∧
      ∃ f w x, rowFrame? u (.strand y) = some f ∧ f.act = (y, 0) ∧
        flowOf c.code.base.params c.code.base.source f.point = some w ∧
        w.EvaluatedOffset l f u.store x i z := by
  (path.reference_trace valid lookup value).origin

#print axioms reference_origin

end Kernel.OffsetsSeen

namespace Kernel.SoloOffset.Visit
open CallProof

/-- The incoming reference at the exact header arrival has the observed
root and number. Follow that binding back through each retained prefix. -/
theorem header_trace {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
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
          l.refs g.act r = some e ∧ e.target.loop ≠ some q ∧
          OffsetsSeen.ReferenceTrace c env a.strand p.fn p.offsets a.first
            (h.handoff c.code.base.params c.code.base.source (ms j) f a.first) pos v u l r e) := by
  obtain ⟨e, target, value, source⟩ := a.header_source L first inside read
  refine ⟨e, target, value, ?_⟩
  rcases source with inherited |
    ⟨u, prior, l, cut, g, w, q, rs, r, frame, own, flow, head, found, binding, fresh⟩
  · exact .inl inherited
  refine .inr ⟨u, prior, l, cut, g, w, q, rs, r, frame, own, flow, head, found, binding, fresh, ?_⟩
  rw [own] at binding
  have valid : Launch.Valid a.first := by
    rw [first]
    exact (Launch.progress (Launch.reachedValid L.begins.begins.running.1)
      L.begins.begins.step).valid
  exact cut.reference_trace valid binding value

#print axioms header_trace

/-- Trace a local header's number one step further than header_source.
A new header can use an old reference. In that case recover the saved
position before the launcher shortens its target. -/
theorem header_number {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {n j : Nat} {st f es cs next k p h key} (a : Visit c env (ms j) f k p h)
    (L : MemberLaunch c env ms n j st f es cs next a.strand key)
    (first : a.first = ms (j+1))
    {launch : Ledger} {i v pos : Nat} {loop : SPos} {holder : String} {root : SRoot}
    (inside : p.localHeader loop = true)
    (read : a.observed launch i (.header loop holder root pos) = some v) :
    (∃ e, (h.atLaunch c.code.base.params c.code.base.source f).headers f.act
      (targetName loop holder) = some e ∧ e.target.place.map (·.place.root) = some root ∧
      e.values[pos]?.join = some v) ∨
    (∃ r e, h.refs f.act r = some e ∧ e.values[pos]?.join = some v) ∨
    ∃ u prior l, OffsetsSeen c env a.strand p.fn p.offsets a.first
      (h.handoff c.code.base.params c.code.base.source (ms j) f a.first) u prior l ∧
      ∃ g w x, rowFrame? u (.strand a.strand) = some g ∧ g.act = (a.strand, 0) ∧
        flowOf c.code.base.params c.code.base.source g.point = some w ∧
        w.EvaluatedOffset l g u.store x pos v := by
  obtain ⟨e, target, value, source⟩ := a.header_trace L first inside read
  rcases source with inherited |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, trace⟩
  · exact .inl ⟨e, inherited, target, value⟩
  right
  rcases trace.origin with ⟨x, saved, old, hit⟩ | made
  · left
    rw [first] at old
    cases flow : flowOf c.code.base.params c.code.base.source f.point with
    | none =>
      have fresh := L.child_record.1
      simp [Ledger.handoff, Ledger.stepFrame, flow, fresh] at old
    | some w =>
      have refs := (L.inheritsLedger h flow).1
      rw [refs] at old
      have eq : w.leaves (w.nodeAt f.point) (h.now w.reads f.act) x = saved := by
        simpa only [Ledger.leave, ite_eq_left rfl, Option.some.injEq] using old
      rw [← eq] at hit
      exact ⟨x, w.leaves_source hit⟩
  · exact .inr made

#print axioms header_number

end Kernel.SoloOffset.Visit
