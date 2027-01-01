module

public import Whitefoot.SoloReadSources
public import Whitefoot.ConcurrencyProof.ReplayControl
public import Whitefoot.ConcurrencyProof.MemberPending
public import Whitefoot.SafetyMachine

/-! # Header records along a member's own steps [PAR-1, PAR-2] -/

@[expose] public section


namespace Kernel.OffsetsSeen

variable {c : Started SiteCode} {env : Env} {y : StrandId} {fn : String} {os : List SiteOffset}
    {start last : Machine SourcePt} {initial final : Ledger} {seen : List (Option Nat)}
    {key : String} {e : LastBound} {i z : Nat}

/-- The strand is a member's, each of its frames an activation of an origin at
or below the member's. A nested site its run takes in order adds such frames. -/
def Born (m : Machine SourcePt) (y : StrandId) : Prop :=
  ∃ t, m.strand? y = some t ∧ ReplayControl.ChildRecord y t

theorem born_at (path : OffsetsSeen c env y fn os start initial last seen final) (born : Born start y) :
    Born last y := by
  induction path with
  | start => exact born
  | step _ step ih =>
    obtain ⟨_, look, ok⟩ := ih
    exact ReplayControl.childStep look ok step

theorem Born.under {m : Machine SourcePt} {f : Frame SourcePt} (born : Born m y)
    (frame : rowFrame? m (.strand y) = some f) : y <+: f.act.1 := by
  obtain ⟨t, look, ok⟩ := born
  simp only [rowFrame?, look, Option.bind_some] at frame
  split at frame
  · obtain ⟨_, frames⟩ := List.head?_eq_some_iff.mp frame
    obtain ⟨below, same⟩ := ok.origins f (by rw [frames]; exact List.mem_cons_self)
    rw [same]
    exact below
  · cases frame

/-- The activation a step's record comes from stays at or below the member:
it is the one the record is of, or the one whose row the step executes. -/
theorem Born.source {m : Machine SourcePt} {a b : ActId} (born : Born m y) (under : y <+: a.1)
    (from_ : b = a ∨ ∃ f, rowFrame? m (.strand y) = some f ∧ b = f.act) : y <+: b.1 := by
  rcases from_ with rfl | ⟨f, frame, rfl⟩
  · exact under
  · exact born.under frame

/-- A saved integer has an actual incoming binding at a prefix or the
same entry at birth. Keep the selected holder, position and flow together.
A nested member of the run may have saved the entry and handed it back. -/
theorem header_origin (path : OffsetsSeen c env y fn os start initial last seen final)
    (born : Born start y) {a : ActId} (under : y <+: a.1) (lookup : final.headers a key = some e)
    (value : e.values[i]?.join = some z) :
    (∃ b : ActId, y <+: b.1 ∧ initial.headers b key = some e) ∨
    ∃ u prior l, OffsetsSeen c env y fn os start initial u prior l ∧
      ∃ f w loop rs r, rowFrame? u (.strand y) = some f ∧ y <+: f.act.1 ∧
        flowOf c.code.base.params c.code.base.source f.point = some w ∧
        (w.reads.stepAt w.names (w.nodeAt f.point)).header = some (loop, rs) ∧
        rs.find? (fun x => targetName loop x == key) = some r ∧
        l.refs f.act r = some e ∧ e.target.loop ≠ some loop := by
  induction path generalizing a with
  | start => exact .inl ⟨a, under, lookup⟩
  | @step u v prior l cut step ih =>
    have here := cut.born_at born
    unfold Ledger.step at lookup
    rcases Ledger.stepHeader lookup with ⟨b, source, old⟩ | ⟨f, w, frame, flow, arrived⟩
    · exact ih (here.source under source) old
    obtain ⟨loop, rs, r, header, found, binding, fresh⟩ := Ledger.arrival_source arrived value
    exact .inr ⟨u, prior, l, cut, f, w, loop, rs, r, frame, here.under frame, flow, header, found, binding, fresh⟩

end Kernel.OffsetsSeen

namespace Kernel.SoloOffset.Visit
open CallProof

theorem born {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {f k p h}
    (a : Visit c env m f k p h) (reach : Reaches c env (Machine.start c) m) :
    OffsetsSeen.Born a.first a.strand := by
  obtain ⟨launcher, _, _, step⟩ := a.begins.launch
  obtain ⟨key, listed, fresh, taken, _⟩ := a.begins.member
  have birth : MemberStart c env a.first a.strand key a.first :=
    ⟨m, launcher.id, reach, step, .refl _, fresh, listed, taken⟩
  obtain ⟨t, _, look, _⟩ := (MemberEntry.entry birth).ready
  exact ⟨t, look, PendingStep.soloRecord birth (.refl _) look⟩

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
        (h.handoff c.code (ms j) f a.first) u prior l ∧
        ∃ g w q rs r, rowFrame? u (.strand a.strand) = some g ∧ a.strand <+: g.act.1 ∧
          flowOf c.code.base.params c.code.base.source g.point = some w ∧
          (w.reads.stepAt w.names (w.nodeAt g.point)).header = some (q, rs) ∧
          rs.find? (fun x => targetName q x == targetName loop holder) = some r ∧
          l.refs g.act r = some e ∧ e.target.loop ≠ some q) := by
  obtain ⟨g, frame, e, found, target, value⟩ := a.local_header inside read
  refine ⟨e, target, value, ?_⟩
  have born := a.born L.begins.begins.running.1
  rcases Ledger.pending_source found value with old | ⟨w, q, rs, r, flow, _, details⟩
  · rcases a.path.header_origin born (List.prefix_refl _) old value with ⟨b, under, inherited⟩ | localSource
    · left
      rw [first] at inherited
      obtain ⟨w, flow, kept⟩ := (L.inheritedOnly h under).2 inherited
      simpa only [Ledger.atLaunch, flow] using kept
    · exact .inr localSource
  · exact .inr ⟨a.last, a.seen, a.ledger, a.path, g, w, q, rs, r, frame,
      (a.path.born_at born).under frame, flow, details⟩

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
    | none => simp [Ledger.now, old] at hit
    | some e => exact ⟨e, rfl, by simpa [Ledger.now, old] using hit⟩
  · cases hit

/-- The newly evaluated suffix starts immediately after the prefix
retained through the incoming holder. Its indices still refer to the
whole resolved place. -/
def EvaluatedOffset (L : Ledger) (f : Frame SourcePt) (st : Store)
    (r : String) (i z : Nat) : Prop :=
  let n := w.nodeAt f.point
  let step := w.reads.stepAt w.names n
  ∃ t q, step.forms.lookup r = some t ∧
    let base := (t.base?.bind (through? w.reads.f n.1)).map (w.leaves n (L.now w.reads f.act))
    w.reads.selection n.1 r t (base.bind (·.target.place)) = some q ∧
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
    match step.forms.lookup r with
    | none => x = r
    | some t => t.base?.bind (through? w.reads.f n.1) = some x

theorem binding_source
    (hit : (w.binds (w.nodeAt f.point) st f (L.now w.reads f.act) r).values[i]?.join = some z) :
    (∃ x, w.Retains (w.nodeAt f.point) (L.now w.reads f.act) r i z x ∧
      ∃ e, L.refs f.act x = some e ∧ e.values[i]?.join = some z) ∨
    w.EvaluatedOffset L f st r i z := by
  let n := w.nodeAt f.point
  cases forms : (w.reads.stepAt w.names (w.nodeAt f.point)).forms.lookup r with
  | none =>
    simp only [binds, forms] at hit
    exact .inl ⟨r, ⟨hit, by simp [forms]⟩, w.leaves_source hit⟩
  | some t =>
    simp only [binds, forms] at hit
    let base := (t.base?.bind (through? w.reads.f n.1)).map (w.leaves n (L.now w.reads f.act))
    let kept := (base.map (·.values)).getD []
    rcases Nat.lt_or_ge i kept.length with short | suffix
    · rw [List.getElem?_append_left short] at hit
      change kept[i]?.join = some z at hit
      cases through : t.base?.bind (through? w.reads.f n.1) with
      | none =>
        simp only [kept, base, through, Option.map_none, Option.getD_none, List.getElem?_nil] at hit
        cases hit
      | some src =>
        have saved : (w.leaves n (L.now w.reads f.act) src).values[i]?.join = some z := by
          simpa only [kept, base, through, Option.map_some, Option.getD_some] using hit
        refine .inl ⟨src, ⟨saved, ?_⟩, w.leaves_source saved⟩
        simp only [forms]
        exact through
    · rw [List.getElem?_append_right suffix, List.getElem?_map] at hit
      let selected := w.reads.selection n.1 r t (base.bind (·.target.place))
      change (((((selected.map (·.offsets.drop kept.length)).getD [])[i - kept.length]?).map
        (fun | .lit v => some v | .value root _ => countIn st f root | _ => none))).join = some z at hit
      cases found : selected with
      | none => simp [found] at hit
      | some q =>
        refine .inr ⟨t, q, forms, found, suffix, ?_⟩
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

end Kernel.RefFlow

namespace Kernel.OffsetsSeen

variable {c : Started SiteCode} {env : Env} {y : StrandId} {fn : String} {os : List SiteOffset}
    {start last : Machine SourcePt} {initial final : Ledger} {seen : List (Option Nat)}
    {r : String} {e : LastBound} {i z : Nat}

/-- A binding after a step is one from before it, of the same activation or
handed back by the one whose row the step executes, or it is what that row
leaves or binds. -/
private theorem step_reference {code : SiteCode} {flow : SourcePt → Option RefFlow} {m n : Machine SourcePt}
    {s : StepSource} {L : Ledger} {a : ActId} (saved : (L.stepIn code flow m s n).refs a r = some e) :
    (∃ b, (b = a ∨ ∃ f, rowFrame? m s = some f ∧ b = f.act) ∧ L.refs b r = some e) ∨
    ∃ f w, rowFrame? m s = some f ∧ flow f.point = some w ∧
      (w.leaves (w.nodeAt f.point) (L.now w.reads f.act) r = e ∨
        w.binds (w.nodeAt f.point) m.store f (L.now w.reads f.act) r = e) := by
  unfold Ledger.stepIn at saved
  by_cases live : n.ended = none
  case neg => rw [ite_eq_right live] at saved; exact .inl ⟨a, .inl rfl, saved⟩
  rw [ite_eq_left live] at saved
  cases row : rowFrame? m s with
  | none => rw [row] at saved; exact .inl ⟨a, .inl rfl, saved⟩
  | some f =>
    rw [row] at saved
    cases atFrame : flow f.point with
    | none =>
      simp only [atFrame] at saved
      split at saved
      · exact .inl ⟨a, .inl rfl, saved⟩
      · cases saved
    | some w =>
      simp only [atFrame] at saved
      split at saved
      · have result := Ledger.rowResult L code w f m.store
        generalize L.row code w f m.store = K at saved result
        cases result with
        | same => exact .inl ⟨a, .inl rfl, saved⟩
        | crossed =>
          dsimp only [Ledger.leave] at saved
          split at saved
          · exact .inr ⟨f, w, rfl, atFrame, .inl (Option.some.inj saved)⟩
          · exact .inl ⟨a, .inl rfl, saved⟩
        | delivered v =>
          dsimp only [Ledger.deliver] at saved
          split at saved
          · exact .inl ⟨f.act, .inr ⟨f, rfl, rfl⟩, saved⟩
          · exact .inl ⟨a, .inl rfl, saved⟩
        | bound =>
          dsimp only [Ledger.ordinary] at saved
          split at saved
          · exact .inr ⟨f, w, rfl, atFrame, .inr (Option.some.inj saved)⟩
          · exact .inl ⟨a, .inl rfl, saved⟩
      · split at saved
        · simp only [Ledger.leave, ite_true] at saved
          exact .inr ⟨f, w, rfl, atFrame, .inl (Option.some.inj saved)⟩
        · cases saved

/-- Each link records the full incoming and outgoing bindings, with the
activation each is of. A nested member the run takes in order starts with its
launcher's bindings and may hand its own back. A fresh suffix ends the
backwards walk at the row that evaluated it. -/
inductive ReferenceTrace (c : Started SiteCode) (env : Env) (y : StrandId) (fn : String)
    (os : List SiteOffset) (start : Machine SourcePt) (initial : Ledger) (i z : Nat) :
    Machine SourcePt → Ledger → ActId → String → LastBound → Prop where
  | saved {a : ActId} {r : String} {e : LastBound} : y <+: a.1 → initial.refs a r = some e →
      e.values[i]?.join = some z → ReferenceTrace c env y fn os start initial i z start initial a r e
  | passed {u v l} {a b : ActId} {r : String} {e : LastBound} :
      ReferenceTrace c env y fn os start initial i z u l b r e →
      (b = a ∨ ∃ f, rowFrame? u (.strand y) = some f ∧ b = f.act) →
      stepBy c env.solo u y = some v →
      (l.step c.code u (.strand y) v).refs a r = some e →
      ReferenceTrace c env y fn os start initial i z v (l.step c.code u (.strand y) v) a r e
  | left {old u v l f w} {a : ActId} {r : String} {e : LastBound} :
      stepBy c env.solo u y = some v →
      rowFrame? u (.strand y) = some f →
      flowOf c.code.base.params c.code.base.source f.point = some w →
      w.leaves (w.nodeAt f.point) (l.now w.reads f.act) r = e →
      (l.step c.code u (.strand y) v).refs a r = some e →
      l.refs f.act r = some old →
      ReferenceTrace c env y fn os start initial i z u l f.act r old →
      ReferenceTrace c env y fn os start initial i z v (l.step c.code u (.strand y) v) a r e
  | retained {x old u v prior l f w} {a : ActId} {r : String} {e : LastBound} :
      OffsetsSeen c env y fn os start initial u prior l →
      stepBy c env.solo u y = some v →
      rowFrame? u (.strand y) = some f →
      flowOf c.code.base.params c.code.base.source f.point = some w →
      w.binds (w.nodeAt f.point) u.store f (l.now w.reads f.act) r = e →
      (l.step c.code u (.strand y) v).refs a r = some e →
      w.Retains (w.nodeAt f.point) (l.now w.reads f.act) r i z x →
      l.refs f.act x = some old →
      ReferenceTrace c env y fn os start initial i z u l f.act x old →
      ReferenceTrace c env y fn os start initial i z v (l.step c.code u (.strand y) v) a r e
  | formed {u v prior l f w} {a : ActId} {r : String} {e : LastBound} :
      OffsetsSeen c env y fn os start initial u prior l →
      stepBy c env.solo u y = some v →
      rowFrame? u (.strand y) = some f → y <+: f.act.1 →
      flowOf c.code.base.params c.code.base.source f.point = some w →
      w.binds (w.nodeAt f.point) u.store f (l.now w.reads f.act) r = e →
      (l.step c.code u (.strand y) v).refs a r = some e →
      w.EvaluatedOffset l f u.store r i z →
      ReferenceTrace c env y fn os start initial i z v (l.step c.code u (.strand y) v) a r e

theorem reference_trace (path : OffsetsSeen c env y fn os start initial last seen final)
    (born : Born start y) {a : ActId} (under : y <+: a.1) (lookup : final.refs a r = some e)
    (value : e.values[i]?.join = some z) :
    ReferenceTrace c env y fn os start initial i z last final a r e := by
  induction path generalizing a r e with
  | start => exact .saved under lookup value
  | @step u v prior l cut step ih =>
    have here := cut.born_at born
    have stepped := lookup
    unfold Ledger.step at stepped
    rcases step_reference stepped with ⟨b, source, old⟩ | ⟨f, w, frame, flow, eq | eq⟩
    · exact .passed (ih (here.source under source) old value) source step lookup
    · rw [← eq] at value
      obtain ⟨old, found, hit⟩ := w.leaves_source value
      exact .left step frame flow eq lookup found (ih (here.under frame) found hit)
    · rw [← eq] at value
      rcases w.binding_source value with ⟨x, kept, old, found, hit⟩ | made
      · exact .retained cut step frame flow eq lookup kept found (ih (here.under frame) found hit)
      · exact .formed cut step frame (here.under frame) flow eq lookup made

#print axioms reference_trace

theorem ReferenceTrace.origin {a : ActId}
    (trace : ReferenceTrace c env y fn os start initial i z last final a r e) :
    (∃ (b : ActId) (x : String) (old : LastBound), y <+: b.1 ∧ initial.refs b x = some old ∧
      old.values[i]?.join = some z) ∨
    ∃ u prior l, OffsetsSeen c env y fn os start initial u prior l ∧
      ∃ f w x, rowFrame? u (.strand y) = some f ∧ y <+: f.act.1 ∧
        flowOf c.code.base.params c.code.base.source f.point = some w ∧
        w.EvaluatedOffset l f u.store x i z := by
  induction trace with
  | saved under old hit => exact .inl ⟨_, _, _, under, old, hit⟩
  | passed _ _ _ _ ih => exact ih
  | left _ _ _ _ _ _ _ ih => exact ih
  | retained _ _ _ _ _ _ _ _ _ ih => exact ih
  | formed cut _ frame under flow _ _ made =>
    exact .inr ⟨_, _, _, cut, _, _, _, frame, under, flow, made⟩

/-- Copying through another holder or activation may change the name but
cannot change the index of a retained number. Only a formation can add it. -/
theorem reference_origin (path : OffsetsSeen c env y fn os start initial last seen final)
    (born : Born start y) {a : ActId} (under : y <+: a.1) (lookup : final.refs a r = some e)
    (value : e.values[i]?.join = some z) :
    (∃ (b : ActId) (x : String) (old : LastBound), y <+: b.1 ∧ initial.refs b x = some old ∧
      old.values[i]?.join = some z) ∨
    ∃ u prior l, OffsetsSeen c env y fn os start initial u prior l ∧
      ∃ f w x, rowFrame? u (.strand y) = some f ∧ y <+: f.act.1 ∧
        flowOf c.code.base.params c.code.base.source f.point = some w ∧
        w.EvaluatedOffset l f u.store x i z :=
  (path.reference_trace born under lookup value).origin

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
        (h.handoff c.code (ms j) f a.first) u prior l ∧
        ∃ g w q rs r, rowFrame? u (.strand a.strand) = some g ∧ a.strand <+: g.act.1 ∧
          flowOf c.code.base.params c.code.base.source g.point = some w ∧
          (w.reads.stepAt w.names (w.nodeAt g.point)).header = some (q, rs) ∧
          rs.find? (fun x => targetName q x == targetName loop holder) = some r ∧
          l.refs g.act r = some e ∧ e.target.loop ≠ some q ∧
          OffsetsSeen.ReferenceTrace c env a.strand p.fn p.offsets a.first
            (h.handoff c.code (ms j) f a.first) pos v u l g.act r e) := by
  obtain ⟨e, target, value, source⟩ := a.header_source L first inside read
  refine ⟨e, target, value, ?_⟩
  rcases source with inherited |
    ⟨u, prior, l, cut, g, w, q, rs, r, frame, own, flow, head, found, binding, fresh⟩
  · exact .inl inherited
  refine .inr ⟨u, prior, l, cut, g, w, q, rs, r, frame, own, flow, head, found, binding, fresh, ?_⟩
  exact cut.reference_trace (a.born L.begins.begins.running.1) own binding value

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
      (h.handoff c.code (ms j) f a.first) u prior l ∧
      ∃ g w x, rowFrame? u (.strand a.strand) = some g ∧ a.strand <+: g.act.1 ∧
        flowOf c.code.base.params c.code.base.source g.point = some w ∧
        w.EvaluatedOffset l g u.store x pos v := by
  obtain ⟨e, target, value, source⟩ := a.header_trace L first inside read
  rcases source with inherited |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, trace⟩
  · exact .inl ⟨e, inherited, target, value⟩
  right
  rcases trace.origin with ⟨b, x, saved, under, old, hit⟩ | made
  · left
    rw [first] at old
    obtain ⟨w, _, kept⟩ := (L.inheritedOnly h under).1 old
    have eq : w.leaves (w.nodeAt f.point) (h.now w.reads f.act) x = saved := by
      simpa only [Ledger.leave, ite_true, Option.some.injEq] using kept
    rw [← eq] at hit
    exact ⟨x, w.leaves_source hit⟩
  · exact .inr made

#print axioms header_number

end Kernel.SoloOffset.Visit
