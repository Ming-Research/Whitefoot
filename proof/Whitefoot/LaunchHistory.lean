import Whitefoot.LaunchViewsProof
import Whitefoot.ReferenceLedger
import Whitefoot.SafetyProof.SelectedPrefix

/-! # The ledger along one execution [REF-1]

Keep the source of every step. A cut uses the very same assignment on
machines, even if some other execution ends at the same machine. -/

namespace Kernel.Ledger

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {src : Nat → StepSource} {n : Nat}

/-- The record before turn i, using only the first i transitions. -/
def along (c : Started SiteCode) (ms : Nat → Machine SourcePt) (src : Nat → StepSource) : Nat → Ledger
  | 0 => {}
  | i + 1 => (along c ms src i).step c.code.base.params c.code.base.source (ms i) (src i) (ms (i + 1))

/-- An assignment only constrains machines visited through the chosen turn. -/
structure OnPrefix (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (src : Nat → StepSource)
    (n : Nat) (history : Machine SourcePt → Ledger) : Prop where
  start : ms 0 = Machine.start c
  taken : ∀ i < n, stepAt c env (ms i) (src i) = some (ms (i + 1))
  recorded : ∀ i ≤ n, history (ms i) = along c ms src i

/-- Index the supplied valuations and the step ledger together. The same
assignments work at every earlier turn of this sequence. -/
theorem onPrefixWithValues (start : ms 0 = Machine.start c)
    (taken : ∀ i < n, stepAt c env (ms i) (src i) = some (ms (i + 1)))
    (values : Nat → Frame SourcePt → Valuation) :
    ∃ history, ∃ val : Machine SourcePt → Frame SourcePt → Valuation,
      OnPrefix c env ms src n history ∧ ∀ j ≤ n, val (ms j) = values j := by
  have run : RunTo c env ms n := ⟨start, fun i lt => ⟨src i, taken i lt⟩⟩
  obtain ⟨both, eq⟩ := ArrivalValues.oneRun run (fun i => (along c ms src i, values i))
  exact ⟨fun m => (both m).1, fun m => (both m).2,
    ⟨start, taken, fun i le => congrArg Prod.fst (eq i le)⟩, fun i le => congrArg Prod.snd (eq i le)⟩

theorem onPrefix (start : ms 0 = Machine.start c)
    (taken : ∀ i < n, stepAt c env (ms i) (src i) = some (ms (i + 1))) :
    ∃ history, OnPrefix c env ms src n history := by
  have run : RunTo c env ms n := ⟨start, fun i lt => ⟨src i, taken i lt⟩⟩
  obtain ⟨h, eq⟩ := ArrivalValues.oneRun run (along c ms src)
  exact ⟨h, start, taken, eq⟩

variable {history : Machine SourcePt → Ledger}

theorem OnPrefix.cut (h : OnPrefix c env ms src n history) {q : Nat} (le : q ≤ n) :
    OnPrefix c env ms src q history :=
  ⟨h.start, fun i lt => h.taken i (Nat.lt_of_lt_of_le lt le), fun i hi => h.recorded i (Nat.le_trans hi le)⟩

theorem OnPrefix.followed (h : OnPrefix c env ms src n history) :
    Followed c env (ms n) (history (ms n)) := by
  induction n with
  | zero => rw [h.recorded 0 (Nat.le_refl _), h.start, along]; exact .start
  | succ i ih =>
    have prev := ih (h.cut (Nat.le_succ i))
    rw [h.recorded i (Nat.le_succ i)] at prev
    rw [h.recorded _ (Nat.le_refl _), along]
    exact .step prev (h.taken i (Nat.lt_succ_self _))

theorem OnPrefix.extend (h : OnPrefix c env ms src n history)
    (next : stepAt c env (ms n) (src n) = some (ms (n + 1))) :
    ∃ later, OnPrefix c env ms src (n + 1) later ∧ ∀ i ≤ n, later (ms i) = history (ms i) := by
  have steps : ∀ i < n + 1, stepAt c env (ms i) (src i) = some (ms (i + 1)) := by
    intro i lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | rfl
    · exact h.taken i before
    · exact next
  obtain ⟨later, ext⟩ := onPrefix h.start steps
  exact ⟨later, ext, fun i hi => ((ext.cut (Nat.le_succ n)).recorded i hi).trans (h.recorded i hi).symm⟩

/-- The selected source runs the launching frame. In an ordered outer
group its activation can have a different origin from this strand.
Every fresh child receives both functions from the same pre-binding
record. In particular, this preserves inherited offsets at all keys. -/
theorem OnPrefix.handoff (h : OnPrefix c env ms src (n + 1) history)
    (child : ActId) (fresh : child ∉ (ms n).store.acts)
    (born : firstAmong ((ms (n + 1)).members.drop (ms n).members.length) child = true) :
    ∃ (st : Strand SourcePt) (f : Frame SourcePt) members cells next,
      src n = .strand st.id ∧ AtSite c (ms n) st f members cells next ∧
      rowFrame? (ms n) (src n) = some f ∧
      ∀ w, flowOf c.code.base.params c.code.base.source f.point = some w →
        let L := (history (ms n)).atLaunch c.code.base.params c.code.base.source f
        (history (ms (n + 1))).refs child = L.refs f.act ∧
        (history (ms (n + 1))).headers child = L.headers f.act := by
  rcases LaunchViews.stepAt_launches (h.taken n (Nat.lt_succ_self _)) with
    ⟨_, _, same⟩ | ⟨st, f, members, cells, next, source, site, _⟩
  · simp [same, firstAmong] at born
  have row : rowFrame? (ms n) (src n) = some f := by
    obtain ⟨rest, frames⟩ := site.2.2.2.1
    rw [source]
    simp only [rowFrame?, site.1, Option.bind_some, site.2.1, site.2.2.1, frames, List.head?_cons]
  refine ⟨st, f, members, cells, next, source, site, row, ?_⟩
  intro w flow
  rw [h.recorded _ (Nat.le_refl _), along, ← h.recorded n (Nat.le_succ n)]
  constructor <;> funext key <;> simp only [step, stepIn, row, atLaunch, flow, fresh, born, ↓reduceIte]

#print axioms OnPrefix.handoff

/-- A repeated header with no new binding keeps the old entry. A fresh
entry records the incoming binding, before the row executes. -/
private theorem leaveHeader {L : Ledger} {w : RefFlow} {f : Frame SourcePt} {a : ActId}
    {key : String} {e : LastBound} (saved : (L.leave w f).headers a key = some e) :
    L.headers a key = some e ∨
      w.arrives (w.nodeAt f.point) (L.now w.reads f.act) key = some e := by
  dsimp only [leave] at saved
  split at saved
  · cases h : w.arrives (w.nodeAt f.point) (L.now w.reads f.act) key with
    | none => rw [h] at saved; exact .inl saved
    | some x => rw [h] at saved; exact .inr saved
  · exact .inl saved

/-- On a member's first step the previous activation can be the launcher's. -/
private theorem stepHeader {L : Ledger} {m next : Machine SourcePt} {s : StepSource}
    {flow : SourcePt → Option RefFlow} {a : ActId} {key : String} {e : LastBound}
    (saved : (L.stepIn flow m s next).headers a key = some e) :
    (∃ b, L.headers b key = some e) ∨
    ∃ f w, rowFrame? m s = some f ∧ flow f.point = some w ∧
      w.arrives (w.nodeAt f.point) (L.now w.reads f.act) key = some e := by
  unfold stepIn at saved
  cases row : rowFrame? m s with
  | none => rw [row] at saved; exact .inl ⟨a, saved⟩
  | some f =>
    rw [row] at saved
    cases atFrame : flow f.point with
    | none =>
      simp only [atFrame] at saved
      split at saved
      · exact .inl ⟨a, saved⟩
      · contradiction
    | some w =>
      simp only [atFrame] at saved
      have inherited : ∃ b, (L.leave w f).headers b key = some e := by
        split at saved
        · exact ⟨a, saved⟩
        · split at saved
          · exact ⟨f.act, saved⟩
          · contradiction
      obtain ⟨b, fromLeft⟩ := inherited
      rcases leaveHeader fromLeft with old | fresh
      · exact .inl ⟨b, old⟩
      · exact .inr ⟨f, w, rfl, atFrame, fresh⟩

private theorem OnPrefix.savedBefore (h : OnPrefix c env ms src n history)
    {a : ActId} {key : String} {e : LastBound} (saved : (history (ms n)).headers a key = some e) :
    ∃ i < n, ∃ f w, rowFrame? (ms i) (src i) = some f ∧
      flowOf c.code.base.params c.code.base.source f.point = some w ∧
      w.arrives (w.nodeAt f.point) ((history (ms i)).now w.reads f.act) key = some e := by
  induction n generalizing a with
  | zero =>
    rw [h.recorded 0 (Nat.le_refl _), along] at saved
    cases saved
  | succ i ih =>
    rw [h.recorded _ (Nat.le_refl _), along, ← h.recorded i (Nat.le_succ i)] at saved
    unfold step at saved
    rcases stepHeader saved with ⟨b, old⟩ | fresh
    · obtain ⟨j, lt, source⟩ := ih (h.cut (Nat.le_succ i)) old
      exact ⟨j, Nat.lt_succ_of_lt lt, source⟩
    · exact ⟨i, Nat.lt_succ_self _, fresh⟩

/-- Locate the incoming holder on this execution, allowing the launch
itself to pass the header without requiring the next step. -/
theorem OnPrefix.headerOrigin (h : OnPrefix c env ms src n history)
    (f : Frame SourcePt) (key : String) (e : LastBound)
    (entry : ((history (ms n)).atLaunch c.code.base.params c.code.base.source f).headers f.act key = some e) :
    ∃ i ≤ n, ∃ g w loop rs r,
      ((i < n ∧ rowFrame? (ms i) (src i) = some g) ∨ (i = n ∧ g = f)) ∧
      flowOf c.code.base.params c.code.base.source g.point = some w ∧
      (w.reads.stepAt w.names (w.nodeAt g.point)).header = some (loop, rs) ∧
      (rs.find? fun x => targetName loop x == key) = some r ∧
      e.target.loop ≠ some loop ∧ (history (ms i)).now w.reads g.act r = e := by
  have origin : ∃ i ≤ n, ∃ g w,
      ((i < n ∧ rowFrame? (ms i) (src i) = some g) ∨ (i = n ∧ g = f)) ∧
      flowOf c.code.base.params c.code.base.source g.point = some w ∧
      w.arrives (w.nodeAt g.point) ((history (ms i)).now w.reads g.act) key = some e := by
    unfold atLaunch at entry
    split at entry
    · rename_i w flow
      rcases leaveHeader entry with old | fresh
      · obtain ⟨i, lt, g, v, row, found, arrives⟩ := h.savedBefore old
        exact ⟨i, Nat.le_of_lt lt, g, v, .inl ⟨lt, row⟩, found, arrives⟩
      · exact ⟨n, Nat.le_refl _, f, w, .inr ⟨rfl, rfl⟩, flow, fresh⟩
    · obtain ⟨i, lt, g, v, row, found, arrives⟩ := h.savedBefore entry
      exact ⟨i, Nat.le_of_lt lt, g, v, .inl ⟨lt, row⟩, found, arrives⟩
  obtain ⟨i, le, g, w, row, flow, arrives⟩ := origin
  unfold RefFlow.arrives at arrives
  obtain ⟨⟨loop, rs⟩, header, found⟩ := Option.bind_eq_some_iff.mp arrives
  obtain ⟨r, holder, bound⟩ := Option.bind_eq_some_iff.mp found
  split at bound
  · contradiction
  · rename_i fresh
    have eq := Option.some.inj bound
    exact ⟨i, le, g, w, loop, rs, r, row, flow, header, holder, eq ▸ fresh, eq⟩

/-- A binding either leaves the whole path unchanged or evaluates the
offsets of a newly resolved path in the source store of this row. -/
private theorem boundWhole {w : RefFlow} {f : Frame SourcePt} {st : Store}
    {old : String → LastBound} {r : String} {q : TargetPlace}
    (bound : (w.binds (w.nodeAt f.point) st f old r).whole = some q) :
    (old r).whole = some q ∨
      ∃ t, (w.reads.stepAt w.names (w.nodeAt f.point)).forms = some (r, some t) ∧
        ∃ ns : List Nat, q.offsets = ns.map SiteOffset.lit := by
  dsimp only [RefFlow.binds] at bound
  cases forms : (w.reads.stepAt w.names (w.nodeAt f.point)).forms with
  | none => rw [forms] at bound; exact .inl bound
  | some pair =>
    obtain ⟨x, t⟩ := pair
    by_cases same : x = r
    · subst x
      cases t with
      | none => simp [forms] at bound
      | some tree =>
        simp only [forms, ite_true] at bound
        obtain ⟨resolved, _, counted⟩ := Option.bind_eq_some_iff.mp bound
        unfold TargetPlace.counted at counted
        obtain ⟨ns, _, eq⟩ := Option.map_eq_some_iff.mp counted
        subst q
        exact .inr ⟨tree, rfl, ns, rfl⟩
    · simp only [forms, ite_eq_right same] at bound
      exact .inl bound

/-- A read falls back to the parameter only when the activation has no
record for this name. -/
private theorem nowWhole {L : Ledger} {d : FnReads} {a : ActId} {r : String} {q : TargetPlace}
    (path : (L.now d a r).whole = some q) :
    q = { place := ⟨.refParam r, []⟩ } ∨ ∃ e, L.refs a r = some e ∧ e.whole = some q := by
  unfold now at path
  cases ref : L.refs a r with
  | none =>
    rw [ref] at path
    change (d.atEntry r).place = some q at path
    dsimp only [FnReads.atEntry] at path
    split at path
    · exact .inl (Option.some.inj path).symm
    · contradiction
  | some e =>
    rw [ref] at path
    exact .inr ⟨e, rfl, path⟩

/-- Restrict a successful whole-path lookup to the preceding turn.
New members receive the launcher's incoming path, before any rebinding. -/
private theorem stepWhole (dflt : FnReads) {L : Ledger} {m next : Machine SourcePt} {s : StepSource}
    {flow : SourcePt → Option RefFlow} {a : ActId} {r : String} {e : LastBound} {q : TargetPlace}
    (ref : (L.stepIn flow m s next).refs a r = some e) (path : e.whole = some q) :
    (∃ d b, (L.now d b r).whole = some q) ∨
    ∃ f w t, rowFrame? m s = some f ∧ flow f.point = some w ∧
      (w.reads.stepAt w.names (w.nodeAt f.point)).forms = some (r, some t) ∧
      (w.binds (w.nodeAt f.point) m.store f (L.now w.reads f.act) r).whole = some q ∧
      ∃ ns : List Nat, q.offsets = ns.map SiteOffset.lit := by
  unfold stepIn at ref
  cases row : rowFrame? m s with
  | none =>
    rw [row] at ref
    change L.refs a r = some e at ref
    exact .inl ⟨dflt, a, by rw [now, ref]; exact path⟩
  | some f =>
    rw [row] at ref
    cases atFrame : flow f.point with
    | none =>
      simp only [atFrame] at ref
      split at ref
      · exact .inl ⟨dflt, a, by rw [now, ref]; exact path⟩
      · contradiction
    | some w =>
      simp only [atFrame] at ref
      split at ref
      · split at ref
        · have bound := (congrArg LastBound.whole (Option.some.inj ref)).trans path
          rcases boundWhole bound with old | ⟨tree, forms, nums⟩
          · exact .inl ⟨w.reads, f.act, old⟩
          · exact .inr ⟨f, w, tree, rfl, atFrame, forms, bound, nums⟩
        · exact .inl ⟨w.reads, a, by rw [now, ref]; exact path⟩
      · split at ref
        · simp only [leave, ite_true] at ref
          exact .inl ⟨w.reads, f.act, (congrArg LastBound.whole (Option.some.inj ref)).trans path⟩
        · contradiction

/-- Follow the whole path back through the selected steps to the defining
row or entry parameter. A shortened loop description affects neither the
path nor its literal numbers. -/
theorem OnPrefix.wholeOrigin (h : OnPrefix c env ms src n history)
    {d : FnReads} {a : ActId} {r : String} {q : TargetPlace}
    (path : ((history (ms n)).now d a r).whole = some q) :
    (∃ ns : List Nat, q.offsets = ns.map SiteOffset.lit) ∧
    (q = { place := ⟨.refParam r, []⟩ } ∨
      ∃ i < n, ∃ g w t,
        rowFrame? (ms i) (src i) = some g ∧
        flowOf c.code.base.params c.code.base.source g.point = some w ∧
        (w.reads.stepAt w.names (w.nodeAt g.point)).forms = some (r, some t) ∧
        (w.binds (w.nodeAt g.point) (ms i).store g ((history (ms i)).now w.reads g.act) r).whole =
          some q) := by
  induction n generalizing d a with
  | zero =>
    rcases nowWhole path with param | ⟨e, ref, _⟩
    · exact ⟨⟨[], by subst q; rfl⟩, .inl param⟩
    · rw [h.recorded 0 (Nat.le_refl _), along] at ref
      cases ref
  | succ i ih =>
    rcases nowWhole path with param | ⟨e, ref, whole⟩
    · exact ⟨⟨[], by subst q; rfl⟩, .inl param⟩
    rw [h.recorded _ (Nat.le_refl _), along, ← h.recorded i (Nat.le_succ i)] at ref
    unfold step at ref
    rcases stepWhole d ref whole with ⟨d', b, earlier⟩ | ⟨f, w, t, row, flow, forms, bound, nums⟩
    · obtain ⟨nums, origin⟩ := ih (h.cut (Nat.le_succ i)) earlier
      refine ⟨nums, ?_⟩
      rcases origin with param | ⟨j, lt, source⟩
      · exact .inl param
      · exact .inr ⟨j, Nat.lt_succ_of_lt lt, source⟩
    · exact ⟨nums, .inr ⟨i, Nat.lt_succ_self _, f, w, t, row, flow, forms, bound⟩⟩

end Kernel.Ledger
