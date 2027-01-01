module

public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.OwnProofs.RowFormedStep
public import Whitefoot.DescribeProof.WaysKept.Heads
public import Whitefoot.OwnProofs.PassedFits

/-!
# What a call leaves where its caller's reference refers (#2136)

`CallWrites.Begun.fits` says that what a call passed keeps its type, from the
comparison EFF-5 makes of it. A caller's other references have no such
comparison: which of them are still valid after the call is told by the events
themselves [REF-2]. `kept_fits` is of a place in a root there before the call
that each event of the call passes (`CallWrites.Passes`): none writes above it,
and none takes its value for good. The writes of the call lie under the targets
of the references it passed (`Begun.holes`), whose values fit at its end, so the
place's value fits its type at the end as at the call.
-/

@[expose] public section


namespace Kernel
namespace WaysKept

open CallWrites StepHeads FrameStep
open WritesUnder (Under Spared Holes)
open RowKept (Protected)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

/-- A place at which one of the events writes. -/
def Wrote (events : List Event) (p : Place) : Prop := ∃ v, FrameStep.WrittenAt events p v

/-- No place the events write is strictly above one they pass. -/
theorem passed_spared {events : List Event} {q : Place} (passes : ∀ e ∈ events, CallWrites.Passes e q) :
    Spared (Wrote events) q := by
  intro p wrote x above lt over
  obtain ⟨_, e, he, a, kind, writes, rfl, _⟩ := wrote
  obtain ⟨eq, _⟩ := passes e he a kind writes (ov_covers_trans over above)
  have le := (ov_covers_iff.mp over).2.length_le
  rw [eq] at le
  exact Nat.not_lt.mpr le lt

/-- An event that ends no reference to a place passes it. -/
theorem passes_of_kept {e : Event} {q : Place} {b : Option (Root × List Place × RefSupport)}
    (plain : ∀ a, e.kind = .access a → a.deferred = [])
    (spared : ∀ ev, invEvOf (fun _ => none) e b = some ev → invalidates machineRel ev q = false) :
    CallWrites.Passes e q := by
  intro a kind writes over
  have shape : ∀ {x : Place}, invalidates machineRel (.write x) q = false → x.covers q = true → x = q := by
    intro x none_ above
    obtain ⟨root, pre⟩ := ov_covers_iff.mp above
    have le : ¬ x.path.length < q.path.length := fun lt => by
      simp [invalidates, machineRel, root, lt, List.isPrefixOf_iff_prefix.mpr pre] at none_
    have same := pre.eq_of_length_le (Nat.not_lt.mp le)
    cases x
    cases q
    simp only at root same
    rw [root, same]
  cases hk : a.kind with
  | read => simp [Access.writes, hk] at writes
  | write =>
    have is : invEvOf (fun _ => none) e b = some (.write a.place) := by simp [invEvOf, kind, hk]
    exact ⟨shape (spared _ is) over, fun no => by cases no⟩
  | consume =>
    cases mark : a.updateTarget with
    | true =>
      have is : invEvOf (fun _ => none) e b = some (.write a.place) := by
        rcases b with _ | ⟨r, ts, base⟩ <;> simp [invEvOf, kind, hk, mark]
      exact ⟨shape (spared _ is) over, fun _ => rfl⟩
    | false =>
      have is : invEvOf (fun _ => none) e b = some (.consume a.place) := by
        rcases b with _ | ⟨r, ts, base⟩ <;> simp [invEvOf, kind, hk, mark, plain a kind]
      have none_ : a.place.covers q = false := spared _ is
      rw [over] at none_
      cases none_

/-- No access of a realized run defers what it ends: only the record of a
supplied window operation does, and no row of the run is in a call of one. -/
theorem immediate {m₁ n : Machine P} {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent}
    {ctl : Control P} {s : StrandId} (reach : R.run.Reached n) (res : R.result n st f = .ok store evs ctl) {e : Event}
    (he : e ∈ stepEvents m₁ (n.afterRow s store evs)) : ∀ a, e.kind = .access a → a.deferred = [] := by
  have plain : e.kind.plain = true := by
    have mem : e ∈ (n.afterRow s store evs).trace.toList := List.mem_of_mem_drop he
    rw [RowKept.trace_after n (ExitHistory.recording reach) s store evs] at mem
    unfold Creation.appendEvents at mem
    rw [Array.toList_append, List.mem_append] at mem
    rcases mem with old | new
    · exact Machine.bare_event (SeqRun.ReachedOver.unrecorded reach) old
    · obtain ⟨k, inside, rfl⟩ := List.mem_map.mp new
      obtain ⟨ev, there, rfl⟩ := List.mem_map.mp inside
      exact execRow_plain _ res (fun _ no => by cases no) ev there
  intro a kind
  rw [kind] at plain
  exact List.isEmpty_iff.mp plain

/-- History alone suffices for occupancy, even for a place below a
passed argument whose type the caller's analysis no longer records.
The edits and their covering row places come from the same execution. -/
theorem kept_present {w : Ongoing R.run} {m₁ n : Machine P} {st : Strand P} {f : Frame P} {before store : Store}
    {args : List (String × Held)} {evs : List RowEvent} {out : List Owned}
    (h : CallWrites.Begun w m₁ before args)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m₁ n) (reach : R.run.Reached n)
    (run : R.run.Running n w.call.strand st f) (res : R.result n st f = .ok store evs (.ret out))
    (current : ∃ k le, (w.atNumber k le).At n ∧ f.act = (w.atNumber k le).call.act)
    {q : Place} (older : w.Old q.root)
    (present : m₁.store.holds q = true)
    (passes : ∀ e ∈ stepEvents m₁ (n.afterRow w.call.strand store evs), CallWrites.Passes e q) :
    store.holds q = true ∧
    Edits (Under (Wrote (stepEvents m₁ (n.afterRow w.call.strand store evs)))) q.root m₁.store store ∧
    ∀ p, Wrote (stepEvents m₁ (n.afterRow w.call.strand store evs)) p → p.root = q.root →
      ∃ c, w.chosen c ∧ c.covers p = true := by
  have stands := h.standing present
  have inv₁ := h.reached.2.2.1.inv
  have invₙ := reach.2.2.1.inv
  have way : StepHeads.Path m₁ n := StepHeads.reaches_path path.reaches inv₁
  have last : StepHeads.Path n (n.afterRow w.call.strand store evs) := (StepHeads.Path.refl n).row invₙ invₙ res w.call.strand
  have all := way.trans inv₁ last
  have parts := way.events last
  -- The events of the callee's last row, as the trace has them.
  have lastEvents : stepEvents n (n.afterRow w.call.strand store evs) =
      (evs.map RowEvent.toEvKind).map fun k => (⟨w.call.strand, k, n.originOf w.call.strand, false⟩ : Event) := by
    have grows := RowKept.trace_after n (ExitHistory.recording reach) w.call.strand store evs
    unfold Creation.appendEvents at grows
    exact StepCounts.stepEvents_append (by rw [grows]; simp)
  have rows : ∀ ev ∈ evs, ∀ e : Event, e.kind = ev.toEvKind → CallWrites.Passes e q := by
    intro ev mem e same a kind
    refine passes ⟨w.call.strand, ev.toEvKind, n.originOf w.call.strand, false⟩ ?_ a (same.symm.trans kind)
    rw [parts, lastEvents]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨ev, mem, rfl⟩, rfl⟩)
  obtain ⟨number, le, atEnd, lastAct⟩ := current
  have above := Realized.run_passesAbove.mpr path
  have history := allAgree_of_agreeing returnAgrees R.run n reach
  obtain ⟨_, _, _, new, grows, spares⟩ := h.under.steps_across h.reached.2.2.1 above reach fun _ => run.2.1
  have events : stepEvents m₁ n = new :=
    StepCounts.stepEvents_append (by rw [grows]; simp)
  obtain ⟨later, _, stay⟩ := h.under.moves_passing h.reached.2.2.1 above reach (fun _ => run.2.1) older stands
  have holds := (atEnd.last_passing reach history run res rfl lastAct older).2 q rfl rows
    (stay q rfl (fun e he => passes e (by rw [parts]; exact List.mem_append_left _ he)) (.inl present))
  -- The root changes by the writes of the events, each at a place the call may write.
  have edits := all.edits q.root fun act name eq => ⟨stands act name eq, by
    rw [Machine.afterRow_store, RowFormedStep.row_acts res]
    exact later act name eq⟩
  rw [Machine.afterRow_store] at edits
  have wrote : Edits (Under (Wrote (stepEvents m₁ (n.afterRow w.call.strand store evs)))) q.root m₁.store store :=
    edits.mono fun p v here => ⟨p, ⟨v, here⟩, ov_covers_refl p⟩
  have under : ∀ p, Wrote (stepEvents m₁ (n.afterRow w.call.strand store evs)) p → p.root = q.root →
      ∃ c, w.chosen c ∧ c.covers p = true := by
    rintro p ⟨_, e, he, a, kind, writes, rfl, _⟩ root
    have ne : a.kind ≠ .read := fun read => by simp [Access.writes, read] at writes
    rw [parts] at he
    rcases List.mem_append.mp he with before | last
    · rw [events] at before
      obtain ⟨_, _, _, spared⟩ := spares e before
      obtain ⟨c, hc, over, _⟩ := spared.changes a kind ne (by rw [root]; exact older)
      exact ⟨c, hc, over⟩
    · rw [lastEvents] at last
      obtain ⟨_, made, rfl⟩ := List.mem_map.mp last
      obtain ⟨ev, mem, rfl⟩ := List.mem_map.mp made
      obtain ⟨c, hc, over, _⟩ := (atEnd.row reach history run res mem
        (e := ⟨w.call.strand, ev.toEvKind, n.originOf w.call.strand, false⟩) rfl).changes a kind ne
        (by rw [root]; exact older)
      exact ⟨c, hc, over⟩
  exact ⟨holds, wrote, under⟩

/-- The frozen value that a reference a call was passed selects is at the
callee's end what it was at the call. -/
theorem _root_.Kernel.CallWrites.Begun.frozen_kept {w : Ongoing R.run} {m₁ n : Machine P} {st : Strand P} {f : Frame P}
    {before store : Store} {args : List (String × Held)} {rt : Root → Option Ty} {evs : List RowEvent} {ctl : Control P}
    (h : CallWrites.Begun w m₁ before args) (checked : Checked w before args rt)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m₁ n) (reach : R.run.Reached n)
    (run : R.run.Running n w.call.strand st f) (res : R.result n st f = .ok store evs ctl) {x : String} {t : Ty}
    {v : Held} {ts : List Place} (param : (x, t, BindMode.ref) ∈ w.body.params) (passed : (entryName x, v) ∈ args)
    (ht : v.targets = some ts) {q : Place} (hq : q ∈ ts) (frozen : q.root.isFrozen = true) :
    store.root? q.root = before.root? q.root := by
  rw [(h.ready.frozen (Realized.run_passesAbove.mpr path) reach run res passed ht (checked.selectors param passed)).1 q
    (List.mem_append_left _ (List.mem_append_left _ (by rw [ht]; exact hq))) frozen, h.stored]
  refine bindArgs_other _ _ _ _ fun y eq => ?_
  rw [eq] at frozen
  cases frozen

/-- **A place in a root there before a call, which each event of the call
passes, holds a value of its type when the callee's last row has run**, as it
did when the call was made. -/
theorem kept_fits {w : Ongoing R.run} {m₁ n : Machine P} {st : Strand P} {f : Frame P} {before store : Store}
    {args : List (String × Held)} {rt : Root → Option Ty} {evs : List RowEvent} {out : List Owned}
    (h : CallWrites.Begun w m₁ before args) (checked : Checked w before args rt)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m₁ n) (reach : R.run.Reached n)
    (run : R.run.Running n w.call.strand st f) (res : R.result n st f = .ok store evs (.ret out))
    (current : ∃ k le, (w.atNumber k le).At n ∧ f.act = (w.atNumber k le).call.act)
    (written : ∀ y T, (y, T, BindMode.ref) ∈ w.body.params → w.body.writesParam y = true → ∀ u,
      (entryName y, u) ∈ args → selFitsExcept R.tc store [] T u.sel? = true)
    {q : Place} (older : w.Old q.root) {T : Ty}
    (fit : holdsFitExcept R.tc before T q [] = true)
    (kind : typedAt R.tc before rt T q = true ∨ wordTyped R.tc before rt T q = true)
    {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (valid : refValid (n.afterRow w.call.strand store evs).trace r = true)
    (bound : lastBind (n.afterRow w.call.strand store evs).trace r = some (i, ts, base))
    (old : i < m₁.trace.size) (mem : q ∈ ts) :
    holdsFitExcept R.tc store T q [] = true := by
  have passes : ∀ e ∈ stepEvents m₁ (n.afterRow w.call.strand store evs), CallWrites.Passes e q :=
    fun e he => passes_of_kept (immediate reach res he) (spared_since valid bound old mem e he)
  by_cases constant : ∃ c, q.root = .constant c
  · obtain ⟨c, eq⟩ := constant
    exact FitEdit.fit_of_same (get?_of_root (by rw [eq]; exact h.consts reach res c)) fit
  have fixed : ∀ c, q.root ≠ .constant c := fun c eq => constant ⟨c, eq⟩
  obtain ⟨value, there⟩ := EntriesTyped.occupied fit
  have same := h.unmoved older
  have present : m₁.store.holds q = true := by
    unfold Store.holds
    rw [get?_of_root same, there]
    rfl
  obtain ⟨holds, wrote, under⟩ := kept_present h path reach run res current older present passes
  have whole := (Edits.same .refl same).trans wrote
  have holes := h.ready.holes checked written q.root
  have holes' : Holes R.tc rt (Wrote (stepEvents m₁ (n.afterRow w.call.strand store evs))) q.root
      (CallWrites.written m₁.store w.body w.call.act q.root) before store := by
    refine ⟨holes.root, fun p wrote root => ?_, fun a ha p wrote x above lt over => ?_, holes.typed⟩
    · obtain ⟨c, hc, over⟩ := under p wrote root
      obtain ⟨a, ha, above⟩ := holes.over c hc ((ov_covers_iff.mp over).1.symm.trans root)
      exact ⟨a, ha, ov_covers_trans above over⟩
    · have root : p.root = q.root :=
        (ov_covers_iff.mp (ov_covers_trans over above)).1.symm.trans (holes.root a ha)
      obtain ⟨c, hc, cover⟩ := under p wrote root
      exact holes.spared a ha c hc x above lt (ov_covers_trans cover over)
  have law : LawfulCells R.tc := CountRows.cells_lawful reach
  rcases kind with typed | word
  · exact WritesUnder.fits_after law fixed (Ongoing.old_unfrozen older) whole holes' rfl (passed_spared passes) typed fit holds
  · exact WritesUnder.word_after law fixed (Ongoing.old_unfrozen older) whole holes' rfl (passed_spared passes) word fit

/-- The machine binds both a parameter and the copy that the row reads.
Either name of a reference leads to that same pair of bindings. -/
theorem passed_reference {w : Ongoing R.run} {m₁ : Machine P} {before : Store}
    {args : List (String × Held)} {rt : Root → Option Ty}
    (h : CallWrites.Begun w m₁ before args) (checked : Checked w before args rt)
    {name : String} {v : Held} {ts : List Place} (given : (name, v) ∈ args) (ht : v.targets = some ts) :
    ∃ x t, (x, t, BindMode.ref) ∈ w.body.params ∧ (x, v) ∈ args ∧ (entryName x, v) ∈ args := by
  have named : name ∈ w.body.boundNames := by
    rw [← checked.bind.names]
    exact List.mem_map.mpr ⟨_, given, rfl⟩
  unfold Body.boundNames at named
  rcases List.mem_append.mp named with direct | copy
  · obtain ⟨⟨x, t, mode⟩, mem, rfl⟩ := List.mem_map.mp direct
    obtain rfl := h.ready.reference checked mem (h.root given) fun a eq => by rw [eq] at ht; cases ht
    obtain ⟨u, one, two, _⟩ := entry_pair checked.bind.names checked.bind.copies mem
    obtain rfl : v = u := Option.some.inj ((h.root given).symm.trans (h.root one))
    exact ⟨x, t, mem, one, two⟩
  · obtain ⟨⟨x, t, mode⟩, filtered, rfl⟩ := List.mem_map.mp copy
    obtain ⟨mem, isRef⟩ := List.mem_filter.mp filtered
    obtain rfl : mode = .ref := beq_iff_eq.mp isRef
    obtain ⟨u, one, two, _⟩ := entry_pair checked.bind.names checked.bind.copies mem
    obtain rfl : v = u := Option.some.inj ((h.root given).symm.trans (h.root two))
    exact ⟨x, t, mem, one, two⟩

/-- Below a passed target the path is nonempty, so an occupied place
holds an owned value. At the target itself the argument's type gives
this, even when the target is a whole root. -/
theorem occupied_under {w : Ongoing R.run} {m₁ n : Machine P} {st : Strand P} {f : Frame P} {before store : Store}
    {args : List (String × Held)} {rt : Root → Option Ty} {evs : List RowEvent} {out : List Owned}
    (h : CallWrites.Begun w m₁ before args) (checked : Checked w before args rt)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m₁ n) (reach : R.run.Reached n)
    (run : R.run.Running n w.call.strand st f) (res : R.result n st f = .ok store evs (.ret out))
    (current : ∃ k le, (w.atNumber k le).At n ∧ f.act = (w.atNumber k le).call.act)
    (written : ∀ y T, (y, T, BindMode.ref) ∈ w.body.params → w.body.writesParam y = true → ∀ u,
      (entryName y, u) ∈ args → selFitsExcept R.tc store [] T u.sel? = true)
    {name : String} {v : Held} {us : List Place}
    (given : (name, v) ∈ args) (ht : v.targets = some us) {p q : Place} (target : p ∈ us)
    (over : p.covers q = true) (present : before.holds q = true)
    {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (valid : refValid (n.afterRow w.call.strand store evs).trace r = true)
    (bound : lastBind (n.afterRow w.call.strand store evs).trace r = some (i, ts, base))
    (old : i < m₁.trace.size) (mem : q ∈ ts) :
    ∃ a, store.get? q = some (.owned a) := by
  obtain ⟨x, t, param, direct, copy⟩ := passed_reference h checked given ht
  obtain ⟨_, _, run₁, act₁⟩ := h.running
  rcases (h.under.passed_old h.first h.reached run₁ act₁ (h.root copy) ht).1 p target with frozen | older
  · have same := h.frozen_kept checked path reach run res param copy ht target frozen
    rw [← (ov_covers_iff.mp over).1] at same
    rw [get?_of_root (q := q) same]
    unfold Store.holds at present
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp present
    by_cases deep : q.path ≠ []
    · obtain ⟨a, rfl⟩ := ov_get_deep deep hu
      exact ⟨a, hu⟩
    obtain ⟨root, path⟩ := q
    obtain rfl : path = [] := Classical.byContradiction deep
    cases root with
    | frozen o =>
      have there : m₁.store.get? ⟨.frozen o, []⟩ = some u := by
        rw [← hu]
        refine get?_of_root (q := ⟨.frozen o, []⟩) ?_
        rw [h.stored]
        exact bindArgs_other _ _ _ _ fun _ eq => nomatch eq
      have none_ := StackOrder.object_owned h.reached (k := .frozen) there
      cases u with
      | owned a => exact ⟨a, hu⟩
      | ref | range => cases none_
    | _ => rw [← (ov_covers_iff.mp over).1] at frozen; cases frozen
  rw [← (ov_covers_iff.mp over).1] at older
  by_cases deep : q.path ≠ []
  · have first : m₁.store.holds q = true := by
      unfold Store.holds
      rw [get?_of_root (h.unmoved older)]
      exact present
    have filled := (kept_present h path reach run res current older first
      fun e he => passes_of_kept (immediate reach res he) (spared_since valid bound old mem e he)).1
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp filled
    obtain ⟨a, rfl⟩ := ov_get_deep deep hu
    exact ⟨a, hu⟩
  have empty := Classical.byContradiction deep
  obtain ⟨root, pre⟩ := ov_covers_iff.mp over
  have same : p = q := by
    have eq := pre.eq_of_length_le (by rw [empty]; exact Nat.zero_le _)
    cases p
    cases q
    simp only at root eq
    rw [root, eq]
  subst p
  have each : ∀ u, holdsFitExcept R.tc before u q [] = true →
      (typedAt R.tc before rt u q = true ∨ wordTyped R.tc before rt u q = true) →
      ∃ a, store.get? q = some (.owned a) := fun _ fit kind =>
    EntriesTyped.occupied (kept_fits h checked path reach run res current written older fit kind valid bound old mem)
  have value := (checked.values.reference x t param v direct).1
  cases v with
  | owned => cases ht
  | ref z ks =>
    obtain rfl : [z] = us := Option.some.inj ht
    obtain rfl := List.mem_singleton.mp target
    rcases value with part | word
    · exact each t part.fits (.inl part.typed)
    · exact each t word.fits (.inr word.word)
  | range b es ks =>
    obtain rfl : es = us := Option.some.inj ht
    obtain ⟨_, el, _, all⟩ := value
    exact each el (all q target).fits (.inl (all q target).typed)

end WaysKept
end Kernel
