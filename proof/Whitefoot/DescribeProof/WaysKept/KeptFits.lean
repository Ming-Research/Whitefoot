import Whitefoot.DescribeProof.WaysKept.Heads
import Whitefoot.OwnProofs.PassedFits
import Whitefoot.OwnProofs.TransferArguments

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

namespace Kernel
namespace WaysKept

open CallWrites StepHeads FrameStep
open WritesUnder (Under Spared Holes)
open RowKept (Protected)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

/-- A place at which one of the events writes. -/
def Wrote (events : List Event) (p : Place) : Prop := ∃ v, WrittenAt events p v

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
theorem passes_of_kept {e : Event} {q : Place}
    (spared : ∀ ev, invEvOf (fun _ => none) e = some ev → invalidates machineRel ev q = false) : CallWrites.Passes e q := by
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
  unfold invEvOf at spared
  rw [kind] at spared
  dsimp only at spared
  cases hk : a.kind with
  | read => simp [Access.writes, hk] at writes
  | write =>
    rw [hk] at spared
    exact ⟨shape (spared (.write a.place) rfl) over, fun no => by rw [hk] at no; cases no⟩
  | consume =>
    rw [hk] at spared
    cases mark : a.updateTarget with
    | true =>
      rw [mark] at spared
      exact ⟨shape (spared (.write a.place) rfl) over, fun _ => mark⟩
    | false =>
      rw [mark] at spared
      have none_ : a.place.covers q = false := spared (.consume a.place) rfl
      rw [over] at none_
      cases none_

/-- **A place in a root there before a call, which each event of the call
passes, holds a value of its type when the callee's last row has run**, as it
did when the call was made. -/
theorem kept_fits {w : Ongoing R} {m₁ n : Machine P} {st : Strand P} {f : Frame P} {before store : Store}
    {args : List (String × Held)} {rt : Root → Option Ty} {evs : List RowEvent} {out : List Owned}
    (h : Begun w m₁ before args) (checked : Checked w before args rt)
    (plain : ∀ node ∈ w.body.nodes, node.transfers = false)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m₁ n) (reach : R.Reached n)
    (run : RunningFrame R.code R.env n w.call.strand st f) (res : R.result n st f = .ok store evs (.ret out))
    (ours : f.act = w.call.act) {q : Place} (older : w.Old q.root) {T : Ty}
    (fit : holdsFitExcept R.tc before T q [] = true)
    (kind : typedAt R.tc before rt T q = true ∨ wordTyped R.tc before rt T q = true)
    {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (valid : refValid (n.afterRow w.call.strand store evs).trace r = true)
    (bound : lastBind (n.afterRow w.call.strand store evs).trace r = some (i, ts, base))
    (old : i < m₁.trace.size) (mem : q ∈ ts) :
    holdsFitExcept R.tc store T q [] = true := by
  have passes : ∀ e ∈ stepEvents m₁ (n.afterRow w.call.strand store evs), CallWrites.Passes e q :=
    fun e he => passes_of_kept (spared_since valid bound old mem e he)
  by_cases constant : ∃ c, q.root = .constant c
  · obtain ⟨c, eq⟩ := constant
    exact FitEdit.fit_of_same (get?_of_root (by rw [eq]; exact h.consts path res c)) fit
  have fixed : ∀ c, q.root ≠ .constant c := fun c eq => constant ⟨c, eq⟩
  obtain ⟨value, there⟩ := EntriesTyped.occupied fit
  have same := h.unmoved older
  have present : m₁.store.holds q = true := by
    unfold Store.holds
    rw [get?_of_root same, there]
    rfl
  have stands := h.standing present
  have inv₁ := inv_reaches h.reached.2.2.1 (inv_start R.code)
  have invₙ := inv_reaches reach.2.2.1 (inv_start R.code)
  have way : StepHeads.Path m₁ n := StepHeads.reaches_path (CallScope.reaches_of_above path) inv₁
  have last : StepHeads.Path n (n.afterRow w.call.strand store evs) := (StepHeads.Path.refl n).row invₙ invₙ res w.call.strand
  have all := way.trans inv₁ last
  have parts := way.events last
  -- The events of the callee's last row, as the trace has them.
  have rows : ∀ ev ∈ evs, ∀ e : Event, e.kind = ev.toEvKind → CallWrites.Passes e q := by
    intro ev mem e same a kind
    have grows := RowKept.trace_after n (ExitHistory.recording reach) w.call.strand store evs
    unfold Creation.appendEvents at grows
    have events : stepEvents n (n.afterRow w.call.strand store evs) =
        (evs.map RowEvent.toEvKind).map fun k => (⟨w.call.strand, k, n.originOf w.call.strand, false⟩ : Event) :=
      StepCounts.stepEvents_append (by rw [grows]; simp)
    refine passes ⟨w.call.strand, ev.toEvKind, n.originOf w.call.strand, false⟩ ?_ a (same.symm.trans kind)
    rw [parts, events]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨ev, mem, rfl⟩, rfl⟩)
  obtain ⟨atEnd, new, grows, spares⟩ := h.under.through h.reached path reach run res
  have events : stepEvents m₁ (n.afterRow w.call.strand store evs) = new :=
    StepCounts.stepEvents_append (by rw [grows]; simp)
  obtain ⟨later, _, stay⟩ := h.under.moves_passing h.reached.2.2.1 path reach (fun _ => run.2.1) older stands
  have holds := (atEnd.last_passing reach (allAgree_of_agreeing returnAgrees R n reach) run res ours older).2 q rfl rows
    (stay q rfl (fun e he => passes e (by rw [parts]; exact List.mem_append_left _ he)) (.inl present))
  -- The root changes by the writes of the events, each at a place the call may write.
  have edits := all.edits q.root fun act name eq => ⟨stands act name eq, by
    rw [Machine.afterRow_store, TransferArguments.row_acts res]
    exact later act name eq⟩
  rw [Machine.afterRow_store] at edits
  have wrote : Edits (Under (Wrote (stepEvents m₁ (n.afterRow w.call.strand store evs)))) q.root m₁.store store :=
    edits.mono fun p v here => ⟨p, ⟨v, here⟩, ov_covers_refl p⟩
  have whole := (Edits.same .refl same).trans wrote
  have under : ∀ p, Wrote (stepEvents m₁ (n.afterRow w.call.strand store evs)) p → p.root = q.root →
      ∃ c, w.chosen c ∧ c.covers p = true := by
    rintro p ⟨_, e, he, a, kind, writes, rfl, _⟩ root
    rw [events] at he
    obtain ⟨c, hc, over, _⟩ := (spares e he).changes a kind (fun read => by simp [Access.writes, read] at writes)
      (by rw [root]; exact older)
    exact ⟨c, hc, over⟩
  have holes := h.holes checked plain path reach run res ours q.root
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
  · exact WritesUnder.fits_after law fixed whole holes' rfl (passed_spared passes) typed fit holds
  · exact WritesUnder.word_after law fixed whole holes' rfl (passed_spared passes) word fit

end WaysKept
end Kernel
