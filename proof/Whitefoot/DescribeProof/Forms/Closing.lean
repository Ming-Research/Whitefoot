module

public import Whitefoot.DescribeProof.Forms.EdgeEnd
public import Whitefoot.DescribeProof.Forms.HeldSlots
public import Whitefoot.DescribeProof.Forms.Start

/-!
# What a row's trace gives the end of its edge (part L8, #2025)

`Closes` asks what holds of a row's trace and store besides the acts it took.
Three of these hold of every row that goes on by an edge: the trace records what
each binding of the row's store refers to (`row_logged`), so no reference there
goes to a binding nothing in the trace refers into (`away_unreferred`), and such
a row starts no call (`quiet_starts`). The consumptions a strand owes after the
row refer to nothing (`owed_unreferred`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof

/-- What a store holds at a place is owned, or the place is a whole root. -/
theorem reference_whole {t : Store} {p : Place} {h : Held} (there : t.get? p = some h)
    (refers : h.targets.isNone = false) : t.root? p.root = some h := by
  obtain ⟨root, path⟩ := p
  cases path with
  | nil => exact there
  | cons k path =>
    cases held : t.root? root with
    | none => simp [Store.get?, held] at there
    | some v =>
      cases v with
      | owned w =>
        simp [Store.get?, held] at there
        obtain ⟨_, _, rfl⟩ := there
        cases refers
      | ref _ _ => simp [Store.get?, held] at there
      | range _ _ _ => simp [Store.get?, held] at there

/-- The places a held reference selects are its targets. -/
theorem heldPlaces_targets {h : Held} {q : Place} (mem : q ∈ heldPlaces h) : ∃ ts, h.targets = some ts ∧ q ∈ ts := by
  cases h with
  | owned _ => cases mem
  | ref p _ => exact ⟨_, rfl, mem⟩
  | range _ es _ => exact ⟨_, rfl, mem⟩

section Row

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs out : SValuation → Prop}
  {strand : Strand SourcePt} {e : SymEdge (R.setting src)} {t : Store} {events : List RowEvent} {c : Control SourcePt}
  {made : List (Act (R.setting src))} {own extra roots aside : List String} {a : ArrivalAt (R.setting src)}

/-- The trace with a row's records gives, for each reference the row's store has
at a root, the record that put it there last. -/
theorem row_logged {w : Witness R} {permits : HostPermits} (h : RunsAt w permits src env entryStart received m)
    (ready : Ready m s f) (found : m.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c) :
    ExitHistory.Logged t (m.afterRow s t events).trace := by
  obtain ⟨running, strand', at_, _, owes, mode, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (found.symm.trans at_)
  exact ExitHistory.recordedAfter (R := (w.realized src env entryStart received).run) h.source
    (Realized.run_running.mpr ⟨h.reaches, running, found, owes, mode, callers, frames⟩) row

/-- Consumptions made after a row put no reference anywhere. -/
theorem owed_unreferred {x : Root} {owed : List RowEvent} (quiet : ∀ ev ∈ owed, ∃ b, ev = .access b none)
    (un : Unreferred (m.afterRow s t events).trace x) : Unreferred (rowTrace m s t events owed) x := by
  unfold rowTrace
  rw [afterRow_events] at un ⊢
  refine unreferred_append owed un fun q ts b mem => ?_
  obtain ⟨_, eq⟩ := quiet _ mem
  cases eq

/-- They let no reference into a root that no valid one goes into. -/
theorem owed_unselected {x : Root} (recording : m.record = true) {owed : List RowEvent}
    (quiet : ∀ ev ∈ owed, ∃ b, ev = .access b none) (un : Unselected (m.afterRow s t events).trace x) :
    Unselected (rowTrace m s t events owed) x := by
  unfold rowTrace
  rw [afterRow_more recording]
  refine un.append _ fun ev mem => ?_
  obtain ⟨old, there, rfl⟩ := List.mem_map.1 mem
  obtain ⟨b, rfl⟩ := quiet old there
  intro _ _ _ kind
  cases kind

/-- No reference in the store a row leaves selects a place of a root that
nothing in the trace refers into. -/
theorem away_unreferred {owed : List RowEvent} (logged : ExitHistory.Logged t (m.afterRow s t events).trace)
    {x : Root} (un : Unreferred (m.afterRow s t events).trace x) {p : Place} {held : Held}
    (there : (rowStore t owed).get? p = some held) : ∀ q ∈ heldPlaces held, q.root ≠ x := by
  intro q mem
  obtain ⟨ts, targets, sel⟩ := heldPlaces_targets mem
  have refers : held.targets.isNone = false := by rw [targets]; rfl
  obtain ⟨i, _, _, ev, at_, kind⟩ :=
    logged _ held ts (emptied_reference refers _ (reference_whole there refers)) targets
  exact un i ev at_ _ ts _ kind q (.inl sel)

/-- A row that ends otherwise starts no call. -/
theorem no_start (found : m.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (quiet : ∀ entry args dest next rel, c ≠ .start entry args dest next rel) (st : State (R.setting src)) :
    R.StartGives src m s f st out := by
  intro strand' store evs entry args dest next rel at_ ran
  obtain rfl := Option.some.inj (found.symm.trans at_)
  obtain ⟨_, _, eq⟩ := RowResult.ok.inj (row.symm.trans ran)
  exact absurd eq (quiet _ _ _ _ _)

/-- A row that goes on by an edge starts no call. -/
theorem quiet_starts (found : m.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    {q : SourcePt} (leads : Leads own roots q c) (st : State (R.setting src)) :
    R.StartGives src m s f st out := by
  intro strand' store evs entry args dest next rel at_ ran
  obtain rfl := Option.some.inj (found.symm.trans at_)
  obtain ⟨_, _, eq⟩ := RowResult.ok.inj (row.symm.trans ran)
  rcases leads with ⟨rfl | rfl, _⟩ | ⟨_, rfl⟩ <;> cases eq

end Row

end FormsProof

end Kernel
