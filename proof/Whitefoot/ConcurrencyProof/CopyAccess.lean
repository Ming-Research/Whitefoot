module

public import Whitefoot.ConcurrencyProof.JoinHistory
public import Whitefoot.ConcurrencyProof.StepEvents
public import Whitefoot.CallProof.CopyOrigins

/-! # Actors of copy accesses before and at reduction [WAIT-2] -/

@[expose] public section


namespace Kernel.JoinCopies

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n : Machine P}
  {b : MemberSite P} {z : StrandId} {k : MemberKey} {src : StepSource}

/-- Includes reads and pending actions. Even a descendant cannot act
after the member has completed. -/
theorem IntervalStep.actor (h : IntervalStep c env last b z k m n src)
    {e : Event} (mem : e ∈ stepEvents m n) {a : Access} (kind : e.kind = .access a)
    {i : Nat} (root : a.place.root = (copyPlace (z, 0) i).root) :
    Lineage.Active m z ∧ z <+: e.strand := by
  rcases h.protectedOrRunning with safe | ⟨active, under⟩
  · have off := (safe (z, 0) (Lineage.self z)).2 e mem a kind (copyName i)
    change a.place.root = .binding (z, 0) (copyName i) at root
    simp [Place.overlaps, Place.covers, Place.binding, root] at off
  rcases StepEvents.source h.step mem with ⟨strand, _⟩ | ⟨_, _, other⟩
  · rw [strand]
    exact ⟨active, under⟩
  · rw [kind] at other
    cases other

/-- The actor condition for classifying an indexed write at this turn. -/
theorem IntervalStep.actors (h : IntervalStep c env last b z k m n src) (x : CellPart) :
    ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      a.place.root = (x.copy (z, 0)).root → z <+: e.strand := by
  intro e mem a kind _ root
  exact (h.actor mem kind (i := x.index) root).2

open CallProof

/-- At the direct read, recover the same launch and the completed child
for either a scan of the family or a read of an individual part. -/
theorem directRead {program : Started SiteCode} {u v : Machine SourcePt}
    {st : Strand SourcePt} {ids : List StrandId} {cells : List Cell} {next : SourcePt}
    {act : ActId} {i : Nat} {l : Path}
    (reach : Reaches program env (Machine.start program) u) (live : u.ended = none)
    (steps : Lineage.Preserves program env u)
    (step : stepBy program env u st.id = some v) (look : u.strand? st.id = some st)
    (pending : st.pending = []) (mode : st.mode = .joining ids cells next)
    (child : act ∈ ids.map fun y => (y, 0))
    (read : JoinedCopy u.store (ids.map fun y => (y, 0)) cells i l) :
    ∃ site : MemberSite SourcePt, site.Occurs program env u ∧ site.starter.id = st.id ∧
      site.cells = cells ∧ ∃ y ∈ ids, act = (y, 0) ∧ (∃ key, site.Starts y key) ∧
      (∃ w, u.strand? y = some w ∧ w.completed = true) ∧
      ∃ cl, cells[i]? = some cl ∧
        u.standsFor ⟨(copyPlace act i).root, l⟩ = cl.places.above l ∧
        ((l = [] ∧ cl.elements.isSome = true ∧ cl.places.above l = cl.cell) ∨
          ∃ part ∈ joinedParts u.store (ids.map fun w => (w, 0)) 0 cells,
            part.index = i ∧ part.sub = l ∧ cl.places.above l = part.cell) := by
  obtain ⟨y, mem, eq, cl, listed, original⟩ := JoinedCopy.original reach look mode child read
  have ne : cells ≠ [] := by
    rintro rfl
    simp at listed
  have ready : waitingAtJoin u ids = none := by
    obtain ⟨_, _, raw⟩ := stepBy_next step
    cases wait : waitingAtJoin u ids with
    | none => rfl
    | some w =>
      simp only [stepStrand, live, look, pending, mode, wait] at raw
      split at raw <;> try contradiction
      split at raw <;> contradiction
  obtain ⟨site, occ, starter, same, _, _, _, kids⟩ :=
    history reach live steps (fun _ _ _ _ => True) (by intros; trivial)
      (by intros; trivial) look mode ne
  obtain ⟨key, starts, _⟩ := kids y mem
  have sound := (steps.state ⟨reach, .refl _⟩).get look
  exact ⟨site, occ, starter, same, y, mem, eq, ⟨key, starts⟩,
    (beforeJoin sound mode ready y mem).1, cl, listed, original⟩

end Kernel.JoinCopies
