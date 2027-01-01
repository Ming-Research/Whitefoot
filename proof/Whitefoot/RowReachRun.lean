module

public import Whitefoot.RowReach
public import Whitefoot.OwnProofs.CallReplay
public import Whitefoot.OwnProofs.TypedHandles
public import Whitefoot.StateProof.Beside

/-!
# What a row records when its places are of a set

`RowReach` speaks of a row whatever values it reads. Here the row is executed:
its accesses, the references it binds and its control are of `T`, and each
handle its control uses was read at a place of `T` that holds it in the store
before the row (`RowReach.run`). The values the row really meets have to name
places of `T`, which is asked only of the places it really reads.

A row of a member is a source's row with its names moved to the activations
they belong to, so it has the places that the source's row has at those names
(`RowReach.member`).
-/

@[expose] public section


namespace Kernel.RowReaches

variable {P : Type} {T : Place → Prop} {Got : ObjId → Prop}

/-- A handle that a place holds after a consumption was there before it. -/
theorem handle_before {s u : Store} {d q : Place} {o : ObjId} (put : s.put d none = some u)
    (get : u.get? q = some (.owned (.handle o))) : s.get? q = some (.owned (.handle o)) := by
  have off : d.covers q = false := CallReplay.uncovered put get
  cases above : q.covers d with
  | false =>
    rw [StateProof.get?_put_apart put (by simp [Place.overlaps, off, above])] at get
    exact get
  | true =>
    exfalso
    obtain ⟨root, rest, path⟩ := ov_covers_iff.mp above
    obtain ⟨r, tail⟩ := q
    obtain ⟨r', whole⟩ := d
    dsimp only at root path
    subst root
    subst path
    cases rest with
    | nil =>
      rw [List.append_nil, ov_covers_refl] at off
      cases off
    | cons i rest =>
      cases tail with
      | nil =>
        obtain ⟨_, _, _, _, _, set, rfl⟩ := StateProof.put_part (i := i) (rest := rest) put
        simp only [Store.get?, Store.root?_setRoot_self, Option.some.injEq, Held.owned.injEq] at get
        subst get
        exact HandleTypes.setAt_handle set
      | cons j js =>
        obtain ⟨x, v, v', _, _, set, rfl⟩ := StateProof.put_part (i := j) (rest := js ++ i :: rest) put
        obtain ⟨_, y', _, here, below⟩ := StateProof.setAt_above (j :: js) i rest v v' x set
        simp only [Store.get?, Store.root?_setRoot_self, here, Option.map_some, Option.some.injEq,
          Held.owned.injEq] at get
        subst get
        exact HandleTypes.setAt_handle below

/-- Each event of a row is at places of `T`, and is no claim. -/
def EventReach (T : Place → Prop) : RowEvent → Prop
  | .access a _ => T a.place ∧ a.claim = false
  | .refBind r ts b => T ⟨r, []⟩ ∧ ∀ p, p ∈ ts ∨ p ∈ b.places → T p

/-- A place the row reads or consumes. -/
def Took (evs : List RowEvent) (p : Place) : Prop :=
  ∃ a ∈ RowEvent.accesses evs, a.place = p ∧ a.kind ≠ .write

theorem accesses_mem {evs : List RowEvent} {a : Access} {v : Option Held} (h : .access a v ∈ evs) :
    a ∈ RowEvent.accesses evs := by
  unfold RowEvent.accesses
  exact List.mem_filterMap.mpr ⟨_, h, rfl⟩

private theorem ofWrite_reach {a : Access} {p : Place} {v : Held} (claim : a.claim = false) (at_ : T a.place)
    (place : a.place = p) (value : Within T v) : ∀ e ∈ RowEvent.ofWrite a p v, EventReach T e := by
  intro e he
  subst place
  unfold RowEvent.ofWrite at he
  split at he
  · rename_i ts path targets
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨at_, claim⟩
    · obtain rfl := List.mem_singleton.mp he
      refine ⟨?_, fun p hp => value p ?_⟩
      · rw [← path]
        exact at_
      · unfold Held.places
        rw [targets]
        exact List.mem_append.mpr hp
  · obtain rfl := List.mem_singleton.mp he
    exact ⟨at_, claim⟩

/-- A reference read at a place is what the place's whole root holds. -/
private theorem read_root {s : Store} {p : Place} {h : Held} (get : s.get? p = some h) (ne : h.places ≠ []) :
    p.path = [] ∧ s.root? p.root = some h := by
  unfold Store.get? at get
  split at get
  · rename_i path
    exact ⟨path, get⟩
  · obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp get
    exact absurd (FrameReach.owned_places v) ne
  · cases get

/-- A row of `T` that is defined records accesses and references of `T`, ends
in a control of `T`, and adds to the store no reference that leaves `T`. Of the
store `start` before the row, each whole binding the row reads has to hold a
value of `T`; and where a place it reads holds a handle there, that handle is of
`Got`. -/
theorem RowReach.run {r : StrandReach} (straight : r.redirect = []) {start : Store} {final : List RowEvent}
    (values : ∀ p h, T p → p.path = [] → Took final p → start.root? p.root = some h → Within T h)
    (handles : ∀ p o, T p → ReadIn (RowEvent.accesses final) p →
      start.get? p = some (.owned (.handle o)) → Got o)
    {fresh : Bool} {row : Row P} (reach : RowReach T Got fresh row) :
    ∀ {s t : Store} {acc : List RowEvent} {ctl : Control P}, FrameReach.Quiet (Within T) start s →
      (fresh = true → ∀ p o, s.get? p = some (.owned (.handle o)) → start.get? p = some (.owned (.handle o))) →
      execRow r row s acc = .ok t final ctl →
      ControlReach T Got ctl ∧ FrameReach.Quiet (Within T) start t ∧ (∀ e ∈ acc, e ∈ final) ∧
        ∀ e ∈ final, e ∈ acc ∨ EventReach T e := by
  have same : ∀ p : Place, p.redirectBy r.redirect = p := fun p => by rw [straight]; rfl
  have met : ∀ {s : Store} {p : Place} {h : Held}, FrameReach.Quiet (Within T) start s → T p → Took final p →
      s.get? p = some h → Within T h := by
    intro s p h quiet at_ took get
    by_cases ne : h.places = []
    · intro q hq
      rw [ne] at hq
      cases hq
    · obtain ⟨path, root⟩ := read_root get ne
      rcases quiet.refs _ _ root ne with old | new
      · exact values p h at_ path took old
      · exact new
  have grown : ∀ {row : Row P} {s t : Store} {acc : List RowEvent} {ctl : Control P},
      execRow r row s acc = .ok t final ctl → ∀ e ∈ acc, e ∈ final := by
    intro row s t acc ctl ran e he
    obtain ⟨more, eq⟩ := own_execRow_extends r row s acc t final ctl ran
    rw [eq]
    exact List.mem_append_left _ he
  have added : ∀ {acc es : List RowEvent}, (∀ e ∈ es, EventReach T e) →
      (∀ e ∈ final, e ∈ acc ++ es ∨ EventReach T e) → ∀ e ∈ final, e ∈ acc ∨ EventReach T e := by
    intro acc es new all e he
    rcases all e he with mem | fine
    · exact (List.mem_append.mp mem).imp id (new e)
    · exact .inr fine
  have one : ∀ {a : Access} {v : Option Held}, T a.place → a.claim = false →
      ∀ e ∈ [RowEvent.access a v], EventReach T e := by
    intro a v at_ claim e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨at_, claim⟩
  induction reach with
  | @read fresh p k at_ _ ih =>
    intro s t acc ctl quiet kept ran
    simp only [execRow, same] at ran
    split at ran
    · rename_i h _ get
      have mem := accesses_mem (grown ran _ (List.mem_append_right _ List.mem_cons_self))
      have within := met quiet at_ ⟨_, mem, rfl, fun no => by cases no⟩ get
      obtain ⟨c, q, _, es⟩ := ih h within
        (fun now o eq => handles p o at_ mem (kept now p o (by rw [get, eq]))) quiet kept ran
      refine ⟨c, q, fun e he => grown ran e (List.mem_append_left _ he), added ?_ es⟩
      exact one at_ rfl
    · cases ran
  | @consume fresh mark p k at_ _ ih =>
    intro s t acc ctl quiet kept ran
    simp only [execRow, same] at ran
    split at ran
    · rename_i h u _ get put
      have mem := accesses_mem (grown ran _ (List.mem_append_right _ List.mem_cons_self))
      have within := met quiet at_ ⟨_, mem, rfl, fun no => by cases no⟩ get
      have quiet' : FrameReach.Quiet (Within T) start u :=
        quiet.trans (.put put fun _ e => by cases e)
      obtain ⟨c, q, more, es⟩ := ih h within quiet'
        (fun now p o found => kept now p o (handle_before put found)) ran
      refine ⟨c, q, fun e he => more e (List.mem_append_left _ he), added ?_ es⟩
      exact one at_ rfl
    · cases ran
  | @write fresh p v n at_ value _ ih =>
    intro s t acc ctl quiet kept ran
    simp only [execRow, same] at ran
    split at ran
    · rename_i u _ put
      have quiet' : FrameReach.Quiet (Within T) start u :=
        quiet.trans (.put put fun _ e _ => by cases e; exact value)
      obtain ⟨c, q, more, es⟩ := ih quiet' (fun no => by cases no) ran
      refine ⟨c, q, fun e he => more e (List.mem_append_left _ he), added ?_ es⟩
      exact ofWrite_reach rfl at_ rfl value
    · cases ran
  | outside why =>
    intro s t acc ctl _ _ ran
    cases ran
  | finish control =>
    intro s t acc ctl quiet _ ran
    simp only [execRow, RowResult.ok.injEq] at ran
    obtain ⟨rfl, rfl, rfl⟩ := ran
    exact ⟨control, quiet, fun _ he => he, fun _ he => .inl he⟩

/-- A test of `T` reads at places of `T` alone. -/
theorem TestReach.run {start : Store} {final : List Access} {holding : List ObjId}
    (values : ∀ p h, T p → p.path = [] → ReadIn final p → start.root? p.root = some h → Within T h) {t : Test}
    (reach : TestReach T t) : ∀ {acc : List Access} {yes : Bool},
      evalTest holding t start acc = .ok (yes, final) → (∀ a ∈ acc, a ∈ final) ∧
        ∀ a ∈ final, a ∈ acc ∨ T a.place := by
  have grown : ∀ {t : Test} {acc : List Access} {yes : Bool}, evalTest holding t start acc = .ok (yes, final) →
      ∀ a ∈ acc, a ∈ final := by
    intro t
    induction t with
    | read p k ih =>
      intro acc yes ran a ha
      simp only [evalTest] at ran
      split at ran
      · cases ran
      · exact ih _ ran a (List.mem_append_left _ ha)
      · cases ran
    | result b =>
      intro acc yes ran a ha
      simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at ran
      rw [← ran.2]
      exact ha
    | outside why =>
      intro acc yes ran
      cases ran
  induction reach with
  | @read p k at_ _ ih =>
    intro acc yes ran
    refine ⟨grown ran, ?_⟩
    simp only [evalTest] at ran
    split at ran
    · cases ran
    · rename_i h _ get _
      have mem : ReadIn final p := grown ran _ (List.mem_append_right _ List.mem_cons_self)
      have within : Within T h := by
        by_cases ne : h.places = []
        · intro q hq
          rw [ne] at hq
          cases hq
        · obtain ⟨path, root⟩ := read_root get ne
          exact values p h at_ path mem root
      intro a ha
      rcases (ih h within ran).2 a ha with old | new
      · rcases List.mem_append.mp old with old | one
        · exact .inl old
        · obtain rfl := List.mem_singleton.mp one
          exact .inr at_
      · exact .inr new
    · cases ran
  | result b =>
    intro acc yes ran
    refine ⟨grown ran, fun a ha => .inl ?_⟩
    simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at ran
    rw [ran.2]
    exact ha
  | outside why =>
    intro acc yes ran
    cases ran

/-! ## The rows of a member -/

section Member

variable (w : MemberAt) (own : ActId)

theorem held_within {S : Place → Prop} (moves : ∀ p, T p → S (w.place own p)) {h : Held} (within : Within T h) :
    Within S (w.held own h) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := MemberAt.held_places w own hp
  exact moves q (within q hq)

/-- A guard's test moved into a member. -/
theorem TestReach.member {S : Place → Prop} (moves : ∀ p, T p → S (w.place own p))
    (values : ∀ h : Held, Within S h → Within T h) {t : Test} (h : TestReach T t) : TestReach S (w.test own t) := by
  induction h with
  | read at_ _ ih => exact .read (moves _ at_) fun h hh => ih h (values h hh)
  | result b => exact .result b
  | outside why => exact .outside why

/-- A member's row is at places of `S` where the source's row it runs is at
places of `T` and moving a name takes `T` into `S`. What the member reads is
already moved, so values of `S` have to be ones of `T`. -/
theorem RowReach.member {S : Place → Prop} (moves : ∀ p, T p → S (w.place own p))
    (values : ∀ h : Held, Within S h → Within T h) {fresh : Bool} {row : Row SourcePt} (h : RowReach T Got fresh row) :
    RowReach S Got fresh (w.row own row) := by
  induction h with
  | read at_ _ ih => exact .read (moves _ at_) fun h hh got => ih h (values h hh) got
  | consume at_ _ ih => exact .consume (moves _ at_) fun h hh => ih h (values h hh)
  | write at_ value _ ih => exact .write (moves _ at_) (held_within w own moves value) ih
  | outside why => exact .outside why
  | @finish fresh c control =>
    have places : ∀ p ∈ (w.control own c).places, S p := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := MemberAt.places_moved w own c p hp
      exact moves q (control.places q hq)
    have passes : ∀ v ∈ (w.control own c).passes, Within S v := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := MemberAt.passes_moved w own c v hv
      exact held_within w own moves (control.passes u hu)
    have words := control.words
    have picks := control.picks
    have tests := control.tests
    cases c
    case tail => exact .outside _
    case atomicBegin o h next =>
      refine .finish ⟨places, passes, ?_, picks, fun vs => (tests vs).member w own moves values⟩
      show h.words.map (w.place own) = []
      rw [show h.words = [] from words]
      rfl
    all_goals exact .finish ⟨places, passes, rfl, picks, tests⟩

end Member

#print axioms RowReach.run
#print axioms TestReach.run
#print axioms RowReach.member

end Kernel.RowReaches
