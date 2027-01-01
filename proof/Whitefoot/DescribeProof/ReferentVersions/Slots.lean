module

public import Whitefoot.DescribeProof.ReferentVersions.Entry
public import Whitefoot.StateProof.CallWrites.Fold
public import Whitefoot.StateProof.Header.Places

/-!
# Walking through a projected slot (#2199)

A projection can have the right count but a vacant slot. A write of a
value cannot create such a vacancy. At a header and after the writes of
a call, either the old slot or the incoming one supplies its presence.
No type judgment about an intermediate window is needed.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof

variable {σ : StateSetting} {h : Held} {o w y : Owned}

theorem filled_there {s : Store} {ty : σ.Ty} (there : ReferentThere σ s ty h) :
    FilledSlots h (captureContents s h) := by
  intro b es ks eq v value
  subst h
  obtain ⟨_, _, _, _, _, _, each⟩ := there
  change some (projectRange s es) = some v at value
  cases value
  refine ⟨rfl, fun i p slot => ?_⟩
  obtain ⟨_, held, _⟩ := each p (List.mem_of_getElem? slot)
  rw [projectRange_get, slot]
  change (ownedAt s p).isSome = true
  rw [held]
  rfl

private theorem present_of_map {α : Type} {f : Owned → α} {u v : Option Owned}
    (eq : u.map f = v.map f) (hv : v.isSome = true) : u.isSome = true := by
  simpa only [Option.isSome_map, hv] using congrArg Option.isSome eq

/-- Two values stored alike at their own nodes have one tag. -/
private theorem tag_of_shape {u v : Owned} (eq : u.shape = v.shape) (tag : v.tag? = some 0) : u.tag? = some 0 := by
  have tags : ∀ w : Owned, w.tag? = w.shape.map fun s => s.2.1 := fun w => by cases w <;> rfl
  rw [tags, eq, ← tags]
  exact tag

private theorem tag_of_header {u v : Owned} (eq : u.header = v.header) (tag : v.tag? = some 0) : u.tag? = some 0 := by
  have tags : ∀ w : Owned, w.tag? = w.header.map fun s => s.2 := fun w => by cases w <;> rfl
  rw [tags, eq, ← tags]
  exact tag

private theorem tag_at_top {α : Type} {f : Owned → α} {u v : Owned} (eq : (u.at? []).map f = (v.at? []).map f) :
    f u = f v := by
  have top : ∀ w : Owned, w.at? [] = some w := fun w => by cases w <;> rfl
  rw [top, top] at eq
  exact Option.some.inj eq

/-- Replacing a descendant of a slot keeps its presence even if the
descendant is vacant. Replacing the slot itself must install a value. -/
theorem FilledSlots.setPart {j : Nat} {rest : Path} {x : Option Owned}
    (old : FilledSlots h (some o)) (put : o.setAt (j :: rest) x = some w)
    (full : ∀ b es ks, h = .range b es ks → ∀ p, es[j]? = some p → rest = [] → x.isSome = true) :
    FilledSlots h (some w) := by
  intro b es ks cap v value
  cases value
  obtain ⟨tag, slots⟩ := old b es ks cap o rfl
  refine ⟨?_, fun i p atSlot => ?_⟩
  · have same := CallWrites.setAt_shape_above put List.nil_prefix (by simp)
    rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some] at same
    exact tag_of_shape (tag_at_top same) tag
  have was := slots i p atSlot
  by_cases eq : j = i
  · subst j
    cases rest with
    | nil =>
      rw [(setAt_reads [] i o w x put).1]
      exact full b es ks cap p atSlot rfl
    | cons k tail =>
      have same := CallWrites.setAt_shape_above put (List.prefix_append [i] (k :: tail)) (by simp)
      rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some] at same
      exact present_of_map same was
  · rw [(setAt_reads rest j o w x put).2 [i] (fun a => eq (List.cons_prefix_cons.mp a).1)
      (fun a => eq (List.cons_prefix_cons.mp a).1.symm)]
    exact was

theorem FilledSlots.written {old new : Option Held} {q : Path}
    (before : FilledSlots h (ownedOf old)) (below : q ≠ [])
    (write : Writes.Written q (some (.owned y)) old new) : FilledSlots h (ownedOf new) := by
  rcases write with ⟨whole, _⟩ | ⟨a, b, _, rfl, rfl, put⟩
  · exact absurd whole below
  cases q with
  | nil => exact absurd rfl below
  | cons j rest =>
    change FilledSlots h (some a) at before
    exact before.setPart put (fun _ _ _ _ _ _ _ => rfl)

/-- All entries of a call have now been applied. If no written path
covers the slot, its shape still records that it has a value. -/
theorem FilledSlots.called {Q : Path → Prop} {old input new : Option Held}
    (before : FilledSlots h (ownedOf old)) (returned : FilledSlots h (ownedOf input))
    (writes : CallWrites.Became Q Q input new old) : FilledSlots h (ownedOf new) := by
  rcases writes with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨a, p, m, rfl, post, rfl, mixed, due⟩
  · exact before
  · exact returned
  intro b es ks cap v value
  change some m = some v at value
  cases value
  refine ⟨?_, fun i q atSlot => ?_⟩
  · by_cases over : ∃ path, Q path ∧ path <+: []
    · obtain ⟨path, written, covers⟩ := over
      obtain ⟨outer, mem, above, takes⟩ := CallWrites.taken_at due written
      have same := mixed.under outer [] mem takes (above.trans covers)
      have same := tag_at_top (f := id) (congrArg (Option.map id) same)
      change m = p at same
      rw [same]
      exact (returned b es ks cap p post).1
    · have same := mixed.above [] fun path mem pre => over ⟨path, mem, pre⟩
      rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some] at same
      exact tag_of_shape (tag_at_top same) (before b es ks cap a rfl).1
  by_cases over : ∃ path, Q path ∧ path <+: [i]
  · obtain ⟨path, written, covers⟩ := over
    obtain ⟨outer, mem, above, takes⟩ := CallWrites.taken_at due written
    rw [mixed.under outer [i] mem takes (above.trans covers)]
    exact (returned b es ks cap p post).2 i q atSlot
  · have same := mixed.above [i] fun path mem pre => over ⟨path, mem, pre⟩
    rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some] at same
    exact present_of_map same ((before b es ks cap a rfl).2 i q atSlot)

theorem FilledSlots.take (old : FilledSlots h (some o)) (input : FilledSlots h (some y)) (q : Path) :
    FilledSlots h (some (takeFrom y o q)) := by
  rcases HeaderPlaces.takeFrom_cases y o q with eq | ⟨_, eq⟩ | ⟨j, rest, z, rfl, put, eq⟩
  · rw [eq]
    exact old
  · rw [eq]
    exact input
  · rw [eq]
    apply old.setPart put
    intro b es ks cap p atSlot empty
    subst rest
    exact (input b es ks cap y rfl).2 j p atSlot

theorem FilledSlots.room (old : FilledSlots h (some o)) (y : Owned) (q : Path) :
    FilledSlots h (some (roomFrom y o q)) := by
  intro b es ks cap v value
  cases value
  obtain ⟨tag, slots⟩ := old b es ks cap o rfl
  exact ⟨tag_of_header (tag_at_top (HeaderPlaces.room_header (h := y) (w := o) (q := q) [])) tag, fun i p atSlot =>
    present_of_map (HeaderPlaces.room_header (h := y) (w := o) (q := q) [i]) (slots i p atSlot)⟩

private theorem fold_slots {α : Type} {f : Owned → α → Owned} (xs : List α)
    (step : ∀ w, FilledSlots h (some w) → ∀ x, FilledSlots h (some (f w x)))
    (old : FilledSlots h (some o)) : FilledSlots h (some (xs.foldl f o)) := by
  induction xs generalizing o with
  | nil => exact old
  | cons x xs ih => exact ih (step o old x)

/-- A partial header may take parts of elements, whole elements or
the whole projection. Growing a nested window also preserves the slot. -/
theorem FilledSlots.overlay (old : FilledSlots h (some o)) (input : FilledSlots h (some y))
    (ty : σ.Ty) (pats : List ChangedPlace) :
    FilledSlots h (some (headerOverlay σ true o y ty pats)) := by
  unfold headerOverlay
  refine fold_slots pats ?_ old
  intro w full c
  unfold overlayPlace
  exact fold_slots _ (fun _ a q => a.take input q) (fold_slots _ (fun _ a q => a.room y q) full)

end Kernel.ReferentVersions
