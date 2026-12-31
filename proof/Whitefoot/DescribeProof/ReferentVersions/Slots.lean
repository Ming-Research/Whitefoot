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
  intro b es ks eq i p slot v value
  subst h
  obtain ⟨_, _, _, _, _, _, each⟩ := there
  obtain ⟨_, held, _⟩ := each p (List.mem_of_getElem? slot)
  change some (projectRange s es) = some v at value
  cases value
  rw [projectRange_get, slot]
  change (ownedAt s p).isSome = true
  rw [held]
  rfl

private theorem present_of_map {α : Type} {f : Owned → α} {u v : Option Owned}
    (eq : u.map f = v.map f) (hv : v.isSome = true) : u.isSome = true := by
  simpa only [Option.isSome_map, hv] using congrArg Option.isSome eq

/-- Replacing a descendant of a slot keeps its presence even if the
descendant is vacant. Replacing the slot itself must install a value. -/
theorem FilledSlots.setPart {j : Nat} {rest : Path} {x : Option Owned}
    (old : FilledSlots h (some o)) (put : o.setAt (j :: rest) x = some w)
    (full : ∀ b es ks, h = .range b es ks → ∀ p, es[j]? = some p → rest = [] → x.isSome = true) :
    FilledSlots h (some w) := by
  intro b es ks cap i p atSlot v value
  cases value
  have was := old b es ks cap i p atSlot o rfl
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
  intro b es ks cap i q atSlot v value
  change some m = some v at value
  cases value
  by_cases over : ∃ path, Q path ∧ path <+: [i]
  · obtain ⟨path, written, covers⟩ := over
    obtain ⟨outer, mem, above, takes⟩ := CallWrites.taken_at due written
    rw [mixed.under outer [i] mem takes (above.trans covers)]
    exact returned b es ks cap i q atSlot p post
  · have same := mixed.above [i] fun path mem pre => over ⟨path, mem, pre⟩
    rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some] at same
    exact present_of_map same (before b es ks cap i q atSlot a rfl)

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
    exact input b es ks cap j p atSlot y rfl

theorem FilledSlots.room (old : FilledSlots h (some o)) (y : Owned) (q : Path) :
    FilledSlots h (some (roomFrom y o q)) := by
  intro b es ks cap i p atSlot v value
  cases value
  exact present_of_map (HeaderPlaces.room_header (h := y) (w := o) (q := q) [i]) (old b es ks cap i p atSlot o rfl)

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
