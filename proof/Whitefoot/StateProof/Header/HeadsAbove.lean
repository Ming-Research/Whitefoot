module

public import Whitefoot.StateProof.Header.HeldLocations
public import Whitefoot.OwnProofs.RowKept
public import Whitefoot.StateProof.Header.WrittenPlaces

/-!
# Places named by what lies above them [REF-1, STATE-3]

Whether a location names a place depends on the values above the place: that
each has parts, and its tag or the rule of a map's table (`kindAt`). What is at the
place itself does not matter, so a run's locations name its elements still after one
of them was taken away. The run need not be valid then, nor held.

`HeadsAbove` states what a change of store keeps of one place. The first step
of a path in the version of a range parameter chooses an element of the
parameter's capture. No value of the store lies there, so nothing is asked of it.

`Under` compares two references to places of one root. A run was taken of one
storage, or is part of the parameter's own capture. So each value above one of
its elements lies above every other element too, and above each place below one.
What keeps the values above such a place keeps those above the whole run.
-/

@[expose] public section


namespace Kernel.StateProof

open HeaderPlaces NamedPlaces

variable {σ : StateSetting}

/-- A place has a value of the same kind in both stores. -/
def SameHead (s t : Store) (d : Place) : Prop := (ownedAt t d).bind Owned.kind? = (ownedAt s d).bind Owned.kind?

theorem SameHead.tag {s t : Store} {d : Place} (h : SameHead s t d) : tagAt t d = tagAt s d := by
  have read : ∀ x : Option Owned, (x.bind Owned.kind?).bind PartsKind.tag? = x.bind Owned.tag? := by
    intro x
    cases x with
    | none => rfl
    | some w => exact Owned.kind_tag w
  unfold SameHead at h
  unfold tagAt
  rw [← read, ← read, h]

/-- What a call keeps of a value above a reference's place. -/
theorem SameHead.of_call {s t : Store} {d : Place}
    (same : (ownedAt t d).map (fun w => (w.kind?, w.partCount)) =
      (ownedAt s d).map (fun w => (w.kind?, w.partCount))) : SameHead s t d := by
  unfold SameHead
  generalize ownedAt t d = x at same ⊢
  generalize ownedAt s d = y at same ⊢
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some => simp at same
  | some =>
    cases y with
    | none => simp at same
    | some => exact congrArg Prod.fst (Option.some.inj same)

/-- A write changes the kind only of what it covers. -/
theorem put_head {s t : Store} {p d : Place} {y : Option Held} (put : s.put p y = some t)
    (off : p.covers d ≠ true) : SameHead s t d := by
  have same := RowKept.Edit.head (.inr ⟨y, put⟩) off
  unfold SameHead ownedAt
  generalize s.get? d = x at same ⊢
  generalize t.get? d = z at same ⊢
  cases same with
  | same => rfl
  | agg => rfl
  | keyed numbers => exact congrArg (fun n => some (PartsKind.table n)) numbers

theorem present_of_there {s : Store} {g : Held} {ty : σ.Ty} (there : ReferentThere σ s ty g) :
    ∀ p ∈ heldPlaces g, (ownedAt s p).isSome = true := by
  obtain ⟨w, held, facts⟩ := there
  cases g with
  | owned _ => cases held
  | ref a _ =>
    intro p hp
    obtain rfl := List.mem_singleton.1 (show p ∈ [a] from hp)
    change ownedAt s p = some w at held
    rw [held]
    rfl
  | range b es ks =>
    intro p hp
    obtain ⟨_, _, _, _, values⟩ := facts
    obtain ⟨v, hv, _⟩ := values p hp
    rw [hv]
    rfl

namespace SavedInput

variable {projection : Option String} {base : Option Place} {parent : Option Held} {s t : Store}
  {p : Place} {q : Path} {g h : Held}

/-- Every value of the store above the place, below the root's own place, has
the same head in both stores. -/
def HeadsAbove (projection : Option String) (base : Option Place) (parent : Option Held) (s t : Store)
    (p : Place) : Prop :=
  ∀ q, LandsFrom projection base parent p q → ∀ r i tail_, q = r ++ i :: tail_ →
    ∀ d, LandsFrom projection base parent d r → SameHead s t d

theorem landed_heads (lands : LandsFrom projection base parent p q)
    (same : HeadsAbove projection base parent s t p) :
    KindsKept (storeView projection base parent s) (storeView projection base parent t) q := by
  intro r i tail_ eq
  have way := lands
  unfold kindAt
  cases projection with
  | none =>
    obtain ⟨a, rfl, _⟩ := lands
    have at_ : LandsFrom none (some a) parent ⟨a.root, a.path ++ r⟩ r := ⟨a, rfl, rfl⟩
    rw [landed_content at_ t, landed_content at_ s]
    exact same q way r i tail_ eq _ at_
  | some c =>
    obtain ⟨b, es, ks, j, e, rest, rfl, he, step, _⟩ := lands
    cases r with
    | nil => rfl
    | cons k r =>
      obtain ⟨eqk, _⟩ := List.cons.inj (step.symm.trans eq)
      subst eqk
      have at_ : LandsFrom (some c) base (some (.range b es ks)) ⟨e.root, e.path ++ r⟩ (j :: r) :=
        ⟨b, es, ks, j, e, r, rfl, he, rfl, rfl⟩
      rw [landed_content at_ t, landed_content at_ s]
      exact same q way (j :: r) i tail_ eq _ at_

/-- A place that holds a value shows that its root does. -/
theorem view_of_there (lands : LandsFrom projection base parent p q) (there : (ownedAt t p).isSome = true) :
    (storeView projection base parent t).isSome = true := by
  rw [← landed_content lands t] at there
  cases view : storeView projection base parent t with
  | none => rw [view] at there; cases there
  | some _ => rfl

variable {locs : List HeaderLoc} {root : String} {ty refTy : Option σ.Ty} {cs : List (Option Owned)}

/-- The names pass to a store that keeps the kinds above each place, whatever
is at the places themselves. -/
theorem NamesHeld.kept_above (n : NamesHeld σ locs root projection base parent ty refTy g cs)
    (old : storeView projection base parent s ∈ cs)
    (whole : ∀ p ∈ heldPlaces g, (storeView projection base parent t).isSome = true)
    (same : ∀ p ∈ heldPlaces g, HeadsAbove projection base parent s t p) :
    NamesHeld σ locs root projection base parent ty refTy g (storeView projection base parent t :: cs) :=
  n.add whole fun z hz _ lands r i tail_ eq _ each =>
    (landed_heads lands (same z hz) r i tail_ eq).trans (each _ old)

/-- The store after a call can replace the former store in the list of
contents, without inspecting the binding of any intermediate reference. -/
theorem NamesHeld.kept (n : NamesHeld σ locs root projection base parent ty refTy g cs)
    (old : storeView projection base parent s ∈ cs)
    (present : ∀ p ∈ heldPlaces g, (ownedAt t p).isSome = true)
    (same : ∀ p ∈ heldPlaces g, ∀ d : Place, d.covers p = true → d ≠ p → SameHead s t d) :
    NamesHeld σ locs root projection base parent ty refTy g (storeView projection base parent t :: cs) := by
  refine n.kept_above old (fun p hp => ?_) fun p hp q lands r i tail_ eq d at_ => ?_
  · obtain ⟨_, _, _, _, _, _, _, _, _, path, _⟩ := n p hp
    exact view_of_there (versionPath_lands path) (present p hp)
  · subst eq
    obtain ⟨over, strict⟩ := lands_below at_ lands
    exact same p hp d over fun e => List.cons_ne_nil _ _ (strict e)

/-! ## What lies above the elements of a run -/

/-- So what keeps the heads above one place of `g` keeps those above all of `h`. -/
theorem Under.heads (under : Under projection base parent h g) {c : Place} (mem : c ∈ heldPlaces g)
    (same : ∀ d : Place, d.covers c = true → d ≠ c → SameHead s t d) :
    ∀ z ∈ heldPlaces h, HeadsAbove projection base parent s t z := by
  intro z hz q lands r i tail_ eq d at_
  obtain ⟨over, ne⟩ := under z hz q lands r i tail_ eq d at_ c mem
  exact same d over ne

/-- A write that is not strictly above a place of `g` is not above one of `h`. -/
theorem Under.off (under : Under projection base parent h g) {c : Place} (mem : c ∈ heldPlaces g)
    (lands : LandsFrom projection base parent p q) (spared : p.covers c = true → p = c) :
    ∀ z ∈ heldPlaces h, ∀ u, LandsFrom projection base parent z u → q <+: u → q = u := by
  rintro z hz u way ⟨tail_, eq⟩
  cases tail_ with
  | nil => rw [← eq, List.append_nil]
  | cons i rest =>
    obtain ⟨over, ne⟩ := under z hz u way q i rest eq.symm p lands c mem
    exact absurd (spared over) ne

/-- A place is under what is above it. -/
theorem under_ref (p : Place) (ks : List Place) : Under projection base parent (.ref p ks) (.ref p ks) := by
  intro z hz q lands r i tail_ eq d at_ c hc
  obtain rfl := List.mem_singleton.1 (show z ∈ [p] from hz)
  obtain rfl := List.mem_singleton.1 (show c ∈ [z] from hc)
  subst eq
  obtain ⟨over, whole⟩ := lands_below at_ lands
  exact ⟨over, fun same => List.cons_ne_nil _ _ (whole same)⟩

/-- Every place at or below an element of the run is under what is above the run. -/
theorem Under.child {k : Held} (level : Under projection base parent h g)
    (below : ∀ c ∈ heldPlaces k, ∃ e ∈ heldPlaces g, e.covers c = true) : Under projection base parent h k := by
  intro z hz q lands r i tail_ eq d at_ c hc
  obtain ⟨e, he, over⟩ := below c hc
  obtain ⟨above, ne⟩ := level z hz q lands r i tail_ eq d at_ e he
  refine ⟨ov_covers_trans above over, ?_⟩
  rintro rfl
  exact ne (Kernel.covers_antisymm above over)

/-- A run of some of a run's elements. -/
theorem Under.part (level : Under projection base parent h h) (sub : ∀ c ∈ heldPlaces g, c ∈ heldPlaces h) :
    Under projection base parent g g :=
  fun z hz q lands r i tail_ eq d at_ c hc => level z (sub z hz) q lands r i tail_ eq d at_ c (sub c hc)

/-- The slots of one storage have the same values above them. -/
theorem under_slots {b : Place} {way : Path} (slots : ∀ e ∈ heldPlaces g, ∃ k, e = b.below (way ++ [k])) :
    Under projection base parent g g := by
  intro z hz q lands r i tail_ eq d at_ c hc
  obtain ⟨k, slot⟩ := slots z hz
  obtain ⟨k', rfl⟩ := slots c hc
  subst eq
  have same := (lands_unique (at_.append (i :: tail_)) lands).trans slot
  have rootEq : d.root = b.root := by
    have h := congrArg Place.root same
    exact h
  have pathEq : d.path ++ i :: tail_ = b.path ++ (way ++ [k]) := by
    have h := congrArg Place.path same
    exact h
  have len := congrArg List.length pathEq
  simp only [List.length_append, List.length_cons, List.length_nil] at len
  have pre : d.path <+: b.path ++ way := by
    refine List.prefix_of_prefix_length_le (l₃ := b.path ++ (way ++ [k])) ⟨i :: tail_, pathEq⟩
      ⟨[k], List.append_assoc _ _ _⟩ ?_
    rw [List.length_append]
    omega
  refine ⟨ov_covers_iff.2 ⟨rootEq.symm, ?_⟩, fun e => ?_⟩
  · refine pre.trans ⟨[k'], ?_⟩
    exact List.append_assoc _ _ _
  · have short := congrArg (fun x : Place => x.path.length) e
    simp only [Place.below, List.length_append, List.length_cons, List.length_nil] at short
    omega

/-- The elements of the parameter's own capture are the first steps of its
version. Nothing of the store lies above them there. -/
theorem under_capture {c : String} {b : RunBase} {es ks : List Place} (apart : placesApart es = true)
    (own : ∀ e ∈ heldPlaces g, e ∈ es) : Under (some c) base (some (.range b es ks)) g h := by
  intro z hz q lands r i tail_ eq d at_
  obtain ⟨b', es', ks', j, e, rest, same, he, rfl, rfl⟩ := lands
  obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj (Option.some.inj same)
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (own _ hz)
  obtain rfl := placesApart_index apart he hn (covers_append e rest) (ov_covers_refl _)
  have whole : e = ⟨e.root, e.path ++ rest⟩ := Option.some.inj (he.symm.trans hn)
  have len := congrArg (fun x : Place => x.path.length) whole
  simp only [List.length_append] at len
  obtain rfl := List.eq_nil_of_length_eq_zero (show rest.length = 0 by omega)
  cases r with
  | nil =>
    obtain ⟨_, _, _, _, _, _, _, _, no, _⟩ := at_
    cases no
  | cons k r =>
    have no := (List.cons.inj eq).2
    exact absurd no.symm (by simp)

end SavedInput
end Kernel.StateProof
