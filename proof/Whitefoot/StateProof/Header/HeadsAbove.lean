module

public import Whitefoot.OwnProofs.RowKept
public import Whitefoot.StateProof.Header.WrittenPlaces

/-!
# Places named by what lies above them [REF-1, STATE-3]

Whether a location names a place depends on the values above the place: their
tags, and that each has the part the path goes through. What is at the place
itself does not matter, so a run's locations name its elements still after one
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

open HeaderPlaces NamedPlaces Kernel.StateProof.CallWrites

variable {σ : StateSetting}

/-- What a walk reads of a value above a place: its tag and its number of parts. -/
def headOf (w : Option Owned) : Option (Option Nat × Nat) :=
  w.map fun x => (x.tag?, x.partCount)

/-- A place has the same tag and number of parts in both stores. -/
def SameHead (s t : Store) (d : Place) : Prop := headOf (ownedAt t d) = headOf (ownedAt s d)

theorem headOf_tag {x y : Option Owned} (h : headOf x = headOf y) : x.bind Owned.tag? = y.bind Owned.tag? := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some _ => cases h
  | some _ =>
    cases y with
    | none => cases h
    | some _ => exact (Prod.mk.inj (Option.some.inj h)).1

/-- An aggregate stays one of the same tag and size where the head is the same. -/
theorem head_agg {x y : Option Owned} {hp : Bool} {t : Nat} {ps : Parts} (old : x = some (.agg hp t ps))
    (same : headOf y = headOf x) : ∃ k ys, y = some (.agg k t ys) ∧ ps.length = ys.length := by
  subst old
  cases y with
  | none => cases same
  | some v =>
    have h : (v.tag?, v.partCount) = (some t, ps.length) := Option.some.inj same
    obtain ⟨tag, count⟩ := Prod.mk.inj h
    obtain ⟨k, ys, rfl, len⟩ := header_agg (show SameHeader (.agg hp t ps) v from ⟨tag.symm, count.symm⟩)
    exact ⟨k, ys, rfl, len⟩

theorem SameHead.tag {s t : Store} {d : Place} (h : SameHead s t d) : tagAt t d = tagAt s d := headOf_tag h

/-- A write changes the head only of what it covers. -/
theorem put_head {s t : Store} {p d : Place} {y : Option Held} (put : s.put p y = some t)
    (off : p.covers d ≠ true) : SameHead s t d := by
  have same := RowKept.Edit.head (.inr ⟨y, put⟩) off
  unfold SameHead ownedAt
  generalize s.get? d = x at same ⊢
  generalize t.get? d = z at same ⊢
  cases same with
  | same => rfl
  | agg len => simp [headOf, Owned.tag?, Owned.partCount, len]
  | keyed => rfl

/-- Equal heads above a place are enough for its locations. -/
theorem NamedPlaces.Named.of_heads {l : HeaderLoc} {projected : Bool} {o y : Owned} {ty el : σ.Ty} {T : SPath}
    {q : Path} (n : Named σ l projected o ty T el q)
    (same : ∀ r i s, q = r ++ i :: s → headOf (y.at? r) = headOf (o.at? r)) :
    Named σ l projected y ty T el q := by
  have found : ∀ r i s, q = r ++ i :: s → ∃ hp t ps, y.at? r = some (.agg hp t ps) ∧ i < ps.length ∧
      (y.at? r).bind Owned.tag? = (o.at? r).bind Owned.tag? := by
    intro r i s eq
    obtain ⟨hp, t, ps, old, lt⟩ := n.stands r i s eq
    change o.at? r = some (.agg hp t ps) at old
    obtain ⟨k, ys, now, len⟩ := head_agg old (same r i s eq)
    exact ⟨k, t, ys, now, len ▸ lt, headOf_tag (same r i s eq)⟩
  have stands : Stands (some y) q := by
    intro r i s eq
    obtain ⟨hp, t, ps, at_, lt, _⟩ := found r i s eq
    exact ⟨hp, t, ps, at_, lt⟩
  have tags : TagsKept (some o) (some y) q := by
    intro r i s eq
    obtain ⟨_, _, _, _, _, tag⟩ := found r i s eq
    exact tag
  exact ⟨wild_kept _ tags stands n.along, stands⟩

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
    (same : HeadsAbove projection base parent s t p) {r tail_ : Path} {i : Nat} (eq : q = r ++ i :: tail_) :
    headOf ((storeView projection base parent t).bind (·.at? r)) =
      headOf ((storeView projection base parent s).bind (·.at? r)) := by
  have way := lands
  cases projection with
  | none =>
    obtain ⟨a, rfl, _⟩ := lands
    have at_ : LandsFrom none (some a) parent ⟨a.root, a.path ++ r⟩ r := ⟨a, rfl, rfl⟩
    rw [landed_content at_ t, landed_content at_ s]
    exact same q way r i tail_ eq _ at_
  | some c =>
    obtain ⟨b, es, ks, j, e, rest, rfl, he, step, _⟩ := lands
    cases r with
    | nil =>
      change some (some 0, (projectRange t es).partCount) = some (some 0, (projectRange s es).partCount)
      rw [projectRange_count, projectRange_count]
    | cons k r =>
      obtain ⟨eqk, _⟩ := List.cons.inj (step.symm.trans eq)
      subst eqk
      have at_ : LandsFrom (some c) base (some (.range b es ks)) ⟨e.root, e.path ++ r⟩ (j :: r) :=
        ⟨b, es, ks, j, e, r, rfl, he, rfl, rfl⟩
      rw [landed_content at_ t, landed_content at_ s]
      exact same q way (j :: r) i tail_ eq _ at_

variable {locs : List HeaderLoc} {root : String} {ty refTy : Option σ.Ty} {cs : List (Option Owned)}

/-- The names pass to a store that keeps the heads above each place, whatever
is at the places themselves. -/
theorem NamesHeld.kept_above (n : NamesHeld σ locs root projection base parent ty refTy g cs)
    (old : storeView projection base parent s ∈ cs) (whole : (storeView projection base parent t).isSome = true)
    (same : ∀ p ∈ heldPlaces g, HeadsAbove projection base parent s t p) :
    NamesHeld σ locs root projection base parent ty refTy g (storeView projection base parent t :: cs) := by
  obtain ⟨z, post⟩ := Option.isSome_iff_exists.1 whole
  intro p hp
  obtain ⟨d, hd, hr, mode, q, T, u, el, path, hty, type, agree, all⟩ := n p hp
  have lands : LandsFrom projection base parent p q := versionPath_lands path
  refine ⟨d, hd, hr, mode, q, T, u, el, path, hty, type,
    agree.cons old fun r i s' eq => headOf_tag (landed_heads lands (same p hp) eq), fun v hv => ?_⟩
  rcases List.mem_cons.1 hv with rfl | mem
  · obtain ⟨w, hw, named⟩ := all _ old
    refine ⟨z, post, named.of_heads fun r i s' eq => ?_⟩
    have heads := landed_heads lands (same p hp) eq
    rw [post, hw] at heads
    exact heads
  · exact all _ mem

/-- The names pass to a written version where the write is not above any of the
places. It may be at one of them and leave nothing there. -/
theorem NamesHeld.put_above {old new x : Option Held}
    (n : NamesHeld σ locs root projection base parent ty refTy g cs) (before : ownedOf old ∈ cs)
    (wrote : Writes.Written q x old new) (whole : (ownedOf new).isSome = true)
    (off : ∀ z ∈ heldPlaces g, ∀ u, LandsFrom projection base parent z u → q <+: u → q = u) :
    NamesHeld σ locs root projection base parent ty refTy g (ownedOf new :: cs) := by
  intro z hz
  obtain ⟨d, hd, hr, mode, r, T, u, el, path, hty, type, agree, all⟩ := n z hz
  have after : (∃ m, ownedOf new = some m ∧ Named σ d projection.isSome m u T el r) ∧
      TagsKept (ownedOf old) (ownedOf new) r := by
    have way : LandsFrom projection base parent z r := versionPath_lands path
    obtain ⟨w, value, named⟩ := all _ before
    rcases wrote with ⟨nil, _⟩ | ⟨a, b, _, rfl, rfl, set⟩
    · subst nil
      obtain rfl := off z hz r way List.nil_prefix
      obtain ⟨m, eq⟩ := Option.isSome_iff_exists.1 whole
      refine ⟨⟨m, eq, named.of_above ?_⟩, ?_⟩ <;>
        exact fun r i s none_ => absurd none_.symm (by simp)
    · cases value
      have shapes := put_shapes set (off z hz r way)
      exact ⟨⟨b, rfl, named.of_above shapes⟩, shapes.tags named.stands⟩
  refine ⟨d, hd, hr, mode, r, T, u, el, path, hty, type, agree.cons before after.2, fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with rfl | mem
  · exact after.1
  · exact all c mem

/-! ## What lies above the elements of a run -/

/-- Each value of the root above a place of `h` is strictly above every place of `g`. -/
def Under (projection : Option String) (base : Option Place) (parent : Option Held) (h g : Held) : Prop :=
  ∀ z ∈ heldPlaces h, ∀ q, LandsFrom projection base parent z q → ∀ r i tail_, q = r ++ i :: tail_ →
    ∀ d, LandsFrom projection base parent d r → ∀ c ∈ heldPlaces g, d.covers c = true ∧ d ≠ c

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
