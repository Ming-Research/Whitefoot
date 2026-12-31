module

public import Std.Data.String.ToNat
public import Whitefoot.Concurrency
public import Whitefoot.OwnProofs.Overlap

/-! # A member's redirects preserve path order [WAIT-2] -/

@[expose] public section


namespace Kernel.JoinProtection

variable {p : Place}

theorem reserved (z : StrandId) (i : Nat) : (copyPlace (z, 0) i).outsideCopies = false := by
  have h : (copyName i).startsWith copyPrefix = true := by
    rw [copyName, String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  simp [copyPlace, Place.binding, Place.outsideCopies, h]

theorem differentRoots {q : Place} (plain : p.outsideCopies = true)
    (copy : q.outsideCopies = false) : p.root ≠ q.root := by
  intro e
  unfold Place.outsideCopies at plain copy
  rw [e, copy] at plain
  contradiction

structure Redirects (r : List (CellPlaces × Place)) : Prop where
  copies : ∀ x ∈ r, x.2.outsideCopies = false ∧ x.2.path = []
  unique : ∀ x ∈ r, ∀ t ∈ r, x.2.root = t.2.root → x.1 = t.1

/-- The copy roots name the member that owns their activation. This
property persists when an inner member extends the redirect list. -/
def CopyRoots (s : StrandId) (r : List (CellPlaces × Place)) : Prop :=
  ∀ x ∈ r, ∃ z i, z <+: s ∧ x.2 = copyPlace (z, 0) i

def layer (z : StrandId) (cells : List Cell) : List (CellPlaces × Place) :=
  ((List.range cells.length).zip cells).map fun (i, cl) => (cl.places, copyPlace (z, 0) i)

theorem inLayer {z : StrandId} {cells : List Cell} {x : CellPlaces × Place} :
    x ∈ layer z cells ↔ ∃ i : Nat, ∃ hi : i < cells.length,
      x = (cells[i].places, copyPlace (z, 0) i) := by
  unfold layer
  constructor
  · intro h
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp h
    have bound : i < cells.length := by simpa using hi
    exact ⟨i, bound, by simpa using eq.symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp⟩

theorem layerMaps {z : StrandId} {cells : List Cell} {cl : Cell} (h : cl ∈ cells) :
    ∃ dest, (cl.places, dest) ∈ layer z cells := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨_, inLayer.mpr ⟨i, hi, rfl⟩⟩

theorem copyRootEq {x z : StrandId} {i j : Nat}
    (h : (copyPlace (x, 0) i).root = (copyPlace (z, 0) j).root) : x = z ∧ i = j := by
  obtain ⟨acts, names⟩ := Root.binding.inj h
  exact ⟨(Prod.mk.inj acts).1, Nat.repr_inj.mp ((String.append_right_inj copyPrefix).mp names)⟩

theorem notAbove {s z : StrandId} {r : List (CellPlaces × Place)}
    (roots : CopyRoots s r) (new : ¬ z <+: s) {x : CellPlaces × Place} (hx : x ∈ r) (i : Nat) :
    x.2.root ≠ (copyPlace (z, 0) i).root := by
  obtain ⟨w, j, pre, hw⟩ := roots _ hx
  rw [hw]
  intro eq
  exact new ((copyRootEq eq).1 ▸ pre)

theorem extendCopies {s z : StrandId} {r : List (CellPlaces × Place)}
    (ok : Redirects r) (roots : CopyRoots s r) (below : s <+: z) (new : ¬ z <+: s)
    (cells : List Cell) : Redirects (layer z cells ++ r) ∧ CopyRoots z (layer z cells ++ r) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with head | tail
    · obtain ⟨i, _, rfl⟩ := inLayer.mp head
      exact ⟨reserved _ _, rfl⟩
    · exact ok.copies x tail
  · intro x hx t ht eq
    rcases List.mem_append.mp hx with head | tail
    · obtain ⟨i, hi, rfl⟩ := inLayer.mp head
      rcases List.mem_append.mp ht with first | last
      · obtain ⟨j, hj, rfl⟩ := inLayer.mp first
        obtain rfl := (copyRootEq eq).2
        rfl
      · exact (notAbove roots new last i eq.symm).elim
    · rcases List.mem_append.mp ht with first | last
      · obtain ⟨j, hj, rfl⟩ := inLayer.mp first
        exact (notAbove roots new tail j eq).elim
      · exact ok.unique x tail t last eq
  · intro x hx
    rcases List.mem_append.mp hx with head | tail
    · obtain ⟨i, _, rfl⟩ := inLayer.mp head
      exact ⟨z, i, ⟨[], List.append_nil _⟩, rfl⟩
    · obtain ⟨w, j, pre, eq⟩ := roots _ tail
      exact ⟨w, j, ov_prefix_trans pre below, eq⟩

/-- A descendant of a direct child has a prefix of redirects owned
by that child's branch, followed by the starter's redirects. -/
def Inherits (z : StrandId) (cells : List Cell) (outer inner : List (CellPlaces × Place)) : Prop :=
  ∃ front, inner = front ++ outer ∧
    (∀ cl ∈ cells, ∃ dest, (cl.places, dest) ∈ front) ∧
    ∀ x ∈ front, OwnRoot z x.2.root

theorem Inherits.first (z : StrandId) (cells : List Cell) (outer : List (CellPlaces × Place)) :
    Inherits z cells outer (layer z cells ++ outer) := by
  refine ⟨_, rfl, fun _ h => layerMaps h, ?_⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := inLayer.mp hx
  exact List.isPrefixOf_iff_prefix.mpr ⟨[], List.append_nil _⟩

theorem Inherits.extend {z w : StrandId} {cells : List Cell}
    {outer inner : List (CellPlaces × Place)} (a : Inherits z cells outer inner) (pre : z <+: w)
    (more : List Cell) : Inherits z cells outer (layer w more ++ inner) := by
  obtain ⟨front, rfl, maps, roots⟩ := a
  refine ⟨layer w more ++ front, (List.append_assoc ..).symm, ?_, ?_⟩
  · intro cl hc
    obtain ⟨d, hd⟩ := maps _ hc
    exact ⟨d, List.mem_append_right _ hd⟩
  · intro x hx
    rcases List.mem_append.mp hx with head | tail
    · obtain ⟨i, _, rfl⟩ := inLayer.mp head
      exact List.isPrefixOf_iff_prefix.mpr pre
    · exact roots _ tail

/-- Redirection to a given copy retains path order, including below a
cell which was already redirected by the enclosing launch. -/
theorem original {q : Place} {r : List (CellPlaces × Place)} (ok : Redirects r)
    (hp : p.outsideCopies = true) (hq : q.outsideCopies = true)
    (cover : (p.redirectBy r).covers (q.redirectBy r) = true) : p.covers q = true := by
  unfold Place.redirectBy at cover
  cases a : r.find? (fun (x, _) => x.covers p) with
  | none =>
    rw [a] at cover
    cases d : r.find? (fun (x, _) => x.covers q) with
    | none => rw [d] at cover; exact cover
    | some t =>
      rw [d] at cover
      exact (differentRoots hp (ok.copies t (List.mem_of_find?_eq_some d)).1
        (ov_covers_iff.mp cover).1.symm).elim
  | some x =>
    rw [a] at cover
    have hx := List.mem_of_find?_eq_some a
    cases d : r.find? (fun (x, _) => x.covers q) with
    | none =>
      rw [d] at cover
      exact (differentRoots hq (ok.copies x hx).1 (ov_covers_iff.mp cover).1).elim
    | some t =>
      rw [d] at cover
      have ht := List.mem_of_find?_eq_some d
      obtain ⟨root, sub⟩ := ov_covers_iff.mp cover
      have same := ok.unique t ht x hx root
      have xp := List.find?_some a
      have tq := List.find?_some d
      change x.1.covers p = true at xp
      change t.1.covers q = true at tq
      rw [same] at tq
      simp only [(ok.copies x hx).2, (ok.copies t ht).2, List.nil_append, same] at sub
      obtain ⟨l, atP⟩ := Option.isSome_iff_exists.mp xp
      obtain ⟨l', atQ⟩ := Option.isSome_iff_exists.mp tq
      rw [atP, atQ] at sub
      exact CellPlaces.below_covers atP atQ sub

/-- For an external destination no member in the added prefix can
have supplied the first match. In particular no cell of this launch
covers the original, including a cell shadowing an older redirect. -/
theorem Inherits.external {z : StrandId} {cells : List Cell}
    {outer inner : List (CellPlaces × Place)} (h : Inherits z cells outer inner)
    (outside : ¬ OwnRoot z (p.redirectBy inner).root) :
    p.redirectBy inner = p.redirectBy outer ∧ ∀ cl ∈ cells, cl.places.covers p ≠ true := by
  obtain ⟨front, rfl, maps, roots⟩ := h
  unfold Place.redirectBy at outside ⊢
  rw [List.find?_append] at outside ⊢
  cases hit : front.find? (fun (x, _) => x.covers p) with
  | none =>
    refine ⟨rfl, ?_⟩
    intro cl mem
    obtain ⟨dest, here⟩ := maps cl mem
    exact List.find?_eq_none.mp hit (cl.places, dest) here
  | some entry =>
    rw [hit] at outside
    exact absurd (roots entry (List.mem_of_find?_eq_some hit)) outside

end Kernel.JoinProtection
