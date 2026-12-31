module

public import Whitefoot.DescribeProof.WaysKept.Paths
public import Whitefoot.StateProof.Header.Names
public import Whitefoot.StateProof.PlacesAgree
public import Whitefoot.ConcurrencyProof.CopyEntries
public import Whitefoot.OwnProofs.WordPlaces

/-! # Paths to a selected length in two stores (#2316) -/

@[expose] public section


namespace Kernel.WaysKept

open StateProof StateProof.HeaderPlaces StateProof.PlacesAgree

variable {σ : StateSetting} {s t : Store} {h : Held} {w : EntriesWord}

/-- Only the fixed number table of a map which supplied this reference
has to remain intact. Its entries may change. -/
def TablesKept (s t : Store) (h : Held) : Prop :=
  ∀ w : EntriesWord, w.held = h → ∀ a, ownedAt s w.map = some a → w.inMap a = true →
    ownedAt t (w.map.below [Layout.lengths]) = some (.keyed (.nil (.map true)))

namespace MapPaths

theorem inMap_iff {a : Owned} : w.inMap a = true ↔
    a.at? [Layout.lengths] = some (.keyed (.nil (.map true))) := by
  constructor
  · unfold EntriesWord.inMap
    split <;> simp_all
  · intro eq
    have hit : a.at? ([Layout.lengths] ++ [w.count]) = some w.value := by
      rw [rel_at?_append, eq]
      rfl
    unfold EntriesWord.inMap
    rw [eq]
    exact beq_iff_eq.mpr hit

theorem held_inj {u : EntriesWord} (eq : w.held = u.held) : w = u := by
  obtain ⟨m, n, ks⟩ := w
  obtain ⟨p, k, ls⟩ := u
  obtain ⟨places, rfl⟩ := Held.ref.inj eq
  have one : (m.below [Layout.lengths]).below [n] = (p.below [Layout.lengths]).below [k] := by
    rw [below_twice, below_twice]
    exact places
  obtain ⟨maps, rfl⟩ := below_one_inj one
  obtain ⟨rfl, _⟩ := below_one_inj maps
  rfl

private theorem no_default (d : EntryDefault) (i : Nat) (r : Path) :
    (Sparse.absent d i).at? r ≠ some (.keyed (.nil (.map true))) := by
  cases d with
  | map b =>
    cases b <;> cases r <;> simp [Sparse.absent, Owned.at?, Parts.get?]
  | filled f =>
    cases r with
    | nil => simp [Sparse.absent, Owned.at?]
    | cons j r =>
      cases f <;> cases j <;> cases r <;>
        simp [Sparse.absent, EntryFill.parts, Owned.at?, Parts.get?]

/-- An implicit sparse default has no number table anywhere inside it. -/
private theorem listed {a : Owned} {r : Path}
    (ht : a.at? (r ++ [Layout.lengths]) = some (.keyed (.nil (.map true)))) :
    ListedIn (some a) r := by
  rintro q i ⟨rest, rfl⟩
  rw [List.append_assoc, List.append_assoc, rel_at?_append] at ht
  obtain ⟨b, hb, inside⟩ := Option.bind_eq_some_iff.mp ht
  refine ⟨b, hb, ?_⟩
  cases b with
  | agg hp tag ps =>
    rw [rel_at?_append, at_part] at inside
    cases hx : ps.get? i with
    | none => simp [hx] at inside
    | some x => exact List.mem_range.mpr (rel_parts_get?_lt ps i x hx)
  | keyed cells =>
    apply CopyEntries.mem_keys.mpr
    intro missing
    simp only [List.cons_append, List.nil_append, Owned.at?, Sparse.get, missing, Sparse.unpack] at inside
    exact no_default _ _ _ inside
  | _ => simp [Owned.at?] at inside

private theorem same_tags {a b : Owned} {r : Path} (heads : HeadsAbove a b r) :
    tagsTo (some a) r = tagsTo (some b) r := by
  suffices go : ∀ (u v : Path), u ++ v = r →
      tagsTo (a.at? u) v = tagsTo (b.at? u) v from go [] r rfl
  intro u v
  induction v generalizing u with
  | nil => intro; rfl
  | cons i v ih =>
    intro eq
    have same := heads u ⟨_, eq⟩ (by rw [← eq]; simp)
    have tag : (a.at? u).bind Owned.tag? = (b.at? u).bind Owned.tag? := by
      unfold headIn at same
      cases ha : a.at? u <;> cases hb : b.at? u <;> simp [ha, hb] at same ⊢
      exact same.1.symm
    rw [tagsTo_cons, tagsTo_cons, tag, ← rel_at?_append, ← rel_at?_append,
      ih (u ++ [i]) (by rw [List.append_assoc]; exact eq)]

/-- Recover the same witness below a known prefix, even when the search
visits a different set of siblings. -/
theorem member (laws : StateLaws σ) (heads : HeadsKept s t h) (tables : TablesKept s t h)
    {p : Place} {a x : Owned} {r : Path} {ty el : σ.Ty} {path : SPath}
    (held : w.held = h) (map : w.map = p.below r) (here : ownedAt s p = some a)
    (mem : (r, x, el) ∈ valuesBelow σ false a ty path) (valid : w.inMap x = true) :
    ∃ b y, ownedAt t p = some b ∧ (r, y, el) ∈ valuesBelow σ false b ty path ∧
      ownedAt t w.map = some y ∧ w.inMap y = true := by
  obtain ⟨at_, tail, steps⟩ := valuesBelow_tags mem
  have atMap : ownedAt s w.map = some x := by rw [map, owned_below here]; exact at_
  have table := tables w held x atMap valid
  rw [map, below_twice] at table
  have sub := ownedAt_suffix t p (r ++ [Layout.lengths])
  unfold Place.below at table
  rw [table] at sub
  obtain ⟨b, there, ht⟩ := Option.bind_eq_some_iff.mp sub.symm
  have parts := listed ht
  rw [rel_at?_append] at ht
  obtain ⟨y, hy, table'⟩ := Option.bind_eq_some_iff.mp ht
  refine ⟨b, y, there, ?_, by rw [map, owned_below there, hy], inMap_iff.mpr table'⟩
  have along : LiesAlong h (p.below r) := by
    rw [← held, ← map]
    exact .inl ⟨w.place, List.mem_cons_self, ov_covers_below _ _⟩
  exact below_listed laws (R := path) (T := tail) (x := (r, el))
    (tags_listed steps (some b) r (same_tags (heads.above along here there)) parts) hy

/-- In a projected version the first index names a captured place.
The rest of the path lies in its stored value. -/
theorem projected_member (laws : StateLaws σ) (heads : HeadsKept s t h) (tables : TablesKept s t h)
    {e : Place} {es : List Place} {i : Nat} {x : Owned} {r : Path} {ty el : σ.Ty} {path : SPath}
    (held : w.held = h) (map : w.map = e.below r) (slot : es[i]? = some e)
    (mem : (i :: r, x, el) ∈ valuesBelow σ true (projectRange s es) ty path) (valid : w.inMap x = true) :
    ∃ y, (i :: r, y, el) ∈ valuesBelow σ true (projectRange t es) ty path ∧ w.inMap y = true := by
  obtain ⟨at_, tail, steps⟩ := valuesBelow_tags mem
  change (projectRange s es).at? (i :: r) = some x at at_
  rw [projectRange_at, slot, Option.bind_some] at at_
  have atMap : ownedAt s w.map = some x := by rw [map]; exact at_
  have table := tables w held x atMap valid
  rw [map, below_twice] at table
  have ht : (projectRange t es).at? ((i :: r) ++ [Layout.lengths]) = some (.keyed (.nil (.map true))) := by
    rw [List.cons_append, projectRange_at, slot, Option.bind_some]
    exact table
  have parts := listed ht
  rw [rel_at?_append] at ht
  obtain ⟨y, hy, table'⟩ := Option.bind_eq_some_iff.mp ht
  refine ⟨y, ?_, inMap_iff.mpr table'⟩
  rw [ownedAt_suffix] at at_
  obtain ⟨a, here, _⟩ := Option.bind_eq_some_iff.mp at_
  have there' := ownedAt_suffix t e (r ++ [Layout.lengths])
  unfold Place.below at table
  rw [table] at there'
  obtain ⟨b, there, _⟩ := Option.bind_eq_some_iff.mp there'.symm
  have along : LiesAlong h (e.below r) := by
    rw [← held, ← map]
    exact .inl ⟨w.place, List.mem_cons_self, ov_covers_below _ _⟩
  have tags : tagsTo (some (projectRange s es)) (i :: r) = tagsTo (some (projectRange t es)) (i :: r) := by
    change (some 0, i) :: tagsTo ((projectRange s es).at? [i]) r =
      (some 0, i) :: tagsTo ((projectRange t es).at? [i]) r
    have slotAt : ∀ S, (projectRange S es).at? [i] = ownedAt S e := by
      intro S
      rw [projectRange_at, slot, Option.bind_some, List.append_nil]
    rw [slotAt, slotAt, here, there, same_tags (heads.above along here there)]
  exact below_listed laws (R := path) (T := tail) (x := (i :: r, el))
    (tags_listed steps _ _ tags parts) hy

end MapPaths
end Kernel.WaysKept
