import Whitefoot.StateProof.Header.Observed

/-!
# What a plain path reads to select a place [REF-1, STATE-5]

Record the parts required by a lookup in physical coordinates of the
root version. A final part need only exist. A lookup below that part
requires a value there. A length test records admission of the captured
offset, while the other layout words are read in full.
-/

namespace Kernel.StateProof.HeaderLookup

variable {σ : StateSetting}

inductive Need where
  | tag (t : Nat)
  | count (n : Nat)
  | room (i : Nat)
  | word (bits : Nat) (signed : Bool) (value : Int)
  | admits (offset : Int)
  | below (i : Nat) (rest : Need)

/-- A demand follows only aggregates. The presence of a child is
required only for a demand that continues through it. -/
inductive Holds : Need → Owned → Prop where
  | tag {hp t ps} : Holds (.tag t) (.agg hp t ps)
  | count {hp t ps} : Holds (.count ps.length) (.agg hp t ps)
  | room {hp t ps i} (lt : i < ps.length) : Holds (.room i) (.agg hp t ps)
  | word {b s z} : Holds (.word b s z) (.int b s z)
  | admits {b s n z} (lo : 0 ≤ z) (hi : z < n) : Holds (.admits z) (.int b s n)
  | below {hp t ps i w d} (child : (ps.get? i).join = some w) (rest : Holds d w) :
      Holds (.below i d) (.agg hp t ps)

def Need.under (q : Path) (d : Need) : Need := q.foldr Need.below d

theorem Holds.atPath {d : Need} {w : Owned} {p : Path} (h : Holds (d.under p) w) :
    ∃ a, w.at? p = some a ∧ Holds d a := by
  induction p generalizing w with
  | nil => exact ⟨w, rfl, h⟩
  | cons i p ih =>
    change Holds (.below i (d.under p)) w at h
    cases h with
    | below child rest =>
      obtain ⟨a, ha, hd⟩ := ih rest
      refine ⟨a, ?_, hd⟩
      rw [show i :: p = [i] ++ p from rfl, rel_at?_append, at_part, child]
      exact ha

/-- The descriptor of an indexed place has the same tag and width.
Only the slot sequence below it can grow. -/
structure SlotReads (σ : StateSetting) (ty : σ.Ty) (z : Int) (a b : Owned) : Prop where
  header : SameHeader a b
  length : ∀ p, σ.measurePath ty a "len" = some p →
    Holds (Need.under p (.admits z)) a ∧ Holds (Need.under p (.admits z)) b
  other : ∀ p ∈ layoutPaths σ ty a (.slot z), σ.measurePath ty a "len" ≠ some p →
    ∃ bits sign v, Holds (Need.under p (.word bits sign v)) a ∧ Holds (Need.under p (.word bits sign v)) b

theorem SlotReads.slot (laws : StateLaws σ) {ty : σ.Ty} {z : Int} {a b : Owned}
    (r : SlotReads σ ty z a b) : σ.slot ty a z = σ.slot ty b z := by
  refine (laws.slot_admitted ty a b z r.header.1 r.header.2 ?_ ?_).2
  · intro p hp
    obtain ⟨l, u⟩ := r.length p hp
    obtain ⟨_, ha, h⟩ := l.atPath
    obtain ⟨_, hb, k⟩ := u.atPath
    rw [ha, hb]
    cases h with
    | admits lo hi =>
      cases k with
      | admits _ hi' => simp [lengthAdmits, lo, hi, hi']
  · intro p hp hn
    obtain ⟨_, _, _, l, u⟩ := r.other p hp hn
    obtain ⟨_, ha, h⟩ := l.atPath
    obtain ⟨_, hb, k⟩ := u.atPath
    rw [ha, hb]
    cases h
    cases k
    rfl

/-- A finite list of observations suffices to replay a lookup. Both
contents meet the same demands. Neither a loop nor a holder is needed. -/
structure Replay (reads : List Need) (result : Owned → Prop) (y x : Owned) : Prop where
  version : ∀ d ∈ reads, Holds d y
  store : ∀ d ∈ reads, Holds d x
  resolve : ∀ w, (∀ d ∈ reads, Holds d w) → result w

theorem Replay.whole {ds : List Need} {P : Owned → Prop} {y x : Owned}
    (r : Replay ds P y x) : Replay ds P x x := ⟨r.store, r.store, r.resolve⟩

end Kernel.StateProof.HeaderLookup
