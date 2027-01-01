module

public import Whitefoot.StateProof.Header.Names
public import Whitefoot.StateProof.Beside

/-! # Physical reach and stored cells [STATE-5]

A map has a slot even at an index omitted from its sparse representation.
A write below a map payload, in contrast, needs a present payload.
-/

@[expose] public section

namespace Kernel.StateProof

open HeaderPlaces

def ReachesWithKeys (o : Owned) (p : Path) : Prop :=
  ∀ q i, q ++ [i] <+: p →
    (∃ hp t ps, o.at? q = some (.agg hp t ps) ∧ i < ps.length) ∨
    ∃ s, o.at? q = some (.keyed s)

variable {o w : Owned} {p : Path} {y : Option Owned}

theorem setAt_reaches (put : o.setAt p y = some w) : ReachesWithKeys o p := by
  rintro q i ⟨r, eq⟩
  rw [List.append_assoc, List.singleton_append] at eq
  rw [← eq] at put
  obtain ⟨a, b, ha, _, hab⟩ := setAt_above q i r o w y put
  cases a
  case keyed m => exact .inr ⟨m, ha⟩
  case agg hp t ps =>
    refine .inl ⟨hp, t, ps, ha, ?_⟩
    cases r with
    | nil =>
      obtain ⟨_, hset, _⟩ := WinFacts.map_some (show (ps.set? i y).map (Owned.agg hp t) = some b from hab)
      exact (set?_isSome ps i y).1 (by rw [hset]; rfl)
    | cons j r =>
      simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hab
      split at hab
      · next _ got => exact get?_lt _ _ _ got
      · cases hab
  all_goals cases hab

theorem ReachesWithKeys.above {q : Path} (h : ReachesWithKeys o p) (pre : q <+: p) :
    ReachesWithKeys o q := fun x i hx => h x i (hx.trans pre)

theorem ReachesWithKeys.unmapped (h : ReachesWithKeys o p) (plain : o.unmapped p = true) : Reaches o p := by
  rintro q i ⟨r, eq⟩
  refine (h q i ⟨r, eq⟩).resolve_right ?_
  rintro ⟨m, hm⟩
  rw [List.append_assoc, List.singleton_append] at eq
  exact unmapped_iff.1 plain q _ eq.symm (List.cons_ne_nil _ _) m hm

/-- The exact extra condition needed by finite enumeration. -/
theorem ReachesWithKeys.listed (h : ReachesWithKeys o p) :
    ListedIn (some o) p ↔ ∀ q i, q ++ [i] <+: p → ∀ s, o.at? q = some (.keyed s) → i ∈ s.keys := by
  constructor
  · intro all q i pre s at_
    obtain ⟨u, hu, mem⟩ := all q i pre
    obtain rfl := Option.some.inj (at_.symm.trans hu)
    exact mem
  · intro stored q i pre
    rcases h q i pre with ⟨hp, t, ps, at_, lt⟩ | ⟨s, at_⟩
    · exact ⟨_, at_, List.mem_range.mpr lt⟩
    · exact ⟨_, at_, stored q i pre s at_⟩

/-- A successful write strictly below a map slot proves that the old
map already stored this key. No such conclusion holds at the slot. -/
theorem setAt_below_map {q r : Path} {i j : Nat} {s : Sparse}
    (put : o.setAt (q ++ i :: j :: r) y = some w)
    (at_ : o.at? q = some (.keyed s)) (layout : s.numbers = .map false) : i ∈ s.keys := by
  apply Sparse.mem_keys.mpr
  intro absent
  have read := Sparse.get_unstored absent
  rw [layout] at read
  obtain ⟨a, b, ha, _, set⟩ := setAt_above q i (j :: r) o w y put
  obtain rfl := Option.some.inj (at_.symm.trans ha)
  cases r with
  | nil => simp [Owned.setAt, read, Sparse.absent, Parts.set?] at set
  | cons => simp [Owned.setAt, read, Sparse.absent, Parts.get?] at set

end Kernel.StateProof
