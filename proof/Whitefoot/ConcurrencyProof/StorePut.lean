import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.OwnProofs.RowEdit
import Whitefoot.OpProof.WindowFacts
import Whitefoot.StateProof.Basics

/-! # Reading below a place, and two stores under the same write

What a store holds below a place is a function of what it holds at the place
(`get?_append`), so two places that hold the same hold the same down their
subtrees (`below_of`).

Two stores that agree at a place still agree there after both put the same
value at one and the same place (`pairedPut`), and a place that exists after
the write on one side exists on the other (`pairedExists`). `Compared` is
that agreement with existence, and it gives equal observations. The launch
and return proofs of a join (`JoinLaunch.lean`, `JoinFrozen.lean`,
`JoinWords.lean`) and the replay of a child on its starter's stack
(`ReplayEntry.lean`, `ReplayRows.lean`, `ReplayKeep.lean`) read them.

A write succeeds where its place exists, except that a map takes only
entries (`putDefined`, `putPacks`). Two stores that agree at a place need not
agree on whether the place is a map's entry, since a vacant slot and a
consumed entry read the same; `Agrees` adds that, and then a write that
succeeds in one store succeeds in the other (`Agrees.putDefined`). The join's
reductions (`JoinReduce.lean`), a member's own rows (`MemberRowRun.lean`,
`MemberRowControl.lean`) and a release a member owes (`MemberPending.lean`)
write by these. A place that holds a value exists (`existsOfGet`), which a
release reads of the place it consumes.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's store.
-/

namespace Kernel
namespace StorePut

/-! ## The root of an overlap -/

/-- Places that overlap have one root. -/
theorem overlaps_root {p q : Place} (h : p.overlaps q = true) : p.root = q.root := by
  unfold Place.overlaps Place.covers at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact h.symm
  · exact h

/-! ## A subtree read through its top -/

/-- What a store holds at path `d` below a place, from what it holds at the
place. -/
def descend : Option Held → Path → Option Held
  | h, [] => h
  | some (.owned w), i :: d => (w.at? (i :: d)).map Held.owned
  | _, _ :: _ => none

/-- What a store holds below a place is a function of what the place holds. -/
theorem get?_append (s : Store) (X : Place) (d : Path) :
    s.get? ⟨X.root, X.path ++ d⟩ = descend (s.get? X) d := by
  obtain ⟨r, l⟩ := X
  cases d with
  | nil => simp only [List.append_nil, descend]
  | cons i d =>
    cases l with
    | nil =>
      simp only [List.nil_append, Store.get?]
      cases h : s.root? r with
      | none => rfl
      | some x =>
        cases x with
        | owned v => rfl
        | ref _ => rfl
        | range _ _ => rfl
    | cons j l =>
      simp only [List.cons_append, Store.get?]
      cases h : s.root? r with
      | none => rfl
      | some x =>
        cases x with
        | owned v =>
          show ((v.at? (j :: (l ++ i :: d))).map Held.owned) =
            descend ((v.at? (j :: l)).map Held.owned) (i :: d)
          rw [← List.cons_append, rel_at?_append]
          cases v.at? (j :: l) with
          | none => rfl
          | some w => rfl
        | ref _ => rfl
        | range _ _ => rfl

/-- Two places that hold the same hold the same down their subtrees. -/
theorem below_of {s t : Store} {p p' : Place} (same : s.get? p = t.get? p') (d : Path) :
    s.get? ⟨p.root, p.path ++ d⟩ = t.get? ⟨p'.root, p'.path ++ d⟩ := by
  rw [get?_append, get?_append]
  exact congrArg (descend · d) same

/-! ## The same write in both stores -/

/-- Follow the two paths until they separate or one ends. Equal old
subtrees are needed only when the observed path ends first. -/
theorem pairedEdit {x : Option Owned} {v w v' w' : Owned} (p q : Path)
    (left : v.setAt p x = some v') (right : w.setAt p x = some w')
    (same : v.at? q = w.at? q) : v'.at? q = w'.at? q := by
  cases p with
  | nil => cases v <;> simp [Owned.setAt] at left
  | cons i rest =>
    obtain ⟨lv, la⟩ := Owned.setAt_reads rest i v v' x left
    obtain ⟨rv, ra⟩ := Owned.setAt_reads rest i w w' x right
    by_cases below : i :: rest <+: q
    · obtain ⟨tail, rfl⟩ := below
      rw [rel_at?_append, rel_at?_append, lv, rv]
    by_cases above : q <+: i :: rest
    · obtain ⟨tail, eq⟩ := above
      have ne : tail ≠ [] := by
        rintro rfl
        rw [List.append_nil] at eq
        exact below ⟨[], (List.append_nil _).trans eq.symm⟩
      rw [← eq] at left right
      obtain ⟨u, u', a, b, c⟩ := RowEdit.setAt_inside ne left
      obtain ⟨z, z', a', b', c'⟩ := RowEdit.setAt_inside ne right
      rw [a, a'] at same
      have uz := Option.some.inj same
      rw [b, b', ← c, ← c', uz]
    rw [la q below above, ra q below above]
    exact same

theorem putOther {a b : Store} {p q : Place} {x : Option Held}
    (put : a.put p x = some b) (ne : q.root ≠ p.root) : b.get? q = a.get? q := by
  unfold Store.put at put
  split at put
  · cases put
    exact Store.get?_setRoot_other _ _ ne
  · split at put <;> try contradiction
    all_goals
      obtain ⟨_, _, rfl⟩ := rel_map_some put
      exact Store.get?_setRoot_other _ _ ne

theorem putPart {a b : Store} {r : Root} {i : Nat} {path : Path} {x : Option Held}
    (ok : a.put ⟨r, i :: path⟩ x = some b) :
    ∃ v v' y, a.root? r = some (.owned v) ∧ x = y.map Held.owned ∧
      v.setAt (i :: path) y = some v' ∧ b.root? r = some (.owned v') := by
  simp only [Store.put] at ok
  split at ok <;> try contradiction
  · rename_i v prior
    obtain ⟨v', edit, rfl⟩ := rel_map_some ok
    exact ⟨v, v', none, prior, rfl, edit, Store.root?_setRoot_self _ _ _⟩
  · rename_i v w prior
    obtain ⟨v', edit, rfl⟩ := rel_map_some ok
    exact ⟨v, v', some w, prior, rfl, edit, Store.root?_setRoot_self _ _ _⟩

theorem ownedInj {a b : Option Owned} (h : a.map Held.owned = b.map Held.owned) :
    a = b := by
  cases a <;> cases b <;> simp_all

theorem pairedPut {a b a' b' : Store} {p q : Place} {x : Option Held}
    (left : a.put p x = some a') (right : b.put p x = some b')
    (same : a.get? q = b.get? q) : a'.get? q = b'.get? q := by
  by_cases eq : q.root = p.root
  · obtain ⟨r, path⟩ := p
    obtain ⟨t, rest⟩ := q
    change t = r at eq
    subst t
    cases path with
    | nil =>
      cases Option.some.inj left
      cases Option.some.inj right
      simp only [Store.get?, Store.root?_setRoot_self]
    | cons i path =>
      obtain ⟨v, v', y, h, hx, e, h'⟩ := putPart left
      obtain ⟨w, w', z, g, gx, f, g'⟩ := putPart right
      cases ownedInj (hx.symm.trans gx)
      cases rest with
      | nil =>
        simp only [Store.get?_root, h, g, Option.some.injEq, Held.owned.injEq] at same
        subst w
        rw [Store.get?_root, Store.get?_root, h', g', Option.some.inj (e.symm.trans f)]
      | cons j q =>
        simp only [Store.get?, h, g] at same
        simp only [Store.get?, h', g']
        exact congrArg (Option.map Held.owned) (pairedEdit _ _ e f (ownedInj same))
  · rw [putOther left eq, putOther right eq, same]

/-- If the parent holds an aggregate, its path's prefixes are occupied.
The final slot need not hold a value. -/
theorem slotExists {s : Store} {r : Root} {l : Path} {i : Nat}
    {h : Bool} {tag : Nat} {ps : Parts} (live : s.rootExists r = true)
    (parent : s.get? ⟨r, l⟩ = some (.owned (.agg h tag ps))) (bound : i < ps.length) :
    s.placeExists ⟨r, l ++ [i]⟩ = true := by
  simp only [Store.placeExists, live, (rel_snoc_last l i).1, (rel_snoc_last l i).2,
    parent, decide_eq_true bound, Bool.and_true, Bool.true_and, List.all_eq_true, List.mem_range]
  intro j hj
  have le : j ≤ l.length := by simp at hj; omega
  rw [List.take_append_of_le_length le]
  obtain ⟨v, hv, atL⟩ := rel_get?_owned parent
  have atJ : v.at? (l.take j ++ l.drop j) = some (.agg h tag ps) := by
    rw [List.take_append_drop]; exact atL
  rw [rel_at?_append] at atJ
  cases e : v.at? (l.take j) with
  | none => simp [e] at atJ
  | some w => simp [Store.holds, rel_get?_of_root hv e]

/-- Under a map every key's entry is addressable once the prefixes are
occupied [PRE-1], whether or not it holds a value. -/
theorem keyExists {s : Store} {r : Root} {l : Path} {i : Nat} {e : Sparse}
    (live : s.rootExists r = true)
    (parent : s.get? ⟨r, l⟩ = some (.owned (.keyed e))) :
    s.placeExists ⟨r, l ++ [i]⟩ = true := by
  simp only [Store.placeExists, live, (rel_snoc_last l i).1, (rel_snoc_last l i).2,
    parent, Bool.and_true, Bool.true_and, List.all_eq_true, List.mem_range]
  intro j hj
  have le : j ≤ l.length := by simp at hj; omega
  rw [List.take_append_of_le_length le]
  obtain ⟨v, hv, atL⟩ := rel_get?_owned parent
  have atJ : v.at? (l.take j ++ l.drop j) = some (.keyed e) := by
    rw [List.take_append_drop]; exact atL
  rw [rel_at?_append] at atJ
  cases e' : v.at? (l.take j) with
  | none => simp [e'] at atJ
  | some w => simp [Store.holds, rel_get?_of_root hv e']

/-- Replacing a proper ancestor installs a common parent for the slot.
At every other edit its addressability is unchanged on each side. -/
theorem pairedExists {a b a' b' : Store} {p q : Place} {x : Option Held}
    (left : a.put p x = some a') (right : b.put p x = some b')
    (live : b.placeExists p = true) (old : a.placeExists q = true → b.placeExists q = true)
    (ok : a'.placeExists q = true) : b'.placeExists q = true := by
  by_cases safe : p.covers q = true → q.path.length ≤ p.path.length
  · rw [PlaceFrame.put_exists_of_not_above right safe]
    exact old ((PlaceFrame.put_exists_of_not_above left safe).symm.trans ok)
  have covers : p.covers q = true :=
    Classical.byContradiction (fun no => safe (fun h => (no h).elim))
  obtain ⟨r, l⟩ := q
  obtain ⟨eq, d, hd⟩ := ov_covers_iff.mp covers
  change r = p.root at eq
  subst r
  change p.path ++ d = l at hd
  subst l
  rcases rel_nil_or_snoc d with rfl | ⟨rest, i, rfl⟩
  · exact (safe (fun _ => by simp)).elim
  rw [← List.append_assoc] at ok ⊢
  have same := (StateProof.get?_put_self left).trans (StateProof.get?_put_self right).symm
  have parent := PlaceFrame.get?_below (r := p.root) (l := p.path) same rest
  have root : b'.rootExists p.root = true := by
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp live).1).1
    cases hr : p.root <;> simp [Store.rootExists, Store.put_acts right, hr] at h ⊢
    exact h
  have last := (Bool.and_eq_true_iff.mp ok).2
  simp only [(rel_snoc_last (p.path ++ rest) i).1, (rel_snoc_last (p.path ++ rest) i).2,
    parent] at last
  split at last <;> try contradiction
  · rename_i _ _ _ value
    exact slotExists root value (of_decide_eq_true last)
  · rename_i _ value
    exact keyExists root value

/-- Two stores agree at a place: the same lookup, and the place exists in
one exactly where it exists in the other. -/
def Compared (a b : Store) (q : Place) : Prop :=
  a.get? q = b.get? q ∧ (a.placeExists q = true ↔ b.placeExists q = true)

theorem Compared.put {a b a' b' : Store} {acc : Access} {hs hs' : List ObjId}
    {x : Option Held} {q : Place} (same : Compared a b q)
    (left : a.put acc.place x = some a') (right : b.put acc.place x = some b')
    (validL : acc.defined a hs' = true) (validR : acc.defined b hs = true) :
    Compared a' b' q :=
  ⟨pairedPut left right same.1,
    pairedExists left right (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp validR).1).1
      same.2.mp,
    pairedExists right left (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp validL).1).1
      same.2.mpr⟩

theorem Compared.observe {a b : Store} {q : Place} (h : Compared a b q) :
    a.observe q = b.observe q := by
  unfold Store.observe
  rw [h.1, Bool.eq_iff_iff.mpr h.2]

/-! ## Where a write succeeds -/

/-- A write succeeds at a place that exists. Where the place is a map's
entry, a value written to it must be one of an entry; leaving the place with
no value asks nothing more. -/
theorem putDefined {s : Store} {p : Place} {x : Option Owned} (live : s.placeExists p = true)
    (fits : ∀ v, x = some v → s.selectsEntry p = true → ∃ e, Sparse.pack (some v) = some e) :
    ∃ t, s.put p (x.map Held.owned) = some t := by
  obtain ⟨r, path⟩ := p
  rcases rel_nil_or_snoc path with h | ⟨q, i, h⟩
  · subst path
    exact ⟨_, Store.put_root _ _ _⟩
  · subst path
    simp only [Store.placeExists, (rel_snoc_last q i).1, (rel_snoc_last q i).2,
      Bool.and_eq_true] at live
    have slot := live.2
    obtain ⟨u, parent, takes⟩ : ∃ u, s.get? ⟨r, q⟩ = some (.owned u) ∧
        (u.setAt [i] x).isSome = true := by
      split at slot
      · rename_i h tag ps eq
        exact ⟨_, eq, StateProof.setAt_lt (c := .agg h tag ps) (of_decide_eq_true slot) x⟩
      · rename_i entries eq
        refine ⟨_, eq, ?_⟩
        have packs : (Sparse.pack x).isSome = true := by
          cases x with
          | none => rfl
          | some v =>
            obtain ⟨e, he⟩ := fits v rfl (by simp [Store.selectsEntry, keyedRead, eq])
            rw [he]
            rfl
        simpa [Owned.setAt, Sparse.set?] using packs
      · contradiction
    obtain ⟨v, old, hv⟩ := rel_get?_owned parent
    obtain ⟨w, set⟩ := Option.isSome_iff_exists.mp
      ((StateProof.setAt_isSome q v i x).2 ⟨u, hv, takes⟩)
    refine ⟨s.setRoot r (some (.owned w)), ?_⟩
    cases x <;> cases q <;> simp only [List.cons_append, List.nil_append] at set ⊢ <;>
      simp [Store.put, old, set]

/-- A map's entry took the value a write left there. -/
theorem putPacks {s t : Store} {p : Place} {v : Owned} (put : s.put p (some (.owned v)) = some t)
    (entry : s.selectsEntry p = true) : ∃ e, Sparse.pack (some v) = some e := by
  obtain ⟨r, path⟩ := p
  rcases rel_nil_or_snoc path with h | ⟨q, i, h⟩
  · subst path
    simp [Store.selectsEntry] at entry
  · subst path
    simp only [Store.selectsEntry, (rel_snoc_last q i).2, Bool.and_eq_true] at entry
    have keyed := entry.2
    obtain ⟨entries, parent⟩ : ∃ e, s.get? ⟨r, q⟩ = some (.owned (.keyed e)) := by
      unfold keyedRead at keyed
      split at keyed
      · exact ⟨_, by assumption⟩
      · contradiction
    obtain ⟨w, old, hw⟩ := rel_get?_owned parent
    obtain ⟨j, l, hj⟩ : ∃ j l, q ++ [i] = j :: l := by cases q <;> exact ⟨_, _, rfl⟩
    rw [hj] at put
    obtain ⟨w', w₂, y, here, hx, set, _⟩ := putPart put
    obtain rfl : some v = y := ownedInj (a := some v) hx
    obtain rfl : w' = w := by
      have h := here.symm.trans old
      simpa using h
    rw [← hj] at set
    obtain ⟨c, hc, takes⟩ := (StateProof.setAt_isSome q w' i (some v)).1 (by rw [set]; rfl)
    obtain rfl : Owned.keyed entries = c := Option.some.inj (hw.symm.trans hc)
    have packs : (Sparse.pack (some v)).isSome = true := by
      simpa [Owned.setAt, Sparse.set?] using takes
    exact Option.isSome_iff_exists.mp packs

/-! ## Agreement that carries a write over -/

/-- The place agrees, and so does whether it is an entry of a keyed
component, which a later write to it needs. -/
def Agrees (s t : Store) (p : Place) : Prop :=
  PlaceAgrees s t p ∧ s.selectsEntry p = t.selectsEntry p

theorem Agrees.refl (s : Store) (p : Place) : Agrees s s p := ⟨PlaceFrame.same s p, rfl⟩

theorem Agrees.compose {s t u : Store} {p : Place} (a : Agrees s t p) (b : Agrees t u p) :
    Agrees s u p :=
  ⟨PlaceFrame.chain a.1 b.1, a.2.trans b.2⟩

/-- A write that succeeds in one of two stores that agree at its place
succeeds in the other. -/
theorem Agrees.putDefined {s t t' : Store} {p : Place} {h : Option Held} (same : Agrees s t p)
    (live : t.placeExists p = true) (put : t.put p h = some t') : ∃ s', s.put p h = some s' := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil => exact ⟨_, Store.put_root _ _ _⟩
  | cons i l =>
    obtain ⟨_, _, y, _, rfl, _, _⟩ := putPart put
    refine StorePut.putDefined (same.1.1.trans live) ?_
    rintro v rfl entry
    exact putPacks put (same.2.symm.trans entry)

theorem keyedRead_of_shape {a b : Option Held} (h : a.map Held.shape = b.map Held.shape) :
    keyedRead a = keyedRead b := by
  have read : ∀ x : Option Held, keyedRead x =
      (match x.map Held.shape with | some .map => true | _ => false) := by
    intro x
    cases x with
    | none => rfl
    | some x =>
      cases x with
      | owned v => cases v <;> rfl
      | _ => rfl
  rw [read, read, h]

/-- Whether a place is a map's entry depends on the shape of its parent. -/
theorem selectsEntry_of_observe {s t : Store} {p : Place}
    (h : s.observe ⟨p.root, p.path.dropLast⟩ = t.observe ⟨p.root, p.path.dropLast⟩) :
    s.selectsEntry p = t.selectsEntry p := by
  unfold Store.selectsEntry
  rw [keyedRead_of_shape (congrArg Prod.snd h)]

theorem not_covers_of_overlaps {x p : Place} (h : x.overlaps p = false) :
    x.covers p = false ∧ p.covers x = false := by
  unfold Place.overlaps at h
  exact ⟨(Bool.or_eq_false_iff.mp h).1, (Bool.or_eq_false_iff.mp h).2⟩

/-- A write keeps the whole subtree of a place it does not overlap. -/
theorem apartAgrees {s s' : Store} {x p : Place} {h : Option Held} (put : s.put x h = some s')
    (apart : x.overlaps p = false) : PlaceAgrees s s' p := by
  refine ⟨(PlaceFrame.put_exists put (by simp [(not_covers_of_overlaps apart).1])).symm, ?_⟩
  intro q hq
  exact (StateProof.get?_put_apart put (ov_apart_of_covers apart (ov_covers_refl x) hq)).symm

theorem parentCovers (p : Place) : (Place.mk p.root p.path.dropLast).covers p = true :=
  ov_covers_iff.mpr ⟨rfl, List.dropLast_prefix p.path⟩

/-- A write not above a place's parent keeps whether it is a map's entry. -/
theorem entryKept {s s' : Store} {x p : Place} {h : Option Held} (put : s.put x h = some s')
    (away : x.covers ⟨p.root, p.path.dropLast⟩ = false) : s.selectsEntry p = s'.selectsEntry p :=
  selectsEntry_of_observe (PlaceFrame.put_observe put away)

theorem Agrees.apart {s s' : Store} {x p : Place} {h : Option Held} (put : s.put x h = some s')
    (apart : x.overlaps p = false) : Agrees s s' p := by
  refine ⟨apartAgrees put apart, entryKept put ?_⟩
  cases above : x.covers ⟨p.root, p.path.dropLast⟩ with
  | false => rfl
  | true =>
    have over := (not_covers_of_overlaps apart).1
    rw [ov_covers_trans above (parentCovers p)] at over
    cases over

/-- The same write in both stores keeps a place's agreement. -/
theorem agreesPut {a b a' b' : Store} {x p : Place} {h : Option Held} (same : PlaceAgrees a b p)
    (left : a.put x h = some a') (right : b.put x h = some b')
    (la : a.placeExists x = true) (lb : b.placeExists x = true) : PlaceAgrees a' b' p := by
  refine ⟨?_, fun q hq => pairedPut left right (same.2 q hq)⟩
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact pairedExists left right lb (fun e => same.1 ▸ e)
  · exact pairedExists right left la (fun e => same.1.symm ▸ e)

/-- `agreesPut`, with whether the place is a map's entry. -/
theorem Agrees.put {a b a' b' : Store} {x p : Place} {h : Option Held} (same : Agrees a b p)
    (left : a.put x h = some a') (right : b.put x h = some b')
    (la : a.placeExists x = true) (lb : b.placeExists x = true) : Agrees a' b' p := by
  refine ⟨agreesPut same.1 left right la lb, ?_⟩
  cases above : x.covers ⟨p.root, p.path.dropLast⟩ with
  | false => exact (entryKept left above).symm.trans (same.2.trans (entryKept right above))
  | true =>
    obtain ⟨root, d, hd⟩ := ov_covers_iff.mp above
    change p.root = x.root at root
    change x.path ++ d = p.path.dropLast at hd
    have top := (StateProof.get?_put_self left).trans (StateProof.get?_put_self right).symm
    have parent := PlaceFrame.get?_below (r := x.root) (l := x.path) top d
    unfold Store.selectsEntry
    rw [root, ← hd, parent]

/-! ## A place that holds a value -/

/-- A place that holds a value exists, where every binding that holds one
belongs to an activation that exists. -/
theorem existsOfGet {t : Store} (bound : FrameStep.Bound t) {p : Place} {h : Held} (g : t.get? p = some h) :
    t.placeExists p = true := by
  have root : ∀ r, (t.root? r).isSome = true → t.rootExists r = true := by
    intro r hr
    cases r with
    | binding act name => exact List.contains_iff_mem.mpr (bound act name hr)
    | _ => rfl
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    have e : t.root? r = some h := g
    have live := root r (by rw [e]; rfl)
    simp [Store.placeExists, live]
  | cons i l =>
    cases h with
    | owned v => exact (rel_placeExists_of_get root g).1
    | ref =>
      exfalso
      simp only [Store.get?] at g
      cases hr : t.root? r with
      | none => simp [hr] at g
      | some z => cases z <;> simp [hr] at g
    | range =>
      exfalso
      simp only [Store.get?] at g
      cases hr : t.root? r with
      | none => simp [hr] at g
      | some z => cases z <;> simp [hr] at g

end StorePut

/-- An access defined in a store is at a place that exists there. -/
theorem Access.defined_exists {x : Access} {s : Store} {hs : List ObjId} (h : x.defined s hs = true) :
    s.placeExists x.place = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

theorem Kernel.StorePut.agrees_trans : type_of% @Kernel.PlaceFrame.chain := @Kernel.PlaceFrame.chain

theorem Kernel.StorePut.below :
    type_of% @Kernel.PlaceFrame.get?_below := @Kernel.PlaceFrame.get?_below
