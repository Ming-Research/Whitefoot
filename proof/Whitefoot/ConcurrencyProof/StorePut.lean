import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.OpProof.WindowFacts
import Whitefoot.StateProof.Basics

/-! # Reading below a place, and two stores under the same write

What a store holds below a place is a function of what it holds at the place
(`get?_append`), so two places that hold the same hold the same down their
subtrees (`below_of`), and agreement at a place is symmetric and transitive.

Two stores that agree at a place still agree there after both put the same
value at one and the same place (`pairedPut`), and a place that exists after
the write on one side exists on the other (`pairedExists`). `Compared` is
that agreement with existence, and it gives equal observations. The launch
and return proofs of a join (`JoinLaunch.lean`, `JoinFrozen.lean`,
`JoinWords.lean`) and the replay of a child on its starter's stack
(`ReplayEntry.lean`, `ReplayRows.lean`, `ReplayKeep.lean`) read them.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's store.
-/

namespace Kernel
namespace StorePut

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

/-! ## Agreement at a place -/

theorem agrees_symm {s t : Store} {p : Place} (h : PlaceAgrees s t p) : PlaceAgrees t s p :=
  ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩

theorem agrees_trans {s t r : Store} {p : Place} (h : PlaceAgrees s t p)
    (h' : PlaceAgrees t r p) : PlaceAgrees s r p :=
  ⟨h.1.trans h'.1, fun q hq => (h.2 q hq).trans (h'.2 q hq)⟩

/-! ## The same write in both stores -/

theorem deepEdit {v v' : Owned} {i j : Nat} {rest : Path} {x : Option Owned}
    (h : v.setAt (i :: j :: rest) x = some v') :
    ∃ h t ps ps' w w', v = .agg h t ps ∧ ps.get? i = some (some w) ∧
      w.setAt (j :: rest) x = some w' ∧ ps.set? i (some w') = some ps' ∧ v' = .agg h t ps' := by
  cases v <;> simp only [Owned.setAt] at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i w get
  split at h <;> try contradiction
  rename_i w' edit
  obtain ⟨ps', put, rfl⟩ := rel_map_some h
  exact ⟨_, _, _, _, _, _, rfl, get, edit, put, rfl⟩

/-- Follow the two paths until they separate or one ends. Equal old
subtrees are needed only when the observed path ends first. -/
theorem pairedEdit {x : Option Owned} {v w v' w' : Owned} (p q : Path)
    (left : v.setAt p x = some v') (right : w.setAt p x = some w')
    (same : v.at? q = w.at? q) : v'.at? q = w'.at? q := by
  induction p generalizing v w v' w' q with
  | nil => cases v <;> simp [Owned.setAt] at left
  | cons i p ih =>
    cases q with
    | nil =>
      simp only [Owned.at?, Option.some.injEq] at same
      subst w
      rw [Option.some.inj (left.symm.trans right)]
    | cons j q =>
      cases p with
      | nil =>
        obtain ⟨_, _, _, _, rfl, a, rfl⟩ := WinFacts.setAt_one left
        obtain ⟨_, _, _, _, rfl, b, rfl⟩ := WinFacts.setAt_one right
        by_cases eq : j = i
        · subst j
          simp only [Owned.at?, WinFacts.get?_set?_self _ _ _ _ a,
            WinFacts.get?_set?_self _ _ _ _ b]
        · simpa only [Owned.at?, WinFacts.get?_set?_ne _ _ _ _ _ a eq,
            WinFacts.get?_set?_ne _ _ _ _ _ b eq] using same
      | cons k ks =>
        obtain ⟨_, _, _, _, _, _, rfl, ga, ea, a, rfl⟩ := deepEdit left
        obtain ⟨_, _, _, _, _, _, rfl, gb, eb, b, rfl⟩ := deepEdit right
        by_cases eq : j = i
        · subst j
          simp only [Owned.at?, ga, gb] at same
          simp only [Owned.at?, WinFacts.get?_set?_self _ _ _ _ a,
            WinFacts.get?_set?_self _ _ _ _ b]
          exact ih q ea eb same
        · simpa only [Owned.at?, WinFacts.get?_set?_ne _ _ _ _ _ a eq,
            WinFacts.get?_set?_ne _ _ _ _ _ b eq] using same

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

/-- Starting at a common value, every further lookup follows the same path. -/
theorem below {a b : Store} {r : Root} {l : Path}
    (same : a.get? ⟨r, l⟩ = b.get? ⟨r, l⟩) (d : Path) :
    a.get? ⟨r, l ++ d⟩ = b.get? ⟨r, l ++ d⟩ :=
  PlaceFrame.get?_below same d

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
  have parent := below (r := p.root) (l := p.path) same rest
  have root : b'.rootExists p.root = true := by
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp live).1).1
    cases hr : p.root <;> simp [Store.rootExists, PlaceFrame.put_acts right, hr] at h ⊢
    exact h
  have last := (Bool.and_eq_true_iff.mp ok).2
  simp only [(rel_snoc_last (p.path ++ rest) i).1, (rel_snoc_last (p.path ++ rest) i).2,
    parent] at last
  split at last <;> try contradiction
  rename_i _ _ _ value
  exact slotExists root value (of_decide_eq_true last)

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

end StorePut
end Kernel
