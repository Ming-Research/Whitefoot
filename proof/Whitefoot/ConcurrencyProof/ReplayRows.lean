import Whitefoot.ConcurrencyProof.StorePut
import Whitefoot.ConcurrencyProof.ReplayPlaces
import Whitefoot.OwnProofs.RowEdit

/-! # The child's row and the starter's beside it (#1615)

The replay of a child on its starter's stack (`MemberReplayAccess`) runs the
same row twice: the child's, which reaches each cell it accumulates through
its copy, and the starter's, which reaches the cell itself. `rowPair` runs
the two executions side by side: where every read the child's row makes
gives the value the starter's makes at the place it stands for, the two rows
take the same control, and a relation between the stores that each access of
the child's row and the starter's beside it keep holds at the end.

The store lemmas below give the relation's steps:

* `projectPut`: a write below a copy and the same write below its target
  keep the target holding what the copy holds (`PlaceProjects`).
* `agreesPut`, `agreesWritten`: the same write at the same place keeps two
  stores agreeing where they did, and makes them agree under it.
* `apartGet`, `apartAgrees`: a write keeps every place it does not overlap.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay.
-/

namespace Kernel
namespace ReplayRows

variable {P : Type}

/-! ## A subtree read through its top -/

/-- What a store holds at path `d` below a place, from what it holds at the
place. -/
def sub : Option Held → Path → Option Held
  | h, [] => h
  | some (.owned w), i :: d => (w.at? (i :: d)).map Held.owned
  | _, _ :: _ => none

theorem place_eta (X : Place) : (⟨X.root, X.path⟩ : Place) = X := rfl

theorem get?_append (s : Store) (X : Place) (d : Path) :
    s.get? ⟨X.root, X.path ++ d⟩ = sub (s.get? X) d := by
  obtain ⟨r, l⟩ := X
  cases d with
  | nil => simp only [List.append_nil, sub]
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
            sub ((v.at? (j :: l)).map Held.owned) (i :: d)
          rw [← List.cons_append, rel_at?_append]
          cases v.at? (j :: l) with
          | none => rfl
          | some w => rfl
        | ref _ => rfl
        | range _ _ => rfl

/-- What a store holds at a place after a write at path `d` below it, from
what it held there. -/
def subPut : Option Held → Path → Option Held → Option (Option Held)
  | _, [], x => some x
  | some (.owned w), i :: d, none => (w.setAt (i :: d) none).map fun w' => some (.owned w')
  | some (.owned w), i :: d, some (.owned y) =>
    (w.setAt (i :: d) (some y)).map fun w' => some (.owned w')
  | _, _ :: _, _ => none

theorem subPut_owned {w : Owned} {i : Nat} {d : Path} {y : Option Owned} :
    subPut (some (.owned w)) (i :: d) (y.map Held.owned) =
      (w.setAt (i :: d) y).map fun w' => some (.owned w') := by
  cases y <;> rfl

theorem put_append {s s' : Store} {X : Place} {d : Path} {x : Option Held}
    (put : s.put ⟨X.root, X.path ++ d⟩ x = some s') : subPut (s.get? X) d x = some (s'.get? X) := by
  obtain ⟨r, l⟩ := X
  cases d with
  | nil =>
    simp only [List.append_nil] at put
    rw [StateProof.get?_put_self put]
    rfl
  | cons i d =>
    cases l with
    | nil =>
      simp only [List.nil_append] at put
      obtain ⟨v, v', y, hv, hx, edit, hv'⟩ := StorePut.putPart put
      subst hx
      have get : s.get? ⟨r, []⟩ = some (.owned v) := hv
      have get' : s'.get? ⟨r, []⟩ = some (.owned v') := hv'
      rw [get, get', subPut_owned, edit]
      rfl
    | cons j l =>
      simp only [List.cons_append] at put
      obtain ⟨v, v', y, hv, hx, edit, hv'⟩ := StorePut.putPart put
      subst hx
      have split : j :: (l ++ i :: d) = (j :: l) ++ (i :: d) := rfl
      rw [split] at edit
      obtain ⟨x0, x0', at0, at0', inner⟩ := RowEdit.setAt_inside (List.cons_ne_nil i d) edit
      have get : s.get? ⟨r, j :: l⟩ = some (.owned x0) := by
        simp only [Store.get?, hv, at0, Option.map_some]
      have get' : s'.get? ⟨r, j :: l⟩ = some (.owned x0') := by
        simp only [Store.get?, hv', at0', Option.map_some]
      rw [get, get', subPut_owned, inner]
      rfl

/-! ## A copy and its target -/

theorem projects_iff {a b : Store} {T C : Place} :
    PlaceProjects b T a C ↔ b.placeExists T = a.placeExists C ∧ b.get? T = a.get? C := by
  constructor
  · rintro ⟨ex, get⟩
    refine ⟨ex, ?_⟩
    have h := get []
    simpa only [List.append_nil] using h
  · rintro ⟨ex, get⟩
    refine ⟨ex, fun d => ?_⟩
    rw [get?_append, get?_append, get]

/-- The top of a write keeps whether the place it writes below exists. -/
theorem put_exists_top {s s' : Store} {X : Place} {d : Path} {x : Option Held}
    (put : s.put ⟨X.root, X.path ++ d⟩ x = some s') : s'.placeExists X = s.placeExists X :=
  PlaceFrame.put_exists_of_not_above put (fun _ => by simp)

/-- A write at path `d` below a copy and below its target keeps the target
holding what the copy holds. -/
theorem projectPut {a b a' b' : Store} {T C : Place} {d : Path} {x : Option Held}
    (proj : PlaceProjects b T a C) (left : a.put ⟨C.root, C.path ++ d⟩ x = some a')
    (right : b.put ⟨T.root, T.path ++ d⟩ x = some b') : PlaceProjects b' T a' C := by
  obtain ⟨ex, get⟩ := projects_iff.mp proj
  refine projects_iff.mpr ⟨?_, ?_⟩
  · rw [put_exists_top left, put_exists_top right, ex]
  · have l := put_append left
    have r := put_append right
    rw [get] at r
    exact Option.some.inj (r.symm.trans l)

/-- A copy and its target each keep what they hold. -/
theorem projectKeep {a b a' b' : Store} {T C : Place} (proj : PlaceProjects b T a C)
    (ea : a'.placeExists C = a.placeExists C) (ga : a'.get? C = a.get? C)
    (eb : b'.placeExists T = b.placeExists T) (gb : b'.get? T = b.get? T) :
    PlaceProjects b' T a' C := by
  obtain ⟨ex, get⟩ := projects_iff.mp proj
  exact projects_iff.mpr ⟨by rw [ea, eb, ex], by rw [ga, gb, get]⟩

/-! ## A write apart from a place -/

theorem not_covers_of_overlaps {x p : Place} (h : x.overlaps p = false) :
    x.covers p = false ∧ p.covers x = false := by
  unfold Place.overlaps at h
  exact ⟨(Bool.or_eq_false_iff.mp h).1, (Bool.or_eq_false_iff.mp h).2⟩

/-- A write leaves what a place holds where neither covers the other. -/
theorem apartGet {s s' : Store} {x q : Place} {h : Option Held} (put : s.put x h = some s')
    (above : x.covers q = false) (below : q.covers x = false) : s'.get? q = s.get? q := by
  by_cases root : q.root = x.root
  · obtain ⟨r, l⟩ := x
    obtain ⟨t, m⟩ := q
    change t = r at root
    subst t
    have pre : l.isPrefixOf m = false := by
      simpa [Place.covers] using above
    have pre' : m.isPrefixOf l = false := by
      simpa [Place.covers] using below
    cases l with
    | nil => simp [List.isPrefixOf] at pre
    | cons i l =>
      cases m with
      | nil => simp [List.isPrefixOf] at pre'
      | cons j m =>
        obtain ⟨v, v', y, hv, _, edit, hv'⟩ := StorePut.putPart put
        simp only [Store.get?, hv, hv']
        rw [FrameStep.at?_setAt_apart (i :: l) v y v' (j :: m) edit pre pre']
  · exact StorePut.putOther put root

/-- A write keeps the whole subtree of a place it does not overlap. -/
theorem apartAgrees {s s' : Store} {x p : Place} {h : Option Held} (put : s.put x h = some s')
    (apart : x.overlaps p = false) : PlaceAgrees s s' p := by
  refine ⟨(PlaceFrame.put_exists put (by simp [(not_covers_of_overlaps apart).1])).symm, ?_⟩
  intro q hq
  have off := ov_apart_of_covers apart (ov_covers_refl x) hq
  obtain ⟨above, below⟩ := not_covers_of_overlaps off
  exact (apartGet put above below).symm

/-- A write keeps the top of a copy or target it does not overlap. -/
theorem apartTop {s s' : Store} {x p : Place} {h : Option Held} (put : s.put x h = some s')
    (apart : x.overlaps p = false) : s'.placeExists p = s.placeExists p ∧ s'.get? p = s.get? p := by
  obtain ⟨ex, get⟩ := apartAgrees put apart
  exact ⟨ex.symm, (get p (ov_covers_refl p)).symm⟩

/-! ## The same write on both sides -/

theorem agreesPut {a b a' b' : Store} {x p : Place} {h : Option Held} (same : PlaceAgrees a b p)
    (left : a.put x h = some a') (right : b.put x h = some b')
    (la : a.placeExists x = true) (lb : b.placeExists x = true) : PlaceAgrees a' b' p := by
  refine ⟨?_, fun q hq => StorePut.pairedPut left right (same.2 q hq)⟩
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact StorePut.pairedExists left right lb (fun e => same.1 ▸ e)
  · exact StorePut.pairedExists right left la (fun e => same.1.symm ▸ e)

/-- After the same write at the same place, two stores agree under it. -/
theorem agreesWritten {a b a' b' : Store} {x p : Place} {h : Option Held}
    (left : a.put x h = some a') (right : b.put x h = some b')
    (la : a.placeExists x = true) (lb : b.placeExists x = true) (under : x.covers p = true) :
    PlaceAgrees a' b' p := by
  have ea : a'.placeExists x = true := by
    rw [PlaceFrame.put_exists_of_not_above left (fun _ => Nat.le_refl _)]; exact la
  have eb : b'.placeExists x = true := by
    rw [PlaceFrame.put_exists_of_not_above right (fun _ => Nat.le_refl _)]; exact lb
  have top : PlaceAgrees a' b' x := by
    refine ⟨ea.trans eb.symm, fun q hq => ?_⟩
    obtain ⟨_, d, hd⟩ := ov_covers_iff.mp hq
    obtain ⟨r, l⟩ := q
    have hr : r = x.root := (ov_covers_iff.mp hq).1
    change x.path ++ d = l at hd
    subst hr hd
    rw [get?_append, get?_append, StateProof.get?_put_self left, StateProof.get?_put_self right]
  exact PlaceFrame.agrees_below top under

/-- Two stores that hold the same at an existing place agree under it. -/
theorem agreesTop {a b : Store} {x : Place} (ea : a.placeExists x = true) (eb : b.placeExists x = true)
    (get : a.get? x = b.get? x) : PlaceAgrees a b x := by
  refine ⟨ea.trans eb.symm, fun q hq => ?_⟩
  obtain ⟨r, l⟩ := q
  obtain ⟨hr, d, hd⟩ := ov_covers_iff.mp hq
  change r = x.root at hr
  change x.path ++ d = l at hd
  subst hr hd
  rw [get?_append, get?_append, get]

theorem agrees_symm {a b : Store} {p : Place} (h : PlaceAgrees a b p) : PlaceAgrees b a p :=
  ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩

/-! ## Two executions of one row -/

/-- An access at the place `σ` takes its place to. -/
def onto (σ : Place → Place) (x : Access) : Access := { x with place := σ x.place }

theorem accesses_append (l l' : List RowEvent) :
    RowEvent.accesses (l ++ l') = RowEvent.accesses l ++ RowEvent.accesses l' := by
  simp only [RowEvent.accesses, List.filterMap_append]

theorem accesses_one (a : Access) (v : Option Held) : RowEvent.accesses [.access a v] = [a] := rfl

theorem accesses_ofWrite (a : Access) (p : Place) (v : Held) :
    RowEvent.accesses (RowEvent.ofWrite a p v) = [a] := by
  unfold RowEvent.ofWrite
  split <;> rfl

/-- The access a step of the child's run appends lies in the run's events. -/
theorem mem_of_run {r : StrandReach} {row : Row P} {s s' : Store} {acc added evs : List RowEvent}
    {ctl : Control P} {x : Access} (run : execRow r row s (acc ++ added) = .ok s' evs ctl)
    (here : x ∈ RowEvent.accesses added) : x ∈ RowEvent.accesses evs := by
  obtain ⟨more, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ run
  rw [eq, accesses_append, accesses_append]
  exact List.mem_append_left _ (List.mem_append_right _ here)

theorem defined_exists {x : Access} {s : Store} {hs : List ObjId} (h : x.defined s hs = true) :
    s.placeExists x.place = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

/-- Two executions of one row: the child's (checked for the reserved copy
names, as `CopyNamesApart` gives it) and the starter's, whose reach takes each
place the code names to the place `σ` takes the child's to. A relation `R`
between the stores, indexed by the child's accesses so far, that a read keeps
and that gives at each access of the child's run the value the starter's
reads at the place it stands for, holds at the end, and the two rows take
the same control. -/
theorem rowPair {r₁ r₂ : StrandReach} {σ : Place → Place} {log : List Access}
    {R : List Access → Store → Store → Prop}
    (map : ∀ p : Place, p.outsideCopies = true → p.redirectBy r₂.redirect = σ (p.redirectBy r₁.redirect))
    (reads : ∀ x ∈ log, ∀ L s t, R L s t → s.get? x.place = t.get? (σ x.place))
    (keep : ∀ x ∈ log, ∀ L s t, R L s t → s.placeExists x.place = true →
      t.placeExists (σ x.place) = true → (x.writes = false ∨ x.claim = true) → R (L ++ [x]) s t)
    (puts : ∀ x ∈ log, ∀ L h s t s₀ t₀, R L s t → s.placeExists x.place = true →
      t.placeExists (σ x.place) = true → x.writes = true → s.put x.place h = some s₀ →
      t.put (σ x.place) h = some t₀ → R (L ++ [x]) s₀ t₀)
    (row : Row P) :
    ∀ (a b a' b' : Store) (acc₁ acc₂ evs₁ evs₂ : List RowEvent) (ctl₁ ctl₂ : Control P),
      execRow r₁ row.checkCopyNames a acc₁ = .ok a' evs₁ ctl₁ →
      execRow r₂ row b acc₂ = .ok b' evs₂ ctl₂ →
      (∀ x ∈ RowEvent.accesses evs₁, x ∈ log) →
      RowEvent.accesses acc₂ = (RowEvent.accesses acc₁).map (onto σ) →
      R (RowEvent.accesses acc₁) a b →
      ctl₁ = ctl₂ ∧ R (RowEvent.accesses evs₁) a' b' ∧
        RowEvent.accesses evs₂ = (RowEvent.accesses evs₁).map (onto σ) := by
  induction row with
  | outside why =>
    intro a b a' b' acc₁ acc₂ evs₁ evs₂ ctl₁ ctl₂ left
    simp [Row.checkCopyNames, execRow] at left
  | finish c =>
    intro a b a' b' acc₁ acc₂ evs₁ evs₂ ctl₁ ctl₂ left right _ log rel
    simp only [Row.checkCopyNames] at left
    split at left
    · simp only [execRow, RowResult.ok.injEq] at left right
      obtain ⟨rfl, rfl, rfl⟩ := left
      obtain ⟨rfl, rfl, rfl⟩ := right
      exact ⟨rfl, rel, log⟩
    · simp [execRow] at left
  | read p k ih =>
    intro a b a' b' acc₁ acc₂ evs₁ evs₂ ctl₁ ctl₂ left right within log rel
    simp only [Row.checkCopyNames] at left
    split at left
    case isFalse => simp [execRow] at left
    rename_i plain
    rw [execRow] at left right
    split at left <;> try contradiction
    rename_i v d₁ hv
    split at right <;> try contradiction
    rename_i w d₂ hw
    have mem := within _ (mem_of_run left (by rw [accesses_one]; exact List.mem_singleton_self _))
    have same : v = w := by
      have e := reads _ mem _ _ _ rel
      have hw' : b.get? (σ (p.redirectBy r₁.redirect)) = some w := by rw [← map p plain]; exact hw
      exact Option.some.inj (hv.symm.trans (e.trans hw'))
    subst same
    refine ih v _ _ _ _ _ _ _ _ _ _ left right within ?_ ?_
    · rw [accesses_append, accesses_append, log, accesses_one, accesses_one, List.map_append]
      simp only [onto, map p plain, List.map_cons, List.map_nil]
    · rw [accesses_append, accesses_one]
      exact keep _ mem _ _ _ rel (defined_exists d₁)
        (by rw [← map p plain]; exact defined_exists d₂) (.inl rfl)
  | consume p k mark ih =>
    intro a b a' b' acc₁ acc₂ evs₁ evs₂ ctl₁ ctl₂ left right within log rel
    simp only [Row.checkCopyNames] at left
    split at left
    case isFalse => simp [execRow] at left
    rename_i plain
    rw [execRow] at left right
    split at left <;> try contradiction
    rename_i v a₀ d₁ hv put₁
    split at right <;> try contradiction
    rename_i w b₀ d₂ hw put₂
    have mem := within _ (mem_of_run left (by rw [accesses_one]; exact List.mem_singleton_self _))
    have same : v = w := by
      have e := reads _ mem _ _ _ rel
      have hw' : b.get? (σ (p.redirectBy r₁.redirect)) = some w := by rw [← map p plain]; exact hw
      exact Option.some.inj (hv.symm.trans (e.trans hw'))
    subst same
    refine ih v _ _ _ _ _ _ _ _ _ _ left right within ?_ ?_
    · rw [accesses_append, accesses_append, log, accesses_one, accesses_one, List.map_append]
      simp only [onto, map p plain, List.map_cons, List.map_nil]
    · rw [accesses_append, accesses_one]
      exact puts _ mem _ _ _ _ _ _ rel (defined_exists d₁)
        (by rw [← map p plain]; exact defined_exists d₂) rfl put₁
        (by rw [← map p plain]; exact put₂)
  | write p h next ih =>
    intro a b a' b' acc₁ acc₂ evs₁ evs₂ ctl₁ ctl₂ left right within log rel
    simp only [Row.checkCopyNames] at left
    split at left
    case isFalse => simp [execRow] at left
    rename_i names
    have plain : p.outsideCopies = true := (Bool.and_eq_true_iff.mp names).1
    rw [execRow] at left right
    split at left <;> try contradiction
    rename_i a₀ d₁ put₁
    split at right <;> try contradiction
    rename_i b₀ d₂ put₂
    have mem := within _ (mem_of_run left (by rw [accesses_ofWrite]; exact List.mem_singleton_self _))
    refine ih _ _ _ _ _ _ _ _ _ _ left right within ?_ ?_
    · rw [accesses_append, accesses_append, log, accesses_ofWrite, accesses_ofWrite, List.map_append]
      simp only [onto, map p plain, List.map_cons, List.map_nil]
    · rw [accesses_append, accesses_ofWrite]
      exact puts _ mem _ _ _ _ _ _ rel (defined_exists d₁)
        (by rw [← map p plain]; exact defined_exists d₂) rfl put₁
        (by rw [← map p plain]; exact put₂)
  | claim p update k ih =>
    intro a b a' b' acc₁ acc₂ evs₁ evs₂ ctl₁ ctl₂ left right within log rel
    simp only [Row.checkCopyNames] at left
    split at left
    case isFalse => simp [execRow] at left
    rename_i plain
    rw [execRow] at left right
    split at left <;> try contradiction
    rename_i v d₁ hv
    split at right <;> try contradiction
    rename_i w d₂ hw
    have exists₁ := defined_exists d₁
    have exists₂ : b.placeExists (σ (p.redirectBy r₁.redirect)) = true := by
      rw [← map p plain]; exact defined_exists d₂
    have same : ∀ x : Access, x ∈ log → x.place = p.redirectBy r₁.redirect → v = w := by
      intro x hx hp
      have e := reads _ hx _ _ _ rel
      rw [hp] at e
      have hw' : b.get? (σ (p.redirectBy r₁.redirect)) = some w := by rw [← map p plain]; exact hw
      exact Option.some.inj (hv.symm.trans (e.trans hw'))
    split at right
    · rename_i none₂
      split at left
      · rename_i none₁
        have mem := within _ (mem_of_run left (by rw [accesses_one]; exact List.mem_singleton_self _))
        cases same _ mem rfl
        refine ih v _ _ _ _ _ _ _ _ _ _ left right within ?_ ?_
        · rw [accesses_append, accesses_append, log, accesses_one, accesses_one, List.map_append]
          simp only [onto, map p plain, List.map_cons, List.map_nil]
        · rw [accesses_append, accesses_one]
          exact keep _ mem _ _ _ rel exists₁ exists₂ (.inr rfl)
      · rename_i new₁ some₁
        split at left <;> try contradiction
        rename_i a₀ put₁
        have mem := within _ (mem_of_run left (by rw [accesses_one]; exact List.mem_singleton_self _))
        cases same _ mem rfl
        rw [none₂] at some₁
        cases some₁
    · rename_i new₂ some₂
      split at right <;> try contradiction
      rename_i b₀ put₂
      split at left
      · rename_i none₁
        have mem := within _ (mem_of_run left (by rw [accesses_one]; exact List.mem_singleton_self _))
        cases same _ mem rfl
        rw [none₁] at some₂
        cases some₂
      · rename_i new₁ some₁
        split at left <;> try contradiction
        rename_i a₀ put₁
        have mem := within _ (mem_of_run left (by rw [accesses_one]; exact List.mem_singleton_self _))
        cases same _ mem rfl
        rw [some₁] at some₂
        cases some₂
        refine ih v _ _ _ _ _ _ _ _ _ _ left right within ?_ ?_
        · rw [accesses_append, accesses_append, log, accesses_one, accesses_one, List.map_append]
          simp only [onto, map p plain, List.map_cons, List.map_nil]
        · rw [accesses_append, accesses_one]
          exact puts _ mem _ _ _ _ _ _ rel exists₁ exists₂ rfl put₁
            (by rw [← map p plain]; exact put₂)

end ReplayRows
end Kernel
