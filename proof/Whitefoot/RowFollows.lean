module

public import Whitefoot.RowRuns
public import Whitefoot.Prelude.MapRows
public import Whitefoot.PlaceAccesses

/-!
# The accesses of a row that evaluates a tree (GRAM-13)

`Follows` says that a row which goes on to its control makes only accesses that
`P` admits until it reaches what `R` describes. The functions that build a row
take what the row does next as an argument, so a walk over one of them leaves
the same claim of that argument, whatever it is given.

An atom or a place only reads, but for what a `move` consumes. So where every
read is admitted, as for a place whose storage is not resolved, what is left to
admit is each `move` among its offsets (`MovesTold`, `all_reads`).
-/

@[expose] public section


namespace Kernel.RowRuns

open PlaceWalk (Seen)

section Follows

variable {Q : Type} {I : Store → Prop} {N : Place → Place} {V : Held → Held} {P : Act → Prop}

/-- From a store where `I` holds, a row that goes on to its control reaches `R`
by accesses `P` admits. -/
def Follows (I : Store → Prop) (N : Place → Place) (V : Held → Held) (P : Act → Prop) (row : Row Q) (s : Store)
    (R : Row Q → Store → Prop) : Prop :=
  I s → Ends N V row s → ∃ l r t, Runs N V row s l r t ∧ (∀ x ∈ l, P x) ∧ R r t

variable {R : Row Q → Store → Prop} {s : Store}

theorem Follows.stop {why : String} : Follows I N V P (.outside why) s R := fun _ h => h.stop

theorem Follows.done {row : Row Q} (is : R row s) : Follows I N V P row s R :=
  fun _ _ => ⟨[], row, s, .refl _ _, (fun _ no => nomatch no), is⟩

theorem Follows.given {row : Row Q} (h : I s → Follows I N V P row s R) : Follows I N V P row s R :=
  fun holds => h holds holds

/-- What is followed from any store is from one where `I` holds. -/
theorem Follows.free {row : Row Q} (h : Follows (fun _ => True) N V P row s R) : Follows I N V P row s R :=
  fun _ => h trivial

theorem Follows.read {p : Place} {k : Held → Row Q} (told : P ⟨false, p, s⟩)
    (next : ∀ h, s.get? (N p) = some h → Follows I N V P (k h) s R) : Follows I N V P (.read p k) s R := by
  intro holds h
  obtain ⟨_, _, _, run⟩ := h
  cases run with
  | read got rest =>
    obtain ⟨l, r, t, run, each, is⟩ := next _ got holds ⟨_, _, _, rest⟩
    exact ⟨_, r, t, .read got run, List.forall_mem_cons.mpr ⟨told, each⟩, is⟩

theorem Follows.consume {p : Place} {k : Held → Row Q} {mark : Bool} (told : P ⟨true, p, s⟩)
    (kept : ∀ t, I s → s.put (N p) none = some t → I t)
    (next : ∀ h t, s.get? (N p) = some h → s.put (N p) none = some t → Follows I N V P (k h) t R) :
    Follows I N V P (.consume p k mark) s R := by
  intro holds h
  obtain ⟨_, _, _, run⟩ := h
  cases run with
  | consume got put rest =>
    obtain ⟨l, r, t, run, each, is⟩ := next _ _ got put (kept _ holds put) ⟨_, _, _, rest⟩
    exact ⟨_, r, t, .consume got put run, List.forall_mem_cons.mpr ⟨told, each⟩, is⟩

theorem Follows.write {p : Place} {v : Held} {k : Row Q} (told : P ⟨true, p, s⟩)
    (kept : ∀ t, I s → s.put (N p) (some (V v)) = some t → I t)
    (next : ∀ t, s.put (N p) (some (V v)) = some t → Follows I N V P k t R) :
    Follows I N V P (.write p v k) s R := by
  intro holds h
  obtain ⟨_, _, _, run⟩ := h
  cases run with
  | write put rest =>
    obtain ⟨l, r, t, run, each, is⟩ := next _ put (kept _ holds put) ⟨_, _, _, rest⟩
    exact ⟨_, r, t, .write put run, List.forall_mem_cons.mpr ⟨told, each⟩, is⟩

theorem Follows.goes {row : Row Q} (h : PlaceWalk.Goes (fun p => s.get? (N p)) row → Follows I N V P row s R) :
    Follows I N V P row s R := fun holds ends => h ends.goes holds ends

/-- After some of its reads the row follows as what is left of it does. -/
theorem Follows.seen {row next : Row Q} {ps : List Place} (seen : Seen (fun p => s.get? (N p)) row ps next)
    (told : ∀ p ∈ ps, P ⟨false, p, s⟩) (rest : Follows I N V P next s R) : Follows I N V P row s R := by
  intro holds h
  have first : Runs N V row s (ps.map fun p => ⟨false, p, s⟩) next s := seen_runs seen
  obtain ⟨l, r, t, run, each, is⟩ := rest holds (h.rest first)
  refine ⟨_, r, t, first.trans run, fun x mem => ?_, is⟩
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨p, from_, rfl⟩ := List.mem_map.mp mem
    exact told p from_
  · exact each x mem

theorem Follows.mono {row : Row Q} {P' : Act → Prop} (h : Follows I N V P row s R) (sub : ∀ x, P x → P' x) :
    Follows I N V P' row s R := by
  intro holds ends
  obtain ⟨l, r, t, run, each, is⟩ := h holds ends
  exact ⟨l, r, t, run, fun x mem => sub x (each x mem), is⟩

/-- **Every access of an executed row is admitted**, where the row is followed
to its control. -/
theorem Follows.all {row : Row Q} {t : Store} {m : List Act} {c : Control Q}
    (h : Follows I N V P row s fun r _ => ∃ d, r = .finish d) (holds : I s)
    (all : Runs N V row s m (.finish c) t) : ∀ x ∈ m, P x := by
  obtain ⟨l, r, u, run, each, d, rfl⟩ := h holds ⟨_, _, _, all⟩
  obtain ⟨more, rfl, rest⟩ := run.split all
  cases rest
  rw [List.append_nil]
  exact each

/-- The row has come to its control. -/
abbrev Ended : Row Q → Store → Prop := fun r _ => ∃ d, r = .finish d

/-- A row is followed to its control where every access is admitted. -/
theorem Follows.every {row : Row Q} (all : ∀ x, P x) : Follows I N V P row s Ended := by
  intro _ ends
  obtain ⟨l, c, t, run⟩ := ends
  exact ⟨l, _, t, run, fun x _ => all x, c, rfl⟩

end Follows

/-! ## The trees a row evaluates -/

/-- An atom that the step evaluates. -/
inductive Evaluates (s : Tree) : Tree → Prop
  | index {o : Tok} {a : Tree} {more : List Tree} (kids : s.kids = .leaf o :: a :: more) : Evaluates s a
  | low {lo hi : Tree} (ends : rangeEnds? s = some (lo, hi)) : Evaluates s lo
  | high {lo hi : Tree} (ends : rangeEnds? s = some (lo, hi)) : Evaluates s hi

/-- The place an atom moves, borrows or reads. -/
inductive PlaceOf (a : Tree) : Tree → Prop
  | moved {o : Tok} {q : Tree} (kids : a.kids = [.leaf o, q]) : PlaceOf a q
  | borrowed {b q : Tree} (kids : a.kids = [.node "borrow_expr" [b, q]]) : PlaceOf a q
  | read {q : Tree} (kids : a.kids = [q]) : PlaceOf a q

/-- An atom that the steps of the place evaluate, or that one of theirs does. -/
inductive Below : Tree → Tree → Prop
  | step {t s a : Tree} (mem : s ∈ t.kids) (by_ : Evaluates s a) : Below t a
  | deep {t a q b : Tree} (by_ : Below t a) (of : PlaceOf a q) (inner : Below q b) : Below t b

theorem Below.more {t u a : Tree} (h : Below t a) (sub : ∀ s ∈ t.kids, s ∈ u.kids) : Below u a := by
  induction h with
  | step mem by_ => exact .step (sub _ mem) by_
  | deep _ of inner ih _ => exact .deep (ih sub) of inner

section Trees

variable {act : ActId} {scope : List (String × String)} {P : Act → Prop}

/-- What the atom consumes, if it is a `move`, is admitted: it is anything, or
the whole binding that the atom names. -/
def MovesTold (P : Act → Prop) (act : ActId) (scope : List (String × String)) (a : Tree) : Prop :=
  ∀ o q, a.kids = [.leaf o, q] → (∀ d s, P ⟨true, d, s⟩) ∨
    ∃ y r, q.kids = [.node "pbase" [.leaf y]] ∧ List.lookup y.text scope = some r ∧
      ∀ s, P ⟨true, Place.binding act r, s⟩

/-- The same of every atom that the steps of the place evaluate. -/
def OffsetsTold (P : Act → Prop) (act : ActId) (scope : List (String × String)) (q : Tree) : Prop :=
  ∀ a, Below q a → MovesTold P act scope a

/-- The same of the atom and of those its place evaluates. -/
structure AtomTold (P : Act → Prop) (act : ActId) (scope : List (String × String)) (a : Tree) : Prop where
  own : MovesTold P act scope a
  place : ∀ q, PlaceOf a q → OffsetsTold P act scope q

theorem OffsetsTold.atom {q s a : Tree} (h : OffsetsTold P act scope q) (mem : s ∈ q.kids) (by_ : Evaluates s a) :
    AtomTold P act scope a :=
  ⟨h a (.step mem by_), fun _ of b inner => h b (.deep (.step mem by_) of inner)⟩

theorem OffsetsTold.less {q u : Tree} (h : OffsetsTold P act scope q) (sub : ∀ s ∈ u.kids, s ∈ q.kids) :
    OffsetsTold P act scope u := fun a below => h a (below.more sub)

/-- The places and atoms that the run is formed of. -/
theorem run_trees {p : Tree} {run : RunBorrow} (is : runBorrow? p = some run) :
    (∀ s ∈ (run.holder.getD run.base).kids, s ∈ p.kids) ∧
      ∃ s ∈ p.kids, rangeEnds? s = some (run.lo, run.hi) ∧ run.step = s := by
  unfold runBorrow? at is
  obtain ⟨last, at_, is⟩ := Option.bind_eq_some_iff.mp is
  split at is
  · rename_i o lo rest kids
    obtain ⟨tail, found, is⟩ := Option.bind_eq_some_iff.mp is
    split at is
    · rename_i b hi
      cases is
      refine ⟨?_, last, List.mem_of_getLast? at_, ?_, rfl⟩
      · intro s mem
        dsimp only at mem
        split at mem
        · exact List.dropLast_subset _ (List.dropLast_subset _ mem)
        · exact List.dropLast_subset _ mem
      · unfold rangeEnds?
        rw [kids]
        dsimp only
        rw [found]
    · cases is
  · cases is

theorem named_trees {p b s : Tree} (is : namedLast? p = some (b, s)) : ∀ s ∈ b.kids, s ∈ p.kids := by
  unfold namedLast? at is
  split at is
  · split at is
    · cases is
      exact fun _ mem => List.dropLast_subset _ mem
    · cases is
  · cases is

theorem measured_trees {prm : RowParams} {src : Source} {p b : Tree} {how : MeasureRead}
    (is : measured? prm src p = some (b, how)) : ∀ s ∈ b.kids, s ∈ p.kids := by
  unfold measured? at is
  obtain ⟨⟨b', s⟩, last, is⟩ := Option.bind_eq_some_iff.mp is
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp is
  cases eq
  exact named_trees last

theorem holder_trees {p b : Tree} (is : referentHolder? p = some b) : ∀ s ∈ b.kids, s ∈ p.kids := by
  unfold referentHolder? at is
  split at is
  · cases is
    exact fun _ mem => List.dropLast_subset _ mem
  · cases is

theorem entries_trees {key : Tree → Option KeyOffset} {p m set : Tree} (is : entriesBorrow? key p = some (m, set)) :
    (∀ s ∈ m.kids, s ∈ p.kids) ∧ ∃ s ∈ p.kids, ∃ a, Evaluates s a ∧ PlaceOf a set := by
  unfold entriesBorrow? at is
  obtain ⟨⟨m', s, q⟩, placed, is⟩ := Option.bind_eq_some_iff.mp is
  dsimp only at is
  split at is
  · cases is
    unfold placedLast? at placed
    split at placed
    · rename_i last at_
      split at placed
      · rename_i kids
        cases placed
        exact ⟨fun _ mem => List.dropLast_subset _ mem, _, List.mem_of_getLast? at_, _, .index kids, .read rfl⟩
      · cases placed
    · cases placed
  · cases is

private theorem guard_bind {A : Type} {c : Prop} [Decidable c] {k : Unit → Option A} {x : A}
    (h : (guard c : Option Unit).bind k = some x) : k () = some x := by
  by_cases yes : c
  · simpa [guard, yes] using h
  · have h : (guard c : Option Unit).bind k = some x := h
    rw [guard, ite_eq_right yes] at h
    cases h

theorem descriptor_trees {cells : Tree → Option SelectorCells} {p : Tree} {d : DescriptorBorrow}
    (chosen : descriptorBorrow? cells p = some d) :
    (∀ s ∈ d.base.kids, s ∈ p.kids) ∧ ∀ a, d.index = some a → ∃ s ∈ p.kids, Evaluates s a := by
  unfold descriptorBorrow? at chosen
  obtain ⟨last, at_, chosen⟩ := Option.bind_eq_some_iff.mp chosen
  dsimp only at chosen
  split at chosen
  · have chosen := guard_bind chosen
    obtain ⟨_, _, chosen⟩ := Option.bind_eq_some_iff.mp chosen
    have chosen := guard_bind chosen
    cases chosen
    exact ⟨fun _ mem => List.dropLast_subset _ mem, fun _ no => nomatch no⟩
  · rename_i kids
    have chosen := guard_bind chosen
    split at chosen
    · cases chosen
      exact ⟨fun _ mem => List.dropLast_subset _ mem,
        fun _ is => ⟨last, List.mem_of_getLast? at_, by cases is; exact .index kids⟩⟩
    · obtain ⟨pages, above, chosen⟩ := Option.bind_eq_some_iff.mp chosen
      split at chosen
      · have chosen := guard_bind chosen
        obtain ⟨_, _, chosen⟩ := Option.bind_eq_some_iff.mp chosen
        have chosen := guard_bind chosen
        cases chosen
        exact ⟨fun _ mem => List.dropLast_subset _ (List.dropLast_subset _ mem),
          fun _ is => ⟨last, List.mem_of_getLast? at_, by cases is; exact .index kids⟩⟩
      · cases chosen
  · cases chosen

end Trees

/-! ## Rows that only read -/

section Reads

variable {Q : Type} {I : Store → Prop} {N : Place → Place} {V : Held → Held} {P : Act → Prop}
  {R : Row Q → Store → Prop} {s : Store}
  (reads : ∀ d s, P ⟨false, d, s⟩)

include reads

theorem follows_run {sub? : Option Subscript} {base lo hi : Held} {k : Held → Row Q}
    (next : ∀ h, Follows I N V P (k h) s R) : Follows I N V P (withRun sub? base lo hi k) s R := by
  unfold withRun
  repeat' first
    | exact .stop
    | exact next _
    | (refine .read (reads _ _) fun _ _ => ?_)
    | split

theorem follows_slot {sub : Subscript} {p : Place} {i : Nat} {k : Place → Row Q}
    (next : ∀ q, Follows I N V P (k q) s R) : Follows I N V P (withSlot sub p i k) s R := by
  unfold withSlot
  repeat' first
    | exact .stop
    | exact next _
    | (refine .read (reads _ _) fun _ _ => ?_)
    | split

omit reads in
theorem follows_count {k : Held → Row Q} (next : ∀ h, Follows I N V P (k h) s R) (h : Held) :
    Follows I N V P (withCount k h) s R := by
  unfold withCount
  split
  · exact next _
  · exact .stop

omit reads in
theorem follows_length {k : Place → List Place → Row Q} (next : ∀ p ks, Follows I N V P (k p ks) s R) (h : Held) :
    Follows I N V P (withEntriesLength k h) s R := by
  unfold withEntriesLength
  split
  · exact next _ _
  · exact .stop

theorem follows_base {held : Bool} {p : KeyedPlace} {k : Held → Row Q} (next : ∀ h, Follows I N V P (k h) s R) :
    Follows I N V P (withRunBase held p k) s R := by
  unfold withRunBase
  split
  · exact .read (reads _ _) fun _ _ => next _
  · exact next _

theorem follows_descriptor {d : DescriptorBorrow} {q : KeyedPlace} {i : Held} {k : Held → Row Q}
    (next : ∀ h, Follows I N V P (k h) s R) : Follows I N V P (withDescriptor d q i k) s R := by
  unfold withDescriptor
  split
  · exact .stop
  · refine .read (reads _ _) fun _ _ => ?_
    split
    · exact .stop
    · exact follows_run reads next

theorem follows_key {ps : List Place} {k : Prelude.MapKey → Row Q} (next : ∀ key, Follows I N V P (k key) s R) :
    Follows I N V P (Row.readKeyBytes ps k) s R := by
  induction ps generalizing k with
  | nil => exact next _
  | cons p ps ih =>
    unfold Row.readKeyBytes
    refine .read (reads _ _) fun _ _ => ?_
    split
    · split
      · exact ih fun _ => next _
      · exact .stop
    · exact .stop

theorem follows_entries {m set : Held} {k : Held → Row Q} (next : ∀ h, Follows I N V P (k h) s R) :
    Follows I N V P (Row.mapEntries m set k) s R := by
  unfold Row.mapEntries Row.readKeySet
  split
  · refine .read (reads _ _) fun _ _ => ?_
    split
    · split
      · exact next _
      · exact .stop
    · exact .stop
  · exact .stop

end Reads

/-! ## The walk over an atom and a place -/

section Walk

variable (I : Store → Prop) (N : Place → Place) (V : Held → Held) (P : Act → Prop) (prm : RowParams) (src : Source)
  (act : ActId) (scope : List (String × String))

/-- What is claimed of each function that builds the row of an atom or a place,
at one depth. -/
structure AllReads (Q : Type) (n : Nat) : Prop where
  atom : ∀ {a : Tree} {k : Held → Row Q} {s : Store} {R : Row Q → Store → Prop}, AtomTold P act scope a →
    (∀ h t, Follows I N V P (k h) t R) → Follows I N V P (withAtom prm src act scope n a k) s R
  run : ∀ {b : RunBorrow} {k : Held → Row Q} {s : Store} {R : Row Q → Store → Prop},
    OffsetsTold P act scope (b.holder.getD b.base) → AtomTold P act scope b.lo → AtomTold P act scope b.hi →
    (∀ h t, Follows I N V P (k h) t R) → Follows I N V P (withRunOf prm src act scope n b k) s R
  place : ∀ {q : Tree} {k : KeyedPlace → Row Q} {s : Store} {R : Row Q → Store → Prop}, OffsetsTold P act scope q →
    (∀ h t, Follows I N V P (k h) t R) → Follows I N V P (withPlace prm src act scope n q k) s R
  steps : ∀ {p : KeyedPlace} {ss : List Tree} {k : KeyedPlace → Row Q} {s : Store} {R : Row Q → Store → Prop},
    (∀ e ∈ ss, ∀ a, Evaluates e a → AtomTold P act scope a) →
    (∀ h t, Follows I N V P (k h) t R) → Follows I N V P (withSteps prm src act scope n p ss k) s R
  range : ∀ {b : Held} {e : Tree} {ss : List Tree} {k : KeyedPlace → Row Q} {s : Store} {R : Row Q → Store → Prop},
    (∀ e' ∈ e :: ss, ∀ a, Evaluates e' a → AtomTold P act scope a) →
    (∀ h t, Follows I N V P (k h) t R) → Follows I N V P (withRangeStep prm src act scope n b e ss k) s R
  element : ∀ {b : Held} {ss : List Tree} {k : KeyedPlace → Row Q} {s : Store} {R : Row Q → Store → Prop},
    (∀ e ∈ ss, ∀ a, Evaluates e a → AtomTold P act scope a) →
    (∀ h t, Follows I N V P (k h) t R) → Follows I N V P (withElement prm src act scope n b ss k) s R

variable {I N V P prm src act scope} {Q : Type}

/-- The place of a whole binding evaluates nothing. -/
theorem follows_whole {q : Tree} {y : Tok} {r : String} (kids : q.kids = [.node "pbase" [.leaf y]])
    (found : List.lookup y.text scope = some r) {n : Nat} {k : KeyedPlace → Row Q} {s : Store}
    {R : Row Q → Store → Prop} (next : Follows I N V P (k { place := Place.binding act r }) s R) :
    Follows I N V P (withPlace prm src act scope n q k) s R := by
  cases n with
  | zero =>
    rw [withPlace]
    exact .stop
  | succ n =>
    rw [withPlace]
    simp only [kids, found]
    cases n with
    | zero =>
      rw [withSteps]
      exact .stop
    | succ n =>
      rw [withSteps]
      exact next

variable (reads : ∀ d s, P ⟨false, d, s⟩) (keep : ∀ s p t, I s → s.put (N p) none = some t → I t)

include reads

include keep in
private theorem atom_succ {n : Nat} (ih : AllReads I N V P prm src act scope Q n) {a : Tree} {k : Held → Row Q}
    {s : Store} {R : Row Q → Store → Prop} (ok : AtomTold P act scope a)
    (next : ∀ h t, Follows I N V P (k h) t R) : Follows I N V P (withAtom prm src act scope (n + 1) a k) s R := by
  rw [withAtom]
  split
  · split
    · exact next _ _
    · exact .stop
  · rename_i o q kids
    rcases ok.own o q kids with any | ⟨y, r, whole, found, told⟩
    · exact ih.place (ok.place q (.moved kids)) fun _ _ => 
        .consume (any _ _) (fun _ => keep _ _ _) fun _ _ _ _ => next _ _
    · exact follows_whole whole found (.consume (told _) (fun _ => keep _ _ _) fun _ _ _ _ => next _ _)
  · rename_i b q kids
    have all := ok.place q (.borrowed kids)
    split
    · rename_i run is
      obtain ⟨base, e, mem, ends, _⟩ := run_trees is
      exact ih.run (all.less base) (all.atom mem (.low ends)) (all.atom mem (.high ends)) next
    · split
      · rename_i m set is
        obtain ⟨map, e, mem, a', by_, of⟩ := entries_trees is
        exact ih.place (all.less map) fun _ _ => ih.place ((all.atom mem by_).place _ of) fun _ _ =>
          follows_entries reads fun _ => next _ _
      · split
        · rename_i m is
          split
          · rename_i holder held
            exact ih.place ((all.less (measured_trees is)).less (holder_trees held)) fun _ _ =>
              .read (reads _ _) fun _ _ => follows_length (fun _ _ => next _ _) _
          · exact .stop
        · split
          · rename_i d is
            obtain ⟨base, index⟩ := descriptor_trees is
            refine ih.place (all.less base) fun _ _ => ?_
            split
            · rename_i i at_
              obtain ⟨e, mem, by_⟩ := index i at_
              exact ih.atom (all.atom mem by_) fun _ _ => follows_descriptor reads fun _ => next _ _
            · exact follows_descriptor reads fun _ => next _ _
          · exact ih.place all fun _ _ => next _ _
  · rename_i q _ _ kids
    have all := ok.place q (.read kids)
    split
    · rename_i is
      exact ih.place (all.less (measured_trees is)) fun _ _ => next _ _
    · rename_i is
      exact ih.place (all.less (measured_trees is)) fun _ _ => .read (reads _ _) fun _ _ => next _ _
    · rename_i m is
      have base := all.less (measured_trees is)
      split
      · rename_i run ran
        obtain ⟨below, e, mem, ends, _⟩ := run_trees ran
        exact ih.run (base.less below) (base.atom mem (.low ends)) (base.atom mem (.high ends)) fun _ _ =>
          follows_count (fun _ => next _ _) _
      · split
        · rename_i holder held
          exact ih.place (base.less (holder_trees held)) fun _ _ => .read (reads _ _) fun _ _ =>
            follows_count (fun _ => next _ _) _
        · exact .stop
    · rename_i m is
      have base := all.less (measured_trees is)
      split
      · rename_i holder held
        exact ih.place (base.less (holder_trees held)) fun _ _ => .read (reads _ _) fun _ _ =>
          follows_length (fun _ _ => .read (reads _ _) fun _ _ => next _ _) _
      · exact .stop
    · exact ih.place all fun _ _ => .read (reads _ _) fun _ _ => next _ _
  · exact .stop

private theorem run_succ {n : Nat} (ih : AllReads I N V P prm src act scope Q n) {b : RunBorrow} {k : Held → Row Q}
    {s : Store} {R : Row Q → Store → Prop} (base : OffsetsTold P act scope (b.holder.getD b.base))
    (lo : AtomTold P act scope b.lo) (hi : AtomTold P act scope b.hi) (next : ∀ h t, Follows I N V P (k h) t R) :
    Follows I N V P (withRunOf prm src act scope (n + 1) b k) s R := by
  rw [withRunOf]
  exact ih.place base fun _ _ => follows_base reads fun _ => ih.atom lo fun _ _ => ih.atom hi fun _ _ =>
    follows_run reads fun _ => next _ _

omit reads in
private theorem place_succ {n : Nat} (ih : AllReads I N V P prm src act scope Q n) {q : Tree} {k : KeyedPlace → Row Q}
    {s : Store} {R : Row Q → Store → Prop} (ok : OffsetsTold P act scope q)
    (next : ∀ h t, Follows I N V P (k h) t R) : Follows I N V P (withPlace prm src act scope (n + 1) q k) s R := by
  rw [withPlace]
  split
  · rename_i y steps kids
    split
    · exact ih.steps (fun e mem _ by_ => ok.atom (by rw [kids]; exact List.mem_cons_of_mem _ mem) by_) next
    · exact .stop
  · exact .stop

private theorem steps_succ {n : Nat} (ih : AllReads I N V P prm src act scope Q n) {p : KeyedPlace} {ss : List Tree}
    {k : KeyedPlace → Row Q} {s : Store} {R : Row Q → Store → Prop}
    (ok : ∀ e ∈ ss, ∀ a, Evaluates e a → AtomTold P act scope a) (next : ∀ h t, Follows I N V P (k h) t R) :
    Follows I N V P (withSteps prm src act scope (n + 1) p ss k) s R := by
  cases ss with
  | nil =>
    rw [withSteps]
    exact next _ _
  | cons e rest =>
    have later : ∀ e' ∈ rest, ∀ a, Evaluates e' a → AtomTold P act scope a :=
      fun e' mem => ok e' (List.mem_cons_of_mem _ mem)
    rw [withSteps]
    split
    · split
      · exact ih.steps later next
      · exact .stop
    · split
      · exact ih.steps later next
      · exact .stop
    · refine .read (reads _ _) fun h _ => ?_
      split
      · split
        · exact ih.steps later next
        · exact .stop
      · split
        · exact ih.range later next
        · exact ih.element later next
      · exact .stop
      · exact .stop
    · rename_i o a more _ _ kids
      split
      · exact ih.range ok next
      · have atom := ok e List.mem_cons_self a (.index kids)
        split
        · refine ih.atom atom fun _ _ => ?_
          split
          · split
            · exact follows_slot reads fun _ => ih.steps later next
            · exact .stop
          · exact .stop
        · refine ih.atom atom fun _ _ => ?_
          split
          · exact follows_key reads fun _ => ih.steps later next
          · exact .stop
        · exact .stop
    · exact .stop

private theorem range_succ {n : Nat} (ih : AllReads I N V P prm src act scope Q n) {b : Held} {e : Tree}
    {ss : List Tree} {k : KeyedPlace → Row Q} {s : Store} {R : Row Q → Store → Prop}
    (ok : ∀ e' ∈ e :: ss, ∀ a, Evaluates e' a → AtomTold P act scope a) (next : ∀ h t, Follows I N V P (k h) t R) :
    Follows I N V P (withRangeStep prm src act scope (n + 1) b e ss k) s R := by
  rw [withRangeStep]
  split
  · rename_i lo hi ends
    exact ih.atom (ok e List.mem_cons_self _ (.low ends)) fun _ _ =>
      ih.atom (ok e List.mem_cons_self _ (.high ends)) fun _ _ => follows_run reads fun _ =>
        ih.element (fun e' mem => ok e' (List.mem_cons_of_mem _ mem)) next
  · exact .stop

omit reads in
private theorem element_succ {n : Nat} (ih : AllReads I N V P prm src act scope Q n) {b : Held} {ss : List Tree}
    {k : KeyedPlace → Row Q} {s : Store} {R : Row Q → Store → Prop}
    (ok : ∀ e ∈ ss, ∀ a, Evaluates e a → AtomTold P act scope a) (next : ∀ h t, Follows I N V P (k h) t R) :
    Follows I N V P (withElement prm src act scope (n + 1) b ss k) s R := by
  cases ss with
  | nil =>
    rw [withElement]
    exact .stop
  | cons e rest =>
    rw [withElement]
    split
    · rename_i o a tail kids
      split
      · exact .stop
      · split
        · exact .stop
        · refine ih.atom (ok e List.mem_cons_self a (.index kids)) fun _ _ => ?_
          split
          · split
            · exact ih.steps (fun e' mem => ok e' (List.mem_cons_of_mem _ mem)) next
            · exact .stop
          · exact .stop
    · exact .stop

include keep in
/-- **Where every read is admitted, so is every access of an atom and of a
place**, if what each `move` among them consumes is. -/
theorem all_reads (n : Nat) : AllReads I N V P prm src act scope Q n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _
      rw [withAtom]
      exact .stop
    · intro _ _ _ _ _ _ _ _
      rw [withRunOf]
      exact .stop
    · intro _ _ _ _ _ _
      rw [withPlace]
      exact .stop
    · intro _ _ _ _ _ _ _
      rw [withSteps]
      exact .stop
    · intro _ _ _ _ _ _ _ _
      rw [withRangeStep]
      exact .stop
    · intro _ _ _ _ _ _ _
      rw [withElement]
      exact .stop
  | succ n ih =>
    exact ⟨atom_succ reads keep ih, run_succ reads ih, place_succ ih, steps_succ reads ih, range_succ reads ih,
      element_succ ih⟩

end Walk

#print axioms Follows.all
#print axioms all_reads

end Kernel.RowRuns
