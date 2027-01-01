module

public import Whitefoot.ConcurrencyProof.VariedStep
public import Whitefoot.ConcurrencyProof.StepWalk
public import Whitefoot.StepCongr
public import Whitefoot.OwnProofs.Common
public import Whitefoot.OwnProofs.KeptReferences

/-!
# A step with kept references beside the store

A step without window records is the same step with references added
that finished iterations left (`step`): it makes the same events and
leaves the same references, but for those whose name it binds again or whose
activation it ends.

No condition on what the step reads is asked. A kept name holds nothing in the
first machine, and the step is taken there, so it reads no such name. It may
write one, which binds it again, and then the old reference goes in both. What
is compared is therefore only a step the first machine takes, as in
`ConcurrencyProof/VariedStep.lean`; `StepCongr.lean` compares two stores that
hold the same.

A step also looks at whole activations: it asks of one that returns or is
dropped whether it holds anything to release, and ends the scopes of its
bindings. A kept reference has nothing to release, and its scope has ended.
-/

@[expose] public section


namespace Kernel.KeptSteps

open FrameStep
open FrameReads (Reads reads_of_root)
open InOrder (Kept)

variable {C P : Type} {k₀ k : Kept} {B : Root → Bool} {s t : Store} {D E : List Root}

/-! ## Names out of scope -/

/-- The names out of scope after events. -/
abbrev notes (es : List EvKind) (rs : List Root) : List Root := es.foldl Machine.noteBindingEvent rs

/-- Whether an event binds a name again. -/
def binds (r : Root) : EvKind → Bool
  | .access a => a.kind == .write && a.place.path.isEmpty && a.place.root == r
  | .refBind x _ _ => x == r
  | _ => false

/-- Whether one of the events does. -/
def rebinds (es : List EvKind) (r : Root) : Bool := es.any (binds r)

theorem mem_note {r : Root} {e : EvKind} {q : Prop} (h : r ∈ E ↔ r ∈ D ∨ q) :
    r ∈ Machine.noteBindingEvent E e ↔ r ∈ Machine.noteBindingEvent D e ∨ (q ∧ binds r e = false) := by
  cases e with
  | scopeEnd rs =>
    rw [FrameReads.mem_scopeEnd, FrameReads.mem_scopeEnd, h]
    constructor
    · rintro ((a | b) | c)
      · exact .inl (.inl a)
      · exact .inr ⟨b, rfl⟩
      · exact .inl (.inr c)
    · rintro ((a | c) | b)
      · exact .inl (.inl a)
      · exact .inr c
      · exact .inl (.inr b.1)
  | access a =>
    by_cases w : (a.kind == .write && a.place.path.isEmpty) = true
    · have one : ∀ l, Machine.noteBindingEvent l (.access a) = l.filter (· != a.place.root) := fun l => by
        simp only [Machine.noteBindingEvent, w, ↓reduceIte]
      have two : binds r (.access a) = (a.place.root == r) := by simp only [binds, w, Bool.true_and]
      rw [one, one, List.mem_filter, List.mem_filter, h, two]
      constructor
      · rintro ⟨a | b, ne⟩
        · exact .inl ⟨a, ne⟩
        · exact .inr ⟨b, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp ne).symm⟩
      · rintro (⟨a, ne⟩ | ⟨b, ne⟩)
        · exact ⟨.inl a, ne⟩
        · exact ⟨.inr b, bne_iff_ne.mpr (beq_eq_false_iff_ne.mp ne).symm⟩
    · have no := Bool.eq_false_iff.mpr w
      have one : ∀ l, Machine.noteBindingEvent l (.access a) = l := fun l => by
        simp only [Machine.noteBindingEvent, no, Bool.false_eq_true, ↓reduceIte]
      have two : binds r (.access a) = false := by simp only [binds, no, Bool.false_and]
      rw [one, one, h]
      exact ⟨fun m => m.imp id fun b => ⟨b, two⟩, fun m => m.imp id (·.1)⟩
  | refBind x ts b =>
    have one : ∀ l, Machine.noteBindingEvent l (.refBind x ts b) = l.filter (· != x) := fun _ => rfl
    have two : binds r (.refBind x ts b) = (x == r) := rfl
    rw [one, one, List.mem_filter, List.mem_filter, h, two]
    constructor
    · rintro ⟨a | b, ne⟩
      · exact .inl ⟨a, ne⟩
      · exact .inr ⟨b, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp ne).symm⟩
    · rintro (⟨a, ne⟩ | ⟨b, ne⟩)
      · exact ⟨.inl a, ne⟩
      · exact ⟨.inr b, bne_iff_ne.mpr (beq_eq_false_iff_ne.mp ne).symm⟩
  | _ => exact ⟨fun m => (h.mp m).imp id fun b => ⟨b, rfl⟩, fun m => h.mpr (m.imp id (·.1))⟩

theorem mem_notes {r : Root} : ∀ (es : List EvKind) {D E : List Root} {q : Prop}, (r ∈ E ↔ r ∈ D ∨ q) →
    (r ∈ notes es E ↔ r ∈ notes es D ∨ (q ∧ rebinds es r = false))
  | [], _, _, _, h => ⟨fun m => (h.mp m).imp id fun b => ⟨b, rfl⟩, fun m => h.mpr (m.imp id (·.1))⟩
  | e :: es, _, _, _, h => by
    refine (mem_notes es (mem_note (e := e) h)).trans (or_congr Iff.rfl ?_)
    simp only [rebinds, List.any_cons, Bool.or_eq_false_iff, and_assoc]

theorem rebinds_none {es : List EvKind} {r : Root} (no : ∀ e ∈ es, binds r e = false) : rebinds es r = false :=
  List.any_eq_false.mpr fun e mem => by rw [no e mem]; exact Bool.false_ne_true

/-- A read or a consumption binds no name. -/
theorem rebinds_access {a : Access} (r : Root) (no : (a.kind == .write) = false) : rebinds [.access a] r = false := by
  simp [rebinds, binds, no]

theorem rebinds_read (p : Place) (es : List EvKind) (r : Root) :
    rebinds (.access { kind := .read, place := p } :: es) r = rebinds es r := by
  simp [rebinds, binds]

theorem rebinds_ofWrite (a : Access) (v : Held) (r : Root) (w : a.kind = .write) :
    rebinds (EvKind.ofWrite a a.place v) r = (a.place.path.isEmpty && (some v).isSome && a.place.root == r) := by
  cases hp : a.place.path with
  | nil =>
    cases ht : v.targets <;>
      simp [EvKind.ofWrite, RowEvent.ofWrite, RowEvent.toEvKind, rebinds, binds, w, hp, ht]
  | cons i is => simp [EvKind.ofWrite, RowEvent.ofWrite, RowEvent.toEvKind, rebinds, binds, w, hp]

theorem rebinds_bindEvents {act : ActId} {args : List (String × Held)} {r : Root} (ne : ∀ n, r ≠ .binding act n) :
    rebinds (bindEvents act args) r = false := by
  refine rebinds_none fun e mem => ?_
  obtain ⟨⟨n, v⟩, _, eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨ts, _, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact beq_eq_false_iff_ne.mpr (ne n).symm

theorem rebinds_end {m : Machine P} {act : ActId} (r : Root) : rebinds (activationEnd m act) r = false :=
  rebinds_none fun e mem => by
    obtain ⟨_, rfl⟩ := activationEnd_scope mem
    rfl

/-! ## Two stores -/

/-- What is asked of `k` beside the store `s`: it is part of `k₀`; `D` and `E`
are the names out of scope without it and with it; the scope of each kept
reference has ended; no name of it has been bound again, which `B` tells; and its
names hold nothing in `s` though they exist. -/
structure Extra (k₀ k : Kept) (B : Root → Bool) (s : Store) (D E : List Root) : Prop where
  roots : k.roots.Sublist k₀.roots
  ended : ∀ r ∈ k.ended, r ∈ k₀.ended
  unbound : ∀ r ∈ k.ended, B r = false
  mem : ∀ r, r ∈ E ↔ r ∈ D ∨ r ∈ k.ended
  over : ∀ x ∈ k.roots, x.1 ∈ k.ended
  free : ∀ r ∈ k.ended, s.root? r = none
  exist : ∀ r ∈ k.ended, s.rootExists r = true

theorem exists_store (k : Kept) (s : Store) (r : Root) : (k.store s).rootExists r = s.rootExists r := by
  cases r <;> rfl

theorem reads_live (k : Kept) {p : Place} (live : s.root? p.root ≠ none) : Reads (k.store s) s p := by
  obtain ⟨v, found⟩ := Option.ne_none_iff_exists'.mp live
  refine reads_of_root ?_ (exists_store k s p.root)
  rw [Kept.root?_store, found]
  rfl

theorem reads_away (k : Kept) {p : Place} (away : ∀ x ∈ k.roots, x.1 ≠ p.root) : Reads (k.store s) s p := by
  refine reads_of_root ?_ (exists_store k s p.root)
  have none_ : k.root? p.root = none :=
    Option.map_eq_none_iff.mpr (List.find?_eq_none.mpr fun x mem => by simpa using away x mem)
  rw [Kept.root?_store, none_, Option.or_none]

theorem live_of_get {p : Place} {v : Held} (h : s.get? p = some v) : s.root? p.root ≠ none := by
  intro none_
  cases hp : p.path <;> simp [Store.get?, none_, hp] at h

theorem live_of_exists {p : Place} (there : s.placeExists p = true) (path : p.path ≠ []) :
    s.root? p.root ≠ none := by
  simp only [Store.placeExists, Bool.and_eq_true] at there
  have first := List.all_eq_true.mp there.1.2 0 (List.mem_range.mpr (List.length_pos_iff.mpr path))
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.mp first
  exact live_of_get (p := ⟨p.root, p.path.take 0⟩) e

theorem exist_store (k : Kept) {p : Place} (there : s.placeExists p = true) : (k.store s).placeExists p = true := by
  by_cases live : s.root? p.root = none
  · have path : p.path = [] := Classical.byContradiction fun q => live_of_exists there q live
    simp only [Store.placeExists, path, List.length_nil, List.range_zero, List.all_nil, List.getLast?_nil,
      Bool.and_true] at there ⊢
    rw [exists_store]
    exact there
  · rw [(reads_live k live).exist]
    exact there

/-- An access defined at a store is defined with the kept references beside. -/
theorem defined_store (k : Kept) {a : Access} {hs : List ObjId} (d : a.defined s hs = true) :
    a.defined (k.store s) hs = true := by
  by_cases live : s.root? a.place.root = none
  · simp only [Access.defined, Bool.and_eq_true, Bool.or_eq_true] at d ⊢
    refine ⟨⟨exist_store k d.1.1, ?_⟩, d.2⟩
    rcases d.1.2 with w | h
    · exact .inl w
    · obtain ⟨v, e⟩ := Option.isSome_iff_exists.mp h
      exact absurd live (live_of_get e)
  · exact (reads_live k live).symm.defined d

theorem get_store (k : Kept) {p : Place} {v : Held} (h : s.get? p = some v) : (k.store s).get? p = some v :=
  (reads_live k (live_of_get h)).get.trans h

theorem setRoot_store (k : Kept) (s : Store) (r : Root) (v : Option Held) :
    (k.store s).setRoot r v = Kept.store ⟨k.roots.filter (·.1 != r), k.ended⟩ (s.setRoot r v) := by
  cases v <;> simp [Store.setRoot, Kept.store, List.filter_append]

theorem put_root (s : Store) (r : Root) (w : Option Held) : s.put ⟨r, []⟩ w = some (s.setRoot r w) := rfl

/-- A write of a store sets the root of its place. -/
theorem put_store (k : Kept) {p : Place} {w : Option Held} (put : s.put p w = some t) :
    ∃ v, t = s.setRoot p.root v ∧ (p.path = [] → v = w) ∧ (p.path ≠ [] → s.root? p.root ≠ none) ∧
      (k.store s).put p w = some ((k.store s).setRoot p.root v) := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    have e : some (s.setRoot r w) = some t := put
    cases e
    exact ⟨w, rfl, fun _ => rfl, fun h => absurd rfl h, rfl⟩
  | cons i is =>
    cases found : s.root? r with
    | none => cases w <;> simp [Store.put, found] at put
    | some x =>
      have live : s.root? r ≠ none := by rw [found]; exact Option.some_ne_none _
      have found' : (k.store s).root? r = some x := (reads_live k (p := ⟨r, []⟩) live).get.trans found
      cases x with
      | owned v =>
        cases w with
        | none =>
          simp only [Store.put, found] at put
          obtain ⟨v', set, rfl⟩ := Option.map_eq_some_iff.mp put
          exact ⟨some (.owned v'), rfl, fun h => absurd h (List.cons_ne_nil _ _), fun _ => Option.some_ne_none _, by
            simp only [Store.put, found', set, Option.map_some]⟩
        | some y =>
          cases y with
          | owned y =>
            simp only [Store.put, found] at put
            obtain ⟨v', set, rfl⟩ := Option.map_eq_some_iff.mp put
            exact ⟨some (.owned v'), rfl, fun h => absurd h (List.cons_ne_nil _ _), fun _ => Option.some_ne_none _, by
              simp only [Store.put, found', set, Option.map_some]⟩
          | _ => simp [Store.put, found] at put
      | _ => cases w <;> simp [Store.put, found] at put

/-- What is kept after events: no name one of them binds again. -/
def less (k : Kept) (es : List EvKind) : Kept :=
  ⟨k.roots.filter fun x => !rebinds es x.1, k.ended.filter fun r => !rebinds es r⟩

namespace Extra

theorem note {es : List EvKind} (h : Extra k₀ k B s D E)
    (free : ∀ r, s.root? r = none → rebinds es r = false → t.root? r = none)
    (exist : ∀ r, s.rootExists r = true → t.rootExists r = true) :
    Extra k₀ (less k es) (fun r => B r || rebinds es r) t (notes es D) (notes es E) where
  roots := List.filter_sublist.trans h.roots
  ended r mem := h.ended r (List.mem_filter.mp mem).1
  unbound r mem := by
    obtain ⟨old, c⟩ := List.mem_filter.mp mem
    rw [h.unbound r old, Bool.false_or]
    simpa using c
  mem r := (mem_notes es (h.mem r)).trans (or_congr Iff.rfl (by simp [less, List.mem_filter]))
  over x mem := by
    obtain ⟨old, c⟩ := List.mem_filter.mp mem
    exact List.mem_filter.mpr ⟨h.over x old, c⟩
  free r mem := by
    obtain ⟨old, c⟩ := List.mem_filter.mp mem
    exact free r (h.free r old) (by simpa using c)
  exist r mem := exist r (h.exist r (List.mem_filter.mp mem).1)

/-- Events that bind no kept name again keep all. -/
theorem emit {es : List EvKind} (h : Extra k₀ k B s D E) (calm : ∀ r ∈ k.ended, rebinds es r = false) :
    Extra k₀ k (fun r => B r || rebinds es r) s (notes es D) (notes es E) where
  roots := h.roots
  ended := h.ended
  unbound r mem := by rw [h.unbound r mem, calm r mem, Bool.or_false]
  mem r := (mem_notes es (h.mem r)).trans (or_congr Iff.rfl ⟨(·.1), fun a => ⟨a, calm r a⟩⟩)
  over := h.over
  free := h.free
  exist := h.exist

theorem mono {B' : Root → Bool} (h : Extra k₀ k B s D E) (le : ∀ r, B' r = true → B r = true) :
    Extra k₀ k B' s D E where
  roots := h.roots
  ended := h.ended
  unbound r mem := Bool.eq_false_iff.mpr fun yes => Bool.eq_false_iff.mp (h.unbound r mem) (le r yes)
  mem := h.mem
  over := h.over
  free := h.free
  exist := h.exist

/-- A write of a store with the events that say so. -/
theorem edit {p : Place} {w : Option Held} {es : List EvKind} (h : Extra k₀ k B s D E) (put : s.put p w = some t)
    (live : w = none → s.root? p.root ≠ none)
    (says : ∀ r, rebinds es r = (p.path.isEmpty && w.isSome && p.root == r)) :
    ∃ k', (k.store s).put p w = some (k'.store t) ∧
      Extra k₀ k' (fun r => B r || rebinds es r) t (notes es D) (notes es E) := by
  obtain ⟨v, rfl, whole, part, put'⟩ := put_store k put
  refine ⟨less k es, ?_, h.note ?_ fun r e => (rootExists_setRoot s p.root v r).trans e⟩
  · rw [put', setRoot_store]
    have same : (k.roots.filter fun x => x.1 != p.root) = k.roots.filter fun x => !rebinds es x.1 := by
      refine List.filter_congr fun x mem => ?_
      rw [says]
      by_cases e : x.1 = p.root
      · have none_ : s.root? p.root = none := e ▸ h.free x.1 (h.over x mem)
        have path : p.path = [] := Classical.byContradiction fun q => part q none_
        have some_ : w.isSome = true := by
          cases w with
          | none => exact absurd none_ (live rfl)
          | some _ => rfl
        simp [e, path, some_]
      · have ne : ¬ p.root = x.1 := fun q => e q.symm
        rw [bne_iff_ne.mpr e, beq_eq_false_iff_ne.mpr ne, Bool.and_false, Bool.not_false]
    simp only [Kept.store, less, same]
  · intro r none_ no
    by_cases e : r = p.root
    · subst e
      rw [Store.root?_setRoot_self]
      have path : p.path = [] := Classical.byContradiction fun q => part q none_
      rw [whole path]
      cases w with
      | none => rfl
      | some w =>
        rw [says, path] at no
        simp at no
    · rw [Store.root?_setRoot_other _ _ e]
      exact none_

/-- An access of a name that holds something binds no kept name again. -/
theorem calm (h : Extra k₀ k B s D E) {a : Access} (live : s.root? a.place.root ≠ none) :
    ∀ r ∈ k.ended, rebinds [.access a] r = false := by
  intro r mem
  have ne : ¬ a.place.root = r := fun e => live (e ▸ h.free r mem)
  simp [rebinds, binds, ne]

end Extra

theorem says_none {es : List EvKind} (p : Place) (no : ∀ r, rebinds es r = false) (r : Root) :
    rebinds es r = (p.path.isEmpty && (none : Option Held).isSome && p.root == r) := by
  rw [no]
  simp

theorem notes_add (acc new : List RowEvent) (rs : List Root) :
    notes ((acc ++ new).map RowEvent.toEvKind) rs =
      notes (new.map RowEvent.toEvKind) (notes (acc.map RowEvent.toEvKind) rs) := by
  simp only [notes, List.map_append, List.foldl_append]

/-- The names the events of a row bind again, and those of `B`. -/
abbrev rowBinds (B : Root → Bool) (acc : List RowEvent) (r : Root) : Bool :=
  B r || rebinds (acc.map RowEvent.toEvKind) r

theorem Extra.more {acc new : List RowEvent}
    (h : Extra k₀ k (fun r => rowBinds B acc r || rebinds (new.map RowEvent.toEvKind) r) s
      (notes (new.map RowEvent.toEvKind) (notes (acc.map RowEvent.toEvKind) D))
      (notes (new.map RowEvent.toEvKind) (notes (acc.map RowEvent.toEvKind) E))) :
    Extra k₀ k (rowBinds B (acc ++ new)) s (notes ((acc ++ new).map RowEvent.toEvKind) D)
      (notes ((acc ++ new).map RowEvent.toEvKind) E) := by
  rw [notes_add, notes_add]
  refine h.mono fun r yes => ?_
  simpa only [rowBinds, rebinds, List.map_append, List.any_append, Bool.or_assoc] using yes

/-- A row is the same with the kept references beside its store. -/
theorem Extra.row {r : StrandReach} (row : Row P) : ∀ {k : Kept} {s t : Store} {acc evs : List RowEvent}
    {ctl : Control P},
    Extra k₀ k (rowBinds B acc) s (notes (acc.map RowEvent.toEvKind) D) (notes (acc.map RowEvent.toEvKind) E) →
      execRow r row s acc = .ok t evs ctl →
        ∃ k', execRow r row (k.store s) acc = .ok (k'.store t) evs ctl ∧
          Extra k₀ k' (rowBinds B evs) t (notes (evs.map RowEvent.toEvKind) D)
            (notes (evs.map RowEvent.toEvKind) E) := by
  induction row with
  | read p c ih =>
    intro k s t acc evs ctl h ok
    simp only [execRow] at ok ⊢
    split at ok <;> try contradiction
    rename_i v d held
    simp only [defined_store k d, get_store k held]
    refine ih v ?_ ok
    refine Extra.more ?_
    exact h.emit fun r _ => rebinds_access r rfl
  | consume p c mark ih =>
    intro k s t acc evs ctl h ok
    simp only [execRow] at ok ⊢
    split at ok <;> try contradiction
    rename_i v u d held put
    obtain ⟨k', put', h'⟩ := h.edit
      (es := [.access { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark }]) put
      (fun _ => live_of_get held) (says_none _ fun r => rebinds_access r rfl)
    simp only [defined_store k d, get_store k held, put']
    refine ih v ?_ ok
    refine Extra.more ?_
    exact h'
  | write p v next ih =>
    intro k s t acc evs ctl h ok
    simp only [execRow] at ok ⊢
    split at ok <;> try contradiction
    rename_i u d put
    obtain ⟨k', put', h'⟩ := h.edit put (fun e => by cases e)
      (fun z => rebinds_ofWrite { kind := .write, place := p.redirectBy r.redirect } v z rfl)
    simp only [defined_store k d, put']
    refine ih ?_ ok
    refine Extra.more ?_
    exact h'
  | claim p update c ih =>
    intro k s t acc evs ctl h ok
    simp only [execRow] at ok ⊢
    split at ok <;> try contradiction
    rename_i v d held
    simp only [defined_store k d, get_store k held]
    split at ok
    · refine ih v ?_ ok
      refine Extra.more ?_
      exact h.emit (h.calm (a := { kind := .write, place := p.redirectBy r.redirect, claim := true })
        (live_of_get held))
    · split at ok <;> try contradiction
      rename_i u put
      obtain ⟨k', put', h'⟩ := h.edit
        (es := [.access { kind := .write, place := p.redirectBy r.redirect, claim := true }]) put
        (fun e => by cases e) (fun z => by simp [rebinds, binds])
      simp only [put']
      refine ih v ?_ ok
      refine Extra.more ?_
      exact h'
  | outside why =>
    intro k s t acc evs ctl _ ok
    have e : RowResult.stuck why = .ok t evs ctl := ok
    cases e
  | finish c =>
    intro k s t acc evs ctl h ok
    have e : RowResult.ok s acc c = .ok t evs ctl := ok
    cases e
    exact ⟨k, rfl, h⟩

/-- Whether a name is of another activation. -/
def offAct (act : ActId) : Root → Bool
  | .binding a _ => a != act
  | _ => true

theorem offAct_iff {act : ActId} {r : Root} : offAct act r = true ↔ ∀ n, r ≠ .binding act n := by
  cases r <;> simp [offAct]

/-- What is kept when an activation ends. -/
def off (k : Kept) (act : ActId) : Kept :=
  ⟨(({ roots := k.roots } : Store).dropActivation act).roots, k.ended.filter (offAct act)⟩

theorem drop_store (k : Kept) (s : Store) (act : ActId) :
    (k.store s).dropActivation act = (off k act).store (s.dropActivation act) := by
  simp only [Store.dropActivation, Kept.store, off, List.filter_append]

theorem Extra.drop {act : ActId} {D' E' : List Root} (h : Extra k₀ k B s D E)
    (left : ∀ r, r ∈ D' ↔ r ∈ D ∧ ∀ n, r ≠ .binding act n) (right : ∀ r, r ∈ E' ↔ r ∈ E ∧ ∀ n, r ≠ .binding act n) :
    Extra k₀ (off k act) B (s.dropActivation act) D' E' where
  roots := by
    refine List.Sublist.trans ?_ h.roots
    unfold off Store.dropActivation
    exact List.filter_sublist
  ended r mem := h.ended r (List.mem_filter.mp mem).1
  unbound r mem := h.unbound r (List.mem_filter.mp mem).1
  mem r := by
    rw [left, right, h.mem, off, List.mem_filter, offAct_iff, or_and_right]
  over x mem := by
    obtain ⟨old, c⟩ := List.mem_filter.mp mem
    refine List.mem_filter.mpr ⟨h.over x old, ?_⟩
    obtain ⟨r, v⟩ := x
    cases r with
    | binding a n => exact c
    | _ => rfl
  free r mem := by
    obtain ⟨old, c⟩ := List.mem_filter.mp mem
    rw [root?_drop_other _ _ (offAct_iff.mp c)]
    exact h.free r old
  exist r mem := by
    obtain ⟨old, c⟩ := List.mem_filter.mp mem
    have there := h.exist r old
    cases r with
    | binding a n =>
      simp only [Store.rootExists, List.contains_iff_mem] at there ⊢
      exact mem_drop.mpr ⟨there, bne_iff_ne.mp c⟩
    | _ => rfl

theorem bindArgs_store {act : ActId} (fresh : ∀ x ∈ k.roots, ∀ n, x.1 ≠ .binding act n) (s : Store)
    (args : List (String × Held)) : bindArgs (k.store s) act args = k.store (bindArgs s act args) := by
  suffices ∀ s : Store, args.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) (k.store s) =
      k.store (args.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) s) from this (s.beginActivation act)
  induction args with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro s
    obtain ⟨n, v⟩ := x
    have all : k.roots.filter (·.1 != .binding act n) = k.roots :=
      List.filter_eq_self.mpr fun y mem => bne_iff_ne.mpr (fresh y mem n)
    have first : (k.store s).setRoot (.binding act n) (some v) = k.store (s.setRoot (.binding act n) (some v)) := by
      rw [setRoot_store, all]
    rw [List.foldl_cons, List.foldl_cons]
    dsimp only
    rw [first]
    exact ih _

theorem Extra.bind {act : ActId} (h : Extra k₀ k B s D E) (fresh : ∀ r ∈ k.ended, ∀ n, r ≠ .binding act n)
    (args : List (String × Held)) : Extra k₀ k B (bindArgs s act args) D E where
  roots := h.roots
  ended := h.ended
  unbound := h.unbound
  mem := h.mem
  over := h.over
  free r mem := ((bindArgs_roots s act args).2 r (fresh r mem)).trans (h.free r mem)
  exist r mem := by
    have there := h.exist r mem
    cases r with
    | binding a n =>
      simp only [Store.rootExists, List.contains_iff_mem] at there ⊢
      rw [(bindArgs_roots s act args).1]
      exact List.mem_cons_of_mem _ there
    | _ => rfl

/-! ## Two machines -/

/-- What is asked of the references kept at first: a release has nothing to do
for one, and none has the name of a member's copy, which a join reads whether
it holds a value or not. -/
structure Plain (k : Kept) : Prop where
  light : ∀ x ∈ k.roots, x.2.releaseWork = false
  uncopied : ∀ x ∈ k.roots, ∀ act i, x.1 ≠ (copyPlace act i).root

/-- No name of `k` is of the activation. -/
def Fresh (k : Kept) (act : ActId) : Prop := ∀ r ∈ k.ended, ∀ n, r ≠ .binding act n

/-- Whether an event of the machine's trace from index `N` on binds a name
again. -/
def bound (N : Nat) (m : Machine P) (r : Root) : Bool := rebinds ((m.trace.toList.map (·.kind)).drop N) r

/-- Machine `n` is `m` with the references of `k` beside its store, which are
part of `k₀`. No event from index `N` on binds the name of one again. -/
structure Beside (N : Nat) (k₀ k : Kept) (m n : Machine P) : Prop where
  rest : n = { m with store := k.store m.store, endedBindings := n.endedBindings }
  extra : Extra k₀ k (bound N m) m.store m.endedBindings n.endedBindings

variable {N : Nat} {m m' n : Machine P} {y : StrandId}

theorem bound_add {ks es : List EvKind} {r : Root} (yes : rebinds ((ks ++ es).drop N) r = true) :
    (rebinds (ks.drop N) r || rebinds es r) = true := by
  simp only [rebinds, List.any_eq_true, Bool.or_eq_true] at yes ⊢
  obtain ⟨e, mem, b⟩ := yes
  rw [List.drop_append] at mem
  rcases List.mem_append.mp mem with old | new
  · exact .inl ⟨e, old, b⟩
  · exact .inr ⟨e, List.mem_of_mem_drop new, b⟩

theorem bound_emit (m : Machine P) (y : StrandId) (es : List EvKind) (r : Root)
    (yes : bound N (m.emit y es) r = true) : (bound N m r || rebinds es r) = true := by
  unfold Machine.emit at yes
  split at yes
  · have kinds : ((m.trace ++ (es.map fun k => ({ strand := y, kind := k, origin := m.originOf y } : Event)).toArray)
        ).toList.map (·.kind) = m.trace.toList.map (·.kind) ++ es := by simp [Function.comp_def]
    unfold bound at yes
    dsimp only at yes
    rw [kinds] at yes
    exact bound_add yes
  · exact Bool.or_eq_true_iff.mpr (.inl yes)

theorem mark_kinds (m : Machine P) (i : Nat) :
    (m.markHost i).trace.toList.map (·.kind) = m.trace.toList.map (·.kind) := by
  simp only [Machine.markHost, Array.toList_append, Array.toList_map, Array.toList_extract, ← Array.length_toList,
    List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  rw [List.take_of_length_le (l := m.trace.toList.drop i) (by rw [List.length_drop]; exact Nat.le_refl _),
    List.map_append, List.map_map]
  change List.map (fun e : Event => e.kind) (m.trace.toList.take i) ++
    List.map (fun e : Event => e.kind) (m.trace.toList.drop i) = _
  rw [← List.map_append, List.take_append_drop]

theorem rebinds_flat {α : Type} {f : α → List EvKind} {l : List α} {r : Root}
    (each : ∀ a ∈ l, rebinds (f a) r = false) : rebinds (l.flatMap f) r = false :=
  rebinds_none fun e mem => by
    obtain ⟨a, among, of_⟩ := List.mem_flatMap.mp mem
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp (each a among) e of_)

theorem rebinds_start (c : StrandId) (es : List EvKind) (r : Root) :
    rebinds (.start c :: es) r = rebinds es r := rfl

theorem emit_on (k : Kept) (m : Machine P) (E : List Root) (y : StrandId) (es : List EvKind) :
    ({ m with store := k.store m.store, endedBindings := E } : Machine P).emit y es =
      { m.emit y es with store := k.store (m.emit y es).store, endedBindings := notes es E } := by
  obtain ⟨_, _, _, _, record, _, _, _, _, _, _, _, _, _, _⟩ := m
  cases record <;> rfl

theorem held_store {k : Kept} (light : ∀ x ∈ k.roots, x.2.releaseWork = false) (s : Store) (act : ActId)
    (copies : List Place) :
    ((k.store s).held act copies).any Held.releaseWork = (s.held act copies).any Held.releaseWork := by
  have parts : (k.store s).held act copies = s.held act copies ++ ({ roots := k.roots } : Store).held act copies := by
    simp only [Store.held, Kept.store, List.filterMap_append]
  have none_ : (({ roots := k.roots } : Store).held act copies).any Held.releaseWork = false := by
    refine List.any_eq_false.mpr fun v mem => ?_
    obtain ⟨⟨r, w⟩, among, made⟩ := List.mem_filterMap.mp mem
    have same : w = v := by
      cases r with
      | binding a n =>
        dsimp only at made
        split at made
        · exact Option.some.inj made
        · cases made
      | _ => cases made
    rw [← same, light _ among]
    exact Bool.false_ne_true
  rw [parts, List.any_append, none_, Bool.or_false]

theorem activation_store {k : Kept} (light : ∀ x ∈ k.roots, x.2.releaseWork = false) (s : Store) (act : ActId) :
    ((k.store s).activation act).any Held.releaseWork = (s.activation act).any Held.releaseWork := by
  have parts : (k.store s).activation act = s.activation act ++ ({ roots := k.roots } : Store).activation act := by
    simp only [Store.activation, Kept.store, List.filterMap_append]
  have none_ : (({ roots := k.roots } : Store).activation act).any Held.releaseWork = false := by
    refine List.any_eq_false.mpr fun v mem => ?_
    obtain ⟨⟨r, w⟩, among, made⟩ := List.mem_filterMap.mp mem
    have same : w = v := by
      cases r with
      | binding a n =>
        dsimp only at made
        split at made
        · exact Option.some.inj made
        · cases made
      | _ => cases made
    rw [← same, light _ among]
    exact Bool.false_ne_true
  rw [parts, List.any_append, none_, Bool.or_false]

namespace Beside

theorem of {E : List Root} (e : n = { m with store := k.store m.store, endedBindings := E })
    (x : Extra k₀ k (bound N m) m.store m.endedBindings E) : Beside N k₀ k m n := by
  subst e
  exact ⟨rfl, x⟩

theorem out (h : Beside N k₀ k m n) : ∃ E, n = { m with store := k.store m.store, endedBindings := E } ∧
    Extra k₀ k (bound N m) m.store m.endedBindings E := ⟨_, h.rest, h.extra⟩

/-! ### What a step looks up -/

theorem get (h : Beside N k₀ k m n) {p : Place} {v : Held} (held : m.store.get? p = some v) :
    n.store.get? p = some v := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact get_store k held

theorem defined (h : Beside N k₀ k m n) {a : Access} {hs : List ObjId} (d : a.defined m.store hs = true) :
    a.defined n.store hs = true := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact defined_store k d

theorem exists_ (h : Beside N k₀ k m n) {p : Place} (there : m.store.placeExists p = true) :
    n.store.placeExists p = true := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact exist_store k there

theorem copy (h : Beside N k₀ k m n) (plain : Plain k₀) (act : ActId) (i : Nat) (l : Path) :
    n.store.get? ⟨(copyPlace act i).root, l⟩ = m.store.get? ⟨(copyPlace act i).root, l⟩ := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact (reads_away k (p := ⟨(copyPlace act i).root, l⟩) fun z mem => plain.uncopied z (x.roots.subset mem) act i).get

theorem light (h : Beside N k₀ k m n) (plain : Plain k₀) : ∀ x ∈ k.roots, x.2.releaseWork = false :=
  fun z mem => plain.light z (h.extra.roots.subset mem)

theorem held_work (h : Beside N k₀ k m n) (plain : Plain k₀) (act : ActId) (copies : List Place) :
    (n.store.held act copies).any Held.releaseWork = (m.store.held act copies).any Held.releaseWork := by
  have light := h.light plain
  obtain ⟨E, rfl, x⟩ := h.out
  exact held_store light m.store act copies

theorem activation_work (h : Beside N k₀ k m n) (plain : Plain k₀) (act : ActId) :
    (n.store.activation act).any Held.releaseWork = (m.store.activation act).any Held.releaseWork := by
  have light := h.light plain
  obtain ⟨E, rfl, x⟩ := h.out
  exact activation_store light m.store act

theorem obj (h : Beside N k₀ k m n) (o : ObjId) : n.obj? o = m.obj? o := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

theorem counts (h : Beside N k₀ k m n) (o : StrandId) : n.counts o = m.counts o := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

theorem strand (h : Beside N k₀ k m n) (x : StrandId) : n.strand? x = m.strand? x := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

theorem strands (h : Beside N k₀ k m n) : n.strands = m.strands := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

theorem trace (h : Beside N k₀ k m n) : n.trace = m.trace := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

theorem walks (h : Beside N k₀ k m n) (o : ObjId) : n.walk? o = m.walk? o := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

theorem turn (h : Beside N k₀ k m n) (env : Env) (y : StrandId) (es : List Effect) :
    stepInTurn env n y es = stepInTurn env m y es := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

theorem may (h : Beside N k₀ k m n) (env : Env) : n.hostMay env = m.hostMay env := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

/-- An activation ends the same scopes: those of the kept references have ended. -/
theorem ends (h : Beside N k₀ k m n) (act : ActId) : activationEnd n act = activationEnd m act := by
  obtain ⟨E, rfl, x⟩ := h.out
  have same : ((k.store m.store).activationRoots act).filter (fun r => !E.contains r) =
      (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r) := by
    rw [Kept.activationRoots_store, List.filter_append]
    have none_ : (({ roots := k.roots, acts := m.store.acts } : Store).activationRoots act).filter
        (fun r => !E.contains r) = [] := by
      refine List.filter_eq_nil_iff.mpr fun r mem => ?_
      obtain ⟨v, at_⟩ := Kept.held_of_activationRoots mem
      have named : r ∈ E := (x.mem r).mpr (.inr (x.over _ at_))
      simp [named]
    rw [none_, List.append_nil]
    refine List.filter_congr fun r mem => ?_
    obtain ⟨v, at_⟩ := Kept.held_of_activationRoots mem
    have out : r ∉ k.ended := fun in_ => Kept.root?_ne_none at_ (x.free r in_)
    have iff : r ∈ E ↔ r ∈ m.endedBindings := (x.mem r).trans ⟨fun a => a.resolve_right out, .inl⟩
    simp [iff]
  unfold activationEnd
  dsimp only
  rw [same]

/-! ### What a step does -/

theorem emit (h : Beside N k₀ k m n) (y : StrandId) (es : List EvKind) (calm : ∀ r ∈ k.ended, rebinds es r = false) :
    Beside N k₀ k (m.emit y es) (n.emit y es) := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact .of (emit_on k m E y es) (by
    rw [emit_store, FrameReads.emit_ended]
    exact (x.emit calm).mono (bound_emit m y es))

/-- A write of a store with the events that say so. -/
theorem edit {p : Place} {w : Option Held} {es : List EvKind} (h : Beside N k₀ k m n) (y : StrandId)
    (put : m.store.put p w = some t) (live : w = none → m.store.root? p.root ≠ none)
    (says : ∀ r, rebinds es r = (p.path.isEmpty && w.isSome && p.root == r)) :
    ∃ k', n.store.put p w = some (k'.store t) ∧
      Beside N k₀ k' (({ m with store := t } : Machine P).emit y es)
        (({ n with store := k'.store t } : Machine P).emit y es) := by
  obtain ⟨E, rfl, x⟩ := h.out
  obtain ⟨k', put', x'⟩ := x.edit put live says
  refine ⟨k', put', .of (emit_on k' ({ m with store := t } : Machine P) E y es) ?_⟩
  rw [emit_store, FrameReads.emit_ended]
  exact x'.mono (bound_emit ({ m with store := t } : Machine P) y es)

theorem row {r : StrandReach} {row : Row P} {evs : List RowEvent} {ctl : Control P} (h : Beside N k₀ k m n)
    (y : StrandId) (ok : execRow r row m.store [] = .ok t evs ctl) :
    ∃ k', execRow r row n.store [] = .ok (k'.store t) evs ctl ∧
      Beside N k₀ k' (({ m with store := t } : Machine P).emit y (evs.map RowEvent.toEvKind))
        (({ n with store := k'.store t } : Machine P).emit y (evs.map RowEvent.toEvKind)) := by
  obtain ⟨E, rfl, x⟩ := h.out
  obtain ⟨k', ok', x'⟩ := Extra.row (B := bound N m) (D := m.endedBindings) (E := E) row (acc := [])
    (x.mono fun r yes => (Bool.or_false (bound N m r)).symm.trans yes) ok
  refine ⟨k', ok', .of (emit_on k' ({ m with store := t } : Machine P) E y (evs.map RowEvent.toEvKind)) ?_⟩
  rw [emit_store, FrameReads.emit_ended]
  exact x'.mono (bound_emit ({ m with store := t } : Machine P) y (evs.map RowEvent.toEvKind))

theorem setCounts (h : Beside N k₀ k m n) (o : StrandId) (c : Counts) :
    Beside N k₀ k (m.setCounts o c) (n.setCounts o c) := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact .of (E := E) rfl x

theorem setStrand (h : Beside N k₀ k m n) (st : Strand P) : Beside N k₀ k (m.setStrand st) (n.setStrand st) := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact .of (E := E) rfl x

theorem setObj (h : Beside N k₀ k m n) (o : ObjId) (v : Obj) : Beside N k₀ k (m.setObj o v) (n.setObj o v) := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact .of (E := E) rfl x

theorem note (h : Beside N k₀ k m n) (o : StrandId) (site : Nat) (pt : P) :
    Beside N k₀ k (m.noteLaunch o site pt) (n.noteLaunch o site pt) := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact .of (E := E) rfl x

theorem push (h : Beside N k₀ k m n) (st : Strand P) :
    Beside N k₀ k { m with strands := m.strands ++ [st] } { n with strands := n.strands ++ [st] } := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact .of (E := E) rfl x

theorem member (h : Beside N k₀ k m n) (x : StrandId × MemberKey) :
    Beside N k₀ k { m with members := m.members ++ [x] } { n with members := n.members ++ [x] } := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact .of (E := E) rfl x

theorem finish (h : Beside N k₀ k m n) (v : List Held) :
    Beside N k₀ k { m with ended := some v } { n with ended := some v } := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact .of (E := E) rfl x

theorem commits (h : Beside N k₀ k m n) (es : List Effect) : Beside N k₀ k (commit m es) (commit n es) := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact .of (E := E) rfl x

theorem mark (h : Beside N k₀ k m n) (i : Nat) : Beside N k₀ k (m.markHost i) (n.markHost i) := by
  obtain ⟨E, rfl, x⟩ := h.out
  refine .of (E := E) rfl (x.mono fun r yes => ?_)
  unfold bound at yes ⊢
  rw [mark_kinds] at yes
  exact yes

theorem claims (h : Beside N k₀ k m n) (xs : List Access) : Beside N k₀ k (m.noteClaims xs) (n.noteClaims xs) := by
  unfold Machine.noteClaims
  induction xs generalizing m n with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    cases x.claim with
    | false => exact h
    | true =>
      cases x.place.root with
      | word w =>
        show Beside N k₀ k
          (match m.obj? w with
            | some ob => m.setObj w { ob with claims := ob.claims + 1 }
            | none => m)
          (match n.obj? w with
            | some ob => n.setObj w { ob with claims := ob.claims + 1 }
            | none => n)
        rw [h.obj]
        cases m.obj? w with
        | none => exact h
        | some ob => exact h.setObj _ _
      | _ => exact h

theorem bind (h : Beside N k₀ k m n) {act : ActId} (fresh : Fresh k₀ act) (args : List (String × Held)) :
    Beside N k₀ k { m with store := bindArgs m.store act args } { n with store := bindArgs n.store act args } := by
  obtain ⟨E, rfl, x⟩ := h.out
  have mine : ∀ r ∈ k.ended, ∀ n, r ≠ .binding act n := fun r mem => fresh r (x.ended r mem)
  have same := bindArgs_store (k := k) (fun z mem => mine z.1 (x.over z mem)) m.store args
  exact .of (E := E) (congrArg (fun st => ({ m with store := st, endedBindings := E } : Machine P)) same)
    (x.bind mine args)

theorem calmBind (h : Beside N k₀ k m n) {act : ActId} (fresh : Fresh k₀ act) (args : List (String × Held)) :
    ∀ r ∈ k.ended, rebinds (bindEvents act args) r = false :=
  fun r mem => rebinds_bindEvents (fresh r (h.extra.ended r mem))

theorem drop (h : Beside N k₀ k m n) (act : ActId) :
    ∃ k', Beside N k₀ k' (m.dropActivation act) (n.dropActivation act) := by
  obtain ⟨E, rfl, x⟩ := h.out
  have names : ∀ {r}, r ∈ (({ m with endedBindings := E } : Machine P).dropActivation act).endedBindings ↔
      r ∈ E ∧ ∀ n, r ≠ .binding act n := FrameReads.mem_dropped ({ m with endedBindings := E } : Machine P)
  refine ⟨off k act, .of (E := (({ m with endedBindings := E } : Machine P).dropActivation act).endedBindings) ?_
    (x.drop (fun _ => FrameReads.mem_dropped m) fun _ => names)⟩
  exact congrArg (fun st => ({ m.dropActivation act with
    store := st
    endedBindings := (({ m with endedBindings := E } : Machine P).dropActivation act).endedBindings } : Machine P))
    (drop_store k m.store act)

theorem drops : ∀ {acts : List ActId} {k : Kept} {m n : Machine P}, Beside N k₀ k m n →
    ∃ k', Beside N k₀ k' (m.dropActivations acts) (n.dropActivations acts)
  | [], k, _, _, h => ⟨k, h⟩
  | act :: acts, _, _, _, h => by
    obtain ⟨k₁, h₁⟩ := h.drop act
    obtain ⟨k₂, h₂⟩ := drops (acts := acts) h₁
    exact ⟨k₂, h₂⟩

/-! ### Lifecycle operations -/

theorem write (h : Beside N k₀ k m n) {hs : List ObjId} {d : Place} {v : Held}
    (ok : lifecycleWrite m y hs d v = .ok m') :
    ∃ k' n', lifecycleWrite n y hs d v = .ok n' ∧ Beside N k₀ k' m' n' := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t def_ put
  cases ok
  have def' := h.defined def_
  obtain ⟨k', put', h'⟩ := h.edit y put (fun e => by cases e)
    fun r => rebinds_ofWrite { kind := .write, place := d } v r rfl
  exact ⟨k', _, by simp only [lifecycleWrite, def', put'], h'⟩

theorem writes : ∀ {ps : List (Place × Held)} {k : Kept} {m n m' : Machine P} {hs : List ObjId},
    Beside N k₀ k m n → writePairs m y hs ps = .ok m' →
      ∃ k' n', writePairs n y hs ps = .ok n' ∧ Beside N k₀ k' m' n'
  | [], k, _, n, _, _, h, ok => by
    rw [writePairs] at ok
    cases ok
    exact ⟨k, n, by rw [writePairs], h⟩
  | (q, v) :: ps, k, m, n, m', hs, h, ok => by
    rw [writePairs] at ok
    split at ok <;> try contradiction
    rename_i first
    obtain ⟨k₁, n₁, e₁, h₁⟩ := h.write first
    obtain ⟨k₂, n₂, e₂, h₂⟩ := writes h₁ ok
    exact ⟨k₂, n₂, by rw [writePairs, e₁]; exact e₂, h₂⟩

theorem create (h : Beside N k₀ k m n) {hs : List ObjId} {o : ObjId} {kind : ObjKind} {w : Owned → List ObjId}
    {v : Owned} {d : Place} (ok : Kernel.create m y hs o kind w v d = .ok m') :
    ∃ k' n', Kernel.create n y hs o kind w v d = .ok n' ∧ Beside N k₀ k' m' n' := by
  have more : Beside N k₀ k
      { m with objects := m.objects ++ [(o, { kind, handles := 1 })], walks := m.walks ++ [(o, w)] }
      { n with objects := n.objects ++ [(o, { kind, handles := 1 })], walks := n.walks ++ [(o, w)] } := by
    obtain ⟨E, rfl, x⟩ := h.out
    exact .of (E := E) rfl x
  obtain ⟨k₁, put, h₁⟩ := more.edit (p := ⟨kind.root o, []⟩) (w := some (.owned v))
    (es := [.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }]) y (put_root _ _ _) (fun e => by cases e)
    (fun r => by simp [rebinds, binds])
  rw [put_root] at put
  have same := Option.some.inj put
  simp only [Kernel.create] at ok ⊢
  rw [same]
  exact h₁.write ok

theorem share (h : Beside N k₀ k m n) {hs : List ObjId} {o : ObjId} {d : Place}
    (ok : Kernel.share m y hs o d = .ok m') :
    ∃ k' n', Kernel.share n y hs o d = .ok n' ∧ Beside N k₀ k' m' n' := by
  unfold Kernel.share at ok ⊢
  rw [h.obj]
  split at ok <;> try contradiction
  rename_i ob found
  split at ok <;> try contradiction
  rename_i some_
  simp only [some_, ↓reduceIte]
  exact write ((h.setObj _ _).emit _ _ fun _ _ => rfl) ok

theorem begin (h : Beside N k₀ k m n) {o : ObjId} (ok : beginStatement m y o = .ok m') :
    ∃ n', beginStatement n y o = .ok n' ∧ Beside N k₀ k m' n' := by
  unfold beginStatement at ok ⊢
  rw [h.obj]
  split at ok <;> try contradiction
  rename_i ob found
  split at ok <;> try contradiction
  rename_i some_
  cases ok
  simp only [some_, ↓reduceIte]
  exact ⟨_, rfl, (h.setObj _ _).emit _ _ fun _ _ => rfl⟩

theorem begins : ∀ {os : List ObjId} {m n m' : Machine P}, Beside N k₀ k m n →
    beginStatements m y os = .ok m' → ∃ n', beginStatements n y os = .ok n' ∧ Beside N k₀ k m' n'
  | [], _, n, _, h, ok => by cases ok; exact ⟨n, rfl, h⟩
  | o :: os, m, n, m', h, ok => by
    rw [beginStatements] at ok
    split at ok <;> try contradiction
    rename_i first
    obtain ⟨n₁, e₁, h₁⟩ := h.begin first
    obtain ⟨n₂, e₂, h₂⟩ := begins h₁ ok
    exact ⟨n₂, by rw [beginStatements, e₁]; exact e₂, h₂⟩

theorem endOne (h : Beside N k₀ k m n) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle m y o r = .ok (m', ps)) : ∃ n', endHandle n y o r = .ok (n', ps) ∧ Beside N k₀ k m' n' := by
  simp only [endHandle] at ok ⊢
  rw [h.obj]
  split at ok <;> try contradiction
  rename_i ob found
  split at ok <;> try contradiction
  rename_i some_
  simp only [some_, Bool.false_eq_true, ↓reduceIte]
  split at ok
  · rename_i last
    cases ok
    exact ⟨_, by rw [ite_eq_left last], (h.setObj _ _).emit _ _ fun _ _ => rfl⟩
  · rename_i more
    cases ok
    exact ⟨_, by rw [ite_eq_right more], (h.setObj _ _).emit _ _ fun _ _ => rfl⟩

theorem endMany : ∀ {os : List ObjId} {m n m' : Machine P} {ps : List Pending}, Beside N k₀ k m n →
    endHandles m y os = .ok (m', ps) → ∃ n', endHandles n y os = .ok (n', ps) ∧ Beside N k₀ k m' n'
  | [], _, n, _, _, h, ok => by cases ok; exact ⟨n, rfl, h⟩
  | o :: os, m, n, m', ps, h, ok => by
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := h.endOne first
    obtain ⟨n₂, e₂, h₂⟩ := endMany h₁ rest
    exact ⟨n₂, by simp only [endHandles, e₁, e₂], h₂⟩

theorem complete : ∀ {os : List ObjId} {m n m' : Machine P} {ps : List Pending}, Beside N k₀ k m n →
    completeStatement m y os = .ok (m', ps) → ∃ n', completeStatement n y os = .ok (n', ps) ∧ Beside N k₀ k m' n'
  | [], _, n, _, _, h, ok => by cases ok; exact ⟨n, rfl, h⟩
  | o :: os, m, n, m', ps, h, ok => by
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := (h.emit y [.atomicEnd o] fun _ _ => rfl).endOne first
    obtain ⟨n₂, e₂, h₂⟩ := complete h₁ rest
    exact ⟨n₂, by simp only [completeStatement, e₁, e₂], h₂⟩

theorem close (h : Beside N k₀ k m n) {hs : List ObjId} {p d : Place} {ps : List Pending}
    (ok : Kernel.close m y hs p d = .ok (m', ps)) :
    ∃ k' n', Kernel.close n y hs p d = .ok (n', ps) ∧ n.store.get? p = m.store.get? p ∧ Beside N k₀ k' m' n' := by
  simp only [Kernel.close] at ok ⊢
  split at ok <;> try contradiction
  rename_i o t def_ adm held put
  have def' := h.defined def_
  have held' := h.get held
  obtain ⟨k', put', h'⟩ := h.edit (es := [.access { kind := .consume, place := p }, .close o]) y put
    (fun _ => live_of_get held) (says_none _ fun _ => rfl)
  simp only [def', adm, held', put']
  obtain ⟨n', e', h''⟩ := h'.endOne ok
  exact ⟨k', n', e', held.symm, h''⟩

theorem release (h : Beside N k₀ k m n) {w : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release w m y p = .ok (m', ps)) :
    ∃ k' n', Kernel.release w n y p = .ok (n', ps) ∧ n.store.get? p = m.store.get? p ∧ Beside N k₀ k' m' n' := by
  simp only [Kernel.release] at ok ⊢
  split at ok <;> try contradiction
  rename_i x t held put
  have held' := h.get held
  obtain ⟨k', put', base⟩ := h.edit (es := [.access { kind := .consume, place := p }]) y put
    (fun _ => live_of_get held) (says_none _ fun _ => rfl)
  simp only [held', put']
  cases x with
  | owned v =>
    simp only at ok ⊢
    split at ok
    · rename_i none_
      rw [ite_eq_left none_]
      obtain ⟨n', e', h'⟩ := endMany base ok
      exact ⟨k', n', e', held.symm, h'⟩
    · rename_i some_
      rw [ite_eq_right some_]
      obtain ⟨n', e', h'⟩ := endMany (base.emit y [.free v.allocations] fun _ _ => rfl) ok
      exact ⟨k', n', e', held.symm, h'⟩
  | _ => cases ok; exact ⟨k', _, rfl, held.symm, base⟩

theorem life (h : Beside N k₀ k m n) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endOfLife m y o r = .ok (m', ps)) :
    ∃ k' n', endOfLife n y o r = .ok (n', ps) ∧ Beside N k₀ k' m' n' := by
  cases found : m.obj? o with
  | none => simp [endOfLife, found] at ok
  | some ob =>
    have found' := (h.obj o).trans found
    have base := (h.setObj o { ob with live := false }).emit y [.endOfLife o r.isSome] fun _ _ => rfl
    cases r with
    | none =>
      simp only [endOfLife, found] at ok
      simp only [endOfLife, found']
      split at ok <;> try contradiction
      rename_i alive
      split at ok <;> try contradiction
      rename_i w walk
      cases ok
      rw [ite_eq_right alive]
      have walk' := (base.walks o).trans walk
      simp only [Option.isSome_none] at walk' ⊢
      rw [walk']
      exact ⟨k, _, rfl, base⟩
    | some d =>
      simp only [endOfLife, found] at ok
      simp only [endOfLife, found']
      split at ok <;> try contradiction
      rename_i alive
      split at ok <;> try contradiction
      rename_i there
      split at ok <;> try contradiction
      rename_i state held
      split at ok <;> try contradiction
      rename_i t put
      cases ok
      have there' := base.exists_ (p := d) (by simpa using there)
      have held' := base.get held
      obtain ⟨k₁, gone, h₁⟩ := base.edit (p := ⟨ob.kind.root o, []⟩) (w := none) (es := []) y (put_root _ _ _)
        (fun _ => live_of_get held) (says_none _ fun _ => rfl)
      rw [Machine.emit_nil, Machine.emit_nil] at h₁
      rw [put_root] at gone
      have same := Option.some.inj gone
      obtain ⟨k₂, put', h₂⟩ := h₁.edit (es := [.access { kind := .consume, place := ⟨ob.kind.root o, []⟩ },
        .access { kind := .write, place := d }]) y put (fun e => by cases e) (fun z => by simp [rebinds, binds])
      simp only [Option.isSome_some] at there' held' same put' h₂ ⊢
      rw [ite_eq_right alive, there']
      simp only [held', same, put', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨k₂, _, rfl, h₂⟩

/-! ### Members and joins -/

theorem inOrder {o : StrandId} {site : Nat} : ∀ {ms : List (P × List (String × Held))} {m n : Machine P} {i : Nat},
    Beside N k₀ k m n → (∀ j, (m.counts o).started ≤ j → Fresh k₀ (o ++ [j], 0)) →
      Beside N k₀ k (inOrderMembers m o site i ms).1 (inOrderMembers n o site i ms).1 ∧
        (inOrderMembers n o site i ms).2 = (inOrderMembers m o site i ms).2 ∧
          ∀ g ∈ (inOrderMembers m o site i ms).2, Fresh k₀ g.act
  | [], _, _, _, h, _ => ⟨h, rfl, fun _ mem => absurd mem List.not_mem_nil⟩
  | (entry, args) :: rest, m, n, i, h, fresh => by
    have next : Beside N k₀ k (inOrderNext m o site i args) (inOrderNext n o site i args) := by
      unfold inOrderNext
      rw [h.counts]
      exact ((h.bind (fresh _ (Nat.le_refl _)) args).member _).setCounts _ _
    have count : (inOrderNext m o site i args).counts o =
        { m.counts o with started := (m.counts o).started + 1 } := StepWalk.counts_setCounts _ _ _
    obtain ⟨later, same, new⟩ := inOrder (site := site) (ms := rest) (i := i + 1) next fun j le =>
      fresh j (Nat.le_of_succ_le (by rw [count] at le; exact le))
    rw [inOrderMembers_cons, inOrderMembers_cons]
    refine ⟨later, by rw [same, h.counts], fun g mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact fresh _ (Nat.le_refl _)
    · exact new g mem

theorem starts {o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach} :
    ∀ {ms : List (P × List (String × Held))} {m n : Machine P} {i : Nat},
    Beside N k₀ k m n → (∀ j, (m.counts o).started ≤ j → Fresh k₀ (o ++ [j], 0)) →
      Beside N k₀ k (startMembers m y o site cells r i ms).1 (startMembers n y o site cells r i ms).1 ∧
        (startMembers n y o site cells r i ms).2 = (startMembers m y o site cells r i ms).2
  | [], _, _, _, h, _ => ⟨h, rfl⟩
  | (entry, args) :: rest, m, n, i, h, fresh => by
    have here := fresh _ (Nat.le_refl _)
    have next : Beside N k₀ k (startNext m y o site cells r i entry args)
        (startNext n y o site cells r i entry args) := by
      unfold startNext startBase
      rw [h.counts]
      exact ((((h.bind here _).push _).member _).setCounts _ _).emit _ _ fun z mem =>
        (rebinds_start _ _ z).trans (h.calmBind here args z mem)
    have count : (startNext m y o site cells r i entry args).counts o =
        { m.counts o with started := (m.counts o).started + 1 } :=
      (StepWalk.counts_emit _ _ _ _).trans (StepWalk.counts_setCounts _ _ _)
    obtain ⟨later, same⟩ := starts (site := site) (ms := rest) (i := i + 1) next fun j le =>
      fresh j (Nat.le_of_succ_le (by rw [count] at le; exact le))
    have split_ : ∀ u : Machine P, startMembers u y o site cells r i ((entry, args) :: rest) =
        ((startMembers (startNext u y o site cells r i entry args) y o site cells r (i + 1) rest).1,
          (o ++ [(u.counts o).started]) ::
            (startMembers (startNext u y o site cells r i entry args) y o site cells r (i + 1) rest).2) :=
      fun _ => rfl
    rw [split_, split_]
    exact ⟨later, by rw [same, h.counts]⟩

theorem reduceOne (h : Beside N k₀ k m n) (plain : Plain k₀) {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell m y r acts cl = .ok m') :
    ∃ k' n', reduceCell n y r acts cl = .ok n' ∧ Beside N k₀ k' m' n' := by
  have copy : ∀ a, n.store.get? (cl.copy a) = m.store.get? (cl.copy a) := fun a => h.copy plain a cl.index cl.sub
  have calm : ∀ z, rebinds (acts.map fun a => EvKind.access { kind := .read, place := cl.copy a }) z = false :=
    fun z => rebinds_none fun e mem => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
      rfl
  unfold reduceCell at ok ⊢
  dsimp only at ok ⊢
  cases fam : cl.family with
  | op identity combine =>
    simp only [fam] at ok ⊢
    split at ok <;> try contradiction
    rename_i v₀ held
    split at ok <;> try contradiction
    rename_i whole
    simp only [h.get held, copy]
    obtain ⟨k', n', e', h'⟩ := (h.emit _ _ fun z _ => (rebinds_read _ _ z).trans (calm z)).write ok
    exact ⟨k', n', (ite_eq_right whole).trans e', h'⟩
  | mark constant =>
    simp only [fam] at ok ⊢
    simp only [copy]
    split at ok
    · rename_i some_
      rw [ite_eq_left some_]
      exact (h.emit _ _ fun z _ => calm z).write ok
    · rename_i none_
      cases ok
      rw [ite_eq_right none_]
      exact ⟨k, _, rfl, h.emit _ _ fun z _ => calm z⟩

theorem reduceList (plain : Plain k₀) {r : StrandReach} {acts : List ActId} :
    ∀ {cs : List CellPart} {k : Kept} {m n m' : Machine P},
      Beside N k₀ k m n → reduceParts m y r acts cs = .ok m' →
        ∃ k' n', reduceParts n y r acts cs = .ok n' ∧ Beside N k₀ k' m' n'
  | [], k, _, n, _, h, ok => by cases ok; exact ⟨k, n, rfl, h⟩
  | cl :: cs, k, m, n, m', h, ok => by
    rw [reduceParts] at ok
    split at ok <;> try contradiction
    rename_i first
    obtain ⟨k₁, n₁, e₁, h₁⟩ := h.reduceOne plain first
    obtain ⟨k₂, n₂, e₂, h₂⟩ := reduceList plain h₁ ok
    exact ⟨k₂, n₂, by rw [reduceParts, e₁]; exact e₂, h₂⟩

theorem reduceAll {r : StrandReach} {acts : List ActId} {cs : List Cell} {i : Nat}
    (h : Beside N k₀ k m n) (plain : Plain k₀) (ok : reduceCells m y r acts i cs = .ok m') :
    ∃ k' n', reduceCells n y r acts i cs = .ok n' ∧ Beside N k₀ k' m' n' := by
  unfold reduceCells at ok ⊢
  rw [joinedParts_congr (fun a _ j => h.copy plain a j []) cs i]
  refine reduceList plain (h.emit y (familyReads acts i cs) fun z _ => rebinds_none fun e mem => ?_) ok
  obtain ⟨_, _, _, rfl⟩ := familyReads_mem mem
  rfl

theorem results {r : StrandReach} : ∀ {ids : List StrandId} {k : Kept} {m n m' : Machine P},
    Beside N k₀ k m n → joinResults m y r ids = .ok m' →
      ∃ k' n', joinResults n y r ids = .ok n' ∧ Beside N k₀ k' m' n'
  | [], k, _, n, _, h, ok => by cases ok; exact ⟨k, n, rfl, h⟩
  | i :: is, k, m, n, m', h, ok => by
    rw [joinResults] at ok ⊢
    rw [h.strand]
    split at ok
    · rename_i x found
      split at ok
      · rename_i d v dest given
        split at ok <;> try contradiction
        rename_i first
        obtain ⟨k₁, n₁, e₁, h₁⟩ := h.write first
        obtain ⟨k₂, n₂, e₂, h₂⟩ := results h₁ ok
        exact ⟨k₂, n₂, by simp only [e₁]; exact e₂, h₂⟩
      · contradiction
      · rename_i none_
        obtain ⟨k₁, n₁, e₁, h₁⟩ := results h ok
        exact ⟨k₁, n₁, e₁, h₁⟩
    · exact results h ok

end Beside

/-! ## The control of a row -/

/-- What a step asks of the activations it may begin in the origin `o`: no kept
name is of one. -/
structure Old (k : Kept) (m : Machine P) (o : StrandId) : Prop where
  calls : ∀ j, (m.counts o).acts ≤ j → Fresh k (o, j)
  starts : ∀ j, (m.counts o).started ≤ j → Fresh k (o ++ [j], 0)

theorem control {env : Env} {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
    {xs : List Access} {es es' : List Effect} (h : Beside N k₀ k m n) (plain : Plain k₀)
    (ok : applyControl env m st f fs ctl xs es = .next m' es') (old : Old k₀ m f.origin) :
    ∃ k' n', applyControl env n st f fs ctl xs es = .next n' es' ∧ Beside N k₀ k' m' n' := by
  cases ctl <;> simp only [applyControl] at ok ⊢
  case goto next =>
    cases ok
    exact ⟨_, _, rfl, h.setStrand _⟩
  case call entry args dests resume =>
    cases ok
    rw [h.counts]
    have fresh := old.calls _ (Nat.le_refl _)
    exact ⟨_, _, rfl, (((h.bind fresh args).emit _ _ (h.calmBind fresh args)).setCounts _ _).setStrand _⟩
  case ret results =>
    by_cases joined : (!f.children.isEmpty) = true
    · rw [ite_eq_left joined] at ok
      cases ok
    rw [ite_eq_right joined] at ok ⊢
    cases fs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at ok ⊢
      by_cases root : (st.id.isEmpty && true) = true
      · rw [ite_eq_left root] at ok ⊢
        cases ok
        exact ⟨_, _, rfl, (h.finish _).emit _ _ fun _ _ => rfl⟩
      rw [ite_eq_right root] at ok ⊢
      by_cases each : (!st.resultTo.toList.isEmpty && results.length != st.resultTo.toList.length) = true
      · rw [ite_eq_left each] at ok
        cases ok
      rw [ite_eq_right each] at ok ⊢
      rw [h.held_work plain]
      by_cases kept : (m.store.held f.act (st.redirect.map (·.2))).any Held.releaseWork = true
      · rw [ite_eq_left kept] at ok
        cases ok
      rw [ite_eq_right kept] at ok ⊢
      by_cases discarded : (!!st.resultTo.toList.isEmpty && results.any Owned.releaseWork) = true
      · rw [ite_eq_left discarded] at ok ⊢
        by_cases context : st.member = true
        · rw [ite_eq_left context] at ok
          cases ok
        rw [ite_eq_right context] at ok ⊢
        by_cases own : f.act.1 = st.id
        · rw [ite_eq_left own] at ok ⊢
          revert ok
          cases st.resultTo with
          | some d => intro ok; cases ok
          | none =>
            cases st.resultRelease with
            | none => intro ok; cases ok
            | some walk =>
              intro ok
              dsimp only at ok ⊢
              split at ok <;> try contradiction
              rename_i m₁ first
              cases ok
              obtain ⟨k₁, n₁, e₁, h₁⟩ := h.write first
              simp only [e₁]
              exact ⟨_, _, rfl, h₁.setStrand _⟩
        · rw [ite_eq_right own] at ok
          cases ok
      · rw [ite_eq_right discarded] at ok ⊢
        cases ok
        rcases Machine.lastReturn_cases m st.id f.act with ⟨first, eq⟩ | ⟨ne, eq⟩
        · refine ⟨k, _, rfl, ?_⟩
          rw [eq, Machine.lastReturn_first first]
          exact h.setStrand _
        · obtain ⟨k₁, h₁⟩ := (h.emit st.id (activationEnd m f.act) fun r _ => rebinds_end r).drop f.act
          refine ⟨k₁, _, rfl, ?_⟩
          rw [eq, Machine.lastReturn_replaced ne, h.ends]
          exact h₁.setStrand _
    | cons g rest =>
      simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ok ⊢
      by_cases each : (!f.dests.isEmpty && results.length != f.dests.length) = true
      · rw [ite_eq_left each] at ok
        cases ok
      rw [ite_eq_right each] at ok ⊢
      by_cases kept : (m.store.held f.act (st.redirect.map (·.2))).any Held.releaseWork = true
      · rw [ite_eq_left kept] at ok
        cases ok
      rw [ite_eq_right kept] at ok
      by_cases received : (!!f.dests.isEmpty && results.any Owned.releaseWork) = true
      · rw [ite_eq_left received] at ok
        cases ok
      rw [ite_eq_right received] at ok
      split at ok <;> try contradiction
      rename_i m₁ writes
      cases ok
      obtain ⟨k₁, h₁⟩ := (h.emit st.id (activationEnd m f.act) fun r _ => rebinds_end r).drop f.act
      obtain ⟨k₂, n₂, e₂, h₂⟩ := h₁.writes writes
      rw [h.held_work plain, ite_eq_right kept, ite_eq_right received, h.ends]
      simp only [e₂]
      exact ⟨_, _, rfl, h₂.setStrand _⟩
  case tail entry args rel =>
    split at ok
    · cases ok
    rename_i joined
    rw [ite_eq_right joined]
    split at ok
    · cases ok
    rename_i admitted
    rw [ite_eq_right admitted, h.counts]
    cases ok
    have fresh := old.calls _ (Nat.le_refl _)
    exact ⟨_, _, rfl, (((h.bind fresh args).emit _ _ (h.calmBind fresh args)).setCounts _ _).setStrand _⟩
  case start entry args dest next walk =>
    cases ok
    rw [h.counts]
    have fresh := old.starts _ (Nat.le_refl _)
    exact ⟨_, _, rfl, ((((h.bind fresh args).push _).setCounts _ _).emit _ _ fun z mem =>
      (rebinds_start _ _ z).trans (h.calmBind fresh args z mem)).setStrand _⟩
  case join next =>
    cases ok
    exact ⟨_, _, rfl, h.setStrand _⟩
  case joinOne dest next =>
    simp only [h.strand]
    split at ok <;> try contradiction
    rename_i i found
    cases ok
    exact ⟨_, _, rfl, h.setStrand _⟩
  case overlap members cells next =>
    rw [h.counts]
    have counted : ((m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }).counts
        f.origin).started = (m.counts f.origin).started := by
      rw [StepWalk.counts_setCounts]
    have base := h.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }
    have fresh : ∀ j, ((m.setCounts f.origin { m.counts f.origin with
        sites := (m.counts f.origin).sites + 1 }).counts f.origin).started ≤ j → Fresh k₀ (f.origin ++ [j], 0) :=
      fun j le => old.starts j (by rw [counted] at le; exact le)
    by_cases taken : env.overlap f.origin (m.counts f.origin).sites = true
    · rw [ite_eq_left taken] at ok ⊢
      cases ok
      obtain ⟨begun, ids⟩ := base.starts (y := st.id) (site := (m.counts f.origin).sites) (cells := cells)
        (r := st.reach) (ms := members) (i := 0) fresh
      rw [ids]
      exact ⟨_, _, rfl, (begun.note _ _ _).setStrand _⟩
    · rw [ite_eq_right taken] at ok ⊢
      cases ok
      obtain ⟨begun, frames, new⟩ := base.inOrder (site := (m.counts f.origin).sites) (ms := members) (i := 0) fresh
      rw [frames]
      refine ⟨_, _, rfl, ((begun.emit _ _ fun z mem => rebinds_flat fun x at_ => ?_).note _ _ _).setStrand _⟩
      exact rebinds_bindEvents (new x.1 (List.of_mem_zip (a := x.1) (b := x.2) at_).1 z (begun.extra.ended z mem))
  case create kind walk value dest next =>
    rw [h.counts]
    split at ok <;> try contradiction
    rename_i m₁ made
    cases ok
    obtain ⟨k₁, n₁, e₁, h₁⟩ := h.create made
    simp only [e₁]
    exact ⟨_, _, rfl, (h₁.setCounts _ _).setStrand _⟩
  case share o dest next =>
    split at ok <;> try contradiction
    rename_i m₁ made
    cases ok
    obtain ⟨k₁, n₁, e₁, h₁⟩ := h.share made
    simp only [e₁]
    exact ⟨_, _, rfl, h₁.setStrand _⟩
  case close handle dest next =>
    split at ok <;> try contradiction
    rename_i m₁ pend made
    cases ok
    obtain ⟨k₁, n₁, e₁, same, h₁⟩ := h.close made
    rw [same]
    simp only [e₁]
    exact ⟨_, _, rfl, h₁.setStrand _⟩
  case scopeExit ends rel next =>
    split at ok
    · rename_i admitted
      rw [ite_eq_left admitted]
      cases ok
      refine ⟨k, _, rfl, Beside.setStrand ?_ _⟩
      split
      · exact h
      · exact h.emit _ _ fun _ _ => rfl
    · cases ok
  case atomicBegin target header next =>
    split at ok
    · cases ok
    rename_i outside
    rw [ite_eq_right outside]
    split at ok <;> try contradiction
    rename_i m₁ made
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := h.begins made
    simp only [e₁]
    exact ⟨_, _, rfl, h₁.setStrand _⟩
  case atomicEnd next =>
    split at ok <;> try contradiction
    rename_i m₁ pend made
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := h.complete made
    simp only [e₁]
    exact ⟨_, _, rfl, h₁.setStrand _⟩
  case host fn args waits dest writes next =>
    rw [h.counts]
    split at ok
    · rename_i waiting
      rw [ite_eq_left waiting]
      split at ok
      · cases ok
      rename_i context
      rw [ite_eq_right context]
      cases ok
      exact ⟨_, _, rfl, ((h.setCounts _ _).emit _ _ fun _ _ => rfl).setStrand _⟩
    · rename_i now
      rw [ite_eq_right now]
      split at ok <;> try contradiction
      rename_i m₁ first
      split at ok <;> try contradiction
      rename_i m₂ second
      cases ok
      obtain ⟨k₁, n₁, e₁, h₁⟩ := ((h.setCounts _ _).emit _ _ fun _ _ => rfl).writes first
      obtain ⟨k₂, n₂, e₂, h₂⟩ := h₁.write second
      simp only [e₁, e₂]
      exact ⟨_, _, rfl, h₂.setStrand _⟩
  case input dest next =>
    rw [h.counts]
    split at ok <;> try contradiction
    rename_i m₁ first
    cases ok
    obtain ⟨k₁, n₁, e₁, h₁⟩ := h.write first
    simp only [e₁]
    exact ⟨_, _, rfl, (h₁.setCounts _ _).setStrand _⟩
  case endExecution fn args status dest =>
    split at ok
    · cases ok
    rename_i context
    rw [ite_eq_right context, h.counts]
    cases ok
    exact ⟨_, _, rfl, ((h.finish _).emit _ _ fun _ _ => rfl).setCounts _ _⟩

/-! ## The other steps -/

/-- A step a strand owes. -/
theorem owed {st : Strand P} {p : Pending} {es : List Effect} (h : Beside N k₀ k m n) (plain : Plain k₀)
    (ok : pendingStep m st p = .next m' es) :
    ∃ k' n', pendingStep n st p = .next n' es ∧ Beside N k₀ k' m' n' := by
  cases p with
  | release p w =>
    simp only [pendingStep] at ok ⊢
    split at ok <;> try contradiction
    rename_i m₁ pend made
    cases ok
    obtain ⟨k₁, n₁, e₁, same, h₁⟩ := h.release made
    rw [same]
    simp only [e₁]
    exact ⟨_, _, rfl, h₁.setStrand _⟩
  | endOfLife o r =>
    simp only [pendingStep] at ok ⊢
    split at ok <;> try contradiction
    rename_i m₁ pend made
    cases ok
    obtain ⟨k₁, n₁, e₁, h₁⟩ := h.life made
    simp only [e₁]
    exact ⟨_, _, rfl, h₁.setStrand _⟩
  | drop act =>
    simp only [pendingStep] at ok ⊢
    split at ok
    · cases ok
    rename_i kept
    cases ok
    obtain ⟨k₁, h₁⟩ := (h.emit st.id (activationEnd m act) fun r _ => rebinds_end r).drop act
    rw [h.activation_work plain, ite_eq_right kept, h.ends]
    exact ⟨_, _, rfl, h₁.setStrand _⟩

/-- A guard's test that is made without the kept references is made with them. -/
theorem test {hs : List ObjId} (T : Test) {s : Store} {acc reads : List Access} {b : Bool}
    (e : evalTest hs T s acc = .ok (b, reads)) : evalTest hs T (k.store s) acc = .ok (b, reads) := by
  induction T generalizing acc with
  | read p j ih =>
    have facts : ({ kind := .read, place := p } : Access).defined s hs = true ∧ ∃ v, s.get? p = some v := by
      simp only [evalTest] at e
      split at e <;> try contradiction
      exact ⟨by assumption, _, by assumption⟩
    obtain ⟨d, v, g⟩ := facts
    have d' : ({ kind := .read, place := p } : Access).defined (k.store s) hs =
        ({ kind := .read, place := p } : Access).defined s hs := (defined_store k d).trans d.symm
    have g' : (k.store s).get? p = s.get? p := (get_store k g).trans g.symm
    revert e
    simp only [evalTest, d', g']
    split
    · exact fun e => e
    · exact fun e => ih _ e
    · exact fun e => e
  | result b' =>
    simp only [evalTest] at e ⊢
    exact e
  | outside why => cases e

/-- A step of an atomic statement. -/
theorem atomic {st : Strand P} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P} {es : List Effect}
    (h : Beside N k₀ k m n) (ok : atomicStep m st o hd seen next = .next m' es) :
    ∃ k' n', atomicStep n st o hd seen next = .next n' es ∧ Beside N k₀ k' m' n' := by
  unfold atomicStep at ok ⊢
  dsimp only at ok ⊢
  cases word : hd.words[seen.length]? with
  | some p =>
    simp only [word] at ok ⊢
    split at ok <;> try contradiction
    rename_i w v root def_ held
    cases ok
    simp only [root, h.defined def_, h.get held, h.obj]
    exact ⟨_, _, rfl, (h.emit _ _ fun z _ => rebinds_access z rfl).setStrand _⟩
  | none =>
    simp only [word] at ok ⊢
    rw [h.strands]
    split at ok <;> try contradiction
    rename_i alone
    rw [ite_eq_right alone]
    have tested : ∀ b reads, evalTest (hd.held o) (hd.test (seen.map (·.1))) m.store [] = .ok (b, reads) →
        evalTest (hd.held o) (hd.test (seen.map (·.1))) n.store [] = .ok (b, reads) := by
      obtain ⟨E, rfl, x⟩ := h.out
      exact fun _ _ e => test _ e
    split at ok
    · contradiction
    · rename_i reads made
      cases ok
      simp only [tested _ _ made]
      refine ⟨_, _, rfl, (h.emit _ _ fun z _ => rebinds_none fun e mem => ?_).setStrand _⟩
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of mem
        rfl
      · obtain ⟨a, among, rfl⟩ := List.mem_map.mp mem
        have read := StepWalk.evalTest_reads made (fun _ none_ => absurd none_ List.not_mem_nil) a among
        show (a.kind == .write && a.place.path.isEmpty && a.place.root == z) = false
        rw [read]
        rfl
    · rename_i reads made
      simp only [tested _ _ made, h.obj]
      split at ok <;> try contradiction
      rename_i claimed
      cases ok
      rw [ite_eq_left claimed]
      exact ⟨_, _, rfl, h.setStrand _⟩

/-- The names of the kept bindings are of activations the machine has numbered. -/
def Numbered (k : Kept) (m : Machine P) : Prop := ∀ act n, Root.binding act n ∈ k.ended → Allocated m act

/-- A step of a strand. -/
theorem strandStep [Code C P] [RecordFree C P] {c : C} {env : Env} {es : List Effect} (h : Beside N k₀ k m n) (plain : Plain k₀)
    (bare : m.unrecorded = m) (numbered : Numbered k₀ m) (raw : stepStrand c env m y = .next m' es) :
    ∃ k' n', stepStrand c env n y = .next n' es ∧ Beside N k₀ k' m' n' := by
  obtain ⟨running, ⟨st, found, active⟩, room⟩ := stepStrand_next_shape raw
  have running' : n.ended = none := by
    obtain ⟨_, rfl, _⟩ := h.out
    exact running
  have room' : n.exhausted env = false := by
    obtain ⟨_, rfl, _⟩ := h.out
    exact room
  have found' := (h.strand y).trans found
  cases owes : st.pending with
  | cons p rest =>
    rw [stepStrand_pending running found active room owes] at raw
    rw [stepStrand_pending running' found' active room' owes]
    exact owed h plain raw
  | nil =>
    simp only [stepStrand, running, found, active, room, Bool.false_eq_true, ↓reduceIte] at raw
    simp only [stepStrand, running', found', active, room', Bool.false_eq_true, ↓reduceIte]
    cases mode : st.mode <;> simp only [owes, mode] at raw ⊢
    case run =>
      unfold rowStep at raw ⊢
      dsimp only at raw ⊢
      split at raw <;> try contradiction
      rename_i f fs frames
      simp only [frames]
      split at raw <;> try contradiction
      rename_i t evs ctl row
      obtain ⟨k₁, row', h₁⟩ := h.row st.id row
      simp only [frames] at raw row'
      rw [row']
      have nextBare : n.memberWindows = [] := by
        rw [h.rest]
        exact Machine.bare_members (m := m) bare
      let x : Strand P :=
        { st with frames := f :: fs, mode := .run, pending := [], completed := false, steps := st.steps + 1 }
      have clear : x.windows = [] := Machine.bare_strand (st := st) bare found
      rw [rowStamp_bare c (Machine.bare_members bare) t clear, WindowStamp.kinds_none,
        windowBoundary_bare c m.store t clear, windowStrand_none] at raw
      dsimp only
      rw [rowStamp_bare c nextBare (k₁.store t) clear, WindowStamp.kinds_none,
        windowBoundary_bare c n.store (k₁.store t) clear, windowStrand_none]
      refine control (h₁.claims (RowEvent.accesses evs)) plain raw ?_
      have counts : ((({ m with store := t } : Machine P).emit st.id (evs.map RowEvent.toEvKind)).noteClaims
          (RowEvent.accesses evs)).counts f.origin = m.counts f.origin := by
        rw [Strands.noteClaims_counts, StepWalk.counts_emit] <;> rfl
      constructor
      · rintro j le _ mem x rfl
        rw [counts] at le
        exact absurd (numbered _ _ mem).1 (Nat.not_lt.mpr le)
      · rintro j le _ mem x rfl
        rw [counts] at le
        exact absurd ((numbered _ _ mem).2 f.origin j (List.prefix_refl _)) (Nat.not_lt.mpr le)
    case joining ids cells next =>
      have waits : waitingAtJoin n ids = waitingAtJoin m ids := by
        unfold waitingAtJoin
        simp only [h.strand]
      rw [waits]
      split at raw <;> try contradiction
      rename_i done
      split at raw <;> try contradiction
      rename_i m₂ reduced
      split at raw <;> try contradiction
      rename_i m₃ joined
      cases raw
      obtain ⟨k₂, n₂, e₂, h₂⟩ := (h.emit y (ids.map EvKind.join) fun z _ => rebinds_none fun e mem => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
        rfl).reduceAll plain reduced
      obtain ⟨k₃, n₃, e₃, h₃⟩ := h₂.results joined
      obtain ⟨k₄, h₄⟩ := (h₃.emit y ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd m₃))
        fun z _ => rebinds_flat fun act _ => rebinds_end z).drops (acts := ids.map fun i => ((i, 0) : ActId))
      have ends : (ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd n₃) =
          (ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd m₃) := by
        rw [List.flatMap_def, List.flatMap_def, List.map_congr_left fun act _ => h₃.ends act]
      simp only [e₂, e₃, ends]
      exact ⟨_, _, rfl, h₄.setStrand _⟩
    case host call dest ws next produced =>
      split at raw <;> try contradiction
      rename_i v
      split at raw <;> try contradiction
      rename_i m₂ first
      cases raw
      obtain ⟨k₂, n₂, e₂, h₂⟩ := (h.emit y [.hostResume call] fun _ _ => rfl).write first
      simp only [e₂]
      exact ⟨_, _, rfl, h₂.setStrand _⟩
    case atomic o hd seen next => exact atomic h raw

/-- The host's production of an outcome. -/
theorem produced {env : Env} (h : Beside N k₀ k m n) (made : produceStep env m y = some m') :
    ∃ k' n', produceStep env n y = some n' ∧ Beside N k₀ k' m' n' := by
  cases found : m.strand? y with
  | none => simp [produceStep, found] at made
  | some st =>
    have found' := (h.strand y).trans found
    by_cases waits : ∃ call d ws next, st.mode = .host call d ws next none
    · obtain ⟨call, d, ws, next, mode⟩ := waits
      rw [StepCongr.produceStep_of found mode] at made
      rw [StepCongr.produceStep_of found' mode, h.turn]
      split at made <;> try contradiction
      rename_i may
      rw [ite_eq_left may]
      unfold StepCongr.hostGives at made
      split at made <;> try contradiction
      rename_i u first
      cases made
      obtain ⟨k₁, n₁, e₁, h₁⟩ := (h.emit y _ fun _ _ => rfl).writes first
      rw [e₁]
      refine ⟨k₁, _, rfl, ?_⟩
      rw [h.trace]
      exact ((h₁.mark _).setStrand _).commits _
    · rw [StepCongr.produceStep_none found fun call d ws next e => waits ⟨call, d, ws, next, e⟩] at made
      cases made

/-- The host's termination of the execution. -/
theorem terminated {env : Env} (h : Beside N k₀ k m n) (made : terminateStep env m = some m') :
    ∃ n', terminateStep env n = some n' ∧ Beside N k₀ k m' n' := by
  obtain ⟨E, rfl, x⟩ := h.out
  unfold terminateStep at made ⊢
  split at made <;> try contradiction
  dsimp only
  split at made <;> try contradiction
  rename_i le
  cases made
  refine ⟨_, ite_eq_left le, .of (E := E) rfl (x.mono fun r yes => ?_)⟩
  cases record : m.record with
  | false =>
    unfold bound at yes ⊢
    simpa only [commit, record, Bool.false_eq_true, ↓reduceIte] using yes
  | true =>
    unfold bound at yes
    simp only [commit, record, ↓reduceIte, Array.toList_push, List.map_append, List.map_cons, List.map_nil] at yes
    rcases Bool.or_eq_true_iff.mp (bound_add yes) with old | new
    · exact old
    · simp [rebinds, binds] at new

/-- A step of any source is taken with the kept references beside, and leaves
those whose names it does not bind again and whose activations it does not end. -/
theorem step [Code C P] [RecordFree C P] {c : C} {env : Env} {src : StepSource} (h : Beside N k₀ k m n) (plain : Plain k₀)
    (bare : m.unrecorded = m) (numbered : Numbered k₀ m) (taken : stepAt c env m src = some m') :
    ∃ k' n', stepAt c env n src = some n' ∧ Beside N k₀ k' m' n' := by
  cases src with
  | strand y =>
    simp only [stepAt, stepBy] at taken ⊢
    split at taken <;> try contradiction
    rename_i u es raw
    split at taken <;> try contradiction
    rename_i turn
    cases taken
    obtain ⟨k₁, n₁, e₁, h₁⟩ := strandStep h plain bare numbered raw
    simp only [e₁, h.turn]
    exact ⟨k₁, _, ite_eq_left turn, h₁.commits _⟩
  | host y =>
    simp only [stepAt, h.may] at taken ⊢
    split at taken <;> try contradiction
    rename_i may
    obtain ⟨k₁, n₁, e₁, h₁⟩ := produced h taken
    exact ⟨k₁, n₁, (ite_eq_left may).trans e₁, h₁⟩
  | terminate =>
    simp only [stepAt, h.may] at taken ⊢
    split at taken <;> try contradiction
    rename_i may
    obtain ⟨n₁, e₁, h₁⟩ := terminated h taken
    exact ⟨k, n₁, (ite_eq_left may).trans e₁, h₁⟩

/-- The machine holds what the first holds and what is kept. -/
theorem Beside.alike (h : Beside N k₀ k m n) : Machine.Alike (k.add m) n := by
  obtain ⟨E, rfl, x⟩ := h.out
  exact ⟨fun _ => rfl, fun _ => Iff.rfl, fun r => List.mem_append.trans (x.mem r).symm, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, fun _ => EventsAlike.refl _⟩

end Kernel.KeptSteps

namespace Kernel.InOrder.Kept

open KeptSteps

variable {C P : Type} {k l : Kept} {m m' n : Machine P} {scope next : Root → Prop}

theorem Stands.plain {s : Store} (h : k.Stands s) : Plain k where
  light x mem := by
    have held := h.reference x mem
    obtain ⟨r, v⟩ := x
    cases v with
    | owned v => cases held
    | _ => rfl
  uncopied := h.uncopied

theorem Stands.beside (h : k.Stands m.store) : Beside m.trace.size k k m (k.add m) := by
  refine .of rfl ⟨.refl _, fun _ mem => mem, fun r _ => ?_, fun _ => List.mem_append, h.over, h.unheld, h.exist⟩
  have none_ : (m.trace.toList.map (·.kind)).drop m.trace.size = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_map, Array.length_toList]; exact Nat.le_refl _)
  unfold bound
  rw [none_]
  rfl

/-- A step from the machine in the statements' names is the same step with the
kept references added, and leaves a part of them. -/
theorem Stands.step [Code C P] [RecordFree C P] {c : C} {env : Env} {src : StepSource} (h : k.Stands m.store)
    (bare : m.unrecorded = m) (numbered : Numbered k m) (taken : stepAt c env m src = some m') :
    ∃ l n, stepAt c env (k.add m) src = some n ∧ Beside m.trace.size k l m' n :=
  KeptSteps.step h.beside h.plain bare numbered taken

theorem Stands.left (h : k.Stands m.store) (b : Beside m.trace.size k l m' n) : l.Stands m'.store :=
  h.part b.extra.roots b.extra.over b.extra.free b.extra.exist

/-- No event of the step binds the name of one that is left. -/
theorem unbound (b : Beside m.trace.size k l m' n) {r : Root} (mem : r ∈ l.ended) {e : Event}
    (new : e ∈ stepEvents m m') : binds r e.kind = false := by
  have none_ : bound m.trace.size m' r = false := b.extra.unbound r mem
  refine Bool.eq_false_iff.mpr fun yes => Bool.eq_false_iff.mp none_ (List.any_eq_true.mpr ⟨e.kind, ?_, yes⟩)
  rw [← List.map_drop]
  exact List.mem_map_of_mem (f := (·.kind)) new

/-- The same step from the reading's own machine, whose lists are in another
order: it makes alike events, carries what is left, and binds no name of it. -/
theorem Stands.goes [Code C P] [RecordFree C P] {c : C} {env : Env} {src : StepSource} {q : Machine P} (h : k.Stands m.store)
    (bare : m.unrecorded = m) (carries : k.Carries m q) (once : m.Distinct) (once' : q.Distinct) (numbered : Numbered k m)
    (taken : stepAt c env m src = some m') :
    ∃ (l : Kept) (q' : Machine P), stepAt c env q src = some q' ∧ l.Carries m' q' ∧ l.Stands m'.store ∧
      l.roots.Sublist k.roots ∧ (∀ r ∈ l.ended, ∀ e ∈ stepEvents m m', binds r e.kind = false) ∧
        EventsAlike (stepEvents m m') (stepEvents q q') := by
  obtain ⟨l, n, step, b⟩ := h.step bare numbered taken
  obtain ⟨q', step', carries', events⟩ := carries.step (h.add_distinct once) once' step b.alike
  have same : stepEvents (k.add m) n = stepEvents m m' := by
    unfold stepEvents
    rw [b.trace]
    rfl
  exact ⟨l, q', step', carries', h.left b, b.extra.roots, fun _ mem _ new => unbound b mem new, same ▸ events⟩

end Kernel.InOrder.Kept
