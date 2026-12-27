import Whitefoot.Rows
import Whitefoot.WalkChoice
import Whitefoot.ConcurrencyProof.FrameReach

/-!
# Names that are no copy of the machine's

The machine binds a taken member's copy of a cell to a name with the reserved
start `copyPrefix`, and `CopyNamesApart` says that a row names no such
binding. A row is `RowPlain` where it names none whatever it reads, as long as
no reference it reads selects one. Executed from a store that holds no such
reference (`StorePlain`), it is defined as its check against the copies' names
is, and leaves such a store (`RowPlain.checked`).
`ConcurrencyProof/CopiesUnnamed.lean` carries that along an execution and
`SourceCopies.lean` proves it of a source's rows.
-/

namespace Kernel

/-- A name that does not start as the machine's copies do. -/
abbrev PlainName (x : String) : Prop := x.startsWith copyPrefix = false

theorem plainName_of {w : String} (h : ¬ copyPrefix.toList <+: w.toList) : PlainName w :=
  Bool.eq_false_iff.mpr fun e => h (String.startsWith_string_iff.1 e)

theorem PlainName.apart {w : String} (h : PlainName w) : ¬ copyPrefix.toList <+: w.toList := fun p =>
  Bool.false_ne_true ((Eq.symm h).trans (String.startsWith_string_iff.2 p))

/-- A name that differs from the reserved start within its own first bytes
stays plain however it goes on. -/
theorem plainName_append {w : String} (h : ¬ copyPrefix.toList <+: w.toList) (k : ¬ w.toList <+: copyPrefix.toList)
    (s : String) : PlainName (w ++ s) := by
  refine plainName_of fun p => ?_
  rw [String.toList_append] at p
  rcases List.prefix_or_prefix_of_prefix p (List.prefix_append w.toList s.toList) with a | a
  · exact h a
  · exact k a

/-- The binding a plain name stands for at a position has a plain name. -/
theorem binder_plain {x : String} (h : PlainName x) (pos : SPos) : PlainName (binderName x pos) := by
  refine plainName_of fun p => ?_
  have parts : (binderName x pos).toList = (x.toList ++ ['@']) ++ (toString pos).toList := by
    rw [binderName, String.toList_append, String.toList_append, show "@".toList = ['@'] by decide +kernel]
  have no : '@' ∉ copyPrefix.toList := by
    rw [copyPrefix, show "%copy".toList = ['%', 'c', 'o', 'p', 'y'] by decide +kernel]
    decide
  rw [parts] at p
  rcases List.prefix_or_prefix_of_prefix p (List.prefix_append (x.toList ++ ['@']) _) with a | a
  · rcases List.prefix_concat_iff.mp a with b | b
    · exact no (by rw [b]; simp)
    · exact h.apart b
  · exact no (a.subset (by simp))

/-! ## Places and values -/

theorem Place.plain_of_root {p q : Place} (e : q.root = p.root) (h : p.outsideCopies = true) :
    q.outsideCopies = true := by
  unfold Place.outsideCopies at h ⊢
  rw [e]
  exact h

theorem binding_plain {act : ActId} {x : String} (h : PlainName x) :
    (Place.binding act x).outsideCopies = true := by
  show (!x.startsWith copyPrefix) = true
  rw [show x.startsWith copyPrefix = false from h]
  rfl

/-- No binding of the entry's caller has the name of a member's copy. -/
def EntryStart.CallerPlain (s : EntryStart) : Prop := ∀ x ∈ s.caller.map (·.1), PlainName x

/-- So a root a reference argument may reach is no copy's. -/
theorem EntryStart.CallerPlain.admits {s : EntryStart} (h : s.CallerPlain) {p : Place}
    (reaches : s.admits p.root) : p.outsideCopies = true := by
  obtain ⟨root, path⟩ := p
  cases root with
  | binding a x =>
    have plain : x.startsWith copyPrefix = false := h x (EntryStart.admits_binding reaches rfl).2
    show (!x.startsWith copyPrefix) = true
    rw [plain]
    rfl
  | _ => rfl

/-- A held value that selects no copy. -/
def Held.Plain (h : Held) : Prop := ∀ p ∈ h.places, p.outsideCopies = true

theorem owned_plain (v : Owned) : (Held.owned v).Plain := by
  intro p hp
  rw [FrameReach.owned_places] at hp
  cases hp

theorem ref_places {p q : Place} {ks : List Place} : p ∈ (Held.ref q ks).places ↔ p = q ∨ p ∈ ks := by
  simp [Held.places, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors]

theorem range_places {p : Place} {b : RunBase} {es ks : List Place} :
    p ∈ (Held.range b es ks).places ↔ p ∈ es ∨ p = b ∨ p ∈ ks := by
  simp [Held.places, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors]

theorem ref_plain {q : Place} (h : q.outsideCopies = true) : (Held.ref q).Plain := by
  intro p hp
  rcases ref_places.mp hp with rfl | hp
  · exact h
  · cases hp

theorem ref_plain_keys {q : Place} {ks : List Place} (h : q.outsideCopies = true)
    (hks : ∀ p ∈ ks, p.outsideCopies = true) : (Held.ref q ks).Plain := by
  intro p hp
  rcases ref_places.mp hp with rfl | hp
  · exact h
  · exact hks p hp

theorem ref_place {q : Place} {ks : List Place} (h : (Held.ref q ks).Plain) : q.outsideCopies = true :=
  h q (ref_places.mpr (.inl rfl))

theorem keys_plain {h : Held} (plain : h.Plain) : ∀ p ∈ h.selectors, p.outsideCopies = true := by
  intro p hp
  cases h with
  | owned v => cases hp
  | ref q ks => exact plain p (ref_places.mpr (.inr hp))
  | range b es ks => exact plain p (range_places.mpr (.inr (.inr hp)))

theorem cut_plain {b : RunBase} {es ks : List Place} (h : (Held.range b es ks).Plain) (i j : Nat) :
    (Held.range b ((es.drop i).take j) ks).Plain := by
  intro p hp
  rcases range_places.mp hp with hp | hp
  · exact h p (range_places.mpr (.inl (List.mem_of_mem_drop (List.mem_of_mem_take hp))))
  · exact h p (range_places.mpr (.inr hp))

theorem slots_plain {q : Place} {ks : List Place} (h : (Held.ref q ks).Plain) (sub : Subscript) (hd cap : Nat)
    (offs : List Nat) : (Held.range q.run (slotPlaces sub q hd cap offs) ks).Plain := by
  intro p hp
  rcases range_places.mp hp with hp | rfl | hp
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    exact Place.plain_of_root (p := q) rfl (ref_place h)
  · exact ref_place h
  · exact keys_plain h p hp

theorem deref_plain {h : Held} {sel : DerefSel} {q : Place}
    (e : derefStep h sel = some (.inl q)) (plain : h.Plain) : q.outsideCopies = true := by
  unfold derefStep at e
  split at e
  · cases e
    exact ref_place plain
  · obtain ⟨p, at_, eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    exact plain _ (range_places.mpr (.inl (List.mem_of_getElem? at_)))
  · cases e
  · cases e

/-! ## Stores -/

/-- No reference a store holds selects a copy. -/
def StorePlain (s : Store) : Prop := ∀ r h, s.root? r = some h → h.Plain

namespace StorePlain

variable {s t : Store}

theorem quiet {V : Held → Prop} (h : StorePlain s) (q : FrameReach.Quiet V s t) (ok : ∀ v, V v → v.Plain) :
    StorePlain t := by
  intro r x found
  by_cases e : x.places = []
  · intro p hp
    rw [e] at hp
    cases hp
  · rcases q.refs r x found e with old | new
    · exact h r x old
    · exact ok x new

theorem still (h : StorePlain s) (q : FrameReach.Still s t) : StorePlain t := h.quiet q fun _ no => no.elim

theorem get (h : StorePlain s) {p : Place} {x : Held} (e : s.get? p = some x) : x.Plain := by
  unfold Store.get? at e
  split at e
  · exact h _ _ e
  · obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp e
    exact owned_plain v
  · cases e

theorem put (h : StorePlain s) {p : Place} {w : Option Held} (e : s.put p w = some t)
    (ok : ∀ v, w = some v → v.Plain) : StorePlain t :=
  h.quiet (V := Held.Plain) (.put e fun v eq _ => ok v eq) fun _ plain => plain

theorem bind (h : StorePlain s) {act : ActId} {args : List (String × Held)} (ok : ∀ a ∈ args, a.2.Plain) :
    StorePlain (bindArgs s act args) := by
  intro r x found
  rcases FrameReach.bind_root found with old | ⟨_, _, a, ha, rfl⟩
  · exact h r x old
  · exact ok a ha

theorem drops (h : StorePlain s) (acts : List ActId) : StorePlain (acts.foldl Store.dropActivation s) :=
  fun r x e => h r x (FrameReach.drops_root acts s e)

end StorePlain

/-! ## Rows -/

variable {P : Type}

/-- A host's input to a context, which no row of a source's code takes. -/
def Control.takesInput : Control P → Bool
  | .input _ _ => true
  | _ => false

/-- A row that names no copy and ends in no control that takes an input,
whatever plain values its reads give. -/
inductive RowPlain : Row P → Prop where
  | read {p : Place} {k : Held → Row P} : p.outsideCopies = true → (∀ h : Held, h.Plain → RowPlain (k h)) →
      RowPlain (.read p k)
  | consume {p : Place} {mark : Bool} {k : Held → Row P} : p.outsideCopies = true →
      (∀ h : Held, h.Plain → RowPlain (k h)) → RowPlain (.consume p k mark)
  | write {p : Place} {v : Held} {n : Row P} : p.outsideCopies = true → v.Plain → RowPlain n →
      RowPlain (.write p v n)
  | claim {p : Place} {u : Held → Option Held} {k : Held → Row P} : p.outsideCopies = true →
      (∀ old new : Held, old.Plain → u old = some new → new.Plain) →
      (∀ h : Held, h.Plain → RowPlain (k h)) → RowPlain (.claim p u k)
  | outside (why : String) : RowPlain (.outside why)
  | finish {c : Control P} : c.outsideCopies = true → c.takesInput = false → RowPlain (.finish c)

/-- A plain row that is defined from a plain store is defined alike with its
operands checked against the copies' names, leaves a plain store, and ends in
a control that names no copy and takes no input. -/
theorem RowPlain.checked {r : StrandReach} {row : Row P} (plain : RowPlain row) :
    ∀ (s : Store) (acc : List RowEvent) (s' : Store) (evs : List RowEvent) (ctl : Control P), StorePlain s →
      execRow r row s acc = .ok s' evs ctl →
        execRow r row.checkCopyNames s acc = .ok s' evs ctl ∧ StorePlain s' ∧ ctl.outsideCopies = true ∧
          ctl.takesInput = false := by
  induction plain with
  | read out _ ih =>
    intro s acc s' evs ctl hs
    simp only [Row.checkCopyNames, out, ↓reduceIte, execRow]
    split
    · rename_i v _ got
      exact ih v (hs.get got) _ _ _ _ _ hs
    · intro h
      cases h
  | consume out _ ih =>
    intro s acc s' evs ctl hs
    simp only [Row.checkCopyNames, out, ↓reduceIte, execRow]
    split
    · rename_i v t _ got put
      exact ih v (hs.get got) _ _ _ _ _ (hs.put put (by intro _ e; cases e))
    · intro h
      cases h
  | @write p v n out val _ ih =>
    intro s acc s' evs ctl hs
    have both : (p.outsideCopies && v.places.all Place.outsideCopies) = true := by
      rw [out, Bool.true_and]
      exact List.all_eq_true.mpr val
    simp only [Row.checkCopyNames, both, ↓reduceIte, execRow]
    split
    · rename_i t _ put
      exact ih _ _ _ _ _ (hs.put put (by intro _ e; cases e; exact val))
    · intro h
      cases h
  | claim out value _ ih =>
    intro s acc s' evs ctl hs
    simp only [Row.checkCopyNames, out, ↓reduceIte, execRow]
    split
    · rename_i old _ got
      split
      · exact ih old (hs.get got) _ _ _ _ _ hs
      · rename_i new upd
        split
        · rename_i t put
          exact ih old (hs.get got) _ _ _ _ _
            (hs.put put (by intro _ e; cases e; exact value old _ (hs.get got) upd))
        · intro h
          cases h
    · intro h
      cases h
  | outside why =>
    intro s acc s' evs ctl _ h
    cases h
  | finish out inputs =>
    intro s acc s' evs ctl hs h
    cases h
    refine ⟨?_, hs, out, inputs⟩
    simp only [Row.checkCopyNames, out, ↓reduceIte, execRow]

end Kernel
