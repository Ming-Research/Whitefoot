module

import all Init.Data.ToString.Extra
public import Whitefoot.Rows
public import Whitefoot.WalkChoice
public import Whitefoot.ConcurrencyProof.FrameReach

/-!
# Names that are no copy of the machine's, and no temporary

The machine binds a taken member's copy of a cell to a name with the reserved
start `copyPrefix`, and `CopyNamesApart` says that a row names no such
binding. The construct table keeps some values in bindings of its own, whose
names have reserved starts too (`temporaryStarts`): a row names those, but no
reference selects a place in one. Nor does one select a binding under the name
the symbolic code gives a statement's state (`namesOpened`). A row is `RowPlain` where it names no copy,
and gives no reference to a copy or a temporary, whatever it reads, as long as
no reference it reads selects one. Executed from a store that holds no such
reference (`StorePlain`), it is defined as its check against the copies' names
is, leaves such a store, and records and passes on no such reference
(`RowPlain.checked`).
`ConcurrencyProof/CopiesUnnamed.lean` carries that along an execution and
`SourceCopies.lean` proves it of a source's rows.
-/

@[expose] public section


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

/-- A name's binding at a position starts with no mark that has no `@` where
the name does not. -/
private theorem binder_start {w x : String} (no : '@' ∉ w.toList) (h : ¬ w.toList <+: x.toList) (pos : SPos) :
    ¬ w.toList <+: (binderName x pos).toList := by
  intro p
  have parts : (binderName x pos).toList = (x.toList ++ ['@']) ++ (toString pos).toList := by
    rw [binderName, String.toList_append, String.toList_append, show "@".toList = ['@'] by decide +kernel]
  rw [parts] at p
  rcases List.prefix_or_prefix_of_prefix p (List.prefix_append (x.toList ++ ['@']) _) with a | a
  · rcases List.prefix_concat_iff.mp a with b | b
    · exact no (by rw [b]; simp)
    · exact h b
  · exact no (a.subset (by simp))

/-- The binding a plain name stands for at a position has a plain name. -/
theorem binder_plain {x : String} (h : PlainName x) (pos : SPos) : PlainName (binderName x pos) :=
  plainName_of (binder_start (by decide +kernel) h.apart pos)

/-- How the names start in which the construct table keeps a value of its own
that no reference is formed of: the value an assignment displaces, the results
of a call, the values a return gives, and the slots of a result list. With them
go the roots an edge's acts keep such a value in, which no row has, and the
private references a launch gives a member (`MemberAt.inputs`), which no row
names, and the offsets a statement that moves a part holds (`slotKey`). -/
def temporaryStarts : List String :=
  ["$old", "#result", "#ret", "#list", "%scrutinee", "%outcome", "%results", "%arg.", "#at"]

/-- Whether a name is of the form the symbolic code gives the state a
statement opens: the key of a binding, which has the mark of a position,
followed by a referent step. No word of a source has both and no row binds
such a name. -/
def namesOpened (x : String) : Bool := x.toList.contains '@' && x.toList.getLast? == some '^'

/-- A name that starts neither as the machine's copies do nor as a temporary
that no reference is formed of, and is not the one kept for an opened state.
It is a structure, so that comparing two such claims compares the names and
never the lists of their characters. -/
structure OpenName (x : String) : Prop where
  apart : ∀ w ∈ copyPrefix :: temporaryStarts, ¬ w.toList <+: x.toList
  bound : namesOpened x = false

theorem openName_of {x : String} (h : ∀ w ∈ copyPrefix :: temporaryStarts, ¬ w.toList <+: x.toList)
    (bound : namesOpened x = false := by decide +kernel) : OpenName x := ⟨h, bound⟩

instance (x : String) : Decidable (OpenName x) :=
  decidable_of_iff ((∀ w ∈ copyPrefix :: temporaryStarts, ¬ w.toList <+: x.toList) ∧ namesOpened x = false)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.apart, h.bound⟩⟩

theorem OpenName.plain {x : String} (h : OpenName x) : PlainName x :=
  plainName_of (h.apart copyPrefix List.mem_cons_self)

/-- A name that differs from each reserved start within its own first bytes
stays open however it goes on, unless it becomes an opened state's. -/
theorem openName_append {w : String} (h : OpenName w)
    (k : ∀ r ∈ copyPrefix :: temporaryStarts, ¬ w.toList <+: r.toList) (s : String)
    (bound : namesOpened (w ++ s) = false) : OpenName (w ++ s) := by
  refine ⟨fun r mem p => ?_, bound⟩
  rw [String.toList_append] at p
  rcases List.prefix_or_prefix_of_prefix p (List.prefix_append w.toList s.toList) with a | a
  · exact h.apart r mem a
  · exact k r mem a

theorem position_closed (pos : SPos) : ∃ u : List Char, (toString pos).toList = u ++ [']'] := by
  show ∃ u : List Char, (List.toString pos).toList = u ++ [']']
  match pos with
  | [] => exact ⟨['['], by simp [List.toString]⟩
  | [x] => exact ⟨("[" ++ toString x).toList, by simp [List.toString, String.toList_append]⟩
  | x :: y :: rest =>
    refine ⟨(List.foldl (fun l r => l ++ ", " ++ toString r) ("[" ++ toString x) (y :: rest)).toList, ?_⟩
    simp only [List.toString, String.toList_push]

/-- The binding an open name stands for at a position has an open name. -/
theorem binder_open {x : String} (h : OpenName x) (pos : SPos) : OpenName (binderName x pos) := by
  have no : ∀ w ∈ copyPrefix :: temporaryStarts, '@' ∉ w.toList := by decide +kernel
  obtain ⟨u, closed⟩ := position_closed pos
  have last : (binderName x pos).toList.getLast? = some ']' := by
    rw [binderName, String.toList_append, closed, ← List.append_assoc,
      List.getLast?_concat]
  refine ⟨fun w mem => binder_start (no w mem) (h.apart w mem) pos, ?_⟩
  unfold namesOpened
  rw [last, show (some ']' == some '^') = false by decide, Bool.and_false]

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

/-- A place whose root is no binding of a copy, of a temporary or of an
opened state's name. -/
structure Place.Open (p : Place) : Prop where
  named : ∀ act x, p.root = .binding act x → OpenName x

/-- The executable test at a launch uses the same reserved starts as the
proof about references in the store. -/
def Place.isOpen (p : Place) : Bool :=
  match p.root with
  | .binding _ x => decide (OpenName x)
  | _ => true

theorem Place.isOpen_iff {p : Place} : p.isOpen = true ↔ p.Open := by
  obtain ⟨root, path⟩ := p
  cases root with
  | binding a x =>
    change decide (OpenName x) = true ↔ _
    rw [decide_eq_true_eq]
    exact ⟨fun h => ⟨fun _ _ eq => by cases eq; exact h⟩, fun h => h.named a x rfl⟩
  | _ => exact ⟨fun _ => ⟨fun _ _ eq => by cases eq⟩, fun _ => rfl⟩

theorem Place.open_of_root {p q : Place} (e : q.root = p.root) (h : p.Open) : q.Open :=
  ⟨fun act x is => h.named act x (e.symm.trans is)⟩

theorem Place.Open.outside {p : Place} (h : p.Open) : p.outsideCopies = true := by
  obtain ⟨root, path⟩ := p
  cases root with
  | binding a x => exact Place.plain_of_root (p := Place.binding a x) rfl (binding_plain (h.named a x rfl).plain)
  | _ => rfl

theorem binding_open {act : ActId} {x : String} (h : OpenName x) : (Place.binding act x).Open :=
  ⟨fun _ _ is => by cases is; exact h⟩

theorem state_open {o : ObjId} {path : Path} : (⟨.state o, path⟩ : Place).Open := ⟨fun _ _ is => by cases is⟩

/-- No binding of the entry's caller has the name of a member's copy, of a
temporary or of an opened state. -/
def EntryStart.CallerPlain (s : EntryStart) : Prop := ∀ x ∈ s.caller.map (·.1), OpenName x

/-- So a root a reference argument may reach is none of these. -/
theorem EntryStart.CallerPlain.admits {s : EntryStart} (h : s.CallerPlain) {p : Place}
    (reaches : s.admits p.root) : p.Open :=
  ⟨fun _ x is => h x (EntryStart.admits_binding reaches is).2⟩

/-- A held value that selects no place of a copy or of a temporary. -/
def Held.Plain (h : Held) : Prop := ∀ p ∈ h.places, p.Open

theorem Held.Plain.outside {h : Held} (plain : h.Plain) : ∀ p ∈ h.places, p.outsideCopies = true :=
  fun p hp => (plain p hp).outside

theorem owned_plain (v : Owned) : (Held.owned v).Plain := by
  intro p hp
  rw [FrameReach.owned_places] at hp
  cases hp

theorem ref_places {p q : Place} {ks : List Place} : p ∈ (Held.ref q ks).places ↔ p = q ∨ p ∈ ks := by
  simp [Held.places, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors]

theorem range_places {p : Place} {b : RunBase} {es ks : List Place} :
    p ∈ (Held.range b es ks).places ↔ p ∈ es ∨ p = b ∨ p ∈ ks := by
  simp [Held.places, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors]

theorem ref_plain {q : Place} (h : q.Open) : (Held.ref q).Plain := by
  intro p hp
  rcases ref_places.mp hp with rfl | hp
  · exact h
  · cases hp

theorem ref_plain_keys {q : Place} {ks : List Place} (h : q.Open)
    (hks : ∀ p ∈ ks, p.Open) : (Held.ref q ks).Plain := by
  intro p hp
  rcases ref_places.mp hp with rfl | hp
  · exact h
  · exact hks p hp

theorem ref_place {q : Place} {ks : List Place} (h : (Held.ref q ks).Plain) : q.Open :=
  h q (ref_places.mpr (.inl rfl))

theorem keys_plain {h : Held} (plain : h.Plain) : ∀ p ∈ h.selectors, p.Open := by
  intro p hp
  cases h with
  | owned v => cases hp
  | ref q ks => exact plain p (ref_places.mpr (.inr hp))
  | range b es ks => exact plain p (range_places.mpr (.inr (.inr hp)))

theorem cut_plain {b : RunBase} {es ks : List Place} (h : (Held.range b es ks).Plain) (i j : Nat) :
    (Held.range (b.advance i) ((es.drop i).take j) ks).Plain := by
  intro p hp
  rcases range_places.mp hp with hp | hp
  · exact h p (range_places.mpr (.inl (List.mem_of_mem_drop (List.mem_of_mem_take hp))))
  · exact h p (range_places.mpr (.inr hp))

theorem slots_plain {q : Place} {ks : List Place} (h : (Held.ref q ks).Plain) (sub : Subscript) (hd cap : Nat)
    (offs : List Nat) (lo : Nat) : (Held.range (q.run.advance lo) (slotPlaces sub q hd cap offs) ks).Plain := by
  intro p hp
  rcases range_places.mp hp with hp | rfl | hp
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    exact Place.open_of_root (p := q) rfl (ref_place h)
  · exact ref_place h
  · exact keys_plain h p hp

theorem deref_plain {h : Held} {sel : DerefSel} {q : Place}
    (e : derefStep h sel = some (.inl q)) (plain : h.Plain) : q.Open := by
  unfold derefStep at e
  split at e
  · cases e
    exact ref_place plain
  · obtain ⟨p, at_, eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    exact plain _ (range_places.mpr (.inl (List.mem_of_getElem? at_)))
  · cases e
  · cases e

/-- An event that binds no reference selecting a place of a copy or of a
temporary. -/
def EvKind.Open : EvKind → Prop
  | .refBind _ ts b => ∀ p, p ∈ ts ∨ p ∈ b.places → p.Open
  | _ => True

/-- The binding of a plain value is such an event. -/
theorem Held.Plain.bound {v : Held} (plain : v.Plain) {ts : List Place} (targets : v.targets = some ts) (r : Root) :
    (EvKind.refBind r ts v.support).Open := by
  intro p mem
  refine plain p ?_
  unfold Held.places
  rw [targets]
  exact List.mem_append.mpr mem

/-- So is each event of its write. -/
theorem Held.Plain.written {v : Held} (plain : v.Plain) (a : Access) (p : Place) :
    ∀ k ∈ EvKind.ofWrite a p v, k.Open := by
  intro k hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  unfold RowEvent.ofWrite at he
  split at he
  · rename_i targets
    rcases List.mem_cons.mp he with rfl | he
    · exact True.intro
    · obtain rfl := List.mem_singleton.mp he
      exact plain.bound targets p.root
  · obtain rfl := List.mem_singleton.mp he
    exact True.intro

/-! ## Stores -/

/-- No reference a store holds selects a place of a copy or of a temporary. -/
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
  rcases FrameReach.bind_root found with old | ⟨_, _, ha⟩
  · exact h r x old
  · exact ok _ ha

theorem drops (h : StorePlain s) (acts : List ActId) : StorePlain (acts.foldl Store.dropActivation s) :=
  fun r x e => h r x (FrameReach.drops_root acts s e)

end StorePlain

/-! ## Rows -/

/-- A name's binding at a position starts with the name. -/
theorem binder_starts (x : String) (pos : SPos) : x.toList <+: (binderName x pos).toList := by
  have parts : (binderName x pos).toList = x.toList ++ ("@".toList ++ (toString pos).toList) := by
    rw [binderName, String.toList_append, String.toList_append, List.append_assoc]
  rw [parts]
  exact List.prefix_append _ _

/-- The temporary of a displaced value has no open name. -/
theorem displaced_reserved : ¬ OpenName displacedName := fun h =>
  h.apart "$old" (by decide +kernel) (by decide +kernel)

/-- Neither has a binding the construct table makes for itself at a position,
where its name starts as a temporary's does. -/
theorem hidden_reserved {w x : String} (mem : w ∈ temporaryStarts) (start : w.toList <+: ("#" ++ x).toList)
    (pos : SPos) : ¬ OpenName (hiddenName x pos) := by
  exact fun h => h.apart w (List.mem_cons_of_mem _ mem) (start.trans (binder_starts _ pos))

/-- Neither has a root only an edge's acts have. -/
theorem acting_reserved {w : String} (mem : w ∈ temporaryStarts) (pos : SPos) : ¬ OpenName (binderName w pos) :=
  fun h => h.apart w (List.mem_cons_of_mem _ mem) (binder_starts _ pos)

variable {P : Type}

/-- A host's input to a context, which no row of a source's code takes. -/
def Control.takesInput : Control P → Bool
  | .input _ _ => true
  | _ => false

/-- Whether a place is the temporary in which an assignment's row keeps the value
it displaces. -/
structure Place.Displaced (p : Place) : Prop where
  at_ : ∃ act, p = .binding act displacedName

/-- Whether what a row does first, where that is a write, is one at a place that
is no copy and no temporary. -/
def Row.TargetOpen : Row P → Prop
  | .write p _ _ => p.Open
  | _ => True

/-- A row that names no copy, writes and passes on plain values, keeps a
displaced value only before a write at a place that is no temporary, and ends in
no control that takes an input, whatever plain values its reads give. -/
inductive RowPlain : Row P → Prop where
  | read {p : Place} {k : Held → Row P} : p.outsideCopies = true → (∀ h : Held, h.Plain → RowPlain (k h)) →
      RowPlain (.read p k)
  | consume {p : Place} {mark : Bool} {k : Held → Row P} : p.outsideCopies = true →
      (∀ h : Held, h.Plain → RowPlain (k h)) → RowPlain (.consume p k mark)
  | write {p : Place} {v : Held} {n : Row P} : p.outsideCopies = true → v.Plain → (p.Displaced → n.TargetOpen) →
      RowPlain n → RowPlain (.write p v n)
  | claim {p : Place} {u : Held → Option Held} {k : Held → Row P} : p.outsideCopies = true →
      (∀ old new : Held, old.Plain → u old = some new → new.Plain) →
      (∀ h : Held, h.Plain → RowPlain (k h)) → RowPlain (.claim p u k)
  | outside (why : String) : RowPlain (.outside why)
  | finish {c : Control P} : c.outsideCopies = true → c.takesInput = false → (∀ v ∈ c.passes, v.Plain) →
      RowPlain (.finish c)

theorem Place.Open.kept {p : Place} (h : p.Open) : ¬ p.Displaced := by
  rintro ⟨⟨act, rfl⟩⟩
  exact displaced_reserved (h.named act _ rfl)

/-- A name that starts otherwise is not the temporary's. -/
theorem kept_of_start {w x : String} {act : ActId} (start : w.toList <+: x.toList)
    (no : ¬ w.toList <+: displacedName.toList) : ¬ (Place.binding act x).Displaced := by
  rintro ⟨⟨_, eq⟩⟩
  cases eq
  exact no start

/-- The records so far with one more access. -/
private theorem open_access {acc : List RowEvent} {a : Access} {v : Option Held} (old : ∀ e ∈ acc, e.toEvKind.Open) :
    ∀ e ∈ acc ++ [.access a v], e.toEvKind.Open := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact old e he
  · obtain rfl := List.mem_singleton.mp he
    exact True.intro

/-- A plain row that is defined from a plain store is defined alike with its
operands checked against the copies' names, leaves a plain store, records
no reference that is not plain, and ends in a control that names no copy,
takes no input and passes on plain values. -/
theorem RowPlain.checked {r : StrandReach} {row : Row P} (plain : RowPlain row) :
    ∀ (s : Store) (acc : List RowEvent) (s' : Store) (evs : List RowEvent) (ctl : Control P), StorePlain s →
      (∀ e ∈ acc, e.toEvKind.Open) → execRow r row s acc = .ok s' evs ctl →
        execRow r row.checkCopyNames s acc = .ok s' evs ctl ∧ StorePlain s' ∧ (∀ e ∈ evs, e.toEvKind.Open) ∧
          ctl.outsideCopies = true ∧ ctl.takesInput = false ∧ ∀ v ∈ ctl.passes, v.Plain := by
  induction plain with
  | read out _ ih =>
    intro s acc s' evs ctl hs old
    simp only [Row.checkCopyNames, out, ↓reduceIte, execRow]
    split
    · rename_i v _ got
      exact ih v (hs.get got) _ _ _ _ _ hs (open_access old)
    · intro h
      cases h
  | consume out _ ih =>
    intro s acc s' evs ctl hs old
    simp only [Row.checkCopyNames, out, ↓reduceIte, execRow]
    split
    · rename_i v t _ got put
      exact ih v (hs.get got) _ _ _ _ _ (hs.put put (by intro _ e; cases e)) (open_access old)
    · intro h
      cases h
  | @write p v n out val _ _ ih =>
    intro s acc s' evs ctl hs old
    have both : (p.outsideCopies && v.places.all Place.outsideCopies) = true := by
      rw [out, Bool.true_and]
      exact List.all_eq_true.mpr val.outside
    simp only [Row.checkCopyNames, both, ↓reduceIte, execRow]
    split
    · rename_i t _ put
      refine ih _ _ _ _ _ (hs.put put (by intro _ e; cases e; exact val)) fun e he => ?_
      rcases List.mem_append.mp he with he | he
      · exact old e he
      · exact val.written _ _ _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    · intro h
      cases h
  | claim out value _ ih =>
    intro s acc s' evs ctl hs seen
    simp only [Row.checkCopyNames, out, ↓reduceIte, execRow]
    split
    · rename_i old _ got
      split
      · exact ih old (hs.get got) _ _ _ _ _ hs (open_access seen)
      · rename_i new upd
        split
        · rename_i t put
          exact ih old (hs.get got) _ _ _ _ _
            (hs.put put (by intro _ e; cases e; exact value old _ (hs.get got) upd)) (open_access seen)
        · intro h
          cases h
    · intro h
      cases h
  | outside why =>
    intro s acc s' evs ctl _ _ h
    cases h
  | finish out inputs passes =>
    intro s acc s' evs ctl hs old h
    cases h
    refine ⟨?_, hs, old, out, inputs, passes⟩
    simp only [Row.checkCopyNames, out, ↓reduceIte, execRow]

end Kernel
