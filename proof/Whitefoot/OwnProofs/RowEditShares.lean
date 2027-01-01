module

public import Whitefoot.OwnProofs.RowEditEvents
public import Whitefoot.OwnProofs.RowEditClass
public import Whitefoot.OwnProofs.RowKept
public import Whitefoot.OwnProofs.RowPrefixWindows

/-!
# Part L4, block D, part 5c4d. The access proof

The proved walk (`RowEdit.rowEditWalk`) replays a resolved walk across one
access. This file derives its premises for the access of a `RowEditShares`
case and combines the conclusions.
-/

@[expose] public section


namespace Kernel.RowEditAccess

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- In the store `now`, the steps `s` lead from what the reference of holder `h`
selects to a place at or below it, and enter no frozen object's value. -/
def Reaches (tc : TypeCells Ty) (val : Valuation) (now : Store) (act : ActId) (h : Holder Ty)
    (s : List (StepR Ty)) : Prop :=
  ∀ y, (now.root? (.binding act h.name)).bind Held.sel? = some y →
    .deref ∉ s ∧ .content ∉ s ∧ ∃ z, stepsFrom tc val now y s = some z ∧ z.places ≠ []

/-- What an event's judgment answers for one location of a static access and one reference that
survives it: the test of a write (a marked take included) and of a consumption, or the cases
where it asks no question, a place of a primitive type that is no measure, and a whole binding
with no own-mode declaration or a primitive one; a consumption of a place of an own binding is
tested at the whole binding. An exchange's first write has another answer for the reference its
second operand goes through: the steps written after it reach a place (`reach`), and OP-11's
judgment leaves each possible target there equal to or disjoint from the written location. -/
def Answers (c : Ctx Ty) (h : Holder Ty) (sa : SAccess Ty) (l' : Loc Ty)
    (reach : List (StepR Ty) → Prop) : Prop :=
  ((sa.kind = .write ∨ (sa.kind = .consume ∧ sa.updateTarget = true)) →
    (∀ l ∈ h.targets, mayProperPrefixAt c l' l = false) ∨
    (∃ s, reach s ∧ ∀ l ∈ h.targets, exchangeVerdict c.tc c.proves l' (l.extend s) ≠ .overlap) ∨
    (∃ (p : RPlace Ty) (t : Ty), sa.place = some p ∧ c.body.placeTy c.tc p = some t ∧
      c.tc.primitive t = true ∧ ∀ i, p.steps.getLast? ≠ some (.measure i)) ∨
    (∃ y, sa.place = none ∧ l' = bindingLoc y ∧
      ((∀ t, c.body.decl? y ≠ some (t, .own)) ∨
        ∃ t, c.body.decl? y = some (t, .own) ∧ c.tc.primitive t = true))) ∧
  ((sa.kind = .consume ∧ sa.updateTarget = false) →
    (∀ l ∈ h.targets, mayPrefixOrSelf c.tc c.proves l' l = false) ∨
    ∃ (y : String) (p : RPlace Ty), sa.place = some p ∧ ownRoot c p = some y ∧ l' = Loc.path p ∧
      ∀ l ∈ h.targets, mayPrefixOrSelf c.tc c.proves (Loc.path (wholeOf y)) l = false)

/-- The answers from the events of the judgment a reference passed, whether or not it survives the
whole event. -/
theorem Answers.of_passed {c : Ctx Ty} {e : Ev Ty} {h : Holder Ty} {sa : SAccess Ty}
    {l' : Loc Ty} {reach : List (StepR Ty) → Prop} {evs : List (InvEv (Loc Ty) String)}
    (inv : ∀ ev ∈ evs, ∀ l ∈ h.targets, invalidates (staticRel c) ev l = false)
    (ans : RowEditEvents.AnswersIn c e sa l' evs) :
    Answers c h sa l' reach := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rcases ans.1 w with m | rest
    · left
      intro l hl
      have := inv _ m l hl
      simpa [invalidates, staticRel] using this
    · right
      right
      exact rest
  · rcases ans.2.1 w with m | ⟨y, p, hp, hown, hl, m⟩
    · left
      intro l hl
      have := inv _ m l hl
      simpa [invalidates, staticRel] using this
    · right
      refine ⟨y, p, hp, hown, hl, fun l hl => ?_⟩
      have := inv _ m l hl
      simpa [invalidates, staticRel] using this

/-- The answers from the events of the judgment that a surviving reference passed. -/
theorem Answers.of_in {c : Ctx Ty} {a : AState Ty} {e : Ev Ty} {h : Holder Ty} {sa : SAccess Ty}
    {l' : Loc Ty} {reach : List (StepR Ty) → Prop} {evs : List (InvEv (Loc Ty) String)}
    (sv : RowEditEvents.Survives c a e evs) (valid : h.invalid = none)
    (kept : h ∈ (evStep c a e).1.holders) (ans : RowEditEvents.AnswersIn c e sa l' evs) :
    Answers c h sa l' reach :=
  Answers.of_passed (fun ev he => (sv h valid kept ev he).1) ans

/-- `Answers` at an access of a row, in the store before it. -/
abbrev AnswersAt (d : RowInput C P Ty) (x : RowAccess d.toRowRun) (h : Holder Ty) (sa : SAccess Ty)
    (l' : Loc Ty) : Prop :=
  Answers d.context h sa l' (Reaches d.R.tc (d.R.val d.m d.f) x.before d.f.act h)

/-- The data and hypotheses of one `RowEditShares` instance, with the judgment's answers for the
access's locations in place of the reference's survival of the whole event: a reference that the
event's later accesses end still has its answers for an earlier one. -/
structure Case (d : RowInput C P Ty) where
  pre : List (Ev Ty)
  e : Ev Ty
  s : Store
  prior : List RowEvent
  G : TargetMap
  x : RowAccess d.toRowRun
  sa : SAccess Ty
  h : Holder Ty
  w : RowSelection Ty
  boundary : d.boundary pre s prior
  prefixFacts : d.prefixFacts pre s prior
  atEvent : x.atEvent pre e sa
  facts : x.factsAt sa
  popOnly : ∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none
  compare : CompareAt d.context (d.R.val d.m d.f) d.m.store x.before d.f.act
  select : ∃ (l : Loc Ty) (y : Sel), l ∈ sa.locs ∧
    l.selectsUnder d.R.tc (d.R.val d.m d.f) x.before d.f.act G y ∧ x.access.place ∈ y.places
  beginReads : ∀ n p guard, e = .atomicBegin n p guard → x.access.kind = .read
  shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
    (d.captures pre).input = true
  member : h ∈ (d.captures pre).input.holders
  answers : ∀ l' ∈ sa.locs, AnswersAt d x h sa l'
  valid : h.invalid = none
  named : h.name ∉ e.boundRefs
  witness : w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.before (d.R.rootTy d.st.frames x.before) d.b h

theorem lawful (d : RowInput C P Ty) : LawfulCells d.R.tc := by
  have all := d.reached.1
  unfold SeqRun.RealizesOn at all
  exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.2

namespace Case

variable {d : RowInput C P Ty}

theorem ranges (k : Case d) : rangesWellFormed k.x.before = true := by
  obtain ⟨_, _, _, _, _, held, _⟩ := k.facts
  exact (Bool.and_eq_true_iff.mp held).2

theorem resolved (k : Case d) :
    .deref ∉ k.w.loc.known.steps ∧ k.w.loc.suffixResolved :=
  RowEdit.witness_resolved k.boundary.1 k.member k.witness.1.2.2.1

end Case

/-- The type of a binding of the running activation is the type of its own-mode declaration. -/
theorem rootTy_own (d : RowInput C P Ty) (s : Store) {y : String} {t : Ty}
    (decl : d.b.decl? y = some (t, .own)) :
    d.R.rootTy d.st.frames s (.binding d.f.act y) = some t := by
  obtain ⟨rest, frames⟩ := d.running.2.2.2.2.2
  simp [SeqRun.rootTy, stackRootTy, frames, d.point, d.body, decl]

/-- A binding that is no own-mode declaration of the activation has no type from its root. -/
theorem rootTy_none (d : RowInput C P Ty) (s : Store) {y : String}
    (decl : ∀ t, d.b.decl? y ≠ some (t, .own)) :
    d.R.rootTy d.st.frames s (.binding d.f.act y) = none := by
  obtain ⟨rest, frames⟩ := d.running.2.2.2.2.2
  cases hd : d.b.decl? y with
  | none => simp [SeqRun.rootTy, stackRootTy, frames, d.point, d.body, hd]
  | some pr =>
    obtain ⟨t, m⟩ := pr
    cases m with
    | own => exact absurd hd (decl t)
    | ref => simp [SeqRun.rootTy, stackRootTy, frames, d.point, d.body, hd]

/-- The access's tests, bindings and classification give `RowEditShares` through the proved walk. -/
theorem assemble (walk : RowEditWalk) {d : RowInput C P Ty} (k : Case d)
    (editRoots : k.x.access.kind ≠ .read → d.R.rootTy d.st.frames k.x.after = d.R.rootTy d.st.frames k.x.before)
    (tests : keepsPathTests d.strand (d.m.originOf d.strand) k.x.access k.w = true)
    (binds : RowEdit.bindingsKept d.f.act k.h.name k.w.loc.root k.x.access)
    (slots : slotWordsKept d.R.tc k.x.before (d.R.rootTy d.st.frames k.x.before) k.x.access k.w = true)
    (classified : RowEdit.classified d.R.tc k.x.before (d.R.rootTy d.st.frames k.x.before) k.x.access
      (k.w.loc.storageStep d.R.tc (d.R.val d.m d.f) k.x.before d.f.act k.G)) :
    k.x.KeepsPath k.h k.w ∧
      k.w.observations d.R.tc (d.R.val d.m d.f) d.f.act k.G k.x.before k.x.after k.x.access ∧
      k.w.Witness d.R.tc (d.R.val d.m d.f) d.f.act k.G k.x.after (d.R.rootTy d.st.frames k.x.after) d.b k.h := by
  obtain ⟨noDeref, suffix⟩ := k.resolved
  have step := walk P Ty d.R.tc (d.R.val d.m d.f) (d.R.rootTy d.st.frames k.x.before) d.b d.f.act d.strand
    (d.m.originOf d.strand) d.st.reach k.x.row k.x.next k.x.before k.x.after k.x.access k.x.added k.h k.w
    (lawful d) k.ranges k.x.advance noDeref binds tests
    (RowEdit.known_outside k.witness.1 fun _ => rfl)
  obtain ⟨kept, observed, witness⟩ := step.2 k.G k.witness suffix classified
  have roots : d.R.rootTy d.st.frames k.x.after = d.R.rootTy d.st.frames k.x.before := by
    by_cases read : k.x.access.kind = .read
    · rw [k.x.advance.read_store read]
    · exact editRoots read
  exact ⟨⟨tests, kept, slots⟩, observed,
    by rw [roots]; exact witness⟩



omit [DecidableEq Ty] in
theorem loc_root_known (l : Loc Ty) : l.root = l.known.root := by
  cases l <;> rfl

/-- A typed place is of no binding the body declares no value for. -/
theorem typed_root_apart (d : RowInput C P Ty) {s : Store} {p : Place} {t : Ty} {n : String}
    (typed : RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) p = some t)
    (nonown : ∀ t', d.b.decl? n ≠ some (t', .own)) :
    p.root ≠ Root.binding d.f.act n := by
  intro eq
  unfold RowEdit.addressTy at typed
  rw [eq, rootTy_none d _ nonown] at typed
  simp at typed

/-- A typed address protects the bindings read by a surviving selection
from edits at the same root. -/
theorem typed_bindings_kept {d : RowInput C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}
    {x : RowAccess d.toRowRun} {h : Holder Ty} {w : RowSelection Ty} {a : Place} {t : Ty}
    (events : d.node.evs = pre ++ e :: post)
    (member : h ∈ (d.captures pre).input.holders)
    (known : w.Known d.R.tc (d.R.val d.m d.f) d.f.act x.before (d.R.rootTy d.st.frames x.before) d.b h)
    (root : x.access.place.root = a.root)
    (typed : RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) a = some t) :
    RowEdit.bindingsKept d.f.act h.name w.loc.root x.access := by
  have apart (n : String) (nonown : ∀ u, d.b.decl? n ≠ some (u, .own)) :
      x.access.place.root ≠ .binding d.f.act n :=
    fun eq => typed_root_apart d typed nonown (root.symm.trans eq)
  obtain ⟨_, decl⟩ := RowEditClass.qualified_ref known.2.2.2.2.1
  refine .inr ⟨apart h.name (by intro u hu; rw [decl] at hu; cases hu), ?_⟩
  cases hr : w.loc.root with
  | refParam n =>
    have none : d.b.decl? (entryName n) = none :=
      (RowEditEvents.ev_facts d events).machine _ (Creation.entry_machine n)
    exact apart _ (by intro u hu; rw [none] at hu; cases hu)
  | state n =>
    have mem := RowBinding.state_root_at (d := d) ⟨e :: post, events.symm⟩ member known.2.2.1 n
      (by rw [← loc_root_known w.loc]; exact hr)
    obtain ⟨_, ref⟩ := RowEditEvents.atomic_ref d.toRowRun mem
    exact apart n (by intro u hu; rw [ref] at hu; cases hu)
  | binding | constant => trivial

/-- The judgment's answers for the accesses of an event of the row's node. Those of an end take
that write a place of its window are left to `RowPopShares`. -/
private theorem event_answers_run {d : RowRun C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}
    (events : d.node.evs = pre ++ e :: post) :
    ∃ evs, RowEditEvents.Survives d.context (d.captures pre).input e evs ∧
      ∀ sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e,
        (∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none) →
          ∀ l' ∈ sa.locs, RowEditEvents.AnswersIn d.context e sa l' evs := by
  have clean : (evStep d.context (d.captures pre).input e).2 = [] := by
    have ok := event_not_rejected d.reached.1.1 d.nodeAtRow pre e _ (d.whole_split events)
    rw [← (d.capturePositions pre).2.2.1] at ok
    exact ok
  exact RowEditEvents.cert_event d.context (d.captures pre).input pre.length e
    (RowEditEvents.ev_facts_run d events) clean

theorem event_answers {d : RowInput C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}
    (events : d.node.evs = pre ++ e :: post) :
    ∃ evs, RowEditEvents.Survives d.context (d.captures pre).input e evs ∧
      ∀ sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e,
        (∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none) →
          ∀ l' ∈ sa.locs, RowEditEvents.AnswersIn d.context e sa l' evs :=
  event_answers_run (d := d.toRowRun) events

/-- The place an access that writes or consumes is at, where the judgment answers for it: a typed
address, or a whole binding the event writes. -/
private theorem answered_place_run {d : RowRun C P Ty} {pre : List (Ev Ty)} {e : Ev Ty}
    {x : RowAccess d} {sa : SAccess Ty} {evs : List (InvEv (Loc Ty) String)}
    (atEvent : x.atEvent pre e sa)
    (cert : ∀ l' ∈ sa.locs, RowEditEvents.AnswersIn d.context e sa l' evs)
    (nr : x.access.kind ≠ .read) (plain : sa.isWord = false) :
    (∃ t, RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place = some t) ∨
      ∃ y0, x.access.place = Place.binding d.f.act y0 ∧ RowEditEvents.BindingWrite d.b e y0 := by
  obtain ⟨_, matched, _, operand⟩ := x.positions.2 pre e sa atEvent
  have kind : x.access.kind = sa.kind := (matched_kind matched).1
  have snr : sa.kind ≠ .read := by rw [← kind]; exact nr
  obtain ⟨l', hl', selects⟩ := List.any_eq_true.mp (matched_storage matched plain)
  cases hp : sa.place with
  | none =>
    right
    obtain ⟨post, left, right, _, inside, _⟩ := atEvent
    have mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e := by simp [inside]
    obtain ⟨y0, rfl⟩ := RowKept.bound_event d.context (d.captures pre).input pre.length e sa mem hp snr l' hl'
    refine ⟨y0, ?_, (cert _ hl').2.2.1 snr y0 hp rfl⟩
    have at' := (Bool.and_eq_true_iff.mp selects).1
    simpa [bindingLoc, concretizesB, concretize, rootSel, Sel.places] using at'
  | some p =>
    left
    obtain ⟨sel, _, _, _, typed⟩ := operand p hp
    have nm : x.access.kind = .write → ∀ i, p.steps.getLast? ≠ some (.measure i) := fun hw =>
      (cert l' hl').2.2.2 (by rw [← kind]; exact hw) p hp
    obtain ⟨t, _, ad⟩ := RowEditClass.typed_address typed nr nm
    exact ⟨t, (x.edit_address nr p).symm.trans ad⟩

theorem answered_place {d : RowInput C P Ty} {pre : List (Ev Ty)} {e : Ev Ty}
    {x : RowAccess d.toRowRun} {sa : SAccess Ty} {evs : List (InvEv (Loc Ty) String)}
    (atEvent : x.atEvent pre e sa)
    (cert : ∀ l' ∈ sa.locs, RowEditEvents.AnswersIn d.context e sa l' evs)
    (nr : x.access.kind ≠ .read) (plain : sa.isWord = false) :
    (∃ t, RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place = some t) ∨
      ∃ y0, x.access.place = Place.binding d.f.act y0 ∧ RowEditEvents.BindingWrite d.b e y0 :=
  answered_place_run atEvent cert nr plain

/-- An access of storage that writes or consumes is at a typed address, at a whole binding its event
writes, or at one of the two places of its window an end take edits. -/
theorem access_place_run {d : RowRun C P Ty} (x : RowAccess d) (nr : x.access.kind ≠ .read)
    (off : x.access.atWord = false) :
    (∃ e ∈ d.node.evs,
      (∃ t, RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place = some t) ∨
        ∃ y0, x.access.place = Place.binding d.f.act y0 ∧ RowEditEvents.BindingWrite d.b e y0) ∨
      ∃ pre p dest post sa, d.node.evs = pre ++ .pop p dest :: post ∧ x.atEvent pre (.pop p dest) sa ∧
        sa.kind ≠ .read ∧ sa.place ≠ none := by
  obtain ⟨pre, e, sa, atEvent⟩ := x.positions.1
  obtain ⟨post, left, right, events, inside, _⟩ := id atEvent
  by_cases take : (∃ p dest, e = .pop p dest) ∧ sa.kind ≠ .read ∧ sa.place ≠ none
  · obtain ⟨⟨p, dest, rfl⟩, nonread, place⟩ := take
    exact .inr ⟨pre, p, dest, post, sa, events, atEvent, nonread, place⟩
  · obtain ⟨evs, _, ans⟩ := event_answers_run (d := d) events
    have mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e := by simp [inside]
    refine .inl ⟨e, by rw [events]; simp, answered_place_run atEvent (ans sa mem fun p dest pop => ?_) nr
      (matched_off (x.positions.2 _ _ _ atEvent).2.1 off)⟩
    by_cases read : sa.kind = .read
    · exact .inl read
    · by_cases place : sa.place = none
      · exact .inr place
      · exact (take ⟨⟨p, dest, pop⟩, read, place⟩).elim

theorem access_place {d : RowInput C P Ty} (x : RowAccess d.toRowRun) (nr : x.access.kind ≠ .read)
    (off : x.access.atWord = false) :
    (∃ e ∈ d.node.evs,
      (∃ t, RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place = some t) ∨
        ∃ y0, x.access.place = Place.binding d.f.act y0 ∧ RowEditEvents.BindingWrite d.b e y0) ∨
      ∃ pre p dest post sa, d.node.evs = pre ++ .pop p dest :: post ∧ x.atEvent pre (.pop p dest) sa ∧
        sa.kind ≠ .read ∧ sa.place ≠ none :=
  access_place_run x nr off

/-- A whole binding an event other than a begin writes is no atomic binder of its body. -/
theorem binding_write_apart_run {d : RowRun C P Ty} {e : Ev Ty} (mem : e ∈ d.node.evs)
    (notBegin : ∀ y p guard, e ≠ .atomicBegin y p guard) {y0 : String}
    (write : RowEditEvents.BindingWrite d.b e y0) : ∀ x ∈ d.b.atomicBinders, y0 ≠ x := by
  intro x hx eq
  subst x
  obtain ⟨_, ref⟩ := RowEditEvents.atomic_ref d hx
  rcases write with bound | begun | ⟨t, hd⟩ | ⟨hd, _⟩
  · exact RowBinding.binder_not_atomic_run (row := d) mem bound hx
  · exact Ev.not_begun notBegin y0 begun
  · rw [ref] at hd
    cases hd
  · rw [ref] at hd
    cases hd

theorem binding_write_apart {d : RowInput C P Ty} {e : Ev Ty} (mem : e ∈ d.node.evs)
    (notBegin : ∀ y p guard, e ≠ .atomicBegin y p guard) {y0 : String}
    (write : RowEditEvents.BindingWrite d.b e y0) : ∀ x ∈ d.b.atomicBinders, y0 ≠ x :=
  binding_write_apart_run (d := d.toRowRun) mem notBegin write

/-- A whole binding an event other than a begin writes is no parameter's entry
binding. -/
theorem binding_write_entry {d : RowInput C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}
    (events : d.node.evs = pre ++ e :: post) (notBegin : ∀ y p guard, e ≠ .atomicBegin y p guard)
    {y0 : String} (write : RowEditEvents.BindingWrite d.b e y0) (x : String) : y0 ≠ entryName x := by
  intro eq
  have facts := RowEditEvents.ev_facts d events
  have nodecl : d.b.decl? (entryName x) = none := facts.machine _ (Creation.entry_machine x)
  rcases write with m | begun | ⟨t, hd⟩ | ⟨_, hn⟩
  · obtain ⟨t, hd⟩ := facts.refs (entryName x) (eq ▸ m)
    have hd' : d.b.decl? (entryName x) = some (t, .ref) := hd
    rw [nodecl] at hd'
    cases hd'
  · exact Ev.not_begun notBegin y0 begun
  · rw [eq, nodecl] at hd
    cases hd
  · rw [eq, ov_isEntryName] at hn
    cases hn

/-- The binding a place's resolved location starts at covers the place, if it is
in no frozen value. -/
theorem owner_covers {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId} {G : TargetMap}
    {p : RPlace Ty} {y : String} {xs : Sel} {a : Place} (root : p.root = SRoot.binding y)
    (hx : (Loc.path p).selectsUnder tc val now act G xs) (mem : a ∈ xs.places)
    (nf : a.root.isFrozen = false) : (Place.binding act y).covers a = true := by
  have fs : formationStore entry now act (Loc.path p).known.root = now := by
    have : (Loc.path p).known.root = SRoot.binding y := root
    rw [this]
    rfl
  have enc := cut_enclosed (tc := tc) (val := val) (entry := entry) (now := now) (act := act)
    (l := Loc.path p) (x := xs) (outer := Sel.one (Place.binding act y)) (r := wholeOf y)
    hx.1 (by rw [fs]; exact hx.2.1) root.symm ⟨p.steps, rfl⟩ (by rfl)
  simpa [Sel.holds, Sel.places] using enc.1 _ mem nf

/-- What an access that writes or consumes leaves of the places a selection holds: the tests of
REF-2 in the forms the writes, the consumptions and the descriptor words read. -/
structure Apart {d : RowInput C P Ty} (k : Case d) : Prop where
  proper : ∀ q ∈ k.w.targets, machineRel.properPrefix k.x.access.place q = false
  base : ∀ b ∈ k.w.held.base, k.x.access.place.covers b = false
  consume : k.x.access.kind = .consume → k.x.access.updateTarget = false →
    ∀ q ∈ k.w.targets, k.x.access.place.covers q = false

namespace Case

variable {d : RowInput C P Ty}

theorem sa_mem (k : Case d) :
    k.sa ∈ evAccesses d.widths d.context (d.captures k.pre).input k.pre.length k.e := by
  obtain ⟨post, left, right, _, access, _⟩ := k.atEvent
  simp [access]

theorem evFacts (k : Case d) :
    RowEditEvents.EvFacts d.context (d.captures k.pre).input k.e := by
  obtain ⟨post, _, _, he, _⟩ := k.atEvent
  exact RowEditEvents.ev_facts d he

theorem prefix_of (k : Case d) : k.pre <+: d.node.evs := by
  obtain ⟨post, _, _, he, _⟩ := k.atEvent
  exact ⟨k.e :: post, he.symm⟩

theorem event_mem (k : Case d) : k.e ∈ d.node.evs := by
  obtain ⟨post, _, _, he, _⟩ := k.atEvent
  rw [he]
  simp

/-- A static access with no written place that is no read selects whole
bindings. -/
theorem bound (k : Case d) : k.sa.place = none → k.sa.kind ≠ .read → ∀ l ∈ k.sa.locs, ∃ y, l = bindingLoc y :=
  RowKept.bound_event d.context (d.captures k.pre).input k.pre.length k.e k.sa k.sa_mem

theorem kind_eq (k : Case d) : k.x.access.kind = k.sa.kind := (matched_kind k.facts.2.1).1

theorem mark_eq (k : Case d) : k.x.access.updateTarget = k.sa.updateTarget := (matched_kind k.facts.2.1).2

/-- It is of storage: one of its locations selects its place. -/
theorem plain (k : Case d) : k.sa.isWord = false :=
  matched_plain k.facts.2.1 fun none_ => by
    obtain ⟨l, _, hl, _⟩ := k.select
    rw [none_] at hl
    cases hl

/-- The judgment's answers at the event, for the references that survive it. -/
theorem certificate (k : Case d) :
    ∃ evs, RowEditEvents.Survives d.context (d.captures k.pre).input k.e evs ∧
      ∀ l' ∈ k.sa.locs, RowEditEvents.AnswersIn d.context k.e k.sa l' evs := by
  obtain ⟨_, _, _, events, _⟩ := k.atEvent
  obtain ⟨evs, sv, ans⟩ := event_answers events
  exact ⟨evs, sv, ans k.sa k.sa_mem k.popOnly⟩

/-- The tests the access passes against the places the selection holds. -/
theorem apart (k : Case d) (answers : ∀ l' ∈ k.sa.locs, AnswersAt d k.x k.h k.sa l')
    (nr : k.x.access.kind ≠ .read) : Apart k := by
  obtain ⟨l', xs, hl', hx, mem⟩ := k.select
  obtain ⟨noDeref, suffix⟩ := k.resolved
  obtain ⟨y, hys, yt, yb, hy⟩ := RowEditAccess.selected_witness k.witness noDeref suffix
  obtain ⟨typedT, typedB⟩ := RowEditAccess.targets_typed (h := k.h) k.witness.1.2.1
    k.witness.1.2.2.2.2.1
  have member : k.w.loc ∈ k.h.targets := k.witness.1.2.2.1
  have ans := answers l' hl'
  have kind := k.kind_eq
  have mark := k.mark_eq
  have writeLike : (k.x.access.kind = .write ∨
      (k.x.access.kind = .consume ∧ k.x.access.updateTarget = true)) →
      (∀ q ∈ k.w.targets, machineRel.properPrefix k.x.access.place q = false) ∧
        ∀ b ∈ k.w.held.base, k.x.access.place.covers b = false := by
    intro wl
    have swl : k.sa.kind = .write ∨ (k.sa.kind = .consume ∧ k.sa.updateTarget = true) := by
      rcases wl with h1 | ⟨h1, h2⟩
      · exact Or.inl (kind.symm.trans h1)
      · exact Or.inr ⟨kind.symm.trans h1, mark.symm.trans h2⟩
    rcases ans.1 swl with static | ⟨s, reach, pairs⟩ | ⟨p, t, hp, ht, prim, nm⟩ |
      ⟨y0, hnone, hloc, cls⟩
    · exact RowEditAccess.write_tests k.compare hx hy yt yb (static _ member) mem (k.x.unfrozen nr)
    · have stored : k.x.before.root? (.binding d.f.act k.h.name) = some k.w.held := k.witness.1.1
      obtain ⟨nd, noContent, z, hz, reached⟩ := reach y (by rw [stored]; exact hys)
      have sibs : SibsO (some y) := by
        cases held : k.w.held with
        | owned v => rw [held] at hys; cases hys
        | ref q ks => rw [held] at hys; cases hys; trivial
        | range b es ks =>
          rw [held] at hys stored
          cases hys
          exact (ov_root_range k.ranges stored).1
      have written := (RowComparison.selected hy).extend nd hz
      have below := RowComparison.selects_of_selected written (RowComparison.suffix_extend suffix nd)
      have each := RowComparison.equalOrApart (k.compare.2 _ _ _ _ _ hx below).2.2 k.ranges
        (RowComparison.selected hx) written (pairs _ member)
      have notSlots : ∀ w ∈ (Sel.one k.x.access.place).places, ∀ b ∈ y.base?, w ≠ b.below [Layout.slots] := by
        intro w hw b hb eq
        obtain rfl : w = k.x.access.place := List.mem_singleton.mp hw
        obtain ⟨_, _, cert⟩ := k.certificate
        rcases answered_place k.atEvent cert nr k.plain with ⟨t, addr⟩ | ⟨y0, whole, _⟩
        · obtain ⟨tb, storage⟩ := typedB b (by rw [← yb]; exact hb)
          rw [eq, RowEdit.part_untyped _ storage] at addr
          cases addr
        · have path := congrArg Place.path (eq.symm.trans whole)
          simp [Place.below, Place.binding] at path
      have nf := k.x.unfrozen nr
      have t : RowComparison.NoProper (.one k.x.access.place) y := by
        have walk := (ov_stepsFrom hz (RowComparison.shaped hz)).1
        have side := ov_fold_side k.ranges sibs nd noContent walk
        by_cases frozen : y.inFrozen = true
        · exact (RowComparison.noAbove_frozen (x := .one k.x.access.place) trivial sibs (.inr frozen)).1
        have after := ov_sibs_fold (tc := d.R.tc) (val := d.R.val d.m d.f) k.ranges s sibs
        rw [walk] at after
        exact RowComparison.noProper_of_reached (x := .one k.x.access.place) sibs notSlots
          (RowComparison.encloses_steps nd hz (RowComparison.encloses_self y)) reached
          (fun u hu => (ov_place_frozen after hu).trans (side.trans (Bool.eq_false_iff.mpr frozen)))
          (fun w hw => by rw [List.mem_singleton.mp hw]; exact each _ mem)
      exact ⟨fun q hq => ov_unfrozen nf (t.1 _ (List.mem_singleton_self _) q (by rw [yt]; exact hq)),
        fun b hb => ov_unfrozen nf (t.2 _ (List.mem_singleton_self _) b (by rw [yb]; exact hb))⟩
    · obtain ⟨sel, _, _, _, typed⟩ := k.facts.2.2.2.1 p hp
      obtain ⟨t', ht', addr⟩ := RowEditClass.typed_address typed nr (fun _ => nm)
      have eq : t' = t := Option.some.inj (ht'.symm.trans ht)
      subst eq
      exact RowEditAccess.write_primitive (tc := d.R.tc) prim ((k.x.edit_address nr p).symm.trans addr) typedT typedB
    · subst hloc
      have hplace : k.x.access.place = Place.binding d.f.act y0 := RowEditClass.whole_place hx mem
      rcases cls with untyped | ⟨t, decl, prim⟩
      · have u := RowEditAccess.untyped_root_apart (w := k.w) (a := k.x.access.place)
          (tc := d.R.tc) (s := k.x.before) (rt := d.R.rootTy d.st.frames k.x.before)
          (by rw [hplace]; exact rootTy_none d _ untyped) typedT typedB
        exact ⟨fun q hq => (u.1 q hq).1, u.2⟩
      · have addr : RowEdit.addressTy d.R.tc k.x.before (d.R.rootTy d.st.frames k.x.before)
            k.x.access.place = some t := by
          rw [hplace]
          simp [RowEdit.addressTy, Place.binding, RowEdit.route, rootTy_own d _ decl]
        exact RowEditAccess.write_primitive prim addr typedT typedB
  have nonUpdate : k.x.access.kind = .consume → k.x.access.updateTarget = false →
      (∀ q ∈ k.w.targets, k.x.access.place.covers q = false) ∧
        ∀ b ∈ k.w.held.base, k.x.access.place.covers b = false := by
    intro hk hm
    rcases ans.2 ⟨kind.symm.trans hk, mark.symm.trans hm⟩ with static | ⟨y1, p1, hp1, hown, hl1, whole⟩
    · exact RowEditAccess.consume_tests k.compare hx hy yt yb (static _ member) mem (k.x.unfrozen nr)
    · subst hl1
      have root1 : p1.root = SRoot.binding y1 := RowEditClass.ownRoot_root hown
      have sel1 := RowEditClass.bindingLoc_selects d.R.tc (d.R.val d.m d.f) k.x.before d.f.act k.G y1
      have t := RowEditAccess.consume_tests k.compare sel1 hy yt yb (whole _ member)
        (p := Place.binding d.f.act y1) (by simp [Sel.places]) rfl
      have hcov := owner_covers (entry := d.m.store) root1 hx mem (k.x.unfrozen nr)
      refine ⟨fun q hq => ?_, fun b hb => ?_⟩
      · cases hc : k.x.access.place.covers q with
        | false => rfl
        | true =>
          have both := ov_covers_trans hcov hc
          rw [t.1 q hq] at both
          exact absurd both (by decide)
      · cases hc : k.x.access.place.covers b with
        | false => rfl
        | true =>
          have both := ov_covers_trans hcov hc
          rw [t.2 b hb] at both
          exact absurd both (by decide)
  cases hk : k.x.access.kind with
  | read => exact absurd hk nr
  | write =>
    have t := writeLike (Or.inl hk)
    exact ⟨t.1, t.2, fun h1 _ => by rw [hk] at h1; cases h1⟩
  | consume =>
    cases hm : k.x.access.updateTarget with
    | true =>
      have t := writeLike (Or.inr ⟨hk, hm⟩)
      exact ⟨t.1, t.2, fun _ h1 => by rw [hm] at h1; cases h1⟩
    | false =>
      have t := nonUpdate hk hm
      exact ⟨fun q hq => RowEditClass.proper_of_covers (t.1 q hq), t.2, fun _ _ => t.1⟩

/-- The tests of the access from the answers of the event's judgment. -/
theorem tests_of (k : Case d) (answers : ∀ l' ∈ k.sa.locs, AnswersAt d k.x k.h k.sa l') :
    keepsPathTests d.strand (d.m.originOf d.strand) k.x.access k.w = true := by
  cases hk : k.x.access.kind with
  | read => exact RowEditAccess.keeps_read hk _ _ _
  | write =>
    have t := k.apart answers (by rw [hk]; decide)
    exact RowEditAccess.keeps_write (Or.inl hk) _ _ _ t.proper t.base
  | consume =>
    have t := k.apart answers (by rw [hk]; decide)
    cases hm : k.x.access.updateTarget with
    | true => exact RowEditAccess.keeps_write (Or.inr ⟨hk, hm⟩) _ _ _ t.proper t.base
    | false => exact RowEditAccess.keeps_consume hk hm _ _ _ (t.consume hk hm) t.base

/-- The place an access that writes or consumes is at: a typed address, or the whole binding of
a name the program leaves apart from the references' roots. -/
theorem place_cases (k : Case d)
    {evs : List (InvEv (Loc Ty) String)}
    (cert : ∀ l' ∈ k.sa.locs, RowEditEvents.AnswersIn d.context k.e k.sa l' evs)
    (nr : k.x.access.kind ≠ .read) :
    (∃ t, RowEdit.addressTy d.R.tc k.x.before (d.R.rootTy d.st.frames k.x.before)
      k.x.access.place = some t) ∨
    ∃ y0, k.x.access.place = Place.binding d.f.act y0 ∧
      RowEditEvents.BindingWrite d.b k.e y0 := by
  exact answered_place k.atEvent cert nr k.plain

/-- The names a whole-binding write may have are none of the names the references' roots read. -/
theorem binder_ne (k : Case d) (nonread : k.x.access.kind ≠ .read) {y0 : String}
    (write : RowEditEvents.BindingWrite d.b k.e y0) :
    y0 ≠ k.h.name ∧ (∀ x, y0 ≠ entryName x) ∧ ∀ x ∈ d.b.atomicBinders, y0 ≠ x := by
  have clause : y0 ∈ k.e.boundRefs ∨ (∃ t, d.b.decl? y0 = some (t, .own)) ∨
      (d.b.decl? y0 = none ∧ isEntryName y0 = false) := by
    rcases write with bound | begun | other
    · exact Or.inl bound
    · obtain ⟨x, p, g, _, he, _⟩ := Ev.begin_of_begun begun
      exact (nonread (k.beginReads x p g he)).elim
    · exact Or.inr other
  have atomicNo := binding_write_apart k.event_mem (fun y p g he => nonread (k.beginReads y p g he)) write
  obtain ⟨tn, hdecl⟩ := RowEditClass.qualified_ref k.witness.1.2.2.2.2.1
  refine ⟨?_, fun x => ?_, atomicNo⟩
  · intro eq
    rcases clause with m | ⟨t, hd⟩ | ⟨hd, _⟩
    · exact k.named (eq ▸ m)
    · rw [eq, hdecl] at hd
      cases hd
    · rw [eq, hdecl] at hd
      cases hd
  · obtain ⟨_, _, _, events, _⟩ := k.atEvent
    exact binding_write_entry events (fun y p g he => nonread (k.beginReads y p g he)) write x

/-- A covered edit cannot touch any atomic binder of the running activation.
This protection is available before proving equality of the stack root types. -/
theorem atomicBinderRootApart (k : Case d) {evs : List (InvEv (Loc Ty) String)}
    (cert : ∀ l' ∈ k.sa.locs, RowEditEvents.AnswersIn d.context k.e k.sa l' evs)
    (nonread : k.x.access.kind ≠ .read) (n : String) (hn : n ∈ d.b.atomicBinders) :
    k.x.access.place.root ≠ Root.binding d.f.act n := by
  rcases k.place_cases cert nonread with ⟨t, typed⟩ | ⟨y0, place, write⟩
  · obtain ⟨_, ref⟩ := RowEditEvents.atomic_ref d.toRowRun hn
    exact typed_root_apart d typed (fun t eq => by rw [ref] at eq; cases eq)
  · intro eq
    rw [place] at eq
    exact (k.binder_ne nonread write).2.2 n hn (Root.binding.inj eq).2

/-- The binding of the reference, and the binding a root reads, are not written. -/
theorem binds (k : Case d) {evs : List (InvEv (Loc Ty) String)}
    (cert : ∀ l' ∈ k.sa.locs, RowEditEvents.AnswersIn d.context k.e k.sa l' evs) :
    RowEdit.bindingsKept d.f.act k.h.name k.w.loc.root k.x.access := by
  by_cases nr : k.x.access.kind = .read
  · exact Or.inl nr
  rcases k.place_cases cert nr with ⟨t0, ad⟩ | ⟨y0, hplace, clause⟩
  · obtain ⟨_, _, _, events, _⟩ := k.atEvent
    exact typed_bindings_kept events k.member k.witness.1 rfl ad
  · obtain ⟨hn1, hn2, hn3⟩ := k.binder_ne nr clause
    refine .inr ⟨fun eq => ?_, ?_⟩
    · rw [hplace] at eq
      exact hn1 (Root.binding.inj eq).2
    · cases hr : k.w.loc.root with
      | refParam x =>
        show k.x.access.place.root ≠ Root.binding d.f.act (entryName x)
        intro eq
        rw [hplace] at eq
        exact hn2 x (Root.binding.inj eq).2
      | state x =>
        have atomic := RowBinding.state_root_at (d := d) k.prefix_of k.member k.witness.1.2.2.1 x
          (by rw [← loc_root_known k.w.loc]; exact hr)
        intro eq
        rw [hplace] at eq
        exact hn3 x atomic (Root.binding.inj eq).2
      | binding x => exact trivial
      | constant x => exact trivial

/-- The physical edit of the access is at a typed address or a whole binding. -/
theorem classified {evs : List (InvEv (Loc Ty) String)} (k : Case d)
    (cert : ∀ l' ∈ k.sa.locs, RowEditEvents.AnswersIn d.context k.e k.sa l' evs) :
    RowEdit.classified d.R.tc k.x.before (d.R.rootTy d.st.frames k.x.before) k.x.access
      (k.w.loc.storageStep d.R.tc (d.R.val d.m d.f) k.x.before d.f.act k.G) := by
  by_cases nr : k.x.access.kind = .read
  · exact Or.inl nr
  rcases k.place_cases cert nr with ⟨t, ad⟩ | ⟨y0, hplace, _⟩
  · exact Or.inr (Or.inr (Or.inl ⟨t, ad⟩))
  · exact Or.inr (Or.inl (by rw [hplace]; rfl))

/-- The access writes no descriptor word of a storage the selection holds a slot of. -/
theorem slots {evs : List (InvEv (Loc Ty) String)} (k : Case d)
    (answers : ∀ l' ∈ k.sa.locs, AnswersAt d k.x k.h k.sa l')
    (cert : ∀ l' ∈ k.sa.locs, RowEditEvents.AnswersIn d.context k.e k.sa l' evs) :
    slotWordsKept d.R.tc k.x.before (d.R.rootTy d.st.frames k.x.before) k.x.access k.w = true := by
  by_cases nr : k.x.access.kind = .read
  · simp [slotWordsKept, nr]
  · have ap := k.apart answers nr
    rcases k.place_cases cert nr with ⟨t, ad⟩ | ⟨y0, hplace, _⟩
    · exact RowEditClass.slot_words_kept (Or.inl ⟨t, ad⟩) ap.proper ap.base
    · exact RowEditClass.slot_words_kept (Or.inr (Or.inl (by rw [hplace]; rfl))) ap.proper ap.base

/-- A non-read access of the case keeps every selection `w0` of its holder
whose known path takes no referent step, beside the witness `k.w` the walk
carries: REF-2's tests read only what the binding holds, the places the
judgment's answers exclude are the same for both, and the proved walk keeps
what `w0`'s own known path reads (`RowEdit.rowEditKnown`). -/
theorem keeps_selected (k : Case d) (nr : k.x.access.kind ≠ .read) {w0 : RowSelection Ty}
    (known : w0.Known d.R.tc (d.R.val d.m d.f) d.f.act k.x.before (d.R.rootTy d.st.frames k.x.before) d.b k.h)
    (hd : .deref ∉ w0.loc.known.steps) :
    k.x.KeepsPath k.h w0 := by
  have held : w0.held = k.w.held := Option.some.inj (known.1.symm.trans k.witness.1.1)
  have targets : w0.targets = k.w.targets := by
    have places := known.2.1
    rw [held, k.witness.1.2.1] at places
    exact (Option.some.inj places).symm
  have tests : keepsPathTests d.strand (d.m.originOf d.strand) k.x.access w0 = true := by
    have same : keepsPathTests d.strand (d.m.originOf d.strand) k.x.access w0 =
        keepsPathTests d.strand (d.m.originOf d.strand) k.x.access k.w := by
      unfold keepsPathTests
      rw [held, targets]
    rw [same]
    exact k.tests_of k.answers
  obtain ⟨_, _, cert⟩ := k.certificate
  have ap := k.apart k.answers nr
  have proper : ∀ q ∈ w0.targets, machineRel.properPrefix k.x.access.place q = false := by
    rw [targets]
    exact ap.proper
  have base : ∀ b ∈ w0.held.base, k.x.access.place.covers b = false := by
    rw [held]
    exact ap.base
  obtain ⟨_, _, _, events, _⟩ := k.atEvent
  rcases k.place_cases cert nr with ⟨t, ad⟩ | ⟨y0, hplace, clause⟩
  · have binds := typed_bindings_kept events k.member known rfl ad
    have words := (RowEdit.rowEditKnown (lawful d) k.ranges k.x.advance hd binds tests
      (RowEdit.known_outside known fun _ => rfl) known
      (Or.inr (Or.inr (Or.inl ⟨t, ad⟩)))).1
    exact ⟨tests, words, RowEditClass.slot_words_kept (Or.inl ⟨t, ad⟩) proper base⟩
  · obtain ⟨hn1, hn2, hn3⟩ := k.binder_ne nr clause
    have binds : RowEdit.bindingsKept d.f.act k.h.name w0.loc.root k.x.access := by
      refine .inr ⟨fun eq => ?_, ?_⟩
      · rw [hplace] at eq
        exact hn1 (Root.binding.inj eq).2
      · cases hr : w0.loc.root with
        | refParam x =>
          show k.x.access.place.root ≠ Root.binding d.f.act (entryName x)
          intro eq
          rw [hplace] at eq
          exact hn2 x (Root.binding.inj eq).2
        | state x =>
          have atomic := RowBinding.state_root_at (d := d) k.prefix_of k.member known.2.2.1 x
            (by rw [← loc_root_known w0.loc]; exact hr)
          intro eq
          rw [hplace] at eq
          exact hn3 x atomic (Root.binding.inj eq).2
        | binding x => exact trivial
        | constant x => exact trivial
    have whole : k.x.access.place.path = [] := by rw [hplace]; rfl
    have words := (RowEdit.rowEditKnown (lawful d) k.ranges k.x.advance hd binds tests
      (RowEdit.known_outside known fun _ => rfl) known
      (Or.inr (Or.inl whole))).1
    exact ⟨tests, words, RowEditClass.slot_words_kept (Or.inr (Or.inl whole)) proper base⟩

/-- The conclusions of `RowEditShares` for the case. -/
theorem conclude (k : Case d)
    (editRoots : k.x.access.kind ≠ .read → d.R.rootTy d.st.frames k.x.after = d.R.rootTy d.st.frames k.x.before) :
    k.x.KeepsPath k.h k.w ∧
      k.w.observations d.R.tc (d.R.val d.m d.f) d.f.act k.G k.x.before k.x.after k.x.access ∧
      k.w.Witness d.R.tc (d.R.val d.m d.f) d.f.act k.G k.x.after (d.R.rootTy d.st.frames k.x.after)
        d.b k.h := by
  obtain ⟨evs, _, cert⟩ := k.certificate
  exact assemble RowEdit.rowEditWalk k editRoots (k.tests_of k.answers) (k.binds cert)
    (k.slots k.answers cert) (k.classified cert)

end Case

/-- A reference that survives the whole event has the judgment's answers for each location of
each of its static accesses. -/
theorem answers_of_survives {d : RowInput C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}
    {sa : SAccess Ty} {h : Holder Ty} (events : d.node.evs = pre ++ e :: post)
    (mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e)
    (popOnly : ∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none)
    (survives : h ∈ (evStep d.context (d.captures pre).input e).1.holders) (valid : h.invalid = none)
    {reach : List (StepR Ty) → Prop} : ∀ l' ∈ sa.locs, Answers d.context h sa l' reach := by
  obtain ⟨evs, sv, ans⟩ := event_answers events
  exact fun l' hl' => Answers.of_in sv valid survives (ans sa mem popOnly l' hl')

/-- `RowEditShares` for a reference that has the judgment's answers for the access's locations.
The row induction uses it at an assignment's write, whose holder the write itself may end, and at
an exchange's first write, for the reference its second operand goes through. -/
theorem sharesOfAnswers (d : RowInput C P Ty) (pre : List (Ev Ty)) (e : Ev Ty) (s : Store)
    (prior : List RowEvent) (G : TargetMap) (x : RowAccess d.toRowRun) (sa : SAccess Ty)
    (h : Holder Ty) (w : RowSelection Ty)
    (boundary : d.boundary pre s prior) (prefixFacts : d.prefixFacts pre s prior)
    (atEvent : x.atEvent pre e sa) (facts : x.factsAt sa)
    (popOnly : ∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none)
    (compare : CompareAt d.context (d.R.val d.m d.f) d.m.store x.before d.f.act)
    (select : ∃ (l : Loc Ty) (y : Sel), l ∈ sa.locs ∧
      l.selectsUnder d.R.tc (d.R.val d.m d.f) x.before d.f.act G y ∧ x.access.place ∈ y.places)
    (roots : x.access.kind ≠ .read → d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before)
    (beginReads : ∀ n p guard, e = .atomicBegin n p guard → x.access.kind = .read)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : h ∈ (d.captures pre).input.holders)
    (answers : ∀ l' ∈ sa.locs, AnswersAt d x h sa l')
    (valid : h.invalid = none) (named : h.name ∉ e.boundRefs)
    (witness : w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.before (d.R.rootTy d.st.frames x.before) d.b h) :
    x.KeepsPath h w ∧ w.observations d.R.tc (d.R.val d.m d.f) d.f.act G x.before x.after x.access ∧
      w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.after (d.R.rootTy d.st.frames x.after) d.b h :=
  let k : Case d := ⟨pre, e, s, prior, G, x, sa, h, w, boundary, prefixFacts, atEvent, facts, popOnly,
    compare, select, beginReads, shared, member, answers, valid, named, witness⟩
  k.conclude roots

/-- The access proof of the row induction. `RowPopShares` covers the end take's
last-slot consumption and length write. The begin's binder write belongs to
the scope argument of the row induction. -/
theorem rowEditShares : RowEditShares := by
  intro C P Ty _ _ d pre e s prior G x sa h w
  dsimp only
  intro boundary prefixFacts atEvent facts popOnly compare select roots beginReads shared member survives
    valid named witness
  obtain ⟨post, _, _, events, access, _⟩ := id atEvent
  have mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e := by simp [access]
  exact sharesOfAnswers d.toInput pre e s prior G x sa h w boundary prefixFacts atEvent facts popOnly compare select
    roots beginReads shared member (answers_of_survives (d := d.toInput) events mem popOnly survives valid)
    valid named witness

end Kernel.RowEditAccess
