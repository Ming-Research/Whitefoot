module

public import Whitefoot.OwnProofs.EventCut

/-!
# The place each access of an event reads (part L4)

The judgment judges each place an event names in a state it reaches between
two of the event's accesses, after the operands before it. This file says so of
the event alone, in the state before it (`EventJudged`): which bindings the
operands before a place took, that the place is ready in the state after them,
and that no symbol of it is captured from a binding they took (`Judges`).

An event that is no assignment, update, exchange or end take resolves its
places, reads or consumes them, and writes nothing but whole bindings
(`binding_event`, with `Handles`). The lemmas before it take an event's
accesses apart one group at a time: a run of operands (`args_split`,
`leaves_split`), the reads of a place's resolution (`resolve_split`), and an
access of the place itself after them (`take_split`). Each says that the access
is in the group, where `Handles` gives what is to be shown of it, or that it
comes after the group.

A place is resolved with the operands of its keys and with its computed
offsets, and each of them supplies some of the reads (`Supplier`). The judgment
judges every supplier in the state that judges the place itself
(`Formed.supplier`), so what it says of the place it says of each of them, and
each read is of one of them (`Names`).

Before a read or a consumption an event has only read, taken operands and, in
an update, taken its target (`Since`). So each of them is of a place judged
where the event has done no more than that (`judged_place`). The proof that a
row goes on and the proof that its reads are typed both use these lemmas, and
neither a row nor a store occurs in them.
-/

@[expose] public section


namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

section Lists
variable {Ty : Type} [DecidableEq Ty]

/-- Where an element of a list in two parts lies. -/
theorem split_append {α : Type} {x : α} {ys right : List α} : ∀ (xs left : List α), xs ++ ys = left ++ x :: right →
    (∃ r, xs = left ++ x :: r) ∨ ∃ l, left = xs ++ l ∧ ys = l ++ x :: right
  | [], left, h => .inr ⟨left, rfl, h⟩
  | y :: xs, [], h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact .inl ⟨xs, by rw [h.1]; rfl⟩
  | y :: xs, z :: left, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases split_append xs left h with ⟨r, eq⟩ | ⟨l, eq, rest⟩
    · exact .inl ⟨r, by rw [eq]; rfl⟩
    · exact .inr ⟨l, by rw [eq]; rfl, rest⟩

end Lists

section Words
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty} {b : RPlace Ty} {t : Ty} {w : Nat}

/-- A place whose last slot may be named goes through a reference variable
wherever it has a referent step, and so does a word of it. -/
theorem named_word (named : Named c a b) (typed : stepsTyped c.tc c.body (b.extend [.part t .last]) = true) :
    Named c a (b.extend [.measure w]) := by
  refine ⟨fun _ through mem => ?_, named.root, fun s hs i hi => ?_, fun i hi => named.keyed i ?_⟩
  · have direct := no_deref typed ⟨.part t .last, by simp [RPlace.extend], rfl⟩
      ((FirstEvent.holder_extend _ _ _ (by simp)).trans
        ((FirstEvent.holder_extend _ _ _ (by simp)).symm.trans through))
    refine direct (List.mem_append_left _ ((List.mem_append.mp mem).resolve_right ?_))
    simp
  · rcases List.mem_append.mp hs with hs | hs
    · exact named.syms s hs i hi
    · rw [List.mem_singleton.mp hs] at hi
      cases hi
  · exact (List.mem_append.mp hi).resolve_right (by simp)

theorem ready_word (ready : FirstEvent.Ready c a b) : FirstEvent.Ready c a (b.extend [.measure w]) :=
  ⟨fun x hx => ready.1 x ((FirstEvent.holder_extend c b [.measure w] (by simp)).symm.trans hx),
    fun x hx => ready.2 x ((FirstEvent.owner_extend c b [.measure w] (by simp)).symm.trans hx)⟩

omit [DecidableEq Ty] in
theorem parts_word (parts : namesPart b = false) : namesPart (b.extend [.measure w]) = false := by
  have h := cut_parts parts b.steps.length w
  rwa [show b.take b.steps.length = b by simp [RPlace.take]] at h

/-- The last slot of a ready window is ready too. -/
theorem ready_last (ready : FirstEvent.Ready c a b) : FirstEvent.Ready c a (b.extend [.part t .last]) :=
  ⟨fun x hx => ready.1 x ((FirstEvent.holder_extend c b [.part t .last] (by simp)).symm.trans hx),
    fun x hx => ready.2 x ((FirstEvent.owner_extend c b [.part t .last] (by simp)).symm.trans hx)⟩

theorem named_last (named : Named c a b) (typed : stepsTyped c.tc c.body (b.extend [.part t .last]) = true) :
    Named c a (b.extend [.part t .last]) := by
  refine ⟨no_deref typed, named.root, fun s hs i hi => ?_, fun i hi => named.keyed i ?_⟩
  · rcases List.mem_append.mp hs with hs | hs
    · exact named.syms s hs i hi
    · rw [List.mem_singleton.mp hs] at hi
      cases hi
  · exact (List.mem_append.mp hi).resolve_right (by simp)

end Words

section Static
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty} {a b : AState Ty} {gone : List String} {e : Ev Ty}
  {n : Nat} {left right : List (SAccess Ty)} {sa : SAccess Ty}

omit [DecidableEq Ty] in
/-- A reference a map's key in a named place is read through holds a value
before the event, so it is valid there. -/
theorem named_keys {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} (inv : RowOwners.RInv c a) (named : Named c a p) :
    ∀ x, KeyRef c p x → FirstEvent.Valid a.holders x := by
  rintro x ⟨i, hi, var, holder⟩
  have ref := (RowOperands.holder_some holder).1
  obtain ⟨y, found, rfl⟩ := Option.map_eq_some_iff.mp var
  have readable := named.syms _ (written_sub hi) i (by simp [StepR.syms]) y found
  unfold AState.readable at readable
  rcases Bool.or_eq_true_iff.mp readable with alive | valid
  · have own := inv.own _ (List.contains_iff_mem.mp alive)
    obtain ⟨t, decl⟩ := own_decl own
    simp [Body.isRef, decl] at ref
  · obtain ⟨g, found', ok⟩ := any_witness valid
    exact ⟨g, found', Option.isNone_iff_eq_none.mp ok⟩

/-- The access `sa` is a read made at the place `p` while a place that `p`
supplies is resolved, or an access of `p` itself that is no write. -/
inductive Names (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (sa : SAccess Ty) : Prop where
  | resolves (mem : InputRead kw c a p sa) : Names kw c a p sa
  | itself (kind : AccessKind) (mark : Bool) (nw : kind ≠ .write) (eq : sa = ⟨kind, resolve a p, mark, some p, none⟩) :
      Names kw c a p sa

omit [DecidableEq Ty] in
/-- Each read of a place's resolution is of one of the places it is resolved
with. -/
theorem resolution_names {p : RPlace Ty} (mem : sa ∈ resolveAccesses kw c a p) :
    ∃ r, Supplier c.body p r ∧ Names kw c a r sa := by
  obtain ⟨r, reached, at_ | ⟨_, value⟩⟩ := supplied mem
  · exact ⟨r, reached, .resolves at_⟩
  · exact ⟨r, reached, .itself .read false (by simp) (valueRead_mem value)⟩

omit [DecidableEq Ty] in
/-- An operand's own access comes after the reads of its resolution. -/
theorem operand_access {x : Arg Ty} {left right : List (SAccess Ty)} {sa : SAccess Ty}
    (eq : RowOperands.argAccesses kw c a x = left ++ sa :: right) : (∀ s ∈ left, s.kind = .read) ∧
      ∃ p, FirstEvent.argPlace x = some p ∧ (sa ∈ resolveAccesses kw c a p ∨
        ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve a p, false, some p, none⟩) := by
  have one : ∀ {p : RPlace Ty} {kind : AccessKind}, kind ≠ .write →
      resolveAccesses kw c a p ++ [⟨kind, resolve a p, false, some p, none⟩] = left ++ sa :: right →
      (∀ s ∈ left, s.kind = .read) ∧ (sa ∈ resolveAccesses kw c a p ∨
        ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve a p, false, some p, none⟩) := by
    intro p kind nw eq
    rcases split_append _ _ eq with ⟨r, eq⟩ | ⟨l, eq, rest⟩
    · exact ⟨fun s hs => resolveAccesses_read (eq ▸ List.mem_append_left _ hs), .inl (by rw [eq]; simp)⟩
    · cases l with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at rest
        rw [List.append_nil] at eq
        exact ⟨fun s hs => resolveAccesses_read (eq ▸ hs), .inr ⟨kind, nw, rest.1.symm⟩⟩
      | cons y l => simp at rest
  cases x with
  | ref p =>
    have eq : resolveAccesses kw c a p = left ++ sa :: right := eq
    exact ⟨fun s hs => resolveAccesses_read (eq ▸ List.mem_append_left _ hs), p, rfl, .inl (by rw [eq]; simp)⟩
  | own l =>
    cases l with
    | lit v => simp [RowOperands.argAccesses, leafAccesses] at eq
    | use p m =>
      cases m with
      | bare =>
        have eq : resolveAccesses kw c a p ++ valueRead kw c a p = left ++ sa :: right := eq
        rcases valueRead_cases kw c a p with none_ | read
        · rw [none_, List.append_nil] at eq
          exact ⟨fun s hs => resolveAccesses_read (eq ▸ List.mem_append_left _ hs), p, rfl, .inl (by rw [eq]; simp)⟩
        · rw [read] at eq
          obtain ⟨reads, at_⟩ := one (kind := .read) (by simp) eq
          exact ⟨reads, p, rfl, at_⟩
      | move =>
        obtain ⟨reads, at_⟩ := one (kind := .consume) (by simp) eq
        exact ⟨reads, p, rfl, at_⟩

omit [DecidableEq Ty] in
/-- The operand that makes an access, and the accesses of the operands before
it. -/
theorem attempted_operand {xs : List (Arg Ty)} {left right : List (SAccess Ty)} {sa : SAccess Ty}
    (inside : xs.flatMap (RowOperands.argAccesses kw c a) = left ++ sa :: right) :
    ∃ l x r left' p, xs = l ++ x :: r ∧ left = l.flatMap (RowOperands.argAccesses kw c a) ++ left' ∧
      (∀ s ∈ left', s.kind = .read) ∧ FirstEvent.argPlace x = some p ∧
        ∃ q, Supplier c.body p q ∧ Names kw c a q sa := by
  obtain ⟨l, x, r, left', right', hx, one, len⟩ := flatMap_at _ xs left.length sa (by
    rw [inside, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl)
  have before : left = l.flatMap (RowOperands.argAccesses kw c a) ++ left' := by
    have whole := inside
    rw [hx, List.flatMap_append, List.flatMap_cons, one, List.append_assoc, ← List.append_assoc] at whole
    exact (List.append_inj_left whole (by rw [List.length_append]; omega)).symm
  obtain ⟨reads, p, hp, at_⟩ := operand_access one
  refine ⟨l, x, r, left', p, hx, before, reads, hp, ?_⟩
  rcases at_ with mem | ⟨kind, nw, eq⟩
  · exact resolution_names mem
  · exact ⟨p, .self, .itself kind false nw eq⟩

omit [DecidableEq Ty] in
/-- An operand makes the reads of its place's resolution. -/
theorem argument_reads {x : Arg Ty} {p : RPlace Ty} (hp : FirstEvent.argPlace x = some p) {sa : SAccess Ty}
    (mem : sa ∈ resolveAccesses kw c a p) : sa ∈ RowOperands.argAccesses kw c a x := by
  cases x with
  | ref q =>
    obtain rfl := Option.some.inj hp
    exact mem
  | own u =>
    cases u with
    | lit v => cases hp
    | use q m =>
      obtain rfl := Option.some.inj hp
      cases m <;> exact List.mem_append_left _ mem

/-- What the state before an accepted operand gives of its place. -/
theorem operand_ready {b : AState Ty} {x : Arg Ty} (clean : (FirstEvent.argStep c (b, []) x).2 = []) {p : RPlace Ty}
    (hp : FirstEvent.argPlace x = some p) :
    FirstEvent.Ready c b p ∧ namesPart p = false ∧ KeysClean c b p := by
  cases x with
  | own l =>
    cases l with
    | lit v => cases hp
    | use q m =>
      obtain rfl := Option.some.inj hp
      have judged : (useLeaf c b (.use q m)).2 = [] := clean
      cases ok : accessRejection c b q with
      | some r => simp [useLeaf, ok] at judged
      | none => exact ⟨FirstEvent.access ok, no_part ok, .access ok⟩
  | ref q =>
    obtain rfl := Option.some.inj hp
    have none_ : formationRejection c b q = none := by
      simpa using (List.append_eq_nil_iff.mp clean).2
    exact ⟨FirstEvent.formation none_, (RowPrefixReferencesProof.formation_checks none_).1, .formation none_⟩

/-- References that keys judged are read through are valid. -/
theorem _root_.Kernel.FirstAccess.KeysClean.valid {p : RPlace Ty} (h : KeysClean c a p) :
    ∀ x, KeyRef c p x → FirstEvent.Valid a.holders x := by
  obtain ⟨s, narrow, ok⟩ := h
  exact fun x ref => narrow.valid x (keys_valid ok x ref)

/-- Operands without computed offsets have none that is rejected. -/
theorem no_offsets : ∀ (xs : List (Arg Ty)) (st : AState Ty),
    (∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → computedInputs c.body c.body.inlineOffsets p = []) →
    laterOffsetRejections c st xs = []
  | [], _, _ => by simp only [laterOffsetRejections]
  | x :: xs, st, plain => by
    have rest := fun s => no_offsets xs s fun y hy => plain y (List.mem_cons_of_mem _ hy)
    rcases x with (v | ⟨q, m⟩) | q
    · simp only [laterOffsetRejections]
      exact rest _
    · simp only [laterOffsetRejections, plain _ List.mem_cons_self q rfl]
      exact rest _
    · simp only [laterOffsetRejections, plain _ List.mem_cons_self q rfl]
      exact rest _

/-- What an operand takes, one of its accesses consumes. -/
theorem taken_access {kw : ReadWidths} {c : Ctx Ty} {a : AState Ty} {l : List (Arg Ty)} {y : String}
    (taken : y ∈ l.flatMap (takes c)) : ∃ sa ∈ l.flatMap (RowOperands.argAccesses kw c a), sa.kind = .consume ∧
      Strikes sa y := by
  obtain ⟨z, hz, taken⟩ := List.mem_flatMap.mp taken
  cases z with
  | ref q => cases taken
  | own u =>
    cases u with
    | lit v => cases taken
    | use q m =>
      cases m with
      | bare => cases taken
      | move =>
        have own : ownRoot c q = some y := by simpa [takes] using taken
        obtain ⟨root, _, plain⟩ := RowOperands.ownRoot_some own
        exact ⟨⟨.consume, resolve a q, false, some q, none⟩, List.mem_flatMap.mpr ⟨_, hz,
          List.mem_append_right _ (List.mem_singleton_self _)⟩, rfl, q, RowEditEvents.resolve_own own, root, plain⟩

omit [DecidableEq Ty] in
theorem source_place {ls : List (Leaf Ty)} {p : RPlace Ty} {m : Spell} (mem : .use p m ∈ ls) :
    p ∈ ls.filterMap (fun | .use q _ => some q | .lit _ => none) :=
  List.mem_filterMap.mpr ⟨_, mem, rfl⟩

omit [DecidableEq Ty] in
/-- A place resolves alike in states whose variables name the same locations. -/
theorem resolve_same {kw : ReadWidths} {c : Ctx Ty} {a a' : AState Ty} (same : ∀ q, resolve a' q = resolve a q)
    (p : RPlace Ty) : resolveAccesses kw c a' p = resolveAccesses kw c a p := by
  have keys : keyAccesses kw c.body a' = keyAccesses kw c.body a := by
    funext i
    unfold keyAccesses
    split
    · simp only [same]
    · rfl
  have steps : ∀ (k f : Sym → List (SAccess Ty)) q,
      resolveWithKeys k c a' q f = resolveWithKeys k c a q f := by
    intro k f q
    simp only [resolveWithKeys, same]
  have value : ∀ q, valueRead kw c a' q = valueRead kw c a q := by
    intro q
    simp only [valueRead, same]
  simp only [resolveAccesses, resolveInputs, keys, steps, value, same]

/-- An accepted assignment's target has its keys read through references that
are valid after the operands. -/
theorem assign_keys {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {s : Src Ty} (clean : (evStep c a (.assign p s)).2 = []) :
    KeysClean c (useLeaves c a s.leaves).1 p := by
  have ok : keyRejection c (useLeaves c a s.leaves).1 p = none := by
    simp only [evStep] at clean
    split at clean
    · simp at clean
    · rename_i held
      split at held
      · exact (Option.or_eq_none_iff.mp held).2
      · exact held
  exact ⟨_, .refl _, ok⟩

/-! ## What the judgment says of an event -/

/-- What the judgment says of an event of a node of an accepted
program, `a` the state before it: it rejects nothing, the places it names and
the symbols it captures are formed and readable, no captured binding is read
after an access that consumed it, and its arguments are apart. -/
structure EventJudged (c : Ctx Ty) (a : AState Ty) (e : Ev Ty) : Prop where
  inv : RowOwners.RInv c a
  good : Joins.Good (RowBinding.StateRoot c.body) a
  clean : (evStep c a e).2 = []
  named : ∀ p ∈ e.places, Named c a p
  syms : ∀ i ∈ e.captures, ∀ x, c.body.syms.find? (·.1 == i) = some x → a.readable x.2 = true
  direct : ∀ p ∈ e.places, stepsTyped c.tc c.body p = true
  kept : readsKept ((e.capturesIn c.body).filterMap fun i => (c.body.syms.find? (·.1 == i)).map (·.2))
    (evAccesses oneRead c a 0 e) = true
  apart : argumentsApart c a e = true
  later : laterArgumentRejections c a e = []
  origins : originsFormed c.tc c.body = true
  typed : ∃ prog fn, evTyped c.tc prog fn c.body e = true
  inputs : KeyInputs c a e

/-- The judgment says so of each event of a node of a judged
program. -/
theorem EventJudged.of_node {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {fn j : Nat}
    {b : Body Ty} {node : Node Ty} {input : AState Ty} (checked : accepted tc pr prog = true)
    (formed : programFormed tc pr prog = true) (apart : programArgsApart tc pr prog = true)
    (calls : callsTyped tc prog = true) (names : namesFormed prog = true) (places : programPlacesNamed tc pr prog = true)
    (body : prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (ins : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some input))
    {pre post : List (Ev Ty)} {e : Ev Ty} (split : node.evs = pre ++ e :: post) :
    EventJudged (ctxAt tc (pr fn) b j) (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) input) e := by
  have before : ∀ x ∈ pre, x ∈ node.evs := fun x hx => by rw [split]; exact List.mem_append_left _ hx
  have here : e ∈ node.evs := by rw [split]; simp
  obtain ⟨inv, ok⟩ := RowOwners.state_facts checked formed calls names body atNode ins
  have typed := callsTyped_at calls body (List.mem_of_getElem? atNode) here
  have named := RowPart.named_of places calls body atNode ins split
  have at_ : nodeAt? tc prog pr fn j = some (ctxAt tc (pr fn) b j, input, node) := by
    simp [nodeAt?, body, ins, atNode, ctxAt]
  refine ⟨inv.events (prog := prog) (fn := fn) fun x hx => ok x (before x hx),
    RowBinding.good_after checked formed calls body atNode ins before, event_not_rejected checked at_ pre e post split,
    named.1, named.2, typed.2.1, (Bool.and_eq_true_iff.mp (RowOwners.evs_check _ places body atNode ins split)).2, ?_,
    laterArguments_of_accepted checked body atNode ins split, callsTyped_formedOrigins calls body, ⟨_, _, typed.1⟩,
    RowPart.inputs_of places calls body atNode ins split⟩
  unfold programArgsApart at apart
  have af := List.all_eq_true.mp apart fn (List.mem_range.mpr (List.getElem?_eq_some_iff.mp body).1)
  simp only [body] at af
  have aj := List.all_eq_true.mp af j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp atNode).1)
  simp only [ins, atNode, Option.bind_some, id] at aj
  change nodeArgsApart (ctxAt tc (pr fn) b j) input node.evs = true at aj
  rw [split] at aj
  exact RowShares.nodeArgs_split _ pre input e _ aj

/-- What the judgment says of a place it judges in the state `b`, after
operands evaluated from `a` that took the bindings `gone`. -/
structure Judges (c : Ctx Ty) (a b : AState Ty) (gone : List String) (p : RPlace Ty) : Prop where
  operands : Operands c a b gone
  ready : FirstEvent.Ready c b p
  keys : ∀ x, KeyRef c p x → FirstEvent.Valid b.holders x
  named : Named c a p
  captured : ∀ y, Captured c p y → a.readable y = true ∧ y ∉ gone

/-- Each reference variable the reads of the place go through is valid before
the event. -/
theorem Judges.valid {p : RPlace Ty} (U : Judges c a b gone p) (x : String) (through : Through c p x) :
    FirstEvent.Valid a.holders x := by
  rcases through with holder | key
  · exact U.operands.restricts.valid x (U.ready.1 x holder)
  · exact U.operands.restricts.valid x (U.keys x key)

theorem Judges.no_state {p : RPlace Ty} (U : Judges c a b gone p) : ∀ z, p.root ≠ .state z := by
  intro z hz
  rcases U.named.root with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rw [hx] at hz <;> cases hz

omit [DecidableEq Ty] in
/-- A binding an operand took is no reference variable. -/
theorem Operands.plain (O : Operands c a b gone) {y : String} (hy : y ∈ gone) : c.body.isRef y = false := by
  obtain ⟨t, decl⟩ := own_decl (O.dead y hy).1
  simp [Body.isRef, decl]

/-- What the judgment says of a place the event `e` is resolved with, where it
is judged in the state `b`: a place the event names, a computed offset or the
operand of a key. -/
structure Formed (c : Ctx Ty) (a b : AState Ty) (e : Ev Ty) (p : RPlace Ty) : Prop where
  checks : e.checksInputs c.body p
  captures : ∀ s ∈ p.steps, ∀ i ∈ s.syms, i ∈ e.capturesIn c.body
  typed : stepsTyped c.tc c.body p = true
  clean : KeysClean c b p
  ready : FirstEvent.Ready c b p
  parts : namesPart p = false
  named : Named c a p

theorem EventJudged.place_formed (J : EventJudged c a e) {p : RPlace Ty} (mem : p ∈ e.places)
    (ready : FirstEvent.Ready c b p) (parts : namesPart p = false) (clean : KeysClean c b p) : Formed c a b e p :=
  ⟨Ev.checksInputs_start (List.mem_append_left _ mem), fun s hs _ hi =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨p, List.mem_append_left _ mem, List.mem_flatMap.mpr ⟨s, hs, hi⟩⟩)),
    J.direct p mem, clean, ready, parts, J.named p mem⟩

theorem EventJudged.offset_formed (J : EventJudged c a e) {p r : RPlace Ty} (mem : p ∈ e.places)
    (used : r ∈ computedInputs c.body c.body.inlineOffsets p) (ok : accessRejection c b r = none) :
    Formed c a b e r := by
  obtain ⟨input, below⟩ := Ev.checksInputs_offset (List.mem_append_left _ mem) used
  obtain ⟨typed, _, keys⟩ := originsFormed_offset J.origins used
  exact ⟨below, fun s hs i hi => Ev.input_capture input hs hi, typed, .access ok, FirstEvent.access ok, no_part ok,
    no_deref typed, J.inputs.roots r input, fun s hs i hi => J.inputs.syms i (Ev.input_capture input hs hi),
    fun i hi x var => keysTyped_saved keys hi var⟩

/-- The judgment of a place's keys judges the operand of each of them. -/
theorem Formed.key {r q : RPlace Ty} (F : Formed c a b e r) (I : KeyInputs c a e) {i : Sym} (step : .key i ∈ r.steps)
    (defn : (i, q) ∈ c.body.directKeys) : Formed c a b e q := by
  have order := I.order
  obtain ⟨s, narrow, clean⟩ := F.clean
  obtain ⟨input, below⟩ := Ev.checksInputs_step order F.checks step defn
  have valid := key_direct_operand order clean (written_step step (by simp)) defn
  have typed := directSteps order defn
  exact ⟨below, fun s hs i hi => Ev.input_capture input hs hi, typed, ⟨s, narrow, (Option.or_eq_none_iff.mp valid).2⟩,
    narrow.back (FirstEvent.access valid), no_part valid, no_deref typed, I.roots q input,
    fun s hs i hi => I.syms i (Ev.input_capture input hs hi), fun j hj x var => input_key_typed order defn hj var⟩

/-- So the state that judges a place and its computed offsets judges all that
the place is resolved with. -/
theorem Formed.supplier {p r : RPlace Ty} (F : Formed c a b e p) (I : KeyInputs c a e)
    (offsets : ∀ r ∈ computedInputs c.body c.body.inlineOffsets p, Formed c a b e r) (reached : Supplier c.body p r) :
    Formed c a b e r := by
  induction reached with
  | self => exact F
  | offset used => exact offsets _ used
  | key _ step defn ih => exact ih.key I step defn

theorem Formed.judges {p : RPlace Ty} (F : Formed c a b e p) (O : Operands c a b gone)
    (apart : ∀ y ∈ gone, ¬ Captured c p y) : Judges c a b gone p :=
  ⟨O, F.ready, F.clean.valid, F.named, fun y cap => ⟨by
    obtain ⟨s, hs, i, hi, z, found, rfl⟩ := cap
    exact F.named.syms s hs i hi z found, fun taken => apart y taken cap⟩⟩

/-- A place that a place of the event is resolved with is one whose captured
values the event's form speaks of, and so are the operands of its keys. -/
theorem supplier_input {p q : RPlace Ty} (order : directKeysOrdered c.tc c.body [] c.body.directKeys = true)
    (mem : p ∈ e.places ++ e.guardPlaces) (reached : Supplier c.body p q) :
    (q = p ∨ q ∈ e.keyInputs c.body) ∧ e.checksInputs c.body q := by
  induction reached with
  | self => exact ⟨.inl rfl, Ev.checksInputs_start mem⟩
  | offset used =>
    obtain ⟨input, below⟩ := Ev.checksInputs_offset mem used
    exact ⟨.inr input, below⟩
  | key _ step defn ih =>
    obtain ⟨input, below⟩ := Ev.checksInputs_step order ih.2 step defn
    exact ⟨.inr input, below⟩

/-- Every place that `p` is resolved with is judged before any operand. -/
abbrev Bares (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop :=
  ∀ r, Supplier c.body p r → Judges c a a [] r ∧ namesPart r = false

theorem Formed.bares {p : RPlace Ty} (F : Formed c a a e p) (I : KeyInputs c a e) (start : Operands c a a [])
    (plain : computedInputs c.body c.body.inlineOffsets p = []) : Bares c a p := by
  intro r reached
  have G := F.supplier I (by rw [plain]; simp) reached
  exact ⟨G.judges start (by simp), G.parts⟩

/-- Only a later argument of an update has a computed offset. -/
theorem EventJudged.plain (J : EventJudged c a e) (other : ∀ q f args ws, e ≠ .update q f args ws) :
    ∀ p ∈ e.places, computedInputs c.body c.body.inlineOffsets p = [] :=
  fun _ mem => eager_place J.inputs.eager mem other

theorem EventJudged.access_bares (J : EventJudged c a e) {p : RPlace Ty} (mem : p ∈ e.places)
    (plain : computedInputs c.body c.body.inlineOffsets p = []) (ok : accessRejection c a p = none) : Bares c a p :=
  (J.place_formed mem (FirstEvent.access ok) (no_part ok) (.access ok)).bares J.inputs
    (.start J.inv J.good.liveNodup) plain

theorem EventJudged.formation_bares (J : EventJudged c a e) {p : RPlace Ty} (mem : p ∈ e.places)
    (plain : computedInputs c.body c.body.inlineOffsets p = []) (ok : formationRejection c a p = none) : Bares c a p :=
  (J.place_formed mem (FirstEvent.formation ok) (RowPrefixReferencesProof.formation_checks ok).1 (.formation ok)).bares
    J.inputs (.start J.inv J.good.liveNodup) plain

/-- A place judged before any operand. -/
theorem EventJudged.bare (J : EventJudged c a e) {p : RPlace Ty} (ready : FirstEvent.Ready c a p) (named : Named c a p) :
    Judges c a a [] p :=
  ⟨.start J.inv J.good.liveNodup, ready, named_keys J.inv named, named, by
    rintro x ⟨s, hs, i, hi, y, found, rfl⟩
    exact ⟨named.syms s hs i hi y found, by simp⟩⟩

/-- An operand of an event is rooted at no state. -/
theorem EventJudged.rooted (J : EventJudged c a e) {xs : List (Arg Ty)}
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) : ∀ y ∈ xs, Rooted y := by
  rintro y hy q m rfl z hz
  rcases (J.named q (places _ hy q rfl)).root with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rw [hw] at hz <;> cases hz

/-- Only the formation of a map's entries adds a keys step. -/
theorem no_keys {p : RPlace Ty} (typed : stepsTyped c.tc c.body p = true) (k : Sym) : .keys k ∉ p.steps := by
  intro mem
  obtain ⟨_, steps⟩ := slot_path_typed typed (List.any_eq_true.mpr ⟨_, mem, rfl⟩)
  obtain ⟨n, lt, at_⟩ := List.getElem_of_mem mem
  have here := steps n lt
  have get : p.steps[n]? = some (.keys k) := by rw [List.getElem?_eq_getElem lt, at_]
  cases ty : c.body.placeTy c.tc (p.take n) <;> simp [slotStepTyped, ty, get] at here

/-- What the reads of the binding a captured value is of ask: none of them
comes after an access that consumed a place of that binding. -/
theorem EventJudged.captured (J : EventJudged c a e) {A B : List (SAccess Ty)} (eq : evAccesses oneRead c a 0 e = A ++ B)
    {p : RPlace Ty} (F : Formed c a b e p)
    (later : ∀ sb ∈ resolveWithKeys (originAccesses oneRead c a) c a p, sb ∈ B)
    {sa : SAccess Ty} (first : sa ∈ A) (consumes : sa.kind = .consume) {x : String}
    (hit : (sa.locs.any fun l => l.root == .binding x) = true) : ¬ Captured c p x := by
  rintro ⟨s, hs, i, hi, y, found, rfl⟩
  have kept := J.kept
  rw [eq] at kept
  have written : ∀ k, s ≠ .keys k := by
    rintro k rfl
    exact no_keys F.typed k hs
  obtain ⟨sb, mem, reads, bound⟩ := symbol_read (kw := oneRead) (c := c) (a := a) J.origins hs written hi found
  exact readsKept_split kept first consumes hit (List.mem_filterMap.mpr
    ⟨i, F.captures s hs i hi, by simp only [found, Option.map_some]⟩) (later sb mem) reads bound

/-- What a list of operands took, one of its accesses consumed: a place that is
resolved after them captures no value of it. -/
theorem EventJudged.captured_after (J : EventJudged c a e) {xs : List (Arg Ty)} {lead rest : List (SAccess Ty)}
    (made : evAccesses oneRead c a 0 e = (lead ++ xs.flatMap (RowOperands.argAccesses oneRead c a)) ++ rest) {p : RPlace Ty}
    (F : Formed c a b e p) (later : ∀ sb ∈ resolveWithKeys (originAccesses oneRead c a) c a p, sb ∈ rest) {y : String}
    (taken : y ∈ xs.flatMap (takes c)) : ¬ Captured c p y := by
  obtain ⟨sb, sits, consumes, strikes⟩ := taken_access (kw := oneRead) (a := a) taken
  exact J.captured made F later (List.mem_append_right _ sits) consumes strikes.hit

/-- What a list of accesses that take operands does to the bindings: each that
is no read consumes from one taken. -/
def Struck (gone : List String) (left : List (SAccess Ty)) : Prop :=
  ∀ s ∈ left, s.kind ≠ .read → s.kind = .consume ∧ ∃ y ∈ gone, Strikes s y

/-- The state that judges an operand after others, `l`, from `st`: what they
took is not live in it, and it judges each place the operand is resolved with. -/
theorem EventJudged.operand_state (J : EventJudged c a e) {xs : List (Arg Ty)} {st : AState Ty}
    (start : Operands c a st []) (clean : (RowEditEvents.argsFrom c xs st []).2 = [])
    (offsets : laterOffsetRejections c st xs = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) {l r : List (Arg Ty)} {x : Arg Ty}
    (hx : xs = l ++ x :: r) {p : RPlace Ty} (hp : FirstEvent.argPlace x = some p) :
    Operands c a (RowEditEvents.argsFrom c l st []).1 (l.flatMap (takes c)) ∧
      (∀ y ∈ l, ∀ p, y = .own (.use p .move) → ∃ z, ownRoot c p = some z) ∧
      FirstEvent.Restricts st (RowEditEvents.argsFrom c l st []).1 ∧
      ∀ q, Supplier c.body p q → Formed c a (RowEditEvents.argsFrom c l st []).1 e q := by
  have within : ∀ y ∈ l, y ∈ xs := fun y hy => by rw [hx]; exact List.mem_append_left _ hy
  have mem : p ∈ e.places := places x (by rw [hx]; simp) p hp
  have rooted := J.rooted places
  rw [hx] at clean offsets
  obtain ⟨b, O, accepted, owns, narrow, judged, rfl⟩ := operands_at l start (fun y hy => rooted y (within y hy)) clean
  rw [List.nil_append] at O
  obtain ⟨ready, parts, keys⟩ := operand_ready accepted hp
  exact ⟨O, owns, narrow, fun q reached => (J.place_formed mem ready parts keys).supplier J.inputs
    (fun r used => J.offset_formed mem used (judged offsets p hp r used)) reached⟩

/-- An operand judged after others, which an event evaluates after the accesses
`lead`. The state `st` is the one the operands are judged from. -/
theorem EventJudged.operand (J : EventJudged c a e) {xs : List (Arg Ty)} {lead : ReadWidths → List (SAccess Ty)}
    {rest : ReadWidths → Nat → List (SAccess Ty)}
    (made : ∀ kw k, evAccesses kw c a k e = lead kw ++ (xs.flatMap (RowOperands.argAccesses kw c a) ++ rest kw k))
    {st : AState Ty} (start : Operands c a st []) (clean : (RowEditEvents.argsFrom c xs st []).2 = [])
    (offsets : laterOffsetRejections c st xs = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) {l r : List (Arg Ty)} {x : Arg Ty}
    (hx : xs = l ++ x :: r) {p : RPlace Ty} (hp : FirstEvent.argPlace x = some p) (kw : ReadWidths) :
    ∃ b, FirstEvent.Restricts st b ∧
      (∀ q, Supplier c.body p q → Judges c a b (l.flatMap (takes c)) q ∧ Formed c a b e q) ∧
      Struck (l.flatMap (takes c)) (l.flatMap (RowOperands.argAccesses kw c a)) := by
  obtain ⟨O, owns, narrow, all⟩ := J.operand_state start clean offsets places hx hp
  refine ⟨_, narrow, fun q reached => ⟨(all q reached).judges O fun y taken => ?_, all q reached⟩, fun s hs nonread => ?_⟩
  · have one : evAccesses oneRead c a 0 e = (lead oneRead ++ l.flatMap (RowOperands.argAccesses oneRead c a)) ++
        ((x :: r).flatMap (RowOperands.argAccesses oneRead c a) ++ rest oneRead 0) := by
      rw [made, hx, List.flatMap_append, List.append_assoc, List.append_assoc]
    exact J.captured_after one (all q reached) (fun sb hsb => List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨x, List.mem_cons_self, argument_reads hp (reached.reads J.origins oneRead a hsb)⟩)) taken
  · obtain ⟨y, hy, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨z, taken, strikes⟩ := operand_strikes hs nonread (owns y hy)
    exact ⟨(operand_takes hs nonread).1, z, List.mem_flatMap.mpr ⟨y, hy, taken⟩, strikes⟩

/-- A place judged after all of an event's operands. -/
theorem EventJudged.after (J : EventJudged c a e) {xs : List (Arg Ty)} {rest : ReadWidths → Nat → List (SAccess Ty)}
    (made : ∀ kw k, evAccesses kw c a k e = xs.flatMap (RowOperands.argAccesses kw c a) ++ rest kw k)
    (clean : (RowEditEvents.argsFrom c xs a []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) {p : RPlace Ty} (mem : p ∈ e.places)
    (ready : FirstEvent.Ready c (RowEditEvents.argsFrom c xs a []).1 p) (parts : namesPart p = false)
    (keys : KeysClean c (RowEditEvents.argsFrom c xs a []).1 p)
    (plain : computedInputs c.body c.body.inlineOffsets p = [])
    (later : ∀ sb ∈ resolveAccesses oneRead c a p, sb ∈ rest oneRead 0) (kw : ReadWidths) :
    (∀ q, Supplier c.body p q → Judges c a (RowEditEvents.argsFrom c xs a []).1 (xs.flatMap (takes c)) q ∧
      namesPart q = false) ∧
      Struck (xs.flatMap (takes c)) (xs.flatMap (RowOperands.argAccesses kw c a)) := by
  obtain ⟨O, owns⟩ := operands_all xs (.start J.inv J.good.liveNodup) (J.rooted places) clean
  rw [List.nil_append] at O
  refine ⟨fun q reached => ?_, fun s hs nonread => ?_⟩
  · have G := (J.place_formed mem ready parts keys).supplier J.inputs (by rw [plain]; simp) reached
    exact ⟨G.judges O fun y taken => J.captured_after (lead := []) (by rw [List.nil_append]; exact made oneRead 0) G
      (fun sb hsb => later sb (reached.reads J.origins oneRead a hsb)) taken, G.parts⟩
  · obtain ⟨y, hy, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨z, taken, strikes⟩ := operand_strikes hs nonread (owns y hy)
    exact ⟨(operand_takes hs nonread).1, z, List.mem_flatMap.mpr ⟨y, hy, taken⟩, strikes⟩

/-! ## An event that writes whole bindings only -/

/-- A write of a whole binding. -/
def Whole (s : SAccess Ty) : Prop := s.kind = .write ∧ ∃ x, s.locs = [bindingLoc x]

omit [DecidableEq Ty] in
theorem whole_one (x : String) : ∀ s ∈ [(⟨.write, [bindingLoc x], false, none, none⟩ : SAccess Ty)], Whole s := by
  intro s hs
  rw [List.mem_singleton.mp hs]
  exact ⟨rfl, x, rfl⟩

omit [DecidableEq Ty] in
theorem whole_map {α : Type} (g : α → String) (xs : List α) :
    ∀ s ∈ xs.map (fun x => (⟨.write, [bindingLoc (g x)], false, none, none⟩ : SAccess Ty)), Whole s := by
  intro s hs
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
  exact ⟨rfl, g x, rfl⟩

omit [DecidableEq Ty] in
theorem whole_append {xs ys : List (SAccess Ty)} (hx : ∀ s ∈ xs, Whole s) (hy : ∀ s ∈ ys, Whole s) :
    ∀ s ∈ xs ++ ys, Whole s :=
  fun s hs => (List.mem_append.mp hs).elim (hx s) (hy s)

omit [DecidableEq Ty] in
theorem whole_if {q : Prop} [Decidable q] {xs : List (SAccess Ty)} (hx : ∀ s ∈ xs, Whole s) :
    ∀ s ∈ (if q then xs else []), Whole s := by
  split
  · exact hx
  · simp

/-- `Q` holds before the access `sa` of the event, after its accesses `left`:
where `sa` writes a whole binding, where it is an operand's, and where it is of
a place judged after reads alone, a read that place supplies or the access of
the place itself. -/
structure Handles (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (e : Ev Ty) (left : List (SAccess Ty)) (sa : SAccess Ty)
    (Q : Prop) : Prop where
  words : ∀ kind h claim, e = .decide h claim → sa = ⟨kind, [], false, none, some (.word h claim)⟩ →
    (∀ s ∈ left, s.kind = .read) → Q
  writes : Whole sa → Q
  operands : ∀ (xs : List (Arg Ty)) (rest : ReadWidths → Nat → List (SAccess Ty)) (right : List (SAccess Ty)),
    (∀ kw k, evAccesses kw c a k e = xs.flatMap (RowOperands.argAccesses kw c a) ++ rest kw k) →
    (RowEditEvents.argsFrom c xs a []).2 = [] → laterOffsetRejections c a xs = [] →
    (∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) →
    xs.flatMap (RowOperands.argAccesses kw c a) = left ++ sa :: right → Q
  resolves : ∀ p, Judges c a a [] p → namesPart p = false → (∀ s ∈ left, s.kind = .read) → InputRead kw c a p sa → Q
  takes : ∀ p kind mark, kind ≠ .write → Judges c a a [] p → namesPart p = false →
    (∀ s ∈ left, s.kind = .read) → sa = ⟨kind, resolve a p, mark, some p, none⟩ → Q

/-- What is left of an event writes whole bindings only. -/
theorem writes_go {Q : Prop} (H : Handles kw c a e left sa Q) {tail l : List (SAccess Ty)}
    (rest : tail = l ++ sa :: right) (all : ∀ s ∈ tail, Whole s) : Q :=
  H.writes (all sa (by rw [rest]; simp))

/-- The operands an event passes, and what it does after them. -/
theorem args_split (xs : List (Arg Ty)) (rest : ReadWidths → Nat → List (SAccess Ty))
    (made : ∀ kw k, evAccesses kw c a k e =
      xs.flatMap (RowOperands.argAccesses kw c a) ++ rest kw k)
    (clean : (RowEditEvents.argsFrom c xs a []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places)
    (plain : ∀ p ∈ e.places, computedInputs c.body c.body.inlineOffsets p = [])
    (eq : evAccesses kw c a n e = left ++ sa :: right)
    {Q : Prop} (H : Handles kw c a e left sa Q) :
    Q ∨ ∃ l, left = xs.flatMap (RowOperands.argAccesses kw c a) ++ l ∧
      rest kw n = l ++ sa :: right := by
  have whole := eq
  rw [show evAccesses kw c a n e = _ from made kw n] at whole
  rcases split_append _ _ whole with ⟨r, inside⟩ | after
  · exact .inl (H.operands xs rest r made clean (no_offsets xs a fun x hx p hp => plain p (places x hx p hp)) places inside)
  · exact .inr after

/-- The operands of the values an event computes, and what it does after
them. -/
theorem leaves_split (ls : List (Leaf Ty)) (rest : ReadWidths → Nat → List (SAccess Ty))
    (made : ∀ kw k, evAccesses kw c a k e =
      ls.flatMap (leafAccesses kw c a) ++ rest kw k)
    (clean : (useLeaves c a ls).2 = []) (places : ∀ p m, .use p m ∈ ls → p ∈ e.places)
    (plain : ∀ p ∈ e.places, computedInputs c.body c.body.inlineOffsets p = [])
    (eq : evAccesses kw c a n e = left ++ sa :: right)
    {Q : Prop} (H : Handles kw c a e left sa Q) :
    Q ∨ ∃ l, left = ls.flatMap (leafAccesses kw c a) ++ l ∧
      rest kw n = l ++ sa :: right := by
  rw [leaves_accesses]
  refine args_split (ls.map .own) rest (fun kw k => by rw [← leaves_accesses]; exact made kw k) ?_ ?_ plain eq H
  · rw [← leaves_args]
    exact clean
  · intro x hx p hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    cases l with
    | lit v => cases hp
    | use q m =>
      obtain rfl := Option.some.inj hp
      exact places _ m hl

/-- The reads of the resolution of a place judged after reads alone, and what
the event does after them. -/
theorem resolve_split {p : RPlace Ty} (bares : Bares c a p) {l₀ l₁ tail : List (SAccess Ty)}
    (before : left = l₀ ++ l₁) (reads : ∀ s ∈ l₀, s.kind = .read)
    (here : resolveAccesses kw c a p ++ tail = l₁ ++ sa :: right)
    {Q : Prop} (H : Handles kw c a e left sa Q) :
    Q ∨ ∃ l, l₁ = resolveAccesses kw c a p ++ l ∧ tail = l ++ sa :: right := by
  rcases split_append _ _ here with ⟨r, inside⟩ | after
  · have quiet : ∀ s ∈ left, s.kind = .read := by
      intro s hs
      rw [before] at hs
      rcases List.mem_append.mp hs with hs | hs
      · exact reads s hs
      · exact resolveAccesses_read (inside ▸ List.mem_append_left _ hs)
    obtain ⟨r, reached, at_⟩ := resolution_names (kw := kw) (c := c) (a := a) (p := p) (sa := sa) (by rw [inside]; simp)
    obtain ⟨U, parts⟩ := bares r reached
    cases at_ with
    | resolves mem => exact .inl (H.resolves r U parts quiet mem)
    | itself kind mark nw eq => exact .inl (H.takes r kind mark nw U parts quiet eq)
  · exact .inr after

/-- The same with the read or the consumption of the place itself. -/
theorem take_split {p : RPlace Ty} (bares : Bares c a p) {l₀ l₁ tail : List (SAccess Ty)}
    {kind : AccessKind} {mark : Bool} (nw : kind ≠ .write) (before : left = l₀ ++ l₁) (reads : ∀ s ∈ l₀, s.kind = .read)
    (here : resolveAccesses kw c a p ++
      ⟨kind, resolve a p, mark, some p, none⟩ :: tail = l₁ ++ sa :: right)
    {Q : Prop} (H : Handles kw c a e left sa Q) :
    Q ∨ ∃ l, l₁ = resolveAccesses kw c a p ++
      ⟨kind, resolve a p, mark, some p, none⟩ :: l ∧ tail = l ++ sa :: right := by
  rcases resolve_split bares before reads here H with go | ⟨l, rfl, after⟩
  · exact .inl go
  cases l with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at after
    obtain ⟨rfl, _⟩ := after
    have quiet : ∀ s ∈ left, s.kind = .read := by
      intro s hs
      rw [before, List.append_nil] at hs
      rcases List.mem_append.mp hs with hs | hs
      · exact reads s hs
      · exact resolveAccesses_read hs
    exact .inl (H.takes p kind mark nw (bares p .self).1 (bares p .self).2 quiet rfl)
  | cons x l =>
    simp only [List.cons_append, List.cons.injEq] at after
    obtain ⟨rfl, after⟩ := after
    exact .inr ⟨l, rfl, after⟩

/-- What `Handles` gives holds at each access of an event that writes whole
bindings only. -/
theorem binding_event (J : EventJudged c a e) (assign : ∀ p s, e ≠ .assign p s)
    (update : ∀ p f xs ws, e ≠ .update p f xs ws) (swap : ∀ p q, e ≠ .swap p q) (pop : ∀ b x, e ≠ .pop b x)
    (eq : evAccesses kw c a n e = left ++ sa :: right)
    {Q : Prop} (H : Handles kw c a e left sa Q) : Q := by
  have clean := J.clean
  have plain := J.plain update
  have whole := eq
  have read : ∀ {p : RPlace Ty}, p ∈ e.places → accessRejection c a p = none →
      ∀ {tail : List (SAccess Ty)}, resolveAccesses kw c a p ++
        ⟨.read, resolve a p, false, some p, none⟩ :: tail = left ++ sa :: right →
      (∀ s ∈ tail, Whole s) → Q := by
    intro p mem ok tail here all
    rcases take_split (J.access_bares mem (plain p mem) ok) (l₀ := []) (by simp) rfl (by simp) here H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest all
  have form : ∀ {p : RPlace Ty}, Bares c a p →
      ∀ {tail : List (SAccess Ty)}, resolveAccesses kw c a p ++ tail = left ++ sa :: right →
      (∀ s ∈ tail, Whole s) → Q := by
    intro p bares tail here all
    rcases resolve_split bares (l₀ := []) rfl (by simp) here H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest all
  cases e with
  | assign p s => exact absurd rfl (assign p s)
  | update p f xs ws => exact absurd rfl (update p f xs ws)
  | swap p q => exact absurd rfl (swap p q)
  | pop b x => exact absurd rfl (pop b x)
  | init x s =>
    rcases leaves_split s.leaves (fun _ _ => [⟨.write, [bindingLoc x], false, none, none⟩]) (fun _ _ => rfl) clean
      (fun p m mem => by exact source_place mem) plain eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (whole_one x)
  | close x y => exact writes_go H (l := left) whole (whole_one x)
  | share x s t =>
    rcases leaves_split s.leaves (fun _ _ => []) (fun _ _ => (List.append_nil _).symm) clean
      (fun p m mem => by exact source_place mem) plain eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (by simp)
  | start f args x =>
    rcases leaves_split args (fun _ _ => []) (fun _ _ => (List.append_nil _).symm) clean
      (fun p m mem => by exact source_place mem) plain eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (by simp)
  | ret ss r =>
    have ok : (useLeaves c a (ss.flatMap Src.leaves)).2 = [] := by
      cases r with
      | none => exact clean
      | some r => simp [evStep] at clean
    rcases leaves_split (ss.flatMap Src.leaves) (fun _ _ => []) (fun _ _ => (List.append_nil _).symm) ok
      (fun p m mem => by
        obtain ⟨s, hs, inside⟩ := List.mem_flatMap.mp mem
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs, source_place inside⟩)) plain eq H with
      go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (by simp)
  | select l v bs cov =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    rcases leaves_split [l] (fun _ k => bs.map (fun (x, _) => ⟨.write, [bindingLoc x], false, none, none⟩) ++
      (if l.consumes then cov.map fun i => ⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ else []))
      (fun _ _ => by simp only [evAccesses, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc])
      (by simpa [useLeaves] using clean.1)
      (fun p m mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact List.mem_singleton_self _) plain eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (whole_append (whole_map (fun x => x.1) bs) (whole_if (whole_map (coverName _) cov)))
  | destructure l bs cov =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    rcases leaves_split [l] (fun _ k => bs.map (fun (x, _) => ⟨.write, [bindingLoc x], false, none, none⟩) ++
      (if l.consumes then cov.map fun i => ⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ else []))
      (fun _ _ => by simp only [evAccesses, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc])
      (by simpa [useLeaves] using clean.1)
      (fun p m mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact List.mem_singleton_self _) plain eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (whole_append (whole_map (fun x => x.1) bs) (whole_if (whole_map (coverName _) cov)))
  | call f args ws x tail =>
    have ok : (RowEditEvents.argsFrom c args a []).2 = [] := by
      simp only [evStep, callStep] at clean
      cases x <;> exact (List.append_eq_nil_iff.mp clean).1
    rcases args_split args (fun _ _ => [])
      (fun _ _ => by rw [List.append_nil]; rfl) ok
      (fun y hy p hp => List.mem_append_right _ (List.mem_filterMap.mpr ⟨y, hy, by
        cases y with
        | ref q => exact hp
        | own l =>
          cases l with
          | lit v => cases hp
          | use q m => exact hp⟩)) plain eq H with go | ⟨l, _, rest⟩
    · exact go
    · simp at rest
  | read p =>
    have ok : accessRejection c a p = none := by simpa [evStep] using clean
    have here : resolveAccesses kw c a p ++ valueRead kw c a p =
        left ++ sa :: right := whole
    rcases valueRead_cases kw c a p with none_ | one
    · rw [none_] at here
      exact form (J.access_bares (by simp [Ev.places]) (plain p (by simp [Ev.places])) ok) here (by simp)
    · rw [one] at here
      exact read (by simp [Ev.places]) ok here (by simp)
  | test p v => exact read (by simp [Ev.places]) (by simpa [evStep] using clean) whole (by simp)
  | branch p => exact read (by simp [Ev.places]) (by simpa [evStep] using clean) whole (by simp)
  | decide h claim =>
    have ok : accessRejection c a h = none := by simpa [evStep] using clean
    rcases take_split (J.access_bares (by simp [Ev.places]) (plain h (by simp [Ev.places])) ok) (l₀ := []) (by simp) rfl
      (by simp) whole H with go | ⟨l, before, rest⟩
    · exact go
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at rest
      obtain ⟨rfl, _⟩ := rest
      have quiet : ∀ s ∈ left, s.kind = .read := by
        intro s hs
        rw [before] at hs
        rcases List.mem_append.mp hs with hs | hs
        · exact resolveAccesses_read hs
        · rw [List.mem_singleton.mp hs]
      exact H.words _ _ _ rfl rfl quiet
    | cons x l => simp at rest
  | handle x p => exact read (by simp [Ev.places]) (by simpa [evStep] using clean) whole (by simp)
  | atomicBegin x p g =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    have ok : ∀ y ∈ g.named x p, accessRejection c a y.2 = none := fun y hy =>
      List.filterMap_eq_nil_iff.mp clean.1 y hy
    -- the handles are read one after another
    have handles : ∀ (ys : List (String × RPlace Ty)), (∀ y ∈ ys, y ∈ g.named x p) →
        ∀ {l₀ l₁ tail : List (SAccess Ty)}, left = l₀ ++ l₁ → (∀ s ∈ l₀, s.kind = .read) →
        (ys.flatMap fun y => resolveAccesses kw c a y.2 ++
          [⟨.read, resolve a y.2, false, some y.2, none⟩]) ++ tail = l₁ ++ sa :: right →
        Q ∨ ∃ l, tail = l ++ sa :: right := by
      intro ys
      induction ys with
      | nil => exact fun _ _ _ _ _ _ here => .inr ⟨_, here⟩
      | cons y ys ih =>
        intro mem l₀ l₁ tail before reads here
        have inside := mem y List.mem_cons_self
        rw [List.flatMap_cons, List.append_assoc, List.append_assoc, List.singleton_append] at here
        have place : y.2 ∈ (Ev.atomicBegin x p g).places := List.mem_map.mpr ⟨y, inside, rfl⟩
        rcases take_split (J.access_bares place (plain _ place) (ok y inside)) (by simp) before reads here H
          with go | ⟨l, eq₁, rest⟩
        · exact .inl go
        · refine ih (fun z hz => mem z (List.mem_cons_of_mem _ hz)) (l₀ := l₀ ++
            (resolveAccesses kw c a y.2 ++
              [⟨.read, resolve a y.2, false, some y.2, none⟩])) (l₁ := l) ?_ ?_ rest
          · rw [before, eq₁]
            simp
          · intro s hs
            rcases List.mem_append.mp hs with hs | hs
            · exact reads s hs
            · rcases List.mem_append.mp hs with hs | hs
              · exact resolveAccesses_read hs
              · rw [List.mem_singleton.mp hs]
    rcases handles _ (fun _ h => h) (l₀ := []) rfl (by simp) whole with go | ⟨l, rest⟩
    · exact go
    · exact writes_go H rest (whole_map (fun y : String × RPlace Ty => y.1) (g.named x p))
  | formRef r p =>
    have ok : formationRejection c a p = none := by
      simp only [evStep, Kernel.formRef] at clean
      split at clean
      · simp at clean
      · assumption
    exact form (J.formation_bares (by simp [Ev.places]) (plain p (by simp [Ev.places])) ok) whole (whole_one r)
  | selectRef p v bs =>
    have ok : accessRejection c a p = none := by
      simp only [evStep] at clean
      split at clean
      · simp at clean
      · assumption
    exact form (J.access_bares (by simp [Ev.places]) (plain p (by simp [Ev.places])) ok) whole (whole_map (fun x => x.1) bs)
  | formEntries r m keys i =>
    simp only [evStep] at clean
    split at clean
    · rename_i okm okk
      simp only [evAccesses, List.append_assoc] at whole
      rcases resolve_split (J.formation_bares (by simp [Ev.places]) (plain m (by simp [Ev.places])) okm) (l₀ := []) rfl (by simp) whole H with go | ⟨l, before, rest⟩
      · exact go
      rcases take_split (J.formation_bares (by simp [Ev.places]) (plain keys (by simp [Ev.places])) okk) (by simp) before (fun s hs => resolveAccesses_read hs) rest H with
        go | ⟨l, _, rest⟩
      · exact go
      · exact writes_go H rest (whole_one r)
    · simp at clean
    · simp at clean
  | formRange r b lo hi =>
    simp only [evAccesses] at whole
    cases ht : c.body.placeTy c.tc b with
    | none => simp [ht] at whole
    | some t =>
      simp only [ht] at whole
      have ok : formationRejection c a (b.extend [.range t lo hi]) = none := by
        simp only [evStep, Kernel.formRange, ht, Kernel.formRef] at clean
        split at clean
        · simp at clean
        · assumption
      have shape : stepsTyped c.tc c.body (b.extend [.range t lo hi]) = true := by
        obtain ⟨_, _, typed⟩ := J.typed
        simp only [evTyped, ht] at typed
        split at typed
        · rename_i t' tb _ eq
          obtain rfl := Option.some.inj eq
          exact (Bool.and_eq_true_iff.mp typed).1
        · cases typed
      have checks : (Ev.formRange r b lo hi).checksInputs c.body (b.extend [.range t lo hi]) := by
        have base : (Ev.formRange r b lo hi).checksInputs c.body b :=
          Ev.checksInputs_start (List.mem_append_left _ (by simp [Ev.places]))
        intro q hq
        exact base (by simpa [RPlace.keyInputs, RPlace.extend] using hq)
      have captures : ∀ s ∈ (b.extend [.range t lo hi]).steps, ∀ i ∈ s.syms,
          i ∈ (Ev.formRange r b lo hi).capturesIn c.body := by
        intro s hs i hi'
        rcases List.mem_append.mp hs with hs | hs
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨b, List.mem_append_left _ (by simp [Ev.places]), List.mem_flatMap.mpr ⟨s, hs, hi'⟩⟩))
        · rw [List.mem_singleton.mp hs] at hi'
          exact List.mem_append_left _ (List.mem_append_right _ hi')
      have none_ : computedInputs c.body c.body.inlineOffsets (b.extend [.range t lo hi]) = [] := by
        have eager : ((c.body.placeTy c.tc b).all fun t =>
            (computedInputs c.body c.body.inlineOffsets (b.extend [.range t lo hi])).isEmpty) = true :=
          (Bool.and_eq_true_iff.mp J.inputs.eager).2
        rw [ht, Option.all_some] at eager
        exact List.isEmpty_iff.mp eager
      have n := J.named b (by simp [Ev.places])
      have F : Formed c a a (.formRange r b lo hi) (b.extend [.range t lo hi]) := by
        refine ⟨checks, captures, shape, .formation ok, FirstEvent.formation ok,
          (RowPrefixReferencesProof.formation_checks ok).1, no_deref shape, n.root,
          fun s hs i hi' => J.inputs.syms i (captures s hs i hi'), fun i hi' => ?_⟩
        rcases List.mem_append.mp hi' with hi' | hi'
        · exact n.keyed i hi'
        · cases List.mem_singleton.mp hi'
      exact form (F.bares J.inputs (.start J.inv J.good.liveNodup) none_) whole (whole_one r)
  | storeRef | scopeExit | join | joinOne | input | atomicEnd => exact absurd whole (by simp [evAccesses])

/-! ## The places of an assignment, an update and an end take -/

/-- The operands of an accepted assignment: none is rejected, their places are
the event's, and the state after them, in which its target is judged, resolves
each place as the one before them. -/
theorem assign_operands {p : RPlace Ty} {s : Src Ty} (J : EventJudged c a (.assign p s)) :
    (RowEditEvents.argsFrom c (s.leaves.map .own) a []).2 = [] ∧
      (∀ x ∈ s.leaves.map Arg.own, ∀ q, FirstEvent.argPlace x = some q → q ∈ (Ev.assign p s).places) ∧
      (useLeaves c a s.leaves).1 = (RowEditEvents.argsFrom c (s.leaves.map .own) a []).1 ∧
      ∀ q, resolve (useLeaves c a s.leaves).1 q = resolve a q := by
  have args := leaves_args (c := c) s.leaves a []
  have clean : (RowEditEvents.argsFrom c (s.leaves.map .own) a []).2 = [] := by
    rw [← args]
    exact (FirstEvent.assigned J.clean).1
  have places : ∀ x ∈ s.leaves.map Arg.own, ∀ q, FirstEvent.argPlace x = some q → q ∈ (Ev.assign p s).places := by
    intro x hx q hq
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    cases l with
    | lit v => cases hq
    | use r m =>
      obtain rfl := Option.some.inj hq
      exact List.mem_cons_of_mem _ (source_place hl)
  have after : (useLeaves c a s.leaves).1 = (RowEditEvents.argsFrom c (s.leaves.map .own) a []).1 := congrArg Prod.fst args
  have O := (operands_all (s.leaves.map .own) (.start J.inv J.good.liveNodup) (J.rooted places) clean).1
  refine ⟨clean, places, after, ?_⟩
  rw [after]
  exact O.res

/-- The accesses of an assignment that displaces what its target held. -/
theorem displacing {p : RPlace Ty} {s : Src Ty} (J : EventJudged c a (.assign p s))
    (judged : targetJudgment c (useLeaves c a s.leaves).1 p = .displaces) (kw : ReadWidths) (k : Nat) :
    evAccesses kw c a k (.assign p s) = (s.leaves.map Arg.own).flatMap (RowOperands.argAccesses kw c a) ++
      (resolveAccesses kw c a p ++ [⟨.read, resolve a p, false, some p, none⟩,
        ⟨.write, [bindingLoc (tempName "old" k)], false, none, none⟩, ⟨.write, resolve a p, false, some p, none⟩]) := by
  have same := (assign_operands J).2.2.2
  rw [← leaves_accesses]
  simp only [evAccesses, judged, same, resolve_same same, List.append_assoc, List.cons_append, List.nil_append]

theorem EventJudged.assigned_parts {p : RPlace Ty} {s : Src Ty} (J : EventJudged c a (.assign p s)) :
    namesPart p = false := by
  obtain ⟨_, _, typed⟩ := J.typed
  simp only [evTyped, Bool.and_eq_true, Bool.not_eq_true'] at typed
  exact typed.1

/-- The target of such an assignment is judged after its operands. -/
theorem displaced_judged {p : RPlace Ty} {s : Src Ty} (J : EventJudged c a (.assign p s))
    (judged : targetJudgment c (useLeaves c a s.leaves).1 p = .displaces) (kw : ReadWidths) :
    (∀ q, Supplier c.body p q →
      Judges c a (RowEditEvents.argsFrom c (s.leaves.map .own) a []).1 ((s.leaves.map Arg.own).flatMap (takes c)) q ∧
        namesPart q = false) ∧
      Struck ((s.leaves.map Arg.own).flatMap (takes c))
        ((s.leaves.map Arg.own).flatMap (RowOperands.argAccesses kw c a)) := by
  obtain ⟨clean, places, after, _⟩ := assign_operands J
  refine J.after (displacing J judged) clean places List.mem_cons_self ?_ J.assigned_parts ?_
    (J.plain (fun _ _ _ _ h => by cases h) p List.mem_cons_self) (fun sb hsb => List.mem_append_left _ hsb) kw
  · rw [← after]
    exact ⟨(RowOwners.assign_after J.clean).1, fun x hx => RowOwners.displaces_live judged hx⟩
  · rw [← after]
    exact assign_keys J.clean

/-- The access of an update's target. -/
abbrev targetAccess (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : SAccess Ty :=
  ⟨if targetConsumed c p then .consume else .read, resolve a p, targetConsumed c p, some p, none⟩

/-- The accesses of an update. -/
theorem update_accesses {p : RPlace Ty} {f : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)} (kw : ReadWidths)
    (k : Nat) : evAccesses kw c a k (.update p f args ws) =
      (resolveAccesses kw c a p ++ [targetAccess c a p]) ++ args.flatMap (RowOperands.argAccesses kw c a) := rfl

section Update
variable {p : RPlace Ty} {f : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}

/-- The judgment keeps a consumed target apart from each other argument's
place. -/
theorem target_apart (J : EventJudged c a (.update p f args ws)) (take : targetConsumed c p = true)
    {x : Arg Ty} (hx : x ∈ args) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q) :
    ∀ l ∈ resolve a p, ∀ r ∈ resolve a q, overlapsLoc c.tc c.proves l r = false := by
  intro l hl r hr
  have mem : ∃ m, (m, q) ∈ ((Ev.update p f args ws).argPlaces c).tail := by
    cases x with
    | ref q' =>
      obtain rfl := Option.some.inj hq
      refine ⟨false, ?_⟩
      simp only [Ev.argPlaces, List.tail_cons, List.mem_filterMap]
      exact ⟨_, hx, rfl⟩
    | own u =>
      cases u with
      | lit v => cases hq
      | use q' s =>
        obtain rfl := Option.some.inj hq
        refine ⟨s == .move, ?_⟩
        simp only [Ev.argPlaces, List.tail_cons, List.mem_filterMap]
        exact ⟨_, hx, rfl⟩
  obtain ⟨m, mem⟩ := mem
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_tail] at at_
  have zero : ((Ev.update p f args ws).argPlaces c)[0]? = some (true, p) := by
    simp [Ev.argPlaces, take]
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have h := J.apart
  unfold argumentsApart at h
  have all := (Bool.and_eq_true_iff.mp h).1
  have one := List.all_eq_true.mp (List.all_eq_true.mp all 0 (List.mem_range.mpr (by
    rw [List.length_map]
    omega))) (j + 1) (List.mem_range.mpr (by
    rw [List.length_map]
    exact lt))
  simp only [List.getElem?_map, zero, at_, Option.map_some] at one
  have one := (Bool.or_eq_true_iff.mp one).resolve_left (by simp)
  have here := List.all_eq_true.mp (List.all_eq_true.mp one l hl) r hr
  refine Bool.eq_false_iff.mpr fun yes => ?_
  simp [yes] at here

/-- Taking the target leaves every read of a later argument's resolution
disjoint from it: those of its keys' operands and computed offsets too, even
where a key has no byte. -/
theorem target_inputs_apart (J : EventJudged c a (.update p f args ws))
    (take : targetConsumed c p = true) {x : Arg Ty} (hx : x ∈ args)
    {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q) (kw : ReadWidths) :
    ∀ s ∈ resolveInputs kw c a q, ∀ l ∈ resolve a p, ∀ r ∈ s.locs,
      overlapsLoc c.tc c.proves l r = false := by
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (laterArgumentChecks take J.later).2).1 x hx
  intro s hs l hl r hr
  obtain ⟨t, ht, _, locs, _⟩ := resolveInputs_listed kw c a q s hs
  have checks : (resolveInputs oneRead c a q).all (fun b =>
      (resolve a p).all fun u => b.locs.all fun v => !overlapsLoc c.tc c.proves u v) = true := by
    cases x with
    | ref w =>
      simp [FirstEvent.argPlace] at hq
      subst w
      exact one
    | own v =>
      cases v <;> simp [FirstEvent.argPlace, FirstEvent.leafPlace] at hq
      subst q
      exact one
  simpa using List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checks t ht) l hl)
    r (locs.symm ▸ hr)

/-- An invalidation leaves what the operands before a place give. -/
theorem Operands.invalidate {gone : List String} (O : Operands c a b gone) (ev : InvEv (Loc Ty) String) (why : String) :
    Operands c a (b.invalidate c ev why) gone := by
  refine ⟨O.restricts.invalidate c ev why, ⟨fun h hm hv l hl =>
    O.inv.targets h (LiveTargets.mem_invalidate hm hv).1 hv l hl, O.inv.own,
    O.inv.declared.restrict ((FirstEvent.Restricts.refl b).invalidate c ev why)⟩, O.nodup, fun p => ?_, O.dead, O.alive⟩
  rw [← O.res p]
  refine RowEditEvents.resolve_congr (fun r => ?_) p
  exact RowEditEvents.find_map_targets (fun h => if h.invalid.isNone && h.endedBy c ev then
    { h with invalid := some why } else h) (by intro h; split <;> simp) _ r

/-- The judgment names the place of each other argument of an update, rejects
none of them, and roots each in a binding or a constant. -/
theorem update_judged (J : EventJudged c a (.update p f args ws)) :
    (∀ y ∈ args, ∀ w, FirstEvent.argPlace y = some w → w ∈ (Ev.update p f args ws).places) ∧
      (RowEditEvents.argsFrom c args a []).2 = [] ∧ ∀ y ∈ args, Rooted y := by
  have places : ∀ y ∈ args, ∀ w, FirstEvent.argPlace y = some w → w ∈ (Ev.update p f args ws).places := by
    intro y hy w hw
    refine List.mem_append_right (p :: ws) (List.mem_filterMap.mpr ⟨y, hy, ?_⟩)
    cases y with
    | ref q => exact hw
    | own l =>
      cases l with
      | lit v => cases hw
      | use q m => exact hw
  have clean : (RowEditEvents.argsFrom c args a []).2 = [] := by
    have h := (RowEditEvents.update_shape _ _ _ _ _ _ J.clean).1
    simp only [callStep] at h
    exact (List.append_eq_nil_iff.mp h).1
  exact ⟨places, clean, J.rooted places⟩

/-- Locations taken without an operand take no whole binding from the state. -/
theorem Operands.taken (why : String) : ∀ (ls : List (Loc Ty)) {b : AState Ty}, Operands c a b [] →
    Operands c a (ls.foldl (fun s l => s.invalidate c (.consume l) why) b) []
  | [], _, h => h
  | _ :: ls, _, h => Operands.taken why ls (h.invalidate _ _)

/-- The state the other arguments are judged from, after the target: a
reference still valid in it where the target is taken names nothing at or under
the place taken. -/
theorem update_start (J : EventJudged c a (.update p f args ws)) : ∃ st, Operands c a st [] ∧
    (RowEditEvents.argsFrom c args st []).2 = [] ∧ laterOffsetRejections c st args = [] ∧
      (targetConsumed c p = true → ∀ k, FirstEvent.Valid st.holders k → ∀ l ∈ resolve a p, ∀ r ∈ resolve a (keyPlace k),
        mayPrefixOrSelf c.tc c.proves l r = false) := by
  have start : Operands c a a [] := .start J.inv J.good.liveNodup
  have offsets := laterOffsetsJudged J.later
  by_cases take : targetConsumed c p = true
  · rw [ite_eq_left take] at offsets
    have clean := (laterArgumentChecks take J.later).1
    unfold callStep at clean
    refine ⟨_, ?_, (List.append_eq_nil_iff.mp clean).1, offsets, fun _ k valid l hl r hr => ?_⟩
    · exact start.taken _ _
    · obtain ⟨g, found, valid⟩ := valid
      obtain ⟨before, apart⟩ := RowEditAccess.takes_survive _ _ _ _ _ g found valid
      simp only [keyPlace, resolve, before] at hr
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      have kept := apart l hl t ht
      have same : t.extend [] = t := by cases t <;> simp [Loc.extend, RPlace.extend]
      rw [← same] at kept
      exact kept
  · rw [ite_eq_right take] at offsets
    exact ⟨a, start, (update_judged J).2.1, offsets, fun h => absurd h take⟩

/-- The state that judges an argument after the target and the arguments `l`,
and what it says of each place the argument is resolved with. Where the update
takes the target, no symbol of such a place is captured from the binding the
target is in, the target is apart from it, and it is not at or above one of the
locations of a reference valid in that state. -/
theorem argument_state (J : EventJudged c a (.update p f args ws)) {l r : List (Arg Ty)} {x : Arg Ty}
    (hx : args = l ++ x :: r) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q) (kw : ReadWidths) :
    ∃ b, (∀ w, Supplier c.body q w → Judges c a b (l.flatMap (takes c)) w ∧ namesPart w = false ∧
        (targetConsumed c p = true → (∀ y, Captured c w y → ∀ m ∈ resolve a p, m.root ≠ .binding y) ∧
          ∀ m ∈ resolve a p, ∀ t ∈ resolve a w, overlapsLoc c.tc c.proves m t = false)) ∧
      Struck (l.flatMap (takes c)) (l.flatMap (RowOperands.argAccesses kw c a)) ∧
      (targetConsumed c p = true → ∀ k, FirstEvent.Valid b.holders k → ∀ m ∈ resolve a p, ∀ t ∈ resolve a (keyPlace k),
        mayPrefixOrSelf c.tc c.proves m t = false) := by
  obtain ⟨places, _, _⟩ := update_judged J
  obtain ⟨st, start, clean, offsets, outlives⟩ := update_start J
  obtain ⟨b, narrow, judged, struck⟩ := J.operand (lead := fun kw => resolveAccesses kw c a p ++ [targetAccess c a p])
    (rest := fun _ _ => []) (fun kw k => (update_accesses kw k).trans (by simp only [List.append_nil])) start clean offsets
    places hx hq kw
  have inside : x ∈ args := by rw [hx]; simp
  refine ⟨b, fun w reached => ?_, struck, fun take k valid => outlives take k (narrow.valid k valid)⟩
  obtain ⟨U, F⟩ := judged w reached
  refine ⟨U, F.parts, fun take => ⟨fun y cap m hm root => ?_, ?_⟩⟩
  · refine J.captured (A := resolveAccesses oneRead c a p ++ [targetAccess c a p])
      (B := args.flatMap (RowOperands.argAccesses oneRead c a)) (update_accesses oneRead 0) F
      (fun sb hsb => List.mem_flatMap.mpr ⟨x, inside, argument_reads hq (reached.reads J.origins oneRead a hsb)⟩)
      (List.mem_append_right _ (List.mem_singleton_self _)) (by simp [take]) (List.any_eq_true.mpr ⟨m, hm, ?_⟩) cap
    simp [root]
  · rcases reached.located J.origins a with rfl | ⟨s, mem, locs⟩
    · exact target_apart J take inside hq
    · rw [← locs]
      exact target_inputs_apart J take inside hq oneRead s mem

omit [DecidableEq Ty] in
/-- The argument that makes an access after the target's, and the accesses made
before it. -/
theorem argument_split {l₁ : List (SAccess Ty)} (before₁ : left = resolveAccesses kw c a p ++ targetAccess c a p :: l₁)
    (rest : args.flatMap (RowOperands.argAccesses kw c a) = l₁ ++ sa :: right) :
    ∃ l x r left' q, args = l ++ x :: r ∧
      left = (resolveAccesses kw c a p ++ [targetAccess c a p]) ++
        (l.flatMap (RowOperands.argAccesses kw c a) ++ left') ∧
      (∀ s ∈ left', s.kind = .read) ∧ FirstEvent.argPlace x = some q ∧
        ∃ w, Supplier c.body q w ∧ Names kw c a w sa := by
  obtain ⟨l, x, r, left', q, hx, before₂, reads, hq, at_⟩ := attempted_operand rest
  refine ⟨l, x, r, left', q, hx, ?_, reads, hq, at_⟩
  rw [← before₂, List.append_assoc]
  exact before₁

end Update

/-- An access of the place itself. -/
abbrev itsAccess (a : AState Ty) (kind : AccessKind) (p : RPlace Ty) : SAccess Ty :=
  ⟨kind, resolve a p, false, some p, none⟩

/-- The accesses of an end take. -/
theorem pop_shape {q : RPlace Ty} {t : Ty} {x : String} (ty : c.body.placeTy c.tc q = some t) (kw : ReadWidths) (k : Nat) :
    evAccesses kw c a k (.pop q x) = resolveAccesses kw c a q ++
      [itsAccess a .read (q.extend [.measure Layout.len]), itsAccess a .read (q.extend [.measure Layout.head]),
        itsAccess a .read (q.extend [.measure Layout.cap]), itsAccess a .consume (q.extend [.part t .last]),
        itsAccess a .write (q.extend [.measure Layout.len]), ⟨.write, [bindingLoc x], false, none, none⟩] := by
  have word : ∀ w, (resolve a q).map (·.extend [.measure w]) = resolve a (q.extend [.measure w]) :=
    fun w => StateLanding.resolve_extend_step _ _ (by simp)
  have last : (resolve a q).map (·.extend [.part t .last]) = resolve a (q.extend [.part t .last]) :=
    StateLanding.resolve_extend_step _ _ (by simp)
  simp only [evAccesses, ty, Option.map_some, wordRead, word, last]

/-- What the judgment gives of the window. -/
theorem pop_ready {q : RPlace Ty} {x : String} (J : EventJudged c a (.pop q x)) : Bares c a q ∧
    ∃ t, c.body.placeTy c.tc q = some t ∧ stepsTyped c.tc c.body (q.extend [.part t .last]) = true := by
  have ok : accessRejection c a q = none := by
    have clean := J.clean
    simp only [evStep, popStep] at clean
    split at clean
    · simp at clean
    · assumption
  have mem : q ∈ (Ev.pop q x).places := by simp [Ev.places]
  refine ⟨J.access_bares mem (J.plain (fun _ _ _ _ h => by cases h) q mem) ok, ?_⟩
  obtain ⟨_, _, typed⟩ := J.typed
  simp only [evTyped] at typed
  split at typed
  · rename_i t ty
    exact ⟨t, ty, (Bool.and_eq_true_iff.mp typed).1⟩
  · cases typed

/-- What the judgment gives of the two places of an exchange. -/
theorem swap_bares {p q : RPlace Ty} (J : EventJudged c a (.swap p q)) : Bares c a p ∧ Bares c a q := by
  have plain := J.plain fun _ _ _ _ h => by cases h
  have mem : p ∈ (Ev.swap p q).places ∧ q ∈ (Ev.swap p q).places := by simp [Ev.places]
  exact ⟨J.access_bares mem.1 (plain p mem.1) (RowShares.swap_checked J.clean),
    J.access_bares mem.2 (plain q mem.2) (RowShares.swap_second_checked J.clean)⟩

/-- A read of a byte of a direct key finds no reference. -/
theorem _root_.Kernel.PlaceReads.direct_owned {val : Valuation} {entry s : Store}
    {rt : Root → Option Ty} {act : ActId} {prior : List RowEvent} {acc : Access} {ls : List (Loc Ty)} {i : Sym} {n : Nat}
    (held : accessHeld c val entry s rt act prior acc ⟨.read, ls, false, none, some (.key ⟨none, i, some n⟩)⟩ = true)
    {h : Held} (get : s.get? acc.place = some h) : h.targets = none := by
  simp only [accessHeld, Option.all_some, keyHeld] at held
  split at held
  · first
      | contradiction
      | (rename_i empty; cases empty)
  · obtain ⟨_, _, ok⟩ := any_witness held
    have value := (Bool.and_eq_true_iff.mp ok).2
    simp only [get] at value
    cases h <;> first | rfl | (cases value; done)
  · cases held

/-! ## The place of each read and consumption -/

/-- What an event did in the accesses `left` before one of the place `p`: it
took operands in the bindings `gone`; or it took the place `q` first, a target
that the judgment keeps apart from `p`, in a binding that no symbol of `p` is
captured from. -/
inductive Since (c : Ctx Ty) (a : AState Ty) (gone : List String) (p : RPlace Ty) (left : List (SAccess Ty)) : Prop where
  | took (struck : Struck gone left) : Since c a gone p left
  | emptied (q : RPlace Ty) (A B : List (SAccess Ty))
      (eq : left = A ++ ⟨.consume, resolve a q, true, some q, none⟩ :: B) (quiet : ∀ s ∈ A, s.kind = .read)
      (before : Judges c a a [] q) (struck : Struck gone B)
      (apart : ∀ l ∈ resolve a q, ∀ r ∈ resolve a p, overlapsLoc c.tc c.proves l r = false)
      (captured : ∀ y, Captured c p y → ∀ m ∈ resolve a q, m.root ≠ .binding y) : Since c a gone p left

/-- The access `sa`, after the accesses `left` of an event, is of a place the
event judges where it has done no more than `Since` says. -/
def OfJudged (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (left : List (SAccess Ty)) (sa : SAccess Ty) : Prop :=
  ∃ b gone p, Judges c a b gone p ∧ Since c a gone p left ∧ Names kw c a p sa

omit [DecidableEq Ty] in
theorem Struck.append {xs ys : List (SAccess Ty)} (hx : Struck gone xs) (hy : Struck gone ys) : Struck gone (xs ++ ys) :=
  fun s hs nonread => (List.mem_append.mp hs).elim (fun h => hx s h nonread) fun h => hy s h nonread

omit [DecidableEq Ty] in
theorem Struck.reads {xs : List (SAccess Ty)} (h : ∀ s ∈ xs, s.kind = .read) : Struck gone xs :=
  fun s hs nonread => absurd (h s hs) nonread

/-- Each non-writing access to storage, apart from a cell’s word, is of a judged place. -/
theorem EventJudged.handles (J : EventJudged c a e) (nonwrite : sa.kind ≠ .write)
    (plain : sa.isWord = false) : Handles kw c a e left sa (OfJudged kw c a left sa) where
  words := by
    rintro _ _ _ _ rfl _
    cases plain
  writes := fun w => absurd w.1 nonwrite
  operands := by
    intro xs rest right made clean offsets places inside
    obtain ⟨l, x, r, left', p, hx, before, reads, hp, q, reached, at_⟩ := attempted_operand inside
    obtain ⟨b, _, judged, struck⟩ := J.operand (lead := fun _ => []) (rest := rest) (fun kw k => made kw k)
      (.start J.inv J.good.liveNodup) clean offsets places hx hp kw
    refine ⟨b, _, q, (judged q reached).1, .took ?_, at_⟩
    rw [before]
    exact struck.append (Struck.reads reads)
  resolves := fun p U _ reads mem => ⟨a, [], p, U, .took (Struck.reads reads), .resolves mem⟩
  takes := fun p kind mark nw U _ reads eq => ⟨a, [], p, U, .took (Struck.reads reads), .itself kind mark nw eq⟩

/-- Each read or consumption outside a decision word is of a place the judgment
judges, and before it the event has done no more than take operands and, in an
update, its target. -/
theorem judged_place (J : EventJudged c a e) (eq : evAccesses kw c a n e = left ++ sa :: right)
    (nonwrite : sa.kind ≠ .write) (plain : sa.isWord = false) : OfJudged kw c a left sa := by
  have H : Handles kw c a e left sa (OfJudged kw c a left sa) := J.handles nonwrite plain
  have quiet : ∀ {q : RPlace Ty} {xs : List (SAccess Ty)}, (∀ s ∈ xs, s.kind = .read) →
      ∀ s ∈ resolveAccesses kw c a q ++ xs, s.kind = .read := fun all s hs =>
    (List.mem_append.mp hs).elim resolveAccesses_read (all s)
  have no : ∀ {p : RPlace Ty}, (⟨.write, resolve a p, false, some p, none⟩ : SAccess Ty) ≠ sa := by
    rintro p rfl
    exact nonwrite rfl
  have no' : ∀ {ls : List (Loc Ty)}, (⟨.write, ls, false, none, none⟩ : SAccess Ty) ≠ sa := by
    rintro ls rfl
    exact nonwrite rfl
  cases e with
  | assign p s =>
    have places : ∀ q m, .use q m ∈ s.leaves → q ∈ (Ev.assign p s).places :=
      fun q m mem => List.mem_cons_of_mem _ (source_place mem)
    have ok := (FirstEvent.assigned J.clean).1
    obtain ⟨_, _, _, same⟩ := assign_operands J
    cases judged : targetJudgment c (useLeaves c a s.leaves).1 p with
    | rejected r => exact absurd judged ((RowOwners.assign_after J.clean).2.1 r)
    | reinit x =>
      have whole := ExitPlaces.reinit_whole judged
      obtain rfl : p = wholeOf x := by
        rcases p with ⟨r, steps⟩
        cases r <;> cases steps <;> simp [RPlace.wholeBinding] at whole
        rw [whole]
        rfl
      have none_ : ∀ kw, resolveAccesses kw c a (wholeOf x) = [] := by
        intro kw
        simp [resolveAccesses, resolveInputs, resolveWithKeys, writtenSteps, holderOf, wholeOf]
      rcases leaves_split s.leaves (fun _ _ => [⟨.write, [bindingLoc x], false, some (wholeOf x), none⟩])
        (fun kw k => by
          simp only [evAccesses, judged, same, resolve_same same, none_, List.append_assoc, List.nil_append]
          rfl) ok places (J.plain fun _ _ _ _ h => by cases h) eq H with go | ⟨l, _, rest⟩
      · exact go
      · refine writes_go H rest fun s hs => ?_
        rw [List.mem_singleton.mp hs]
        exact ⟨rfl, x, rfl⟩
    | displaces =>
      obtain ⟨suppliers, struck⟩ := displaced_judged J judged kw
      have whole := eq
      rw [displacing J judged] at whole
      rcases split_append _ _ whole with ⟨r, inside⟩ | ⟨l, before, tail⟩
      · exact H.operands _ _ r (displacing J judged) (assign_operands J).1
          (no_offsets _ a fun x hx q hq => J.plain (fun _ _ _ _ h => by cases h) q ((assign_operands J).2.1 x hx q hq))
          (assign_operands J).2.1 inside
      rcases split_append _ _ tail with ⟨r, inside⟩ | ⟨l', rfl, rest⟩
      · obtain ⟨q, reached, at_⟩ := resolution_names (kw := kw) (c := c) (a := a) (p := p) (sa := sa) (by rw [inside]; simp)
        refine ⟨_, _, q, (suppliers q reached).1, .took ?_, at_⟩
        rw [before]
        exact struck.append (Struck.reads fun s hs => resolveAccesses_read (inside ▸ List.mem_append_left _ hs))
      rcases l' with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, l'⟩⟩⟩ <;>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at rest
      · refine ⟨_, _, p, (suppliers p .self).1, .took ?_, .itself .read false (by simp) rest.1.symm⟩
        rw [before]
        exact struck.append (Struck.reads (quiet (by simp)))
      · exact absurd rest.2.1 no'
      · exact absurd rest.2.2.1 no
      · simp at rest
  | swap p q =>
    obtain ⟨bp, bq⟩ := swap_bares J
    have whole := eq
    simp only [evAccesses, List.append_assoc] at whole
    rcases resolve_split bp (l₀ := []) rfl (by simp)
      whole H with go | ⟨l, before, rest⟩
    · exact go
    rcases resolve_split bq before
      (fun s hs => resolveAccesses_read hs) rest H with go | ⟨l', rfl, last⟩
    · exact go
    rcases l' with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, l'⟩⟩⟩⟩ <;>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at last
    · refine H.takes p .read false (by simp) (bp p .self).1 (bp p .self).2 ?_ last.1.symm
      rw [before]
      exact quiet (quiet (by simp))
    · obtain ⟨rfl, here, _⟩ := last
      refine H.takes q .read false (by simp) (bq q .self).1 (bq q .self).2 ?_ here.symm
      rw [before]
      exact quiet (quiet (by simp))
    · exact absurd last.2.2.1 no
    · exact absurd last.2.2.2.1 no
    · simp at last
  | pop q x =>
    obtain ⟨bares, t, ty, typed⟩ := pop_ready J
    obtain ⟨⟨_, ready, _, named, _⟩, parts⟩ := bares q .self
    have whole := eq
    rw [pop_shape ty] at whole
    rcases resolve_split bares (l₀ := []) rfl (by simp) whole H with go | ⟨l, rfl, rest⟩
    · exact go
    have word : ∀ w, itsAccess a .read (q.extend [.measure w]) = sa → (∀ s ∈ l, s.kind = .read) →
        OfJudged kw c a (resolveAccesses kw c a q ++ l) sa := fun w here all =>
      H.takes _ .read false (by simp) (J.bare (ready_word ready) (named_word named typed)) (parts_word parts) (quiet all) here.symm
    rcases l with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, l⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at rest
    · exact word _ rest.1 (by simp)
    · obtain ⟨rfl, here, _⟩ := rest
      exact word _ here (by simp)
    · obtain ⟨rfl, rfl, here, _⟩ := rest
      exact word _ here (by simp)
    · obtain ⟨rfl, rfl, rfl, here, _⟩ := rest
      exact ⟨a, [], q.extend [.part t .last], J.bare (ready_last ready) (named_last named typed),
        .took (Struck.reads (quiet (by simp))), .itself .consume false (by simp) here.symm⟩
    · exact absurd rest.2.2.2.2.1 no
    · exact absurd rest.2.2.2.2.2.1 no'
    · simp at rest
  | update p f args ws =>
    have ok := RowShares.update_checked J.clean
    have mem : p ∈ (Ev.update p f args ws).places := List.mem_cons_self
    have bares := J.access_bares mem (List.isEmpty_iff.mp J.inputs.eager) ok
    have whole := eq
    rw [update_accesses, List.append_assoc] at whole
    rcases take_split bares (l₀ := []) (by split <;> simp) rfl (by simp) whole H with go | ⟨l₁, before₁, rest⟩
    · exact go
    obtain ⟨l, x, r, left', q, hx, before, reads, hq, w, reached, at_⟩ := argument_split before₁ rest
    obtain ⟨b, judged, struck, _⟩ := argument_state J hx hq kw
    obtain ⟨U, _, taken⟩ := judged w reached
    refine ⟨b, _, w, U, ?_, at_⟩
    have after := struck.append (Struck.reads (gone := l.flatMap (takes c)) reads)
    by_cases take : targetConsumed c p = true
    · refine .emptied p (resolveAccesses kw c a p) _ ?_ (fun s hs => resolveAccesses_read hs) (bares p .self).1 after
        (taken take).2 (taken take).1
      rw [before, List.append_assoc]
      simp only [targetAccess, take, ↓reduceIte, List.singleton_append]
    · refine .took ?_
      rw [before]
      refine Struck.append (Struck.reads fun s hs => ?_) after
      rcases List.mem_append.mp hs with hs | hs
      · exact resolveAccesses_read hs
      · rw [List.mem_singleton.mp hs]
        simp [take]
  | _ =>
    exact binding_event J (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) eq H

end Static

end EventCut
end Kernel
