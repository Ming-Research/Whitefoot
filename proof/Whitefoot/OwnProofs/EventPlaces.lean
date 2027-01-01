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
  refine ⟨fun _ through mem => ?_, named.root, fun s hs i hi => ?_, fun i hi => named.keyed i ?_, ?_⟩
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
  · simpa [OffsetReads.Inner, RPlace.innerPlaces, RPlace.extend, StepR.operands, StepR.syms] using named.inner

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
  refine ⟨no_deref typed, named.root, fun s hs i hi => ?_, fun i hi => named.keyed i ?_, ?_⟩
  · rcases List.mem_append.mp hs with hs | hs
    · exact named.syms s hs i hi
    · rw [List.mem_singleton.mp hs] at hi
      cases hi
  · exact (List.mem_append.mp hi).resolve_right (by simp)
  · simpa [OffsetReads.Inner, RPlace.innerPlaces, RPlace.extend, StepR.operands, StepR.syms] using named.inner

end Words

section Static
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty} {a b : AState Ty} {gone : List String} {e : Ev Ty}
  {n : Nat} {left right : List (SAccess Ty)} {sa : SAccess Ty}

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
      (∀ s ∈ left', s.kind = .read) ∧ FirstEvent.argPlace x = some p ∧ (sa ∈ resolveAccesses kw c a p ∨
        ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve a p, false, some p, none⟩) := by
  obtain ⟨l, x, r, left', right', hx, one, len⟩ := flatMap_at _ xs left.length sa (by
    rw [inside, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl)
  have before : left = l.flatMap (RowOperands.argAccesses kw c a) ++ left' := by
    have whole := inside
    rw [hx, List.flatMap_append, List.flatMap_cons, one, List.append_assoc, ← List.append_assoc] at whole
    exact (List.append_inj_left whole (by rw [List.length_append]; omega)).symm
  obtain ⟨reads, p, hp, at_⟩ := operand_access one
  exact ⟨l, x, r, left', p, hx, before, reads, hp, at_⟩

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
    (hp : FirstEvent.argPlace x = some p) : FirstEvent.Ready c b p ∧ namesPart p = false := by
  cases x with
  | own l =>
    cases l with
    | lit v => cases hp
    | use q m =>
      obtain rfl := Option.some.inj hp
      obtain ⟨ready, parts, _⟩ := ((leaf_used (c := c) (b, []) (.use q m)).2 clean).2
      exact ⟨ready, parts⟩
  | ref q =>
    obtain rfl := Option.some.inj hp
    obtain ⟨_, ready⟩ := (FirstEvent.argument c (b, []) (.ref q)).2 clean
    have none_ : formationRejection c b q = none := by
      simpa using (List.append_eq_nil_iff.mp clean).2
    exact ⟨ready q rfl, (RowPrefixReferencesProof.formation_checks none_).1⟩

/-- An accepted operand's keys are read through valid references. -/
theorem operand_check {z : FirstEvent.Acc Ty} {x : Arg Ty} (clean : (FirstEvent.argStep c z x).2 = []) {p : RPlace Ty}
    (hp : FirstEvent.argPlace x = some p) : accessRejection c z.1 p = none := by
  cases x with
  | own l =>
    cases l with
    | lit v => cases hp
    | use q m =>
      obtain rfl := Option.some.inj hp
      have judged : (useLeaf c z.1 (.use q m)).2 = [] := (List.append_eq_nil_iff.mp clean).2
      cases ok : accessRejection c z.1 q with
      | some r => simp [useLeaf, ok] at judged
      | none => rfl
  | ref q =>
    obtain rfl := Option.some.inj hp
    have none_ : formationRejection c z.1 q = none := by
      simpa using (List.append_eq_nil_iff.mp clean).2
    unfold formationRejection at none_
    split at none_
    · contradiction
    split at none_
    · contradiction
    · assumption

theorem operand_keys {z : FirstEvent.Acc Ty} {x : Arg Ty} (clean : (FirstEvent.argStep c z x).2 = []) {p : RPlace Ty}
    (hp : FirstEvent.argPlace x = some p) : ∀ y, KeyRef c p y → FirstEvent.Valid z.1.holders y := by
  cases x with
  | own l =>
    cases l with
    | lit v => cases hp
    | use q m =>
      obtain rfl := Option.some.inj hp
      have judged : (useLeaf c z.1 (.use q m)).2 = [] := (List.append_eq_nil_iff.mp clean).2
      cases ok : accessRejection c z.1 q with
      | some r => simp [useLeaf, ok] at judged
      | none => exact access_keys ok
  | ref q =>
    obtain rfl := Option.some.inj hp
    have none_ : formationRejection c z.1 q = none := by
      simpa using (List.append_eq_nil_iff.mp clean).2
    exact formation_keys none_

/-- The same of each argument of an accepted call, in the state before them. -/
theorem args_keys {args : List (Arg Ty)} {ws : List (RPlace Ty)} {dests : List String}
    (h : (callStep c a args ws dests).2 = []) :
    ∀ x ∈ args, ∀ p, FirstEvent.argPlace x = some p → ∀ q ∈ p :: p.innerPlaces c.body, ∀ y, KeyRef c q y → FirstEvent.Valid a.holders y := by
  refine (operands (fun a x => ∀ p, FirstEvent.argPlace x = some p → ∀ q ∈ p :: p.innerPlaces c.body, ∀ y, KeyRef c q y → FirstEvent.Valid a.holders y)
    (fun r all p hp q hq y ref => r.valid y (all p hp q hq y ref)) (FirstEvent.argStep c) (fun z x =>
      ⟨(FirstEvent.argument c z x).1, fun h => ⟨((FirstEvent.argument c z x).2 h).1, fun p hp q hq => by
        rcases List.mem_cons.mp hq with rfl | inner
        · exact operand_keys h hp
        · exact (OffsetReads.checked_source (a := a) (kw := oneRead)
            (Option.or_eq_none_iff.mp (operand_check h hp)).2 inner).2.1⟩⟩)
    args (a, []) ?_).2
  unfold callStep at h
  exact (List.append_eq_nil_iff.mp h).1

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
  have bytes (i : Sym) (q : RPlace Ty) : keyByte a' i q = keyByte a i q := by
    funext n
    simp only [keyByte, same]
  have eq : nestedReads c a' = nestedReads c a := by
    unfold nestedReads
    congr 1
    funext i q sp child w
    simp only [resolveWith, keyAccesses, operandRead, bytes, valueRead, same]
  simp only [resolveAccesses, resolveWith, offsetReads, keyAccesses, same, eq]

/-- An accepted assignment's target has its keys read through references that
are valid after the operands. -/
theorem assign_check {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {s : Src Ty} (clean : (evStep c a (.assign p s)).2 = []) :
    keyRejection c (useLeaves c a s.leaves).1 p = none := by
  have ok : keyRejection c (useLeaves c a s.leaves).1 p = none := by
    simp only [evStep] at clean
    split at clean
    · simp at clean
    · rename_i held
      split at held
      · exact (Option.or_eq_none_iff.mp held).2
      · exact held
  exact ok

theorem assign_keys {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {s : Src Ty} (clean : (evStep c a (.assign p s)).2 = []) :
    ∀ x, KeyRef c p x → FirstEvent.Valid (useLeaves c a s.leaves).1.holders x := by
  have ok : keyRejection c (useLeaves c a s.leaves).1 p = none := by
    simp only [evStep] at clean
    split at clean
    · simp at clean
    · rename_i held
      split at held
      · exact (Option.or_eq_none_iff.mp held).2
      · exact held
  exact keys_valid ok

/-! ## What the judgment says of an event -/

/-- What the judgment says of an event of a node of an accepted
program, `a` the state before it: it rejects nothing, the places it names and
the symbols it captures are formed and readable, no captured binding is read
after an access that consumed it, and its arguments are apart. -/
structure EventJudged (c : Ctx Ty) (a : AState Ty) (e : Ev Ty) : Prop where
  inv : RowOwners.RInv c a
  good : Joins.Good (RowBinding.StateRoot c.body) a
  clean : (evStep c a e).2 = []
  inners : operandsNamed c a e = true
  named : ∀ p ∈ e.places, Named c a p
  syms : ∀ i ∈ e.captures, ∀ x, c.body.syms.find? (·.1 == i) = some x → a.readable x.2 = true
  direct : ∀ p ∈ e.places, stepsTyped c.tc c.body p = true
  kept : readsKept (e.captures.filterMap fun i => (c.body.syms.find? (·.1 == i)).map (·.2))
    (evAccesses oneRead c a 0 e) = true
  apart : argumentsApart c a e = true
  later : laterArgumentRejections c a e = []
  typed : ∃ prog fn, evTyped c.tc prog fn c.body e = true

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
  have nested := RowOwners.evs_check _ places body atNode ins split
  simp only [Bool.and_eq_true] at nested
  have named := RowPart.named_of places calls body atNode ins split
  have at_ : nodeAt? tc prog pr fn j = some (ctxAt tc (pr fn) b j, input, node) := by
    simp [nodeAt?, body, ins, atNode, ctxAt]
  refine ⟨inv.events (prog := prog) (fn := fn) fun x hx => ok x (before x hx),
    RowBinding.good_after checked formed calls body atNode ins before, event_not_rejected checked at_ pre e post split,
    nested.1.1.1.1, named.1, named.2, typed.2.1, (Bool.and_eq_true_iff.mp (RowOwners.evs_check _ places body atNode ins split)).2, ?_,
    laterArguments_of_accepted checked body atNode ins split, _, _, typed.1⟩
  unfold programArgsApart at apart
  have af := List.all_eq_true.mp apart fn (List.mem_range.mpr (List.getElem?_eq_some_iff.mp body).1)
  simp only [body] at af
  have aj := List.all_eq_true.mp af j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp atNode).1)
  simp only [ins, atNode, Option.bind_some, id] at aj
  change nodeArgsApart (ctxAt tc (pr fn) b j) input node.evs = true at aj
  rw [split] at aj
  exact RowShares.nodeArgs_split _ pre input e _ aj

/-- Direct evidence for the place supplying a single read. -/
structure DirectNamed (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop where
  direct : DirectSlots c p
  root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x
  syms : ∀ s ∈ p.steps, ∀ i ∈ s.syms, ∀ x, c.body.syms.find? (·.1 == i) = some x → a.readable x.2 = true
  keyed : ∀ i, .key i ∈ p.steps → ∀ x, c.body.keyVar? i = some x → KeyTyped c x

theorem direct_named {p : RPlace Ty} (n : Named c a p) : DirectNamed c a p :=
  ⟨n.direct, n.root, n.syms, n.keyed⟩

theorem operand_named {p : RPlace Ty} (h : operandNamed c a b p = true)
    (keep : ∀ y, a.readable y = true → b.readable y = true) : DirectNamed c b p := by
  obtain ⟨root, _, steps, keys, syms⟩ := OffsetReads.facts h
  refine ⟨no_deref (c := c) steps, root, fun s hs i hi y hy => keep _ (syms s hs i hi y hy), ?_⟩
  intro i hi x var
  exact keysTyped_saved keys hi var

/-- What the judgment says of a place it judges in the state `b`, after
operands evaluated from `a` that took the bindings `gone`. -/
structure Judges (c : Ctx Ty) (a b : AState Ty) (gone : List String) (p : RPlace Ty) : Prop where
  operands : Operands c a b gone
  ready : FirstEvent.Ready c b p
  keys : ∀ x, KeyRef c p x → FirstEvent.Valid b.holders x
  named : DirectNamed c a p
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

/-- A place judged before any operand. -/
theorem EventJudged.bare (J : EventJudged c a e) {p : RPlace Ty} (ready : FirstEvent.Ready c a p) (named : Named c a p) :
    Judges c a a [] p :=
  ⟨.start J.inv J.good.liveNodup, ready, named_keys J.inv named, direct_named named, by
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
    {p : RPlace Ty} (hp : p ∈ e.places) (later : ∀ sb ∈ resolveAccesses oneRead c a p, sb ∈ B)
    {sa : SAccess Ty} (first : sa ∈ A) (consumes : sa.kind = .consume) {x : String}
    (hit : (sa.locs.any fun l => l.root == .binding x) = true) : ¬ Captured c p x := by
  rintro ⟨s, hs, i, hi, y, found, rfl⟩
  have kept := J.kept
  rw [eq] at kept
  have written : ∀ k, s ≠ .keys k := by
    rintro k rfl
    exact no_keys (J.direct p hp) k hs
  obtain ⟨sb, mem, reads, bound⟩ := symbol_read (kw := oneRead) (c := c) (a := a) hs written hi found
  refine readsKept_split kept first consumes hit (List.mem_filterMap.mpr ⟨i, ?_, by simp only [found, Option.map_some]⟩)
    (later sb (OffsetReads.direct mem)) reads bound
  exact List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨p, List.mem_append_left _ hp, List.mem_flatMap.mpr ⟨s, hs, hi⟩⟩)

/-- What a list of operands took, one of its accesses consumed: a place of an
event that is resolved after them captures no value of it. -/
theorem EventJudged.captured_after (J : EventJudged c a e) {xs : List (Arg Ty)} {lead rest : List (SAccess Ty)}
    (made : evAccesses oneRead c a 0 e = (lead ++ xs.flatMap (RowOperands.argAccesses oneRead c a)) ++ rest) {p : RPlace Ty}
    (hp : p ∈ e.places) (later : ∀ sb ∈ resolveAccesses oneRead c a p, sb ∈ rest) {y : String}
    (taken : y ∈ xs.flatMap (takes c)) : ¬ Captured c p y := by
  obtain ⟨sb, sits, consumes, strikes⟩ := taken_access (kw := oneRead) (a := a) taken
  exact J.captured made hp later (List.mem_append_right _ sits) consumes strikes.hit

/-- Captures in the resolution of a nested operand occur in the
same suffix as the containing selector. -/
theorem EventJudged.inner_capture (J : EventJudged c a e) {A B : List (SAccess Ty)}
    (eq : evAccesses oneRead c a 0 e = A ++ B) {p q : RPlace Ty} (hp : p ∈ e.places)
    (hq : q ∈ p.innerPlaces c.body) (ok : keyRejection c b p = none)
    (later : ∀ sb ∈ resolveAccesses oneRead c a p, sb ∈ B)
    {sa : SAccess Ty} (first : sa ∈ A) (consumes : sa.kind = .consume) {x : String}
    (hit : (sa.locs.any fun l => l.root == .binding x) = true) : ¬ Captured c q x := by
  rintro ⟨s, hs, i, hi, y, found, rfl⟩
  have typed := (OffsetReads.facts ((J.named p hp).inner q hq)).2.2.1
  have written : ∀ k, s ≠ .keys k := by
    rintro k rfl
    exact no_keys (c := c) typed k hs
  obtain ⟨sb, mem, reads, bound⟩ := symbol_read (kw := oneRead) (c := c) (a := a) hs written hi found
  have sub := (OffsetReads.checked_source (a := a) (kw := oneRead) ok hq).2.2
  have kept := (Bool.and_eq_true_iff.mp J.inners).2
  rw [eq] at kept
  refine readsKept_split kept first consumes hit (List.mem_filterMap.mpr ⟨i, ?_, by simp only [found, Option.map_some]⟩)
    (later sb (sub sb mem)) reads bound
  exact List.mem_flatMap.mpr ⟨q, List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, hq⟩),
    List.mem_flatMap.mpr ⟨s, hs, hi⟩⟩

def InnerJudges (c : Ctx Ty) (a b : AState Ty) (gone : List String) (p : RPlace Ty) : Prop :=
  ∀ q ∈ p.innerPlaces c.body, Judges c a b gone q ∧ namesPart q = false

theorem bare_inner {p : RPlace Ty} (O : Operands c a a []) (named : Named c a p) :
    InnerJudges c a a [] p := by
  intro q hq
  have h := named.inner q hq
  have ok := (OffsetReads.facts h).2.1
  have n := operand_named h fun _ => id
  refine ⟨⟨O, FirstEvent.access ok, access_keys ok, n, ?_⟩, no_part ok⟩
  rintro y ⟨s, hs, i, hi, z, found, rfl⟩
  exact ⟨n.syms s hs i hi z found, List.not_mem_nil⟩

theorem EventJudged.inner_after (J : EventJudged c a e) {xs : List (Arg Ty)} {lead rest : List (SAccess Ty)}
    (O : Operands c a b (xs.flatMap (takes c)))
    (made : evAccesses oneRead c a 0 e = (lead ++ xs.flatMap (RowOperands.argAccesses oneRead c a)) ++ rest)
    {p : RPlace Ty} (hp : p ∈ e.places) (ok : keyRejection c b p = none)
    (later : ∀ sb ∈ resolveAccesses oneRead c a p, sb ∈ rest) :
    InnerJudges c a b (xs.flatMap (takes c)) p := by
  intro q hq
  have h := (J.named p hp).inner q hq
  have n := operand_named h fun _ => id
  obtain ⟨ready, keys, _⟩ := OffsetReads.checked_source (a := a) (kw := oneRead) ok hq
  refine ⟨⟨O, ready, keys, n, fun y cap => ⟨?_, fun taken => ?_⟩⟩, no_part (OffsetReads.facts h).2.1⟩
  · obtain ⟨s, hs, i, hi, z, found, rfl⟩ := cap
    exact n.syms s hs i hi z found
  · obtain ⟨sb, sits, consumes, strikes⟩ := taken_access (kw := oneRead) (a := a) taken
    exact J.inner_capture made hp hq ok later (List.mem_append_right _ sits) consumes strikes.hit cap

/-- What a list of accesses that take operands does to the bindings: each that
is no read consumes from one taken. -/
def Struck (gone : List String) (left : List (SAccess Ty)) : Prop :=
  ∀ s ∈ left, s.kind ≠ .read → s.kind = .consume ∧ ∃ y ∈ gone, Strikes s y

/-- An operand judged after others, which an event evaluates after the accesses
`lead`. -/
theorem EventJudged.operand (J : EventJudged c a e) {xs : List (Arg Ty)} {lead : ReadWidths → List (SAccess Ty)}
    {rest : ReadWidths → Nat → List (SAccess Ty)}
    (made : ∀ kw k, evAccesses kw c a k e = lead kw ++ (xs.flatMap (RowOperands.argAccesses kw c a) ++ rest kw k))
    (clean : (RowEditEvents.argsFrom c xs a []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) {l r : List (Arg Ty)} {x : Arg Ty}
    (hx : xs = l ++ x :: r) {p : RPlace Ty} (hp : FirstEvent.argPlace x = some p) (kw : ReadWidths) :
    (∃ b, Judges c a b (l.flatMap (takes c)) p ∧ InnerJudges c a b (l.flatMap (takes c)) p) ∧ namesPart p = false ∧
      Struck (l.flatMap (takes c)) (l.flatMap (RowOperands.argAccesses kw c a)) := by
  have within : ∀ y ∈ l, y ∈ xs := fun y hy => by rw [hx]; exact List.mem_append_left _ hy
  have mem : p ∈ e.places := places x (by rw [hx]; simp) p hp
  have rooted := J.rooted places
  rw [hx] at clean
  obtain ⟨b, O, accepted, owns⟩ := operands_at l (.start J.inv J.good.liveNodup) (fun y hy => rooted y (within y hy)) clean
  rw [List.nil_append] at O
  obtain ⟨ready, parts⟩ := operand_ready accepted hp
  have named := J.named p mem
  have one : evAccesses oneRead c a 0 e = (lead oneRead ++ l.flatMap (RowOperands.argAccesses oneRead c a)) ++
      ((x :: r).flatMap (RowOperands.argAccesses oneRead c a) ++ rest oneRead 0) := by
    rw [made, hx, List.flatMap_append, List.append_assoc, List.append_assoc]
  have later : ∀ sb ∈ resolveAccesses oneRead c a p,
      sb ∈ (x :: r).flatMap (RowOperands.argAccesses oneRead c a) ++ rest oneRead 0 :=
    fun sb hsb => List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, List.mem_cons_self, argument_reads hp hsb⟩)
  have ok := (Option.or_eq_none_iff.mp (operand_check accepted hp)).2
  refine ⟨⟨b, ⟨O, ready, operand_keys accepted hp, direct_named named, fun y cap => ⟨?_, fun taken => ?_⟩⟩,
    J.inner_after O one mem ok later⟩, parts, fun s hs nonread => ?_⟩
  · obtain ⟨s, hs, i, hi, z, found, rfl⟩ := cap
    exact named.syms s hs i hi z found
  · exact J.captured_after one mem later taken cap
  · obtain ⟨y, hy, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨z, taken, strikes⟩ := operand_strikes hs nonread (owns y hy)
    exact ⟨(operand_takes hs nonread).1, z, List.mem_flatMap.mpr ⟨y, hy, taken⟩, strikes⟩

/-- A place judged after all of an event's operands. -/
theorem EventJudged.after (J : EventJudged c a e) {xs : List (Arg Ty)} {rest : ReadWidths → Nat → List (SAccess Ty)}
    (made : ∀ kw k, evAccesses kw c a k e = xs.flatMap (RowOperands.argAccesses kw c a) ++ rest kw k)
    (clean : (RowEditEvents.argsFrom c xs a []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) {p : RPlace Ty} (mem : p ∈ e.places)
    (ready : FirstEvent.Ready c (RowEditEvents.argsFrom c xs a []).1 p)
    (keys : ∀ x, KeyRef c p x → FirstEvent.Valid (RowEditEvents.argsFrom c xs a []).1.holders x)
    (later : ∀ sb ∈ resolveAccesses oneRead c a p, sb ∈ rest oneRead 0) (kw : ReadWidths) :
    Judges c a (RowEditEvents.argsFrom c xs a []).1 (xs.flatMap (takes c)) p ∧
      Struck (xs.flatMap (takes c)) (xs.flatMap (RowOperands.argAccesses kw c a)) := by
  obtain ⟨O, owns⟩ := operands_all xs (.start J.inv J.good.liveNodup) (J.rooted places) clean
  rw [List.nil_append] at O
  have named := J.named p mem
  refine ⟨⟨O, ready, keys, direct_named named, fun y cap => ⟨?_, fun taken => ?_⟩⟩, fun s hs nonread => ?_⟩
  · obtain ⟨s, hs, i, hi, z, found, rfl⟩ := cap
    exact named.syms s hs i hi z found
  · exact J.captured_after (lead := []) (by rw [List.nil_append]; exact made oneRead 0) mem later taken cap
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
a place judged after reads alone, a read of the place's resolution or the
access of the place itself. -/
structure Handles (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (e : Ev Ty) (left : List (SAccess Ty)) (sa : SAccess Ty)
    (Q : Prop) : Prop where
  words : ∀ kind h claim, e = .decide h claim → sa = ⟨kind, [], false, none, some (.word h claim)⟩ →
    (∀ s ∈ left, s.kind = .read) → Q
  writes : Whole sa → Q
  operands : ∀ (xs : List (Arg Ty)) (rest : ReadWidths → Nat → List (SAccess Ty)) (right : List (SAccess Ty)),
    (∀ kw k, evAccesses kw c a k e = xs.flatMap (RowOperands.argAccesses kw c a) ++ rest kw k) →
    (RowEditEvents.argsFrom c xs a []).2 = [] →
    (∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) →
    xs.flatMap (RowOperands.argAccesses kw c a) = left ++ sa :: right → Q
  resolves : ∀ p, FirstEvent.Ready c a p → namesPart p = false → Named c a p → (∀ s ∈ left, s.kind = .read) →
    sa ∈ resolveAccesses kw c a p → Q
  takes : ∀ p kind mark, kind ≠ .write → FirstEvent.Ready c a p → namesPart p = false → Named c a p →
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
    (eq : evAccesses kw c a n e = left ++ sa :: right)
    {Q : Prop} (H : Handles kw c a e left sa Q) :
    Q ∨ ∃ l, left = xs.flatMap (RowOperands.argAccesses kw c a) ++ l ∧
      rest kw n = l ++ sa :: right := by
  have whole := eq
  rw [show evAccesses kw c a n e = _ from made kw n] at whole
  rcases split_append _ _ whole with ⟨r, inside⟩ | after
  · exact .inl (H.operands xs rest r made clean places inside)
  · exact .inr after

/-- The operands of the values an event computes, and what it does after
them. -/
theorem leaves_split (ls : List (Leaf Ty)) (rest : ReadWidths → Nat → List (SAccess Ty))
    (made : ∀ kw k, evAccesses kw c a k e =
      ls.flatMap (leafAccesses kw c a) ++ rest kw k)
    (clean : (useLeaves c a ls).2 = []) (places : ∀ p m, .use p m ∈ ls → p ∈ e.places)
    (eq : evAccesses kw c a n e = left ++ sa :: right)
    {Q : Prop} (H : Handles kw c a e left sa Q) :
    Q ∨ ∃ l, left = ls.flatMap (leafAccesses kw c a) ++ l ∧
      rest kw n = l ++ sa :: right := by
  rw [leaves_accesses]
  refine args_split (ls.map .own) rest (fun kw k => by rw [← leaves_accesses]; exact made kw k) ?_ ?_ eq H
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
theorem resolve_split {p : RPlace Ty} (ready : FirstEvent.Ready c a p)
    (parts : namesPart p = false) (named : Named c a p) {l₀ l₁ tail : List (SAccess Ty)}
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
    exact .inl (H.resolves p ready parts named quiet (by rw [inside]; simp))
  · exact .inr after

/-- The same with the read or the consumption of the place itself. -/
theorem take_split {p : RPlace Ty} (ready : FirstEvent.Ready c a p)
    (parts : namesPart p = false) (named : Named c a p) {l₀ l₁ tail : List (SAccess Ty)}
    {kind : AccessKind} {mark : Bool} (nw : kind ≠ .write) (before : left = l₀ ++ l₁) (reads : ∀ s ∈ l₀, s.kind = .read)
    (here : resolveAccesses kw c a p ++
      ⟨kind, resolve a p, mark, some p, none⟩ :: tail = l₁ ++ sa :: right)
    {Q : Prop} (H : Handles kw c a e left sa Q) :
    Q ∨ ∃ l, l₁ = resolveAccesses kw c a p ++
      ⟨kind, resolve a p, mark, some p, none⟩ :: l ∧ tail = l ++ sa :: right := by
  rcases resolve_split ready parts named before reads here H with go | ⟨l, rfl, after⟩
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
    exact .inl (H.takes p kind mark nw ready parts named quiet rfl)
  | cons x l =>
    simp only [List.cons_append, List.cons.injEq] at after
    obtain ⟨rfl, after⟩ := after
    exact .inr ⟨l, rfl, after⟩

/-- What `Handles` gives holds at each access of an event that writes whole
bindings only. -/
theorem binding_event (J : EventJudged c a e) (ordinary : e.preparedName = none) (assign : ∀ p s, e ≠ .assign p s)
    (update : ∀ p f xs ws, e ≠ .update p f xs ws) (swap : ∀ p q, e ≠ .swap p q) (pop : ∀ b x, e ≠ .pop b x)
    (eq : evAccesses kw c a n e = left ++ sa :: right)
    {Q : Prop} (H : Handles kw c a e left sa Q) : Q := by
  have clean := J.clean
  have named := J.named
  have whole := eq
  have read : ∀ {p : RPlace Ty}, p ∈ e.places → accessRejection c a p = none →
      ∀ {tail : List (SAccess Ty)}, resolveAccesses kw c a p ++
        ⟨.read, resolve a p, false, some p, none⟩ :: tail = left ++ sa :: right →
      (∀ s ∈ tail, Whole s) → Q := by
    intro p mem ok tail here all
    rcases take_split (FirstEvent.access ok) (no_part ok) (named p mem) (l₀ := []) (by simp) rfl (by simp) here
      H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest all
  have form : ∀ {p : RPlace Ty}, Named c a p → FirstEvent.Ready c a p →
      namesPart p = false →
      ∀ {tail : List (SAccess Ty)}, resolveAccesses kw c a p ++ tail = left ++ sa :: right →
      (∀ s ∈ tail, Whole s) → Q := by
    intro p name ready parts tail here all
    rcases resolve_split ready parts name (l₀ := []) rfl (by simp) here H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest all
  cases e with
  | prepareRef _ => cases ordinary
  | assign p s => exact absurd rfl (assign p s)
  | update p f xs ws => exact absurd rfl (update p f xs ws)
  | swap p q => exact absurd rfl (swap p q)
  | pop b x => exact absurd rfl (pop b x)
  | init x s =>
    rcases leaves_split s.leaves (fun _ _ => [⟨.write, [bindingLoc x], false, none, none⟩]) (fun _ _ => rfl) clean
      (fun p m mem => by exact source_place mem) eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (whole_one x)
  | close x y => exact writes_go H (l := left) whole (whole_one x)
  | share x s t =>
    rcases leaves_split s.leaves (fun _ _ => []) (fun _ _ => (List.append_nil _).symm) clean
      (fun p m mem => by exact source_place mem) eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (by simp)
  | start f args x =>
    rcases leaves_split args (fun _ _ => []) (fun _ _ => (List.append_nil _).symm) clean
      (fun p m mem => by exact source_place mem) eq H with go | ⟨l, _, rest⟩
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
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs, source_place inside⟩)) eq H with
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
        exact List.mem_singleton_self _) eq H with go | ⟨l, _, rest⟩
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
        exact List.mem_singleton_self _) eq H with go | ⟨l, _, rest⟩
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
          | use q m => exact hp⟩)) eq H with go | ⟨l, _, rest⟩
    · exact go
    · simp at rest
  | read p =>
    have ok : accessRejection c a p = none := by simpa [evStep] using clean
    have here : resolveAccesses kw c a p ++ valueRead kw c a p =
        left ++ sa :: right := whole
    rcases valueRead_cases kw c a p with none_ | one
    · rw [none_] at here
      exact form (named p (by simp [Ev.places])) (FirstEvent.access ok) (no_part ok) here (by simp)
    · rw [one] at here
      exact read (by simp [Ev.places]) ok here (by simp)
  | test p v => exact read (by simp [Ev.places]) (by simpa [evStep] using clean) whole (by simp)
  | branch p => exact read (by simp [Ev.places]) (by simpa [evStep] using clean) whole (by simp)
  | decide h claim =>
    have ok : accessRejection c a h = none := by simpa [evStep] using clean
    rcases take_split (FirstEvent.access ok) (no_part ok) (named h (by simp [Ev.places])) (l₀ := []) (by simp) rfl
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
        rcases take_split (FirstEvent.access (ok y inside)) (no_part (ok y inside))
          (named y.2 (List.mem_map.mpr ⟨y, inside, rfl⟩)) (by simp) before reads here H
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
    exact form (named p (by simp [Ev.places])) (FirstEvent.formation ok) (RowPrefixReferencesProof.formation_checks ok).1
      whole (whole_one r)
  | selectRef p v bs =>
    have ok : accessRejection c a p = none := by
      simp only [evStep] at clean
      split at clean
      · simp at clean
      · assumption
    exact form (named p (by simp [Ev.places])) (FirstEvent.access ok) (no_part ok) whole (whole_map (fun x => x.1) bs)
  | formEntries r m keys i =>
    simp only [evStep] at clean
    split at clean
    · rename_i okm okk
      simp only [evAccesses, List.append_assoc] at whole
      rcases resolve_split (FirstEvent.formation okm) (RowPrefixReferencesProof.formation_checks okm).1
        (named m (by simp [Ev.places])) (l₀ := []) rfl (by simp) whole H with go | ⟨l, before, rest⟩
      · exact go
      rcases take_split (FirstEvent.formation okk) (RowPrefixReferencesProof.formation_checks okk).1
        (named keys (by simp [Ev.places])) (by simp) before (fun s hs => resolveAccesses_read hs) rest H with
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
      have n := named b (by simp [Ev.places])
      have shape : stepsTyped c.tc c.body (b.extend [.range t lo hi]) = true := by
        obtain ⟨_, _, typed⟩ := J.typed
        simp only [evTyped, ht] at typed
        split at typed
        · rename_i t' tb _ eq
          obtain rfl := Option.some.inj eq
          exact (Bool.and_eq_true_iff.mp typed).1
        · cases typed
      refine form ⟨no_deref shape, n.root, ?_, ?_, OffsetReads.range t J.inners⟩ (FirstEvent.formation ok) (RowPrefixReferencesProof.formation_checks ok).1 whole
        (whole_one r)
      · intro s hs i hi'
        rcases List.mem_append.mp hs with hs | hs
        · exact n.syms s hs i hi'
        · rw [List.mem_singleton.mp hs] at hi'
          exact J.syms i (List.mem_append_right _ hi')
      · intro i hi'
        rcases List.mem_append.mp hi' with hi' | hi'
        · exact n.keyed i hi'
        · cases List.mem_singleton.mp hi'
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

/-- The target of such an assignment is judged after its operands. -/
theorem displaced_judged {p : RPlace Ty} {s : Src Ty} (J : EventJudged c a (.assign p s))
    (judged : targetJudgment c (useLeaves c a s.leaves).1 p = .displaces) (kw : ReadWidths) :
    Judges c a (RowEditEvents.argsFrom c (s.leaves.map .own) a []).1 ((s.leaves.map Arg.own).flatMap (takes c)) p ∧
      Struck ((s.leaves.map Arg.own).flatMap (takes c))
        ((s.leaves.map Arg.own).flatMap (RowOperands.argAccesses kw c a)) := by
  obtain ⟨clean, places, after, _⟩ := assign_operands J
  refine J.after (displacing J judged) clean places List.mem_cons_self ?_ ?_ (fun sb hsb => List.mem_append_left _ hsb) kw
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

omit [DecidableEq Ty] in
/-- The bytes a key is read from are no run of elements an update consumes. -/
theorem key_no_run {k : String} (typed : KeyTyped c k) : namesRun c k = false := by
  obtain ⟨t, decl, elem⟩ := typed
  simp only [namesRun, decl]
  cases e : c.tc.rangeElem? t with
  | none => simp
  | some u =>
    rw [e] at elem
    have primitive : c.tc.primitive u = true := elem
    simp [primitive]

/-- A reference a key of an argument is read through is valid before the update,
and a consumed target is not at or above one of its locations. -/
theorem key_outlives (J : EventJudged c a (.update p f args ws)) (take : targetConsumed c p = true)
    {x : Arg Ty} (hx : x ∈ args) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q) {k : String}
    {u : RPlace Ty} (hu : u ∈ q :: q.innerPlaces c.body) (ref : KeyRef c u k) (typed : KeyTyped c k) : ∀ l ∈ resolve a p, ∀ r ∈ resolve a (keyPlace k),
      mayPrefixOrSelf c.tc c.proves l r = false := by
  have later := (later_clean take J.later).1
  obtain ⟨g, found, valid⟩ := args_keys later x hx q hq u hu k ref
  obtain ⟨before, apart⟩ := RowEditAccess.takes_survive _ _ _ _ _ g found valid
  intro l hl r hr
  simp only [keyPlace, resolve, before] at hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  have name : g.name = k := by simpa using List.find?_some before
  have kept := ((RowEditAccess.outlives_take (apart l hl)).1 t ht).resolve_right fun run => by
    have no := run.1
    rw [name, key_no_run typed] at no
    cases no
  have same : t.extend [] = t := by cases t <;> simp [Loc.extend, RPlace.extend]
  rw [← same] at kept
  exact kept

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

/-- The two independent checks of later selectors. In particular, an
unknown relation between two slots cannot establish separation. -/
theorem inner_apart (J : EventJudged c a (.update p f args ws)) (take : targetConsumed c p = true)
    {x : Arg Ty} (hx : x ∈ args) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q)
    {u : RPlace Ty} (hu : u ∈ updateSources c q) :
    ∀ l ∈ resolve a p, ∀ r ∈ resolve a u, overlapsLoc c.tc c.proves l r = false := by
  intro l hl r hr
  cases x with
  | ref v =>
    obtain rfl := Option.some.inj hq
    have live := (later_clean take J.later).2
    unfold updateSourcesLive at live
    have all := List.all_eq_true.mp live (.ref v) hx
    dsimp only at all
    have hit := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all u hu) l hl) r hr
    simpa using (Bool.and_eq_true_iff.mp hit).2
  | own leaf =>
    cases leaf with
    | lit => cases hq
    | use v sp =>
      obtain rfl := Option.some.inj hq
      have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp J.apart).2).2
      simp only [updateValuesApart, take, ↓reduceIte] at all
      have at_ := List.all_eq_true.mp all (.own (.use v sp)) hx
      dsimp only at at_
      exact (Bool.not_eq_true' _).mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp at_ u hu) l hl) r hr)

/-- The state that judges an argument after the target and the arguments `l`,
and what it says of the argument's place: no symbol of it is captured from the
binding the target is in, where the update takes the target. -/
theorem argument_state (J : EventJudged c a (.update p f args ws)) {l r : List (Arg Ty)} {x : Arg Ty}
    (hx : args = l ++ x :: r) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q) (kw : ReadWidths) :
    (∃ b, Judges c a b (l.flatMap (takes c)) q ∧ InnerJudges c a b (l.flatMap (takes c)) q) ∧ namesPart q = false ∧
      Struck (l.flatMap (takes c)) (l.flatMap (RowOperands.argAccesses kw c a)) ∧
      (targetConsumed c p = true → ∀ u ∈ q :: q.innerPlaces c.body, ∀ y, Captured c u y → ∀ m ∈ resolve a p, m.root ≠ .binding y) := by
  obtain ⟨places, clean, _⟩ := update_judged J
  obtain ⟨judged, parts, struck⟩ := J.operand (lead := fun kw => resolveAccesses kw c a p ++ [targetAccess c a p])
    (rest := fun _ _ => []) (fun kw k => (update_accesses kw k).trans (by simp only [List.append_nil])) clean places hx hq kw
  refine ⟨judged, parts, struck, fun take u hu y cap m hm root => ?_⟩
  have mem := places x (by rw [hx]; simp) q hq
  have later : ∀ sb ∈ resolveAccesses oneRead c a q, sb ∈ args.flatMap (RowOperands.argAccesses oneRead c a) :=
    fun sb hsb => List.mem_flatMap.mpr ⟨x, by rw [hx]; simp, argument_reads hq hsb⟩
  have first : targetAccess c a p ∈ resolveAccesses oneRead c a p ++ [targetAccess c a p] := by simp
  have hit : ((targetAccess c a p).locs.any fun l => l.root == .binding y) = true :=
    List.any_eq_true.mpr ⟨m, hm, by simp [root]⟩
  rcases List.mem_cons.mp hu with rfl | hu
  · exact J.captured (update_accesses oneRead 0) mem later first (by simp [take]) hit cap
  rw [hx] at clean
  obtain ⟨_, _, accepted, _⟩ := operands_at l (.start J.inv J.good.liveNodup)
    (fun z hz => J.rooted places z (by rw [hx]; exact List.mem_append_left _ hz)) clean
  exact J.inner_capture (update_accesses oneRead 0) mem hu (Option.or_eq_none_iff.mp (operand_check accepted hq)).2
    later first (by simp [take]) hit cap

omit [DecidableEq Ty] in
/-- The argument that makes an access after the target's, and the accesses made
before it. -/
theorem argument_split {l₁ : List (SAccess Ty)} (before₁ : left = resolveAccesses kw c a p ++ targetAccess c a p :: l₁)
    (rest : args.flatMap (RowOperands.argAccesses kw c a) = l₁ ++ sa :: right) :
    ∃ l x r left' q, args = l ++ x :: r ∧
      left = (resolveAccesses kw c a p ++ [targetAccess c a p]) ++
        (l.flatMap (RowOperands.argAccesses kw c a) ++ left') ∧
      (∀ s ∈ left', s.kind = .read) ∧ FirstEvent.argPlace x = some q ∧
        (sa ∈ resolveAccesses kw c a q ∨ ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve a q, false, some q, none⟩) := by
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
theorem pop_ready {q : RPlace Ty} {x : String} (J : EventJudged c a (.pop q x)) : FirstEvent.Ready c a q ∧
    namesPart q = false ∧ Named c a q ∧
    ∃ t, c.body.placeTy c.tc q = some t ∧ stepsTyped c.tc c.body (q.extend [.part t .last]) = true := by
  have ok : accessRejection c a q = none := by
    have clean := J.clean
    simp only [evStep, popStep] at clean
    split at clean
    · simp at clean
    · assumption
  refine ⟨FirstEvent.access ok, no_part ok, J.named q (by simp [Ev.places]), ?_⟩
  obtain ⟨_, _, typed⟩ := J.typed
  simp only [evTyped] at typed
  split at typed
  · rename_i t ty
    exact ⟨t, ty, (Bool.and_eq_true_iff.mp typed).1⟩
  · cases typed

/-! ## The place of each read and consumption -/

/-- The access `sa` is a read of the resolution of the place `p`, or an access
of `p` itself that is no write. -/
inductive Names (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (sa : SAccess Ty) : Prop where
  | resolves (mem : sa ∈ resolveAccesses kw c a p) : Names kw c a p sa
  | itself (kind : AccessKind) (mark : Bool) (nw : kind ≠ .write) (eq : sa = ⟨kind, resolve a p, mark, some p, none⟩) :
      Names kw c a p sa

/-- A read of a byte of a map's key that is written as a range. -/
def DirectByte (sa : SAccess Ty) : Prop := ∃ i n, sa.subject = some (.key ⟨none, i, some n⟩)

/-- The place actually supplying the access, after descending past
any selectors that evaluate it: a read it is resolved by, a byte of the range
it forms as a map's key, or an access of it that is no write. -/
inductive DirectNames (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (sa : SAccess Ty) : Prop where
  | resolves (mem : sa ∈ directAccesses kw c a p) : DirectNames kw c a p sa
  | byte {i : Sym} {sp : Spell} {n : Nat} (slot : c.body.offset? i = some (p, sp)) (range : p.formsRange = true)
      (eq : sa = keyByte a i p n) : DirectNames kw c a p sa
  | itself (kind : AccessKind) (mark : Bool) (nw : kind ≠ .write) (eq : sa = ⟨kind, resolve a p, mark, some p, none⟩) :
      DirectNames kw c a p sa

omit [DecidableEq Ty] in
/-- A read of a place's resolution or of one of its uses is supplied by it. -/
theorem direct_names {p : RPlace Ty} {us : List (SAccess Ty)} (use : OffsetReads.Uses kw c a p us)
    (mem : sa ∈ directAccesses kw c a p ++ us) : DirectNames kw c a p sa := by
  rcases List.mem_append.mp mem with direct | used
  · exact .resolves direct
  cases use with
  | value => exact .itself .read false (by simp) (valueRead_mem used)
  | bytes slot range =>
    obtain ⟨n, _, eq⟩ := List.mem_map.mp used
    exact .byte slot range eq.symm

omit [DecidableEq Ty] in
theorem Names.source {outer : RPlace Ty} (h : Names kw c a outer sa) :
    ∃ q ∈ outer :: outer.innerPlaces c.body, DirectNames kw c a q sa ∧
      (kw.length = false → sa.place ≠ none ∨ DirectByte sa → q = outer ∨ q ∈ updateSources c outer) := by
  cases h with
  | itself k m nw eq => exact ⟨outer, .head _, .itself k m nw eq, fun _ _ => .inl rfl⟩
  | resolves mem =>
    rcases (OffsetReads.resolution kw c a outer).mem mem with direct | ⟨q, hq, us, use, at_⟩
    · exact ⟨outer, .head _, .resolves direct, fun _ _ => .inl rfl⟩
    refine ⟨q, .tail _ hq, direct_names use at_, fun physical yes => .inr ?_⟩
    refine List.mem_filter.mpr ⟨hq, (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr fun len => ?_)⟩
    obtain ⟨last, r, only⟩ := captured_resolve (kw := kw) (st := a) (c := c) len
    cases use with
    | bytes slot range => simp [RPlace.formsRange, last] at range
    | value =>
      have empty : valueRead kw c a q = [] := by simp [valueRead, lengthOmitted, physical, len]
      rw [empty, List.append_nil] at at_
      have read := OffsetReads.direct at_
      rw [only] at read
      obtain rfl := List.mem_singleton.mp read
      rcases yes with place | ⟨_, _, byte⟩
      · exact place rfl
      · cases byte

/-- What an event did in the accesses `left` before one of the place `p`: it
took operands in the bindings `gone`; or it took the place `q` first, a target
that the judgment keeps apart from `p`, in a binding that no symbol of `p` is
captured from. -/
inductive Since (need : Prop) (c : Ctx Ty) (a : AState Ty) (gone : List String) (p : RPlace Ty) (left : List (SAccess Ty)) : Prop where
  | took (struck : Struck gone left) : Since need c a gone p left
  | emptied (q : RPlace Ty) (A B : List (SAccess Ty))
      (eq : left = A ++ ⟨.consume, resolve a q, true, some q, none⟩ :: B) (quiet : ∀ s ∈ A, s.kind = .read)
      (before : Judges c a a [] q) (struck : Struck gone B)
      (apart : need → ∀ l ∈ resolve a q, ∀ r ∈ resolve a p, overlapsLoc c.tc c.proves l r = false)
      (captured : ∀ y, Captured c p y → ∀ m ∈ resolve a q, m.root ≠ .binding y) : Since need c a gone p left

/-- The access `sa`, after the accesses `left` of an event, is of a place the
event judges where it has done no more than `Since` says. -/
def OfJudged (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (left : List (SAccess Ty)) (sa : SAccess Ty) : Prop :=
  ∃ b gone p, Judges c a b gone p ∧ Since (kw.length = false ∧ (sa.place ≠ none ∨ DirectByte sa)) c a gone p left ∧ DirectNames kw c a p sa

theorem judged_read {p : RPlace Ty} (U : Judges c a b gone p) (inner : InnerJudges c a b gone p)
    (struck : Struck gone left) (names : Names kw c a p sa) : OfJudged kw c a left sa := by
  obtain ⟨q, hq, direct, _⟩ := names.source
  refine ⟨b, gone, q, ?_, .took struck, direct⟩
  rcases List.mem_cons.mp hq with rfl | h
  · exact U
  · exact (inner q h).1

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
    intro xs rest right made clean places inside
    obtain ⟨l, x, r, left', p, hx, before, reads, hp, at_⟩ := attempted_operand inside
    obtain ⟨⟨b, U, inner⟩, _, struck⟩ := J.operand (lead := fun _ => []) (rest := rest) (fun kw k => made kw k) clean places hx hp kw
    refine judged_read U inner ?_ (at_.elim .resolves fun ⟨kind, nw, eq⟩ => .itself kind false nw eq)
    rw [before]
    exact struck.append (Struck.reads reads)
  resolves := fun p ready _ named reads mem =>
    judged_read (J.bare ready named) (bare_inner (.start J.inv J.good.liveNodup) named) (Struck.reads reads) (.resolves mem)
  takes := fun p kind mark nw ready _ named reads eq =>
    ⟨a, [], p, J.bare ready named, .took (Struck.reads reads), .itself kind mark nw eq⟩

/-- Each read or consumption outside a decision word is of a place the judgment
judges, and before it the event has done no more than take operands and, in an
update, its target. -/
theorem judged_place (J : EventJudged c a e) (ordinary : e.preparedName = none) (eq : evAccesses kw c a n e = left ++ sa :: right)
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
        simp [resolveAccesses, resolveWith, writtenSteps, holderOf, wholeOf]
      rcases leaves_split s.leaves (fun _ _ => [⟨.write, [bindingLoc x], false, some (wholeOf x), none⟩])
        (fun kw k => by
          simp only [evAccesses, judged, same, resolve_same same, none_, List.append_assoc, List.nil_append]
          rfl) ok places eq H with go | ⟨l, _, rest⟩
      · exact go
      · refine writes_go H rest fun s hs => ?_
        rw [List.mem_singleton.mp hs]
        exact ⟨rfl, x, rfl⟩
    | displaces =>
      obtain ⟨U, struck⟩ := displaced_judged J judged kw
      have whole := eq
      rw [displacing J judged] at whole
      rcases split_append _ _ whole with ⟨r, inside⟩ | ⟨l, before, tail⟩
      · exact H.operands _ _ r (displacing J judged) (assign_operands J).1 (assign_operands J).2.1 inside
      rcases split_append _ _ tail with ⟨r, inside⟩ | ⟨l', rfl, rest⟩
      · have check : keyRejection c (RowEditEvents.argsFrom c (s.leaves.map .own) a []).1 p = none := by
          rw [← (assign_operands J).2.2.1]
          exact assign_check J.clean
        have inner := J.inner_after (lead := []) U.operands (by rw [List.nil_append]; exact displacing J judged oneRead 0)
          List.mem_cons_self check (fun sb hsb => List.mem_append_left _ hsb)
        refine judged_read U inner ?_ (.resolves (by rw [inside]; simp))
        rw [before]
        exact struck.append (Struck.reads fun s hs => resolveAccesses_read (inside ▸ List.mem_append_left _ hs))
      rcases l' with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, l'⟩⟩⟩ <;>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at rest
      · refine ⟨_, _, p, U, .took ?_, .itself .read false (by simp) rest.1.symm⟩
        rw [before]
        exact struck.append (Struck.reads (quiet (by simp)))
      · exact absurd rest.2.1 no'
      · exact absurd rest.2.2.1 no
      · simp at rest
  | swap p q =>
    have okp := RowShares.swap_checked J.clean
    have okq := RowShares.swap_second_checked J.clean
    have whole := eq
    simp only [evAccesses, List.append_assoc] at whole
    rcases resolve_split (FirstEvent.access okp) (no_part okp) (J.named p (by simp [Ev.places])) (l₀ := []) rfl (by simp)
      whole H with go | ⟨l, before, rest⟩
    · exact go
    rcases resolve_split (FirstEvent.access okq) (no_part okq) (J.named q (by simp [Ev.places])) before
      (fun s hs => resolveAccesses_read hs) rest H with go | ⟨l', rfl, last⟩
    · exact go
    rcases l' with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, l'⟩⟩⟩⟩ <;>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at last
    · refine H.takes p .read false (by simp) (FirstEvent.access okp) (no_part okp) (J.named p (by simp [Ev.places])) ?_
        last.1.symm
      rw [before]
      exact quiet (quiet (by simp))
    · obtain ⟨rfl, here, _⟩ := last
      refine H.takes q .read false (by simp) (FirstEvent.access okq) (no_part okq) (J.named q (by simp [Ev.places])) ?_
        here.symm
      rw [before]
      exact quiet (quiet (by simp))
    · exact absurd last.2.2.1 no
    · exact absurd last.2.2.2.1 no
    · simp at last
  | pop q x =>
    obtain ⟨ready, parts, named, t, ty, typed⟩ := pop_ready J
    have whole := eq
    rw [pop_shape ty] at whole
    rcases resolve_split ready parts named (l₀ := []) rfl (by simp) whole H with go | ⟨l, rfl, rest⟩
    · exact go
    have word : ∀ w, itsAccess a .read (q.extend [.measure w]) = sa → (∀ s ∈ l, s.kind = .read) →
        OfJudged kw c a (resolveAccesses kw c a q ++ l) sa := fun w here all =>
      H.takes _ .read false (by simp) (ready_word ready) (parts_word parts) (named_word named typed) (quiet all) here.symm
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
    have readyp := FirstEvent.access ok
    have namedp := J.named p List.mem_cons_self
    have whole := eq
    rw [update_accesses, List.append_assoc] at whole
    rcases take_split readyp (no_part ok) namedp (l₀ := []) (by split <;> simp) rfl (by simp) whole H with
      go | ⟨l₁, before₁, rest⟩
    · exact go
    obtain ⟨l, x, r, left', q, hx, before, reads, hq, at_⟩ := argument_split before₁ rest
    obtain ⟨⟨b, U, inner⟩, _, struck, captured⟩ := argument_state J hx hq kw
    have names : Names kw c a q sa := at_.elim .resolves fun ⟨kind, nw, eq⟩ => .itself kind false nw eq
    obtain ⟨u, hu, direct, selected⟩ := names.source
    have V : Judges c a b (l.flatMap (takes c)) u := by
      rcases List.mem_cons.mp hu with rfl | h
      · exact U
      · exact (inner u h).1
    refine ⟨b, _, u, V, ?_, direct⟩
    have after := struck.append (Struck.reads (gone := l.flatMap (takes c)) reads)
    by_cases take : targetConsumed c p = true
    · refine .emptied p (resolveAccesses kw c a p) _ ?_ (fun s hs => resolveAccesses_read hs) (J.bare readyp namedp) after
        ?_ (captured take u hu)
      · rw [before, List.append_assoc]
        simp only [targetAccess, take, ↓reduceIte, List.singleton_append]
      · intro need
        rcases selected need.1 need.2 with rfl | src
        · exact target_apart J take (by rw [hx]; simp) hq
        · exact inner_apart J take (by rw [hx]; simp) hq src
    · refine .took ?_
      rw [before]
      refine Struck.append (Struck.reads fun s hs => ?_) after
      rcases List.mem_append.mp hs with hs | hs
      · exact resolveAccesses_read hs
      · rw [List.mem_singleton.mp hs]
        simp [take]
  | _ =>
    exact binding_event J ordinary (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) eq H

end Static

end EventCut
end Kernel
