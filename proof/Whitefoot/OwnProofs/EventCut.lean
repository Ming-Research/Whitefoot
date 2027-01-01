module

public import Whitefoot.OwnProofs.FirstAccess
public import Whitefoot.OwnProofs.PartBoundaries
public import Whitefoot.OwnProofs.StateLanding
public import Whitefoot.OwnProofs.WriteSource

/-!
# A row cut inside an event (part L4)

A cut between two accesses of an event lies after a boundary, where
`RowPart.Boundary` says what the store holds. This file carries that to the
cut. The operands evaluated since have only consumed bindings that are no
longer live (`Operands`), so every other root is as the boundary left it
(`roots_since`), and what the next place uses is still there.

A reference selects places that fit their types but at the row's entry
targets, which the row may have changed. An access is under the row, so the
place it names lies in a whole one at or below a selected place
(`holder_way`).
-/

@[expose] public section


namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

/-! ## The operands before an access -/

section Static
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty} {a b : AState Ty} {gone : List String}

/-- The binding whose value an operand consumes. -/
def takes (c : Ctx Ty) : Arg Ty → List String
  | .own (.use p .move) => (ownRoot c p).toList
  | _ => []

/-- `b` is the state after operands evaluated from `a`, which consumed the
bindings `gone`. -/
structure Operands (c : Ctx Ty) (a b : AState Ty) (gone : List String) : Prop where
  restricts : FirstEvent.Restricts a b
  inv : RowOwners.RInv c b
  nodup : b.live.Nodup
  res : ∀ p, resolve b p = resolve a p
  dead : ∀ y ∈ gone, c.body.isOwn y = true ∧ y ∉ b.live
  alive : ∀ y ∈ gone, y ∈ a.live

omit [DecidableEq Ty] in
theorem Operands.start (inv : RowOwners.RInv c a) (nodup : a.live.Nodup) : Operands c a a [] :=
  ⟨.refl a, inv, nodup, fun _ => rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- An operand's place is rooted at no state, and a consumed one at a binding
that owns it. -/
def Rooted (x : Arg Ty) : Prop := ∀ p m, x = .own (.use p m) → ∀ z, p.root ≠ .state z

/-- One more operand. -/
theorem Operands.next (h : Operands c a b gone) {x : Arg Ty} (rooted : Rooted x)
    (clean : (FirstEvent.argStep c (b, []) x).2 = []) :
    Operands c a (FirstEvent.argStep c (b, []) x).1 (gone ++ takes c x) ∧
      ∀ p, x = .own (.use p .move) → ∃ y, ownRoot c p = some y := by
  have still : takes c x = [] → (FirstEvent.argStep c (b, []) x).1 = b →
      Operands c a (FirstEvent.argStep c (b, []) x).1 (gone ++ takes c x) := by
    intro none_ same
    rw [none_, same, List.append_nil]
    exact h
  cases x with
  | ref p => exact ⟨still rfl rfl, fun _ e => by cases e⟩
  | own l =>
    cases l with
    | lit v => exact ⟨still rfl rfl, fun _ e => by cases e⟩
    | use p m =>
      cases m with
      | bare =>
        refine ⟨still rfl ?_, fun _ e => by cases e⟩
        show (useLeaf c b (.use p .bare)).1 = b
        unfold useLeaf
        dsimp only
        split <;> rfl
      | move =>
        have clean : (useLeaf c b (.use p .move)).2 = [] := clean
        obtain ⟨y, hy, narrow, inv, nodup, off, res⟩ :=
          RowShape.move_after h.inv h.nodup (rooted p .move rfl) clean
        refine ⟨⟨h.restricts.trans narrow, inv, nodup, fun q => (res q).trans (h.res q), fun z hz => ?_,
          fun z hz => ?_⟩, ?_⟩
        · rcases List.mem_append.mp hz with hz | hz
          · exact ⟨(h.dead z hz).1, fun live => (h.dead z hz).2 (narrow.live z live)⟩
          · obtain rfl : z = y := by simpa [takes, hy, eq_comm] using hz
            exact ⟨(RowOperands.ownRoot_some hy).2.1, off⟩
        · rcases List.mem_append.mp hz with hz | hz
          · exact h.alive z hz
          · obtain rfl : z = y := by simpa [takes, hy, eq_comm] using hz
            exact h.restricts.live _ (((leaf_used (c := c) (b, []) (.use p .move)).2 clean).2.1.2 _ hy)
        · intro q e
          cases e
          exact ⟨y, hy⟩

/-- The operands before one of a list that rejects none, and that one. -/
theorem operands_at : ∀ (xs : List (Arg Ty)) {b : AState Ty} {gone : List String} {rs : List OwnRejection}
    {y : Arg Ty} {ys : List (Arg Ty)}, Operands c a b gone → (∀ x ∈ xs, Rooted x) →
    (RowEditEvents.argsFrom c (xs ++ y :: ys) b rs).2 = [] →
    ∃ b', Operands c a b' (gone ++ xs.flatMap (takes c)) ∧ (FirstEvent.argStep c (b', []) y).2 = [] ∧
      ∀ x ∈ xs, ∀ p, x = .own (.use p .move) → ∃ z, ownRoot c p = some z
  | [], b, gone, rs, y, ys, h, _, clean => by
    refine ⟨b, by simpa using h, ?_, fun _ hx => by cases hx⟩
    cases y with
    | own l =>
      rw [List.nil_append, RowEditEvents.argsFrom_own] at clean
      exact (List.append_eq_nil_iff.mp (RowEditEvents.argsFrom_rs c ys _ _ clean)).2
    | ref p =>
      rw [List.nil_append, RowEditEvents.argsFrom_ref] at clean
      exact (List.append_eq_nil_iff.mp (RowEditEvents.argsFrom_rs c ys _ _ clean)).2
  | x :: xs, b, gone, rs, y, ys, h, rooted, clean => by
    have step : (FirstEvent.argStep c (b, []) x).2 = [] ∧ ∃ rs',
        (RowEditEvents.argsFrom c (xs ++ y :: ys) (FirstEvent.argStep c (b, []) x).1 rs').2 = [] := by
      cases x with
      | own l =>
        rw [List.cons_append, RowEditEvents.argsFrom_own] at clean
        exact ⟨(List.append_eq_nil_iff.mp (RowEditEvents.argsFrom_rs c _ _ _ clean)).2, _, clean⟩
      | ref p =>
        rw [List.cons_append, RowEditEvents.argsFrom_ref] at clean
        exact ⟨(List.append_eq_nil_iff.mp (RowEditEvents.argsFrom_rs c _ _ _ clean)).2, _, clean⟩
    obtain ⟨one, rs', rest⟩ := step
    obtain ⟨next, own⟩ := h.next (rooted x List.mem_cons_self) one
    obtain ⟨b', all, last, owns⟩ := operands_at xs next (fun z hz => rooted z (List.mem_cons_of_mem _ hz)) rest
    refine ⟨b', by simpa [List.append_assoc] using all, last, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact own
    · exact owns z hz

/-- All of a list of operands that rejects none. -/
theorem operands_all : ∀ (xs : List (Arg Ty)) {b : AState Ty} {gone : List String} {rs : List OwnRejection},
    Operands c a b gone → (∀ x ∈ xs, Rooted x) → (RowEditEvents.argsFrom c xs b rs).2 = [] →
    Operands c a (RowEditEvents.argsFrom c xs b rs).1 (gone ++ xs.flatMap (takes c)) ∧
      ∀ x ∈ xs, ∀ p, x = .own (.use p .move) → ∃ z, ownRoot c p = some z
  | [], b, gone, rs, h, _, _ => ⟨by simpa [RowEditEvents.argsFrom] using h, fun _ hx => by cases hx⟩
  | x :: xs, b, gone, rs, h, rooted, clean => by
    have step : (FirstEvent.argStep c (b, []) x).2 = [] ∧ ∃ rs',
        RowEditEvents.argsFrom c (x :: xs) b rs =
          RowEditEvents.argsFrom c xs (FirstEvent.argStep c (b, []) x).1 rs' := by
      cases x with
      | own l =>
        rw [RowEditEvents.argsFrom_own] at clean ⊢
        exact ⟨(List.append_eq_nil_iff.mp (RowEditEvents.argsFrom_rs c _ _ _ clean)).2, _, rfl⟩
      | ref p =>
        rw [RowEditEvents.argsFrom_ref] at clean ⊢
        exact ⟨(List.append_eq_nil_iff.mp (RowEditEvents.argsFrom_rs c _ _ _ clean)).2, _, rfl⟩
    obtain ⟨one, rs', eq⟩ := step
    rw [eq] at clean ⊢
    obtain ⟨next, own⟩ := h.next (rooted x List.mem_cons_self) one
    obtain ⟨all, owns⟩ := operands_all xs next (fun z hz => rooted z (List.mem_cons_of_mem _ hz)) clean
    refine ⟨by simpa [List.append_assoc] using all, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact own
    · exact owns z hz

/-- The operands of a computed value are arguments passed by value. -/
theorem leaves_args : ∀ (ls : List (Leaf Ty)) (b : AState Ty) (rs : List OwnRejection),
    RowEditEvents.useFrom c ls b rs = RowEditEvents.argsFrom c (ls.map .own) b rs
  | [], _, _ => rfl
  | l :: ls, b, rs => by
    rw [List.map_cons, RowEditEvents.argsFrom_own]
    exact leaves_args ls _ _

omit [DecidableEq Ty] in
theorem leaves_accesses (ls : List (Leaf Ty)) : ls.flatMap (leafAccesses kw c a) =
    (ls.map Arg.own).flatMap (RowOperands.argAccesses kw c a) := by
  rw [List.flatMap_map]
  rfl

/-- Where an element of a flattened list comes from. -/
theorem flatMap_at {α β : Type} (f : α → List β) : ∀ (xs : List α) (n : Nat) (y : β), (xs.flatMap f)[n]? = some y →
    ∃ l x r left right, xs = l ++ x :: r ∧ f x = left ++ y :: right ∧ n = (l.flatMap f).length + left.length
  | [], _, _, h => by simp at h
  | x :: xs, n, y, h => by
    rw [List.flatMap_cons] at h
    by_cases lt : n < (f x).length
    · rw [List.getElem?_append_left lt] at h
      obtain ⟨_, eq⟩ := List.getElem?_eq_some_iff.mp h
      refine ⟨[], x, xs, (f x).take n, (f x).drop (n + 1), rfl, ?_, ?_⟩
      · rw [← eq, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
      · simp only [List.flatMap_nil, List.length_nil, List.length_take]
        omega
    · rw [List.getElem?_append_right (by omega)] at h
      obtain ⟨l, z, r, left, right, eq, inside, count⟩ := flatMap_at f xs _ y h
      refine ⟨x :: l, z, r, left, right, by rw [eq]; rfl, inside, ?_⟩
      rw [List.flatMap_cons, List.length_append]
      omega

/-- An access strikes the binding `y`: its one location is a path of `y`
through no reference. -/
def Strikes (sa : SAccess Ty) (y : String) : Prop :=
  ∃ q : RPlace Ty, sa.locs = [Loc.path q] ∧ q.root = .binding y ∧ .deref ∉ q.steps

omit [DecidableEq Ty] in
theorem strikes_binding (y : String) (kind : AccessKind) (mark : Bool) (key : Option (Subject Ty)) :
    Strikes (⟨kind, [bindingLoc y], mark, none, key⟩ : SAccess Ty) y := ⟨⟨.binding y, []⟩, rfl, rfl, by simp⟩

omit [DecidableEq Ty] in
/-- An operand's one access that is no read consumes the place it moves. -/
theorem operand_move {x : Arg Ty} {sa : SAccess Ty} (mem : sa ∈ RowOperands.argAccesses kw c a x)
    (nonread : sa.kind ≠ .read) :
    ∃ p, x = .own (.use p .move) ∧ sa = ⟨.consume, resolve a p, false, some p, none⟩ := by
  cases x with
  | ref p => exact absurd (resolveAccesses_read mem) nonread
  | own l =>
    cases l with
    | lit v => cases mem
    | use p m =>
      cases m with
      | bare =>
        rcases List.mem_append.mp mem with h | h
        · exact absurd (resolveAccesses_read h) nonread
        · exact absurd (valueRead_read h) nonread
      | move =>
        rcases List.mem_append.mp mem with h | h
        · exact absurd (resolveAccesses_read h) nonread
        · exact ⟨p, rfl, List.mem_singleton.mp h⟩

omit [DecidableEq Ty] in
/-- An operand's consumption takes a value without marking an update target. -/
theorem operand_takes {x : Arg Ty} {sa : SAccess Ty} (mem : sa ∈ RowOperands.argAccesses kw c a x)
    (nonread : sa.kind ≠ .read) : sa.kind = .consume ∧ sa.updateTarget = false := by
  obtain ⟨_, _, rfl⟩ := operand_move mem nonread
  exact ⟨rfl, rfl⟩

/-- An operand's one access that is no read consumes a place of the binding it
takes. -/
theorem operand_strikes {x : Arg Ty} {sa : SAccess Ty} (mem : sa ∈ RowOperands.argAccesses kw c a x)
    (nonread : sa.kind ≠ .read) (own : ∀ p, x = .own (.use p .move) → ∃ y, ownRoot c p = some y) :
    ∃ y ∈ takes c x, Strikes sa y := by
  obtain ⟨p, rfl, rfl⟩ := operand_move mem nonread
  obtain ⟨y, hy⟩ := own p rfl
  obtain ⟨root, _, plain⟩ := RowOperands.ownRoot_some hy
  exact ⟨y, by simp [takes, hy], p, RowEditEvents.resolve_own (a := a) hy, root, plain⟩

omit [DecidableEq Ty] in
/-- An access strikes the binding its location is rooted at. -/
theorem Strikes.hit {sa : SAccess Ty} {y : String} (h : Strikes sa y) :
    (sa.locs.any fun l => l.root == .binding y) = true := by
  obtain ⟨q, locs, root, _⟩ := h
  rw [locs]
  simp [Loc.root, root]

/-- After an access that consumes a place of one of the bindings `xs`, no later
read is of that binding. -/
theorem readsKept_split {xs : List String} {A B : List (SAccess Ty)} (kept : readsKept xs (A ++ B) = true)
    {sa sb : SAccess Ty} {y : String} (first : sa ∈ A) (consumes : sa.kind = .consume)
    (hit : (sa.locs.any fun l => l.root == .binding y) = true)
    (listed : y ∈ xs) (later : sb ∈ B) (reads : sb.kind = .read) : bindingLoc y ∉ sb.locs := by
  induction A with
  | nil => cases first
  | cons s A ih =>
    rw [List.cons_append, readsKept, Bool.and_eq_true] at kept
    rcases List.mem_cons.mp first with rfl | first
    · have all := kept.1
      simp only [consumes, bne_self_eq_false, Bool.false_or] at all
      have one := List.all_eq_true.mp all y listed
      rw [hit, Bool.not_true, Bool.false_or] at one
      have here := List.all_eq_true.mp one sb (List.mem_append_right _ later)
      intro mem
      rw [reads] at here
      simp [mem] at here
    · exact ih kept.2 first

omit [DecidableEq Ty] in
/-- The resolution of a written place reads each binding a captured value of it
is of. -/
theorem symbol_read {p : RPlace Ty} {s : StepR Ty} (hs : s ∈ p.steps) (written : ∀ k, s ≠ .keys k) {i : Sym}
    (hi : i ∈ s.syms) {x : Sym × String} (found : c.body.syms.find? (·.1 == i) = some x) :
    ∃ sa ∈ directAccesses kw c a p, sa.kind = .read ∧ bindingLoc x.2 ∈ sa.locs := by
  have mem : s ∈ (writtenSteps c p).2 := by
    cases through : holderOf c p with
    | none =>
      rw [written_none through]
      exact hs
    | some r =>
      obtain ⟨_, _, rest, steps⟩ := RowOperands.holder_some through
      simp only [writtenSteps, through, steps]
      rw [steps] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · simp [StepR.syms] at hi
      · exact hs
  have read : ∀ j, j = i →
      (⟨.read, [bindingLoc x.2], false, none, none⟩ : SAccess Ty) ∈ symRead c.body j := by
    rintro j rfl
    unfold symRead
    rw [found]
    exact List.mem_singleton_self _
  unfold directAccesses resolveWith
  generalize writtenSteps c p = w at mem ⊢
  obtain ⟨d, below⟩ := w
  obtain ⟨n, lt, at_⟩ := List.mem_iff_getElem.mp mem
  have here : below[n]? = some s := by rw [List.getElem?_eq_getElem lt, at_]
  have key : ∀ j, j = i → s = .key j → ∃ sa ∈ keyAccesses kw c.body a j, sa.kind = .read ∧
      bindingLoc x.2 ∈ sa.locs := by
    rintro j rfl _
    refine ⟨⟨.read, [bindingLoc x.2], false, none, some (.key ⟨some x.2, j, none⟩)⟩, ?_, rfl, List.mem_singleton_self _⟩
    simp [keyAccesses, Body.keyVar?, found]
  cases s <;> simp only [StepR.syms, List.mem_cons, List.not_mem_nil, or_false] at hi
  case keys k => exact absurd rfl (written k)
  case key j =>
    obtain ⟨sa, h, facts⟩ := key j hi.symm rfl
    refine ⟨sa, List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, List.mem_range.mpr lt, ?_⟩), facts⟩
    dsimp only at here ⊢
    rw [here]
    exact h
  case index t j =>
    refine ⟨⟨.read, [bindingLoc x.2], false, none, none⟩, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨n, List.mem_range.mpr lt, ?_⟩), rfl, List.mem_singleton_self (bindingLoc x.2)⟩
    dsimp only at here ⊢
    rw [here]
    exact List.mem_append_left _ (read j hi.symm)
  case segment t j =>
    refine ⟨⟨.read, [bindingLoc x.2], false, none, none⟩, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨n, List.mem_range.mpr lt, ?_⟩), rfl, List.mem_singleton_self (bindingLoc x.2)⟩
    dsimp only at here ⊢
    rw [here]
    exact List.mem_append_left _ (read j hi.symm)
  case page t j =>
    refine ⟨⟨.read, [bindingLoc x.2], false, none, none⟩, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨n, List.mem_range.mpr lt, ?_⟩), rfl, List.mem_singleton_self (bindingLoc x.2)⟩
    dsimp only at here ⊢
    rw [here]
    exact List.mem_append_left _ (List.mem_append_left _ (read j hi.symm))
  case range t lo high =>
    refine ⟨⟨.read, [bindingLoc x.2], false, none, none⟩, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨n, List.mem_range.mpr lt, ?_⟩), rfl, List.mem_singleton_self (bindingLoc x.2)⟩
    dsimp only at here ⊢
    rw [here]
    refine List.mem_append_left _ (List.mem_append.mpr ?_)
    rcases hi with h | h
    · exact .inl (read lo h.symm)
    · exact .inr (read high h.symm)

end Static

/-! ## The locations a place's reads name -/

section Locations
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty} {sa : SAccess Ty}

/-- `x` is the binding a captured value of the place `p` is of. -/
def Captured (c : Ctx Ty) (p : RPlace Ty) (x : String) : Prop :=
  ∃ s ∈ p.steps, ∃ i ∈ s.syms, ∃ y, c.body.syms.find? (·.1 == i) = some y ∧ y.2 = x

omit [DecidableEq Ty] in
/-- A read of a resolution is of a whole binding, or of a word of the storage
the place before one of its slot steps is, or of a key's byte. A whole
binding read for a key names that key and no byte. -/
theorem resolve_subjects (mem : sa ∈ directAccesses kw c st p) :
    (∃ x, sa.locs = [bindingLoc x] ∧ sa.place = none ∧
        (sa.subject = none ∨ ∃ i, sa.subject = some (.key ⟨some x, i, none⟩)) ∧
        (holderOf c p = some x ∨ Captured c p x ∨ p.root = .state x)) ∨
      (∃ m w e, sa = wordRead (resolve st (p.take m)) (p.take m) w ∧ p.steps[m]? = some e ∧ e.isSlot = true ∧
        holderOf c ((p.take m).extend [.measure w]) = holderOf c p) ∨ KeyByte sa ∧ sa.place = none := by
  unfold directAccesses resolveWith at mem
  rcases written : writtenSteps c p with ⟨d, below⟩
  have cut : d = (writtenSteps c p).1 := by rw [written]
  simp only [written] at mem
  rcases List.mem_append.mp mem with head | later
  · left
    split at head
    · rename_i r through
      exact ⟨r, by rw [List.mem_singleton.mp head], by rw [List.mem_singleton.mp head],
        .inl (by rw [List.mem_singleton.mp head]), .inl through⟩
    · rename_i x _ root
      exact ⟨x, by rw [List.mem_singleton.mp head], by rw [List.mem_singleton.mp head],
        .inl (by rw [List.mem_singleton.mp head]), .inr (.inr root)⟩
    · cases head
  · obtain ⟨n, _, inside⟩ := List.mem_flatMap.mp later
    cases hs : below[n]? with
    | none => simp [hs] at inside
    | some e =>
      have ms : e ∈ p.steps := written_sub (c := c) (by rw [written]; exact List.mem_of_getElem? hs)
      have sym : ∀ i ∈ e.syms, sa ∈ symRead (Ty := Ty) c.body i →
          ∃ x, sa.locs = [bindingLoc x] ∧ sa.place = none ∧
            (sa.subject = none ∨ ∃ i, sa.subject = some (.key ⟨some x, i, none⟩)) ∧
            (holderOf c p = some x ∨ Captured c p x ∨ p.root = .state x) := by
        intro i hi h
        unfold symRead at h
        split at h
        · rename_i y x found
          exact ⟨x, by rw [List.mem_singleton.mp h], by rw [List.mem_singleton.mp h],
            .inl (by rw [List.mem_singleton.mp h]), .inr (.inl ⟨e, ms, i, hi, _, found, rfl⟩)⟩
        · cases h
      have word : e.isSlot = true → ∀ w, sa = wordRead (resolve st (p.take (d + n))) (p.take (d + n)) w →
          ∃ m w e, sa = wordRead (resolve st (p.take m)) (p.take m) w ∧ p.steps[m]? = some e ∧ e.isSlot = true ∧
            holderOf c ((p.take m).extend [.measure w]) = holderOf c p := fun slot w eq =>
        ⟨d + n, w, e, eq, by rw [cut, written_at, written]; exact hs, slot, cut_holder cut n w⟩
      have words : e.isSlot = true → ∀ (q : Prop) [Decidable q] (u v : Nat),
          sa ∈ (if q then [wordRead (resolve st (p.take (d + n))) (p.take (d + n)) u,
            wordRead (resolve st (p.take (d + n))) (p.take (d + n)) v] else []) →
          ∃ m w e, sa = wordRead (resolve st (p.take m)) (p.take m) w ∧ p.steps[m]? = some e ∧ e.isSlot = true ∧
            holderOf c ((p.take m).extend [.measure w]) = holderOf c p := by
        intro slot q _ u v h
        split at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> exact word slot _ h
        · cases h
      cases e with
      | index t i =>
        simp only [hs, List.mem_append] at inside
        rcases inside with h | h
        · exact .inl (sym i (by simp [StepR.syms]) h)
        · exact .inr (.inl (words rfl _ _ _ h))
      | range t lo hi =>
        simp only [hs, List.mem_append] at inside
        rcases inside with (h | h) | h
        · exact .inl (sym lo (by simp [StepR.syms]) h)
        · exact .inl (sym hi (by simp [StepR.syms]) h)
        · exact .inr (.inl (words rfl _ _ _ h))
      | page t i =>
        simp only [hs, List.mem_append, List.mem_singleton] at inside
        rcases inside with (h | h) | h
        · exact .inl (sym i (by simp [StepR.syms]) h)
        · exact .inr (.inl (word rfl _ h))
        · exact .inr (.inl (words rfl _ _ _ h))
      | segment t i =>
        simp only [hs, List.mem_append] at inside
        rcases inside with h | h
        · exact .inl (sym i (by simp [StepR.syms]) h)
        · split at h
          · exact .inr (.inl (word rfl _ (List.mem_singleton.mp h)))
          · cases h
      | segAll t =>
        simp only [hs] at inside
        split at inside
        · exact .inr (.inl (word rfl _ (List.mem_singleton.mp inside)))
        · cases inside
      | key i =>
        simp only [hs, keyAccesses, Body.keyVar?, List.nil_append] at inside
        cases found : c.body.syms.find? (·.1 == i) with
        | none => simp [found] at inside
        | some y =>
          simp only [found, Option.map_some, List.mem_cons] at inside
          rcases inside with h | h
          · exact .inl ⟨y.2, by rw [h], by rw [h], .inr ⟨i, by rw [h]⟩, .inr (.inl ⟨_, ms, i, by simp [StepR.syms], y, found, rfl⟩)⟩
          · obtain ⟨m, _, eq⟩ := List.mem_map.mp h
            exact .inr (.inr ⟨⟨_, _, m, by rw [← eq]⟩, by rw [← eq]⟩)
      | part t w =>
        simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with h | h | h <;> exact .inr (.inl (word rfl _ h))
      | _ => simp [hs] at inside

omit [DecidableEq Ty] in
theorem resolve_kinds (mem : sa ∈ directAccesses kw c st p) :
    (∃ x, sa.locs = [bindingLoc x] ∧ sa.place = none ∧
        (holderOf c p = some x ∨ Captured c p x ∨ p.root = .state x)) ∨
      (∃ m w e, sa = wordRead (resolve st (p.take m)) (p.take m) w ∧ p.steps[m]? = some e ∧ e.isSlot = true ∧
        holderOf c ((p.take m).extend [.measure w]) = holderOf c p) ∨ KeyByte sa ∧ sa.place = none := by
  rcases resolve_subjects mem with ⟨x, locs, place, _, why⟩ | rest
  · exact .inl ⟨x, locs, place, why⟩
  · exact .inr rest

omit [DecidableEq Ty] in
/-- A read but of a key's byte is one of the first two. -/
theorem resolve_reads (mem : sa ∈ directAccesses kw c st p) (byte : ¬ KeyByte sa) :
    (∃ x, sa.locs = [bindingLoc x] ∧ sa.place = none ∧
        (holderOf c p = some x ∨ Captured c p x ∨ p.root = .state x)) ∨
      ∃ m w e, sa = wordRead (resolve st (p.take m)) (p.take m) w ∧ p.steps[m]? = some e ∧ e.isSlot = true ∧
        holderOf c ((p.take m).extend [.measure w]) = holderOf c p :=
  (resolve_kinds mem).imp_right fun h => h.resolve_right fun key => byte key.1

omit [DecidableEq Ty] in
/-- Such a read is of a whole binding, or at the locations of a place with the
root and the reference variable of the one resolved. -/
theorem resolve_locs (mem : sa ∈ directAccesses kw c st p) (byte : ¬ KeyByte sa) :
    (∃ x, sa.locs = [bindingLoc x] ∧ (holderOf c p = some x ∨ Captured c p x ∨ p.root = .state x)) ∨
      (∃ e ∈ p.steps, e.isSlot = true) ∧
        ∃ q : RPlace Ty, q.root = p.root ∧ holderOf c q = holderOf c p ∧ sa.locs = resolve st q := by
  rcases resolve_reads mem byte with ⟨x, locs, _, why⟩ | ⟨m, w, e, eq, at_, slot, through⟩
  · exact .inl ⟨x, locs, why⟩
  · refine .inr ⟨⟨e, List.mem_of_getElem? at_, slot⟩, (p.take m).extend [.measure w], rfl, through, ?_⟩
    rw [eq]
    exact StateLanding.resolve_extend_step st _ (by simp)

/-- What is asked of a location an access is matched with: a binding it is
rooted at is not one of `gone`, and a statement's state is named by an atomic
statement's binding. -/
def Placed (c : Ctx Ty) (gone : List String) (l : Loc Ty) : Prop :=
  (∀ x, l.known.root = .binding x → c.body.isOwn x = true → x ∉ gone) ∧
    ∀ y, l.known.root = .state y → y ∈ c.body.atomicBinders

/-- The locations of a place that is ready in the state after some operands: a
binding that owns its value and roots one is live there, and only a reference
leads to a statement's state. -/
theorem Operands.stands {a b : AState Ty} {gone : List String} (O : Operands c a b gone)
    (good : Joins.Good (RowBinding.StateRoot c.body) a) (ready : FirstEvent.Ready c b p) (noState : ∀ z, p.root ≠ .state z)
    (plain : holderOf c p = none → .deref ∉ p.steps) {q : RPlace Ty} (root : q.root = p.root)
    (through : holderOf c q = holderOf c p) {l : Loc Ty} (hl : l ∈ resolve a q) :
    (∀ x, l.known.root = .binding x → c.body.isOwn x = true → x ∈ b.live) ∧
      ∀ y, l.known.root = .state y → y ∈ c.body.atomicBinders ∧ ∃ r, holderOf c p = some r := by
  have known : l.root = l.known.root := RowKept.root_known l
  have state := good.resolve_root (p := q) (fun z eq => (noState z (root ▸ eq)).elim) hl
  rw [← O.res q] at hl
  rcases RowShape.resolve_cases O.inv.declared O.inv.targets (fun r hr => ready.1 r (through.symm.trans hr)) hl with
    ⟨⟨r, holder⟩, live⟩ | ⟨none_, rfl⟩
  · exact ⟨fun x hx _ => live x (known.trans hx), fun y hy => ⟨state y (known.trans hy), r, through.symm.trans holder⟩⟩
  · refine ⟨fun x hx own => ?_, fun y hy => (noState y (root.symm.trans hy)).elim⟩
    have hx : p.root = .binding x := root.symm.trans hx
    have plain := plain (through.symm.trans none_)
    exact ready.2 x (by simp [ownRoot, hx, own, plain])

/-- So none is rooted at a binding dead there. -/
theorem Operands.placed {a b : AState Ty} {gone left : List String} (O : Operands c a b gone)
    (good : Joins.Good (RowBinding.StateRoot c.body) a) (dead : ∀ y ∈ left, y ∉ b.live)
    (ready : FirstEvent.Ready c b p) (noState : ∀ z, p.root ≠ .state z)
    (plain : holderOf c p = none → .deref ∉ p.steps) {q : RPlace Ty} (root : q.root = p.root)
    (through : holderOf c q = holderOf c p) {l : Loc Ty} (hl : l ∈ resolve a q) : Placed c left l := by
  obtain ⟨live, state⟩ := O.stands good ready noState plain root through hl
  exact ⟨fun x hx own mem => dead x mem (live x hx own), fun y hy => (state y hy).1⟩

/-- The locations of the reads that resolve such a place. -/
theorem Operands.reads_placed {a b : AState Ty} {gone left : List String} (O : Operands c a b gone)
    (good : Joins.Good (RowBinding.StateRoot c.body) a) (dead : ∀ y ∈ left, y ∉ b.live)
    (ready : FirstEvent.Ready c b p) (noState : ∀ z, p.root ≠ .state z) (direct : DirectSlots c p)
    (captured : ∀ x, Captured c p x → x ∉ left) (mem : sa ∈ directAccesses kw c a p) (byte : ¬ KeyByte sa)
    {l : Loc Ty} (hl : l ∈ sa.locs) : Placed c left l := by
  rcases resolve_locs mem byte with ⟨x, locs, why⟩ | ⟨slot, q, root, through, locs⟩
  · rw [locs] at hl
    rw [List.mem_singleton.mp hl]
    refine ⟨fun y hy own gone => ?_, fun y hy => by cases hy⟩
    obtain rfl : x = y := SRoot.binding.inj hy
    rcases why with holder | cap | state
    · obtain ⟨ref, _⟩ := RowOperands.holder_some holder
      unfold Body.isOwn at own
      unfold Body.isRef at ref
      cases hd : c.body.decl? x with
      | none => simp [hd] at own
      | some d =>
        obtain ⟨t, m⟩ := d
        cases m <;> simp [hd] at own ref
    · exact captured x cap gone
    · exact noState x state
  · rw [locs] at hl
    exact O.placed good dead ready noState (direct slot) root through hl

end Locations

/-! ## The store since a boundary -/

section Store
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty}

/-- A root that is none of the running activation's bindings `gone`. -/
def Off (d : RowPart C P Ty) (gone : List String) (R : Root) : Prop := ∀ y ∈ gone, R ≠ .binding d.f.act y

/-- Where each access since a cut that is no read strikes one of the bindings
`gone`, every other root is as the cut had it. -/
theorem roots_since {gone : List String} {N : Nat} {row₁ : Row P} {s₁ : Store} {acc₁ : List RowEvent}
    (path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁)
    (strikes : ∀ i sa, (RowEvent.accesses acc₁).length ≤ i → i < N →
      (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some sa → sa.kind ≠ .read → ∃ y ∈ gone, Strikes sa y)
    {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) :
    (RowEvent.accesses acc₁).length ≤ (RowEvent.accesses acc).length → (RowEvent.accesses acc).length ≤ N →
      ∀ R, Off d gone R → s.root? R = s₁.root? R := by
  induction path with
  | entry =>
    intro le _ R _
    rw [(RowPrefix.same_cut d.f.point .entry path₁ (Nat.le_zero.mp le).symm).1]
  | @step row s acc a added next t path move ih =>
    intro le small R off
    by_cases here : (RowEvent.accesses (acc ++ added)).length = (RowEvent.accesses acc₁).length
    · rw [(RowPrefix.same_cut d.f.point (.step path move) path₁ here).1]
    rw [AttemptsRealized.count_step acc move] at le small here
    refine (RowOperands.advance_root move R fun nonread eq => ?_).trans (ih (by omega) (by omega) R off)
    obtain ⟨sa, _, index, matched, _, kind, _⟩ := CutRow.access_at d path move
    obtain ⟨y, mem, q, locs, root, plain⟩ := strikes _ sa (by omega) (by omega) index (kind ▸ nonread)
    exact off y mem (eq.symm.trans (RowShape.path_root matched locs root plain))

/-- A root that holds something at the cut exists. -/
theorem roots_exist (d : RowPart C P Ty) : RootsExist d.store :=
  d.path.keeps (Q := RootsExist) d.reached.2.2.1.placed.2.1 fun move => RowFormedStep.advance_roots move

/-- An atomic statement's binding is a reference variable. -/
theorem binder_isRef {tc : TypeCells Ty} {prog : OwnProgram Ty} (calls : callsTyped tc prog = true) {fn : Nat}
    {b : Body Ty} (body : prog[fn]? = some b) {x : String} (atomic : x ∈ b.atomicBinders) : b.isRef x = true := by
  obtain ⟨_, found⟩ := Guards.binder_ref calls body atomic
  simp [Body.isRef, found]

/-- The same of a row's body. -/
theorem binder_ref (d : RowPart C P Ty) {x : String} (atomic : x ∈ d.b.atomicBinders) : d.b.isRef x = true :=
  binder_isRef d.reached.1.2.2.2.1 d.body atomic

/-- The declared types of the stack's roots are the same in two stores that
agree but at bindings of the running activation that are no reference
variables. -/
theorem types_since {gone : List String} {s u : Store} (plain : ∀ y ∈ gone, d.b.isRef y = false)
    (same : ∀ R, Off d gone R → u.root? R = s.root? R) :
    d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames s := by
  have unique := framesDistinct C P Ty d.R d.m d.strand d.st d.f d.reached d.running
  funext r
  cases r <;> try rfl
  case state o =>
    unfold SeqRun.rootTy stackRootTy
    apply RowOperands.findSome_congr
    intro g hg
    cases hb : (d.R.nodeOf g.point).bind (fun (fn, _) => d.R.prog[fn]?) with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      have eq : b.atomicBinders.find? (fun x => u.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) =
          b.atomicBinders.find? (fun x => s.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) := by
        apply RowOperands.find_congr
        intro x atomic
        rw [same (.binding g.act x)]
        intro y mem eq
        obtain ⟨act, name⟩ := Root.binding.inj eq
        have frame := unique g hg act
        subst g
        have body : b = d.b := by simpa [d.point, d.body] using hb.symm
        subst b
        have ref := binder_ref d atomic
        rw [name, plain y mem] at ref
        cases ref
      rw [eq]

omit [Code C P] [DecidableEq Ty] in
theorem placeAt_congr {tc : TypeCells Ty} {s u : Store} {rt rt' : Root → Option Ty} {v : Ty} {q : Place}
    (root : u.root? q.root = s.root? q.root) (types : rt' q.root = rt q.root)
    (h : RowFormedStep.PlaceAt tc s rt v q) : RowFormedStep.PlaceAt tc u rt' v q := by
  rcases h with ty | ⟨eq, word⟩
  · exact .inl ((RowOperands.addressTy_congr root types).trans ty)
  · refine .inr ⟨eq, (wordPos_congr fun z hz => ?_).trans word⟩
    exact RowOperands.addressTy_congr (by rw [hz]; exact root) (by rw [hz]; exact types)

/-- What the store `u` still holds of what the store `s` held: each reference
variable of the activation its reference, and at a root that is none of the
bindings `gone`, whatever was sound but at the places `K`, and each place that
is at or under none of those the type it had. What was sound but at other places
`H` still is but at both. -/
structure Carries (d : RowPart C P Ty) (s u : Store) (gone : List String) (K : List Place) : Prop where
  refs : ∀ x, d.b.isRef x = true → u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x)
  sounds : ∀ (H : List Place) q, Off d gone q.root → Sound d.R.tc s (d.R.rootTy d.st.frames s) H q →
    Sound d.R.tc u (d.R.rootTy d.st.frames u) (K ++ H) q
  place : ∀ q v, Off d gone q.root → (∀ g ∈ K, g.covers q = false) →
    RowFormedStep.PlaceAt d.R.tc s (d.R.rootTy d.st.frames s) v q →
      RowFormedStep.PlaceAt d.R.tc u (d.R.rootTy d.st.frames u) v q

/-- A store that agrees with another but at bindings of the activation that
are no reference variables holds all that one held elsewhere. -/
theorem Carries.of_roots {gone : List String} {s u : Store} (plain : ∀ y ∈ gone, d.b.isRef y = false)
    (acts : u.acts = s.acts) (same : ∀ R, Off d gone R → u.root? R = s.root? R) : Carries d s u gone [] := by
  have types := types_since plain same
  refine ⟨fun x ref => same _ fun y mem eq => ?_, fun H q off good => ?_, fun q v off _ at_ =>
    placeAt_congr (same _ off) (by rw [types]) at_⟩
  · rw [(Root.binding.inj eq).2, plain y mem] at ref
    cases ref
  · refine Sound.congr ?_ (same _ off) (by rw [types]) good
    cases q.root <;> simp only [Store.rootExists, acts]

theorem Carries.sound {gone : List String} {K : List Place} {s u : Store} (C : Carries d s u gone K) (q : Place)
    (off : Off d gone q.root) (good : Sound d.R.tc s (d.R.rootTy d.st.frames s) [] q) :
    Sound d.R.tc u (d.R.rootTy d.st.frames u) K q := by
  have h := C.sounds [] q off good
  rwa [List.append_nil] at h

/-- What is on the way to a place at or under none of the places `K` still
is, where it was but at the places `H`. -/
theorem Carries.on_way_at {gone : List String} {K H : List Place} {s u : Store} (C : Carries d s u gone K) {W q : Place}
    (off : Off d gone W.root) (beside : ∀ g ∈ K, g.covers W = false) (above : q.covers W = true)
    (way : OnWay d.R.tc s (d.R.rootTy d.st.frames s) H W q) :
    OnWay d.R.tc u (d.R.rootTy d.st.frames u) (K ++ H) W q := by
  rcases way with good | ⟨Z, v, at_, good, over, ne, under⟩
  · exact .inl (C.sounds H q ((ov_covers_iff.mp above).1 ▸ off) good)
  · have offZ : Off d gone Z.root := (ov_covers_iff.mp under).1 ▸ off
    refine .inr ⟨Z, v, C.place Z v offZ (fun g hg => ?_) at_, C.sounds H Z offZ good, over, ne, under⟩
    refine Bool.eq_false_iff.mpr fun cover => ?_
    have bad := ov_covers_trans cover under
    rw [beside g hg] at bad
    cases bad

/-- The same where nothing was excepted. -/
theorem Carries.on_way {gone : List String} {K : List Place} {s u : Store} (C : Carries d s u gone K) {W q : Place}
    (off : Off d gone W.root) (beside : ∀ g ∈ K, g.covers W = false) (above : q.covers W = true)
    (way : OnWay d.R.tc s (d.R.rootTy d.st.frames s) [] W q) :
    OnWay d.R.tc u (d.R.rootTy d.st.frames u) K W q := by
  have h := C.on_way_at off beside above way
  rwa [List.append_nil] at h

/-! ## What a valid reference selects on the way to an access -/

variable {row₁ : Row P} {s₁ : Store} {acc₁ : List RowEvent} {pre : List (Ev Ty)}

/-- The object an atomic statement's binding names at a boundary is the one it
named when the row started. -/
theorem binder_before (S : CutRow.Standing d pre) {y : String} (binder : y ∈ d.b.atomicBinders) {q : Place}
    {ks : List Place} (bound : d.store.root? (.binding d.f.act y) = some (.ref q ks)) :
    d.m.store.root? (.binding d.f.act y) = some (.ref q ks) := by
  refine WriteSource.binder_start S.row.toRowRun binder (fun _ p guard mem => ?_) S.row.finalBoundary ?_
  · have goes := S.goes _ mem
    simp [Ev.endsStep] at goes
  · exact bound

omit [DecidableEq Ty] in
/-- A write or a consumption of storage is at a place one of its locations could
be written at. -/
theorem match_stored {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId} {dests : List Place}
    {acc : Access} {sa : SAccess Ty} (matched : accessMatches tc val entry now act dests acc sa = true)
    (plain : sa.isWord = false) (nonread : acc.kind ≠ .read) :
    ∃ l ∈ sa.locs, l.stored tc val (formationStore entry now act l.known.root) act acc.place = true := by
  have found := matched_storage matched plain
  simp only [Bool.and_eq_true, List.any_eq_true] at found
  obtain ⟨l, hl, _, _, stored⟩ := found
  exact ⟨l, hl, (Bool.or_eq_true_iff.mp stored).resolve_left (by simpa using nonread)⟩

/-- An access of storage is at a place one of its locations could be written at, or it
reads the length of selected entries. A read of a map's key says neither. -/
theorem access_stored {c : Ctx Ty} {val : Valuation} {entry now : Store} {rt : Root → Option Ty} {act : ActId}
    {dests : List Place} {prior : List RowEvent} {acc : Access} {sa : SAccess Ty}
    (matched : accessMatches c.tc val entry now act dests acc sa = true)
    (held : accessHeld c val entry now rt act prior acc sa = true) (plain : sa.isWord = false)
    (named : acc.kind ≠ .read ∨ (∃ p, sa.place = some p) ∨ ∃ x, sa.locs = [bindingLoc x]) :
    RowEdit.lengthPlace c.tc now rt acc.place = true ∨
      ∃ l ∈ sa.locs, l.stored c.tc val (formationStore entry now act l.known.root) act acc.place = true := by
  by_cases read : acc.kind = .read
  · rcases named with nonread | ⟨p, hp⟩ | ⟨x, locs⟩
    · exact absurd read nonread
    · simp only [accessHeld, hp] at held
      split at held
      · have source := (Bool.and_eq_true_iff.mp held).2
        simp only [read, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, List.any_eq_true] at source
        exact source
      · cases held
    · refine .inr ⟨bindingLoc x, by rw [locs]; exact List.mem_singleton_self _, ?_⟩
      rw [at_binding matched locs]
      simp [Loc.stored, bindingLoc, Loc.known, concretize, rootSel, Sel.places, takesLength, Place.binding,
        formationStore, ov_covers_refl]
  · exact .inr (match_stored matched plain read)

/-- At a boundary, each place a valid reference selects above a place an access
names is on the way there: the location the access matches is under the row, so
what the reference does not hold whole is at or under a reached entry target.
The statement's bindings are read in the store `u` before the access. -/
theorem holder_way (S : CutRow.Standing d pre) (B : d.Boundary pre) {u : Store}
    (binders : ∀ x, d.b.isRef x = true → u.root? (.binding d.f.act x) = d.store.root? (.binding d.f.act x))
    {gone : List String} {l : Loc Ty} (placed : Placed d.context gone l) {write : Bool}
    (under : underRow d.R.tc (d.R.pr d.fn d.j) d.b.row write l = true) {W : Place}
    (stores : l.stored d.R.tc (d.R.val d.m d.f) (formationStore d.m.store u d.f.act l.known.root) d.f.act W = true)
    {g : Holder Ty} (mem : g ∈ (d.after pre).holders) (valid : g.invalid = none) {held : Held} {ts : List Place}
    (stored : d.store.root? (.binding d.f.act g.name) = some held) (targets : held.targets = some ts) {q : Place}
    (hq : q ∈ ts) (above : q.covers W = true) :
    OnWay d.R.tc d.store (d.R.rootTy d.st.frames d.store) [] W q := by
  obtain ⟨there, v, at_, fit | ⟨out, free, off, fit⟩⟩ := S.holder_fit B mem valid stored targets hq
  · exact .inl (good_of_placed at_ there fit)
  obtain ⟨r, hr, cover⟩ := storedStart (RowOwners.plain_of_under under) stores
  have qr : q.root = r.root := (ov_covers_iff.mp above).1.symm.trans (ov_covers_iff.mp cover).1
  cases kroot : l.known.root with
  | binding y =>
    rw [kroot] at hr
    obtain rfl : r = Place.binding d.f.act y := ov_mem_one.mp hr
    have qr : q.root = .binding d.f.act y := qr
    simp [outsideAct, qr] at out
  | constant c =>
    rw [kroot] at hr
    obtain rfl : r = ⟨.constant c, []⟩ := ov_mem_one.mp hr
    exact absurd qr (free c)
  | refParam n =>
    have inRow : d.b.inRow n = true := RowShape.inRow_of (c := d.context) under kroot
    rw [kroot, RowOperands.rootSel_formationStore] at hr
    cases hx : rootSel d.m.store d.f.act (.refParam n) with
    | none =>
      rw [hx] at hr
      exact absurd hr ov_mem_none
    | some x0 =>
      rw [hx] at hr
      have hole : r ∈ rowHoles d.m.store d.b d.f.act [] :=
        EntryOccupancy.target_hole S.row.toInput inRow (EntryOccupancy.rootSel_targets hx r hr)
      have no : r.covers q = false := off r (List.mem_append_left _ hole)
      have over : q.covers r = true := by
        rcases comparable above cover with h | h
        · exact h
        · rw [no] at h
          cases h
      obtain ⟨t, fit, ty⟩ := S.entry_at hole
      have placedR := RowShape.placeAt_of_typed (fun c hc => free c (qr.trans hc)) ty
      obtain ⟨w, get, _⟩ := holdsFit_get fit rfl
      refine .inr ⟨r, t, placedR, good_of_placed placedR (RowFormedStep.value_exists (roots_exist d) get) fit, over,
        fun eq => ?_, cover⟩
      rw [eq, ov_covers_refl] at no
      cases no
  | state y =>
    rw [kroot] at hr
    simp only [formationStore, rootSel] at hr
    split at hr
    · rename_i o ks bound
      obtain rfl : r = ⟨.state o, []⟩ := ov_mem_one.mp hr
      have qr : q.root = .state o := qr
      have binder := placed.2 y kroot
      have start : d.m.store.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ ks) :=
        binder_before S binder ((binders y (binder_ref d binder)).symm.trans bound)
      by_cases opened : (⟨.state o, []⟩ : Place) ∈ d.b.openState d.j d.m.store d.f.act
      · have no := off _ (List.mem_append_right _ opened)
        rw [ov_covers_iff.mpr ⟨qr, List.nil_prefix⟩] at no
        cases no
      · have apart : ∀ z ∈ rowEntryTargets d.m.store d.b d.f.act d.j, z.root ≠ q.root := by
          intro z hz eq
          rw [qr] at eq
          rcases List.mem_append.mp hz with hz | hz
          · obtain ⟨name, t, w, param, _, saved, target⟩ := EntryOccupancy.entry_parts S.row.toInput hz
            have no := S.row.apart name t .ref w z o param saved (.inl ⟨rfl, .inl target⟩) eq
            unfold Body.stateApart at no
            have no := List.all_eq_true.mp no y binder
            have start : S.row.m.store.root? (.binding S.row.f.act y) = some (.ref ⟨.state o, []⟩ ks) := start
            simp [start] at no
          · obtain ⟨_, o', rfl, _⟩ := S.open_at hz
            obtain rfl : o' = o := Root.state.inj eq
            exact opened hz
        refine .inl (good_of_placed at_ there ?_)
        unfold holdsFitExcept at fit ⊢
        rw [RowShape.exempt_none apart] at fit
        exact fit
    · exact absurd hr ov_mem_none

/-- At a boundary, each place a valid reference selects above any place `W` is
on the way there, but at reached entry targets none of which is above `W`. No
access is asked for, so the row's changes below those targets are excepted. -/
theorem holder_way_any (S : CutRow.Standing d pre) (B : d.Boundary pre) {g : Holder Ty}
    (mem : g ∈ (d.after pre).holders) (valid : g.invalid = none) {held : Held} {ts : List Place}
    (stored : d.store.root? (.binding d.f.act g.name) = some held) (targets : held.targets = some ts) (W : Place) :
    ∃ H : List Place, (∀ g ∈ H, g.covers W = false) ∧ ∀ q ∈ ts, q.covers W = true →
      OnWay d.R.tc d.store (d.R.rootTy d.st.frames d.store) H W q := by
  by_cases hole : ∃ r ∈ rowEntryTargets d.m.store d.b d.f.act d.j, r.covers W = true
  · obtain ⟨r, hr, under⟩ := hole
    refine ⟨[], fun _ h => (by cases h), fun q hq above => ?_⟩
    obtain ⟨there, v, at_, fit | ⟨_, free, off, _⟩⟩ := S.holder_fit B mem valid stored targets hq
    · exact .inl (good_of_placed at_ there fit)
    have no : r.covers q = false := off r hr
    have over : q.covers r = true := (comparable above under).resolve_right fun h => by rw [no] at h; cases h
    have ne : q ≠ r := fun eq => by
      rw [eq, ov_covers_refl] at no
      cases no
    obtain ⟨t, placed, fit⟩ : ∃ t, RowFormedStep.PlaceAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) t r ∧
        holdsFitExcept d.R.tc d.store t r [] = true := by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, fit, ty⟩ := S.entry_at hr
        exact ⟨t, RowShape.placeAt_of_typed (fun c hc => free c ((ov_covers_iff.mp over).1.symm.trans hc)) ty, fit⟩
      · obtain ⟨t, o, rfl, ty, fit⟩ := S.open_at hr
        have ty : d.R.rootTy d.st.frames d.store (.state o) = some t := ty
        exact ⟨t, .inl (by simpa [RowEdit.addressTy, RowEdit.route] using ty), fit⟩
    obtain ⟨w, get, _⟩ := holdsFit_get fit rfl
    exact .inr ⟨r, t, placed, good_of_placed placed (RowFormedStep.value_exists (roots_exist d) get) fit, over, ne,
      under⟩
  · refine ⟨rowEntryTargets d.m.store d.b d.f.act d.j,
      fun g hg => Bool.eq_false_iff.mpr fun cover => hole ⟨g, hg, cover⟩, fun q hq _ => .inl ?_⟩
    obtain ⟨there, v, at_, fit | ⟨_, _, _, fit⟩⟩ := S.holder_fit B mem valid stored targets hq
    · exact (good_of_placed at_ there fit).mono fun _ h => by cases h
    · exact good_of_placed at_ there fit

/-! ## What the reads of a place use, inside an event -/

/-- Where the newest record of a reference variable is of the reference it
holds, a resolution finds it selecting what the store holds for it. -/
theorem chosen_held {u : Store} {act : ActId} {refs : List (String × Option Sel)} {x : String} {held : Held} {z z0 : Sel}
    (newest : refs.lookup x = none ∨ refs.lookup x = some (some z0)) (now : u.root? (.binding act x) = some held)
    (sel : held.sel? = some z0) (hz : heldSel u act refs x = some z) : z = z0 := by
  unfold heldSel at hz
  rcases newest with none_ | some_
  · rw [none_] at hz
    simp only [now, Option.bind_some, sel, Option.some.injEq] at hz
    exact hz.symm
  · rw [some_] at hz
    exact (Option.some.inj hz).symm

/-- What a resolution finds a reference variable selecting is what the store
holds for it. -/
theorem held_chosen (d : RowPart C P Ty) {x : String} {held : Held} {z z0 : Sel}
    (now : d.store.root? (.binding d.f.act x) = some held) (sel : held.sel? = some z0)
    (hz : heldSel d.store d.f.act (boundSoFar d.f.act d.events) x = some z) : z = z0 :=
  chosen_held (RowBinding.prefix_newest d.path
    (CutRow.claims_owned (d := d)) d.f.act x (now.trans (congrArg some (RowOperands.held_of sel)))) now sel hz

/-- An own-mode binding of the body types its root in the running
activation. -/
theorem type_of_decl (d : RowPart C P Ty) (u : Store) {x : String} {t : Ty} (decl : d.b.decl? x = some (t, .own)) :
    d.R.rootTy d.st.frames u (.binding d.f.act x) = some t := by
  obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
  rw [stack]
  simp [SeqRun.rootTy, stackRootTy, d.point, d.body, decl]

omit [DecidableEq Ty] in
/-- A location whose root reaches a place at or above one of a binding of the
activation is rooted at that binding: no parameter was passed a place of it. -/
theorem known_binding {entry u : Store} {act : ActId} (outside : passedRefsOutside entry act = true) {l : Loc Ty} {W : Place}
    (reaches : ∃ r ∈ ovReach (rootSel (formationStore entry u act l.known.root) act l.known.root), r.covers W = true)
    {y : String} (root : W.root = .binding act y) : l.known.root = .binding y := by
  obtain ⟨r, hr, cover⟩ := reaches
  have rootR : r.root = .binding act y := (ov_covers_iff.mp cover).1.symm.trans root
  cases kroot : l.known.root with
  | binding x =>
    rw [kroot] at hr
    obtain rfl : r = Place.binding act x := ov_reach_one.mp hr
    rw [(Root.binding.inj rootR).2]
  | constant c =>
    rw [kroot] at hr
    obtain rfl : r = ⟨.constant c, []⟩ := ov_reach_one.mp hr
    cases rootR
  | refParam n =>
    rw [kroot, RowOperands.rootSel_formationStore] at hr
    have ok := ov_root_ok outside (.refParam n) r hr
    exact absurd rootR (ok y)
  | state z =>
    rw [kroot] at hr
    simp only [formationStore, rootSel] at hr
    split at hr
    · obtain rfl := ov_reach_one.mp hr
      cases rootR
    · exact absurd hr ov_reach_none

/-- The same in a row. -/
theorem known_root (d : RowPart C P Ty) {u : Store} {l : Loc Ty} {W : Place}
    (reaches : ∃ r ∈ ovReach (rootSel (formationStore d.m.store u d.f.act l.known.root) d.f.act l.known.root),
      r.covers W = true) {y : String} (root : W.root = .binding d.f.act y) : l.known.root = .binding y :=
  known_binding (StackOrder.passedOutsideAt d.reached d.f.act) reaches root

/-- An access under the row at a place of a binding of the activation matches
a location rooted at that binding. -/
theorem matched_root {u : Store} {l : Loc Ty} {write : Bool}
    (under : underRow d.R.tc (d.R.pr d.fn d.j) d.b.row write l = true) {W : Place}
    (conc : concretizesB d.R.tc (d.R.val d.m d.f) (formationStore d.m.store u d.f.act l.known.root) d.f.act l W = true)
    {y : String} (root : W.root = .binding d.f.act y) : l.known.root = .binding y :=
  known_root d (rootCovers (RowOwners.plain_of_under under) conc) root

/-- The same of a place a location could be written at. -/
theorem stored_root {u : Store} {l : Loc Ty} {write : Bool}
    (under : underRow d.R.tc (d.R.pr d.fn d.j) d.b.row write l = true) {W : Place}
    (stores : l.stored d.R.tc (d.R.val d.m d.f) (formationStore d.m.store u d.f.act l.known.root) d.f.act W = true)
    {y : String} (root : W.root = .binding d.f.act y) : l.known.root = .binding y :=
  known_root d (storedRoot (RowOwners.plain_of_under under) stores) root

/-- A reference variable valid before an event holds at the boundary what a
resolution in the event finds it selecting. -/
theorem holder_at (path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁)
    (B : (d.cut path₁).Boundary pre) {x : String}
    (same : d.store.root? (.binding d.f.act x) = s₁.root? (.binding d.f.act x))
    (valid : FirstEvent.Valid (d.after pre).holders x) {z : Sel}
    (hz : heldSel d.store d.f.act (boundSoFar d.f.act d.events) x = some z) :
    ∃ g ∈ (d.after pre).holders, g.invalid = none ∧ g.name = x ∧
      ∃ held, s₁.root? (.binding d.f.act x) = some held ∧ held.sel? = some z ∧
        held.qualified d.R.tc s₁ (d.R.rootTy d.st.frames s₁) d.b g = true := by
  obtain ⟨g, found, valid⟩ := valid
  have name : g.name = x := by simpa using List.find?_some found
  subst name
  have mem := List.mem_of_find?_eq_some found
  obtain ⟨w, selected, qualified, _⟩ := B.held g mem valid
  obtain ⟨root, places, _⟩ := selectedIn_iff.mp selected
  have root : s₁.root? (.binding d.f.act g.name) = some w.held := root
  obtain ⟨z0, sel⟩ : ∃ z0, w.held.sel? = some z0 := by
    cases h : w.held with
    | owned v => rw [h] at places; cases places
    | ref q ks => exact ⟨_, rfl⟩
    | range c es ks => exact ⟨_, rfl⟩
  obtain rfl : z = z0 := held_chosen d (same.trans root) sel hz
  exact ⟨g, mem, valid, rfl, w.held, root, sel, qualified⟩

/-- The elements a typed range selects are slots of its base. -/
theorem typed_sibs {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {want : Ty} {b : RunBase}
    {es : List Place} (h : RowEdit.selectionTyped tc s rt want (.elems b es) = true) : SlotsOf b es := by
  obtain ⟨t, _, hb, _⟩ := RowEdit.range_types h
  simp only [RowEdit.selectionTyped, hb, Option.any_some, Bool.and_eq_true, beq_iff_eq] at h
  exact (ov_range_ok h.2).1

/-- Inside an event, a range a place starts from selects slots of its base. -/
theorem start_sibs (path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁)
    (B : (d.cut path₁).Boundary pre) {p : RPlace Ty}
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (refs : ∀ x, d.b.isRef x = true → d.store.root? (.binding d.f.act x) = s₁.root? (.binding d.f.act x))
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x) :
    SibsO (RowOperands.startSel d.context (formationStore d.m.store d.store d.f.act p.root) d.f.act
      (boundSoFar d.f.act d.events) p) := by
  cases through : holderOf d.context p with
  | none =>
    rcases root with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp only [RowOperands.startSel, through, hy] <;> exact True.intro
  | some x =>
    obtain ⟨ref, at_, _⟩ := RowOperands.holder_some through
    have same : RowOperands.startSel d.context (formationStore d.m.store d.store d.f.act p.root) d.f.act
        (boundSoFar d.f.act d.events) p = heldSel d.store d.f.act (boundSoFar d.f.act d.events) x := by
      rw [at_]
      simp only [RowOperands.startSel, through]
      rfl
    rw [same]
    cases hz : heldSel d.store d.f.act (boundSoFar d.f.act d.events) x with
    | none => exact True.intro
    | some z =>
      cases z with
      | one q => exact True.intro
      | elems b es =>
        obtain ⟨_, _, _, _, _, _, sel, qualified⟩ := holder_at path₁ B (refs x ref) (valid x through) hz
        obtain ⟨_, z, _, chosen, placed⟩ := qualified_placed qualified
        obtain rfl : Sel.elems b es = z := Option.some.inj (sel.symm.trans chosen)
        rw [selectionPlaced_elems] at placed
        exact typed_sibs placed

/-- Inside an event, the place of a byte of a map's key is there, for an access
at it, given what the store still holds of the boundary's: the reference the key
is read through is valid before the event, and what it holds is a range of
primitive elements, whose values have no part that could be missing alone. -/
theorem selected_there (path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁)
    (S : CutRow.Standing (d.cut path₁) pre) (B : (d.cut path₁).Boundary pre) {left : List String} {K : List Place}
    (C : Carries d s₁ d.store left K) {x : String} (typed : KeyTyped d.context x)
    (valid : FirstEvent.Valid (d.after pre).holders x) {base : RunBase} {es : List Place}
    (hz : heldSel d.store d.f.act (boundSoFar d.f.act d.events) x = some (.elems base es)) {W : Place} (within : W ∈ es)
    (beside : ∀ g ∈ K, g.covers W = false) {l : Loc Ty} (placed : Placed d.context left l) {write : Bool}
    (under : underRow d.R.tc (d.R.pr d.fn d.j) d.b.row write l = true)
    (conc : concretizesB d.R.tc (d.R.val d.m d.f) (formationStore d.m.store d.store d.f.act l.known.root) d.f.act l
      W = true) : d.store.placeExists W = true ∧ d.store.holds W = true := by
  obtain ⟨t, decl, prim⟩ := typed
  have decl : d.b.decl? x = some (t, .ref) := decl
  obtain ⟨g, mem, ok, name, held, root, sel, qualified⟩ :=
    holder_at path₁ B (C.refs x (by simp [Body.isRef, decl])) valid hz
  subst name
  -- the type of the elements
  obtain ⟨t', z, decl', chosen, elems⟩ := qualified_placed qualified
  obtain rfl : t = t' := congrArg Prod.fst (Option.some.inj (decl.symm.trans decl'))
  obtain rfl : Sel.elems base es = z := Option.some.inj (sel.symm.trans chosen)
  rw [selectionPlaced_elems] at elems
  obtain ⟨_, e, _, _, range, _, address⟩ := RowEdit.range_types elems
  have prim : (d.R.tc.rangeElem? t).any d.R.tc.primitive = true := prim
  rw [range] at prim
  have prim : d.R.tc.primitive e = true := prim
  -- what the place held at the boundary
  obtain ⟨there, v, at_, fit⟩ := S.holder_fit B mem ok root (RowFormedStep.held_parts sel).1 within
  have same : v = e := by
    rcases at_ with ty | ⟨_, word⟩
    · exact Option.some.inj (ty.symm.trans (address W within))
    · cases (RowEdit.wordPos_untyped word).symm.trans (address W within)
  rw [same] at at_ fit
  have fit : holdsFitExcept d.R.tc s₁ e W [] = true := by
    rcases fit with whole | ⟨_, _, free, part⟩
    · exact whole
    · refine RowHeldFit.primitive_fit_any d.reached.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [] prim part ?_
      refine Bool.eq_false_iff.mpr fun exempt => ?_
      obtain ⟨l, hl, cover⟩ := RowHeldFit.covers_of_exempt exempt
      rw [free l hl] at cover
      cases cover
  have good : Sound d.R.tc s₁ (d.R.rootTy d.st.frames s₁) [] W := good_of_placed at_ there fit
  have off : Off d left W.root := by
    intro y gone eq
    refine placed.1 y (matched_root (d := d.cut path₁) under conc eq) ?_ gone
    obtain ⟨T, ty⟩ := at_.rooted
    rw [eq] at ty
    have decl := CutRow.own_of_type (d := d) (u := s₁) ty
    show d.b.isOwn y = true
    simp [Body.isOwn, decl]
  have now := C.place W e off beside at_
  obtain ⟨full, good⟩ := C.sound W off good now.rooted beside
  exact ⟨(FormedFit.good_at good now).1, full⟩

/-- What a captured value of a place asks of the bindings consumed and the
places emptied since the boundary. -/
def CapturesLeft (d : RowPart C P Ty) (a : AState Ty) (left : List String) (K : List Place) (p : RPlace Ty) : Prop :=
  ∀ x, Captured d.context p x → a.readable x = true ∧ x ∉ left ∧ ∀ g ∈ K, g.covers (Place.binding d.f.act x) = false

/-- The place `W` of an access is one that a location under the row, rooted at
none of the bindings `left`, could be written at. -/
def Stands (d : RowPart C P Ty) (left : List String) (W : Place) : Prop :=
  ∃ l : Loc Ty, Placed d.context left l ∧ ∃ write, underRow d.R.tc (d.R.pr d.fn d.j) d.b.row write l = true ∧
    l.stored d.R.tc (d.R.val d.m d.f) (formationStore d.m.store d.store d.f.act l.known.root) d.f.act W = true

/-- Inside an event, the store holds what the reads of a place `p` use, given
what it still holds of the boundary's: each reference variable's reference and
each sound root but the bindings `left`; and given what the reference `p` goes
through selects on the way to the access (`selected`), where more places than
`K` may be excepted. -/
theorem ground_with
    (path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁)
    (S : CutRow.Standing (d.cut path₁) pre) (B : (d.cut path₁).Boundary pre) {b : AState Ty}
    {gone left : List String} {K K' : List Place} (O : Operands d.context (d.after pre) b gone)
    (dead : ∀ y ∈ left, y ∉ b.live)
    (refs : ∀ x, d.b.isRef x = true → d.store.root? (.binding d.f.act x) = s₁.root? (.binding d.f.act x))
    (whole : ∀ q : Place, q.path = [] → Off d left q.root → Sound d.R.tc s₁ (d.R.rootTy d.st.frames s₁) [] q →
      Sound d.R.tc d.store (d.R.rootTy d.st.frames d.store) K q) (more : ∀ g ∈ K, g ∈ K') {p : RPlace Ty}
    (ready : FirstEvent.Ready d.context b p) (captured : CapturesLeft d (d.after pre) left K p) {W : Place}
    (selected : ∀ x, holderOf d.context p = some x → ∀ z,
      heldSel d.store d.f.act (boundSoFar d.f.act d.events) x = some z → ∀ q ∈ z.places, q.covers W = true →
        RowEdit.lengthPlace d.R.tc d.store (d.R.rootTy d.st.frames d.store) W = false →
          OnWay d.R.tc d.store (d.R.rootTy d.st.frames d.store) K' W q) :
    Ground d.context d.store (d.R.rootTy d.st.frames d.store) d.f.act (boundSoFar d.f.act d.events) K' W p := by
  have inside : pre <+: d.node.evs := ⟨S.e :: S.post, S.split.symm⟩
  have R := B.ready inside
  have active : d.f.act ∈ s₁.acts := R.active
  have held : ∀ x, d.b.isRef x = true → FirstEvent.Valid (d.after pre).holders x →
      d.store.holds (Place.binding d.f.act x) = true := by
    intro x ref valid
    obtain ⟨v, root⟩ := Option.isSome_iff_exists.mp (R.held x valid)
    have root : d.store.root? (.binding d.f.act x) = some v := (refs x ref).trans root
    simp [Store.holds, Store.get?, Place.binding, root]
  have live : ∀ x ∈ (d.after pre).live, x ∉ left → Sound d.R.tc d.store (d.R.rootTy d.st.frames d.store) K
      (Place.binding d.f.act x) := by
    intro x hx no
    refine whole _ rfl (fun y mem eq => no ((Root.binding.inj eq).2 ▸ mem)) (root_good rfl fun u ty => ?_)
    have decl := CutRow.own_of_type (d := d) (u := s₁) ty
    exact ⟨binding_there active _, live_fit B.live hx decl⟩
  have there : ∀ x, d.store.placeExists (Place.binding d.f.act x) = true := fun x => binding_there d.active x
  refine ⟨fun x t _ ty => ?_, fun x own => ?_, fun x _ => ?_, fun x through => ?_, selected,
    fun e he i hi y found => ⟨there y.2, ?_⟩⟩
  · have decl := CutRow.own_of_type (d := d) ty
    show d.b.isOwn x = true
    simp [Body.isOwn, decl]
  · have now := ready.2 x own
    exact (live x (O.restricts.live x now) fun mem => dead x mem now).mono more
  · refine (whole _ rfl (fun y _ eq => by cases eq) (root_good rfl fun u ty => ?_)).mono more
    exact ⟨rfl, (d.cut path₁).constant_fit ty⟩
  · exact ⟨there x, held x (RowOperands.holder_some through).1 (O.restricts.valid x (ready.1 x through))⟩
  · obtain ⟨readable, no, apart⟩ := captured y.2 ⟨e, he, i, hi, y, found, rfl⟩
    unfold AState.readable at readable
    rcases Bool.or_eq_true_iff.mp readable with alive | valid
    · have alive := List.contains_iff_mem.mp alive
      obtain ⟨t, decl⟩ := own_decl (R.own _ alive)
      exact (live _ alive no ⟨t, type_of_decl d d.store decl⟩ apart).1
    · cases found' : (d.after pre).holders.find? (·.name == y.2) with
      | none => simp [found'] at valid
      | some g =>
        simp only [found', Option.any_some, Option.isNone_iff_eq_none] at valid
        have name : g.name = y.2 := by simpa using List.find?_some found'
        have ref : d.b.isRef y.2 = true := by
          rw [← name]
          exact (d.inv inside).declared g (List.mem_of_find?_eq_some found')
        exact held _ ref ⟨g, found', valid⟩

/-- The same for an access at a location of the place or at the length of
selected entries, given what the reference selects there at the boundary. -/
theorem ground_of
    (path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁)
    (S : CutRow.Standing (d.cut path₁) pre) (B : (d.cut path₁).Boundary pre) {b : AState Ty}
    {gone left : List String} {K : List Place} (O : Operands d.context (d.after pre) b gone)
    (dead : ∀ y ∈ left, y ∉ b.live)
    (refs : ∀ x, d.b.isRef x = true → d.store.root? (.binding d.f.act x) = s₁.root? (.binding d.f.act x))
    (whole : ∀ q : Place, q.path = [] → Off d left q.root → Sound d.R.tc s₁ (d.R.rootTy d.st.frames s₁) [] q →
      Sound d.R.tc d.store (d.R.rootTy d.st.frames d.store) K q) {p : RPlace Ty}
    (ready : FirstEvent.Ready d.context b p) (captured : CapturesLeft d (d.after pre) left K p) {W : Place}
    (carried : ∀ x held ts, holderOf d.context p = some x → s₁.root? (.binding d.f.act x) = some held →
      held.targets = some ts → ∀ q ∈ ts, q.covers W = true → Off d left W.root →
        OnWay d.R.tc s₁ (d.R.rootTy d.st.frames s₁) [] W q →
          OnWay d.R.tc d.store (d.R.rootTy d.st.frames d.store) K W q)
    (locs : RowEdit.lengthPlace d.R.tc d.store (d.R.rootTy d.st.frames d.store) W = true ∨ Stands d left W) :
    Ground d.context d.store (d.R.rootTy d.st.frames d.store) d.f.act (boundSoFar d.f.act d.events) K W p := by
  refine ground_with path₁ S B O dead refs whole (fun _ h => h) ready captured fun x through z hz q hq above nl => ?_
  obtain ⟨l, placed, write, under, stores⟩ := locs.resolve_left (Bool.eq_false_iff.mp nl)
  obtain ⟨g, mem, valid, name, w, root, sel, _⟩ := holder_at path₁ B (refs x (RowOperands.holder_some through).1)
    (O.restricts.valid x (ready.1 x through)) hz
  subst name
  have targets := (RowFormedStep.held_parts sel).1
  have way := holder_way (d := d.cut path₁) S B (u := d.store) (gone := left) refs placed under stores mem valid root
    targets hq above
  refine carried _ _ _ through root targets q hq above (fun y gone eq => ?_) way
  refine placed.1 y (stored_root (d := d.cut path₁) under stores eq) ?_ gone
  obtain ⟨_, v, at_, _⟩ := S.holder_fit B mem valid root targets hq
  obtain ⟨T, ty⟩ := at_.rooted
  have eq : q.root = .binding d.f.act y := (ov_covers_iff.mp above).1.symm.trans eq
  rw [eq] at ty
  have decl := CutRow.own_of_type (d := d) (u := s₁) ty
  show d.b.isOwn y = true
  simp [Body.isOwn, decl]

/-- The same where the store holds all it held at the roots but `left`, but at
the places `K`, none of them above the access. -/
theorem ground_at
    (path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁)
    (S : CutRow.Standing (d.cut path₁) pre) (B : (d.cut path₁).Boundary pre) {b : AState Ty}
    {gone left : List String} {K : List Place} (O : Operands d.context (d.after pre) b gone)
    (dead : ∀ y ∈ left, y ∉ b.live) (C : Carries d s₁ d.store left K) {p : RPlace Ty}
    (ready : FirstEvent.Ready d.context b p) (captured : CapturesLeft d (d.after pre) left K p) {W : Place}
    (beside : ∀ g ∈ K, g.covers W = false)
    (locs : RowEdit.lengthPlace d.R.tc d.store (d.R.rootTy d.st.frames d.store) W = true ∨ Stands d left W) :
    Ground d.context d.store (d.R.rootTy d.st.frames d.store) d.f.act (boundSoFar d.f.act d.events) K W p :=
  ground_of path₁ S B O dead C.refs (fun q _ off good => C.sound q off good) ready captured
    (fun _ _ _ _ _ _ _ _ above off way => C.on_way off beside above way) locs

/-- The same for an access at any place `W` of a root that is none of the
bindings `left`, where more places may be excepted, none of them above `W`: the
targets of the row's entry that a reference selects something above. A byte of
a direct key is read where its operand's range is formed, so no location of the
place itself is asked for. -/
theorem ground_direct
    (path₁ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁)
    (S : CutRow.Standing (d.cut path₁) pre) (B : (d.cut path₁).Boundary pre) {b : AState Ty}
    {gone left : List String} {K : List Place} (O : Operands d.context (d.after pre) b gone)
    (dead : ∀ y ∈ left, y ∉ b.live) (C : Carries d s₁ d.store left K) {p : RPlace Ty}
    (ready : FirstEvent.Ready d.context b p) (captured : CapturesLeft d (d.after pre) left K p) {W : Place}
    (beside : ∀ g ∈ K, g.covers W = false) (off : Off d left W.root) :
    ∃ H : List Place, (∀ g ∈ K ++ H, g.covers W = false) ∧
      Ground d.context d.store (d.R.rootTy d.st.frames d.store) d.f.act (boundSoFar d.f.act d.events) (K ++ H) W p := by
  have start := fun {H : List Place} => ground_with (W := W) (K' := K ++ H) path₁ S B O dead C.refs
    (fun q _ off good => C.sound q off good) (fun _ h => List.mem_append_left _ h) ready captured
  have alone : ∀ g ∈ K ++ [], g.covers W = false := by simpa using beside
  cases through : holderOf d.context p with
  | none => exact ⟨[], alone, start fun x some_ => by rw [through] at some_; cases some_⟩
  | some x =>
    cases hz : heldSel d.store d.f.act (boundSoFar d.f.act d.events) x with
    | none =>
      refine ⟨[], alone, start fun y some_ z found => ?_⟩
      obtain rfl : x = y := Option.some.inj (through.symm.trans some_)
      rw [hz] at found
      cases found
    | some z =>
      obtain ⟨g, mem, valid, name, w, root, sel, _⟩ := holder_at path₁ B (C.refs x (RowOperands.holder_some through).1)
        (O.restricts.valid x (ready.1 x through)) hz
      subst name
      obtain ⟨H, free, way⟩ := holder_way_any (d := d.cut path₁) S B mem valid root (RowFormedStep.held_parts sel).1 W
      refine ⟨H, fun k hk => (List.mem_append.mp hk).elim (beside k) (free k), start fun y some_ z' found q hq above _ => ?_⟩
      obtain rfl : g.name = y := Option.some.inj (through.symm.trans some_)
      obtain rfl : z = z' := Option.some.inj (hz.symm.trans found)
      exact C.on_way_at off beside above (way q hq above)

end Store

end EventCut
end Kernel
