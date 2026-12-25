import Whitefoot.OwnProofs.FirstAccess
import Whitefoot.OwnProofs.PartBoundaries
import Whitefoot.OwnProofs.WriteSource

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
(`Standing.holder_way`).
-/

namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

/-! ## The operands before an access -/

section Static
variable {Ty : Type} [DecidableEq Ty] {kw : KeyWidths} {c : Ctx Ty} {a b : AState Ty} {gone : List String}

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

theorem Operands.start (inv : RowOwners.RInv c a) (nodup : a.live.Nodup) : Operands c a a [] :=
  ⟨.refl a, inv, nodup, fun _ => rfl, fun _ h => by cases h⟩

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
        refine ⟨⟨h.restricts.trans narrow, inv, nodup, fun q => (res q).trans (h.res q), fun z hz => ?_⟩, ?_⟩
        · rcases List.mem_append.mp hz with hz | hz
          · exact ⟨(h.dead z hz).1, fun live => (h.dead z hz).2 (narrow.live z live)⟩
          · obtain rfl : z = y := by simpa [takes, hy, eq_comm] using hz
            exact ⟨(RowTail.ownRoot_some hy).2.1, off⟩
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
  | [], b, gone, rs, h, _, _ => ⟨by simpa using h, fun _ hx => by cases hx⟩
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
    (ls.map Arg.own).flatMap (RowTail.argAccesses kw c a) := by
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

theorem strikes_binding (y : String) (kind : AccessKind) (mark : Bool) (key : Option KeyRead) :
    Strikes (⟨kind, [bindingLoc y], mark, none, key⟩ : SAccess Ty) y := ⟨⟨.binding y, []⟩, rfl, rfl, by simp⟩

/-- An operand's one access that is no read consumes a place of the binding it
takes. -/
theorem operand_strikes {x : Arg Ty} {sa : SAccess Ty} (mem : sa ∈ RowTail.argAccesses kw c a x)
    (nonread : sa.kind ≠ .read) (own : ∀ p, x = .own (.use p .move) → ∃ y, ownRoot c p = some y) :
    ∃ y ∈ takes c x, Strikes sa y := by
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
        · exact absurd (by rw [List.mem_singleton.mp h]) nonread
      | move =>
        rcases List.mem_append.mp mem with h | h
        · exact absurd (resolveAccesses_read h) nonread
        · obtain ⟨y, hy⟩ := own p rfl
          obtain ⟨root, _, plain⟩ := RowTail.ownRoot_some hy
          refine ⟨y, by simp [takes, hy], p, ?_, root, plain⟩
          rw [List.mem_singleton.mp h]
          exact RowEditEvents.resolve_own hy

/-- After an access that consumes one of the bindings `xs`, no later read is of
that binding. -/
theorem readsKept_split {xs : List String} {A B : List (SAccess Ty)} (kept : readsKept xs (A ++ B) = true)
    {sa sb : SAccess Ty} {y : String} (first : sa ∈ A) (consumes : sa.kind = .consume) (strikes : Strikes sa y)
    (listed : y ∈ xs) (later : sb ∈ B) (reads : sb.kind = .read) : bindingLoc y ∉ sb.locs := by
  induction A with
  | nil => cases first
  | cons s A ih =>
    rw [List.cons_append, readsKept, Bool.and_eq_true] at kept
    rcases List.mem_cons.mp first with rfl | first
    · obtain ⟨q, locs, root, _⟩ := strikes
      have all := kept.1
      simp only [consumes, bne_self_eq_false, Bool.false_or] at all
      have one := List.all_eq_true.mp all y listed
      have hit : (sa.locs.any fun l => l.root == .binding y) = true := by
        rw [locs]
        simp [Loc.root, root]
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
    ∃ sa ∈ resolveAccesses kw c a p, sa.kind = .read ∧ bindingLoc x.2 ∈ sa.locs := by
  have mem : s ∈ (writtenSteps c p).2 := by
    cases through : holderOf c p with
    | none =>
      rw [written_none through]
      exact hs
    | some r =>
      obtain ⟨_, _, rest, steps⟩ := RowTail.holder_some through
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
  unfold resolveAccesses
  generalize writtenSteps c p = w at mem ⊢
  obtain ⟨d, below⟩ := w
  obtain ⟨n, lt, at_⟩ := List.mem_iff_getElem.mp mem
  have here : below[n]? = some s := by rw [List.getElem?_eq_getElem lt, at_]
  have key : ∀ j, j = i → s = .key j → ∃ sa ∈ keyAccesses kw c.body a j, sa.kind = .read ∧
      bindingLoc x.2 ∈ sa.locs := by
    rintro j rfl _
    refine ⟨⟨.read, [bindingLoc x.2], false, none, some ⟨x.2, j, none⟩⟩, ?_, rfl, List.mem_singleton_self _⟩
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
    refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, List.mem_range.mpr lt, ?_⟩), rfl,
      List.mem_singleton_self (bindingLoc x.2)⟩
    dsimp only at here ⊢
    rw [here]
    exact List.mem_append_left _ (read j hi.symm)
  case segment t j =>
    refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, List.mem_range.mpr lt, ?_⟩), rfl,
      List.mem_singleton_self (bindingLoc x.2)⟩
    dsimp only at here ⊢
    rw [here]
    exact List.mem_append_left _ (read j hi.symm)
  case page t j =>
    refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, List.mem_range.mpr lt, ?_⟩), rfl,
      List.mem_singleton_self (bindingLoc x.2)⟩
    dsimp only at here ⊢
    rw [here]
    exact List.mem_append_left _ (List.mem_append_left _ (read j hi.symm))
  case range t lo high =>
    refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, List.mem_range.mpr lt, ?_⟩), rfl,
      List.mem_singleton_self (bindingLoc x.2)⟩
    dsimp only at here ⊢
    rw [here]
    refine List.mem_append_left _ (List.mem_append.mpr ?_)
    rcases hi with h | h
    · exact .inl (read lo h.symm)
    · exact .inr (read high h.symm)

end Static

end EventCut
end Kernel
