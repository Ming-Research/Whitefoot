module

public import Whitefoot.OwnProofs.RunStops
public import Whitefoot.OwnProofs.DistinctReleases
public import Whitefoot.OwnProofs.ExitHistory
public import Whitefoot.OwnProofs.OccupiedReleases
public import Whitefoot.OwnProofs.PlaceReads
public import Whitefoot.OwnProofs.KeyNames
public import Whitefoot.OwnProofs.RowPart
public import Whitefoot.OwnProofs.HostLands

/-!
# The first access of an event is defined (part L4)

The first access of an event is one of five (`First`,
`first_of_event`): a write of a whole binding; a read of the reference variable
a place goes through, which is valid; a read of the binding a subscript was
captured from or the reference a map's key is read through, in which the state
holds a value; an access of a place rooted at a live binding or a constant,
or of a descriptor word on its path; or a read of the first byte of a range
written as a map's key, where locating the range reads nothing. Each is defined in a store that holds
what the analysis says before the event (`RowPart.Ready`, `first_defined`), so
wherever the accesses of the events before it are made, given what the store
holds at an event boundary (`first_at_boundary`).

The frame invariant says what the store holds at the start of a row, so it
decides the first access of any row, completed or not
(`firstAccessesDefined`).
-/

@[expose] public section


namespace Kernel
namespace FirstAccess

open PlaceReads

/-! ## A place that is there can be emptied -/

theorem set_of_get : ∀ {ps : Parts} {i : Nat} {o : Option Owned}, ps.get? i = some o →
    ∀ w, ∃ qs, ps.set? i w = some qs ∧ qs ≠ .nil
  | .nil, _, _, h, _ => by simp [Parts.get?] at h
  | .vacant r, 0, _, _, w => by cases w <;> exact ⟨_, rfl, by simp⟩
  | .full v r, 0, _, _, w => by cases w <;> exact ⟨_, rfl, by simp⟩
  | .vacant r, i + 1, _, h, w => by
    obtain ⟨qs, eq, _⟩ := set_of_get (ps := r) (i := i) (by simpa [Parts.get?] using h) w
    exact ⟨.vacant qs, by simp [Parts.set?, eq], by simp⟩
  | .full v r, i + 1, _, h, w => by
    obtain ⟨qs, eq, _⟩ := set_of_get (ps := r) (i := i) (by simpa [Parts.get?] using h) w
    exact ⟨.full v qs, by simp [Parts.set?, eq], by simp⟩

/-- What an entry of a map becomes with a part of it changed is still an
entry. -/
theorem pack_part {k : EntryDefault} {i : Nat} {ps : Option Parts} {c c' : Owned} {j : Nat} {rest : Path}
    {w : Option Owned} (entry : Sparse.unpack k i ps = some c) (set : c.setAt (j :: rest) w = some c') :
    ∃ qs, Sparse.pack k i (some c') = some qs := by
  have shape : ∀ {qs : Parts}, qs ≠ .nil → ∃ xs, Sparse.pack k i (some (.agg false 1 qs)) = some xs := by
    intro qs ne
    cases qs with
    | nil => exact absurd rfl ne
    | vacant r => exact ⟨_, rfl⟩
    | full v r => exact ⟨_, rfl⟩
  have changed : ∀ {tag : Nat} {ps qs : Parts} {w : Option Owned}, ps.set? j w = some qs →
      ps ≠ .nil → qs ≠ .nil := by
    intro _ ps qs w h ne e
    subst e
    cases ps with
    | nil => exact ne rfl
    | vacant r => cases j <;> cases w <;> simp [Parts.set?] at h
    | full v r => cases j <;> cases w <;> simp [Parts.set?] at h
  -- an entry that is `Some` with a payload
  have whole : ∀ {ps : Parts}, ps ≠ .nil → (Owned.agg false 1 ps).setAt (j :: rest) w = some c' →
      ∃ qs, Sparse.pack k i (some c') = some qs := by
    intro ps ne set
    simp only [Owned.setAt] at set
    repeat' split at set
    all_goals first
      | (cases set; done)
      | (obtain ⟨qs, eq, rfl⟩ := Option.map_eq_some_iff.mp set
         exact shape (changed (tag := 0) eq ne))
  cases ps with
  | none =>
    obtain rfl := Option.some.inj entry
    cases k with
    | map b => cases b <;> cases rest <;> simp [Sparse.absent, Owned.setAt, Parts.set?, Parts.get?] at set
    | filled f => exact whole (Sparse.parts_ne_nil f) set
  | some ps =>
    by_cases empty : ps = .nil
    · subst empty
      simp [Sparse.unpack] at entry
    rw [Sparse.unpack_present empty] at entry
    obtain rfl := Option.some.inj entry
    rcases Sparse.present_cases k ps with eq | ⟨eq, _⟩
    · rw [eq] at set
      exact whole empty set
    · rw [eq] at set
      cases rest <;> simp [Owned.setAt, Parts.set?, Parts.get?] at set

theorem empty_of_at : ∀ (path : Path) (v : Owned) {w : Owned}, path ≠ [] → v.at? path = some w →
    ∃ v', v.setAt path none = some v'
  | [], _, _, ne, _ => absurd rfl ne
  | i :: rest, v, w, _, h => by
    cases v with
    | agg hp tag ps =>
      simp only [Owned.at?] at h
      split at h
      · rename_i c hc
        cases rest with
        | nil =>
          obtain ⟨qs, eq, _⟩ := set_of_get hc none
          exact ⟨.agg hp tag qs, by simp [Owned.setAt, eq]⟩
        | cons j rest =>
          obtain ⟨c', set⟩ := empty_of_at (j :: rest) c (by simp) h
          obtain ⟨qs, eq, _⟩ := set_of_get hc (some c')
          exact ⟨.agg hp tag qs, by
            rw [Owned.setAt]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hc, set, eq, Option.map_some]⟩
      · cases h
    | keyed m =>
      simp only [Owned.at?] at h
      split at h
      · rename_i c hc
        cases rest with
        | nil => exact ⟨.keyed (m.put i (some .nil)), by
            simp only [Owned.setAt, List.isEmpty_nil, ↓reduceIte, Sparse.set?, Sparse.pack, Option.map_some]⟩
        | cons j rest =>
          obtain ⟨c', set⟩ := empty_of_at (j :: rest) c (by simp) h
          obtain ⟨qs, eq⟩ := pack_part hc set
          exact ⟨.keyed (m.put i qs), by
            rw [Owned.setAt]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hc, set, Sparse.set?, eq, Option.map_some]⟩
      · cases h
    | _ => simp [Owned.at?] at h

/-- A place that holds a value can be left with none. -/
theorem put_none {s : Store} {q : Place} (h : s.holds q = true) : ∃ t, s.put q none = some t := by
  obtain ⟨r, path⟩ := q
  cases path with
  | nil => exact ⟨_, rfl⟩
  | cons i rest =>
    unfold Store.holds Store.get? at h
    simp only at h
    cases hr : s.root? r with
    | none => simp [hr] at h
    | some x =>
      cases x with
      | owned v =>
        cases hv : v.at? (i :: rest) with
        | none => simp [hr, hv] at h
        | some w =>
          obtain ⟨v', set⟩ := empty_of_at (i :: rest) v (by simp) hv
          exact ⟨s.setRoot r (some (.owned v')), by simp only [Store.put, hr, set, Option.map_some]⟩
      | ref _ => simp [hr] at h
      | range _ _ => simp [hr] at h

/-! ## The first access of a node -/

section Static
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {sa : SAccess Ty}

/-- What the first access of a place's resolution needs of the place. -/
structure Fit (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop where
  ready : placeReady c a p
  parts : namesPart p = false
  direct : DirectSlots c p
  root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x
  syms : ∀ s ∈ p.steps, ∀ i ∈ s.syms, ∀ x, c.body.syms.find? (·.1 == i) = some x → a.readable x.2 = true

/-- What the first access of a node is, in the state `a` it is judged at. -/
inductive First (c : Ctx Ty) (a : AState Ty) : SAccess Ty → Prop
  /-- A write of a whole binding. -/
  | write (x : String) : First c a ⟨.write, [bindingLoc x], false, none, none⟩
  /-- An assignment of a dead binding. -/
  | whole (x : String) (locs : List (Loc Ty)) : First c a ⟨.write, locs, false, some (wholeOf x), none⟩
  /-- A read of the valid reference variable a place goes through, or a map's
  key is read through. -/
  | held {x : String} {key : Option (Subject Ty)} (h : FirstEvent.Valid a.holders x) :
      First c a ⟨.read, [bindingLoc x], false, none, key⟩
  /-- A read of the live binding a captured subscript is of. -/
  | live {x : String} {key : Option (Subject Ty)} (h : x ∈ a.live) : First c a ⟨.read, [bindingLoc x], false, none, key⟩
  /-- An access of a place that goes through no reference variable. -/
  | at_ {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool} {p : RPlace Ty} (nw : kind ≠ .write)
      (through : holderOf c p = none) (parts : namesPart p = false)
      (owner : .deref ∉ p.steps → ∀ x, ownRoot c p = some x → x ∈ a.live)
      (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x ∧ kind = .read) :
      First c a ⟨kind, locs, mark, some p, none⟩
  /-- A read of the first byte of the range a direct key names. -/
  | byte {i : Sym} {p : RPlace Ty} {locs : List (Loc Ty)} (selects : locs = resolve a p)
      (defn : (i, p) ∈ c.body.directKeys) (fit : Fit c a p) (through : holderOf c p = none) :
      First c a ⟨.read, locs, false, none, some (.key ⟨none, i, some 0⟩)⟩

theorem head_append {α : Type} {xs ys : List α} {x : α} (h : (xs ++ ys).head? = some x) :
    xs.head? = some x ∨ xs = [] ∧ ys.head? = some x := by
  cases xs with
  | nil => exact .inr ⟨rfl, h⟩
  | cons y xs => exact .inl h

theorem head_flatMap {α β : Type} {g : α → List β} {y : β} : ∀ {xs : List α},
    (xs.flatMap g).head? = some y → ∃ x ∈ xs, (g x).head? = some y
  | [], h => by simp at h
  | x :: xs, h => by
    rw [List.flatMap_cons] at h
    rcases head_append h with h | ⟨_, h⟩
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨z, mem, hz⟩ := head_flatMap h
      exact ⟨z, List.mem_cons_of_mem _ mem, hz⟩

/-- The first access of an event is not of a cell's word: the handle is read
before it. -/
theorem first_plain {k : Nat} {e : Ev Ty} (head : (evAccesses kw c a k e).head? = some sa) : sa.isWord = false := by
  cases word : sa.isWord with
  | false => rfl
  | true =>
    obtain ⟨h, claim, rfl, _⟩ := word_event (List.mem_of_mem_head? head) word
    simp only [evAccesses] at head
    rcases head_append head with first | ⟨_, first⟩
    · exact word.symm.trans (OffWord.resolve sa (List.mem_of_mem_head? first))
    · obtain rfl := Option.some.inj first
      cases word

/-- The word at a base cut from a place is read at a place rooted as it is. -/
theorem word_first (through : holderOf c p = none) (parts : namesPart p = false)
    (owner : ∀ x, ownRoot c p = some x → x ∈ a.live) (plain : .deref ∉ p.steps)
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x) (ls : List (Loc Ty)) (n w : Nat) :
    First c a (wordRead ls (p.take n) w) := by
  refine .at_ (by simp) (word_holder through n w) (cut_parts parts n w) ?_ (root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩)
  intro _ x hx
  apply owner x
  have none_ : p.steps.contains .deref = false := by simpa using plain
  unfold ownRoot at hx ⊢
  change (match p.root with
    | .binding y =>
      if c.body.isOwn y && !((p.take n).extend [.measure w]).steps.contains .deref then some y else none
    | _ => none) = some x at hx
  cases hr : p.root with
  | binding y =>
    simp only [hr] at hx ⊢
    split at hx
    · rename_i own
      rw [ite_eq_left (by rw [none_]; simpa using (Bool.and_eq_true_iff.mp own).1)]
      exact hx
    · cases hx
  | _ => simp [hr] at hx

/-- A read of a binding the state holds a value in. -/
theorem readable_first {x : String} {key : Option (Subject Ty)} (h : a.readable x = true) :
    First c a ⟨.read, [bindingLoc x], false, none, key⟩ := by
  rcases Bool.or_eq_true_iff.mp h with live | valid
  · exact .live (List.contains_iff_mem.mp live)
  · obtain ⟨g, found, ok⟩ := any_witness valid
    exact .held ⟨g, found, Option.isNone_iff_eq_none.mp ok⟩

theorem sym_first {i : Sym} (live : ∀ x, c.body.syms.find? (·.1 == i) = some x → a.readable x.2 = true)
    (h : sa ∈ symRead (Ty := Ty) c.body i) : First c a sa := by
  unfold symRead at h
  split at h
  · rename_i y x found
    rw [List.mem_singleton.mp h]
    exact readable_first (live _ found)
  · cases h

/-- The first access of a place's resolution whose keys are read through saved
references. -/
theorem saved_first (fit : Fit c a p) (h : (resolveWithKeys (keyAccesses kw c.body a) c a p).head? = some sa) : First c a sa := by
  unfold resolveWithKeys at h
  cases through : holderOf c p with
  | some r =>
    simp only [through, List.cons_append, List.head?_cons, Option.some.injEq] at h
    subst h
    exact .held (fit.ready.1 r through)
  | none =>
    have written : writtenSteps c p = (0, p.steps) := by simp [writtenSteps, through]
    have quiet : ∀ x, p.root ≠ .state x := by
      intro x hx
      rcases fit.root with ⟨y, hy⟩ | ⟨y, hy⟩ <;> rw [hy] at hx <;> cases hx
    simp only [through, written] at h
    rcases head_append h with h | ⟨_, h⟩
    · cases h
    · obtain ⟨n, _, here⟩ := head_flatMap h
      simp only [Nat.zero_add] at here
      have inside := List.mem_of_mem_head? (Option.mem_def.mpr here)
      cases hs : p.steps[n]? with
      | none => simp [hs] at inside
      | some s =>
        have ms : s ∈ p.steps := List.mem_of_getElem? hs
        have sym : ∀ i ∈ s.syms, sa ∈ symRead (Ty := Ty) c.body i → First c a sa :=
          fun i hi hsa => sym_first (fit.syms s ms i hi) hsa
        have word : s.isSlot = true → ∀ ls w, First c a (wordRead ls (p.take n) w) := by
          intro slot ls w
          exact word_first through fit.parts
            (fun x hx => fit.ready.2 x hx (by intro e; rw [e] at ms; cases ms))
            (fit.direct ⟨s, ms, slot⟩ through) fit.root ls n w
        have words : s.isSlot = true → ∀ (q : Prop) [Decidable q] (ls : List (Loc Ty)) (u v : Nat),
            sa ∈ (if q then [wordRead ls (p.take n) u, wordRead ls (p.take n) v] else []) → First c a sa := by
          intro slot q _ ls u v hsa
          split at hsa
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsa
            rcases hsa with rfl | rfl <;> exact word slot _ _
          · cases hsa
        cases s with
        | index t i =>
          simp only [hs, List.mem_append] at inside
          rcases inside with h | h
          · exact sym i (by simp [StepR.syms]) h
          · exact words rfl _ _ _ _ h
        | range t lo hi =>
          simp only [hs, List.mem_append] at inside
          rcases inside with (h | h) | h
          · exact sym lo (by simp [StepR.syms]) h
          · exact sym hi (by simp [StepR.syms]) h
          · exact words rfl _ _ _ _ h
        | page t i =>
          simp only [hs, List.mem_append, List.mem_singleton] at inside
          rcases inside with (h | rfl) | h
          · exact sym i (by simp [StepR.syms]) h
          · exact word rfl _ _
          · exact words rfl _ _ _ _ h
        | segment t i =>
          simp only [hs, List.mem_append] at inside
          rcases inside with h | h
          · exact sym i (by simp [StepR.syms]) h
          · split at h
            · rw [List.mem_singleton.mp h]
              exact word rfl _ _
            · cases h
        | segAll t =>
          simp only [hs] at inside
          split at inside
          · rw [List.mem_singleton.mp inside]
            exact word rfl _ _
          · cases inside
        | key i =>
          simp only [hs, keyAccesses, Body.keyVar?] at here
          cases found : c.body.syms.find? (·.1 == i) with
          | none => simp [found] at here
          | some x =>
            simp only [found, Option.map_some, List.head?_cons, Option.some.injEq] at here
            subst here
            exact readable_first (fit.syms _ ms i (by simp [StepR.syms]) x found)
        | part t w =>
          simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at inside
          rcases inside with rfl | rfl | rfl <;> exact word rfl _ _
        | _ => simp [hs] at inside

-- If a block disappears in the actual list, its saved-only version
-- must be empty too. Otherwise compare just the first access.
private def Front (c : Ctx Ty) (st : AState Ty) (xs ys : List (SAccess Ty)) : Prop :=
  (xs = [] → ys = []) ∧ ∀ a, xs.head? = some a → ys.head? = some a ∨ First c st a

private theorem frontSame {st : AState Ty} (xs : List (SAccess Ty)) : Front c st xs xs :=
  ⟨id, fun _ h => .inl h⟩

private theorem frontAppend {st : AState Ty} {x y u v : List (SAccess Ty)}
    (left : Front c st x y) (right : Front c st u v) : Front c st (x ++ u) (y ++ v) := by
  constructor
  · intro h
    obtain ⟨hx, hu⟩ := List.append_eq_nil_iff.mp h
    rw [left.1 hx, right.1 hu, List.nil_append]
  intro a h
  rcases head_append h with first | ⟨empty, first⟩
  · rcases left.2 a first with old | good
    · left
      cases y with
      | nil => cases old
      | cons => exact old
    · exact .inr good
  · rw [left.1 empty, List.nil_append]
    exact right.2 a first

private theorem frontBlocks {st : AState Ty} {f g : Nat → List (SAccess Ty)} (xs : List Nat)
    (ok : ∀ n, Front c st (f n) (g n)) : Front c st (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact frontSame []
  | cons n ns ih => exact frontAppend (ok n) ih

-- The predicate is propagated only along the operand edges used by
-- this resolution. It need not hold for any unrelated capture.
theorem firstExpanded {st : AState Ty} {p : RPlace Ty} {kw : ReadWidths} {a : SAccess Ty}
    (ordered : directKeysOrdered c.tc c.body [] c.body.directKeys = true)
    (P : RPlace Ty → Prop) (start : P p) (fit : ∀ q, P q → Fit c st q)
    (step : ∀ r i q, P r → .key i ∈ (writtenSteps c r).2 → (i, q) ∈ c.body.directKeys → P q)
    (head : (resolveWithKeys (originAccesses kw c st) c st p).head? = some a) :
    First c st a := by
  let saved := keyAccesses kw c.body st
  let used := fun i => ∃ r, P r ∧ .key i ∈ (writtenSteps c r).2
  let ok := fun (env : Sym → List (SAccess Ty)) => ∀ i, used i → Front c st (env i) (saved i)
  have lift {env : Sym → List (SAccess Ty)} (good : ok env) (q : RPlace Ty) (valid : P q) :
      ∀ b, (resolveWithKeys env c st q).head? = some b → First c st b := by
    have h : Front c st (resolveWithKeys env c st q) (resolveWithKeys saved c st q) := by
      unfold resolveWithKeys
      generalize ws : writtenSteps c q = w
      obtain ⟨d, ss⟩ := w
      dsimp only
      refine frontAppend (frontSame _) (frontBlocks _ ?_)
      intro n
      cases eq : ss[n]? with
      | none => exact frontSame _
      | some s =>
        cases s with
        | key i => exact good i ⟨q, valid, by rw [ws]; exact List.mem_of_getElem? eq⟩
        | _ => exact frontSame _
    intro b first
    exact (h.2 b first).elim (fun old => saved_first (kw := kw) (fit q valid) old) id
  apply lift _ p start a head
  suffices ∀ defs : List (Sym × RPlace Ty), defs ⊆ c.body.directKeys →
      ∀ env, ok env → ok (foldKeyOrigins (directAccesses kw c st) defs env) from
    this _ (fun _ h => h) saved (fun _ _ => frontSame _)
  intro defs
  induction defs with
  | nil => exact fun _ _ h => h
  | cons pair rest ih =>
    obtain ⟨j, q⟩ := pair
    intro sub env h
    rw [foldKeyOrigins]
    apply ih (fun _ m => sub (List.mem_cons_of_mem _ m))
    intro i has
    dsimp only
    split
    · rename_i eq
      subst i
      obtain ⟨r, pr, atKey⟩ := has
      have mem : (j, q) ∈ c.body.directKeys := sub List.mem_cons_self
      have valid := step r j q pr atKey mem
      have empty : saved j = [] := by
        simp [saved, keyAccesses, ((directKeysOrdered_lookup ordered).2 j q mem).2.1]
      refine ⟨fun _ => empty, fun b here => .inr ?_⟩
      rcases head_append here with pre | ⟨quiet, byte⟩
      · exact lift h q valid _ pre
      have through : holderOf c q = none := by
        cases he : holderOf c q with
        | none => rfl
        | some x => simp [resolveWithKeys, he] at quiet
      have first : b = ⟨.read, resolve st q, false, none, some (.key ⟨none, j, some 0⟩)⟩ := by
        cases width : kw.key j with
        | zero => simp [width] at byte
        | succ n =>
          rw [width, List.range_succ_eq_map] at byte
          exact (Option.some.inj byte).symm
      rw [first]
      exact .byte rfl mem (fit q valid) through
    · exact h i has

/-- The keys a place reads were judged in a state the operands before it leave,
which holds no more than `a`. -/
def KeysClean (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop :=
  ∃ s, FirstEvent.Restricts a s ∧ keyRejection c s p = none

theorem KeysClean.access (ok : accessRejection c a p = none) : KeysClean c a p :=
  ⟨a, .refl a, (Option.or_eq_none_iff.mp ok).2⟩

theorem KeysClean.formation (ok : formationRejection c a p = none) : KeysClean c a p := by
  unfold formationRejection at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  · exact .access (by assumption)

theorem KeysClean.back {s : AState Ty} (h : KeysClean c s p) (narrow : FirstEvent.Restricts a s) : KeysClean c a p := by
  obtain ⟨u, further, clean⟩ := h
  exact ⟨u, narrow.trans further, clean⟩

theorem no_part (h : accessRejection c a p = none) : namesPart p = false := by
  cases hn : namesPart p with
  | false => rfl
  | true => simp [accessRejection, placeRejection, hn] at h

/-- What a program's form gives of the keys and offsets an event's places are
resolved with (`programPlacesNamed`, `callsTyped`). -/
structure KeyInputs (c : Ctx Ty) (a : AState Ty) (e : Ev Ty) : Prop where
  order : directKeysOrdered c.tc c.body [] c.body.directKeys = true
  eager : e.offsetsEager c.tc c.body = true
  roots : ∀ q ∈ e.keyInputs c.body, (∃ x, q.root = .binding x) ∨ ∃ x, q.root = .constant x
  syms : ∀ i ∈ e.capturesIn c.body, ∀ x, c.body.syms.find? (·.1 == i) = some x → a.readable x.2 = true

/-- The first access of the resolution of `p`, where the place and its keys are
judged. -/
def ResolvesFirst (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop :=
  Fit c a p → KeysClean c a p → ∀ sa, (resolveAccesses kw c a p).head? = some sa → First c a sa

/-- The event supplies names for every direct key its places reach. The
judgment of the outer place's keys readies each of them in turn. -/
theorem KeyInputs.first {e : Ev Ty} (inputs : KeyInputs c a e) (checked : e.checksInputs c.body p)
    (plain : computedInputs c.body c.body.inlineOffsets p = []) : ResolvesFirst kw c a p := by
  rintro fit ⟨s, narrow, clean⟩ sa head
  have head : (resolveInputs kw c a p).head? = some sa := head
  rw [resolveInputs_plain plain] at head
  refine firstExpanded inputs.order
    (fun q => e.checksInputs c.body q ∧ keyRejection c s q = none ∧ Fit c a q)
    ⟨checked, clean, fit⟩ (fun _ h => h.2.2) ?_ head
  rintro r i q ⟨above, clean, _⟩ key defn
  obtain ⟨mem, below⟩ := Ev.checksInputs_step inputs.order above (written_sub key) defn
  have valid := key_direct_operand inputs.order clean key defn
  exact ⟨below, (Option.or_eq_none_iff.mp valid).2, narrow.back_place (FirstEvent.access valid).place, no_part valid,
    no_deref (directSteps inputs.order defn), inputs.roots q mem,
    fun _ hs j hj => inputs.syms j (Ev.input_capture mem hs hj)⟩

omit [DecidableEq Ty] in
/-- A place of an event but a later update argument's reaches no computed
offset. -/
theorem eager_place {tc : TypeCells Ty} {b : Body Ty} {e : Ev Ty} (eager : e.offsetsEager tc b = true)
    (mem : p ∈ e.places) (other : ∀ q f args ws, e ≠ .update q f args ws) :
    computedInputs b b.inlineOffsets p = [] := by
  apply List.isEmpty_iff.mp
  cases e with
  | update q f args ws => exact absurd rfl (other q f args ws)
  | formRange r q lo hi =>
    obtain rfl : p = q := List.mem_singleton.mp mem
    exact (Bool.and_eq_true_iff.mp eager).1
  | _ => exact List.all_eq_true.mp eager p (List.mem_append_left _ mem)

omit [DecidableEq Ty] in
/-- A place whose resolution makes no access goes through no reference
variable. -/
theorem through_none (h : resolveAccesses kw c a p = []) : holderOf c p = none := by
  cases through : holderOf c p with
  | none => rfl
  | some r => simp [resolveAccesses, resolveInputs, resolveWithKeys, through] at h

/-- The first access of a place's resolution and of an access at the place
after it. -/
theorem place_first (fit : Fit c a p) (keys : KeysClean c a p) (first : ResolvesFirst kw c a p)
    (owner : ∀ x, ownRoot c p = some x → x ∈ a.live)
    {kind : AccessKind} {mark : Bool} {locs : List (Loc Ty)} {rest : List (SAccess Ty)} (nw : kind ≠ .write)
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x ∧ kind = .read)
    (h : (resolveAccesses kw c a p ++ ⟨kind, locs, mark, some p, none⟩ :: rest).head? = some sa) : First c a sa := by
  rcases head_append h with h | ⟨none_, h⟩
  · exact first fit keys sa h
  · obtain rfl := Option.some.inj h
    exact .at_ nw (through_none none_) fit.parts (fun _ => owner) root

/-- The same of a place read by value. -/
theorem read_first (fit : Fit c a p) (keys : KeysClean c a p) (first : ResolvesFirst kw c a p)
    (owner : ∀ x, ownRoot c p = some x → x ∈ a.live)
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x ∧ AccessKind.read = .read)
    (h : (resolveAccesses kw c a p ++ valueRead kw c a p).head? = some sa) : First c a sa := by
  rcases valueRead_cases kw c a p with none_ | one
  · rw [none_, List.append_nil] at h
    exact first fit keys sa h
  · rw [one] at h
    exact place_first fit keys first owner (by simp) root h

/-! ### The operands of an event -/

/-- What an operand judged in the state `a` gives. -/
def Used (c : Ctx Ty) (a : AState Ty) : Leaf Ty → Prop
  | .lit _ => True
  | .use p sp => FirstEvent.Ready c a p ∧ namesPart p = false ∧ (sp = .move → consumeRejection c p = none) ∧
    KeysClean c a p

def UsedArg (c : Ctx Ty) (a : AState Ty) : Arg Ty → Prop
  | .own l => Used c a l
  | .ref p => FirstEvent.Ready c a p ∧ namesPart p = false ∧ KeysClean c a p

theorem Used.back {s : AState Ty} (r : FirstEvent.Restricts a s) {l : Leaf Ty} (h : Used c s l) : Used c a l := by
  cases l with
  | lit => trivial
  | use p sp => exact ⟨r.back h.1, h.2.1, h.2.2.1, h.2.2.2.back r⟩

theorem UsedArg.back {s : AState Ty} (r : FirstEvent.Restricts a s) {x : Arg Ty} (h : UsedArg c s x) :
    UsedArg c a x := by
  cases x with
  | own l => exact Used.back r h
  | ref p => exact ⟨r.back h.1, h.2.1, h.2.2.back r⟩

omit [DecidableEq Ty] in
/-- A fold that rejects nothing judged each operand in a state no wider than
its first. -/
theorem operands {α : Type} (G : AState Ty → α → Prop)
    (back : ∀ {a s x}, FirstEvent.Restricts a s → G s x → G a x) (step : FirstEvent.Acc Ty → α → FirstEvent.Acc Ty)
    (one : ∀ z x, FirstEvent.Restricts z.1 (step z x).1 ∧ ((step z x).2 = [] → z.2 = [] ∧ G z.1 x)) :
    ∀ (xs : List α) (z : FirstEvent.Acc Ty), (xs.foldl step z).2 = [] → z.2 = [] ∧ ∀ x ∈ xs, G z.1 x
  | [], z, h => ⟨h, by simp⟩
  | x :: xs, z, h => by
    obtain ⟨narrow, ok⟩ := one z x
    obtain ⟨here, rest⟩ := operands G back step one xs (step z x) h
    obtain ⟨clean, first⟩ := ok here
    refine ⟨clean, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact first
    · exact back narrow (rest y hy)

theorem leaf_used (z : FirstEvent.Acc Ty) (l : Leaf Ty) : FirstEvent.Restricts z.1 (FirstEvent.leafStep c z l).1 ∧
    ((FirstEvent.leafStep c z l).2 = [] → z.2 = [] ∧ Used c z.1 l) := by
  refine ⟨(FirstEvent.leaf c z l).1, fun h => ?_⟩
  obtain ⟨clean, ready⟩ := (FirstEvent.leaf c z l).2 h
  refine ⟨clean, ?_⟩
  cases l with
  | lit => trivial
  | use p sp =>
    have judged : (useLeaf c z.1 (.use p sp)).2 = [] := (List.append_eq_nil_iff.mp h).2
    cases ha : accessRejection c z.1 p with
    | some r => simp [useLeaf, ha] at judged
    | none =>
      refine ⟨ready p rfl, no_part ha, ?_, .access ha⟩
      rintro rfl
      cases hc : consumeRejection c p with
      | none => rfl
      | some r => simp [useLeaf, ha, hc] at judged

theorem leaves_used {ls : List (Leaf Ty)} (h : (useLeaves c a ls).2 = []) : ∀ l ∈ ls, Used c a l :=
  (operands (Used c) (fun r => Used.back r) (FirstEvent.leafStep c) leaf_used ls (a, []) h).2

theorem args_used {args : List (Arg Ty)} {ws : List (RPlace Ty)} {d : List String}
    (h : (callStep c a args ws d).2 = []) : ∀ x ∈ args, UsedArg c a x := by
  refine (operands (UsedArg c) (fun r => UsedArg.back r) (FirstEvent.argStep c) ?_ args (a, []) ?_).2
  · intro z x
    cases x with
    | own l => exact leaf_used z l
    | ref p =>
      refine ⟨(FirstEvent.argument c z (.ref p)).1, fun h => ?_⟩
      obtain ⟨clean, ready⟩ := (FirstEvent.argument c z (.ref p)).2 h
      have none_ : formationRejection c z.1 p = none := by
        simpa using (List.append_eq_nil_iff.mp h).2
      exact ⟨clean, ready p rfl, (RowPrefixReferencesProof.formation_checks none_).1, .formation none_⟩
  · unfold callStep at h
    exact (List.append_eq_nil_iff.mp h).1

/-- What a program's form gives of each place an event names
(`programPlacesNamed`, `callsTyped`). -/
structure Named (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop where
  direct : DirectSlots c p
  root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x
  syms : ∀ s ∈ p.steps, ∀ i ∈ s.syms, ∀ x, c.body.syms.find? (·.1 == i) = some x → a.readable x.2 = true
  keyed : ∀ i, .key i ∈ p.steps → ∀ x, c.body.keyVar? i = some x → KeyTyped c x

theorem Named.fit (n : Named c a p) (ready : placeReady c a p) (parts : namesPart p = false) : Fit c a p :=
  ⟨ready, parts, n.direct, n.root, n.syms⟩

theorem leaf_first {l : Leaf Ty} (used : Used c a l) (named : ∀ p sp, l = .use p sp → Named c a p)
    (first : ∀ p sp, l = .use p sp → ResolvesFirst kw c a p)
    (h : (leafAccesses kw c a l).head? = some sa) : First c a sa := by
  cases l with
  | lit => cases h
  | use p sp =>
    obtain ⟨ready, parts, consumes, keys⟩ := used
    have ahead := first p sp rfl
    have n := named p sp rfl
    have fit := n.fit ready.place parts
    cases sp with
    | bare => exact read_first fit keys ahead ready.2 (n.root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩) h
    | move =>
      refine place_first fit keys ahead ready.2 (by simp) (.inl ?_) h
      rcases n.root with root | ⟨x, hx⟩
      · exact root
      · have := consumes rfl
        simp [consumeRejection, ownRoot, hx] at this

theorem leaves_first {ls : List (Leaf Ty)} (used : ∀ l ∈ ls, Used c a l)
    (named : ∀ p sp, .use p sp ∈ ls → Named c a p) (first : ∀ p sp, .use p sp ∈ ls → ResolvesFirst kw c a p)
    (h : (ls.flatMap (leafAccesses kw c a)).head? = some sa) :
    First c a sa := by
  obtain ⟨l, mem, h⟩ := head_flatMap h
  exact leaf_first (used l mem) (fun p sp e => named p sp (e ▸ mem)) (fun p sp e => first p sp (e ▸ mem)) h

omit [DecidableEq Ty] in
theorem leaf_quiet {l : Leaf Ty} (h : leafAccesses kw c a l = []) : ∃ v, l = .lit v := by
  cases l with
  | lit v => exact ⟨v, rfl⟩
  | use p sp =>
    have pos := leaf_pos kw c a p sp
    rw [h] at pos
    cases pos

/-- Operands that make no access are literals, whose use changes nothing. -/
theorem leaves_quiet : ∀ {ls : List (Leaf Ty)} (z : FirstEvent.Acc Ty), ls.flatMap (leafAccesses kw c a) = [] →
    (ls.foldl (FirstEvent.leafStep c) z).1 = z.1
  | [], _, _ => rfl
  | l :: ls, z, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨one, rest⟩ := List.append_eq_nil_iff.mp h
    obtain ⟨v, rfl⟩ := leaf_quiet one
    exact leaves_quiet (FirstEvent.leafStep c z (.lit v)) rest

theorem writes_first {α : Type} {g : α → String} {xs : List α}
    (h : sa ∈ xs.map fun x => (⟨.write, [bindingLoc (g x)], false, none, none⟩ : SAccess Ty)) : First c a sa := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
  exact .write _

/-! ### The first access of an event -/

/-- The keys of an assignment's target are judged after its value's operands. -/
theorem assigned_keys {src : Src Ty} (clean : (evStep c a (.assign p src)).2 = []) : KeysClean c a p := by
  refine ⟨(useLeaves c a src.leaves).1, (FirstEvent.leaves c a src.leaves).1, ?_⟩
  simp only [evStep] at clean
  split at clean
  · simp at clean
  · rename_i judged
    split at judged
    · exact (Option.or_eq_none_iff.mp judged).2
    · exact judged

/-- The first access of an accepted event. -/
theorem first_of_event {prog : OwnProgram Ty} {fn k : Nat} {e : Ev Ty}
    (clean : (evStep c a e).2 = []) (typed : evTyped c.tc prog fn c.body e = true)
    (named : ∀ p ∈ e.places, Named c a p)
    (target : ∀ p f args ws, e = .update p f args ws → ∀ x, p.root ≠ .constant x)
    (inputs : KeyInputs c a e)
    (h : (evAccesses kw c a k e).head? = some sa) : First c a sa := by
  have kind : (∃ p f args ws, e = .update p f args ws) ∨ ∀ p f args ws, e ≠ .update p f args ws := by
    cases e <;> first | exact .inl ⟨_, _, _, _, rfl⟩ | exact .inr (fun _ _ _ _ h => by cases h)
  rcases kind with ⟨p, f, args, ws, rfl⟩ | other
  · have ok : accessRejection c a p = none := by
      simp only [evStep] at clean
      split at clean
      · simp at clean
      · assumption
    have n := named p (by simp [Ev.places])
    have ready := FirstEvent.access ok
    simp only [evAccesses, List.append_assoc, List.singleton_append] at h
    refine place_first (n.fit ready.place (no_part ok)) (.access ok)
      (inputs.first (Ev.checksInputs_start (List.mem_append_left _ (by simp [Ev.places])))
        (List.isEmpty_iff.mp inputs.eager)) ready.2 (by split <;> simp) (.inl ?_) h
    rcases n.root with root | ⟨x, hx⟩
    · exact root
    · exact absurd hx (target p f args ws rfl x)
  have firsts : ∀ {p : RPlace Ty}, p ∈ e.places → ResolvesFirst kw c a p := fun mem =>
    inputs.first (Ev.checksInputs_start (List.mem_append_left _ mem)) (eager_place inputs.eager mem other)
  have access : ∀ {p : RPlace Ty} {locs : List (Loc Ty)} {rest : List (SAccess Ty)}, p ∈ e.places →
      accessRejection c a p = none → (resolveAccesses kw c a p ++ ⟨.read, locs, false, some p, none⟩ :: rest).head? = some sa →
      First c a sa := by
    intro p locs rest mem ok h
    have ready := FirstEvent.access ok
    exact place_first ((named p mem).fit ready.place (no_part ok)) (.access ok) (firsts mem) ready.2 (by simp)
      ((named p mem).root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩) h
  have formed : ∀ {p : RPlace Ty}, p ∈ e.places → formationRejection c a p = none →
      (resolveAccesses kw c a p).head? = some sa → First c a sa := by
    intro p mem ok h
    exact firsts mem ((named p mem).fit (FirstEvent.formation ok).place
      (RowPrefixReferencesProof.formation_checks ok).1) (.formation ok) sa h
  have source : ∀ {ls : List (Leaf Ty)}, (∀ p sp, .use p sp ∈ ls → p ∈ e.places) → (useLeaves c a ls).2 = [] →
      (ls.flatMap (leafAccesses kw c a)).head? = some sa → First c a sa :=
    fun inside ok h => leaves_first (leaves_used ok) (fun p sp mem => named p (inside p sp mem))
      (fun p sp mem => firsts (inside p sp mem)) h
  have inSource : ∀ {s : Src Ty} {p : RPlace Ty} {sp : Spell}, .use p sp ∈ s.leaves → p ∈ s.places :=
    fun mem => List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  have single : ∀ {x : String}, ([⟨.write, [bindingLoc x], false, none, none⟩] : List (SAccess Ty)).head? = some sa →
      First c a sa := by
    intro x h
    obtain rfl := Option.some.inj h
    exact .write x
  cases e with
  | init x s =>
    rcases head_append h with h | ⟨_, h⟩
    · exact source (fun p sp mem => inSource mem) clean h
    · exact single h
  | assign p s =>
    obtain ⟨ok, ready⟩ := FirstEvent.assigned clean
    have parts : namesPart p = false := by
      simp only [evTyped, Bool.and_eq_true, Bool.not_eq_true'] at typed
      exact typed.1
    have n := named p List.mem_cons_self
    simp only [evAccesses, List.append_assoc] at h
    rcases head_append h with h | ⟨none_, h⟩
    · exact source (fun q sp mem => List.mem_cons_of_mem _ (inSource mem)) ok h
    have same : (useLeaves c a s.leaves).1 = a := leaves_quiet (a, []) none_
    rw [same] at h
    rcases head_append h with h | ⟨quiet, h⟩
    · exact firsts List.mem_cons_self (n.fit ready parts) (assigned_keys clean) sa h
    have through := through_none quiet
    cases judged : targetJudgment c a p with
    | displaces =>
      simp only [judged, List.cons_append, List.head?_cons, Option.some.injEq] at h
      subst h
      refine .at_ (by simp) through parts (fun _ x hx => ?_) (n.root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩)
      exact RowOwners.displaces_live judged hx
    | reinit x =>
      simp only [judged, List.nil_append, List.head?_cons, Option.some.injEq] at h
      subst h
      have eq : p = wholeOf x := by
        have whole := ExitPlaces.reinit_whole judged
        rcases p with ⟨r, steps⟩
        cases r <;> cases steps <;> simp [RPlace.wholeBinding] at whole
        rw [whole]
        rfl
      rw [eq]
      exact .whole x _
    | rejected r =>
      simp only [evStep, same, judged] at clean
      split at clean <;> simp at clean
  | update p f args ws => exact absurd rfl (other p f args ws)
  | swap p q =>
    simp only [evStep] at clean
    split at clean
    · simp at clean
    · simp at clean
    · rename_i hp hq
      have okp := swapOperandAccess hp
      have okq := swapOperandAccess hq
      have np := named p (by simp [Ev.places])
      have nq := named q (by simp [Ev.places])
      have rp := FirstEvent.access okp
      simp only [evAccesses, List.append_assoc] at h
      rcases head_append h with h | ⟨quiet, h⟩
      · exact firsts (by simp [Ev.places]) (np.fit rp.place (no_part okp)) (.access okp) sa h
      rcases head_append h with h | ⟨_, h⟩
      · exact firsts (by simp [Ev.places]) (nq.fit (FirstEvent.access okq).place (no_part okq)) (.access okq) sa h
      obtain rfl := Option.some.inj h
      exact .at_ (by simp) (through_none quiet) (no_part okp) (fun _ => rp.2)
        (np.root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩)
  | read p =>
    have ok : accessRejection c a p = none := by simpa [evStep] using clean
    have ready := FirstEvent.access ok
    have n := named p (by simp [Ev.places])
    exact read_first (n.fit ready.place (no_part ok)) (.access ok) (firsts (by simp [Ev.places])) ready.2
      (n.root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩) h
  | test p _ | branch p | handle _ p =>
    exact access (by simp [Ev.places]) (by simpa [evStep] using clean) h
  | decide p claim =>
    exact access (by simp [Ev.places]) (by simpa [evStep] using clean) h
  | atomicBegin x p g =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    have named_ : ∀ y ∈ g.named x p, y.2 ∈ (Ev.atomicBegin x p g).places := fun y hy => List.mem_map.mpr ⟨y, hy, rfl⟩
    have admitted : ∀ y ∈ g.named x p, accessRejection c a y.2 = none := List.filterMap_eq_nil_iff.mp clean.1
    simp only [evAccesses] at h
    cases eq : g.named x p with
    | nil => exact absurd (g.target_named x p) (by rw [eq]; exact List.not_mem_nil)
    | cons y ys =>
      have first : y ∈ g.named x p := by rw [eq]; exact List.mem_cons_self
      simp only [eq, List.flatMap_cons, List.append_assoc, List.cons_append] at h
      exact access (named_ y first) (admitted y first) h
  | formRef r p =>
    have ok : formationRejection c a p = none := by
      simp only [evStep, formRef] at clean
      split at clean
      · simp at clean
      · assumption
    rcases head_append h with h | ⟨_, h⟩
    · exact formed (by simp [Ev.places]) ok h
    · exact single h
  | formEntries r m keys i =>
    simp only [evStep] at clean
    split at clean
    · rename_i okm okk
      simp only [evAccesses, List.append_assoc] at h
      rcases head_append h with h | ⟨_, h⟩
      · exact formed (by simp [Ev.places]) okm h
      have ready := FirstEvent.formation okk
      have n := named keys (by simp [Ev.places])
      exact place_first (n.fit ready.place (RowPrefixReferencesProof.formation_checks okk).1) (.formation okk)
        (firsts (by simp [Ev.places])) ready.2 (by simp)
        (n.root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩) h
    · simp at clean
    · simp at clean
  | formRange r b lo hi =>
    simp only [evAccesses] at h
    cases ht : c.body.placeTy c.tc b with
    | none => simp [ht] at h
    | some t =>
      simp only [ht] at h
      rcases head_append h with h | ⟨_, h⟩
      · have ok : formationRejection c a (b.extend [.range t lo hi]) = none := by
          simp only [evStep, formRange, ht, formRef] at clean
          split at clean
          · simp at clean
          · assumption
        have n := named b (by simp [Ev.places])
        have shape : stepsTyped c.tc c.body (b.extend [.range t lo hi]) = true := by
          simp only [evTyped, ht] at typed
          split at typed
          · rename_i t' tb _ eq
            obtain rfl := Option.some.inj eq
            exact (Bool.and_eq_true_iff.mp typed).1
          · cases typed
        have checked : (Ev.formRange r b lo hi).checksInputs c.body (b.extend [.range t lo hi]) := by
          have base : (Ev.formRange r b lo hi).checksInputs c.body b :=
            Ev.checksInputs_start (List.mem_append_left _ (by simp [Ev.places]))
          intro q hq
          exact base (by simpa [RPlace.keyInputs, RPlace.extend] using hq)
        have plain : computedInputs c.body c.body.inlineOffsets (b.extend [.range t lo hi]) = [] := by
          have eager : ((c.body.placeTy c.tc b).all fun t =>
              (computedInputs c.body c.body.inlineOffsets (b.extend [.range t lo hi])).isEmpty) = true :=
            (Bool.and_eq_true_iff.mp inputs.eager).2
          rw [ht, Option.all_some] at eager
          exact List.isEmpty_iff.mp eager
        refine inputs.first checked plain ⟨(FirstEvent.formation ok).place,
          (RowPrefixReferencesProof.formation_checks ok).1, no_deref shape, n.root, ?_⟩ (.formation ok) sa h
        intro s hs i hi'
        rcases List.mem_append.mp hs with hs | hs
        · exact n.syms s hs i hi'
        · rw [List.mem_singleton.mp hs] at hi'
          exact inputs.syms i (List.mem_append_left _ (List.mem_append_right _ hi'))
      · exact single h
  | selectRef p v bs =>
    have ok : accessRejection c a p = none := by
      simp only [evStep] at clean
      split at clean
      · simp at clean
      · assumption
    have ready := FirstEvent.access ok
    rcases head_append h with h | ⟨_, h⟩
    · exact firsts (by simp [Ev.places]) ((named p (by simp [Ev.places])).fit ready.place (no_part ok)) (.access ok) sa h
    · exact writes_first (List.mem_of_mem_head? (Option.mem_def.mpr h))
  | select l v bs cov =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    have used : Used c a l := (leaf_used (a, []) l).2 (by simpa [FirstEvent.leafStep] using clean.1) |>.2
    simp only [evAccesses, List.append_assoc] at h
    rcases head_append h with h | ⟨_, h⟩
    · exact leaf_first used (fun p sp e => named p (by subst e; simp [Ev.places]))
        (fun p sp e => firsts (by subst e; simp [Ev.places])) h
    · rcases head_append h with h | ⟨_, h⟩
      · exact writes_first (List.mem_of_mem_head? (Option.mem_def.mpr h))
      · split at h
        · exact writes_first (g := coverName k) (List.mem_of_mem_head? (by simpa using h))
        · cases h
  | destructure l bs cov =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    have used : Used c a l := (leaf_used (a, []) l).2 (by simpa [FirstEvent.leafStep] using clean.1) |>.2
    simp only [evAccesses, List.append_assoc] at h
    rcases head_append h with h | ⟨_, h⟩
    · exact leaf_first used (fun p sp e => named p (by subst e; simp [Ev.places]))
        (fun p sp e => firsts (by subst e; simp [Ev.places])) h
    · rcases head_append h with h | ⟨_, h⟩
      · exact writes_first (List.mem_of_mem_head? (Option.mem_def.mpr h))
      · split at h
        · exact writes_first (g := coverName k) (List.mem_of_mem_head? (by simpa using h))
        · cases h
  | call f args ws d tail =>
    have used := args_used clean
    obtain ⟨x, mem, h⟩ := head_flatMap h
    cases x with
    | own l =>
      have inside : ∀ p sp, l = .use p sp → p ∈ (Ev.call f args ws d tail).places := by
        intro p sp e
        subst e
        exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)
      exact leaf_first (used _ mem) (fun p sp e => named p (inside p sp e)) (fun p sp e => firsts (inside p sp e)) h
    | ref p =>
      obtain ⟨ready, parts, keys⟩ := used _ mem
      have inside : p ∈ (Ev.call f args ws d tail).places :=
        List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)
      exact firsts inside ((named p inside).fit ready.place parts) keys sa h
  | ret s r =>
    refine source (ls := s.flatMap Src.leaves) (fun p sp mem => ?_) ?_ (by simpa only [evAccesses] using h)
    · exact List.mem_append_left _ (Src.mem_places.mpr (List.mem_filterMap.mpr ⟨_, mem, rfl⟩))
    · cases r with
      | none => exact clean
      | some r => simp [evStep] at clean
  | pop b x =>
    have ok : accessRejection c a b = none := by
      simp only [evStep, popStep] at clean
      split at clean
      · simp at clean
      · assumption
    have n := named b (by simp [Ev.places])
    have ready := FirstEvent.access ok
    simp only [evAccesses, wordRead] at h
    have word : .deref ∉ ([.measure Layout.len] : List (StepR Ty)) := by simp
    rcases head_append h with h | ⟨quiet, h⟩
    · exact firsts (by simp [Ev.places]) (n.fit ready.place (no_part ok)) (.access ok) sa h
    obtain rfl := Option.some.inj h
    refine .at_ (by simp) (by rw [FirstEvent.holder_extend _ _ _ word]; exact through_none quiet) ?_
      (fun _ x hx => ready.2 x (by rwa [FirstEvent.owner_extend _ _ _ word] at hx))
      (n.root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩)
    have parts := no_part ok
    unfold namesPart at parts ⊢
    simp only [RPlace.extend, List.any_append, parts, List.any_cons, List.any_nil, Bool.or_false]
  | share x s t =>
    exact source (fun p sp mem => inSource mem) clean h
  | close => exact single h
  | start f args x =>
    exact source (fun p sp mem => List.mem_filterMap.mpr ⟨_, mem, rfl⟩) clean h
  | storeRef | scopeExit | join | joinOne | input | atomicEnd => cases h

/-! ### The first access of a node -/

/-- An event that makes no access and has events after it, none of them an
exit's, changes no part of the state. -/
theorem quiet_step {k : Nat} {e : Ev Ty} (h : evAccesses kw c a k e = []) (goes : e.endsStep = false)
    (tail : e.isTailCall = false) : (evStep c a e).1 = a := by
  cases e with
  | formRange r b lo hi =>
    simp only [evAccesses] at h
    cases ht : c.body.placeTy c.tc b with
    | none => simp [evStep, formRange, ht]
    | some t => simp [ht] at h
  | selectRef p v bs =>
    simp only [evAccesses, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
    obtain ⟨_, rfl⟩ := h
    simp only [evStep]
    split <;> rfl
  | select l v bs cov =>
    simp only [evAccesses, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
    obtain ⟨⟨quiet, rfl⟩, _⟩ := h
    obtain ⟨w, rfl⟩ := leaf_quiet quiet
    rfl
  | destructure l bs cov =>
    simp only [evAccesses, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
    obtain ⟨⟨quiet, rfl⟩, _⟩ := h
    obtain ⟨w, rfl⟩ := leaf_quiet quiet
    rfl
  | storeRef => rfl
  | call f args ws d again => cases again <;> simp [Ev.endsStep, Ev.isTailCall] at goes tail
  | read => rfl
  | init | assign | swap | formRef | formEntries | pop | decide => simp [evAccesses] at h
  | _ => simp [Ev.endsStep] at goes

omit [DecidableEq Ty] in
theorem ends_rest {e : Ev Ty} {es : List (Ev Ty)} (h : tailCallEnds (e :: es) = true) (no : e.isTailCall = false) :
    tailCallEnds es = true := (RowOperands.tailCallEnds_cons no es).symm.trans h

theorem exits_quiet : ∀ (es : List (Ev Ty)) (a : AState Ty) (k : Nat), (∀ e ∈ es, e.isScopeExit = true) →
    nodeAccessesFrom kw c k a es = []
  | [], _, _, _ => rfl
  | e :: es, a, k, h => by
    have one := h e List.mem_cons_self
    cases e <;> try contradiction
    rw [nodeAccessesFrom, exits_quiet es _ _ fun e he => h e (List.mem_cons_of_mem _ he)]
    rfl

/-- The first access of a node is an event's, judged in the state on entry to
the node, and no event before it makes one. -/
theorem first_event : ∀ (es : List (Ev Ty)) (k : Nat), (nodeAccessesFrom kw c k a es).head? = some sa →
    (es.dropLast.all fun e => !e.endsStep) = true → tailCallEnds es = true →
    ∃ pre e post i, es = pre ++ e :: post ∧ pre.foldl (fun s e => (evStep c s e).1) a = a ∧
      (evAccesses kw c a i e).head? = some sa ∧ nodeAccessesFrom kw c k a pre = [] ∧ i = k + pre.length
  | [], _, h, _, _ => by cases h
  | e :: es, k, h, goes, ends => by
    rw [nodeAccessesFrom] at h
    rcases head_append h with h | ⟨quiet, h⟩
    · exact ⟨[], e, es, k, rfl, rfl, h, rfl, rfl⟩
    cases es with
    | nil => cases h
    | cons x es =>
      simp only [List.dropLast_cons_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at goes
      cases tail : e.isTailCall with
      | true =>
        rw [exits_quiet (x :: es) _ _ (RowOperands.tail_split tail [] ends).2] at h
        cases h
      | false =>
        have same := quiet_step quiet goes.1 tail
        rw [same] at h
        obtain ⟨pre, y, post, i, eq, fold, here, none_, index⟩ :=
          first_event (x :: es) (k + 1) h goes.2 (ends_rest ends tail)
        exact ⟨e :: pre, y, post, i, by rw [eq]; rfl, by rw [List.foldl_cons, same]; exact fold, here,
          by rw [nodeAccessesFrom, quiet, same, none_]; rfl, by rw [index, List.length_cons]; omega⟩

end Static

end FirstAccess

/-! ## The theorem -/

/-- OWN-1, OWN-17 and REF-2: in a realized run whose rows attempt what
their nodes do, no row of a running frame is stuck at its first access. It is the part of `RowStopsExcluded` (`RowStops.lean`)
that the frame invariant alone gives. -/
def FirstAccessesDefined : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P), R.premises m → R.RowsAttemptTheirNode →
    programPlacesNamed R.tc R.pr R.prog = true →
    R.Running m s st f → (Code.rowAt R.code f.point f.act).StartsDefined st.reach m.store

namespace FirstAccess

section Run
variable {P : Type} {r : StrandReach} {row : Row P} {s : Store} {acc : Access} {v : Option Held}

/-- An access whose place is there, that the strand may make, and whose value
can be stored, goes on. -/
theorem advance (starts : row.attempt r = .access acc v) (plain : acc.claim = false)
    (there : s.placeExists acc.place = true) (full : acc.kind ≠ .write → s.holds acc.place = true)
    (reads : acc.kind = .read → acc.admitted r.holding = true)
    (writes : acc.kind ≠ .read → acc.admitted r.writeHolding = true)
    (put : acc.kind = .write → ∀ x, v = some x → ∃ t, s.put acc.place (some x) = some t) :
    ∃ added next t, RowAdvance r row s acc added next t := by
  have defined : ∀ holding, acc.admitted holding = true → acc.defined s holding = true := by
    intro holding root
    have held : (acc.kind == .write || s.holds acc.place) = true := by
      by_cases w : acc.kind = .write
      · simp [w]
      · simp [full w]
    simp [Access.defined, there, held, root]
  cases row with
  | read p k =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (full (by simp))
    exact ⟨_, _, _, .read rfl (defined _ (reads rfl)) hx⟩
  | consume p k mark =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    have holds := full (by simp)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp holds
    obtain ⟨t, ht⟩ := put_none holds
    exact ⟨_, _, _, .consume rfl (defined _ (writes (by simp))) hx ht⟩
  | write p x next =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, value⟩ := starts
    obtain ⟨t, ht⟩ := put rfl x value.symm
    exact ⟨_, _, t, .write rfl (defined _ (writes (by simp))) ht⟩
  | claim p u k =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    cases plain
  | outside => cases starts
  | finish => cases starts

/-- An access at a place that is there, and that its root admits, goes on. -/
theorem goes_on (starts : row.attempt r = .access acc v) (plain : acc.claim = false)
    (there : s.placeExists acc.place = true) (full : acc.kind ≠ .write → s.holds acc.place = true)
    (whole : acc.kind = .write → acc.place.path = [])
    (admits : (∃ a x, acc.place.root = .binding a x) ∨ ∃ x, acc.place.root = .constant x ∧ acc.kind = .read) :
    ∃ added next t, RowAdvance r row s acc added next t := by
  have may : ∀ holding, acc.admitted holding = true := by
    intro holding
    unfold Access.admitted
    rcases admits with ⟨a, x, e⟩ | ⟨x, e, k⟩ <;> simp [*]
  exact advance starts plain there full (fun _ => may _) (fun _ => may _) fun w x _ =>
    ⟨s.setRoot acc.place.root (some x), by simp only [Store.put, whole w]⟩

/-- A binding of an activation that exists is a place. -/
theorem binding_there {act : ActId} (alive : act ∈ s.acts) (x : String) :
    s.placeExists (Place.binding act x) = true := by
  simp [Store.placeExists, Store.rootExists, Place.binding, alive]

end Run

end FirstAccess

/-! ## The accesses of a row executed partway -/

namespace RowPart

open FirstAccess PlaceReads

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty}

/-- What an event's first access reads of the store at the cut, where the
analysis's state before the event is `a`: the activation exists, each live
binding holds a value of its type's shape, and each reference variable `a`
holds valid holds a reference. -/
structure Ready (d : RowPart C P Ty) (a : AState Ty) : Prop where
  active : d.f.act ∈ d.store.acts
  live : liveFit d.R.tc d.store d.b d.f.act [] a = true
  own : ∀ x ∈ a.live, d.b.isOwn x = true
  held : ∀ x, FirstEvent.Valid a.holders x → (d.store.root? (.binding d.f.act x)).isSome = true

/-- A running frame's activation exists at every cut of its row. -/
theorem active (d : RowPart C P Ty) :
    d.f.act ∈ d.store.acts := by
  rw [d.acts]
  obtain ⟨_, _, found, _, _, _, stack⟩ := d.running
  exact HostLands.frames_live d.reached (List.mem_of_find?_eq_some found) d.f (by rw [stack]; exact List.mem_cons_self)

/-- What the store holds at a boundary readies the next event. -/
theorem Boundary.ready {pre : List (Ev Ty)} (h : d.Boundary pre)
    (inside : pre <+: d.node.evs) : d.Ready (d.after pre) where
  active := d.active
  live := h.live
  own := (d.inv inside).own
  held := fun x ⟨g, found, valid⟩ => by
    obtain ⟨w, selected, _⟩ := h.held g (List.mem_of_find?_eq_some found) valid
    have name : g.name = x := by simpa using List.find?_some found
    rw [← name, (selectedIn_iff.mp selected).1]
    rfl

/-- An access of a whole binding goes on where the activation exists and the
binding holds what the access reads. -/
theorem binding_defined (active : d.f.act ∈ d.store.acts) {acc : Access} {value : Option Held}
    (starts : d.row.attempt d.st.reach = .access acc value) (plain : acc.claim = false) {x : String}
    (there : acc.place = Place.binding d.f.act x)
    (full : acc.kind ≠ .write → d.store.holds (Place.binding d.f.act x) = true) :
    ∃ added next t, RowAdvance d.st.reach d.row d.store acc added next t := by
  refine goes_on starts plain ?_ (fun nw => ?_) (fun _ => ?_) (.inl ⟨d.f.act, x, ?_⟩)
  · rw [there]; exact binding_there active _
  · rw [there]; exact full nw
  · rw [there]; rfl
  · rw [there]; rfl

/-- What a program's form gives of the places and captured values an event of a
node names, in the analysis's state before the event. -/
theorem named_of {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {a : AState Ty} (named : programPlacesNamed tc pr prog = true) (calls : callsTyped tc prog = true)
    (body : prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (ins : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a)) {pre post : List (Ev Ty)} {e : Ev Ty}
    (split : node.evs = pre ++ e :: post) :
    (∀ p ∈ e.places, Named (ctxAt tc (pr fn) b j) (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) a) p) ∧
      ∀ i ∈ e.captures, ∀ x, b.syms.find? (·.1 == i) = some x →
        (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) a).readable x.2 = true := by
  have mem : e ∈ node.evs := by rw [split]; simp
  have typed := callsTyped_at calls body (List.mem_of_getElem? atNode) mem
  have names := RowOwners.evs_check _ named body atNode ins split
  simp only [Bool.and_eq_true, List.all_eq_true] at names
  obtain ⟨⟨⟨roots, captured⟩, _⟩, _⟩ := names
  have held : ∀ i ∈ e.captures, ∀ x, b.syms.find? (·.1 == i) = some x →
      (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) a).readable x.2 = true := by
    intro i hi x hx
    have := captured i (List.mem_append_left _ hi)
    rw [hx] at this
    simp only [Option.all_some] at this
    exact this
  refine ⟨fun p hp => ⟨no_deref (c := ctxAt tc (pr fn) b j) (typed.2.1 p hp), ?_, ?_, ?_⟩, held⟩
  · have := roots p (List.mem_append_left _ (List.mem_append_left _ hp))
    split at this
    · rename_i x hx
      exact .inl ⟨x, hx⟩
    · rename_i x hx
      exact .inr ⟨x, hx⟩
    · cases this
  · intro q hq i hi
    exact held i (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨p, List.mem_append_left _ hp, List.mem_flatMap.mpr ⟨q, hq, hi⟩⟩))
  · intro i hi x var
    have keys := keysTyped_at calls body (List.mem_of_getElem? atNode) mem (List.mem_append_left _ hp)
    exact keysTyped_saved keys hi var

/-- What a program's form gives of the keys and offsets of the same event. -/
theorem inputs_of {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {a : AState Ty} (named : programPlacesNamed tc pr prog = true) (calls : callsTyped tc prog = true)
    (body : prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (ins : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a)) {pre post : List (Ev Ty)} {e : Ev Ty}
    (split : node.evs = pre ++ e :: post) :
    KeyInputs (ctxAt tc (pr fn) b j) (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) a) e := by
  have mem : e ∈ node.evs := by rw [split]; simp
  have names := RowOwners.evs_check _ named body atNode ins split
  simp only [Bool.and_eq_true, List.all_eq_true] at names
  obtain ⟨⟨⟨roots, captured⟩, _⟩, _⟩ := names
  refine ⟨callsTyped_origins calls body, callsTyped_eager calls body (List.mem_of_getElem? atNode) mem, ?_, ?_⟩
  · intro q hq
    have h := roots q (List.mem_append_right _ hq)
    split at h
    · exact .inl ⟨_, ‹_›⟩
    · exact .inr ⟨_, ‹_›⟩
    · cases h
  · intro i hi x found
    have h := captured i hi
    rw [show b.syms.find? (·.1 == i) = some x from found, Option.all_some] at h
    exact h

/-- The same of an event of the row's node. -/
theorem named_at (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) {pre post : List (Ev Ty)} {e : Ev Ty}
    (split : d.node.evs = pre ++ e :: post) :
    (∀ p ∈ e.places, Named d.context (d.after pre) p) ∧
      ∀ i ∈ e.captures, ∀ x, d.b.syms.find? (·.1 == i) = some x → (d.after pre).readable x.2 = true :=
  named_of named d.reached.1.2.2.2.1 d.body d.atNode (Realized.ins_of_stateAt d.body d.state) split

/-- When the literal slice of an owned array supplies the first read,
the byte itself is the attempted access. The slice has no holder. -/
theorem direct_first_advance {pre : List (Ev Ty)} (ready : d.Ready (d.after pre))
    {p : RPlace Ty} {i : Sym} (defn : (i,p) ∈ d.b.directKeys)
    (fit : Fit d.context (d.after pre) p) (through : holderOf d.context p = none)
    {acc : Access} {v : Option Held} {n : Nat} {ls : List (Loc Ty)} {prior : List RowEvent}
    (starts : d.row.attempt d.st.reach = .access acc v) (plain : acc.claim = false)
    (kind : acc.kind = .read)
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store
      (d.R.rootTy d.st.frames d.store) d.f.act prior acc
      ⟨.read,ls,false,none,some (.key ⟨none,i,some n⟩)⟩ = true) :
    ∃ added next t, RowAdvance d.st.reach d.row d.store acc added next t := by
  have law : LawfulCells d.R.tc := d.reached.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have order := callsTyped_origins d.reached.1.2.2.2.1 d.body
  have nonempty : p.steps ≠ [] := by
    have key := direct_forms_range order defn
    intro empty
    simp [RPlace.formsRange, empty] at key
  have decl : ∀ x t, d.R.rootTy d.st.frames d.store (.binding d.f.act x) = some t →
      d.b.decl? x = some (t,.own) := by
    intro x t ty
    obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
    rw [stack] at ty
    exact decl_of_type d.point d.body ty
  have ground : Ground d.context d.store (d.R.rootTy d.st.frames d.store) d.f.act
      (boundSoFar d.f.act prior) [] acc.place p := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro x t _ ty
      simp [context, ctxAt, Body.isOwn, decl x t ty]
    · intro x own
      exact root_good rfl fun t ty => ⟨binding_there ready.active _,
        live_fit ready.live (fit.ready.2 x own nonempty) (decl x t ty)⟩
    · intro x _
      exact root_good rfl fun t ty => ⟨rfl, d.constant_fit ty⟩
    · simp [through]
    · simp [through]
    · intro e he j hj y hy
      refine ⟨binding_there ready.active _,?_⟩
      rcases Bool.or_eq_true_iff.mp (fit.syms e he j hj y hy) with live | valid
      · have mem := List.contains_iff_mem.mp live
        obtain ⟨_,own⟩ := own_decl (ready.own y.2 mem)
        exact holds_of_holdsFitExcept_nil (live_fit ready.live mem own)
      · obtain ⟨g,find,ok⟩ := any_witness valid
        obtain ⟨w,atRoot⟩ := Option.isSome_iff_exists.mp (ready.held _ ⟨g,find,Option.isNone_iff_eq_none.mp ok⟩)
        simp [Store.holds, Store.get?, Place.binding, atRoot]
  have sibs : SibsO (RowOperands.startSel d.context
      (formationStore d.m.store d.store d.f.act p.root) d.f.act (boundSoFar d.f.act prior) p) := by
    rcases fit.root with ⟨x,h⟩ | ⟨x,h⟩ <;> simp [RowOperands.startSel, through, h, rootSel, SibsO]
  obtain ⟨origin,exist,full⟩ := direct_key_there law order defn sibs ground (by simp) fit.parts fit.root held
  refine goes_on starts plain exist (fun _ => full) (by simp [kind]) ?_
  rcases origin with ⟨x,h⟩ | ⟨x,_,h⟩ | ⟨x,_,hx,_⟩
  · exact .inl ⟨_,_,h⟩
  · exact .inr ⟨x,h,kind⟩
  · simp [through] at hx

/-- Where the row has made the accesses of the events `pre`, and the store
readies the next event, that event's first access is defined. -/
theorem first_defined (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) {pre post : List (Ev Ty)} {e : Ev Ty}
    (split : d.node.evs = pre ++ e :: post) (at_ : d.At pre)
    (some_ : evAccesses d.widths d.context (d.after pre) pre.length e ≠ []) (ready : d.Ready (d.after pre)) :
    d.row.StartsDefined d.st.reach d.store := by
  have law : LawfulCells d.R.tc := d.reached.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have live := ready.live
  unfold Row.StartsDefined
  cases starts : d.row.attempt d.st.reach with
  | finish => trivial
  | outside why => exact d.outside starts
  | access acc value =>
    obtain ⟨sa, marked, index, matched, held, _⟩ := d.next starts
    have head : (evAccesses d.widths d.context (d.after pre) pre.length e).head? = some sa := by
      rw [split, at_.2] at index
      unfold nodeAccesses at index
      rw [nodeAccessesFrom_append, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, nodeAccessesFrom,
        Nat.zero_add] at index
      cases inside : evAccesses d.widths d.context (d.after pre) pre.length e with
      | nil => exact absurd inside some_
      | cons x xs =>
        unfold after at inside
        rw [inside] at index
        simpa using index
    have kind : acc.kind = sa.kind := (matched_kind matched).1
    have live_holds : ∀ {x : String}, x ∈ (d.after pre).live → d.store.holds (Place.binding d.f.act x) = true := by
      intro x hx
      obtain ⟨t, decl⟩ := own_decl (ready.own x hx)
      exact holds_of_holdsFitExcept_nil (live_fit live hx decl)
    have mem : e ∈ d.node.evs := by rw [split]; simp
    have typed := callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atNode) mem
    have cover := d.reached.1.2.2.2.2.2.1
    unfold rowsCover at cover
    have rows := RowOwners.evs_check _ (Bool.and_eq_true_iff.mp cover).2 d.body d.atNode (Realized.ins_of_stateAt d.body d.state) split
    have places := (named_at named split).1
    have inputs : KeyInputs d.context (d.after pre) e :=
      inputs_of named d.reached.1.2.2.2.1 d.body d.atNode (Realized.ins_of_stateAt d.body d.state) split
    have shape : First d.context (d.after pre) sa := by
      refine first_of_event (prog := d.R.prog) (fn := d.fn) (d.clean split) typed.1 places
        (fun p f args ws eq x hx => ?_) inputs head
      subst eq
      obtain ⟨root, steps⟩ := p
      subst hx
      have under := (Bool.and_eq_true_iff.mp rows).2
      have path : ∀ a : AState Ty, resolve a ⟨.constant x, steps⟩ = [.path ⟨.constant x, steps⟩] := by
        intro a
        cases steps <;> rfl
      simp only [path] at under
      simp [underRow, Loc.root] at under
    have plain : acc.claim = false := unclaimed marked (first_plain head)
    have bound : ∀ {x : String}, acc.place = Place.binding d.f.act x →
        (acc.kind ≠ .write → d.store.holds (Place.binding d.f.act x) = true) →
        ∃ added next t, RowAdvance d.st.reach d.row d.store acc added next t :=
      fun there full => binding_defined ready.active starts plain there full
    cases shape with
    | write x => exact bound (at_binding matched rfl) (fun nw => absurd kind nw)
    | whole x locs =>
      refine bound (x := x) ?_ (fun nw => absurd kind nw)
      simp only [accessHeld] at held
      split at held
      · rename_i sel fresh
        have eq : sel = .one (Place.binding d.f.act x) := by
          simpa [RowEdit.fresh, resolvePlaceWith, wholeOf, rootSel, eq_comm] using fresh
        subst eq
        exact List.mem_singleton.mp (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).1)
      · cases held
    | @held x _ valid =>
      refine bound (at_binding matched rfl) (fun _ => ?_)
      obtain ⟨v, root⟩ := Option.isSome_iff_exists.mp (ready.held x valid)
      simp [Store.holds, Store.get?, Place.binding, root]
    | live alive => exact bound (at_binding matched rfl) (fun _ => live_holds alive)
    | byte _ defn fit through => exact direct_first_advance ready defn fit through starts plain kind held
    | @at_ kind' locs mark p nw through parts owner root =>
      have nw' : acc.kind ≠ .write := by rw [kind]; exact nw
      simp only [accessHeld] at held
      split at held
      · rename_i sel fresh
        have held := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1
        have inside : acc.place ∈ sel.places := List.contains_iff_mem.mp held.1
        rcases root with ⟨x, hx⟩ | ⟨x, hx, rd⟩
        · have there := place_there law rfl (K := fun r => r = .binding d.f.act x) (gone := []) (by simp) rfl parts
            (fun z start plain => ?_) (fun at_ _ get => under_root (by
              rw [show acc.place.root = .binding d.f.act x from at_]; exact binding_there ready.active x) get)
            fresh inside held.2
          · exact goes_on starts plain there.2.1 (fun _ => there.2.2.1) (fun w => absurd w nw')
              (.inl ⟨d.f.act, x, there.1⟩)
          · have start := start_root through start
            rw [hx] at start
            have plain : .deref ∉ p.steps := by rwa [written_none through] at plain
            obtain rfl : Sel.one (Place.binding d.f.act x) = z := Option.some.inj start
            refine ⟨fun q hq => by rw [List.mem_singleton.mp hq]; rfl, fun q hq _ _ => ?_⟩
            rw [List.mem_singleton.mp hq]
            refine .inl (root_good rfl fun u ty => ?_)
            have ty : d.R.rootTy d.st.frames d.store (.binding d.f.act x) = some u := ty
            obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
            rw [stack] at ty
            have decl := decl_of_type d.point d.body ty
            have own : ownRoot d.context p = some x := by
              simp [ownRoot, hx, context, ctxAt, Body.isOwn, decl, plain]
            exact ⟨binding_there ready.active _, live_fit live (owner plain x own) decl⟩
        · have there := place_there law rfl (K := fun r => r = .constant x) (gone := []) (by simp) rfl parts
            (fun z start _ => ?_) (fun at_ _ get => under_root (by
              rw [show acc.place.root = .constant x from at_]; rfl) get) fresh inside held.2
          · exact goes_on starts plain there.2.1 (fun _ => there.2.2.1) (fun w => absurd w nw')
              (.inr ⟨x, there.1, kind.trans rd⟩)
          · have start := start_root through start
            rw [hx] at start
            obtain rfl : Sel.one ⟨.constant x, []⟩ = z := Option.some.inj start
            refine ⟨fun q hq => by rw [List.mem_singleton.mp hq], fun q hq _ _ => ?_⟩
            rw [List.mem_singleton.mp hq]
            refine .inl (root_good rfl fun u ty => ?_)
            have ty : d.R.rootTy d.st.frames d.store (.constant x) = some u := ty
            exact ⟨rfl, d.constant_fit ty⟩
      · cases held

/-- The same given what the store holds at the boundary. -/
theorem first_at_boundary
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    {pre post : List (Ev Ty)} {e : Ev Ty} (split : d.node.evs = pre ++ e :: post) (at_ : d.At pre)
    (some_ : evAccesses d.widths d.context (d.after pre) pre.length e ≠ []) (boundary : d.Boundary pre) :
    d.row.StartsDefined d.st.reach d.store := by
  exact first_defined named split at_ some_ (boundary.ready at_.1)

/-- A reference variable valid on entry to the node holds a reference in the
store the row starts from. -/
theorem holder_at_start (d : RowPart C P Ty) {x : String} (valid : FirstEvent.Valid d.input.holders x) :
    ∃ v, d.m.store.root? (.binding d.f.act x) = some v := by
  obtain ⟨g, found, ok⟩ := valid
  obtain ⟨v, _, root, _⟩ := holder_of_frameAgrees d.agrees (List.mem_of_find?_eq_some found) ok
  have name : g.name = x := by simpa using List.find?_some found
  exact ⟨v, name ▸ root⟩

/-- A row that has made no access goes on. -/
theorem start_defined (d : RowPart C P Ty)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) (none_ : d.made = 0) :
    d.row.StartsDefined d.st.reach d.store := by
  have start : d.m.store = d.store ∧ [] = d.events :=
    RowPrefix.same_cut d.f.point .entry d.path (show 0 = d.made from none_.symm)
  have formed := d.formed
  unfold nodeFormed at formed
  simp only [Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨goes, _⟩, ends⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, owned⟩ := formed
  cases starts : d.row.attempt d.st.reach with
  | finish => simp only [Row.StartsDefined, starts]
  | outside why => simpa only [Row.StartsDefined, starts] using d.outside starts
  | access acc value =>
    obtain ⟨sa, _, index, _⟩ := d.next starts
    rw [none_, ← List.head?_eq_getElem?] at index
    obtain ⟨pre, e, post, k, split, fold, head, quiet, count⟩ := first_event d.node.evs 0 index goes ends
    rw [Nat.zero_add] at count
    subst count
    have same : d.after pre = d.input := fold
    refine first_defined named split ⟨⟨_, split.symm⟩, ?_⟩ ?_ ?_
    · rw [none_]
      unfold nodeAccesses
      rw [quiet]
      rfl
    · rw [same]
      intro e
      rw [e] at head
      cases head
    · rw [same]
      have agree := d.agrees
      have live := agree
      unfold frameAgrees fitsIn at live
      simp only [Bool.and_eq_true] at live
      exact {
        active := d.active
        live := start.1 ▸ live.1.1.1.1
        own := fun x hx => List.all_eq_true.mp owned x hx
        held := fun x valid => by
          obtain ⟨v, root⟩ := d.holder_at_start valid
          rw [← start.1, root]
          rfl }

end RowPart

theorem firstAccessesDefined : FirstAccessesDefined := by
  intro C P Ty _ _ R m s st f premises attempt named run
  have reached := SeqRun.reached_of_premises premises
  obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of reached run
  exact (RowPart.ofPrefix reached attempt run point body atNode state .entry).start_defined named rfl

end Kernel

namespace Kernel

namespace RowStops

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Wherever a row is cut, what it does next is defined, given the two
statements on rows. -/
theorem part_goes (boundaries : PartBoundariesHold) (later : LaterAccessesDefined)
    (d : RowPart C P Ty) (headers : d.R.HeadersMatchTheirStatements)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true) : d.row.StartsDefined d.st.reach d.store := by
  rcases Nat.eq_zero_or_pos d.made with none_ | _
  · exact d.start_defined named none_
  have hold := boundaries C P Ty d named
  cases starts : d.row.attempt d.st.reach with
  | finish => simp only [Row.StartsDefined, starts]
  | outside why => simpa only [Row.StartsDefined, starts] using d.outside starts
  | access acc value =>
    obtain ⟨_, sa, index, _⟩ := d.next starts
    obtain ⟨pre, e, post, left, right, split, inside, count⟩ := nodeAccesses_at d.widths d.context d.node.evs 0 d.input _ _ index
    rw [Nat.zero_add] at inside
    change d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length at count
    cases left with
    | nil =>
      have at_ : d.At pre := ⟨⟨_, split.symm⟩, by simpa using count⟩
      refine d.first_at_boundary named split at_ ?_ (hold pre e post split _ _ _ d.path at_)
      intro none_
      rw [show evAccesses d.widths d.context (d.after pre) pre.length e = _ from inside] at none_
      cases none_
    | cons x left =>
      refine later C P Ty d pre post e headers named states hold split ?_ ?_
      · rw [count, List.length_cons]
        omega
      · rw [count]
        unfold nodeAccesses
        rw [nodeAccessesFrom_append, List.length_append, Nat.zero_add]
        simp only [nodeAccessesFrom, List.append_nil]
        rw [inside]
        simp only [List.length_append, List.length_cons]
        omega

end RowStops

end Kernel
