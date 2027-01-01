module

public import Whitefoot.OwnProofs.WiderStore
public import Whitefoot.OwnProofs.ReferencePlaces
public import Whitefoot.OwnProofs.OwnedMoves

/-!
# The accesses of a row from a store with more references

The comparison of a row's accesses with its node's (`accessesHeld`,
`accessesMatch`) passes from a store with more references where it passes from
the smaller one (`accesses_up`). A root the stack types is an owner's, so it is
no name `F` holds of (`rtF`), and an access of a written place is below such a
root. The other accesses are of a whole binding, where the walk takes no step,
or of a key's byte, below what a reference variable holds.
-/

@[expose] public section


namespace Kernel.WiderStore

open RowOperands (startSel resolve_split foldl_none fresh_noDeref freshStep_deref)
open PlaceReads (KeyByte)
open RowShares (AllOf)

variable {Ty : Type} [DecidableEq Ty] {F : Root → Prop} {s t e₀ e₁ : Store} {tc : TypeCells Ty} {val : Valuation}
  {act : ActId} {rt : Root → Option Ty} {c : Ctx Ty} {p : RPlace Ty} {refs : List (String × Option Sel)}

/-- The store a parameter's walk is read from holds more in the same way. -/
theorem Wider.formed (e : Wider F e₀ e₁) (h : Wider F s t) (r : SRoot) :
    Wider F (formationStore e₀ s act r) (formationStore e₁ t act r) := by
  cases r with
  | refParam x =>
    have look : ∀ (u v : Store) (q : Root),
        (u.setRoot (.binding act (entryName x)) (v.root? (.binding act (entryName x)))).root? q =
          if q = .binding act (entryName x) then v.root? q else u.root? q := by
      intro u v q
      split
      · rename_i same
        subst same
        exact Store.root?_setRoot_self _ _ _
      · rename_i other
        exact Store.root?_setRoot_other _ _ other
    have acts : ∀ (u : Store) (w : Option Held), (u.setRoot (.binding act (entryName x)) w).acts = u.acts := by
      intro u w
      cases w <;> rfl
    change Wider F (s.setRoot _ (e₀.root? _)) (t.setRoot _ (e₁.root? _))
    refine ⟨fun r v => ?_, fun r v => ?_, fun a => ?_, fun r v => ?_, fun r b es ks => ?_⟩
    · rw [look, look]
      split
      · exact e.held r v
      · exact h.held r v
    · rw [look, look]
      split
      · exact e.added r v
      · exact h.added r v
    · rw [acts, acts]
      exact h.acts a
    · rw [look]
      split
      · exact e.apart r v
      · exact h.apart r v
    · rw [look]
      split
      · exact e.ranges r b es ks
      · exact h.ranges r b es ks
  | _ => exact h

/-! ## Typed places -/

omit [DecidableEq Ty] in
theorem route_eq (h : Wider F s t) : ∀ (path : Path) (q : Place) (ty : Ty),
    RowEdit.route tc t q ty path = RowEdit.route tc s q ty path
  | [], _, _ => rfl
  | i :: rest, q, ty => by
    unfold RowEdit.route
    by_cases flat : (tc.primitive ty || tc.handle ty) = true
    · simp only [flat, ↓reduceIte]
    · simp only [flat, Bool.false_eq_true, ↓reduceIte]
      cases el : tc.elem ty with
      | none =>
        dsimp only
        rcases h.at_ q with same | ⟨_, _, none_, ⟨p, ks, e⟩ | ⟨b, es, ks, e⟩⟩
        · rw [same]
          cases s.get? q with
          | none => rfl
          | some v =>
            cases v with
            | owned v =>
              dsimp only
              cases partTy tc ty v i with
              | none => rfl
              | some a => exact route_eq h rest _ a
            | _ => rfl
        · simp only [none_, e]
        · simp only [none_, e]
      | some u =>
        cases rest with
        | nil => rfl
        | cons j tail =>
          dsimp only
          by_cases slot : (i == Layout.slots) = true
          · simp only [slot, ↓reduceIte]
            exact route_eq h tail _ u
          · simp only [slot, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq Ty] in
theorem addressTy_eq (h : Wider F s t) (q : Place) : RowEdit.addressTy tc t rt q = RowEdit.addressTy tc s rt q := by
  simp only [RowEdit.addressTy, route_eq h]

omit [DecidableEq Ty] in
theorem storageAt_eq (h : Wider F s t) (q : Place) : RowEdit.storageAt tc t rt q = RowEdit.storageAt tc s rt q := by
  simp only [RowEdit.storageAt, addressTy_eq h]

theorem selectionTyped_eq (h : Wider F s t) (ty : Ty) (sel : Sel) :
    RowEdit.selectionTyped tc t rt ty sel = RowEdit.selectionTyped tc s rt ty sel := by
  cases sel with
  | one q => simp only [RowEdit.selectionTyped, addressTy_eq h]
  | elems q es => simp only [RowEdit.selectionTyped, storageAt_eq h]

omit [DecidableEq Ty] in
theorem wordPos_eq (h : Wider F s t) (q : Place) : RowEdit.wordPos tc t rt q = RowEdit.wordPos tc s rt q := by
  simp only [RowEdit.wordPos, addressTy_eq h]

theorem value_eq (h : Wider F s t) (q : Place) (v : Owned) :
    (t.get? q == some (.owned v)) = (s.get? q == some (.owned v)) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact h.owned q v

omit [DecidableEq Ty] in
theorem lengthPlace_eq (h : Wider F s t) (q : Place) :
    RowEdit.lengthPlace tc t rt q = RowEdit.lengthPlace tc s rt q := by
  unfold RowEdit.lengthPlace
  split
  · rw [storageAt_eq h, value_eq h]
  · rfl

theorem selectionPlaced_eq (h : Wider F s t) (ty : Ty) (sel : Sel) :
    RowEdit.selectionPlaced tc t rt ty sel = RowEdit.selectionPlaced tc s rt ty sel := by
  cases sel with
  | one q => simp only [RowEdit.selectionPlaced, selectionTyped_eq h, wordPos_eq h]
  | elems q es => simp only [RowEdit.selectionPlaced, selectionTyped_eq h]

theorem slotBase_eq (h : Wider F s t) (z : Sel) (a : StepR Ty) :
    RowEdit.slotBase tc t rt z a = RowEdit.slotBase tc s rt z a := by
  cases a <;> cases z <;> simp only [RowEdit.slotBase, storageAt_eq h]

theorem parentFits_eq (h : Wider F s t) (z : Sel) (a : StepR Ty) :
    RowEdit.parentFits tc t rt z a = RowEdit.parentFits tc s rt z a := by
  cases z with
  | elems q es => cases a <;> simp only [RowEdit.parentFits, lengthPlace_eq h, slotBase_eq h]
  | one q =>
    rcases h.at_ q with same | ⟨_, _, none_, ⟨p, ks, e⟩ | ⟨b, es, ks, e⟩⟩
    · cases a <;> simp only [RowEdit.parentFits, addressTy_eq h, storageAt_eq h, slotBase_eq h, same]
    · cases typed : RowEdit.addressTy tc s rt q <;> cases a <;>
        simp only [RowEdit.parentFits, addressTy_eq h, storageAt_eq h, slotBase_eq h, none_, e, typed]
    · cases typed : RowEdit.addressTy tc s rt q <;> cases a <;>
        simp only [RowEdit.parentFits, addressTy_eq h, storageAt_eq h, slotBase_eq h, none_, e, typed]

theorem freshStep_eq (h : Wider F s t) (z : Sel) (a : StepR Ty) :
    RowEdit.freshStep tc val t rt z a = RowEdit.freshStep tc val s rt z a := by
  by_cases through : a = .deref
  · subst through
    rw [freshStep_deref, freshStep_deref]
  · unfold RowEdit.freshStep
    rw [parentFits_eq h, h.formationStep z through]

/-! ## Resolved places -/

section
omit [DecidableEq Ty]

theorem start_up (h : Wider F s t) {i : Sel} (e : startSel c s act refs p = some i) :
    startSel c t act refs p = some i := by
  unfold startSel at e ⊢
  cases through : holderOf c p with
  | none =>
    rw [through] at e
    exact (h.start p.root e).2
  | some r =>
    rw [through] at e
    dsimp only at e ⊢
    cases bound : refs.lookup r with
    | some sel =>
      rw [bound] at e
      exact e
    | none =>
      rw [bound] at e
      dsimp only at e ⊢
      cases held : s.root? (.binding act r) with
      | none =>
        rw [held] at e
        cases e
      | some v =>
        rw [h.held _ v held, ← held]
        exact e

/-- A resolution whose steps are the same gives the same selection. -/
theorem resolve_up (h : Wider F s t) {step step' : Sel → StepR Ty → Option Sel} {sel : Sel}
    (same : ∀ a ∈ (writtenSteps c p).2, ∀ z, step' z a = step z a)
    (e : resolvePlaceWith step c.body s act refs p = some sel) :
    resolvePlaceWith step' c.body t act refs p = some sel := by
  rw [resolve_split] at e ⊢
  cases start : startSel c s act refs p with
  | none =>
    rw [start, foldl_none] at e
    cases e
  | some i =>
    rw [start] at e
    rw [start_up h start]
    have fold : ∀ (ss : List (StepR Ty)) (o : Option Sel), (∀ a ∈ ss, ∀ z, step' z a = step z a) →
        ss.foldl (fun (acc : Option Sel) a => acc.bind fun sel => step' sel a) o =
          ss.foldl (fun (acc : Option Sel) a => acc.bind fun sel => step sel a) o := by
      intro ss
      induction ss with
      | nil => exact fun _ _ => rfl
      | cons a ss ih =>
        intro o each
        rw [List.foldl_cons, List.foldl_cons, show (o.bind fun sel => step' sel a) = o.bind fun sel => step sel a by
          cases o with
          | none => rfl
          | some z => exact each a List.mem_cons_self z]
        exact ih _ fun b mem => each b (List.mem_cons_of_mem _ mem)
    rw [fold _ _ same]
    exact e

/-- A resolution with no referent step below its start. -/
theorem formation_up (h : Wider F s t) {u v : Store} (w : Wider F u v) {sel : Sel}
    (plain : .deref ∉ (writtenSteps c p).2)
    (e : resolvePlaceWith (formationStep c.tc val s) c.body u act refs p = some sel) :
    resolvePlaceWith (formationStep c.tc val t) c.body v act refs p = some sel :=
  resolve_up w (fun _ mem z => h.formationStep z fun through => plain (through ▸ mem)) e

end

theorem fresh_up (e : Wider F e₀ e₁) (h : Wider F s t) {sel : Sel}
    (f : RowEdit.fresh c val e₀ s rt act refs p = some sel) : RowEdit.fresh c val e₁ t rt act refs p = some sel := by
  unfold RowEdit.fresh at f ⊢
  exact resolve_up (e.formed h p.root) (fun a _ z => freshStep_eq h z a) f

/-! ## Typed roots -/

/-- The stack types no root `F` holds of: those are reference variables. -/
def TypesOwners (F : Root → Prop) (rt : Root → Option Ty) : Prop := ∀ r ty, rt r = some ty → ¬ F r

omit [DecidableEq Ty] in
theorem typed_root (own : TypesOwners F rt) {q : Place} (typed : (RowEdit.addressTy tc s rt q).isSome = true) :
    ¬ F q.root := by
  unfold RowEdit.addressTy at typed
  cases e : rt q.root with
  | none =>
    rw [e] at typed
    cases typed
  | some ty => exact own _ ty e

omit [DecidableEq Ty] in
theorem storage_root (own : TypesOwners F rt) {q : Place} (typed : (RowEdit.storageAt tc s rt q).isSome = true) :
    ¬ F q.root := by
  refine typed_root (tc := tc) (s := s) own ?_
  unfold RowEdit.storageAt at typed
  cases e : RowEdit.addressTy tc s rt q with
  | none =>
    rw [e] at typed
    cases typed
  | some ty => rfl

theorem any_some {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) : o.isSome = true := by
  cases o with
  | none => cases h
  | some => rfl

omit [DecidableEq Ty] in
theorem word_root (own : TypesOwners F rt) {q : Place} (word : RowEdit.wordPos tc s rt q = true) : ¬ F q.root := by
  obtain ⟨n, _, typed⟩ := List.any_eq_true.mp word
  exact typed_root (tc := tc) (s := s) (q := ⟨q.root, q.path.take n⟩) own (any_some typed)

omit [DecidableEq Ty] in
theorem length_root (own : TypesOwners F rt) {q : Place} (len : RowEdit.lengthPlace tc s rt q = true) :
    ¬ F q.root := by
  unfold RowEdit.lengthPlace at len
  split at len
  · simp only [Bool.and_eq_true] at len
    have root := storage_root (tc := tc) (s := s) own (any_some len.1.1.2)
    exact root
  · cases len

theorem placed_root (own : TypesOwners F rt) {q : Place} {ty : Ty}
    (placed : RowEdit.selectionPlaced tc s rt ty (.one q) = true) : ¬ F q.root := by
  rcases Bool.or_eq_true_iff.mp placed with typed | word
  · refine typed_root (tc := tc) (s := s) own ?_
    rw [beq_iff_eq.mp typed]
    rfl
  · exact word_root own (Bool.and_eq_true_iff.mp word).2

/-- A measure is below a root the stack types. -/
theorem measure_root (own : TypesOwners F rt) {m : Nat} {sel : Sel} {i : Option Sel} {ss : List (StepR Ty)}
    (last : ss.getLast? = some (.measure m))
    (f : ss.foldl (fun (acc : Option Sel) a => acc.bind fun sel => RowEdit.freshStep tc val s rt sel a) i = some sel) :
    ∀ q ∈ sel.places, ¬ F q.root := by
  obtain ⟨pre, rfl⟩ : ∃ pre, ss = pre ++ [.measure m] := List.getLast?_eq_some_iff.mp last
  rw [List.foldl_append] at f
  generalize pre.foldl (fun (acc : Option Sel) a => acc.bind fun sel => RowEdit.freshStep tc val s rt sel a) i = o at f
  cases o with
  | none => cases f
  | some z =>
    change RowEdit.freshStep tc val s rt z (.measure m) = some sel at f
    unfold RowEdit.freshStep at f
    split at f
    · rename_i fits
      unfold formationStep at f
      split at f
      · cases z with
        | one q =>
          have root : ¬ F q.root := by
            rcases Bool.or_eq_true_iff.mp fits with typed | typed
            · exact typed_root own (any_some typed)
            · exact storage_root own (any_some typed)
          cases f
          intro x mem
          rw [List.mem_singleton.mp mem]
          exact root
        | elems b es =>
          have root : ¬ F b.root := length_root (q := b.below [Layout.lengths, es.length]) own fits
          simp only [selStep] at f
          split at f
          · cases f
            intro x mem
            rw [List.mem_singleton.mp mem]
            exact root
          · cases f
      · cases f
    · cases f

omit [DecidableEq Ty] in
theorem written_last {a : StepR Ty} (no : a ≠ .deref) (last : p.steps.getLast? = some a) :
    (writtenSteps c p).2.getLast? = some a := by
  unfold writtenSteps
  split
  · rename_i x rest _ steps
    rw [steps] at last
    cases rest with
    | nil =>
      cases last
      rename_i through
      unfold holderOf at through
      rw [steps] at through
      split at through
      · rename_i eq
        cases eq
        exact absurd rfl no
      · cases through
    | cons b rest => simpa using last
  · exact last

/-- An access of a written place is below a root the stack types. -/
theorem edit_root (own : TypesOwners F rt) {a : Access} {sel : Sel}
    (f : RowEdit.fresh c val e₀ s rt act refs p = some sel) (mem : a.place ∈ sel.places)
    (typed : RowEdit.editTyped c s rt a p = true) : ¬ F a.place.root := by
  unfold RowEdit.editTyped at typed
  split at typed
  · split at typed
    · rename_i m last
      unfold RowEdit.fresh at f
      rw [resolve_split] at f
      exact measure_root own (written_last (by simp) last) f _ mem
    · obtain ⟨ty, _, placed⟩ := any_witness typed
      exact placed_root own placed
  · split at typed
    · simp only [Bool.and_eq_true] at typed
      have root := storage_root (tc := c.tc) (s := s) own typed.2
      exact root
    · obtain ⟨ty, _, address⟩ := any_witness typed
      refine typed_root (tc := c.tc) (s := s) own ?_
      rw [beq_iff_eq.mp address]
      rfl

/-- What the row bound so far selects no name `F` holds of. -/
def RefsApart (F : Root → Prop) (refs : List (String × Option Sel)) : Prop :=
  ∀ x sel, refs.lookup x = some (some sel) → ∀ q ∈ sel.places, ¬ F q.root

theorem key_root (e : Wider F e₀ e₁) (h : Wider F s t) (bound : RefsApart F refs) {k : String} {sel : Sel}
    (f : RowEdit.fresh c val e₀ s rt act refs (keyPlace k) = some sel) : ∀ q ∈ sel.places, ¬ F q.root := by
  have plain := fresh_noDeref f
  have w : Wider F (formationStore e₀ s act (keyPlace (Ty := Ty) k).root) (formationStore e₁ t act _) :=
    e.formed h _
  unfold RowEdit.fresh at f
  rw [resolve_split] at f
  cases ref : c.body.isRef k with
  | false => simp [writtenSteps, holderOf, keyPlace, ref] at plain
  | true =>
    have through : holderOf c (keyPlace k) = some k := by simp [holderOf, keyPlace, ref]
    have steps : (writtenSteps c (keyPlace k)).2 = [] := by
      unfold writtenSteps
      rw [through]
      rfl
    rw [steps] at f
    change startSel c _ act refs (keyPlace k) = some sel at f
    unfold startSel at f
    rw [through] at f
    dsimp only at f
    cases found : refs.lookup k with
    | some o =>
      rw [found] at f
      dsimp only at f
      subst f
      exact bound k sel found
    | none =>
      rw [found] at f
      dsimp only at f
      cases held : Store.root? (formationStore e₀ s act (keyPlace (Ty := Ty) k).root) (.binding act k) with
      | none =>
        rw [held] at f
        cases f
      | some v =>
        rw [held] at f
        have inside := w.apart _ v held
        cases v with
        | owned v => cases f
        | ref q ks =>
          cases f
          intro x mem
          rw [List.mem_singleton.mp mem]
          exact inside.1
        | range b es ks =>
          cases f
          exact inside.1.2

/-! ## An access -/

/-- Where an access of a list may be: at a written place, at a whole binding,
at a byte of a key, or nowhere. -/
def Direct (sa : SAccess Ty) : Prop :=
  sa.place.isSome = true ∨ KeyByte sa ∨ (∃ x, sa.locs = [bindingLoc x]) ∨ sa.locs = []

/-- A write with no written place is of a whole binding, or nowhere. -/
def WriteNamed (sa : SAccess Ty) : Prop :=
  sa.kind = .write → sa.place = none → (∃ x, sa.locs = [bindingLoc x]) ∨ sa.locs = []

section
variable {kw : ReadWidths}

omit [DecidableEq Ty] in
theorem unwritten {sa : SAccess Ty} (h : sa.kind = .read) : WriteNamed sa := fun is => by
  rw [h] at is
  cases is

omit [DecidableEq Ty] in
theorem write_resolve (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : AllOf WriteNamed (resolveAccesses kw c a p) :=
  AllOf.reads (fun _ h => unwritten h) (RowEditEvents.allRead_resolveAccesses c a p)

omit [DecidableEq Ty] in
theorem write_value (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : AllOf WriteNamed (valueRead kw c a p) :=
  fun _ h => unwritten (valueRead_read h)

omit [DecidableEq Ty] in
theorem write_placed {k : AccessKind} {ls : List (Loc Ty)} {u : Bool} {p : RPlace Ty} {x : Option (Subject Ty)} :
    WriteNamed (⟨k, ls, u, some p, x⟩ : SAccess Ty) := fun _ none_ => by cases none_

omit [DecidableEq Ty] in
theorem write_binding {k : AccessKind} {x : String} {u : Bool} {p : Option (RPlace Ty)} {y : Option (Subject Ty)} :
    WriteNamed (⟨k, [bindingLoc x], u, p, y⟩ : SAccess Ty) := fun _ _ => .inl ⟨x, rfl⟩

omit [DecidableEq Ty] in
theorem write_nowhere {k : AccessKind} {u : Bool} {p : Option (RPlace Ty)} {y : Option (Subject Ty)} :
    WriteNamed (⟨k, [], u, p, y⟩ : SAccess Ty) := fun _ _ => .inr rfl

omit [DecidableEq Ty] in
theorem write_leaf (c : Ctx Ty) (a : AState Ty) (l : Leaf Ty) : AllOf WriteNamed (leafAccesses kw c a l) := by
  cases l with
  | lit => exact .nil
  | use p mode =>
    cases mode with
    | bare => exact .append (write_resolve c a p) (write_value c a p)
    | move => exact .append (write_resolve c a p) (.cons write_placed .nil)

theorem write_event (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty) : AllOf WriteNamed (evAccesses kw c a k e) := by
  cases e with
  | call f args ws dest tail =>
    simp only [evAccesses]
    refine .flatMap fun arg _ => ?_
    cases arg with
    | own l => exact write_leaf c a l
    | ref q => exact write_resolve c a q
  | update p f args ws =>
    simp only [evAccesses]
    refine .append (.append (write_resolve c a p) (.cons write_placed .nil)) (.flatMap fun arg _ => ?_)
    cases arg with
    | own l => exact write_leaf c a l
    | ref q => exact write_resolve c a q
  | pop b x =>
    simp only [evAccesses]
    exact .append (write_resolve c a b) (.cons (unwritten rfl) (.cons (unwritten rfl) (.cons (unwritten rfl)
      (.cons (fun is => by cases is) (.cons write_placed (.cons write_binding .nil))))))
  | _ =>
    simp only [evAccesses]
    repeat' first
      | exact AllOf.nil
      | exact write_resolve _ _ _
      | exact write_value _ _ _
      | exact write_leaf _ _ _
      | exact write_placed
      | exact write_binding
      | exact write_nowhere
      | exact unwritten rfl
      | exact (AllOf.flatMap fun l _ => write_leaf _ _ l)
      | refine AllOf.append ?_ ?_
      | refine AllOf.cons ?_ ?_
      | (refine AllOf.map ?_; intro _ _)
      | (refine AllOf.flatMap ?_; intro _ _)
      | split

theorem direct_event {a : AState Ty} {k : Nat} {e : Ev Ty} {sa : SAccess Ty} (mem : sa ∈ evAccesses kw c a k e) :
    Direct sa := by
  rcases ReferencePlaces.all_event _ mem with write | placed | at_ | byte | nowhere
  · cases place : sa.place with
    | some p => exact .inl (by rw [place]; rfl)
    | none => exact .inr (.inr (write_event c a k e sa mem write place))
  · exact .inl placed
  · exact .inr (.inr (.inl at_))
  · exact .inr (.inl byte)
  · exact .inr (.inr (.inr nowhere))

theorem direct_from : ∀ (es : List (Ev Ty)) (k : Nat) (a : AState Ty) {sa : SAccess Ty},
    sa ∈ nodeAccessesFrom kw c k a es → Direct sa
  | [], _, _, _, mem => nomatch mem
  | _ :: es, k, _, _, mem => (List.mem_append.mp mem).elim direct_event (direct_from es (k + 1) _)

end

/-- An access at a written place or a key's byte is under no name `F` holds of. -/
def Rooted (F : Root → Prop) (a : Access) (sa : SAccess Ty) : Prop :=
  sa.place.isSome = true ∨ KeyByte sa → ¬ F a.place.root

theorem matches_up (e : Wider F e₀ e₁) (h : Wider F s t) {dests : List Place} {a : Access} {sa : SAccess Ty}
    (direct : Direct sa) (rooted : Rooted F a sa) (ok : accessMatches tc val e₀ s act dests a sa = true) :
    accessMatches tc val e₁ t act dests a sa = true := by
  unfold accessMatches at ok ⊢
  rw [Bool.and_eq_true] at ok ⊢
  refine ⟨ok.1, ?_⟩
  have storage := ok.2
  revert storage
  split
  · exact id
  · intro storage
    obtain ⟨l, mem, here⟩ := List.any_eq_true.mp storage
    refine List.any_eq_true.mpr ⟨l, mem, ?_⟩
    have w : Wider F (formationStore e₀ s act l.known.root) (formationStore e₁ t act l.known.root) := e.formed h _
    have along : Along tc val act (formationStore e₀ s act l.known.root) (formationStore e₁ t act l.known.root)
        l.known := by
      have placed : ¬ F a.place.root → Along tc val act _ _ l.known := fun root =>
        w.along_of_place (Bool.and_eq_true_iff.mp here).1 (w.sure root)
      rcases direct with place | byte | ⟨x, one⟩ | nowhere
      · exact placed (rooted (.inl place))
      · exact placed (rooted (.inr byte))
      · rw [one] at mem
        rw [List.mem_singleton.mp mem] at w ⊢
        exact w.along_plain (by simp [bindingLoc, Loc.known]) (i := .one (Place.binding act x)) rfl
      · rw [nowhere] at mem
        cases mem
    rw [concretizesB_along along, w.boundedAt along, stored_along along]
    exact here

theorem keyHeld_up (e : Wider F e₀ e₁) (h : Wider F s t) {prior : List RowEvent}
    (bound : RefsApart F (boundSoFar act prior)) {a : Access} {r : KeyRead}
    (ok : keyHeld c val e₀ s rt act prior a r = true) :
    keyHeld c val e₁ t rt act prior a r = true ∧ (r.byte.isSome = true → ¬ F a.place.root) := by
  unfold keyHeld at ok ⊢
  cases f : RowEdit.fresh c val e₀ s rt act (boundSoFar act prior) (keyPlace r.var) with
  | none =>
    rw [f] at ok
    cases ok
  | some sel =>
    rw [f] at ok
    rw [fresh_up e h f]
    have roots := key_root e h bound f
    cases sel with
    | one q => cases ok
    | elems b ps =>
      cases byte : r.byte with
      | none =>
        rw [byte] at ok
        exact ⟨ok, fun no => by cases no⟩
      | some n =>
        rw [byte] at ok
        dsimp only at ok ⊢
        obtain ⟨w, at_, here⟩ := any_witness ok
        have root : ¬ F a.place.root := roots _ (List.mem_of_getElem? (beq_iff_eq.mp (Bool.and_eq_true_iff.mp here).1))
        have same : t.get? a.place = s.get? a.place := by
          rcases h.at_ a.place with same | ⟨_, none_, _, other⟩
          · exact same
          · have empty := h.sure root none_
            rw [get_none empty] at other
            rcases other with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ <;> cases eq
        rw [same]
        exact ⟨ok, fun _ => root⟩

theorem wordHeld_up (e : Wider F e₀ e₁) (h : Wider F s t) {prior : List RowEvent} {a : Access} {q : RPlace Ty}
    (ok : wordHeld c val e₀ s rt act prior a q = true) : wordHeld c val e₁ t rt act prior a q = true := by
  unfold wordHeld at ok ⊢
  cases f : RowEdit.fresh c val e₀ s rt act (boundSoFar act prior) q with
  | none =>
    rw [f] at ok
    cases ok
  | some sel =>
    rw [f] at ok
    rw [fresh_up e h f]
    cases sel with
    | elems b ps => cases ok
    | one q =>
      dsimp only at ok ⊢
      cases held : s.get? q with
      | none =>
        rw [held] at ok
        cases ok
      | some v =>
        rw [held] at ok
        rw [h.get held, addressTy_eq h]
        exact ok

/-- A location stored at a place under no name `F` holds of. -/
theorem along_of_stored (h : Wider F s t) {l : Loc Ty} {q : Place} (root : ¬ F q.root)
    (stored : l.stored tc val s act q = true) : Along tc val act s t l.known := by
  unfold Loc.stored at stored
  have covered := (Bool.and_eq_true_iff.mp stored).1
  cases fin : concretize tc val s act l.known with
  | none => simp [fin] at covered
  | some sel =>
    rw [fin] at covered
    refine h.along_of_end fin (StrandLocal.sel_z_of_covers (Z := Sure s t) (h.stood fin).wf (h.sure root) ?_)
    exact Bool.or_eq_true_iff.mpr (.inl covered)

theorem accessHeld_up (own : TypesOwners F rt) (e : Wider F e₀ e₁) (h : Wider F s t) {prior : List RowEvent}
    (bound : RefsApart F (boundSoFar act prior)) {a : Access} {sa : SAccess Ty}
    (ok : accessHeld c val e₀ s rt act prior a sa = true) :
    accessHeld c val e₁ t rt act prior a sa = true ∧ Rooted F a sa := by
  cases place : sa.place with
  | some p =>
    simp only [accessHeld, place] at ok ⊢
    cases f : RowEdit.fresh c val e₀ s rt act (boundSoFar act prior) p with
    | none =>
      rw [f] at ok
      cases ok
    | some sel =>
      rw [f] at ok
      rw [fresh_up e h f]
      dsimp only at ok ⊢
      simp only [Bool.and_eq_true] at ok ⊢
      obtain ⟨⟨mem, typed⟩, last⟩ := ok
      have root := edit_root own f (List.contains_iff_mem.mp mem) typed
      refine ⟨⟨⟨mem, ?_⟩, ?_⟩, fun _ => root⟩
      · unfold RowEdit.editTyped at typed ⊢
        simpa only [selectionPlaced_eq h, storageAt_eq h, addressTy_eq h] using typed
      · rw [lengthPlace_eq h]
        rcases Bool.or_eq_true_iff.mp last with known | stored
        · exact Bool.or_eq_true_iff.mpr (.inl known)
        · refine Bool.or_eq_true_iff.mpr (.inr ?_)
          obtain ⟨l, there, holds⟩ := List.any_eq_true.mp stored
          refine List.any_eq_true.mpr ⟨l, there, ?_⟩
          rw [stored_along (along_of_stored (e.formed h _) root holds)]
          exact holds
  | none =>
    simp only [accessHeld, place] at ok ⊢
    cases subject : sa.subject with
    | none =>
      refine ⟨rfl, ?_⟩
      rintro (some_ | ⟨_, _, _, byte⟩)
      · rw [place] at some_
        cases some_
      · rw [subject] at byte
        cases byte
    | some x =>
      rw [subject] at ok
      simp only [Option.all_some] at ok ⊢
      cases x with
      | preparation x =>
        refine ⟨?_, ?_⟩
        · simp only [Bool.and_eq_true] at ok ⊢
          refine ⟨ok.1, ?_⟩
          cases held : s.root? (.binding act x) with
          | some v =>
            rw [h.held _ v held, ← held]
            exact ok.2
          | none =>
            cases more : t.root? (.binding act x) with
            | none => rfl
            | some v =>
              have ref := (h.added _ v held more).2
              cases v with
              | owned v => cases ref
              | _ => rfl
        · rintro (some_ | ⟨_, _, _, byte⟩)
          · rw [place] at some_
            cases some_
          · rw [subject] at byte
            cases byte
      | key r =>
        obtain ⟨up, root⟩ := keyHeld_up e h bound ok
        refine ⟨up, ?_⟩
        rintro (some_ | ⟨_, _, _, byte⟩)
        · rw [place] at some_
          cases some_
        · rw [subject] at byte
          cases byte
          exact root rfl
      | word q claim =>
        refine ⟨wordHeld_up e h ok, ?_⟩
        rintro (some_ | ⟨_, _, _, byte⟩)
        · rw [place] at some_
          cases some_
        · rw [subject] at byte
          cases byte

/-! ## The accesses of a row -/

/-- The stores before a row's accesses, of the smaller store and the other. -/
def Befores (F : Root → Prop) (before before' : Nat → Option Store) : Prop :=
  ∀ n u, before n = some u → ∃ v, before' n = some v ∧ Wider F u v

/-- Each access beside its static one is under no name `F` holds of, where the
static one is at a written place or a key's byte. -/
def AllRooted (F : Root → Prop) : List Access → List (SAccess Ty) → Prop
  | a :: as, sa :: ss => Rooted F a sa ∧ AllRooted F as ss
  | _, _ => True

/-- What a row binds selects no name `F` holds of. -/
def BindsApart (F : Root → Prop) (evs : List RowEvent) : Prop :=
  ∀ r ts base, .refBind r ts base ∈ evs →
    (∀ q ∈ ts, ¬ F q.root) ∧ ∀ b : RunBase, base.base = some b → ¬ F b.root

theorem bound_apart {prior : List RowEvent} (binds : BindsApart F prior) : RefsApart F (boundSoFar act prior) := by
  have fold : ∀ (es : List RowEvent) (acc : List (String × Option Sel)), BindsApart F es → RefsApart F acc →
      RefsApart F (es.foldl (fun acc e =>
        match e with
        | .refBind (.binding a x) ts base => if a == act then (x, recordSel ts base.base) :: acc else acc
        | _ => acc) acc) := by
    intro es
    induction es with
    | nil => exact fun _ _ given => given
    | cons e es ih =>
      intro acc binds given
      rw [List.foldl_cons]
      refine ih _ (fun r ts base mem => binds r ts base (List.mem_cons_of_mem _ mem)) ?_
      split
      · rename_i a x ts base
        split
        · intro y sel found q mem
          rw [List.lookup_cons] at found
          split at found
          · have made : recordSel ts base.base = some sel := Option.some.inj found
            have inside := (binds _ _ _ List.mem_cons_self).1
            unfold recordSel at made
            split at made
            · cases made
              exact inside q mem
            · cases made
              exact inside q mem
            · cases made
          · exact given y sel found q mem
        · exact given
      · exact given
  exact fold prior [] binds fun _ _ found => by cases found

theorem held_up {before before' : Nat → Option Store} {roots : Store → Root → Option Ty}
    (own : ∀ u, TypesOwners F (roots u)) (same : ∀ u v, Wider F u v → roots v = roots u) (e : Wider F e₀ e₁)
    (stores : Befores F before before') :
    ∀ (es : List RowEvent) (prior : List RowEvent) (ss : List (SAccess Ty)), BindsApart F (prior ++ es) →
      accessesHeldFrom c val e₀ before roots act prior es ss = true →
        accessesHeldFrom c val e₁ before' roots act prior es ss = true ∧ AllRooted F (RowEvent.accesses es) ss
  | [], _, ss, _, _ => ⟨by unfold accessesHeldFrom; rfl, by cases ss <;> exact trivial⟩
  | .refBind r ts base :: es, prior, ss, binds, ok => by
    unfold accessesHeldFrom at ok ⊢
    exact held_up own same e stores es _ ss (by rw [List.append_assoc]; exact binds) ok
  | .access a v :: es, prior, [], _, _ => ⟨by unfold accessesHeldFrom; rfl, trivial⟩
  | .access a v :: es, prior, sa :: ss, binds, ok => by
    unfold accessesHeldFrom at ok ⊢
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u, at_, holds⟩ := any_witness here
    obtain ⟨w, at', wider⟩ := stores _ u at_
    obtain ⟨up, root⟩ := accessHeld_up (own u) e wider
      (bound_apart fun r ts base mem => binds r ts base (List.mem_append_left _ mem)) holds
    obtain ⟨more, roots'⟩ := held_up own same e stores es _ ss (by rw [List.append_assoc]; exact binds) rest
    refine ⟨Bool.and_eq_true_iff.mpr ⟨?_, more⟩, root, roots'⟩
    rw [at', Option.any_some, same u w wider]
    exact up

theorem match_up {dests : List Place} (e : Wider F e₀ e₁) :
    ∀ (as : List Access) (ss : List (SAccess Ty)) {before before' : Nat → Option Store}, Befores F before before' →
      (∀ sa ∈ ss, Direct sa) → AllRooted F as ss → accessesMatch tc val e₀ before act dests as ss = true →
        accessesMatch tc val e₁ before' act dests as ss = true
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, _, ok => by cases ok
  | _ :: _, [], _, _, _, _, _, ok => by cases ok
  | a :: as, sa :: ss, before, before', stores, direct, rooted, ok => by
    unfold accessesMatch at ok ⊢
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u, at_, holds⟩ := any_witness here
    obtain ⟨w, at', wider⟩ := stores 0 u at_
    refine Bool.and_eq_true_iff.mpr ⟨?_, match_up e as ss (fun n => stores (n + 1))
      (fun sa mem => direct sa (List.mem_cons_of_mem _ mem)) rooted.2 rest⟩
    rw [at', Option.any_some]
    exact matches_up e wider (direct sa List.mem_cons_self) rooted.1 holds

/-- Both comparisons of a row's accesses with its node's. -/
theorem accesses_up {before before' : Nat → Option Store} {roots : Store → Root → Option Ty} {kw : ReadWidths}
    (own : ∀ u, TypesOwners F (roots u)) (same : ∀ u v, Wider F u v → roots v = roots u) (e : Wider F e₀ e₁)
    (stores : Befores F before before') {evs : List RowEvent} (binds : BindsApart F evs) {a : AState Ty}
    {es : List (Ev Ty)} {dests : List Place}
    (held : accessesHeld c val e₀ before roots act evs (nodeAccesses kw c a es) = true)
    (ok : accessesMatch c.tc val e₀ before act dests (RowEvent.accesses evs) (nodeAccesses kw c a es) = true) :
    accessesHeld c val e₁ before' roots act evs (nodeAccesses kw c a es) = true ∧
      accessesMatch c.tc val e₁ before' act dests (RowEvent.accesses evs) (nodeAccesses kw c a es) = true ∧
        AllRooted F (RowEvent.accesses evs) (nodeAccesses kw c a es) := by
  obtain ⟨up, rooted⟩ := held_up own same e stores evs [] _ binds held
  exact ⟨up, match_up e _ _ stores (fun _ mem => direct_from es 0 a mem) rooted ok, rooted⟩

end Kernel.WiderStore
