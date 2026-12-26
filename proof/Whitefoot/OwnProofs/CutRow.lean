import Whitefoot.OwnProofs.CutRowEvents
import Whitefoot.OwnProofs.OpenBelow
import Whitefoot.OwnProofs.PartRows
import Whitefoot.OwnProofs.WaitingWrites

/-!
# A row up to a cut as a row of its own (part L4)

`RowPart` is a row cut after some of its accesses, completed or stuck, and
`RowRun` a row up to a boundary between two events that then ends. Here a
`RowPart` cut at a boundary gives a `RowContext`, so that what is proved of a
`RowContext` holds at each boundary a stuck row reached
(`PartBoundaries.lean`).

The row that ends there makes the same accesses (`replay`). Only what a
self-tail call wrote into the temporaries of its reference arguments is not
compared before the row ends, and no reference of the analysis reads it before
the transfer. So the row that stands for the cut writes a unit value there
(`Kept`), and its store is the cut's elsewhere.

The records of the cut are those the events form, in order, because a value an
event writes is no reference (`Clean`): each was found at a typed place, and
no typed root ever holds one.
-/

namespace Kernel
namespace CutRow

open AttemptsRealized RowOwners StrandLocal

/-! ## Rows that make the same accesses -/

section Rows
variable {P : Type} {r : StrandReach} {start row next : Row P} {initial s t : Store} {acc added : List RowEvent}
  {a : Access}

/-- An access can be made with any row after it. -/
theorem again (move : RowAdvance r row s a added next t) (next' : Row P) :
    ∃ row', RowAdvance r row' s a added next' t := by
  cases move with
  | read ha hd hg => exact ⟨_, .read (k := fun _ => next') ha hd hg⟩
  | consume ha hd hg hp => exact ⟨_, .consume (k := fun _ => next') ha hd hg hp⟩
  | write ha hd hp => exact ⟨_, .write (next := next') ha hd hp⟩
  | claim ha hd hg hu hp => exact ⟨_, .claim (k := fun _ => next') ha hd hg hu hp⟩

/-- So can a row's accesses up to a cut, and the stores between them are the
same. -/
theorem replay (path : RowPrefix r start initial row s acc) : ∀ row' : Row P, ∃ start',
    RowPrefix r start' initial row' s acc ∧ ∀ (point : P) (k : Nat), k ≤ (RowEvent.accesses acc).length →
      start'.storeBefore r point initial k = start.storeBefore r point initial k := by
  induction path with
  | entry =>
    intro row'
    refine ⟨row', .entry, fun point k le => ?_⟩
    obtain rfl : k = 0 := by simpa [RowEvent.accesses] using le
    rfl
  | @step row s acc a added next t path move ih =>
    intro row'
    obtain ⟨row0, move'⟩ := again move row'
    obtain ⟨start', path', same⟩ := ih row0
    refine ⟨start', .step path' move', fun point k le => ?_⟩
    have count : (RowEvent.accesses (acc ++ added)).length = (RowEvent.accesses acc).length + 1 := by
      rw [RowEvent.accesses_append, move.one_access, List.length_append, List.length_singleton]
    rcases Nat.lt_or_ge k (RowEvent.accesses (acc ++ added)).length with lt | ge
    · exact same point k (by omega)
    · obtain rfl : k = (RowEvent.accesses (acc ++ added)).length := by omega
      rw [(RowPrefix.step path' move').storeBefore, (RowPrefix.step path move).storeBefore]

theorem path_runs (path : RowPrefix r start initial row s acc) :
    execRow r start initial [] = execRow r row s acc := by
  induction path with
  | entry => rfl
  | step _ move ih => exact ih.trans (move.runs _)

/-- Each access before a cut was made at a cut of its own. -/
theorem cut_at (path : RowPrefix r start initial row s acc) : ∀ {i : Nat}, i < (RowEvent.accesses acc).length →
    ∃ row₁ s₁ acc₁ a added next t rest, RowPrefix r start initial row₁ s₁ acc₁ ∧
      RowAdvance r row₁ s₁ a added next t ∧ (RowEvent.accesses acc₁).length = i ∧ acc = (acc₁ ++ added) ++ rest := by
  induction path with
  | entry =>
    intro i lt
    simp [RowEvent.accesses] at lt
  | @step row s acc a added next t path move ih =>
    intro i lt
    rw [RowEvent.accesses_append, move.one_access, List.length_append, List.length_singleton] at lt
    by_cases here : i < (RowEvent.accesses acc).length
    · obtain ⟨row₁, s₁, acc₁, a₁, added₁, next₁, t₁, rest, path₁, move₁, count, eq⟩ := ih here
      exact ⟨row₁, s₁, acc₁, a₁, added₁, next₁, t₁, rest ++ added, path₁, move₁, count, by
        rw [eq]; simp only [List.append_assoc]⟩
    · exact ⟨row, s, acc, a, added, next, t, [], path, move, by omega, by rw [List.append_nil]⟩

/-- The access made at a cut is the one at its index. -/
theorem access_made {acc₁ rest : List RowEvent} (move : RowAdvance r row s a added next t)
    (eq : acc = (acc₁ ++ added) ++ rest) :
    (RowEvent.accesses acc)[(RowEvent.accesses acc₁).length]? = some a ∧
      (RowEvent.accesses acc).take (RowEvent.accesses acc₁).length = RowEvent.accesses acc₁ := by
  subst eq
  rw [RowEvent.accesses_append, RowEvent.accesses_append, move.one_access, List.append_assoc]
  exact ⟨by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, List.take_left⟩

/-- The records before the access at an index, and the access, are fixed by
the index. -/
theorem split_same {a a' : Access} {v v' : Option Held} {q q' : List RowEvent} : ∀ {p p' : List RowEvent},
    p ++ .access a v :: q = p' ++ .access a' v' :: q' →
      (RowEvent.accesses p).length = (RowEvent.accesses p').length → p = p' ∧ a = a'
  | [], [], h, _ => by
    simp only [List.nil_append, List.cons.injEq, RowEvent.access.injEq] at h
    exact ⟨rfl, h.1.1⟩
  | [], y :: p', h, len => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    rw [← h.1] at len
    simp [RowEvent.accesses] at len
  | x :: p, [], h, len => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    rw [h.1] at len
    simp [RowEvent.accesses] at len
  | x :: p, y :: p', h, len => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rest⟩ := h
    have := split_same rest (by cases x <;> simpa [RowEvent.accesses] using len)
    exact ⟨by rw [this.1], this.2⟩

/-- What a write that is no claim did. -/
theorem written (move : RowAdvance r row s a added next t) (kind : a.kind = .write) (plain : a.claim = false) :
    ∃ p v, row = .write p v next ∧ a = ({ kind := .write, place := p.redirectBy r.redirect } : Access) ∧
      a.defined s r.writeHolding = true ∧ s.put a.place (some v) = some t ∧
      added = RowEvent.ofWrite a a.place v := by
  cases move with
  | read ha hd hg => simp [ha] at kind
  | consume ha hd hg hp => simp [ha] at kind
  | write ha hd hp => exact ⟨_, _, rfl, ha, hd, hp, rfl⟩
  | claim ha hd hg hu hp => simp [ha] at plain

/-- Any other access leaves the store or empties a place, and binds nothing. -/
theorem unwritten (move : RowAdvance r row s a added next t) (kind : a.kind ≠ .write) :
    (t = s ∨ s.put a.place none = some t) ∧ ∃ x, added = [.access a x] := by
  cases move with
  | read ha hd hg => exact ⟨.inl rfl, _, rfl⟩
  | consume ha hd hg hp => exact ⟨.inr hp, _, rfl⟩
  | write ha hd hp => simp [ha] at kind
  | claim ha hd hg hu hp => simp [ha] at kind

theorem write_records {v : Held} (owned : v.targets = none) (a : Access) (p : Place) :
    RowEvent.ofWrite a p v = [.access a none] := by
  unfold RowEvent.ofWrite
  rw [owned]
  split
  · rename_i h
    cases h
  · rfl

/-- An access to a binding's location matches it in any store. -/
theorem binding_matches {Ty : Type} {tc : TypeCells Ty} {val : Valuation} {entry u : Store} {act : ActId}
    {dests : List Place} {y : String} (kind : a.kind = .write) (mark : a.updateTarget = false)
    (place : a.place = Place.binding act y) :
    accessMatches tc val entry u act dests a ⟨.write, [bindingLoc y], false, none, none⟩ = true := by
  simp [accessMatches, kind, mark, place, bindingLoc, concretizesB, concretize, rootSel, Sel.places, Loc.boundedAt,
    Loc.known, Loc.stored, takesLength, ov_covers_refl, boundedIn, shapedAlong]

end Rows

/-! ## No typed root holds a reference -/

section Typed
variable {Ty : Type} [DecidableEq Ty]

/-- A value under a root is no reference. -/
theorem below_owned {s : Store} {r : Root} {i : Nat} {path : Path} {v : Held}
    (get : s.get? ⟨r, i :: path⟩ = some v) : v.targets = none := by
  unfold Store.get? at get
  dsimp only at get
  split at get
  · rename_i h
    cases h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp get
    rfl
  · cases get

omit [DecidableEq Ty] in
private theorem visited {step : Sel → StepR Ty → Option Sel} {m : StepR Ty} {start : Option Sel} {sel : Sel}
    (l : List (StepR Ty)) (h : (l ++ [m]).foldl (fun acc a => acc.bind fun z => step z a) start = some sel) :
    ∃ z, step z m = some sel := by
  rw [List.foldl_append] at h
  simp only [List.foldl_cons, List.foldl_nil] at h
  obtain ⟨z, _, eq⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨z, eq⟩

/-- A descriptor word lies under its storage's root. -/
theorem measure_below {c : Ctx Ty} {val : Valuation} {entry now : Store} {rt : Root → Option Ty} {act : ActId}
    {refs : List (String × Option Sel)} {p : RPlace Ty} {i : Nat} {sel : Sel} {r : Root}
    (last : p.steps.getLast? = some (.measure i)) (fresh : RowEdit.fresh c val entry now rt act refs p = some sel)
    (mem : sel.places.contains ⟨r, []⟩ = true) : False := by
  obtain ⟨l, steps⟩ := List.getLast?_eq_some_iff.mp last
  have stepped : ∃ z, RowEdit.freshStep c.tc val now rt z (.measure i) = some sel := by
    unfold RowEdit.fresh resolvePlaceWith at fresh
    dsimp only at fresh
    split at fresh
    · rename_i x rest _ eq
      split at fresh
      · rw [steps] at eq
        cases l with
        | nil => simp at eq
        | cons y l =>
          simp only [List.cons_append, List.cons.injEq] at eq
          rw [← eq.2] at fresh
          exact visited l fresh
      · rw [steps] at fresh
        exact visited l fresh
    · rw [steps] at fresh
      exact visited l fresh
  obtain ⟨z, step⟩ := stepped
  unfold RowEdit.freshStep at step
  split at step
  · unfold formationStep at step
    split at step
    · cases z with
      | one q =>
        simp only [selStep, Option.some.injEq] at step
        subst step
        simp [Sel.places, Place.below] at mem
      | elems b es =>
        simp only [selStep, Option.ite_none_right_eq_some, Option.some.injEq] at step
        rw [← step.2] at mem
        simp [Sel.places, Place.below] at mem
    · cases step
  · cases step

end Typed

section Cuts
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowPart C P Ty)

/-- A root a type is known of, or an object's state or word. -/
def OwnRoot (r : Root) : Prop := (∃ o, r = .state o ∨ r = .word o) ∨ ∃ u t, d.R.rootTy d.st.frames u r = some t

/-- No such root holds a reference. -/
def Clean (s : Store) : Prop := ∀ r, OwnRoot d r → ∀ v, s.root? r = some v → v.targets = none

/-- The store before each access of the row. -/
abbrev snap : Nat → Option Store := rowStoreBefore d.R.code d.m d.st d.f

variable {d}

theorem snap_at {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) :
    snap d (RowEvent.accesses acc).length = some s := path.storeBefore (point := d.f.point)

theorem names_formed : namesFormed d.R.prog = true := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  exact names

/-- A binding of an activation on the stack with a type is an own-mode one of
its frame's function. -/
theorem typed_binding {u : Store} {a : ActId} {x : String} {t : Ty}
    (ty : d.R.rootTy d.st.frames u (.binding a x) = some t) : ∃ g fn j b, g ∈ d.st.frames ∧ g.act = a ∧
      d.R.nodeOf g.point = some (fn, j) ∧ d.R.prog[fn]? = some b ∧ b.decl? x = some (t, .own) := by
  simp only [Realized.rootTy, stackRootTy] at ty
  cases found : d.st.frames.find? (·.act == a) with
  | none => simp [found] at ty
  | some g =>
    simp only [found] at ty
    cases point : d.R.nodeOf g.point with
    | none => simp [point] at ty
    | some at_ =>
      obtain ⟨fn, j⟩ := at_
      cases body : d.R.prog[fn]? with
      | none => simp [point, body] at ty
      | some b =>
        cases decl : b.decl? x with
        | none => simp [point, body, decl] at ty
        | some tm =>
          obtain ⟨t', mode⟩ := tm
          cases mode with
          | ref => simp [point, body, decl] at ty
          | own =>
            simp only [point, body, decl, Option.bind_some, Option.some.injEq] at ty
            subst ty
            exact ⟨g, fn, j, b, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, point, body,
              decl⟩

/-- A binding of the running activation has a type only where the body declares
it own. -/
theorem own_of_type {u : Store} {x : String} {t : Ty}
    (ty : d.R.rootTy d.st.frames u (.binding d.f.act x) = some t) : d.b.decl? x = some (t, .own) := by
  obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
  rw [stack] at ty
  exact PlaceReads.decl_of_type d.point d.body ty

theorem start_clean : Clean d d.m.store := by
  rintro r (⟨o, rfl | rfl⟩ | ⟨u, t, ty⟩) v root
  · exact StackOrder.object_owned d.reached (k := .shared) (o := o) root
  · exact StackOrder.object_owned d.reached (k := .word) (o := o) root
  · cases r with
    | binding a x =>
      obtain ⟨g, fn, j, b, mem, rfl, point, body, decl⟩ := typed_binding ty
      obtain ⟨above, below, frames⟩ := List.append_of_mem mem
      cases targets : v.targets with
      | none => rfl
      | some ts =>
        exfalso
        have user := Creation.declared_name (names_formed (d := d)) body decl
        rcases WaitingWrites.reference_name d.reached d.running (rest := below) ⟨above, frames.symm⟩ point body root
            targets with ⟨t', ref⟩ | ⟨y, rfl⟩ | ⟨i, rfl⟩
        · rw [decl] at ref
          cases ref
        · rw [Creation.entry_machine] at user
          cases user
        · rw [Creation.argument_machine] at user
          cases user
    | constant x =>
      have held := constantsHeld_fit (s := d.m.store) (constantsHeld_reached d.reached.2.2.2.1 d.reached.2.2.1) ty
      obtain ⟨w, get, _⟩ := holdsFit_get held (by simp [exemptUnder])
      rw [Store.get?_root, root] at get
      cases get
      rfl
    | state o => exact StackOrder.object_owned d.reached (k := .shared) (o := o) root
    | word o => simp [Realized.rootTy, stackRootTy] at ty
    | frozen o => simp [Realized.rootTy, stackRootTy] at ty

/-- An access of a written place or of a cell's word finds no reference. -/
theorem found_clean {s : Store} (clean : Clean d s) {a : Access} {sa : SAccess Ty} {prior : List RowEvent}
    {dests : List Place}
    (matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store s d.f.act dests a sa = true)
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act prior a sa = true)
    (typed : sa.place.isSome = true ∨ sa.locs = []) {v : Held} (get : s.get? a.place = some v) : v.targets = none := by
  rcases typed with some_ | none_
  · obtain ⟨p, place⟩ := Option.isSome_iff_exists.mp some_
    unfold accessHeld at held
    rw [place] at held
    dsimp only at held
    split at held
    · rename_i sel fresh
      obtain ⟨mem, edit⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1
      obtain ⟨⟨r, path⟩, eq⟩ : ∃ q, a.place = q := ⟨_, rfl⟩
      rw [eq] at mem get
      cases path with
      | cons i path => exact below_owned get
      | nil =>
        have type : (d.context.body.placeTy d.context.tc p).any
            (fun t => RowEdit.addressTy d.context.tc s (d.R.rootTy d.st.frames s) a.place == some t) = true ∨
            ∃ i, p.steps.getLast? = some (.measure i) := by
          unfold RowEdit.editTyped at edit
          split at edit
          · split at edit
            · exact .inr ⟨_, ‹_›⟩
            · obtain ⟨t, decl, placed⟩ := any_witness edit
              rcases selectionPlaced_one.mp placed with addr | ⟨_, word⟩
              · refine .inl ?_
                rw [decl]
                exact beq_iff_eq.mpr addr
              · rw [eq] at word
                simp [RowEdit.wordPos] at word
          · split at edit
            · exact .inr ⟨_, ‹_›⟩
            · exact .inl edit
        rcases type with type | ⟨i, last⟩
        · obtain ⟨t, _, addr⟩ := any_witness type
          have addr := beq_iff_eq.mp addr
          rw [eq] at addr
          unfold RowEdit.addressTy at addr
          obtain ⟨t', ty, _⟩ := Option.bind_eq_some_iff.mp addr
          exact clean r (.inr ⟨s, t', ty⟩) v get
        · exact (measure_below last fresh mem).elim
    · cases held
  · rcases matched_cases matched with ⟨_, _, word, _⟩ | ⟨_, storage⟩
    · obtain ⟨o, place⟩ := Access.word_of word
      rw [place, Store.get?_root] at get
      exact clean _ (.inl ⟨o, .inr rfl⟩) v get
    · rw [none_] at storage
      cases storage

variable (d)

/-- What a write that a row made at its cut did [EXEC-5, SHARE-3]: it left the
value `v`, which the write gave, or which the claim of a cell's word gave or
found there. -/
inductive Wrote (d : RowPart C P Ty) (row next : Row P) (s t : Store) (added : List RowEvent) (a : Access)
    (v : Held) : Prop where
  | write (plain : a.claim = false) (p : Place) (shape : row = .write p v next)
      (eq : a = ({ kind := .write, place := p.redirectBy d.st.reach.redirect } : Access))
      (defined : a.defined s d.st.reach.writeHolding = true) (put : s.put a.place (some v) = some t)
      (records : added = RowEvent.ofWrite a a.place v)
  | claim (made : a.claim = true) (o : ObjId) (word : a.place = ⟨.word o, []⟩) (owned : v.targets = none)
      (left : t = s ∨ s.put a.place (some v) = some t) (x : Option Held) (records : added = [.access a x])
      (value : x = none ∨ x = some v)

/-- The access of the node that one of the row realizes at its cut, whatever
comes after, and what a write among them left. -/
theorem access_at {row next : Row P} {s t : Store} {acc added : List RowEvent} {a : Access}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc)
    (move : RowAdvance d.st.reach row s a added next t) :
    ∃ sa, (a.claim = true → sa.isWord = true) ∧
      (nodeAccesses d.widths d.context d.input d.node.evs)[(RowEvent.accesses acc).length]? = some sa ∧
      accessMatches d.R.tc (d.R.val d.m d.f) d.m.store s d.f.act [a.place] a sa = true ∧
      accessHeld d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act acc a sa = true ∧
      a.kind = sa.kind ∧ a.updateTarget = sa.updateTarget ∧
      (a.kind = .write → ∃ v w, Wrote d row next s t added a v ∧ t.get? a.place = some v ∧
        nodeWriteAt d.widths d.context (snap d) (RowEvent.accesses acc) 0 0 d.input d.node.evs
          (RowEvent.accesses acc).length = some w ∧ w.stores d.R.tc v = true) := by
  obtain ⟨value, starts, _⟩ := move.attempted
  obtain ⟨sa, marked, index, matched, held, stores, claims⟩ := (d.cut path).next starts
  refine ⟨sa, marked, index, matched, held, (matched_kind matched).1, (matched_kind matched).2, fun kind => ?_⟩
  by_cases claim : a.claim = true
  · obtain ⟨v, x, claimed, left, store, records, value_⟩ := AttemptsRealized.claim_made move claim
    have claims : (row.claimed d.st.reach s).all (fun v => (nodeWriteAt d.widths d.context (snap d)
        (RowEvent.accesses acc) 0 0 d.input d.node.evs (RowEvent.accesses acc).length).any (·.stores d.R.tc v)) = true :=
      claims
    rw [claimed, Option.all_some] at claims
    obtain ⟨w, entry, stores⟩ := any_witness claims
    obtain ⟨o, word⟩ := Access.word_of (matched_word matched (marked claim)).2.1
    obtain ⟨ty, rfl⟩ := AttemptsRealized.word_entry index (marked claim) entry
    exact ⟨v, _, .claim claim o word (AttemptsRealized.word_owned stores) store x records value_, left, entry, stores⟩
  · have plain : a.claim = false := Bool.eq_false_iff.mpr claim
    obtain ⟨p, v, rfl, eq, defined, put, records⟩ := written move kind plain
    have value_ : value = some v := by
      simp only [Row.attempt, Attempt.access.injEq] at starts
      exact starts.2.symm
    subst value_
    rw [Option.all_some] at stores
    obtain ⟨w, entry, stores⟩ := any_witness stores
    exact ⟨v, w, .write plain p rfl eq defined put records, StateProof.get?_put_self put, entry, stores⟩

variable {d}

theorem Wrote.left {row next : Row P} {s t : Store} {added : List RowEvent} {a : Access} {v : Held}
    (h : Wrote d row next s t added a v) : t = s ∨ s.put a.place (some v) = some t := by
  cases h with
  | write _ _ _ _ _ put => exact .inr put
  | claim _ _ _ _ left => exact left

/-- A claim the row made before its cut is of a cell's word, and wrote no
reference [SHARE-3]. -/
theorem made_claim {a : Access} {v : Option Held} (mem : .access a v ∈ d.events) (claim : a.claim = true) :
    (∃ o, a.place = ⟨.word o, []⟩) ∧ (v.bind Held.targets).isNone = true := by
  obtain ⟨p, q, eq⟩ := List.append_of_mem mem
  have small : (RowEvent.accesses p).length < (RowEvent.accesses d.events).length := by
    rw [eq, RowEvent.accesses_append, List.length_append]
    simp [RowEvent.accesses]
  obtain ⟨row, s, acc, a', added, next, t, rest, path, move, count, eq'⟩ := cut_at d.path small
  obtain ⟨v', tail, starts⟩ := move.starts
  have same := eq
  rw [eq', starts, List.append_assoc, List.cons_append] at same
  obtain ⟨rfl, rfl⟩ := split_same same count
  obtain ⟨sa, marked, _, matched, _, _, _, writes⟩ := access_at d path move
  have word := matched_word matched (marked claim)
  obtain ⟨u, w, wrote, _⟩ := writes (by rw [word.2.2, claim]; rfl)
  refine ⟨Access.word_of word.2.1, ?_⟩
  cases wrote with
  | write plain => rw [claim] at plain; cases plain
  | claim _ _ _ owned _ x records value =>
    have here := List.append_cancel_left same
    simp only [List.cons.injEq, RowEvent.access.injEq, true_and] at here
    rw [records] at starts
    simp only [List.cons.injEq, RowEvent.access.injEq, true_and] at starts
    rw [← here.1, ← starts.1]
    rcases value with rfl | rfl
    · rfl
    · simp [owned]

/-- A claim among the records of a row up to a cut wrote no reference. -/
theorem claims_owned (a : Access) (v : Option Held) (mem : RowEvent.access a v ∈ d.events) (claim : a.claim = true) :
    (v.bind Held.targets).isNone = true := (made_claim mem claim).2

/-! ## The accesses of the events before a boundary -/

variable {pre post : List (Ev Ty)} {e : Ev Ty}

/-- The variable each access of the events `pre` binds. -/
abbrev bindsOf (d : RowPart C P Ty) (pre : List (Ev Ty)) : List (Option String) :=
  nodeBinds d.widths d.context 0 d.input pre

theorem ranges_typed (split : d.node.evs = pre ++ post) : ∀ x ∈ pre, RangesTyped d.context x := by
  rintro x mem base lo hi name rfl
  have inside : Ev.formRange name base lo hi ∈ d.node.evs := by rw [split]; exact List.mem_append_left _ mem
  have ht := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atNode) inside).1
  change evTyped d.R.tc d.R.prog d.fn d.b (.formRange name base lo hi) = true at ht
  change (d.b.placeTy d.R.tc base).isSome = true
  cases h : d.b.placeTy d.R.tc base with
  | none => simp [evTyped, h] at ht
  | some => rfl

theorem bound_declared (split : d.node.evs = pre ++ post) {x : Ev Ty} (mem : x ∈ pre) {y : String}
    (bound : y ∈ x.boundRefs) : ∃ t, d.b.decl? y = some (t, .ref) := by
  have inside : x ∈ d.node.evs := by rw [split]; exact List.mem_append_left _ mem
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atNode) inside).1
  cases x with
  | formRef r p =>
    obtain rfl : y = r := by simpa [Ev.boundRefs] using bound
    simp only [evTyped] at typed
    split at typed <;> first | contradiction | exact ⟨_, ‹_›⟩
  | formRange r p lo hi =>
    obtain rfl : y = r := by simpa [Ev.boundRefs] using bound
    simp only [evTyped] at typed
    split at typed <;> first | contradiction | exact ⟨_, ‹_›⟩
  | formEntries r m keys i =>
    obtain rfl : y = r := by simpa [Ev.boundRefs] using bound
    simp only [evTyped] at typed
    split at typed <;> first | contradiction | exact ⟨_, ‹_›⟩
  | selectRef p v bs =>
    obtain ⟨⟨r, i⟩, mem, eq⟩ := List.mem_map.mp bound
    change r = y at eq
    subst eq
    simp only [evTyped, Bool.and_eq_true] at typed
    have checks := typed.2
    split at checks
    · try simp only [Bool.and_eq_true] at checks
      have check := List.all_eq_true.mp checks.2 (r, i) mem
      split at check <;> first | contradiction | exact ⟨_, ‹_›⟩
    · contradiction
  | _ => simp [Ev.boundRefs] at bound

/-- A variable the node forms is named by the user. -/
theorem bound_name (split : d.node.evs = pre ++ post) {x : Ev Ty} (mem : x ∈ pre) {y : String}
    (bound : y ∈ x.boundRefs) : machineName y = false := by
  have inside : x ∈ d.node.evs := by rw [split]; exact List.mem_append_left _ mem
  have named := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (names_formed (d := d)) d.b (List.mem_of_getElem? d.body))).2
  have src : y ∈ d.b.nodes.flatMap (·.evs.flatMap Ev.names) :=
    List.mem_flatMap.mpr ⟨d.node, List.mem_of_getElem? d.atNode, List.mem_flatMap.mpr ⟨x, inside, by
      cases x <;> simp_all [Ev.boundRefs, Ev.names]⟩⟩
  simpa using List.all_eq_true.mp named y (List.mem_append.mpr (.inr src))

/-- What a write of the events before the boundary is, by its index: of a
value; of a reference the node forms; or, past the last access any event reads
after, of a reference argument's temporary. -/
inductive CutWrite (d : RowPart C P Ty) (pre : List (Ev Ty)) (N n : Nat) (sa : SAccess Ty) (v : Held)
    (w : Written Ty) : Prop where
  | value (owned : v.targets = none) (none_ : (bindsOf d pre)[n]? = some none)
  | bind (y : String) (ts : List Place) (t : Ty) (decl : d.b.decl? y = some (t, .ref)) (user : machineName y = false)
      (locs : sa = ⟨.write, [bindingLoc y], false, none, none⟩) (targets : v.targets = some ts) (chk : RefCheck)
      (entry : w = .reference chk) (some_ : (bindsOf d pre)[n]? = some (some y))
  | argument (j : Nat) (locs : sa = ⟨.write, [bindingLoc (tempName "arg" j)], false, none, none⟩) (late : N ≤ n)
      (chk : RefCheck) (entry : w = .reference chk) (none_ : (bindsOf d pre)[n]? = some none)

variable {N : Nat}

theorem boundary_accesses (split : d.node.evs = pre ++ e :: post) {n : Nat}
    (lt : n < (nodeAccesses d.widths d.context d.input pre).length) :
    (nodeAccesses d.widths d.context d.input d.node.evs)[n]? = (nodeAccesses d.widths d.context d.input pre)[n]? := by
  rw [split, nodeAccesses, nodeAccessesFrom_append]
  exact List.getElem?_append_left lt

/-- Each access of the events before the boundary, by what it is. -/
theorem access_case (split : d.node.evs = pre ++ e :: post) (loc : AllLocal d.widths d.context N 0 0 d.input pre)
    {row next : Row P} {s t : Store} {acc added : List RowEvent} {a : Access}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc)
    (move : RowAdvance d.st.reach row s a added next t)
    (lt : (RowEvent.accesses acc).length < (nodeAccesses d.widths d.context d.input pre).length)
    (clean : ∀ {row₁ s₁ acc₁}, RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁ →
      (RowEvent.accesses acc₁).length < (RowEvent.accesses acc).length → Clean d s₁)
    {sa : SAccess Ty} (static : (nodeAccesses d.widths d.context d.input pre)[(RowEvent.accesses acc).length]? = some sa) :
    (a.kind ≠ .write → (bindsOf d pre)[(RowEvent.accesses acc).length]? = some none) ∧
    ∀ v w, a.kind = .write →
      nodeWriteAt d.widths d.context (snap d) (RowEvent.accesses acc) 0 0 d.input d.node.evs (RowEvent.accesses acc).length =
        some w → w.stores d.R.tc v = true → CutWrite d pre N (RowEvent.accesses acc).length sa v w := by
  obtain ⟨p1, x, p2, left, right, parts, inside, count⟩ := nodeAccesses_at d.widths d.context pre 0 d.input _ sa static
  subst parts
  have typed := ranges_typed (post := e :: post) split
  have typedx := typed x (by simp)
  have typed1 : ∀ y ∈ p1, RangesTyped d.context y := fun y hy => typed y (by simp [hy])
  have at_ : (evAccesses d.widths d.context (p1.foldl (fun s e => (evStep d.context s e).1) d.input) (0 + p1.length) x)[
      left.length]? = some sa := by
    rw [inside, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have small := (List.getElem?_eq_some_iff.mp at_).1
  have local_ := loc.at_
  have binds := nodeBinds_at (c := d.context) (post := p2) p1 0 d.input left.length typed1 typedx small
  rw [← count] at binds
  have kinds := (access_at d path move)
  refine ⟨fun kind => ?_, fun v w kind entry stores => ?_⟩
  · rcases binds_at (before := snap d) (accs := []) (n := 0) typedx small with ⟨y, _, _, writes, _⟩ | ⟨none_, _⟩
    · rw [at_] at writes
      cases writes
      obtain ⟨sa', _, index, _, _, kind', _⟩ := kinds
      rw [boundary_accesses split lt, static] at index
      cases index
      exact absurd kind' kind
    · exact binds.trans none_
  · have found : Found (snap d) (RowEvent.accesses acc) (0 + (nodeAccessesFrom d.widths d.context 0 d.input p1).length)
        (evAccesses d.widths d.context (p1.foldl (fun s e => (evStep d.context s e).1) d.input) (0 + p1.length) x) := by
      intro j sa' hj ty u hu
      unfold foundAt at hu
      obtain ⟨a', made, hu⟩ := Option.bind_eq_some_iff.mp hu
      obtain ⟨s', here, get⟩ := Option.bind_eq_some_iff.mp hu
      have low := (List.getElem?_eq_some_iff.mp made).1
      obtain ⟨row₁, s₁, acc₁, a₁, added₁, next₁, t₁, rest, path₁, move₁, count₁, eq⟩ := cut_at path low
      have same := (access_made move₁ eq).1
      rw [count₁, made] at same
      cases same
      have store := snap_at path₁
      rw [count₁, here] at store
      cases store
      obtain ⟨sa₁, _, index, matched, held, _⟩ := access_at d path₁ move₁
      rw [boundary_accesses split (by omega), count₁] at index
      have jth : (nodeAccesses d.widths d.context d.input (p1 ++ x :: p2))[
          0 + (nodeAccessesFrom d.widths d.context 0 d.input p1).length + j]? = some sa' := by
        have small' := (List.getElem?_eq_some_iff.mp hj).1
        rw [nodeAccesses, nodeAccessesFrom_append, Nat.zero_add (nodeAccessesFrom d.widths d.context 0 d.input p1).length,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, nodeAccessesFrom,
          List.getElem?_append_left small']
        exact hj
      rw [jth] at index
      cases index
      exact found_clean (clean path₁ (by omega)) matched held ty get
    have entry' := entry
    rw [split, List.append_assoc, List.cons_append, count,
      nodeWriteAt_at (post := p2 ++ e :: post) p1 0 0 d.input left.length small] at entry'
    have here := event_write local_.1 typedx found at_ entry' stores
    rw [← binds] at here
    cases here with
    | value owned none_ => exact .value owned none_
    | bind y ts mem locs targets chk eq some_ =>
      obtain ⟨t, decl⟩ := bound_declared (post := e :: post) split (x := x) (by simp) mem
      exact .bind y ts t decl (bound_name (post := e :: post) split (x := x) (by simp) mem) locs targets chk eq some_
    | argument f args ws dest j call locs index chk eq none_ =>
      refine .argument j locs ?_ chk eq none_
      rcases local_.2 with ⟨plain, _⟩ | ⟨f', args', ws', dest', call', size⟩
      · rw [call] at plain
        cases plain
      · rw [call] at call'
        cases call'
        rw [Nat.zero_add] at size
        omega

/-- No typed root holds a reference at a cut before the boundary. -/
theorem clean_at (split : d.node.evs = pre ++ e :: post) (loc : AllLocal d.widths d.context N 0 0 d.input pre) :
    ∀ (n : Nat) {row : Row P} {s : Store} {acc : List RowEvent},
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc →
      (RowEvent.accesses acc).length = n → n ≤ (nodeAccesses d.widths d.context d.input pre).length → Clean d s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro row s acc path size le
    cases path with
    | entry => exact start_clean
    | @step row₀ s₀ acc₀ a added _ _ path move =>
      rw [RowEvent.accesses_append, move.one_access, List.length_append, List.length_singleton] at size
      have before_ : Clean d s₀ := ih _ (by omega) path rfl (by omega)
      have earlier : ∀ {row₁ s₁ acc₁},
          RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁ →
          (RowEvent.accesses acc₁).length < (RowEvent.accesses acc₀).length → Clean d s₁ :=
        fun path₁ lt => ih _ (by omega) path₁ rfl (by omega)
      have lt : (RowEvent.accesses acc₀).length < (nodeAccesses d.widths d.context d.input pre).length := by omega
      obtain ⟨sa, _, index, matched, _, _, _, writes⟩ := access_at d path move
      rw [boundary_accesses split lt] at index
      obtain ⟨_, case_⟩ := access_case split loc path move lt earlier index
      intro r own u root
      by_cases kind : a.kind = .write
      · obtain ⟨v, w, wrote, _, entry, stores⟩ := writes kind
        cases targets : u.targets with
        | none => rfl
        | some ts =>
          rcases wrote.left with rfl | put
          · exact targets.symm.trans (before_ r own u root)
          rcases reference_after_put put root targets with old | ⟨place, eq⟩
          · exact targets.symm.trans (before_ r own u old)
          · cases eq
            exfalso
            cases case_ _ w kind entry stores with
            | value owned _ => rw [owned] at targets; cases targets
            | bind y ts t decl user locs _ _ _ _ =>
              have at_ := binding_place (y := y) (by rw [locs]) matched
              rw [place] at at_
              obtain rfl : r = .binding d.f.act y := congrArg Place.root at_
              rcases own with ⟨o, eq | eq⟩ | ⟨u, t', ty⟩
              · cases eq
              · cases eq
              · have := own_of_type ty
                rw [decl] at this
                cases this
            | argument j locs _ _ _ _ =>
              have at_ := binding_place (y := tempName "arg" j) (by rw [locs]) matched
              rw [place] at at_
              obtain rfl : r = .binding d.f.act (tempName "arg" j) := congrArg Place.root at_
              rcases own with ⟨o, eq | eq⟩ | ⟨u, t', ty⟩
              · cases eq
              · cases eq
              · have user := Creation.declared_name (names_formed (d := d)) d.body
                  (own_of_type ty)
                rw [Creation.argument_machine] at user
                cases user
      · obtain ⟨store, _⟩ := unwritten move kind
        rcases store with rfl | put
        · exact before_ r own u root
        · cases targets : u.targets with
          | none => rfl
          | some ts =>
            rcases reference_after_put put root targets with old | ⟨_, eq⟩
            · exact targets.symm.trans (before_ r own u old)
            · cases eq

/-- Up to `N`, the records bind the variables the node forms, in order. -/
theorem roots_at (split : d.node.evs = pre ++ e :: post) (loc : AllLocal d.widths d.context N 0 0 d.input pre)
    (low : N ≤ (nodeAccesses d.widths d.context d.input pre).length) {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) :
    (RowEvent.accesses acc).length ≤ N → boundRoots acc =
      (((bindsOf d pre).take (RowEvent.accesses acc).length).filterMap id).map (Root.binding d.f.act) := by
  induction path with
  | entry => intro _; rfl
  | @step row₀ s₀ acc₀ a added next t path move ih =>
    intro le
    rw [RowEvent.accesses_append, move.one_access, List.length_append, List.length_singleton] at le ⊢
    have lt : (RowEvent.accesses acc₀).length < (nodeAccesses d.widths d.context d.input pre).length := by omega
    obtain ⟨sa, _, index, matched, _, _, _, writes⟩ := access_at d path move
    rw [boundary_accesses split lt] at index
    obtain ⟨quiet, case_⟩ := access_case split loc path move lt
      (fun path₁ lt₁ => clean_at split loc _ path₁ rfl (by omega)) index
    rw [boundRoots_append, ih (by omega), List.take_add_one, List.filterMap_append, List.map_append]
    congr 1
    by_cases kind : a.kind = .write
    · obtain ⟨v, w, wrote, _, entry, stores⟩ := writes kind
      cases case_ v w kind entry stores with
      | value owned none_ =>
        cases wrote with
        | write _ _ _ _ _ _ records =>
          rw [none_, records, write_records owned]
          rfl
        | claim _ _ _ _ _ _ records =>
          rw [none_, records]
          rfl
      | bind y ts t decl user locs targets _ _ some_ =>
        have at_ := binding_place (y := y) (by rw [locs]) matched
        cases wrote with
        | claim _ o word =>
          rw [at_] at word
          cases word
        | write _ _ _ _ _ _ records =>
        rw [some_, records, at_]
        simp [RowEvent.ofWrite, Place.binding, targets, boundRoots]
      | argument j locs late _ _ _ => omega
    · obtain ⟨_, x, rfl⟩ := unwritten move kind
      rw [quiet kind]
      rfl

/-- Past `N` the node forms no reference: those accesses write argument
temporaries. -/
theorem late_none (split : d.node.evs = pre ++ e :: post)
    (late : ∀ i sa, N ≤ i → (nodeAccesses d.widths d.context d.input pre)[i]? = some sa →
      ∃ j, sa = ⟨.write, [bindingLoc (tempName "arg" j)], false, none, none⟩) {i : Nat} (from_ : N ≤ i) {y : String} :
    (bindsOf d pre)[i]? ≠ some (some y) := by
  intro at_
  have typed := ranges_typed (post := e :: post) split
  have small := (List.getElem?_eq_some_iff.mp at_).1
  rw [nodeBinds_length pre 0 d.input typed] at small
  obtain ⟨sa, here⟩ : ∃ sa, (nodeAccessesFrom d.widths d.context 0 d.input pre)[i]? = some sa :=
    ⟨_, List.getElem?_eq_getElem small⟩
  obtain ⟨j, static⟩ := late i sa from_ here
  obtain ⟨p1, x, p2, left, right, parts, inside, count⟩ := nodeAccesses_at d.widths d.context pre 0 d.input _ sa here
  subst parts
  have within_ : (evAccesses d.widths d.context (p1.foldl (fun s e => (evStep d.context s e).1) d.input) (0 + p1.length) x)[
      left.length]? = some sa := by
    rw [inside, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have low := (List.getElem?_eq_some_iff.mp within_).1
  have binds := nodeBinds_at (c := d.context) (post := p2) p1 0 d.input left.length
    (fun y hy => typed y (by simp [hy])) (typed x (by simp)) low
  rw [← count, at_] at binds
  rcases binds_at (before := snap d) (accs := []) (n := 0) (typed x (by simp)) low with
    ⟨z, bound, _, writes, _⟩ | ⟨none_, _⟩
  · rw [within_, static] at writes
    have same : z = tempName "arg" j := by
      simpa [bindingLoc, eq_comm] using writes
    have user := bound_name (post := e :: post) split (x := x) (by simp) bound
    rw [same, Creation.argument_machine] at user
    cases user
  · rw [← binds] at none_
    cases none_

/-! ## The row that stands for a cut -/

/-- The trace after the records `acc` of the row. -/
def logged (d : RowPart C P Ty) (acc : List RowEvent) : History :=
  Creation.appendEvents d.m.trace d.strand (d.m.originOf d.strand) (acc.map RowEvent.toEvKind)

/-- The event of an access of the row. -/
def made (d : RowPart C P Ty) (a : Access) : Event := ⟨d.strand, .access a, d.m.originOf d.strand, false⟩

theorem logged_access (acc : List RowEvent) (a : Access) (v : Option Held) :
    logged d (acc ++ [.access a v]) = (logged d acc).push (made d a) := by
  simp only [logged, List.map_append, List.map_cons, List.map_nil, Creation.append_more, Creation.append_cons,
    Creation.append_nil]
  rfl

/-- A write leaves its access, and the reference it stored where it stored one
in a whole root. -/
theorem logged_write (acc : List RowEvent) (a : Access) (p : Place) (v : Held) :
    logged d (acc ++ RowEvent.ofWrite a p v) = (logged d acc).push (made d a) ∨
      ∃ ts support, logged d (acc ++ RowEvent.ofWrite a p v) =
        ((logged d acc).push (made d a)).push ⟨d.strand, .refBind p.root ts support, d.m.originOf d.strand, false⟩ := by
  have access := logged_access (d := d) acc a
  unfold RowEvent.ofWrite
  split
  · rename_i ts _ _
    refine .inr ⟨ts, v.support, ?_⟩
    simp only [logged, List.map_append, List.map_cons, List.map_nil, Creation.append_more, Creation.append_cons,
      Creation.append_nil]
    rfl
  · exact .inl (access _)

/-- What the trace `t` says of the reference in root `r` is what `u` says. -/
def SaysOf (r : Root) (t u : History) : Prop :=
  refValid t r = true → refValid u r = true ∧
    ∃ i i' ts base, lastBind t r = some (i, ts, base) ∧ lastBind u r = some (i', ts, base)

theorem says_access {r : Root} {t u : History} (says : SaysOf r t u) (a : Access) :
    SaysOf r (t.push (made d a)) (u.push (made d a)) := by
  intro valid
  have quiet : OtherSteps.Unbinding (made d a) := fun _ _ _ h => by simp [made] at h
  obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
  rw [OtherSteps.last_unbinding quiet] at last
  obtain ⟨old, spares, _⟩ := OtherSteps.valid_of_push last quiet valid
  obtain ⟨there, i₁, i₂, ts', base', at₁, at₂⟩ := says old
  rw [last] at at₁
  cases at₁
  exact ⟨Creation.valid_push at₂ there _ (OtherSteps.last_unbinding quiet) spares, i, i₂, ts, base,
    (OtherSteps.last_unbinding quiet).trans last, (OtherSteps.last_unbinding quiet).trans at₂⟩

theorem says_bind {r x : Root} {t u : History} (says : SaysOf r t u) (other : x ≠ r) {ts : List Place}
    {support : RefSupport} {s o : StrandId} : SaysOf r t (u.push ⟨s, .refBind x ts support, o, false⟩) := by
  intro valid
  obtain ⟨there, i₁, i₂, ts', base', at₁, at₂⟩ := says valid
  have same : lastBind (u.push ⟨s, .refBind x ts support, o, false⟩) r = lastBind u r := by
    rw [Creation.last_push]
    simp [other]
  exact ⟨Creation.valid_push at₂ there _ same (fun ev hev => by simp [invEvOf] at hev), i₁, i₂, ts', base', at₁,
    same.trans at₂⟩

/-- Any root but an argument temporary of the running activation. -/
def Lasting (act : ActId) (r : Root) : Prop := ∀ j, r ≠ .binding act (tempName "arg" j)

/-- The row from `start'` that made the accesses `acc'`, and left the store
`s'`, stands for the cut with the store `s` and the records `acc`: each access
is the same and is its node's, and each value and record is but in the
argument temporaries, which hold no reference. No claim among them wrote a
reference. -/
structure Kept (d : RowPart C P Ty) (pre : List (Ev Ty)) (N : Nat) (s : Store) (acc : List RowEvent)
    (start' : Row P) (s' : Store) (acc' : List RowEvent) : Prop where
  same : ∀ k ≤ N, start'.storeBefore d.st.reach d.f.point d.m.store k = snap d k
  accesses : RowEvent.accesses acc' = RowEvent.accesses acc
  roots : boundRoots acc' = (((bindsOf d pre).take N).filterMap id).map (Root.binding d.f.act)
  follow : recordsFollow d.R.tc (d.R.val d.m d.f) d.m.store d.f.act
    (nodeCaptures d.context (d.R.val d.m d.f) d.f.act (snap d) d.input d.node.evs) acc' = true
  stores : SameOn (Lasting d.f.act) s s'
  units : ∀ r, s'.root? r = s.root? r ∨ s'.root? r = some (.owned .unit)
  says : ∀ r, Lasting d.f.act r → SaysOf r (logged d acc') (logged d acc)
  acts : s'.acts = s.acts
  held : ∀ p a v q, acc' = p ++ .access a v :: q → ∀ sa,
    (nodeAccesses d.widths d.context d.input pre)[(RowEvent.accesses p).length]? = some sa →
      ∃ u, start'.storeBefore d.st.reach d.f.point d.m.store (RowEvent.accesses p).length = some u ∧
        accessMatches d.R.tc (d.R.val d.m d.f) d.m.store u d.f.act [a.place] a sa = true ∧
        accessHeld d.context (d.R.val d.m d.f) d.m.store u (d.R.rootTy d.st.frames u) d.f.act p a sa = true
  claims : ∀ a v, .access a v ∈ acc' → a.claim = true → (v.bind Held.targets).isNone = true
  left : ∀ k sa, k < (RowEvent.accesses acc).length → (nodeAccesses d.widths d.context d.input pre)[k]? = some sa →
    sa.kind = .write → ∃ w, nodeWriteAt d.widths d.context (snap d) ((RowEvent.accesses acc).take k) 0 0 d.input d.node.evs k =
      some w ∧ w.leaves d.R.tc (leftAt (start'.storeBefore d.st.reach d.f.point d.m.store)
        (RowEvent.accesses acc) k) = true

omit [DecidableEq Ty] in
theorem stores_leaves {tc : TypeCells Ty} {w : Written Ty} {v : Held} (h : w.stores tc v = true) :
    w.leaves tc (some v) = true := by
  cases w with
  | reference chk => rfl
  | _ => exact h

/-- Up to `N` a cut stands for itself. -/
theorem kept_before (split : d.node.evs = pre ++ e :: post) (loc : AllLocal d.widths d.context N 0 0 d.input pre)
    (low : N ≤ (nodeAccesses d.widths d.context d.input pre).length) {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc)
    (size : (RowEvent.accesses acc).length = N) (row' : Row P) :
    ∃ start', RowPrefix d.st.reach start' d.m.store row' s acc ∧ Kept d pre N s acc start' s acc := by
  obtain ⟨start', path', same⟩ := replay path row'
  have same : ∀ k ≤ N, start'.storeBefore d.st.reach d.f.point d.m.store k = snap d k :=
    fun k le => same d.f.point k (by omega)
  refine ⟨start', path', same, rfl, ?_, ?_, .refl s, fun _ => .inl rfl, fun r _ valid => ?_, rfl, ?_,
    claims_owned (d := d.cut path), ?_⟩
  · rw [roots_at split loc low path (by omega), size]
  · have h := (d.cut path).here
    unfold attemptRealizes at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  · obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
    exact ⟨valid, i, i, ts, base, last, last⟩
  · intro p a v q eq sa static
    have small : (RowEvent.accesses p).length < (RowEvent.accesses acc).length := by
      rw [eq, RowEvent.accesses_append, List.length_append]
      simp [RowEvent.accesses]
    obtain ⟨row₁, s₁, acc₁, a₁, added₁, next₁, t₁, rest, path₁, move₁, count₁, eq₁⟩ := cut_at path small
    obtain ⟨v₁, tail, starts⟩ := move₁.starts
    rw [eq, starts, List.append_assoc, List.cons_append] at eq₁
    obtain ⟨rfl, rfl⟩ := split_same eq₁ count₁.symm
    obtain ⟨sa₁, _, index, matched, held, _⟩ := access_at d path₁ move₁
    rw [boundary_accesses split (by omega), static] at index
    cases index
    exact ⟨s₁, (same _ (by omega)).trans (snap_at path₁), matched, held⟩
  · intro k sa small static kind
    obtain ⟨row₁, s₁, acc₁, a₁, added₁, next₁, t₁, rest, path₁, move₁, rfl, eq₁⟩ := cut_at path small
    obtain ⟨sa₁, _, index, _, _, kinds, _, writes⟩ := access_at d path₁ move₁
    rw [boundary_accesses split (by omega), static] at index
    cases index
    obtain ⟨v, w, _, get, entry, stores⟩ := writes (kinds.trans kind)
    obtain ⟨made, taken⟩ := access_made move₁ eq₁
    refine ⟨w, by rw [taken]; exact entry, ?_⟩
    have after : start'.storeBefore d.st.reach d.f.point d.m.store ((RowEvent.accesses acc₁).length + 1) = some t₁ := by
      have := snap_at (path₁.step move₁)
      rw [RowEvent.accesses_append, move₁.one_access, List.length_append, List.length_singleton] at this
      exact (same _ (by omega)).trans this
    have there : leftAt (start'.storeBefore d.st.reach d.f.point d.m.store) (RowEvent.accesses acc)
        (RowEvent.accesses acc₁).length = some v := by
      simp only [leftAt, made, after, Option.bind_eq_bind, Option.bind_some]
      exact get
    rw [there]
    exact stores_leaves stores

/-- After `N` the row that stands for a cut writes no reference. -/
theorem kept_step (split : d.node.evs = pre ++ e :: post) (loc : AllLocal d.widths d.context N 0 0 d.input pre)
    (late : ∀ i sa, N ≤ i → (nodeAccesses d.widths d.context d.input pre)[i]? = some sa →
      ∃ j, sa = ⟨.write, [bindingLoc (tempName "arg" j)], false, none, none⟩)
    {row next : Row P} {s t : Store} {acc added : List RowEvent} {a : Access}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc)
    (move : RowAdvance d.st.reach row s a added next t) (from_ : N ≤ (RowEvent.accesses acc).length)
    (lt : (RowEvent.accesses acc).length < (nodeAccesses d.widths d.context d.input pre).length)
    (ih : ∀ row' : Row P, ∃ start' s' acc', RowPrefix d.st.reach start' d.m.store row' s' acc' ∧
      Kept d pre N s acc start' s' acc') (row' : Row P) :
    ∃ start' s' acc', RowPrefix d.st.reach start' d.m.store row' s' acc' ∧
      Kept d pre N t (acc ++ added) start' s' acc' := by
  obtain ⟨sa, _, index, matched, _, kinds, marks, writes⟩ := access_at d path move
  rw [boundary_accesses split lt] at index
  obtain ⟨j, static⟩ := late _ _ from_ index
  have kind : a.kind = .write := by rw [kinds, static]
  have mark : a.updateTarget = false := by rw [marks, static]
  have place : a.place = Place.binding d.f.act (tempName "arg" j) :=
    binding_place (y := tempName "arg" j) (by rw [static]) matched
  obtain ⟨v, w, wrote, _, entry, stores⟩ := writes kind
  obtain ⟨p, shape, defined, put, records⟩ : ∃ p : Place,
      a = ({ kind := .write, place := p.redirectBy d.st.reach.redirect } : Access) ∧
        a.defined s d.st.reach.writeHolding = true ∧ s.put a.place (some v) = some t ∧
        added = RowEvent.ofWrite a a.place v := by
    cases wrote with
    | write _ p _ shape defined put records => exact ⟨p, shape, defined, put, records⟩
    | claim _ o word =>
      rw [place] at word
      cases word
  obtain ⟨_, case_⟩ := access_case split loc path move lt
    (fun path₁ lt₁ => clean_at split loc _ path₁ rfl (by omega)) index
  obtain ⟨v', owned, stands, leaves⟩ : ∃ v' : Held, v'.targets = none ∧ (v' = v ∨ v' = .owned .unit) ∧
      w.leaves d.R.tc (some v') = true := by
    cases case_ v w kind entry stores with
    | value owned _ => exact ⟨v, owned, .inl rfl, stores_leaves stores⟩
    | bind y ts t decl user locs targets chk eq _ => exact ⟨.owned .unit, rfl, .inr rfl, by rw [eq]; rfl⟩
    | argument j locs _ chk eq _ => exact ⟨.owned .unit, rfl, .inr rfl, by rw [eq]; rfl⟩
  obtain ⟨start', s', acc', path', K⟩ := ih (.write p v' row')
  have defined' : a.defined s' d.st.reach.writeHolding = true := by
    simp only [Access.defined, Access.admitted, Store.placeExists, Store.rootExists, place, Place.binding, kind,
      K.acts] at defined ⊢
    exact defined
  have put' : s'.put a.place (some v') = some (s'.setRoot (.binding d.f.act (tempName "arg" j)) (some v')) := by
    rw [place]
    rfl
  have adv : RowAdvance d.st.reach (.write p v' row') s' a (RowEvent.ofWrite a a.place v') row'
      (s'.setRoot (.binding d.f.act (tempName "arg" j)) (some v')) := .write shape defined' put'
  rw [write_records owned] at adv
  have after : t = s.setRoot (.binding d.f.act (tempName "arg" j)) (some v) := by
    rw [place] at put
    exact (Option.some.inj put).symm
  have size : (RowEvent.accesses acc').length = (RowEvent.accesses acc).length := by rw [K.accesses]
  refine ⟨start', _, _, path'.step adv, K.same, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [RowEvent.accesses_append, RowEvent.accesses_append, move.one_access, K.accesses]
    rfl
  · rw [boundRoots_append, K.roots]
    exact List.append_nil _
  · rw [follow_access]
    exact K.follow
  · intro r lasting
    rw [after, Store.root?_setRoot_other _ _ (lasting j), Store.root?_setRoot_other _ _ (lasting j)]
    exact K.stores.root r lasting
  · intro act n _
    rw [after, FrameStep.setRoot_acts, FrameStep.setRoot_acts, K.acts]
  · intro r
    by_cases here : r = .binding d.f.act (tempName "arg" j)
    · rw [here, after, Store.root?_setRoot_self, Store.root?_setRoot_self]
      exact stands.imp (congrArg some) (congrArg some)
    · rw [after, Store.root?_setRoot_other _ _ here, Store.root?_setRoot_other _ _ here]
      exact K.units r
  · intro r lasting
    have step := says_access (d := d) (K.says r lasting) a
    rw [logged_access, records]
    rcases logged_write (d := d) acc a a.place v with eq | ⟨ts, support, eq⟩
    · rw [eq]
      exact step
    · rw [eq]
      refine says_bind step ?_
      rw [place]
      exact (lasting j).symm
  · rw [after, FrameStep.setRoot_acts, FrameStep.setRoot_acts, K.acts]
  · intro q a₁ v₁ rest eq sa₁ at_
    rcases List.eq_nil_or_concat rest with rfl | ⟨rest, last, rfl⟩
    · obtain ⟨rfl, last⟩ := List.append_inj' eq rfl
      simp only [List.cons.injEq, RowEvent.access.injEq, and_true] at last
      obtain ⟨rfl, rfl⟩ := last
      rw [size, index] at at_
      cases at_
      refine ⟨s', path'.storeBefore, ?_, by rw [static]; rfl⟩
      rw [static]
      exact binding_matches kind mark place
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at eq
      obtain ⟨rfl, _⟩ := List.append_inj' eq rfl
      exact K.held q a₁ v₁ rest rfl sa₁ at_
  · intro a₁ v₁ mem claim
    rcases List.mem_append.mp mem with mem | mem
    · exact K.claims a₁ v₁ mem claim
    · obtain ⟨_, rfl⟩ := RowEvent.access.inj (List.mem_singleton.mp mem)
      rfl
  · intro k sa₁ small at_ kind₁
    rw [RowEvent.accesses_append, move.one_access] at small ⊢
    rw [List.length_append, List.length_singleton] at small
    by_cases old : k < (RowEvent.accesses acc).length
    · obtain ⟨w₁, entry₁, left₁⟩ := K.left k sa₁ old at_ kind₁
      refine ⟨w₁, by rw [List.take_append_of_le_length (by omega)]; exact entry₁, ?_⟩
      simp only [leftAt] at left₁ ⊢
      rw [List.getElem?_append_left old]
      exact left₁
    · obtain rfl : k = (RowEvent.accesses acc).length := by omega
      refine ⟨w, by rw [List.take_left]; exact entry, ?_⟩
      have there := (path'.step adv).storeBefore (point := d.f.point)
      rw [RowEvent.accesses_append, List.length_append, size] at there
      have there : start'.storeBefore d.st.reach d.f.point d.m.store ((RowEvent.accesses acc).length + 1) =
          some (s'.setRoot (.binding d.f.act (tempName "arg" j)) (some v')) := there
      simp only [leftAt, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, there,
        Option.bind_eq_bind, Option.bind_some, place]
      rw [show (s'.setRoot (.binding d.f.act (tempName "arg" j)) (some v')).get?
        (Place.binding d.f.act (tempName "arg" j)) = some v' from Store.root?_setRoot_self _ _ _]
      exact leaves

/-- Every cut at or after `N`, and up to the boundary, has a row that stands
for it. -/
theorem kept_at (split : d.node.evs = pre ++ e :: post) (loc : AllLocal d.widths d.context N 0 0 d.input pre)
    (low : N ≤ (nodeAccesses d.widths d.context d.input pre).length)
    (late : ∀ i sa, N ≤ i → (nodeAccesses d.widths d.context d.input pre)[i]? = some sa →
      ∃ j, sa = ⟨.write, [bindingLoc (tempName "arg" j)], false, none, none⟩)
    {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) :
    N ≤ (RowEvent.accesses acc).length →
    (RowEvent.accesses acc).length ≤ (nodeAccesses d.widths d.context d.input pre).length → ∀ row' : Row P,
      ∃ start' s' acc', RowPrefix d.st.reach start' d.m.store row' s' acc' ∧ Kept d pre N s acc start' s' acc' := by
  induction path with
  | entry =>
    intro from_ _ row'
    obtain rfl : N = 0 := by simpa [RowEvent.accesses] using from_
    obtain ⟨start', path', K⟩ := kept_before split loc low .entry rfl row'
    exact ⟨start', _, _, path', K⟩
  | @step row₀ s₀ acc₀ a added next t path move ih =>
    intro from_ upto row'
    have size : (RowEvent.accesses (acc₀ ++ added)).length = (RowEvent.accesses acc₀).length + 1 := by
      rw [RowEvent.accesses_append, move.one_access, List.length_append, List.length_singleton]
    by_cases here : (RowEvent.accesses (acc₀ ++ added)).length = N
    · obtain ⟨start', path', K⟩ := kept_before split loc low (path.step move) here row'
      exact ⟨start', _, _, path', K⟩
    · exact kept_step split loc late path move (by omega) (by omega) (ih (by omega) (by omega)) row'

end Cuts

end CutRow
end Kernel
