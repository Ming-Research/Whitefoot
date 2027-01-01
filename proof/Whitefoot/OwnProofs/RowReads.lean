module

public import Whitefoot.OwnProofs.FitEdit
public import Whitefoot.OwnProofs.RowFormedStep
public import Whitefoot.OwnProofs.RowOwners
public import Whitefoot.OwnProofs.RowWrites
public import Whitefoot.OwnProofs.RowOperands
public import Whitefoot.OwnProofs.RowOuterEntry
public import Whitefoot.OwnProofs.ArgumentWords

/-!
# The values a row's accesses find (part L4, block D, part 4c)

Between two events of a node that begins no statement, the boundary's shape
gives whole places that fit their types: the live bindings of the running
activation, the entry targets of the reached reference parameters, and the
open statement's state. An access of an event is at or under one of these, or
at or under a constant or a place a valid reference selects outside the
activation (`cover_at`). So the value a read or a consumption finds at a
written place fits the place's type (`value_at`), and a write of a fitting
value over another one leaves every whole place fitting (`Whole.put`).

The operands of an event read and consume in order. Each consumption empties
places of a binding that is dead from then on, so the roots an operand can
still read are as the boundary left them (`Mid`).
-/

@[expose] public section


namespace Kernel.RowShape

variable {kw : ReadWidths}

open RowHeldFit

/-! ## Accesses and stores -/

section Accesses

variable {P : Type} {r : StrandReach} {row next : Row P} {s t : Store} {a : Access} {added : List RowEvent}

theorem advance_found (adv : RowAdvance r row s a added next t) (nw : a.kind ≠ .write) :
    ∃ v, s.get? a.place = some v := by
  cases adv with
  | read _ _ hg => exact ⟨_, hg⟩
  | consume _ _ hg _ => exact ⟨_, hg⟩
  | write ha _ _ => exact absurd (by rw [ha]) nw
  | claim ha _ _ _ _ => exact absurd (by rw [ha]) nw

theorem advance_read (adv : RowAdvance r row s a added next t) (rd : a.kind = .read) : t = s := by
  cases adv with
  | read => rfl
  | consume ha _ _ _ => rw [ha] at rd; cases rd
  | write ha _ _ => rw [ha] at rd; cases rd
  | claim ha _ _ _ _ => rw [ha] at rd; cases rd

/-- A write puts the value it leaves, or leaves the store as it was. -/
theorem advance_write (adv : RowAdvance r row s a added next t) (wr : a.kind = .write) {h : Held}
    (left : t.get? a.place = some h) : s.put a.place (some h) = some t ∨ t = s := by
  cases adv with
  | read => exact .inr rfl
  | consume ha _ _ _ => rw [ha] at wr; cases wr
  | write _ _ hp =>
    have self := StateProof.get?_put_self hp
    rw [left] at self
    rw [self]
    exact .inl hp
  | @claim _ _ _ _ _ _ value _ _ _ _ _ hp =>
    cases value with
    | none =>
      simp only [Option.some.injEq] at hp
      exact .inr hp.symm
    | some v =>
      have self := StateProof.get?_put_self hp
      rw [left] at self
      rw [self]
      exact .inl hp

theorem advance_exists (adv : RowAdvance r row s a added next t) : s.placeExists a.place = true := by
  have of : ∀ {holding}, a.defined s holding = true → s.placeExists a.place = true := by
    intro holding h
    simp only [Access.defined, Bool.and_eq_true] at h
    exact h.1.1
  cases adv with
  | read _ hd _ => exact of hd
  | consume _ hd _ _ => exact of hd
  | write _ hd _ => exact of hd
  | claim _ hd _ _ _ => exact of hd

end Accesses

/-! ## Written places -/

section Written

variable {Ty : Type} [DecidableEq Ty]

omit [DecidableEq Ty] in
/-- A stored word a typed place names is a descriptor word [TYPE-12]. -/
theorem measure_bound {tc : TypeCells Ty} {b : Body Ty} {p : RPlace Ty} {i : Nat} {T : Ty}
    (last : p.steps.getLast? = some (.measure i)) (h : b.placeTy tc p = some T)
    (lay : layoutTyped tc b p = true) : i < Layout.slots := by
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨root, steps⟩ := p
  dsimp only at hys
  subst hys
  obtain ⟨t, base⟩ : ∃ t, b.placeTy tc ⟨root, ys⟩ = some t := by
    unfold Body.placeTy at h ⊢
    obtain ⟨t0, root0, ht⟩ := Option.bind_eq_some_iff.mp h
    unfold stepsTy at ht
    rw [List.foldl_append] at ht
    simp only [List.foldl_cons, List.foldl_nil] at ht
    obtain ⟨t, before, _⟩ := Option.bind_eq_some_iff.mp ht
    exact ⟨t, Option.bind_eq_some_iff.mpr ⟨t0, root0, before⟩⟩
  have at_ := List.all_eq_true.mp lay ys.length (List.mem_range.mpr (by simp))
  have cut : (RPlace.mk root (ys ++ [StepR.measure i])).take ys.length = ⟨root, ys⟩ := by
    simp [RPlace.take]
  simp only [cut, base, List.getElem?_concat_length, measureStepTyped, Bool.and_eq_true] at at_
  obtain ⟨_, ⟨j, eq, ⟨_, lt⟩ | ⟨_, _, _, _, lt⟩⟩ | ⟨_, _, eq, _⟩⟩ := wordPath_shape at_.1
  · rw [(List.cons.inj eq).1]
    exact lt
  · rw [(List.cons.inj eq).1]
    exact Nat.lt_trans lt (by decide)
  · cases eq

omit [DecidableEq Ty] in
/-- A last step that names a stored word is written below the reference
variable the place goes through, if any. -/
theorem measure_written {c : Ctx Ty} {p : RPlace Ty} {i : Nat} (last : p.steps.getLast? = some (.measure i)) :
    (writtenSteps c p).2.getLast? = some (.measure i) := by
  cases hh : holderOf c p with
  | none => simpa [writtenSteps, hh] using last
  | some r =>
    obtain ⟨_, _, rest, hr⟩ := RowOperands.holder_some hh
    rw [hr] at last
    simp only [writtenSteps, hh, hr]
    cases rest with
    | nil => simp at last
    | cons a l => simpa [List.getLast?_cons_cons] using last

/-- A fresh resolution that ends at a stored word selects a part of an
addressed place, a word of it unless the step names the boundaries of a run of
segments. -/
theorem fresh_measure {c : Ctx Ty} {val : Valuation} {entry now : Store} {rt : Root → Option Ty} {act : ActId}
    {refs : List (String × Option Sel)} {p : RPlace Ty} {sel : Sel} {i : Nat} {W : Place}
    (last : p.steps.getLast? = some (.measure i))
    (fresh : RowEdit.fresh c val entry now rt act refs p = some sel) (mem : W ∈ sel.places) :
    ∃ q ws S, W = q.below ws ∧ RowEdit.addressTy c.tc now rt q = some S ∧
      (i < Layout.slots → wordPath c.tc S ws = true) := by
  unfold RowEdit.fresh at fresh
  rw [RowOperands.resolve_split] at fresh
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp (measure_written (c := c) last)
  rw [hys, List.foldl_append] at fresh
  simp only [List.foldl_cons, List.foldl_nil] at fresh
  obtain ⟨z, _, hz⟩ := Option.bind_eq_some_iff.mp fresh
  unfold RowEdit.freshStep at hz
  split at hz
  · rename_i parent
    unfold formationStep at hz
    split at hz
    · cases z with
      | one q =>
        obtain ⟨S, hS, path⟩ := measure_word parent
        simp only [selStep, Option.some.injEq] at hz
        subst hz
        refine ⟨q, [i], S, List.mem_singleton.mp mem, hS, fun lt => path.resolve_right fun ⟨_, part⟩ => ?_⟩
        rw [RowEdit.bounds_index part] at lt
        exact absurd lt (by decide)
      | elems b es =>
        simp only [selStep] at hz
        split at hz
        · obtain rfl := Option.some.inj hz
          obtain ⟨q, ws, S, eq, path, hS⟩ := wordPos_iff.mp (lengthPlace_word (measure_length parent))
          exact ⟨q, ws, S, (List.mem_singleton.mp mem).trans eq, hS, fun _ => path⟩
        · cases hz
    · cases hz
  · cases hz

/-- Where an access at a written place that names no stored word is: at a part
of the place's type, or, where it reads through a reference, at a word. -/
theorem edit_placed {c : Ctx Ty} {now : Store} {rt : Root → Option Ty} {a : Access} {p : RPlace Ty} {t : Ty}
    (typed : RowEdit.editTyped c now rt a p = true) (nm : ∀ i, p.steps.getLast? ≠ some (.measure i))
    (ty : c.body.placeTy c.tc p = some t) : RowFormedStep.PlaceAt c.tc now rt t a.place := by
  unfold RowEdit.editTyped at typed
  split at typed
  · split at typed
    · exact absurd ‹_› (nm _)
    · rw [ty] at typed
      exact selectionPlaced_one.mp (by simpa using typed)
  · split at typed
    · exact absurd ‹_› (nm _)
    · rw [ty] at typed
      exact .inl (by simpa using typed)

/-- The type of an access at a written place that names no stored word and
does not read. -/
theorem edit_address {c : Ctx Ty} {now : Store} {rt : Root → Option Ty} {a : Access} {p : RPlace Ty} {t : Ty}
    (typed : RowEdit.editTyped c now rt a p = true) (nr : a.kind ≠ .read)
    (nm : ∀ i, p.steps.getLast? ≠ some (.measure i))
    (ty : c.body.placeTy c.tc p = some t) : RowEdit.addressTy c.tc now rt a.place = some t := by
  have h : (c.body.placeTy c.tc p).any (fun t => RowEdit.addressTy c.tc now rt a.place == some t) = true := by
    unfold RowEdit.editTyped at typed
    split at typed
    · exact absurd (beq_iff_eq.mp ‹_›) nr
    · split at typed
      · exact absurd ‹_› (nm _)
      · exact typed
  rw [ty] at h
  simpa using h

omit [DecidableEq Ty] in
/-- Where a written place resolves: through a valid reference, at a path with
a live root, and otherwise at itself. -/
theorem resolve_cases {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} (hd : FirstEvent.Declared c.body a)
    (ht : LiveTargets.TargetsLive a) (hv : ∀ r, holderOf c p = some r → FirstEvent.Valid a.holders r)
    {l : Loc Ty} (hl : l ∈ resolve a p) :
    ((∃ r, holderOf c p = some r) ∧ LiveTargets.LiveRoot a.live l.root) ∨ (holderOf c p = none ∧ l = .path p) := by
  cases hh : holderOf c p with
  | none =>
    refine .inr ⟨rfl, ?_⟩
    rcases RowOwners.resolve_cases hd ht hv hl with live | ⟨_, eq⟩
    · unfold resolve at hl
      split at hl
      · rename_i r rest hr he
        cases hg : a.holders.find? (·.name == r) with
        | none =>
          simp only [hg] at hl
          exact List.mem_singleton.mp hl
        | some g =>
          exfalso
          have hrf : c.body.isRef r = true := by
            have hn : g.name = r := by simpa using List.find?_some hg
            rw [← hn]
            exact hd g (List.mem_of_find?_eq_some hg)
          simp [holderOf, hr, he, hrf] at hh
      · exact List.mem_singleton.mp hl
    · exact eq
  | some r =>
    rcases RowOwners.resolve_cases hd ht hv hl with live | ⟨none, _⟩
    · exact .inl ⟨⟨r, rfl⟩, live⟩
    · rw [hh] at none
      cases none

end Written

/-! ## A stored word -/

section Words

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}

omit [DecidableEq Ty] in
/-- A word a fitting value holds fits the word's type. -/
theorem word_fits (law : LawfulCells tc) {q : Place} {S : Ty} {ws : Path} {m : Nat} {v w : Owned}
    (word : wordPath tc S ws = true) (hv : s.get? q = some (.owned v)) (fit : fitsF tc m S v [] = true)
    (hw : s.get? (q.below ws) = some (.owned w)) : ∃ k, fitsF tc k tc.word w [] = true := by
  obtain ⟨w', found, good⟩ := word_at law word fit rfl
  rw [ov_get_path hv, found] at hw
  obtain rfl : w' = w := by simpa using hw
  exact ⟨1, good []⟩

end Words

section Row

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## Whole places -/

/-- A place that fits type `T` and is a part of that type or a descriptor
word [REF-1]. -/
def Whole (d : RowInput C P Ty) (u : Store) (T : Ty) (Z : Place) : Prop :=
  holdsFitExcept d.R.tc u T Z [] = true ∧ RowFormedStep.PlaceAt d.R.tc u (RowKept.startTy d) T Z

/-- A placed position outside a constant is a part of a type or a word. -/
theorem placeAt_of_typed {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {t : Ty} {q : Place}
    (nc : ∀ c, q.root ≠ .constant c) (nf : q.root.isFrozen = false) (h : placeTyped tc s rt t q = true) :
    RowFormedStep.PlaceAt tc s rt t q := by
  rcases Bool.or_eq_true_iff.mp h with typed | word
  · exact .inl (CallFill.address_of_typed nc (RowEdit.typedAt_some nc nf typed) typed)
  · exact .inr ⟨wordTyped_ty word, wordPos_of_typed nc word⟩

variable {d : RowInput C P Ty}

theorem Whole.same {s u : Store} {T : Ty} {Z : Place} (r : u.root? Z.root = s.root? Z.root) (h : Whole d s T Z) :
    Whole d u T Z := by
  obtain ⟨f, ty⟩ := h
  have g : ∀ p, u.get? ⟨Z.root, p⟩ = s.get? ⟨Z.root, p⟩ := fun p => RowOperands.get_congr (p := ⟨Z.root, p⟩) r
  refine ⟨FitEdit.fit_of_same (g Z.path) f, ?_⟩
  rcases ty with ty | ⟨eq, word⟩
  · left
    rw [RowOperands.addressTy_congr r rfl]
    exact ty
  · refine .inr ⟨eq, ?_⟩
    rw [wordPos_root r]
    exact word

omit [DecidableEq Ty] in
/-- A write strictly above no part of a type or word keeps it. -/
theorem _root_.Kernel.RowFormedStep.PlaceAt.put {tc : TypeCells Ty} {s u : Store} {rt : Root → Option Ty} {T : Ty}
    {W Z : Place} {x : Option Held} (h : RowFormedStep.PlaceAt tc s rt T Z) (put : s.put W x = some u)
    (safe : W.covers Z = true → Z.path.length ≤ W.path.length) : RowFormedStep.PlaceAt tc u rt T Z := by
  rcases h with ty | ⟨eq, word⟩
  · left
    rw [RowEdit.addressTy_put put safe]
    exact ty
  · refine .inr ⟨eq, ?_⟩
    rw [RowEdit.wordPos_put put safe]
    exact word

/-- A whole place above a typed one has an address type. -/
theorem Whole.address {u : Store} {T t : Ty} {Z q : Place} (h : Whole d u T Z) (cov : Z.covers q = true)
    (tq : RowEdit.addressTy d.R.tc u (RowKept.startTy d) q = some t) :
    RowEdit.addressTy d.R.tc u (RowKept.startTy d) Z = some T := by
  rcases h.2 with ty | ⟨_, word⟩
  · exact ty
  · rw [word_covers_none word tq] at cov
    cases cov

theorem Whole.value {u : Store} {T : Ty} {Z : Place} (h : Whole d u T Z) :
    ∃ v n, u.get? Z = some (.owned v) ∧ fitsF d.R.tc n T v [] = true := by
  obtain ⟨v, hv, hf⟩ := holdsFit_get h.1 (by simp [exemptUnder])
  exact ⟨v, _, hv, hf⟩

/-- The value found at a typed place under a whole one fits. -/
theorem Whole.below {u : Store} {T t : Ty} {Z q : Place} {v : Held} (h : Whole d u T Z) (cov : Z.covers q = true)
    (tq : RowEdit.addressTy d.R.tc u (RowKept.startTy d) q = some t) (hv : u.get? q = some v) :
    ∃ w m, v = .owned w ∧ fitsF d.R.tc m t w [] = true := by
  obtain ⟨o, _, ho, _⟩ := h.value
  obtain ⟨hr, ⟨l, hl⟩⟩ := ov_covers_iff.mp cov
  have eq : q = Z.below l := EntryOccupancy.place_below hr hl.symm
  have owned : ∃ w, v = .owned w := by
    rw [eq, ov_get_path ho] at hv
    obtain ⟨w, _, hw⟩ := Option.map_eq_some_iff.mp hv
    exact ⟨w, hw.symm⟩
  obtain ⟨w, rfl⟩ := owned
  obtain ⟨m, hm⟩ := FitEdit.fit_down (RowEditAccess.lawful d) h.1 (h.address cov tq) tq cov hv
  exact ⟨w, m, rfl, hm⟩

/-- A whole place above a descriptor word is above the place the word belongs
to or is the word. -/
theorem Whole.over_word {u : Store} {T S : Ty} {Z q : Place} {ws : Path} (h : Whole d u T Z)
    (ty : RowEdit.addressTy d.R.tc u (RowKept.startTy d) q = some S) (path : wordPath d.R.tc S ws = true)
    (cov : Z.covers (q.below ws) = true) : Z.covers q = true ∨ (Z = q.below ws ∧ T = d.R.tc.word) := by
  rcases RowEdit.word_over path ty (h.2.imp (fun ty => ⟨T, ty⟩) (·.2)) cov with c | rfl
  · exact .inl c
  rcases h.2 with typed | ⟨eq, _⟩
  · rw [RowEdit.word_untyped path ty] at typed
    cases typed
  · exact .inr ⟨rfl, eq⟩

/-- A write of a fitting value over a value keeps a whole place that it is
not strictly above. -/
theorem Whole.put {s u : Store} {T U : Ty} {Z W : Place} {x : Owned} {m : Nat} (h : Whole d s T Z)
    (put : s.put W (some (.owned x)) = some u ∨ u = s)
    (tw : RowEdit.addressTy d.R.tc s (RowKept.startTy d) W = some U)
    (occ : ∃ w, s.get? W = some (.owned w)) (new : fitsF d.R.tc m U x [] = true)
    (safe : W.covers Z = true → Z.path.length ≤ W.path.length) : Whole d u T Z := by
  rcases put with put | rfl
  rotate_left
  · exact h
  by_cases c : Z.covers W = true
  · obtain ⟨f, a⟩ := FitEdit.put_fit (RowEditAccess.lawful d) put h.1 (h.address c tw) tw occ new safe
    exact ⟨f, .inl a⟩
  by_cases c' : W.covers Z = true
  · have eq := FitEdit.same_of_cover c' (safe c')
    rw [eq] at c
    exact absurd (ov_covers_refl Z) c
  refine ⟨FitEdit.fit_of_same (StateProof.get?_put_apart put ?_) h.1, ?_⟩
  · simp [Place.overlaps, Bool.eq_false_iff.mpr c, Bool.eq_false_iff.mpr c']
  exact h.2.put put safe

theorem safe_of_protected {p q : Place} (h : RowKept.Protected p q) (c : p.covers q = true) :
    q.path.length ≤ p.path.length := by
  refine Nat.le_of_not_lt fun lt => ?_
  exact h p c lt (ov_covers_refl p)

/-! ## The boundary and the accesses of its event -/

/-- What holds at the boundary before an event of a node that begins no
statement. -/
structure Here (d : RowInput C P Ty) (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (s : Store)
    (prior : List RowEvent) : Prop where
  split : d.node.evs = pre ++ e :: post
  cut : d.boundary pre s prior
  before : RowFormedStep.Before d pre s
  selected : BoundarySelected d pre s prior
  occupied : RowOccupied.BoundaryOccupied d pre s

variable {pre : List (Ev Ty)} {e : Ev Ty} {post : List (Ev Ty)} {s : Store} {prior : List RowEvent}

theorem Here.start (H : Here d pre e post s prior) : d.snapshot (d.captures pre).accesses = some s :=
  (d.toRowRun.position_of_boundary pre s prior H.cut).2.2.2.1

theorem Here.mem (H : Here d pre e post s prior) : e ∈ d.node.evs := by simp [H.split]

/-- Each step of the event's operands agrees with its base type's layout. -/
theorem Here.layout (H : Here d pre e post s prior) {p : RPlace Ty} (hp : p ∈ e.places) :
    layoutTyped d.R.tc d.b p = true :=
  (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole H.mem)).2.2 p hp

theorem Here.access (H : Here d pre e post s prior) {left right : List (SAccess Ty)} {sa : SAccess Ty}
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ sa :: right) :
    ∃ x : RowAccess d.toRowRun, (RowEvent.accesses x.prior).length = (d.captures pre).accesses + left.length ∧
      x.atEvent pre e sa := by
  have at' := RowShares.static_at H.split inside
  obtain ⟨x, count⟩ := d.toRowRun.access_at ((d.captures pre).accesses + left.length)
    (by rw [d.toRowRun.access_count]; exact (List.getElem?_eq_some_iff.mp at').1)
  exact ⟨x, count, post, left, right, H.split, inside, count⟩

theorem before_eq {x : RowAccess d.toRowRun} {n : Nat} {u : Store}
    (count : (RowEvent.accesses x.prior).length = n) (at' : d.snapshot n = some u) : x.before = u := by
  have h : d.snapshot (RowEvent.accesses x.prior).length = some x.before := x.path.storeBefore
  rw [count, at'] at h
  exact (Option.some.inj h).symm

theorem after_eq {x : RowAccess d.toRowRun} {n : Nat} (count : (RowEvent.accesses x.prior).length = n) :
    d.snapshot (n + 1) = some x.after := by
  rw [← count]
  exact x.snapshot_after

theorem types_at (noBegin : d.node.beginsAtomic = false) (x : RowAccess d.toRowRun) :
    d.R.rootTy d.st.frames x.before = RowKept.startTy d :=
  d.toRowRun.prefix_invariant (Q := fun u => d.R.rootTy d.st.frames u = RowKept.startTy d) rfl
    (fun y h => (RowShares.access_types d noBegin y).trans h) _
    (Nat.le_of_lt (RowFormedStep.access_index d.toRowRun x)) x.path rfl

theorem kind_eq {x : RowAccess d.toRowRun} {sa : SAccess Ty} (ev : x.atEvent pre e sa) :
    x.access.kind = sa.kind :=
  (matched_kind (x.positions.2 _ _ _ ev).2.1).1

/-- Reads leave the store as it is. -/
theorem Here.reads_keep (H : Here d pre e post s prior) {u : Store} :
    ∀ (rs left right : List (SAccess Ty)), RowEditEvents.AllRead rs →
      evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ (rs ++ right) →
      d.snapshot ((d.captures pre).accesses + left.length) = some u →
      d.snapshot ((d.captures pre).accesses + (left ++ rs).length) = some u
  | [], left, right, _, _, at' => by simpa using at'
  | sa :: rs, left, right, all, inside, at' => by
    obtain ⟨x, count, ev⟩ := H.access (left := left) (right := rs ++ right) (sa := sa) (by simpa using inside)
    have same := advance_read x.advance ((kind_eq ev).trans (all sa (List.mem_cons_self ..)))
    rw [before_eq count at'] at same
    have next := after_eq count
    rw [same] at next
    have := H.reads_keep rs (left ++ [sa]) right (fun z hz => all z (List.mem_cons_of_mem _ hz))
      (by simpa using inside) (by simpa [Nat.add_assoc] using next)
    simpa using this

/-! ## The state between two operands -/

/-- The state and the store after some operands of the event. Every root is
as the boundary left it but those of own-mode bindings no longer live and of
the names the body does not declare, an event's temporaries among them. -/
structure Mid (d : RowInput C P Ty) (pre : List (Ev Ty)) (s : Store) (a : AState Ty) (u : Store) : Prop where
  restricts : FirstEvent.Restricts (d.captures pre).input a
  inv : RowOwners.RInv d.context a
  nodup : a.live.Nodup
  res : ∀ p, resolve a p = resolve (d.captures pre).input p
  same : ∀ R, (∀ n, R = .binding d.f.act n → (d.b.decl? n).isSome = true ∧ (d.b.isOwn n = true → n ∈ a.live)) →
    u.root? R = s.root? R

theorem Mid.outside {a : AState Ty} {u : Store} (M : Mid d pre s a u) {q : Place}
    (h : outsideAct d.f.act q = true) : u.root? q.root = s.root? q.root := by
  apply M.same
  intro n eq
  rw [outsideAct, eq] at h
  simp at h

theorem Mid.reference {a : AState Ty} {u : Store} (M : Mid d pre s a u) {n : String} {t : Ty}
    (h : d.b.decl? n = some (t, .ref)) : u.root? (.binding d.f.act n) = s.root? (.binding d.f.act n) := by
  apply M.same
  intro m eq
  obtain rfl : n = m := (Root.binding.inj eq).2
  simp [Body.isOwn, h]

theorem exempt_none {q : Place} {K : List Place} (h : ∀ z ∈ K, z.root ≠ q.root) : exemptUnder q K = [] := by
  unfold exemptUnder
  rw [List.filterMap_eq_nil_iff]
  intro z hz
  have c1 : q.covers z = false := Bool.eq_false_iff.mpr fun c => h z hz (ov_covers_iff.mp c).1
  have c2 : z.covers q = false := Bool.eq_false_iff.mpr fun c => h z hz (ov_covers_iff.mp c).1.symm
  simp [c1, c2]

/-- What the boundary's valid references select, typed at a declared root or
fitting in a frozen value. -/
theorem Here.holder (H : Here d pre e post s prior) {g : Holder Ty} (gm : g ∈ (d.captures pre).input.holders)
    (valid : g.invalid = none) :
    ∃ t x, d.b.decl? g.name = some (t, .ref) ∧
      (s.root? (.binding d.f.act g.name)).bind Held.sel? = some x ∧
      (RowEdit.selectionPlaced d.R.tc s (d.R.rootTy d.st.frames s) t x = true ∨
        x.inFrozen = true ∧ selFitsExcept d.R.tc s [] t (some x) = true) ∧
      ((x.places.all (outsideAct d.f.act) && x.base?.all (fun b => outsideAct d.f.act b.toPlace)) = true →
        selFitsExcept d.R.tc s (rowEntryTargets d.m.store d.b d.f.act d.j) t (some x) = true) := by
  obtain ⟨w, chosen, _, fits, whole⟩ := H.selected g gm valid
  have parts : ∃ t x, d.b.decl? g.name = some (t, .ref) ∧ w.held.sel? = some x ∧
      (RowEdit.selectionPlaced d.R.tc s (d.R.rootTy d.st.frames s) t x = true ∨
        x.inFrozen = true ∧ selFitsExcept d.R.tc s [] t (some x) = true) := by
    rcases chosen.2 with ⟨into, _⟩ | typed
    · have f := whole into
      unfold heldFits at f
      split at f
      rotate_left
      · cases f
      rename_i t decl
      obtain ⟨x, hs⟩ := RowFormedStep.held_selection chosen.places
      have side : w.held.intoFrozen = x.inFrozen := by
        generalize w.held = held at hs
        cases held <;> simp [Held.sel?] at hs <;> subst hs <;> rfl
      rw [hs] at f
      exact ⟨t, x, decl, hs, .inr ⟨side.symm.trans into, (Bool.and_eq_true_iff.mp f).1⟩⟩
    · obtain ⟨t, x, hd, hs, ty⟩ := qualified_placed typed.1
      exact ⟨t, x, hd, hs, .inl ty⟩
  obtain ⟨t, x, hd, hs, ty⟩ := parts
  refine ⟨t, x, hd, by rw [chosen.root]; exact hs, ty, fun outs => ?_⟩
  obtain ⟨ht, hb⟩ := RowFormedStep.held_parts hs
  have targets : w.targets = x.places := Option.some.inj (chosen.places.symm.trans ht)
  rw [RowFormedStep.holes_eq d H.split H.before.noBegin, targets, hb] at fits
  have f := fits outs
  unfold heldFits at f
  simp only [hd, hs, Bool.and_eq_true] at f
  exact f.1

/-- An access's reference records agree with what its store holds. -/
theorem access_lookup (x : RowAccess d.toRowRun) {name : String} {sel : Sel}
    (held : (x.before.root? (.binding d.f.act name)).bind Held.sel? = some sel) :
    (boundSoFar d.f.act x.prior).lookup name = none ∨
      (boundSoFar d.f.act x.prior).lookup name = some (some sel) := by
  obtain ⟨v, get, selects⟩ := Option.bind_eq_some_iff.mp held
  have eq : v = sel.capture v.selectors := by
    cases v <;> simp [Held.sel?] at selects
    all_goals subst sel; rfl
  rw [eq] at get
  exact RowBinding.prefix_newest x.path (RowShares.access_claims x) d.f.act name get

/-- The body's reference variables hold in `u` what they held in `s`. -/
def RefsSame (d : RowInput C P Ty) (s u : Store) : Prop :=
  ∀ (n : String) (t : Ty), d.b.decl? n = some (t, .ref) →
    u.root? (.binding d.f.act n) = s.root? (.binding d.f.act n)

/-- Where an access is outside every frozen value, its written place resolves
as with the declared types of roots alone. -/
theorem Here.fresh_closed (H : Here d pre e post s prior) {x : RowAccess d.toRowRun} (refs : RefsSame d s x.before)
    {p : RPlace Ty} {sel : Sel} (ready : FirstEvent.Ready d.context (d.captures pre).input p)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store x.before (d.typesAfter x.before x.prior p) d.f.act
      (boundSoFar d.f.act x.prior) p = some sel) {q : Place} (mem : q ∈ sel.places) (nf : q.root.isFrozen = false) :
    RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store x.before (d.R.rootTy d.st.frames x.before) d.f.act
      (boundSoFar d.f.act x.prior) p = some sel := by
  have before := (rowPrefixReferencesFromInput C P Ty d d.toRowRun.source_records).1 x
  exact (RowBinding.closed_fresh (Bool.and_eq_true_iff.mp before.2).2 (fun _ _ => access_lookup x)
    (fun _ => d.typesAfter_of) (fun n hn => by
      obtain ⟨g, found, ok⟩ := ready.1 n hn
      obtain rfl : g.name = n := by simpa using List.find?_some found
      obtain ⟨_, x1, hd, hx, _⟩ := H.holder (List.mem_of_find?_eq_some found) ok
      exact ⟨x1, by rw [refs _ _ hd]; exact hx⟩) (fun n _ => (before.1 n).symm) fresh mem nf).2

omit [DecidableEq Ty] in
/-- The value of a place in a frozen object's value fits the place's type,
where the whole value fits the object's. -/
theorem frozen_value {tc : TypeCells Ty} (law : LawfulCells tc) {u : Store} {rt : Root → Option Ty} {o : ObjId}
    {T S : Ty} {r : Owned} (top : rt (.frozen o) = some T) (value : u.root? (.frozen o) = some (.owned r))
    (fit : fitsTy tc T r = true) {q : Place} (root : q.root = .frozen o) (typed : RowFormedStep.PlaceAt tc u rt S q)
    {v : Held} (hv : u.get? q = some v) : ∃ w m, v = .owned w ∧ fitsF tc m S w [] = true := by
  have here : u.get? ⟨.frozen o, []⟩ = some (.owned r) := by simpa [Store.get?] using value
  have whole : holdsFitExcept tc u T ⟨.frozen o, []⟩ [] = true :=
    holdsFit_mk (k := r.size + 1) here (by simpa [exemptUnder, fitsTy] using fit)
  have ta : RowEdit.addressTy tc u rt ⟨.frozen o, []⟩ = some T := by simp [RowEdit.addressTy, top, RowEdit.route]
  have owned : ∃ w, v = .owned w := by
    rw [EntryOccupancy.place_below (p := ⟨.frozen o, []⟩) (l := q.path) root rfl, ov_get_path here] at hv
    obtain ⟨w, _, hw⟩ := Option.map_eq_some_iff.mp hv
    exact ⟨w, hw.symm⟩
  obtain ⟨w, rfl⟩ := owned
  rcases typed with addr | ⟨rfl, word⟩
  · obtain ⟨m, hm⟩ := FitEdit.fit_down law whole ta addr (ov_covers_iff.mpr ⟨root, List.nil_prefix⟩) hv
    exact ⟨w, m, rfl, hm⟩
  · obtain ⟨y, ws, t, rfl, path, ty⟩ := wordPos_iff.mp word
    obtain ⟨vy, hvy⟩ := EntriesTyped.get_owned_of_below (wordPath_ne path) hv
    obtain ⟨m, hm⟩ := FitEdit.fit_down law whole ta ty (ov_covers_iff.mpr ⟨root, List.nil_prefix⟩) hvy
    obtain ⟨k, hk⟩ := word_fits law path hvy hm hv
    exact ⟨w, k, rfl, hk⟩

/-- An access at a written place through a valid reference is at or under a
place the reference selects, or at the length of selected entries, or in a
frozen value, whatever the event wrote before it but reference variables. -/
theorem Here.through_of (H : Here d pre e post s prior)
    {x : RowAccess d.toRowRun} (refs : RefsSame d s x.before) {p : RPlace Ty} {r : String} {sel : Sel}
    (hh : holderOf d.context p = some r) (ready : FirstEvent.Ready d.context (d.captures pre).input p)
    (noPart : namesPart p = false)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store x.before (d.R.rootTy d.st.frames x.before) d.f.act
      (boundSoFar d.f.act x.prior) p = some sel) :
    ∃ g ∈ (d.captures pre).input.holders, g.invalid = none ∧ holderOf d.context p = some g.name ∧ ∃ x0,
      (s.root? (.binding d.f.act g.name)).bind Held.sel? = some x0 ∧
      ∀ q ∈ sel.places, q.root.isFrozen = false → ((∃ y ∈ x0.places, y.covers q = true) ∨
          RowEdit.lengthPlace d.R.tc x.before (d.R.rootTy d.st.frames x.before) q = true) ∧
        (slotFilled d.R.tc x.before (RowKept.startTy d) q = true ∨ q ∈ x0.places) := by
  obtain ⟨_, hroot, rest, hsteps⟩ := RowOperands.holder_some hh
  obtain ⟨ss, x0, part, fold, origin, _⟩ := RowFormedStep.start d (s := x.before) (prior := x.prior)
    (a := (d.captures pre).input) (fun _ _ => access_lookup x)
    (fun g gm valid => by
      obtain ⟨t, x1, hd, hx, _⟩ := H.holder gm valid
      exact ⟨x1, by rw [refs _ _ hd]; exact hx⟩)
    ready noPart (fun z hz => by rw [hroot] at hz; cases hz) fresh
  rcases origin with ⟨n, root, _⟩ | ⟨n, _, plain, _⟩ | ⟨c, root, _⟩ | ⟨g, gm, valid, hg, hx⟩
  · rw [hroot] at root
    cases root
  · exact absurd (by rw [hsteps]; exact List.mem_cons_self ..) plain
  · rw [hroot] at root
    cases root
  · obtain ⟨t, x1, hd, hx1, _⟩ := H.holder gm valid
    rw [refs _ _ hd] at hx
    refine ⟨g, gm, valid, hg, x0, hx, fun q hq nf => ⟨?_, ?_⟩⟩
    · obtain ⟨x2, eq, under⟩ := OuterEntry.fresh_under ss (some x0) fold
      obtain rfl := Option.some.inj eq
      exact (under q hq nf).imp id (·.2)
    · rcases SlotFilled.steps ss (some x0) fold hq part with filled | ⟨x2, eq, mem⟩
      · left
        rw [← types_at H.before.noBegin x]
        exact filled
      · obtain rfl := Option.some.inj eq
        exact .inr mem

theorem Mid.refs {a : AState Ty} {u : Store} (M : Mid d pre s a u) : RefsSame d s u := fun _ _ h => M.reference h

/-- A fresh resolution that ends at a stored word is that word of the place its
prefix resolves to, or the length of the entries it resolves to. -/
theorem fresh_prefix {c : Ctx Ty} {val : Valuation} {entry now : Store} {rt : Root → Option Ty} {act : ActId}
    {refs : List (String × Option Sel)} {p : RPlace Ty} {sel : Sel} {i : Nat}
    (fresh : RowEdit.fresh c val entry now rt act refs (p.extend [.measure i]) = some sel) :
    (∃ q, RowEdit.fresh c val entry now rt act refs p = some (.one q) ∧ sel = .one (q.below [i]) ∧
        RowEdit.lengthPlace c.tc now rt q = false) ∨
      ∃ q, RowEdit.lengthPlace c.tc now rt q = true ∧ sel = .one q := by
  unfold RowEdit.fresh at fresh
  rw [resolve_final_step _ _ _ _ _ p (.measure i) (by simp)] at fresh
  obtain ⟨z, hz, step⟩ := Option.bind_eq_some_iff.mp fresh
  unfold RowEdit.freshStep at step
  split at step
  · rename_i parent
    unfold formationStep at step
    split at step
    · cases z with
      | one q =>
        simp only [selStep, Option.some.injEq] at step
        refine .inl ⟨q, hz, step.symm, Bool.eq_false_iff.mpr fun len => ?_⟩
        rw [OuterEntry.length_stops len] at parent
        cases parent
      | elems b es =>
        simp only [selStep] at step
        split at step
        · exact .inr ⟨_, measure_length parent, (Option.some.inj step).symm⟩
        · cases step
    · cases step
  · cases step

/-- A location of the row that lies under a reference parameter has an entry
of that parameter in the row. -/
theorem inRow_of {c : Ctx Ty} {pr : Query Ty → Bool} {write : Bool} {l : Loc Ty} {n : String}
    (under : underRow c.tc pr c.body.row write l = true) (kroot : l.known.root = .refParam n) :
    c.body.inRow n = true := by
  have named : ∀ {p : RPlace Ty}, (∃ e ∈ c.body.row, entryCovers c.tc pr n write p e = true) →
      c.body.inRow n = true := by
    rintro p ⟨en, hen, cov⟩
    unfold entryCovers at cov
    simp only [Bool.and_eq_true] at cov
    exact List.any_eq_true.mpr ⟨en, hen, cov.1.1.1⟩
  rcases underRow_param under ((RowKept.root_known l).trans kroot) with own | ⟨rfl, _, _, beside⟩
  · exact named own
  · exact named beside

/-- An access of a written place that is not at the length of selected entries
nor in a frozen value is at a place one of its locations could be written at. -/
theorem source_stored {x : RowAccess d.toRowRun} {sa : SAccess Ty} (ev : x.atEvent pre e sa) {p : RPlace Ty}
    (hp : sa.place = some p) (nf : x.access.place.root.isFrozen = false)
    (nl : RowEdit.lengthPlace d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place = false) :
    ∃ l ∈ sa.locs, l.stored d.R.tc (d.R.val d.m d.f) (formationStore d.m.store x.before d.f.act l.known.root)
      d.f.act x.access.place = true := by
  by_cases read : x.access.kind = .read
  · rcases x.read_source ev hp read with len | ⟨l, hl, stored | ⟨⟨inside, _⟩, _⟩⟩
    · exact absurd (nl.symm.trans ((RowEdit.lengthPlace_root (d.typesAfter_of nf)).symm.trans len)) Bool.false_ne_true
    · exact ⟨l, hl, stored⟩
    · rw [nf] at inside
      cases inside
  · have matched := (x.positions.2 _ _ _ ev).2.1
    obtain ⟨_, _, _, _, inside, _⟩ := ev
    have found := matched_storage matched (placed_plain (by rw [inside]; simp) hp)
    simp only [Bool.and_eq_true, List.any_eq_true] at found
    obtain ⟨l, hl, _, _, stored⟩ := found
    exact ⟨l, hl, (Bool.or_eq_true_iff.mp stored).resolve_left (by simpa using read)⟩

/-- The whole places a written place `p` of the event can lie under, where the
bindings `names` are live: a live binding, a named constant, a reached entry
target or the open statement's state, or what the valid reference `p` goes
through selects. -/
inductive Near (d : RowInput C P Ty) (pre : List (Ev Ty)) (s : Store) (p : RPlace Ty) (names : List String) :
    Place → Prop where
  | live {n : String} (mem : n ∈ names) : Near d pre s p names (Place.binding d.f.act n)
  | constant (c : String) : Near d pre s p names ⟨.constant c, []⟩
  | entry {Z : Place} (mem : Z ∈ rowEntryTargets d.m.store d.b d.f.act d.j) : Near d pre s p names Z
  | held {g : Holder Ty} {x0 : Sel} {Z : Place} (gm : g ∈ (d.captures pre).input.holders) (valid : g.invalid = none)
      (hg : holderOf d.context p = some g.name)
      (hx : (s.root? (.binding d.f.act g.name)).bind Held.sel? = some x0) (mem : Z ∈ x0.places) :
      Near d pre s p names Z

/-- A root that is no binding of the activation, or a declared one that is
live where the binding owns its value. -/
def RootLive (d : RowInput C P Ty) (names : List String) (R : Root) : Prop :=
  ∀ n, R = .binding d.f.act n → (d.b.decl? n).isSome = true ∧ (d.b.isOwn n = true → n ∈ names)

theorem RootLive.outside {names : List String} {q : Place} (h : outsideAct d.f.act q = true) :
    RootLive d names q.root := by
  intro n eq
  rw [outsideAct, eq] at h
  simp at h

/-- An access at a written place that is not at the length of selected entries
is at or under a place that was whole at the boundary, where its root has a
type (`Near`). Where the written place names a stored word, the whole place is
above the storage or is an entry target of the row. -/
theorem Here.cover_near (H : Here d pre e post s prior) {a : AState Ty}
    (restricts : FirstEvent.Restricts (d.captures pre).input a)
    {x : RowAccess d.toRowRun} (refs : RefsSame d s x.before) {sa : SAccess Ty} (ev : x.atEvent pre e sa)
    {p : RPlace Ty} (hp : sa.place = some p) (ready : FirstEvent.Ready d.context a p) (noPart : namesPart p = false)
    (noState : ∀ z, p.root ≠ .state z)
    (locs : ∀ l ∈ sa.locs, ((∃ r, holderOf d.context p = some r) ∧ LiveTargets.LiveRoot a.live l.root ∧ RowBinding.StateRoot d.b l.root) ∨
      (holderOf d.context p = none ∧ l = .path p))
    (nl : RowEdit.lengthPlace d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place = false)
    {T0 : Ty} (root : RowKept.startTy d x.access.place.root = some T0) :
    ∃ T Z, Z.covers x.access.place = true ∧ Whole d s T Z ∧ Near d pre s p a.live Z ∧ RootLive d a.live Z.root ∧
      ∀ q i, p.steps.getLast? = some (.measure i) → x.access.place = q.below [i] →
        Z.covers q = true ∨ Z ∈ rowHoles d.m.store d.b d.f.act [] := by
  obtain ⟨_, _, _, operand⟩ := x.positions.2 _ _ _ ev
  have nf : x.access.place.root.isFrozen = false := SeqRun.unfrozen_of_type root
  obtain ⟨l, hl, stored⟩ := source_stored ev hp nf nl
  obtain ⟨_, _, _, _, _, rowsCovered, _⟩ := d.reached.1
  have mem : sa ∈ nodeAccesses d.widths d.context d.input d.node.evs := List.mem_of_getElem? (x.static_at ev)
  have under := List.all_eq_true.mp (List.all_eq_true.mp
    (d.toRowRun.accessesUnderRow rowsCovered) sa mem) l hl
  have nd := RowOwners.plain_of_under under
  obtain ⟨r, hr, cover⟩ := storedStart nd stored
  have sameRoot : x.access.place.root = r.root := (ov_covers_iff.mp cover).1
  have types := H.before.types
  have rootLoc : l.root = l.known.root := RowKept.root_known l
  have rooted : ∀ {q : Place} {T : Ty}, q.path = [] → RowKept.startTy d q.root = some T →
      RowEdit.addressTy d.R.tc s (RowKept.startTy d) q = some T := by
    intro q T hq hT
    unfold RowEdit.addressTy
    rw [hT, hq]
    rfl
  by_cases constant : ∃ c, x.access.place.root = .constant c
  · obtain ⟨c, hc⟩ := constant
    rw [hc] at root
    refine ⟨T0, ⟨.constant c, []⟩, ov_covers_iff.mpr ⟨hc, List.nil_prefix⟩, ⟨?_, .inl (rooted rfl root)⟩,
      .constant c, (fun n eq => by cases eq), fun q i _ eq =>
        .inl (ov_covers_iff.mpr ⟨by rw [eq] at hc; exact hc, List.nil_prefix⟩)⟩
    exact constant_fit_of d H.before.consts (by rw [types]; exact root)
  cases kroot : l.known.root with
  | binding y =>
    rw [kroot] at hr
    obtain rfl : r = Place.binding d.f.act y := ov_mem_one.mp hr
    have wroot : x.access.place.root = .binding d.f.act y := sameRoot
    rw [wroot] at root
    have decl := own_of_typed d (s := s) (by rw [types]; exact root)
    have own : d.b.isOwn y = true := by simp [Body.isOwn, decl]
    have live : y ∈ a.live := by
      rcases locs l hl with ⟨_, live⟩ | ⟨_, rfl⟩
      · exact live.1 y (by rw [rootLoc, kroot])
      · apply ready.2 y
        have kroot' : p.root = .binding y := kroot
        have plain : p.steps.contains .deref = false := nd
        have own' : d.context.body.isOwn y = true := own
        simp only [ownRoot, kroot', own', plain, Bool.not_false, Bool.and_self, ite_true]
    have same : RootLive d a.live (Place.binding d.f.act y).root := by
      intro n eq
      obtain rfl : y = n := (Root.binding.inj eq).2
      exact ⟨by simp [decl], fun _ => live⟩
    refine ⟨T0, _, cover, ⟨?_, .inl (rooted rfl root)⟩, .live live, same, fun q i _ eq =>
      .inl (ov_covers_iff.mpr ⟨by rw [eq] at wroot; exact wroot, List.nil_prefix⟩)⟩
    · have f := List.all_eq_true.mp H.before.live y (restricts.live y live)
      simpa only [decl] using f
  | refParam n =>
    have inRow : d.b.inRow n = true := inRow_of under kroot
    rw [kroot, RowOperands.rootSel_formationStore] at hr
    cases hx : rootSel d.m.store d.f.act (.refParam n) with
    | none =>
      rw [hx] at hr
      exact absurd hr ov_mem_none
    | some x0 =>
      rw [hx] at hr
      have hole := EntryOccupancy.target_hole d inRow (EntryOccupancy.rootSel_targets hx r hr)
      obtain ⟨t, fit, ty⟩ := RowFormedStep.entry_at H.before hole
      rw [types] at ty
      have entry : r ∈ rowEntryTargets d.m.store d.b d.f.act d.j := List.mem_append_left _ hole
      exact ⟨t, r, cover, ⟨fit, placeAt_of_typed (fun c hc => constant ⟨c, sameRoot.trans hc⟩) (by rw [← sameRoot]; exact nf) ty⟩, .entry entry,
        .outside (entry_outside d entry), fun _ _ _ _ => .inr hole⟩
  | constant c =>
    rw [kroot] at hr
    obtain rfl : r = ⟨.constant c, []⟩ := ov_mem_one.mp hr
    exact absurd ⟨c, sameRoot⟩ constant
  | state y =>
    rcases locs l hl with ⟨⟨h, hh⟩, _, named⟩ | ⟨_, rfl⟩
    rotate_left
    · exact absurd kroot (noState y)
    have stateRoot : ∃ o ks, r = ⟨.state o, []⟩ ∧
        x.before.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ ks) := by
      rw [kroot] at hr
      simp only [rootSel] at hr
      split at hr
      · rename_i o ks held
        exact ⟨o, ks, ov_mem_one.mp hr, held⟩
      · exact absurd hr ov_mem_none
    obtain ⟨o, ks, rfl, bound⟩ := stateRoot
    have binder := named y (by rw [rootLoc, kroot])
    have wroot : x.access.place.root = .state o := sameRoot
    obtain ⟨sel, _, wmem, fresh, _⟩ := operand p hp
    have fresh := H.fresh_closed refs (restricts.back ready) fresh wmem nf
    obtain ⟨g, gm, valid, hg, x0, hx0, y0, hy0, cov, near⟩ : ∃ g ∈ (d.captures pre).input.holders,
        g.invalid = none ∧ holderOf d.context p = some g.name ∧ ∃ x0,
          (s.root? (.binding d.f.act g.name)).bind Held.sel? = some x0 ∧
          ∃ y0 ∈ x0.places, y0.covers x.access.place = true ∧
            ∀ q i, p.steps.getLast? = some (.measure i) → x.access.place = q.below [i] → y0.covers q = true := by
      by_cases last : ∃ i, p.steps.getLast? = some (.measure i)
      · obtain ⟨i, last⟩ := last
        obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp last
        obtain ⟨p0, rfl⟩ : ∃ p0 : RPlace Ty, p = p0.extend [.measure i] := ⟨⟨p.root, ys⟩, by
          obtain ⟨r, steps⟩ := p
          simp only at hys
          simp [RPlace.extend, hys]⟩
        have deref : StepR.deref ∉ [(StepR.measure i : StepR Ty)] := by simp
        have holder := FirstEvent.holder_extend d.context p0 [.measure i] deref
        have owner := FirstEvent.owner_extend d.context p0 [.measure i] deref
        rcases fresh_prefix fresh with ⟨q0, fresh0, eq0, above⟩ | ⟨q0, len, eq0⟩
        rotate_left
        · rw [eq0] at wmem
          rw [List.mem_singleton.mp wmem] at nl
          cases nl.symm.trans len
        have here : x.access.place = q0.below [i] := by
          rw [eq0] at wmem
          exact List.mem_singleton.mp wmem
        obtain ⟨g, gm, valid, hg, x0, hx0, places⟩ := H.through_of refs (p := p0) (holder.symm.trans hh)
          (restricts.back (by unfold FirstEvent.Ready at ready ⊢; rw [holder, owner] at ready; exact ready))
          (by simpa [namesPart, RPlace.extend] using noPart) fresh0
        obtain ⟨y0, hy0, cov⟩ := (places q0 (List.mem_singleton_self q0) (by rw [here] at nf; exact nf)).1.resolve_right
          fun len => Bool.false_ne_true (above.symm.trans len)
        refine ⟨g, gm, valid, holder.trans hg, x0, hx0, y0, hy0, by rw [here]; exact ov_covers_trans cov (ov_covers_below q0 _),
          fun q j _ eq => ?_⟩
        obtain ⟨rfl, _⟩ := below_one_inj (here.symm.trans eq)
        exact cov
      · obtain ⟨g, gm, valid, hg, x0, hx0, places⟩ := H.through_of refs hh (restricts.back ready) noPart fresh
        obtain ⟨y0, hy0, cov⟩ := (places _ wmem nf).1.resolve_right (by rw [nl]; simp)
        exact ⟨g, gm, valid, hg, x0, hx0, y0, hy0, cov, fun _ i h => absurd ⟨i, h⟩ last⟩
    obtain ⟨t, x1, _, hx1, ty, fits⟩ := H.holder gm valid
    obtain rfl : x0 = x1 := Option.some.inj (hx0.symm.trans hx1)
    have yroot : y0.root = .state o := (ov_covers_iff.mp cov).1.symm.trans wroot
    have oy : outsideAct d.f.act y0 = true := by simp [outsideAct, yroot]
    have ty := ty.resolve_right fun inside => by
      have side := ov_place_frozen (RowComparison.stored_sibs (RowBinding.boundary_ranges H.cut) hx0) hy0
      rw [yroot, inside.1] at side
      cases side
    obtain ⟨v, hv, each⟩ := RowFormedStep.selFits_iff.mp (fits (RowFormedStep.all_outside ty hy0 oy))
    obtain ⟨v', hv', addr⟩ := RowFormedStep.placed_places ty
    obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
    by_cases opened : (⟨.state o, []⟩ : Place) ∈ d.b.openState d.j d.m.store d.f.act
    · obtain ⟨t', o', eq, hT, fit⟩ := RowFormedStep.open_at H.before opened
      rw [types] at hT
      exact ⟨t', ⟨.state o, []⟩, cover, ⟨fit, .inl (rooted rfl hT)⟩, .entry (List.mem_append_right _ opened),
        .outside (q := ⟨.state o, []⟩) (by simp [outsideAct]), fun q i _ eq =>
          .inl (ov_covers_iff.mpr ⟨by rw [eq] at wroot; exact wroot, List.nil_prefix⟩)⟩
    · have apart : ∀ z ∈ rowEntryTargets d.m.store d.b d.f.act d.j, z.root ≠ y0.root := by
        intro z hz eq
        rw [yroot] at eq
        have hz' : z ∈ rowHoles d.m.store d.b d.f.act [] ++ d.b.openState d.j d.m.store d.f.act := hz
        rcases List.mem_append.mp hz' with hz' | hz'
        · obtain ⟨name, u, v, param, _, saved, target⟩ := EntryOccupancy.entry_parts d hz'
          exact (StatesApart.at_access d x).1 name u y o ks v z param binder bound saved (.inl target) eq
        · obtain ⟨_, o', rfl, _⟩ := RowFormedStep.open_at H.before hz'
          obtain rfl : o' = o := Root.state.inj eq
          exact opened hz'
      refine ⟨v, y0, cov, ⟨?_, by rw [← types]; exact addr y0 hy0⟩, .held gm valid hg hx0 hy0, .outside oy,
        fun q i last eq => .inl (near q i last eq)⟩
      have f := each y0 hy0
      unfold holdsFitExcept at f ⊢
      rw [exempt_none apart] at f
      exact f

/-- An access at a written place that is not at the length of selected entries
is at or under a whole place, where its root has a type. The place's root is
as the boundary left it. -/
theorem Here.cover_at (H : Here d pre e post s prior) {a : AState Ty} {u : Store} (M : Mid d pre s a u)
    {x : RowAccess d.toRowRun} (bef : x.before = u) {sa : SAccess Ty} (ev : x.atEvent pre e sa) {p : RPlace Ty}
    (hp : sa.place = some p) (ready : FirstEvent.Ready d.context a p) (noPart : namesPart p = false)
    (noState : ∀ z, p.root ≠ .state z)
    (locs : ∀ l ∈ sa.locs, ((∃ r, holderOf d.context p = some r) ∧ LiveTargets.LiveRoot a.live l.root ∧ RowBinding.StateRoot d.b l.root) ∨
      (holderOf d.context p = none ∧ l = .path p))
    (nl : RowEdit.lengthPlace d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place = false)
    {T0 : Ty} (root : RowKept.startTy d x.access.place.root = some T0) :
    ∃ T Z, Z.covers x.access.place = true ∧ Whole d u T Z ∧ u.root? Z.root = s.root? Z.root ∧
      ∀ q i, p.steps.getLast? = some (.measure i) → x.access.place = q.below [i] →
        Z.covers q = true ∨ Z ∈ rowHoles d.m.store d.b d.f.act [] := by
  obtain ⟨T, Z, cov, whole, _, live, near⟩ :=
    H.cover_near M.restricts (by rw [bef]; exact M.refs) ev hp ready noPart noState locs nl root
  exact ⟨T, Z, cov, Whole.same (M.same _ live) whole, M.same _ live, near⟩

/-- The value a read or a consumption finds at a written place fits the
place's type. -/
theorem Here.value_at (H : Here d pre e post s prior) {a : AState Ty} {u : Store} (M : Mid d pre s a u)
    {x : RowAccess d.toRowRun} (bef : x.before = u) {sa : SAccess Ty} (ev : x.atEvent pre e sa) {p : RPlace Ty}
    (hp : sa.place = some p) (ready : FirstEvent.Ready d.context a p) (noPart : namesPart p = false)
    (noState : ∀ z, p.root ≠ .state z)
    (locs : ∀ l ∈ sa.locs, ((∃ r, holderOf d.context p = some r) ∧ LiveTargets.LiveRoot a.live l.root ∧ RowBinding.StateRoot d.b l.root) ∨
      (holderOf d.context p = none ∧ l = .path p))
    (lay : layoutTyped d.R.tc d.b p = true)
    {t : Ty} (ty : d.b.placeTy d.R.tc p = some t) {v : Held} (hv : u.get? x.access.place = some v) :
    ∃ w m, v = .owned w ∧ fitsF d.R.tc m t w [] = true := by
  obtain ⟨_, _, _, operand⟩ := x.positions.2 _ _ _ ev
  obtain ⟨sel, _, mem, fresh, edit⟩ := operand p hp
  cases nf : x.access.place.root.isFrozen with
  | true =>
    obtain ⟨o, root⟩ : ∃ o, x.access.place.root = .frozen o := by
      cases hr : x.access.place.root <;> simp [hr, Root.isFrozen] at nf
      exact ⟨_, rfl⟩
    have placed : RowFormedStep.PlaceAt d.R.tc x.before (d.typesAfter x.before x.prior p) t x.access.place := by
      by_cases last : ∃ i, p.steps.getLast? = some (.measure i)
      · obtain ⟨i, last⟩ := last
        obtain ⟨q, ws, S, eq, st, path⟩ := fresh_measure last fresh mem
        exact .inr ⟨measure_ty last ty, wordPos_iff.mpr ⟨q, ws, S, eq, path (measure_bound last ty lay), st⟩⟩
      · exact edit_placed edit (fun i h => last ⟨i, h⟩) ty
    obtain ⟨T, hT⟩ := placed.rooted
    rw [root] at hT
    have whole := hT
    unfold RowRun.typesAfter RowEdit.writtenTy at whole
    obtain ⟨r, value, fit⟩ := (d.contents x.path).of_reachTy _ o T whole
    exact frozen_value (RowEditAccess.lawful d) hT value fit root placed (by rw [bef]; exact hv)
  | false =>
  have fresh := H.fresh_closed (by rw [bef]; exact M.refs) (M.restricts.back ready) fresh mem nf
  rw [RowEdit.editTyped_root (d.typesAfter_of nf)] at edit
  cases nl : RowEdit.lengthPlace d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place with
  | true =>
    have wordy : t = d.R.tc.word := by
      by_cases last : ∃ i, p.steps.getLast? = some (.measure i)
      · obtain ⟨i, last⟩ := last
        exact measure_ty last ty
      · rcases edit_placed edit (fun i h => last ⟨i, h⟩) ty with addr | ⟨eq, _⟩
        · cases (RowEdit.wordPos_untyped (lengthPlace_word nl)).symm.trans addr
        · exact eq
    obtain ⟨_, n, _, _, _, ⟨_, small⟩, value⟩ := lengthPlace_iff.mp nl
    rw [bef, hv] at value
    exact ⟨.int 64 false n, 1, Option.some.inj value, by rw [wordy]; exact number_fits (RowEditAccess.lawful d) small _⟩
  | false =>
  rw [types_at H.before.noBegin x, bef] at fresh edit
  -- a value found at a descriptor word
  have atWord : ∀ {q : Place} {S : Ty} {ws : Path}, x.access.place = q.below ws →
      RowEdit.addressTy d.R.tc u (RowKept.startTy d) q = some S → wordPath d.R.tc S ws = true →
      ∃ w m, v = .owned w ∧ fitsF d.R.tc m d.R.tc.word w [] = true := by
    intro q S ws eq tq path
    obtain ⟨R0, hR0⟩ := root_typed tq
    obtain ⟨T, Z, cov, whole, _⟩ := H.cover_at M bef ev hp ready noPart noState locs nl (T0 := R0)
      (by rw [eq]; exact hR0)
    rw [eq] at cov hv
    rcases whole.over_word tq path cov with cq | ⟨rfl, rfl⟩
    case inr =>
      obtain ⟨o, m, ho, fits⟩ := whole.value
      exact ⟨o, m, Option.some.inj (hv.symm.trans ho), fits⟩
    obtain ⟨o, _, ho, _⟩ := whole.value
    have owned : ∃ w, v = .owned w := by
      obtain ⟨hr, ⟨l, hl⟩⟩ := ov_covers_iff.mp cov
      rw [EntryOccupancy.place_below hr hl.symm, ov_get_path ho] at hv
      obtain ⟨w, _, hw⟩ := Option.map_eq_some_iff.mp hv
      exact ⟨w, hw.symm⟩
    obtain ⟨w, rfl⟩ := owned
    obtain ⟨vq, hvq⟩ := EntriesTyped.get_owned_of_below (wordPath_ne path) hv
    obtain ⟨m, hm⟩ := FitEdit.fit_down (RowEditAccess.lawful d) whole.1 (whole.address cq tq) tq cq hvq
    obtain ⟨k, hk⟩ := word_fits (RowEditAccess.lawful d) path hvq hm hv
    exact ⟨w, k, rfl, hk⟩
  by_cases last : ∃ i, p.steps.getLast? = some (.measure i)
  · obtain ⟨i, last⟩ := last
    obtain ⟨q, ws, S, eq, st, path⟩ := fresh_measure last fresh mem
    rw [measure_ty last ty]
    exact atWord eq st (path (measure_bound last ty lay))
  · rcases edit_placed edit (fun i h => last ⟨i, h⟩) ty with addr | ⟨eq, word⟩
    case inr =>
      obtain ⟨q, ws, S, here, path, st⟩ := wordPos_iff.mp word
      rw [eq]
      exact atWord here st path
    obtain ⟨R0, hR0⟩ := root_typed addr
    obtain ⟨T, Z, cov, whole, _⟩ := H.cover_at M bef ev hp ready noPart noState locs nl hR0
    exact whole.below cov addr hv

/-! ## The operands of the event -/

/-- What the value of an operand is: a literal's own, and at a place of type
`t` one that fits `t`. -/
def LeafGood (d : RowInput C P Ty) (l : Leaf Ty) (h : Option Held) : Prop :=
  (∀ v, l = .lit v → h = some (.owned v)) ∧
  ∀ w t, h = some w → leafTyped d.R.tc d.b t l = true → ∃ v m, w = .owned v ∧ fitsF d.R.tc m t v [] = true

theorem lit_good (v : Owned) : LeafGood d (.lit v) (some (.owned v)) := by
  refine ⟨fun w h => by rw [Leaf.lit.inj h], fun w t h typed => ?_⟩
  obtain rfl := Option.some.inj h
  exact ⟨v, _, rfl, typed⟩

theorem Here.locs_at (H : Here d pre e post s prior) {a : AState Ty} {u : Store} (M : Mid d pre s a u)
    {p : RPlace Ty} (ready : FirstEvent.Ready d.context a p) (noState : ∀ z, p.root ≠ .state z) :
    ∀ l ∈ resolve (d.captures pre).input p,
      ((∃ r, holderOf d.context p = some r) ∧ LiveTargets.LiveRoot a.live l.root ∧ RowBinding.StateRoot d.b l.root) ∨
        (holderOf d.context p = none ∧ l = .path p) := by
  intro l hl
  have good := RowBinding.state_good (d := d.toRowRun) (pre := pre) ⟨e :: post, H.split.symm⟩
  have named := good.resolve_root (p := p) (fun z root => (noState z root).elim) hl
  rw [← M.res p] at hl
  exact (resolve_cases M.inv.declared M.inv.targets ready.1 hl).imp_left fun live => ⟨live.1, live.2, named⟩

omit [Code C P] in
/-- An accepted consumption ends the binding its place is rooted at, and
nothing else of the state that a later operand is resolved with. -/
theorem move_after {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} (inv : RowOwners.RInv c a) (nodup : a.live.Nodup)
    (noState : ∀ z, p.root ≠ .state z) (clean : (useLeaf c a (.use p .move)).2 = []) :
    ∃ y, ownRoot c p = some y ∧ FirstEvent.Restricts a (useLeaf c a (.use p .move)).1 ∧
      RowOwners.RInv c (useLeaf c a (.use p .move)).1 ∧ (useLeaf c a (.use p .move)).1.live.Nodup ∧
      y ∉ (useLeaf c a (.use p .move)).1.live ∧
      ∀ q, resolve (useLeaf c a (.use p .move)).1 q = resolve a q := by
  have accept : accessRejection c a p = none := by
    cases h : accessRejection c a p with
    | none => rfl
    | some r => simp [useLeaf, h] at clean
  obtain ⟨evs, steps, _⟩ := RowEditEvents.useLeaf_steps c a _ clean
  have after := inv.leaves [.use p .move]
  have consume := RowOperands.useLeaf_move_clean clean
  obtain ⟨y, hy⟩ : ∃ y, ownRoot c p = some y := by
    rcases RowOperands.consume_none consume with h | ⟨z, hz⟩
    · exact h
    · exact absurd hz (noState z)
  have state : (useLeaf c a (.use p .move)).1 = consumeEffect c a p := by
    cases counted : countedRejection c c.counted ((resolve a p).map Loc.root) with
    | some r => simp [useLeaf, accept, consume, counted] at clean
    | none => simp [useLeaf, accept, consume, counted]
  have live : (consumeEffect c a p).live = a.live.erase y := by
    unfold consumeEffect
    rw [hy]
    rfl
  refine ⟨y, hy, ?_, after, ?_, ?_, fun q => steps.resolve_eq q⟩
  · rw [state]
    exact FirstEvent.consumes _ _ _
  · rw [state, live]
    exact nodup.sublist List.erase_sublist
  · rw [state, live]
    exact nodup.not_mem_erase

omit [Code C P] in
/-- An access other than a read whose one location is a path of a binding,
through no reference, is in that binding: it enters no frozen value. -/
theorem path_root {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId} {dests : List Place}
    {acc : Access} {sa : SAccess Ty} (matched : accessMatches tc val entry now act dests acc sa = true)
    {p : RPlace Ty} (locs : sa.locs = [Loc.path p]) {y : String} (root : p.root = .binding y)
    (plain : .deref ∉ p.steps) (nonread : acc.kind ≠ .read) : acc.place.root = .binding act y := by
  have plainLoc := matched_plain matched (by simp [locs])
  obtain ⟨l, hl, here⟩ := List.any_eq_true.mp (matched_storage matched plainLoc)
  have stored := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp here).2).2
  replace stored := (Bool.or_eq_true_iff.mp stored).resolve_left (by simpa using nonread)
  rw [locs] at hl
  obtain rfl := List.mem_singleton.mp hl
  have nd : (Loc.path p).known.hasDeref = false := by
    show p.steps.contains .deref = false
    cases h : p.steps.contains .deref with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp h) plain
  obtain ⟨r, hr, cover⟩ := storedRoot nd stored
  have kroot : (Loc.path p).known.root = .binding y := root
  rw [kroot] at hr
  rw [(ov_covers_iff.mp cover).1, ov_reach_one.mp hr]
  rfl

/-- One operand: the state and the store after it, and its value. -/
theorem Here.use_step (H : Here d pre e post s prior) {a : AState Ty} {u : Store} (M : Mid d pre s a u)
    {left right : List (SAccess Ty)} (l : Leaf Ty) (places : ∀ p m, l = .use p m → p ∈ e.places)
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e =
      left ++ (leafAccesses d.widths d.context (d.captures pre).input l ++ right))
    (at' : d.snapshot ((d.captures pre).accesses + left.length) = some u)
    (clean : (useLeaf d.context a l).2 = []) :
    ∃ u', Mid d pre s (useLeaf d.context a l).1 u' ∧
      d.snapshot ((d.captures pre).accesses +
        (left ++ leafAccesses d.widths d.context (d.captures pre).input l).length) = some u' ∧
      LeafGood d l (leafValue d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
        ((d.captures pre).accesses + left.length) l) := by
  cases l with
  | lit v => exact ⟨u, M, by simpa [leafAccesses] using at', lit_good v⟩
  | use p m =>
    have noState := RowOperands.place_not_state d.toRowRun H.mem (places p m rfl)
    have accept : accessRejection d.context a p = none := by
      cases h : accessRejection d.context a p with
      | none => rfl
      | some r => simp [useLeaf, h] at clean
    have ready := FirstEvent.access accept
    have noPart : namesPart p = false := by
      cases h : namesPart p with
      | false => rfl
      | true => simp [accessRejection, placeRejection, h] at accept
    rcases leaf_split d.widths d.context (d.captures pre).input p m with
      ⟨kind, hkind, eq, value⟩ | ⟨rfl, eq, last, _, value⟩
    rotate_left
    · -- a captured length: the reference is read, and nothing after it
      have state : (useLeaf d.context a (.use p .bare)).1 = a := by simp only [useLeaf]; split <;> rfl
      rw [eq] at inside ⊢
      refine ⟨u, by rw [state]; exact M, H.reads_keep _ left right (RowEditEvents.allRead_resolveAccesses _ _ p) inside at',
        fun v h => (by cases h), fun w t hw typed => ?_⟩
      rw [value] at hw
      obtain ⟨_, _, counted⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨n, bound, rfl⟩ := capturedCount_bound counted
      obtain rfl := measure_ty last (beq_iff_eq.mp typed)
      exact ⟨_, 1, rfl, number_fits (RowEditAccess.lawful d) bound _⟩
    obtain ⟨sa, hsa⟩ : ∃ sa : SAccess Ty, sa = ⟨kind, resolve (d.captures pre).input p, false, some p, none⟩ := ⟨_, rfl⟩
    have hplace : sa.place = some p := by rw [hsa]
    have hlocs : sa.locs = resolve (d.captures pre).input p := by rw [hsa]
    have skind : sa.kind = kind := by rw [hsa]
    rw [← hsa] at eq
    rw [eq] at inside
    have at1 := H.reads_keep _ left (sa :: right) (RowEditEvents.allRead_resolveAccesses _ _ p)
      (by simpa using inside) at'
    obtain ⟨x, count, ev⟩ := H.access
      (left := left ++ resolveAccesses d.widths d.context (d.captures pre).input p) (right := right) (sa := sa)
      (by simpa using inside)
    have bef := before_eq count at1
    have made : x.access.kind = sa.kind := kind_eq ev
    have locs := H.locs_at M ready noState
    rw [← hlocs] at locs
    have found : leafValue d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
        ((d.captures pre).accesses + left.length) (.use p m) = u.get? x.access.place := by
      have index : (d.captures pre).accesses + left.length +
          (resolveAccesses d.widths d.context (d.captures pre).input p).length =
          (RowEvent.accesses x.prior).length := by
        rw [count, List.length_append, Nat.add_assoc]
      rw [value, index, ← bef]
      exact x.found
    have good : LeafGood d (.use p m) (u.get? x.access.place) := by
      refine ⟨fun v h => (by cases h), fun w t hw typed => ?_⟩
      exact H.value_at M bef ev hplace ready noPart noState locs (H.layout (places p m rfl)) (by simpa [leafTyped] using typed) hw
    have next := after_eq count
    rw [found]
    refine ⟨x.after, ?_, by rw [eq]; simpa [Nat.add_assoc] using next, good⟩
    cases m with
    | bare =>
      have same := advance_read x.advance (made.trans (skind.trans hkind))
      have state : (useLeaf d.context a (.use p .bare)).1 = a := by simp [useLeaf, accept]
      rw [state, same, bef]
      exact M
    | move =>
      obtain ⟨y, hy, narrow, inv, nodup, gone, res⟩ := move_after M.inv M.nodup noState clean
      refine ⟨M.restricts.trans narrow, inv, nodup, fun q => (res q).trans (M.res q), fun R hR => ?_⟩
      obtain ⟨proot, pown, plain⟩ := RowOperands.ownRoot_some hy
      obtain ⟨_, matched, _⟩ := x.positions.2 _ _ _ ev
      have wroot : x.access.place.root = .binding d.f.act y :=
        path_root matched (hlocs.trans (RowEditEvents.resolve_own hy)) proot plain
          (by rw [made, skind, hkind]; intro e; cases e)
      have ne : x.access.place.root ≠ R := by
        intro eq'
        rw [wroot] at eq'
        exact gone ((hR y eq'.symm).2 pown)
      rw [RowOperands.advance_root x.advance R fun _ => ne, bef]
      exact M.same R fun n eq' => ⟨(hR n eq').1, fun own => narrow.live n ((hR n eq').2 own)⟩

theorem useFrom_rs (c : Ctx Ty) : ∀ (ls : List (Leaf Ty)) (a : AState Ty) (rs : List OwnRejection),
    (RowEditEvents.useFrom c ls a rs).2 = [] → rs = []
  | [], _, _, h => h
  | l :: ls, a, rs, h => by
    have h' : (RowEditEvents.useFrom c ls (useLeaf c a l).1 (rs ++ (useLeaf c a l).2)).2 = [] := h
    exact (List.append_eq_nil_iff.mp (useFrom_rs c ls _ _ h')).1

/-- The operands of a source, in order. -/
theorem Here.leaves_step (H : Here d pre e post s prior) :
    ∀ (ls : List (Leaf Ty)) {a : AState Ty} {u : Store} (_ : Mid d pre s a u) {left right : List (SAccess Ty)}
      {rs : List OwnRejection}, (∀ l ∈ ls, ∀ p m, l = .use p m → p ∈ e.places) →
      evAccesses d.widths d.context (d.captures pre).input pre.length e =
        left ++ (ls.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++ right) →
      d.snapshot ((d.captures pre).accesses + left.length) = some u →
      (RowEditEvents.useFrom d.context ls a rs).2 = [] →
      ∃ u', Mid d pre s (RowEditEvents.useFrom d.context ls a rs).1 u' ∧
        d.snapshot ((d.captures pre).accesses +
          (left ++ ls.flatMap (leafAccesses d.widths d.context (d.captures pre).input)).length) = some u' ∧
        (leafValues d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
          ((d.captures pre).accesses + left.length) ls).length = ls.length ∧
        ∀ (i : Nat) l h, ls[i]? = some l →
          (leafValues d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
            ((d.captures pre).accesses + left.length) ls)[i]? = some h → LeafGood d l h
  | [], a, u, M, left, right, rs, _, _, at', _ =>
    ⟨u, M, by simpa using at', rfl, fun i l h hl => by simp at hl⟩
  | l :: ls, a, u, M, left, right, rs, places, inside, at', clean => by
    have clean' : (RowEditEvents.useFrom d.context ls (useLeaf d.context a l).1
        (rs ++ (useLeaf d.context a l).2)).2 = [] := clean
    have one := (List.append_eq_nil_iff.mp (useFrom_rs d.context ls _ _ clean')).2
    obtain ⟨u1, M1, at1, good⟩ := H.use_step M (left := left)
      (right := ls.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++ right) l
      (places l (List.mem_cons_self ..)) (by simpa using inside) at' one
    obtain ⟨u2, M2, at2, len, rest⟩ := H.leaves_step ls M1
      (left := left ++ leafAccesses d.widths d.context (d.captures pre).input l) (right := right)
      (fun z hz => places z (List.mem_cons_of_mem _ hz)) (by simpa using inside) at1 clean'
    have shift : (d.captures pre).accesses + (left ++ leafAccesses d.widths d.context (d.captures pre).input l).length =
        (d.captures pre).accesses + left.length +
          (leafAccesses d.widths d.context (d.captures pre).input l).length := by
      simp [Nat.add_assoc]
    rw [shift] at len rest
    refine ⟨u2, M2, by simpa using at2, by simp [leafValues, len], ?_⟩
    intro i l' h hl hv
    cases i with
    | zero =>
      simp only [leafValues, List.getElem?_cons_zero, Option.some.injEq] at hl hv
      subst hl
      subst hv
      exact good
    | succ i =>
      simp only [leafValues, List.getElem?_cons_succ] at hl hv
      exact rest i l' h hl hv

/-- The arguments of a self-tail call, in order. -/
theorem Here.args_step (H : Here d pre e post s prior) :
    ∀ (args : List (Arg Ty)) {a : AState Ty} {u : Store} (_ : Mid d pre s a u) {left right : List (SAccess Ty)}
      {rs : List OwnRejection}, (∀ l, Arg.own l ∈ args → ∀ p m, l = .use p m → p ∈ e.places) →
      evAccesses d.widths d.context (d.captures pre).input pre.length e =
        left ++ (args.flatMap (RowOperands.argAccesses d.widths d.context (d.captures pre).input) ++ right) →
      d.snapshot ((d.captures pre).accesses + left.length) = some u →
      (RowEditEvents.argsFrom d.context args a rs).2 = [] →
      ∃ u', Mid d pre s (RowEditEvents.argsFrom d.context args a rs).1 u' ∧
        d.snapshot ((d.captures pre).accesses +
          (left ++ args.flatMap (RowOperands.argAccesses d.widths d.context (d.captures pre).input)).length) = some u'
  | [], a, u, M, left, right, rs, _, _, at', _ => ⟨u, M, by simpa using at'⟩
  | .own l :: args, a, u, M, left, right, rs, places, inside, at', clean => by
    rw [RowEditEvents.argsFrom_own] at clean ⊢
    have one := (List.append_eq_nil_iff.mp (RowEditEvents.argsFrom_rs d.context args _ _ clean)).2
    obtain ⟨u1, M1, at1, _⟩ := H.use_step M (left := left)
      (right := args.flatMap (RowOperands.argAccesses d.widths d.context (d.captures pre).input) ++ right) l
      (places l (List.mem_cons_self ..)) (by simpa [RowOperands.argAccesses] using inside) at' one
    obtain ⟨u2, M2, at2⟩ := H.args_step args M1
      (left := left ++ leafAccesses d.widths d.context (d.captures pre).input l) (right := right)
      (fun z hz => places z (List.mem_cons_of_mem _ hz)) (by simpa [RowOperands.argAccesses] using inside) at1 clean
    exact ⟨u2, M2, by simpa [RowOperands.argAccesses] using at2⟩
  | .ref p :: args, a, u, M, left, right, rs, places, inside, at', clean => by
    rw [RowEditEvents.argsFrom_ref] at clean ⊢
    have at1 := H.reads_keep _ left (args.flatMap (RowOperands.argAccesses d.widths d.context (d.captures pre).input) ++ right)
      (RowEditEvents.allRead_resolveAccesses _ _ p) (by simpa [RowOperands.argAccesses] using inside) at'
    obtain ⟨u2, M2, at2⟩ := H.args_step args M
      (left := left ++ resolveAccesses d.widths d.context (d.captures pre).input p) (right := right)
      (fun z hz => places z (List.mem_cons_of_mem _ hz)) (by simpa [RowOperands.argAccesses] using inside) at1 clean
    exact ⟨u2, M2, by simpa [RowOperands.argAccesses] using at2⟩

end Row

end Kernel.RowShape
