import Whitefoot.OwnProofs.TakenPlaces
import Whitefoot.OwnProofs.ExchangeEvents

/-!
# The accesses of an end take go on (part L4)

An end take reads a window's three descriptor words, consumes its last slot,
writes the window's length, and writes the element into the variable it binds.

The length just read is above the last slot's offset, so that slot is filled
where the window is as the boundary before the event left it (`last_itself`).
The length word lies beside the slots, so the element taken is not above it,
and a place that has an element is no map (`keyed_empty`): the write of the
length goes on (`length_goes`).
-/

namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

section Static
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty} {b : RPlace Ty} {t : Ty} {w : Nat}

/-- A storage whose last slot a place may name is one whose descriptor words it
may name. -/
theorem word_typed {tc : TypeCells Ty} {body : Body Ty} (ty : body.placeTy tc b = some t)
    (typed : stepsTyped tc body (b.extend [.part t .last]) = true) (small : w < Layout.slots) :
    stepsTyped tc body (b.extend [.measure w]) = true := by
  have slot : (b.extend [.part t .last]).steps.any StepR.isSlot = true := by
    simp [RPlace.extend, StepR.isSlot]
  unfold stepsTyped at typed ⊢
  rw [slot] at typed
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at typed
  obtain ⟨root, all⟩ := typed
  have length : ∀ s : StepR Ty, (b.extend [s]).steps.length = b.steps.length + 1 := fun s => by simp [RPlace.extend]
  have whole : ∀ s : StepR Ty, (b.extend [s]).take b.steps.length = b := fun s => by
    simp [RPlace.take, RPlace.extend]
  have last : ∀ s : StepR Ty, (b.extend [s]).steps[b.steps.length]? = some s := fun s => by simp [RPlace.extend]
  have all := List.all_eq_true.mp all
  refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr fun n hn => ?_⟩))
  · rw [← root]
    obtain ⟨r, steps⟩ := b
    cases r <;> cases steps <;> rfl
  · have hn := List.mem_range.mp hn
    rw [length] at hn
    have here := all n (List.mem_range.mpr (by rw [length]; exact hn))
    by_cases lt : n < b.steps.length
    · have take : ∀ s : StepR Ty, (b.extend [s]).take n = b.take n := fun s => by
        simp [RPlace.take, RPlace.extend, List.take_append_of_le_length (Nat.le_of_lt lt)]
      have get : ∀ s : StepR Ty, (b.extend [s]).steps[n]? = b.steps[n]? := fun s => by
        simp [RPlace.extend, List.getElem?_append_left lt]
      unfold slotStepTyped at here ⊢
      simp only [take, get, length] at here ⊢
      exact here
    · obtain rfl : n = b.steps.length := by omega
      unfold slotStepTyped at here ⊢
      simp only [whole, last, length, ty, Bool.and_eq_true] at here ⊢
      simp [measureStepTyped, here.1, small]

theorem named_word (named : Named c a b) (ty : c.body.placeTy c.tc b = some t)
    (typed : stepsTyped c.tc c.body (b.extend [.part t .last]) = true) (small : w < Layout.slots) :
    Named c a (b.extend [.measure w]) := by
  refine ⟨word_typed ty typed small, named.root, fun s hs i hi => ?_⟩
  rcases List.mem_append.mp hs with hs | hs
  · exact named.syms s hs i hi
  · rw [List.mem_singleton.mp hs] at hi
    cases hi

theorem ready_word (ready : FirstEvent.Ready c a b) : FirstEvent.Ready c a (b.extend [.measure w]) :=
  ⟨fun x hx => ready.1 x ((FirstEvent.holder_extend c b [.measure w] (by simp)).symm.trans hx),
    fun x hx => ready.2 x ((FirstEvent.owner_extend c b [.measure w] (by simp)).symm.trans hx)⟩

omit [DecidableEq Ty] in
theorem parts_word (parts : namesPart b = false) : namesPart (b.extend [.measure w]) = false := by
  have h := cut_parts parts b.steps.length w
  rwa [show b.take b.steps.length = b by simp [RPlace.take]] at h

/-- A map read as a window has no elements: its entries are no words, and the
first number of a map's table of numbers is zero. -/
theorem keyed_empty {s : Store} {q : Place} {m : Sparse} (get : s.get? q = some (.owned (.keyed m))) {n : Nat}
    (word : wordAt s q Layout.len = some n) : n = 0 := by
  unfold wordAt at word
  rw [ov_get_below get] at word
  cases h : m.find? Layout.len with
  | none =>
    cases kind : m.numbers with
    | false => simp [Owned.at?, Sparse.get, Sparse.unpack, Sparse.absent, h, kind] at word
    | true =>
      simp [Owned.at?, Sparse.get, Sparse.unpack, Sparse.absent, h, kind] at word
      exact word.symm
  | some ps => cases ps <;> simp [Owned.at?, Sparse.get, Sparse.unpack, h] at word

end Static

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
variable {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)} {sa : SAccess Ty}
  {acc : Access} {value : Option Held} {b : RPlace Ty} {t : Ty} {x : String}

/-- The last slot of a window that is as the boundary before the event left it
is there and holds an owned value. -/
theorem last_itself (I : Inside d pre post e) (U : Usable I (d.after pre) [] [] [] b)
    (under : ∀ l ∈ resolve (d.after pre) (b.extend [.part t .last]),
      underRow d.R.tc (d.R.pr d.fn d.j) d.b.row true l = true) {dests : List Place}
    (matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store d.store d.f.act dests acc
      (itsAccess d pre .consume (b.extend [.part t .last])) = true)
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc (itsAccess d pre .consume (b.extend [.part t .last])) = true) :
    (OwnOrigin d.context d.store d.f.act (boundSoFar d.f.act d.events) b acc.place.root ∧
      d.store.placeExists acc.place = true ∧ d.store.holds acc.place = true) ∧
      ∃ w, d.store.get? acc.place = some (.owned w) := by
  have kind : acc.kind = .consume := (RowOwners.match_loc matched).1
  obtain ⟨l, hl, stores⟩ := match_stored matched (by simp [kind])
  have through : holderOf d.context (b.extend [.part t .last]) = holderOf d.context b :=
    FirstEvent.holder_extend _ _ _ (by simp)
  have plain : holderOf d.context b = none → .deref ∉ b.steps := fun none_ mem =>
    Usable.plain held (through.trans none_) (List.mem_append_left _ mem)
  have placed : Placed d.context [] l :=
    U.operands.placed I.good U.dead U.ready U.no_state plain (q := b.extend [.part t .last]) rfl through hl
  have ground := ground_at I.transfers I.ordinary I.path₁ I.S I.B U.operands U.dead U.carries U.ready U.captured
    (W := acc.place) (by simp) (.inr ⟨l, placed, _, under l hl, stores⟩)
  obtain ⟨T, _, address⟩ := consume_address kind held
  have rooted : ∃ u, d.R.rootTy d.st.frames d.store acc.place.root = some u := by
    obtain ⟨u, top, _⟩ := Option.bind_eq_some_iff.mp address
    exact ⟨u, top⟩
  simp only [accessHeld] at held
  split at held
  case h_2 => cases held
  rename_i sel fresh
  obtain ⟨q, n, first, base, ⟨k, at_⟩, parent, bound, shape, one⟩ :=
    last_base fresh (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).1)
  have direct := RowTail.fresh_noDeref first
  -- no typed place holds the length of selected entries
  have typed : ∀ {Z : Place} {U : Ty}, RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) Z = some U →
      RowEdit.lengthPlace d.R.tc d.store (d.R.rootTy d.st.frames d.store) Z = false := by
    intro Z U ty
    refine Bool.eq_false_iff.mpr fun len => ?_
    rw [RowEdit.wordPos_untyped (lengthPlace_word len)] at ty
    cases ty
  have no : ∀ t w, StepR.part t w ∉ (writtenSteps d.context b).2 := by
    intro t w bad
    have : namesPart b = true := List.any_eq_true.mpr ⟨_, written_sub bad, rfl⟩
    rw [U.parts] at this
    cases this
  unfold RowEdit.fresh at first
  rw [RowTail.resolve_split] at first
  cases begin_ : RowTail.startSel d.context (formationStore d.m.store d.store d.f.act b.root) d.f.act
      (boundSoFar d.f.act d.events) b with
  | none =>
    rw [begin_, FormedFit.fold_none] at first
    cases first
  | some z =>
    rw [begin_] at first
    have above : q.covers acc.place = true := by
      rw [at_]
      exact ov_covers_below _ _
    have start := start_good ground plain U.named.root begin_
    have walk := walk_way (W := acc.place) (law d) (gone := []) (by simp) _ no
      (fun z hz over => start.2 z hz over (typed address)) first rooted
    have walk := (walk q (List.mem_singleton_self q)).resolve_right (by
      rw [typed (RowEdit.storage_facts base).1]
      simp)
    have origin : OwnOrigin d.context d.store d.f.act (boundSoFar d.f.act d.events) b acc.place.root := by
      obtain ⟨y, hy, over⟩ := fresh_reach _ z direct first q (Sel.places_reach (List.mem_singleton_self q))
      rw [(ov_covers_iff.mp above).1, (ov_covers_iff.mp over).1]
      exact start.1 y hy
    have way := way_step (W := acc.place) (d := acc.place) (gone := []) (law d) (by simp) parent bound shape one
      (by simp) (List.mem_singleton_self _) (ov_covers_refl _) walk
    have good : FormedFit.Good d.R.tc d.store (d.R.rootTy d.st.frames d.store) [] acc.place := by
      rcases way with good | ⟨Z, _, _, _, over, ne, low⟩
      · exact good
      · exact (ne (covers_antisymm over low)).elim
    obtain ⟨there, fit⟩ := FormedFit.good_at good (.inl address)
    obtain ⟨w, get, _⟩ := holdsFit_get fit rfl
    exact ⟨⟨origin, there, RowHeldFit.holds_of_fit fit rfl⟩, w, get⟩

/-- The accesses of an end take. -/
theorem pop_shape (ty : d.b.placeTy d.R.tc b = some t) : accs d pre (.pop b x) =
    resolveAccesses d.widths d.context (d.after pre) b ++
      [itsAccess d pre .read (b.extend [.measure Layout.len]), itsAccess d pre .read (b.extend [.measure Layout.head]),
        itsAccess d pre .read (b.extend [.measure Layout.cap]), itsAccess d pre .consume (b.extend [.part t .last]),
        itsAccess d pre .write (b.extend [.measure Layout.len]), ⟨.write, [bindingLoc x], false, none, none⟩] := by
  have ty : d.context.body.placeTy d.context.tc b = some t := ty
  have word : ∀ w, (resolve (d.after pre) b).map (·.extend [.measure w]) =
      resolve (d.after pre) (b.extend [.measure w]) := fun w => StateLanding.resolve_extend_step _ _ (by simp)
  have last : (resolve (d.after pre) b).map (·.extend [.part t .last]) =
      resolve (d.after pre) (b.extend [.part t .last]) := StateLanding.resolve_extend_step _ _ (by simp)
  simp only [accs, evAccesses, ty, Option.map_some, wordRead, word, last]

/-- What the judgment gives of the window. -/
theorem pop_ready (I : Inside d pre post (.pop b x)) : FirstEvent.Ready d.context (d.after pre) b ∧
    namesPart b = false ∧ Named d.context (d.after pre) b ∧
    ∃ t, d.b.placeTy d.R.tc b = some t ∧ stepsTyped d.context.tc d.context.body (b.extend [.part t .last]) = true := by
  have ok : accessRejection d.context (d.after pre) b = none := by
    have clean := d.clean I.split
    simp only [evStep, popStep] at clean
    split at clean
    · simp at clean
    · assumption
  refine ⟨FirstEvent.access ok, no_part ok, I.typed.2 b (by simp [Ev.places]), ?_⟩
  have typed := I.typed.1
  simp only [evTyped] at typed
  split at typed
  · rename_i t ty
    exact ⟨t, ty, (Bool.and_eq_true_iff.mp typed).1⟩
  · cases typed

section Pop
variable (I : Inside d pre post (.pop b x)) (ready : FirstEvent.Ready d.context (d.after pre) b)
  (parts : namesPart b = false) (named : Named d.context (d.after pre) b)
include I ready parts named

/-- The consumption of the last slot goes on. -/
theorem last_goes (eq : accs d pre (.pop b x) = left ++ itsAccess d pre .consume (b.extend [.part t .last]) :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (reads : ∀ s ∈ left, s.kind = .read) (T : Tries d acc value (itsAccess d pre .consume (b.extend [.part t .last]))) :
    GoesOn d acc := by
  have mem : itsAccess d pre .consume (b.extend [.part t .last]) ∈ accs d pre (.pop b x) := by rw [eq]; simp
  have U := bare_usable I eq count reads ready parts named
  have kind : acc.kind = .consume := (RowOwners.match_loc T.matched).1
  obtain ⟨l, hl, stores⟩ := match_stored T.matched (by simp [kind])
  obtain ⟨⟨origin, there, holds⟩, _⟩ := last_itself I U (I.under mem) T.matched T.held
  have through : holderOf d.context (b.extend [.part t .last]) = holderOf d.context b :=
    FirstEvent.holder_extend _ _ _ (by simp)
  have plain : holderOf d.context b = none → .deref ∉ b.steps := fun none_ mem =>
    Usable.plain T.held (through.trans none_) (List.mem_append_left _ mem)
  have placed : Placed d.context [] l :=
    U.operands.placed I.good U.dead U.ready U.no_state plain (q := b.extend [.part t .last]) rfl through hl
  refine advance T.starts T.plain there (fun _ => holds) (fun rd => ?_) (fun _ => ?_) fun w => ?_
  · rw [kind] at rd
    cases rd
  · refine write_admitted I.ordinary I.path₁ I.S I.B U.carries.refs I.states I.headers (p := b.extend [.part t .last])
      (fun y hy => ready.1 y (through.symm.trans hy)) ?_ (I.writable mem (by simp)) placed.2 (I.under mem l hl) stores
    unfold OwnOrigin at origin ⊢
    rw [through]
    exact origin
  · rw [kind] at w
    cases w

/-- The write of the length after it goes on. -/
theorem length_goes (eq : accs d pre (.pop b x) =
      (left ++ [itsAccess d pre .consume (b.extend [.part t .last])]) ++
        itsAccess d pre .write (b.extend [.measure Layout.len]) :: [⟨.write, [bindingLoc x], false, none, none⟩])
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + (left.length + 1))
    (reads : ∀ s ∈ left, s.kind = .read)
    (ty : d.b.placeTy d.R.tc b = some t)
    (typed : stepsTyped d.context.tc d.context.body (b.extend [.part t .last]) = true)
    (T : Tries d acc value (itsAccess d pre .write (b.extend [.measure Layout.len]))) : GoesOn d acc := by
  have mem : itsAccess d pre .write (b.extend [.measure Layout.len]) ∈ accs d pre (.pop b x) := by rw [eq]; simp
  have shape : accs d pre (.pop b x) = left ++ ⟨.consume, resolve (d.after pre) (b.extend [.part t .last]), false,
      some (b.extend [.part t .last]), none⟩ :: [itsAccess d pre .write (b.extend [.measure Layout.len]),
        ⟨.write, [bindingLoc x], false, none, none⟩] := by
    rw [eq, List.append_assoc]
    rfl
  have mem₂ : itsAccess d pre .consume (b.extend [.part t .last]) ∈ accs d pre (.pop b x) := by rw [shape]; simp
  have valid : ∀ y, holderOf d.context b = some y → FirstEvent.Valid (d.after pre).holders y := ready.1
  -- the store the element was taken from
  obtain ⟨row₂, s₂, acc₂, path₂, a, same, _, held₂, ⟨E⟩⟩ := emptied_at I (gone := []) shape reads (by omega) (by simp)
    (fun i s low high _ _ => absurd high (by omega)) (fun path a size _ matched held =>
      (last_itself (I.recut path) (bare_usable (I.recut path) shape size reads ready parts named) (I.under mem₂) matched
        held).2)
  simp only [accessHeld] at held₂
  split at held₂
  case h_2 => cases held₂
  rename_i sel₂ fresh₂
  obtain ⟨q, n, first₂, _, ⟨k, taken⟩, _, bound, _, _⟩ :=
    last_base fresh₂ (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held₂).1).1)
  have reach₂ : Reaches I b (.one q) := reaches_of_fresh (I.recut path₂) same named.root valid first₂
  -- where the length is
  have held := T.held
  simp only [accessHeld] at held
  split at held
  case h_2 => cases held
  rename_i sel fresh
  have off : ∀ R, Off d [] R := fun _ _ h => by cases h
  rcases word_base fresh (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).1) with
    ⟨q₁, first, at_, _⟩ | ⟨_, base, es, first⟩
  rotate_left
  · -- the element taken was in one window, not in a range
    cases reach₂.same (E.reaches_under named.root valid first (R := base.root)
      (fun _ h => (RowTail.under_anchor h).symm) (off _))
  obtain rfl : q = q₁ := Sel.one.inj
    (reach₂.same (E.reaches named.root valid first (List.mem_singleton_self _) (off _)))
  have beside : a.place.covers acc.place = false := by
    have apart := FitEdit.word_apart (p := q) (W := a.place) (j := k) (i := Layout.len) (by
      rw [taken]
      exact ov_covers_refl _) (by decide)
    refine Bool.eq_false_iff.mpr fun c => ?_
    rw [at_] at c
    simp [Place.overlaps, c] at apart
  have U : Usable I (d.after pre) [] [] [a.place] (b.extend [.measure Layout.len]) :=
    ⟨.start I.inv I.good.liveNodup, by simp, E.carries, ready_word ready, named_word named ty typed (by decide),
      parts_word parts, by
      rintro y ⟨s, hs, i, hi, z, found, rfl⟩
      refine ⟨(named_word named ty typed (w := Layout.len) (by decide)).syms s hs i hi z found, by simp, ?_⟩
      intro g hg
      rw [List.mem_singleton.mp hg, taken]
      refine Bool.eq_false_iff.mpr fun c => ?_
      have := (ov_covers_iff.mp c).2.length_le
      simp [Place.below, Place.binding] at this⟩
  have only : ∀ g ∈ [a.place], g.covers acc.place = false := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact beside
  obtain ⟨⟨origin, there, _⟩, _⟩ := U.itself (I.under mem) T.matched T.held only
  have kind : acc.kind = .write := (RowOwners.match_loc T.matched).1
  refine advance T.starts T.plain there (fun no => absurd kind no) (fun rd => ?_) (fun _ => ?_) fun _ v hv => ?_
  · rw [kind] at rd
    cases rd
  · exact U.writes (by simp) (I.under mem) (I.writable mem (by simp)) T.matched T.held origin
  -- the value written is a word
  obtain ⟨w, entry, stores⟩ := T.wrote I eq (by rw [count, List.length_append]; rfl) hv
  rw [eq] at entry
  have entry := AttemptsRealized.entry_index (i := 0) (by simp) _ _ (by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · rw [reads s hs]
      simp
    · rw [List.mem_singleton.mp hs]
      simp) entry
  obtain rfl := Option.some.inj (show some (Written.value (heldPred _)) = some w from entry)
  have found := stored_value stores
  obtain ⟨w, rfl⟩ : ∃ w, v = .owned w := by
    unfold heldPred at found
    split at found
    · exact ⟨_, (Option.some.inj found).symm⟩
    · cases found
  refine ReturnWrites.put_part (Bool.and_eq_true_iff.mp there).2 fun m parent _ => ?_
  -- the window is no map
  exfalso
  have up : (⟨acc.place.root, acc.place.path.dropLast⟩ : Place) = q := by
    rw [at_]
    simp [Place.below]
  rw [up] at parent
  have after : E.after.get? q = some (.owned (.keyed m)) := (RowTail.get_congr (E.rest _ (off _))).symm.trans parent
  have head := RowKept.Edit.head (q := q) (.inr ⟨_, E.put⟩ : RowKept.Edit E.before E.after a.place) (by
    intro c
    rw [taken] at c
    have := (ov_covers_iff.mp c).2.length_le
    simp only [Place.below, List.length_append, List.length_cons, List.length_nil] at this
    omega)
  rw [after] at head
  obtain ⟨m', before⟩ : ∃ m', E.before.get? q = some (.owned (.keyed m')) := by
    generalize E.before.get? q = held at head ⊢
    cases head <;> exact ⟨_, rfl⟩
  have before : s₂.get? q = some (.owned (.keyed m')) :=
    (RowTail.get_congr ((same _).trans (E.same _).symm)).trans before
  simp only [Sel.stepBound, Sel.len?] at bound
  obtain ⟨len, word, lt⟩ := any_witness bound
  obtain rfl := keyed_empty before word
  simp at lt

end Pop

/-- Each access of an end take goes on. -/
theorem pop_goes (I : Inside d pre post (.pop b x)) (eq : accs d pre (.pop b x) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (T : Tries d acc value sa) :
    GoesOn d acc := by
  obtain ⟨ready, parts, named, t, ty, typed⟩ := pop_ready I
  have whole := eq
  rw [pop_shape ty] at whole
  rcases resolve_split I ready parts named (l₀ := []) rfl (by simp) whole eq count T with go | ⟨l, rfl, rest⟩
  · exact go
  have quiet : ∀ {xs : List (SAccess Ty)}, (∀ s ∈ xs, s.kind = .read) →
      ∀ s ∈ resolveAccesses d.widths d.context (d.after pre) b ++ xs, s.kind = .read := by
    intro xs all s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact resolveAccesses_read hs
    · exact all s hs
  have mem : sa ∈ accs d pre (.pop b x) := by rw [eq]; simp
  have word : ∀ w, w < Layout.slots → itsAccess d pre .read (b.extend [.measure w]) = sa →
      (∀ s ∈ l, s.kind = .read) → GoesOn d acc := by
    rintro w small rfl all
    exact (bare_usable I eq count (quiet all) (ready_word ready) (parts_word parts)
      (named_word named ty typed small)).takes (by simp) mem T (by simp)
  rcases l with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, l⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at rest
  · exact word _ (by decide) rest.1 (by simp)
  · obtain ⟨rfl, here, _⟩ := rest
    exact word _ (by decide) here (by simp)
  · obtain ⟨rfl, rfl, here, _⟩ := rest
    exact word _ (by decide) here (by simp)
  · obtain ⟨rfl, rfl, rfl, rfl, _⟩ := rest
    exact last_goes I ready parts named eq count (quiet (by simp)) T
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := rest
    refine length_goes I ready parts named (left := resolveAccesses d.widths d.context (d.after pre) b ++
      [itsAccess d pre .read (b.extend [.measure Layout.len]), itsAccess d pre .read (b.extend [.measure Layout.head]),
        itsAccess d pre .read (b.extend [.measure Layout.cap])]) ?_ ?_ (quiet (by simp)) ty typed T
    · rw [eq]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · rw [count]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := rest
    exact bound_goes I T rfl rfl
  · simp at rest

end EventCut
end Kernel
