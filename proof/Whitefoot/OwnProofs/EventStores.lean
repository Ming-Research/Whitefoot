import Whitefoot.EventReads
import Whitefoot.OwnProofs.CallReplay
import Whitefoot.OwnProofs.EventPlaces
import Whitefoot.OwnProofs.RowPrefixWindows

/-!
# What the store inside an event keeps of the store before it (part L4)

An event reads and consumes places in stores that its own accesses changed.
Before a read or a consumption it has only read, taken operands and, in an
update, taken its target (`Since`). This file says what the store then still
holds (`Bridge`): each reference variable its reference, each root its type,
and at the place `p` the access is of, the value and the type the store before
the event has there.

- A place that is a part of a type, or a descriptor word, holds a value of
  that type where a place that covers it holds one of its own type
  (`fits_at`).
- After reads and taken operands alone, every root but the bindings taken is
  as before the event (`moves_taken`, `bridge_took`).
- An update that took its target has emptied one more place. What is read
  after it is not under that place, whose value is gone, and is not above it
  either, since the judgment keeps the target apart from the other arguments
  and compares them in the state before the event (`bridge_emptied`).

Neither a row's code nor a run occurs here: the facts are those a
`BoundaryFacts` states of a frame, and the moves an event makes from there.
-/

namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

section Geometry

/-- The elements a stored range selects are slots of its base. -/
theorem held_sibs {s : Store} (ranges : rangesWellFormed s = true) {r : Root} {held : Held} {z : Sel}
    (stored : s.root? r = some held) (sel : held.sel? = some z) : SibsO (some z) := by
  cases held with
  | owned v => cases sel
  | ref q ks => cases sel; trivial
  | range b es ks => cases sel; exact (ov_root_range ranges stored).1

theorem sibs_under {z : Sel} (sibs : SibsO (some z)) : RowTail.under (RowTail.anchor z).root z := by
  cases z with
  | one q => rfl
  | elems b es =>
    refine ⟨rfl, fun e he => ?_⟩
    obtain ⟨k, rfl⟩ := sibs e he
    rfl

end Geometry

section Walks
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {s u : Store} {rt rt' : Root → Option Ty}
  {R : Root}

omit [DecidableEq Ty] in
/-- A step from a selection under the root `R` reads the store at `R` alone. -/
theorem projection_congr (root : u.root? R = s.root? R) (types : rt' R = rt R) {x y : Sel} {a : StepR Ty}
    (hx : RowTail.under R x) (h : CallReplay.Projection tc val s rt x a y) :
    CallReplay.Projection tc val u rt' x a y ∧ RowTail.under R y := by
  have plain : (.deref : StepR Ty) ∉ [a] := fun m => h.direct (List.mem_singleton.mp m).symm
  have formed : [a].foldl (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val s sel a) (some x) =
      some y := h.formed
  have below := RowTail.fold_under [a] x y hx plain formed
  refine ⟨⟨?_, h.direct, ?_, ?_, ?_⟩, below⟩
  · exact RowTail.fold_congr [a] x y plain formed (by rw [RowTail.under_anchor below]; exact root.symm)
  · rintro q rfl slot
    obtain ⟨t, at_⟩ := h.storage q rfl slot
    have hq : q.root = R := hx
    exact ⟨t, (RowTail.storageAt_congr (by rw [hq]; exact root) (by rw [hq]; exact types)).trans at_⟩
  · intro tag i eq
    obtain ⟨q, hp, ps, rfl, get⟩ := h.variant tag i eq
    have hq : q.root = R := hx
    exact ⟨q, hp, ps, rfl, (RowTail.get_congr (by rw [hq]; exact root)).trans get⟩
  · rintro i b es ha rfl
    obtain ⟨z, n, t, eq, storage, keyed, value⟩ := lengthPlace_iff.mp (h.length i b es ha rfl)
    have hb : b.root = R := hx.1
    have hz : z.root = R := (congrArg Place.root eq).symm.trans hb
    exact lengthPlace_iff.mpr ⟨z, n, t, eq,
      (RowTail.storageAt_congr (by rw [hz]; exact root) (by rw [hz]; exact types)).trans storage, keyed,
      (RowTail.get_congr (p := b.below [Layout.lengths, es.length])
        (show u.root? b.root = s.root? b.root by rw [hb]; exact root)).trans value⟩

omit [DecidableEq Ty] in
theorem walk_congr (root : u.root? R = s.root? R) (types : rt' R = rt R) {x y : Sel} {ss : List (StepR Ty)}
    (h : CallReplay.Walk tc val s rt x ss y) : RowTail.under R x → CallReplay.Walk tc val u rt' x ss y := by
  induction h with
  | nil => exact fun _ => .nil _
  | cons head _ ih =>
    intro hx
    obtain ⟨head, hy⟩ := projection_congr root types hx head
    exact .cons head (ih hy)

/-- What holds of each place under one it holds of, and of the places written
steps start from, holds of the places they select, but for the length of
selected entries. -/
theorem steps_cover {G : Place → Prop} (down : ∀ {q d : Place}, q.covers d = true → G q → G d) :
    ∀ (ss : List (StepR Ty)) (x : Sel) {z : Sel},
      ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) (some x) = some z →
      (∀ d ∈ x.places, G d ∨ RowEdit.lengthPlace tc s rt d = true) →
      ∀ d ∈ z.places, G d ∨ RowEdit.lengthPlace tc s rt d = true
  | [], x, z, h, start => by
    obtain rfl := Option.some.inj h
    exact start
  | a :: ss, x, z, h, start => by
    rw [List.foldl_cons, Option.bind_some] at h
    cases hy : RowEdit.freshStep tc val s rt x a with
    | none =>
      rw [hy, FormedFit.fold_none] at h
      cases h
    | some y =>
      rw [hy] at h
      refine steps_cover down ss y h ?_
      unfold RowEdit.freshStep formationStep at hy
      split at hy
      · rename_i parent
        split at hy
        · rename_i check
          cases x with
          | one q =>
            intro d member
            rcases start q (List.mem_singleton_self q) with good | len
            · have nd : a ≠ .deref := by
                rintro rfl
                simp [RowEdit.parentFits] at parent
              obtain ⟨q', hq', cover⟩ := ov_step_covers (tc := tc) (val := val) (st := s) (some (.one q)) a (.inl nd) d (by
                show d ∈ ovReach (selStep tc val s (.one q) a)
                rw [hy]
                exact ov_places_reach member)
              obtain rfl := ov_reach_one.mp hq'
              exact .inl (down cover good)
            · -- no step starts at a length
              exfalso
              have untyped := RowEdit.wordPos_untyped (lengthPlace_word len)
              by_cases part : ∃ t w, a = .part t w
              · obtain ⟨t, w, rfl⟩ := part
                have base : RowEdit.storageAt tc s rt q = some t := by
                  simpa [RowEdit.parentFits, RowEdit.slotBase, StepR.baseTy?] using parent
                cases untyped.symm.trans (RowEdit.storage_facts base).1
              · exact FormedFit.length_last len parent (Bool.and_eq_true_iff.mp check).2 hy member
                  fun t w eq => part ⟨t, w, eq⟩
          | elems b es =>
            intro d member
            by_cases measure : ∃ i, a = .measure i
            · obtain ⟨i, rfl⟩ := measure
              simp only [selStep] at hy
              split at hy
              · obtain rfl := Option.some.inj hy
                rw [List.mem_singleton.mp member]
                exact .inr (measure_length parent)
              · cases hy
            refine start d ?_
            cases a <;> simp only [RowEdit.parentFits, selStep] at parent hy <;> try contradiction
            case index t j =>
              obtain ⟨w, get, eq⟩ := Option.map_eq_some_iff.mp hy
              subst y
              rw [List.mem_singleton.mp member]
              exact List.mem_of_getElem? get
            case range t lo hi =>
              split at hy
              · cases hy
              obtain rfl := Option.some.inj hy
              obtain ⟨_, _, _, get⟩ := ov_mem_drop_take es (val lo) (val hi - val lo) d member
              exact List.mem_of_getElem? get
            case measure i => exact (measure ⟨i, rfl⟩).elim
        · contradiction
      · contradiction

variable {c : Ctx Ty} {entry : Store} {act : ActId} {refs : List (String × Option Sel)} {b : RPlace Ty} {sel : Sel}
  {W : Place}

/-- A descriptor word a place names is a part of the one place before it, which
has such a word, or the length of the entries selected before it. -/
theorem word_base {w : Nat} (fresh : RowEdit.fresh c val entry s rt act refs (b.extend [.measure w]) = some sel)
    (mem : W ∈ sel.places) : (∃ q, RowEdit.fresh c val entry s rt act refs b = some (.one q) ∧ W = q.below [w] ∧
        RowEdit.parentFits c.tc s rt (.one q) (.measure w) = true) ∨
      (RowEdit.lengthPlace c.tc s rt W = true ∧
        ∃ q es, RowEdit.fresh c val entry s rt act refs b = some (.elems q es)) := by
  unfold RowEdit.fresh at fresh
  rw [resolve_final_step _ _ _ _ _ b (.measure w) (by simp)] at fresh
  obtain ⟨z, hz, last⟩ := Option.bind_eq_some_iff.mp fresh
  unfold RowEdit.freshStep at last
  split at last
  · rename_i parent
    unfold formationStep at last
    split at last
    · cases z with
      | one q =>
        simp only [selStep, Option.some.injEq] at last
        subst last
        exact .inl ⟨q, hz, List.mem_singleton.mp mem, parent⟩
      | elems q es =>
        simp only [selStep] at last
        split at last
        · simp only [Option.some.injEq] at last
          subst last
          exact .inr ⟨by rw [List.mem_singleton.mp mem]; exact measure_length parent, q, es, hz⟩
        · cases last
    · cases last
  · cases last

end Walks

/-! ## A value of its place's type -/

section Values
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}

omit [DecidableEq Ty] in
/-- A place is of one type. -/
theorem placeAt_type {t v : Ty} {W : Place} (h : RowFormedStep.PlaceAt tc s rt t W)
    (h' : RowFormedStep.PlaceAt tc s rt v W) : t = v := by
  rcases h with ty | ⟨eq, word⟩ <;> rcases h' with ty' | ⟨eq', word'⟩
  · exact Option.some.inj (ty.symm.trans ty')
  · cases (RowEdit.wordPos_untyped word').symm.trans ty
  · cases (RowEdit.wordPos_untyped word).symm.trans ty'
  · exact eq.trans eq'.symm

omit [DecidableEq Ty] in
/-- What a place holds whole is a value of the type it fits. -/
theorem value_of_fit {t : Ty} {W : Place} {h : Held} (fit : holdsFitExcept tc s t W [] = true)
    (get : s.get? W = some h) : ∃ v, h = .owned v ∧ fitsTy tc t v = true := by
  obtain ⟨v, got, _⟩ := holdsFit_get fit rfl
  obtain rfl := Option.some.inj (get.symm.trans got)
  refine ⟨v, rfl, ?_⟩
  simpa [holdsFitExcept, exemptUnder, got, fitsTyExcept, fitsTy] using fit

omit [DecidableEq Ty] in
/-- The length of selected entries is a word. -/
theorem length_fits (law : LawfulCells tc) {W : Place} {h : Held} (len : RowEdit.lengthPlace tc s rt W = true)
    (get : s.get? W = some h) : ∃ v, h = .owned v ∧ fitsTy tc tc.word v = true := by
  obtain ⟨_, n, _, _, _, ⟨_, small⟩, value⟩ := lengthPlace_iff.mp len
  exact value_of_fit (RowHeldFit.holdsFit_mk (k := 1) value (number_fits law small _)) get

/-- What a place holds is a value of its type where a place that covers it fits
its own. -/
theorem fits_at (law : LawfulCells tc) {Z W : Place} {T t : Ty} {h : Held} (atZ : RowFormedStep.PlaceAt tc s rt T Z)
    (fit : holdsFitExcept tc s T Z [] = true) (cover : Z.covers W = true) (at_ : RowFormedStep.PlaceAt tc s rt t W)
    (get : s.get? W = some h) : ∃ v, h = .owned v ∧ fitsTy tc t v = true := by
  obtain ⟨vZ, gotZ, _⟩ := holdsFit_get fit rfl
  obtain ⟨p, rfl⟩ : ∃ p, W = Z.below p := by
    obtain ⟨root, p, path⟩ := ov_covers_iff.mp cover
    exact ⟨p, congr (congrArg Place.mk root) path.symm⟩
  have got := get
  rw [ov_get_path gotZ p] at got
  obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp got
  have holds : s.holds (Z.below p) = true := by simp [Store.holds, get]
  have above : ∀ n, n < (Z.below p).path.length → s.holds ⟨(Z.below p).root, (Z.below p).path.take n⟩ = true := by
    intro n _
    obtain ⟨v0, top, whole⟩ := rel_get?_owned (r := (Z.below p).root) (path := (Z.below p).path) get
    rw [← List.take_append_drop n (Z.below p).path, ov_at?_append] at whole
    obtain ⟨w, here, _⟩ := Option.bind_eq_some_iff.mp whole
    simp [Store.holds, rel_get?_of_root top here]
  rcases atZ with tyZ | ⟨eqT, wordZ⟩
  · obtain ⟨v', at', fit'⟩ := CutRow.Standing.fits_under law fit tyZ cover (at_.imp (fun ty => ⟨_, ty⟩) (·.2)) above (.inl holds)
    rw [placeAt_type at_ at']
    exact value_of_fit fit' get
  · rcases at_ with ty | ⟨eqt, word⟩
    · rw [RowHeldFit.word_covers_none wordZ ty] at cover
      cases cover
    · obtain ⟨z, ws, t', eq, path', base⟩ := wordPos_iff.mp word
      rw [eq] at cover
      rcases RowEdit.word_over path' base (.inr wordZ) cover with over | same
      · rw [RowHeldFit.word_covers_none wordZ base] at over
        cases over
      · rw [← eq] at same
        rw [← same] at get
        rw [eqt, ← eqT]
        exact value_of_fit fit get

omit [DecidableEq Ty] in
/-- A written place that ends in a measure has a word's type. -/
theorem measure_ty {b : Body Ty} {q : RPlace Ty} {i : Nat} {t : Ty}
    (ty : b.placeTy tc (q.extend [.measure i]) = some t) : t = tc.word := by
  simp only [Body.placeTy] at ty
  obtain ⟨t0, _, steps⟩ := Option.bind_eq_some_iff.mp ty
  simp only [RPlace.extend, stepsTy, List.foldl_append, List.foldl_cons, List.foldl_nil] at steps
  obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp steps
  exact (Option.some.inj last).symm

/-- A place an access that is no write names is of the type written, or is the
length of selected entries. The boundaries of a run of segments are no word. -/
theorem named_place {c : Ctx Ty} {val : Valuation} {entry : Store} {act : ActId} {refs : List (String × Option Sel)}
    {q : RPlace Ty} {x : Sel} {a : Access} (fresh : RowEdit.fresh c val entry s rt act refs q = some x)
    (mem : a.place ∈ x.places) (typed : RowEdit.editTyped c s rt a q = true) {t : Ty} (ty : c.body.placeTy c.tc q = some t)
    (nb : q.steps.getLast? ≠ some (.measure Layout.bounds)) :
    (RowEdit.lengthPlace c.tc s rt a.place = true ∧ t = c.tc.word) ∨ RowFormedStep.PlaceAt c.tc s rt t a.place := by
  by_cases m : ∃ i, q.steps.getLast? = some (.measure i)
  · obtain ⟨i, last⟩ := m
    obtain ⟨ys, steps⟩ := List.getLast?_eq_some_iff.mp last
    obtain ⟨b, rfl⟩ : ∃ b : RPlace Ty, q = b.extend [.measure i] := ⟨⟨q.root, ys⟩, congrArg (RPlace.mk q.root) steps⟩
    have word := measure_ty ty
    rcases word_base fresh mem with ⟨z, _, at_, parent⟩ | ⟨len, _⟩
    · right
      rw [at_]
      obtain ⟨t', address, path | ⟨_, part⟩⟩ := measure_word parent
      · exact .inr ⟨word, wordPos_iff.mpr ⟨z, [i], t', rfl, path, address⟩⟩
      · rw [last, RowEdit.bounds_index part] at nb
        exact absurd rfl nb
    · exact .inl ⟨len, word⟩
  · exact .inr (RowShape.edit_placed typed (fun i h => m ⟨i, h⟩) ty)

end Values

/-! ## Roots that hold no reference -/

/-- What a root holds is no reference to one place. -/
def NoRef (o : Option Held) : Prop := ∀ q ks, o ≠ some (.ref q ks)

theorem NoRef.unequal {o : Option Held} (h : NoRef o) (q : Place) : (o == some (.ref q)) = false :=
  Bool.eq_false_iff.mpr fun eq => h q [] (beq_iff_eq.mp eq)

/-- The root of a place that lost its value holds no reference. -/
theorem put_none {s t : Store} {p : Place} (put : s.put p none = some t) : NoRef (t.root? p.root) := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at put
    obtain rfl := Option.some.inj put
    intro q ks
    rw [Store.root?_setRoot_self]
    simp
  | cons i rest =>
    simp only [Store.put] at put
    cases top : s.root? r with
    | none => simp [top] at put
    | some h =>
      cases h with
      | owned v =>
        simp only [top] at put
        obtain ⟨v', _, rfl⟩ := Option.map_eq_some_iff.mp put
        intro q ks
        rw [Store.root?_setRoot_self]
        simp
      | ref p ks => simp [top] at put
      | range b es ks => simp [top] at put

/-- The root of a place that holds a value holds no reference. -/
theorem owned_root {s : Store} {p : Place} {v : Owned} (get : s.get? p = some (.owned v)) : NoRef (s.root? p.root) := by
  obtain ⟨v0, top, _⟩ := rel_get?_owned (r := p.root) (path := p.path) get
  intro q ks
  rw [top]
  simp

/-- The declared types of a stack's roots are the same in two stores where each
root holds the same or no reference in either. -/
theorem types_apart {P Ty : Type} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)} {frames : List (Frame P)}
    {s u : Store} (same : ∀ R, u.root? R = s.root? R ∨ NoRef (u.root? R) ∧ NoRef (s.root? R)) :
    stackRootTy prog nodeOf frames u = stackRootTy prog nodeOf frames s := by
  funext r
  cases r <;> try rfl
  case state o =>
    unfold stackRootTy
    apply RowTail.findSome_congr
    intro g _
    cases hb : (nodeOf g.point).bind (fun (fn, _) => prog[fn]?) with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      have eq : b.atomicBinders.find? (fun x => u.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) =
          b.atomicBinders.find? (fun x => s.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) := by
        apply RowTail.find_congr
        intro x _
        rcases same (.binding g.act x) with eq | ⟨no, no'⟩
        · rw [eq]
        · rw [no.unequal, no'.unequal]
      rw [eq]

/-! ## The accesses an event made -/

section Moves
variable {P Ty : Type} [DecidableEq Ty] {d : RowSite P Ty} {r : StrandReach} {row row' : Row P} {s u : Store}
  {prior acc : List RowEvent}

theorem moves_nil {made : List (SAccess Ty)} (M : EventMoves d r row s prior made row' u acc) (none_ : made = []) :
    row' = row ∧ u = s ∧ acc = prior := by
  cases M with
  | start => exact ⟨rfl, rfl, rfl⟩
  | step => simp at none_

/-- An event that made two lists of accesses made one after the other. -/
theorem moves_split {made : List (SAccess Ty)} (M : EventMoves d r row s prior made row' u acc) :
    ∀ xs ys, made = xs ++ ys → ∃ row₁ s₁ acc₁, EventMoves d r row s prior xs row₁ s₁ acc₁ ∧
      EventMoves d r row₁ s₁ acc₁ ys row' u acc := by
  induction M with
  | start =>
    intro xs ys eq
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨_, _, _, .start, .start⟩
  | step M makes move ih =>
    intro xs ys eq
    rcases List.eq_nil_or_concat ys with rfl | ⟨ys, z, rfl⟩
    · rw [List.append_nil] at eq
      subst eq
      exact ⟨_, _, _, M.step makes move, .start⟩
    · rw [List.concat_eq_append, ← List.append_assoc] at eq
      obtain ⟨eq, last⟩ := List.append_inj' eq rfl
      obtain rfl := (List.cons.inj last).1
      obtain ⟨_, _, _, M₁, M₂⟩ := ih _ _ eq
      refine ⟨_, _, _, M₁, ?_⟩
      rw [List.concat_eq_append]
      exact M₂.step makes move

theorem moves_one {sa : SAccess Ty} (M : EventMoves d r row s prior [sa] row' u acc) :
    ∃ a added, Makes d s prior a sa ∧ RowAdvance r row s a added row' u ∧ acc = prior ++ added := by
  generalize eq : [sa] = made at M
  cases M with
  | start => cases eq
  | step M makes move =>
    obtain ⟨none_, last⟩ := List.append_inj' (show [] ++ [sa] = _ ++ [_] from eq) rfl
    obtain rfl := (List.cons.inj last).1
    obtain ⟨rfl, rfl, rfl⟩ := moves_nil M none_.symm
    exact ⟨_, _, makes, move, rfl⟩

omit [DecidableEq Ty] in
/-- A read or a consumption records no reference. -/
theorem advance_bound {act : ActId} {a : Access} {added : List RowEvent} (move : RowAdvance r row s a added row' u)
    (nw : a.kind ≠ .write) : boundSoFar act (acc ++ added) = boundSoFar act acc := by
  cases move with
  | read => simp [boundSoFar, List.foldl_append]
  | consume => simp [boundSoFar, List.foldl_append]
  | write ha => exact absurd (congrArg Access.kind ha) nw
  | claim ha => exact absurd (congrArg Access.kind ha) nw

/-- After reads and taken operands, every root but the bindings taken is as it
was, those hold no reference, and no reference was recorded. -/
theorem moves_taken {gone : List String} {made : List (SAccess Ty)} (M : EventMoves d r row s prior made row' u acc) :
    Struck gone made → (∀ y ∈ gone, NoRef (s.root? (.binding d.f.act y))) →
    (∀ R, (∀ y ∈ gone, R ≠ .binding d.f.act y) → u.root? R = s.root? R) ∧
      (∀ y ∈ gone, NoRef (u.root? (.binding d.f.act y))) ∧ boundSoFar d.f.act acc = boundSoFar d.f.act prior := by
  induction M with
  | start => exact fun _ no => ⟨fun _ _ => rfl, no, rfl⟩
  | @step made row' next u t acc added a sa M makes move ih =>
    intro struck no
    obtain ⟨same, none_, bound⟩ := ih (fun x hx => struck x (List.mem_append_left _ hx)) no
    obtain ⟨_, matched, _⟩ := makes
    have kind := (RowOwners.match_loc matched).1
    by_cases read : sa.kind = .read
    · have grown := (advance_bound (acc := acc) (act := d.f.act) move (by rw [kind, read]; simp)).trans bound
      rcases move.storeEffect with ⟨rfl, _⟩ | ⟨_, _, hk, _⟩
      · exact ⟨same, none_, grown⟩
      · exact absurd (kind.trans read) hk
    · obtain ⟨consume, y, hy, q, locs, root, plain⟩ := struck sa (by simp) read
      have at_ : a.place.root = .binding d.f.act y := RowShape.path_root matched locs root plain
      have kind := kind.trans consume
      have put := (RowShape.advance_consume move kind).1
      refine ⟨fun R off => ?_, fun z hz => ?_, (advance_bound move (by rw [kind]; simp)).trans bound⟩
      · exact (RowTail.advance_root move R fun _ eq => off y hy (eq.symm.trans at_)).trans (same R off)
      · by_cases eq : z = y
        · subst eq
          rw [← at_]
          exact put_none put
        · rw [RowTail.advance_root move _ fun _ eq' => eq (Root.binding.inj (eq'.symm.trans at_)).2]
          exact none_ z hz

end Moves

/-! ## Between the start of an event and one of its reads -/

section Site
variable {P Ty : Type} [DecidableEq Ty] {d : RowSite P Ty} {pre : List (Ev Ty)} {s u : Store} {trace : History}
  {prior acc : List RowEvent} {b : AState Ty} {gone : List String} {p : RPlace Ty}

/-- A binding of the activation that roots a type owns its value. -/
theorem site_decl (En : d.Entered) {x : String} {t : Ty} (ty : d.types u (.binding d.f.act x) = some t) :
    d.b.decl? x = some (t, .own) := by
  obtain ⟨callers, frames⟩ := En.top
  unfold RowSite.types at ty
  rw [frames] at ty
  exact decl_of_type En.point En.body ty

omit [DecidableEq Ty] in
/-- A root of a type is a place of it. -/
theorem at_root {tc : TypeCells Ty} {rt : Root → Option Ty} {R : Root} {t : Ty} (ty : rt R = some t) :
    RowEdit.addressTy tc s rt ⟨R, []⟩ = some t := by
  simp [RowEdit.addressTy, ty, RowEdit.route]

/-- A location of the event is under the body's row. -/
theorem site_under (En : d.Entered) {post : List (Ev Ty)} {e : Ev Ty} (split : d.node.evs = pre ++ e :: post) {sa : SAccess Ty}
    (mem : sa ∈ evAccesses (keyWidths d.val) d.context (d.after pre) pre.length e) :
    ∀ l ∈ sa.locs, underRow d.tc (d.pr d.fn d.j) d.b.row (sa.kind != .read) l = true := by
  have listed : sa ∈ nodeAccesses (keyWidths d.val) d.context d.input d.node.evs := by
    rw [split]
    unfold nodeAccesses
    rw [nodeAccessesFrom_append, nodeAccessesFrom, Nat.zero_add]
    exact List.mem_append_right _ (List.mem_append_left _ mem)
  exact List.all_eq_true.mp (List.all_eq_true.mp
    (nodeAccessesUnderRow (kw := keyWidths d.val) En.atNode En.bodies.rows) sa listed)

/-- What the store `u` of an event still holds of the store `s` before it, for
an access of the place `p`. -/
structure Bridge (d : RowSite P Ty) (gone : List String) (p : RPlace Ty) (s u : Store) (prior acc : List RowEvent) : Prop where
  refs : ∀ x, d.b.isRef x = true → u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x)
  types : d.types u = d.types s
  bound : boundSoFar d.f.act acc = boundSoFar d.f.act prior
  captured : ∀ x, Captured d.context p x → x ∉ gone → u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x)
  back : ∀ {W : Place} {t : Ty} {h : Held}, (∀ y ∈ gone, W.root ≠ .binding d.f.act y) →
    RowFormedStep.PlaceAt d.tc u (d.types u) t W → u.get? W = some h →
    (RowEdit.wordPos d.tc u (d.types u) W = true ∨ ∃ x, RowEdit.fresh d.context d.val d.entry u (d.types u) d.f.act
      (boundSoFar d.f.act acc) p = some x ∧ W ∈ x.places) →
    RowFormedStep.PlaceAt d.tc s (d.types s) t W ∧ s.get? W = some h

/-- A reference variable holds in the event the selection it held before it. -/
theorem still_selects (F : BoundaryFacts d pre s trace prior)
    (refs : ∀ x, d.b.isRef x = true → u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x))
    (bound : boundSoFar d.f.act acc = boundSoFar d.f.act prior) {r : String} {held : Held} {z z0 : Sel}
    (ref : d.b.isRef r = true) (stored : s.root? (.binding d.f.act r) = some held) (sel : held.sel? = some z0)
    (hz : heldSel u d.f.act (boundSoFar d.f.act acc) r = some z) : z = z0 := by
  rw [bound] at hz
  exact chosen_held (F.newest r z0 held.selectors (stored.trans (congrArg some (RowTail.held_of sel))))
    ((refs r ref).trans stored) sel hz

/-- What a valid reference variable holds before the event. -/
theorem valid_held (F : BoundaryFacts d pre s trace prior) {r : String} (valid : FirstEvent.Valid (d.after pre).holders r) :
    ∃ (g : Holder Ty) (w : RowSelection Ty) (t : Ty) (z : Sel), g.name = r ∧
      s.root? (.binding d.f.act r) = some w.held ∧ d.b.decl? r = some (t, .ref) ∧ w.held.sel? = some z ∧
      RowEdit.selectionPlaced d.tc s (d.types s) t z = true ∧ w.held.targets = some w.targets ∧
      w.held.qualified d.tc s (d.types s) d.b g = true ∧
      ((w.targets.all (outsideAct d.f.act) && w.held.base.all (fun b => outsideAct d.f.act b.toPlace)) = true →
        heldFits d.tc s (rowEntryTargets d.entry d.b d.f.act d.j) d.b r w.held = true) := by
  obtain ⟨g, found, ok⟩ := valid
  have name : g.name = r := by simpa using List.find?_some found
  subst name
  obtain ⟨w, selected, qualified, _, _⟩ := F.held g (List.mem_of_find?_eq_some found) ok
  obtain ⟨stored, places, _, _, _, _, _, fits⟩ := selectedIn_iff.mp selected
  obtain ⟨t, z, decl, sel, placed⟩ := qualified_placed qualified
  exact ⟨g, w, t, z, rfl, stored, decl, sel, placed, places, qualified, fits⟩

/-- A place that written steps select, but the length of selected entries, is
at or under one that their reference variable holds before the event. -/
theorem starts_above (F : BoundaryFacts d pre s trace prior)
    (refs : ∀ x, d.b.isRef x = true → u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x))
    (bound : boundSoFar d.f.act acc = boundSoFar d.f.act prior) {q : RPlace Ty} {rt : Root → Option Ty} {x : Sel}
    (fresh : RowEdit.fresh d.context d.val d.entry u rt d.f.act (boundSoFar d.f.act acc) q = some x) {W : Place}
    (hW : W ∈ x.places) (nl : RowEdit.lengthPlace d.tc u rt W = false) {r : String} {held : Held} {z : Sel}
    (through : holderOf d.context q = some r) (stored : s.root? (.binding d.f.act r) = some held)
    (sel : held.sel? = some z) : ∃ q' ∈ z.places, q'.covers W = true := by
  obtain ⟨ref, root, _⟩ := RowTail.holder_some through
  unfold RowEdit.fresh at fresh
  rw [RowTail.resolve_split] at fresh
  cases start : RowTail.startSel d.context (formationStore d.entry u d.f.act q.root) d.f.act (boundSoFar d.f.act acc) q with
  | none =>
    rw [start, FormedFit.fold_none] at fresh
    cases fresh
  | some z' =>
    rw [start] at fresh
    have hz : heldSel u d.f.act (boundSoFar d.f.act acc) r = some z' := by
      rw [root] at start
      simp only [RowTail.startSel, through] at start
      exact start
    obtain rfl := still_selects F refs bound ref stored sel hz
    have all := steps_cover (G := fun d => ∃ q' ∈ z'.places, q'.covers d = true)
      (fun c ⟨q', m, c'⟩ => ⟨q', m, ov_covers_trans c' c⟩) _ z' fresh (fun d hd => .inl ⟨d, hd, ov_covers_refl d⟩) W hW
    refine all.resolve_right fun len => ?_
    have len : RowEdit.lengthPlace d.tc u rt W = true := len
    rw [nl] at len
    cases len

/-- Before the event, a place that a location of `p` could be written at lies
in one that fits its own type: a live binding, a constant, a place a parameter
was passed, the state of the statement open on entry, or a place `p`'s
reference variable selects. It is in none of the bindings taken. -/
theorem covered (En : d.Entered) (F : BoundaryFacts d pre s trace prior) (U : Judges d.context (d.after pre) b gone p)
    (refs : ∀ x, d.b.isRef x = true → u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x)) {W : Place}
    (rooted : ∃ t, d.types s W.root = some t) {l : Loc Ty} {write : Bool}
    (live : ∀ x, l.known.root = .binding x → d.b.isOwn x = true → x ∈ b.live)
    (state : ∀ y, l.known.root = .state y → y ∈ d.b.atomicBinders ∧ ∃ r, holderOf d.context p = some r)
    (under : underRow d.tc (d.pr d.fn d.j) d.b.row write l = true)
    (stores : l.stored d.tc d.val (formationStore d.entry u d.f.act l.known.root) d.f.act W = true)
    (above : ∀ r held z, holderOf d.context p = some r → s.root? (.binding d.f.act r) = some held → held.sel? = some z →
      ∃ q ∈ z.places, q.covers W = true) :
    ∃ Z T, RowFormedStep.PlaceAt d.tc s (d.types s) T Z ∧ holdsFitExcept d.tc s T Z [] = true ∧ Z.covers W = true ∧
      ∀ y ∈ gone, W.root ≠ .binding d.f.act y := by
  obtain ⟨r, hr, cover⟩ := storedStart (RowOwners.plain_of_under under) stores
  obtain ⟨T, top⟩ := rooted
  have same : W.root = r.root := (ov_covers_iff.mp cover).1
  rw [same] at top
  have constant : ∀ c, r.root = .constant c →
      ∃ Z T, RowFormedStep.PlaceAt d.tc s (d.types s) T Z ∧ holdsFitExcept d.tc s T Z [] = true ∧ Z.covers W = true ∧
        ∀ y ∈ gone, W.root ≠ .binding d.f.act y := by
    intro c hc
    rw [hc] at top
    refine ⟨⟨.constant c, []⟩, T, .inl (at_root top), constantsHeld_fit F.constants top,
      ov_covers_iff.mpr ⟨same.trans hc, List.nil_prefix⟩, fun y _ eq => ?_⟩
    rw [same, hc] at eq
    cases eq
  cases kroot : l.known.root with
  | binding y =>
    rw [kroot] at hr
    obtain rfl : r = Place.binding d.f.act y := ov_mem_one.mp hr
    have decl := site_decl En top
    have now := live y kroot (by simp [Body.isOwn, decl])
    refine ⟨_, T, .inl (at_root top), live_fit F.live (U.operands.restricts.live y now) decl, cover, fun z hz eq => ?_⟩
    have name : y = z := (Root.binding.inj (same.symm.trans eq)).2
    subst name
    exact (U.operands.dead y hz).2 now
  | constant c =>
    rw [kroot] at hr
    obtain rfl : r = ⟨.constant c, []⟩ := ov_mem_one.mp hr
    exact constant c rfl
  | refParam n =>
    have inRow : d.b.inRow n = true := RowShape.inRow_of (c := d.context) under kroot
    rw [kroot, RowTail.rootSel_formationStore] at hr
    cases hx : rootSel d.entry d.f.act (.refParam n) with
    | none =>
      rw [hx] at hr
      exact absurd hr ov_mem_none
    | some x0 =>
      rw [hx] at hr
      have hole : r ∈ rowHoles d.entry d.b d.f.act [] := EntryOccupancy.hole_of En.bodies.formed
        (List.mem_of_getElem? En.body) inRow (EntryOccupancy.rootSel_targets hx r hr)
      obtain ⟨t, fit, ty⟩ := F.entries r hole
      by_cases con : ∃ c, r.root = .constant c
      · obtain ⟨c, hc⟩ := con
        exact constant c hc
      · have out := ov_root_ok (Bool.and_eq_true_iff.mp F.wellFormed).1 (.refParam n) r (by
          rw [F.params, hx]
          exact ov_places_reach hr)
        exact ⟨r, t, RowShape.placeAt_of_typed (fun c hc => con ⟨c, hc⟩) ty, fit, cover,
          fun y _ eq => absurd (same.symm.trans eq) (out y)⟩
  | state y =>
    obtain ⟨binder, r0, through⟩ := state y kroot
    have ref : d.b.isRef y = true := binder_isRef En.bodies.calls En.body binder
    rw [kroot] at hr
    simp only [formationStore, rootSel] at hr
    split at hr
    · rename_i o ks bound
      obtain rfl : r = ⟨.state o, []⟩ := ov_mem_one.mp hr
      rw [refs y ref] at bound
      have off : ∀ z ∈ gone, W.root ≠ .binding d.f.act z := fun z _ eq => by
        rw [same] at eq
        cases eq
      by_cases opened : (⟨.state o, []⟩ : Place) ∈ (d.b.openState d.j d.entry d.f.act).toList
      · obtain ⟨t, _, _, ty, fit⟩ := F.opened _ opened
        exact ⟨_, t, .inl (at_root ty), fit, cover, off⟩
      · -- the statement's object is no place a parameter was passed
        by_cases valid : FirstEvent.Valid (d.after pre).holders r0
        · obtain ⟨g, w, t, z, name, stored, decl, sel, placed, places, qualified, fits⟩ := valid_held F valid
          obtain ⟨q, hq, over⟩ := above r0 w.held z through stored sel
          have rootq : q.root = .state o := (ov_covers_iff.mp over).1.symm.trans same
          have targets : w.targets = z.places := Option.some.inj (places.symm.trans (RowFormedStep.held_parts sel).1)
          have fits := fits (CutRow.all_outside places qualified (by rw [targets]; exact hq) (by simp [outsideAct, rootq]))
          unfold heldFits at fits
          simp only [decl, sel, Bool.and_eq_true] at fits
          obtain ⟨v, hv, each⟩ := RowFormedStep.selFits_iff.mp fits.1
          obtain ⟨v', hv', at_⟩ := RowFormedStep.placed_places placed
          obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
          have fit := each q hq
          have none_ : exemptUnder q (rowEntryTargets d.entry d.b d.f.act d.j) = [] := by
            refine RowShape.exempt_none fun z hz eq => ?_
            rw [rootq] at eq
            rcases List.mem_append.mp hz with hole | inside
            · obtain ⟨name, t', w', param, _, saved, target⟩ := EntryOccupancy.hole_parts hole
              exact F.apart name t' y o ks w' z param binder bound saved (.inl target) eq
            · obtain ⟨_, o', rfl, _⟩ := F.opened _ inside
              obtain rfl : o' = o := Root.state.inj eq
              exact opened inside
          refine ⟨q, v, at_ q hq, ?_, over, off⟩
          unfold holdsFitExcept at fit ⊢
          rw [none_] at fit
          exact fit
        · exact absurd (U.valid r0 (.inl through)) valid
    · exact absurd hr ov_mem_none

/-- A read or a consumption of a written place gives a value of its type. The
place is `p` itself, or a descriptor word on the way to it. -/
theorem place_value (En : d.Entered) (F : BoundaryFacts d pre s trace prior) (U : Judges d.context (d.after pre) b gone p)
    (good : Joins.Good (RowBinding.StateRoot d.b) (d.after pre)) (B : Bridge d gone p s u prior acc)
    (plain : holderOf d.context p = none → .deref ∉ p.steps) {q : RPlace Ty} (root : q.root = p.root)
    (through : holderOf d.context q = holderOf d.context p) (self : q = p ∨ ∃ i, q.steps.getLast? = some (.measure i))
    {sa : SAccess Ty} (place : sa.place = some q) (locs : sa.locs = resolve (d.after pre) q)
    (under : ∀ l ∈ sa.locs, underRow d.tc (d.pr d.fn d.j) d.b.row (sa.kind != .read) l = true) {a : Access}
    (makes : Makes d u acc a sa) {h : Held} (get : u.get? a.place = some h) {t : Ty} (ty : d.b.placeTy d.tc q = some t)
    (nb : q.steps.getLast? ≠ some (.measure Layout.bounds)) : ∃ v, h = .owned v ∧ fitsTy d.tc t v = true := by
  have law := En.bodies.cells
  obtain ⟨_, matched, held⟩ := makes
  have parts := held
  simp only [accessHeld, place] at parts
  split at parts
  case h_2 => cases parts
  rename_i x fresh
  obtain ⟨⟨inside, typed⟩, _⟩ := (Bool.and_eq_true_iff.mp parts).imp Bool.and_eq_true_iff.mp id
  have mem := List.contains_iff_mem.mp inside
  rcases named_place fresh mem typed ty nb with ⟨len, word⟩ | at_
  · rw [show t = d.tc.word from word]
    exact length_fits law len get
  by_cases len : RowEdit.lengthPlace d.tc u (d.types u) a.place = true
  · rw [placeAt_type at_ (.inr ⟨rfl, lengthPlace_word len⟩)]
    exact length_fits law len get
  obtain ⟨l, hl, stores⟩ :=
    (access_stored (c := d.context) matched held (.inr (.inl ⟨q, place⟩))).resolve_left len
  obtain ⟨live, state⟩ := U.operands.stands good U.ready U.no_state plain root through (locs ▸ hl)
  obtain ⟨Z, T, atZ, fit, cover, off⟩ := covered En F U B.refs (by rw [← B.types]; exact at_.rooted) live state
    (under l hl) stores fun r held z through' stored sel =>
      starts_above F B.refs B.bound fresh mem (Bool.eq_false_iff.mpr len) (through.trans through') stored sel
  obtain ⟨at', get'⟩ := B.back off at_ get (by
    rcases self with rfl | ⟨i, last⟩
    · exact .inr ⟨x, fresh, mem⟩
    · left
      obtain ⟨ys, steps⟩ := List.getLast?_eq_some_iff.mp last
      obtain ⟨b, rfl⟩ : ∃ b : RPlace Ty, q = b.extend [.measure i] := ⟨⟨q.root, ys⟩, congrArg (RPlace.mk q.root) steps⟩
      have word := measure_ty ty
      rcases at_ with address | ⟨_, atWord⟩
      · exfalso
        rcases word_base fresh mem with ⟨z, _, eq, parent⟩ | ⟨isLen, _⟩
        · rw [eq, RowEdit.measure_untyped parent] at address
          cases address
        · exact len isLen
      · exact atWord)
  exact fits_at law atZ fit cover at' get'

/-- After reads and taken operands alone, the store holds elsewhere what it
held before the event. -/
theorem bridge_took (En : d.Entered) (F : BoundaryFacts d pre s trace prior)
    (own : ∀ y ∈ (d.after pre).live, d.b.isOwn y = true) (U : Judges d.context (d.after pre) b gone p) {r : StrandReach}
    {row row' : Row P} {left : List (SAccess Ty)} (M : EventMoves d r row s prior left row' u acc) (struck : Struck gone left) :
    Bridge d gone p s u prior acc := by
  have before : ∀ y ∈ gone, NoRef (s.root? (.binding d.f.act y)) := by
    intro y hy
    have alive := U.operands.alive y hy
    obtain ⟨t, decl⟩ := own_decl (own y alive)
    obtain ⟨v, get, _⟩ := holdsFit_get (live_fit F.live alive decl) rfl
    exact owned_root get
  obtain ⟨same, none_, bound⟩ := moves_taken M struck before
  have types : d.types u = d.types s := types_apart fun R => by
    by_cases taken : ∃ y ∈ gone, R = .binding d.f.act y
    · obtain ⟨y, hy, rfl⟩ := taken
      exact .inr ⟨none_ y hy, before y hy⟩
    · exact .inl (same R fun y hy eq => taken ⟨y, hy, eq⟩)
  refine ⟨fun x ref => same _ fun y hy eq => ?_, types, bound, fun x _ no => same _ fun y hy eq => ?_, fun off at_ get _ => ?_⟩
  · have plain : d.b.isRef y = false := U.operands.plain hy
    rw [(Root.binding.inj eq).2, plain] at ref
    cases ref
  · exact no ((Root.binding.inj eq).2 ▸ hy)
  · exact ⟨placeAt_congr (same _ off).symm (by rw [types]) at_, (RowTail.get_congr (same _ off).symm).trans get⟩

end Site

end EventCut
end Kernel
