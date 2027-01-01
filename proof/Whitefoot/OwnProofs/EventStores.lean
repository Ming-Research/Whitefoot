module

public import Whitefoot.EventReads
public import Whitefoot.OwnProofs.CallReplay
public import Whitefoot.OwnProofs.EventPlaces
public import Whitefoot.OwnProofs.RowPrefixWindows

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

@[expose] public section


namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

section Geometry

theorem sibs_under {z : Sel} (sibs : SibsO (some z)) : RowOperands.under (RowOperands.anchor z).root z := by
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

/-- A step from a selection under the root `R` that enters no frozen value reads
the store at `R` alone. -/
theorem projection_congr (root : u.root? R = s.root? R) (types : rt' R = rt R) {x y : Sel} {a : StepR Ty}
    (hx : RowOperands.under R x) (stay : a ≠ .content) (h : CallReplay.Projection tc val s rt x a y) :
    CallReplay.Projection tc val u rt' x a y ∧ RowOperands.under R y := by
  have plain : (.deref : StepR Ty) ∉ [a] := fun m => h.direct (List.mem_singleton.mp m).symm
  have formed : [a].foldl (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val s sel a) (some x) =
      some y := h.formed
  have stays : (.content : StepR Ty) ∉ [a] := fun m => stay (List.mem_singleton.mp m).symm
  have below := RowOperands.fold_under [a] x y hx plain stays formed
  refine ⟨⟨?_, h.direct, ?_, ?_, ?_, ?_⟩, below⟩
  · exact RowOperands.fold_congr [a] x y plain formed (fun _ at_ => absurd (List.mem_of_getElem? at_) stays) (by rw [RowOperands.under_anchor below]; exact root.symm)
  · rintro q rfl slot
    obtain ⟨t, at_⟩ := h.storage q rfl slot
    have hq : q.root = R := hx
    exact ⟨t, (RowOperands.storageAt_congr (by rw [hq]; exact root) (by rw [hq]; exact types)).trans at_⟩
  · intro tag i eq
    obtain ⟨q, hp, ps, rfl, get⟩ := h.variant tag i eq
    have hq : q.root = R := hx
    exact ⟨q, hp, ps, rfl, (RowOperands.get_congr (by rw [hq]; exact root)).trans get⟩
  · rintro i b es ha rfl
    obtain ⟨z, n, t, eq, storage, keyed, value⟩ := lengthPlace_iff.mp (h.length i b es ha rfl)
    have hb : b.root = R := hx.1
    have hz : z.root = R := (congrArg Place.root eq).symm.trans hb
    exact lengthPlace_iff.mpr ⟨z, n, t, eq,
      (RowOperands.storageAt_congr (by rw [hz]; exact root) (by rw [hz]; exact types)).trans storage, keyed,
      (RowOperands.get_congr (p := b.below [Layout.lengths, es.length])
        (show u.root? b.root = s.root? b.root by rw [hb]; exact root)).trans value⟩
  · have atX : (RowOperands.anchor x).root = R := RowOperands.under_anchor hx
    have side : x.storage.root = R := by cases x <;> exact atX
    exact (RowOperands.parentFits_congr (z := x) (s := u) (u := s) (by rw [atX]; exact root)).trans
      ((RowEdit.parentFits_root (z := x) (rt' := rt') (rt := rt) (by rw [side]; exact types)).trans h.fits)

theorem walk_congr (root : u.root? R = s.root? R) (types : rt' R = rt R) {x y : Sel} {ss : List (StepR Ty)}
    (h : CallReplay.Walk tc val s rt x ss y) (stays : .content ∉ ss) :
    RowOperands.under R x → CallReplay.Walk tc val u rt' x ss y := by
  induction h with
  | nil => exact fun _ => .nil _
  | cons head _ ih =>
    intro hx
    obtain ⟨head, hy⟩ := projection_congr root types hx (fun eq => stays (eq ▸ List.mem_cons_self)) head
    exact .cons head (ih (fun mem => stays (List.mem_cons_of_mem _ mem)) hy)

omit [DecidableEq Ty] in
/-- Steps that lead to a place outside every frozen value enter none. -/
theorem stays_out {ss : List (StepR Ty)} {z x : Sel} {W : Place} (sibs : SibsO (some z)) (plain : .deref ∉ ss)
    (walk : ss.foldl (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val s sel a) (some z) = some x)
    (mem : W ∈ x.places) (nf : W.root.isFrozen = false) : .content ∉ ss := by
  rcases RowOperands.fold_inside ss z x (sibs_under sibs) plain walk with ⟨out, _⟩ | ⟨_, o, below⟩
  · exact out
  · rw [RowOperands.under_places below mem] at nf
    cases nf

/-- What holds of each place under one it holds of, and of the places written
steps that enter no frozen value start from, holds of the places they select,
but for the length of selected entries. -/
theorem steps_cover {G : Place → Prop} (down : ∀ {q d : Place}, q.covers d = true → G q → G d) :
    ∀ (ss : List (StepR Ty)) (x : Sel) {z : Sel}, .content ∉ ss →
      ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) (some x) = some z →
      (∀ d ∈ x.places, G d ∨ RowEdit.lengthPlace tc s rt d = true) →
      ∀ d ∈ z.places, G d ∨ RowEdit.lengthPlace tc s rt d = true
  | [], x, z, _, h, start => by
    obtain rfl := Option.some.inj h
    exact start
  | a :: ss, x, z, stays, h, start => by
    rw [List.foldl_cons, Option.bind_some] at h
    cases hy : RowEdit.freshStep tc val s rt x a with
    | none =>
      rw [hy, FormedFit.fold_none] at h
      cases h
    | some y =>
      rw [hy] at h
      refine steps_cover down ss y (fun mem => stays (List.mem_cons_of_mem _ mem)) h ?_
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
                exact ov_places_reach member) (.inr fun eq => stays (by rw [eq]; exact List.mem_cons_self))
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
        ∃ q es, RowEdit.fresh c val entry s rt act refs b = some (.elems q es) ∧
          W = q.below [Layout.lengths, es.length]) := by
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
          exact .inr ⟨by rw [List.mem_singleton.mp mem]; exact measure_length parent, q, es, hz, List.mem_singleton.mp mem⟩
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

omit [DecidableEq Ty] in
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

/-- An access that consumes a place itself has the type written at its
address, by the types the written place is judged at. -/
theorem consumed_address {c : Ctx Ty} {val : Valuation} {entry : Store} {act : ActId} {prior : List RowEvent} {a : Access}
    {p : RPlace Ty} (kind : a.kind = .consume) {k : AccessKind} {locs : List (Loc Ty)} {mark : Bool} {key : Option (Subject Ty)}
    (held : accessHeld c val entry s rt act prior a ⟨k, locs, mark, some p, key⟩ = true) :
    ∃ x t, RowEdit.fresh c val entry s
        (RowEdit.writtenTy c val entry s rt act (boundSoFar act prior) (boundSelectors act prior) p) act
        (boundSoFar act prior) p = some x ∧ a.place ∈ x.places ∧
      c.body.placeTy c.tc p = some t ∧ (∀ i, p.steps.getLast? ≠ some (.measure i)) ∧
      RowEdit.addressTy c.tc s
        (RowEdit.writtenTy c val entry s rt act (boundSoFar act prior) (boundSelectors act prior) p) a.place = some t := by
  simp only [accessHeld] at held
  split at held
  · rename_i x fresh
    obtain ⟨inside, typed⟩ := heldAddressParts held
    unfold RowEdit.editTyped at typed
    rw [ite_eq_right (by simp [kind])] at typed
    split at typed
    · simp [kind] at typed
    · rename_i other
      obtain ⟨u, tu, at_⟩ := any_witness typed
      exact ⟨x, u, fresh, List.contains_iff_mem.mp inside, tu, fun i last => other i last, beq_iff_eq.mp at_⟩
  · cases held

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
theorem types_apart {P Ty : Type} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {frames : List (Frame P)}
    {s u : Store} (same : ∀ R, u.root? R = s.root? R ∨ NoRef (u.root? R) ∧ NoRef (s.root? R)) :
    stackRootTy prog nodeOf frames u = stackRootTy prog nodeOf frames s := by
  funext r
  cases r <;> try rfl
  case state o =>
    unfold stackRootTy
    apply RowOperands.findSome_congr
    intro g _
    cases hb : (nodeOf g.point).bind (fun (fn, _) => prog[fn]?) with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      have eq : b.atomicBinders.find? (fun x => u.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) =
          b.atomicBinders.find? (fun x => s.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) := by
        apply RowOperands.find_congr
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
      obtain ⟨eq', last⟩ := List.append_inj' eq rfl
      obtain rfl := (List.cons.inj last).1
      obtain ⟨_, _, _, M₁, M₂⟩ := ih _ _ eq'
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
    have kind := (matched_kind matched).1
    by_cases read : sa.kind = .read
    · have grown := (advance_bound (acc := acc) (act := d.f.act) move (by rw [kind, read]; simp)).trans bound
      rcases move.storeEffect with ⟨rfl, _⟩ | ⟨_, _, hk, _⟩
      · exact ⟨same, none_, grown⟩
      · exact absurd (kind.trans read) hk
    · obtain ⟨consume, y, hy, q, locs, root, plain⟩ := struck sa (by simp) read
      have at_ : a.place.root = .binding d.f.act y := RowShape.path_root matched locs root plain (fun h => read (kind.symm.trans h))
      have kind := kind.trans consume
      have put := (RowShape.advance_consume move kind).1
      refine ⟨fun R off => ?_, fun z hz => ?_, (advance_bound move (by rw [kind]; simp)).trans bound⟩
      · exact (RowOperands.advance_root move R fun _ eq => off y hy (eq.symm.trans at_)).trans (same R off)
      · by_cases eq : z = y
        · subst eq
          rw [← at_]
          exact put_none put
        · rw [RowOperands.advance_root move _ fun _ eq' => eq (Root.binding.inj (eq'.symm.trans at_)).2]
          exact none_ z hz

end Moves

/-! ## Between the start of an event and one of its reads -/

section Site
variable {P Ty : Type} [DecidableEq Ty] {d : RowSite P Ty} {pre : List (Ev Ty)} {s u : Store} {trace : History}
  {prior acc : List RowEvent} {a b : AState Ty} {gone : List String} {p : RPlace Ty}

/-- A binding of the activation that roots a type owns its value. -/
theorem site_decl (En : d.Entered) {x : String} {t : Ty} (ty : d.types u (.binding d.f.act x) = some t) :
    d.b.decl? x = some (t, .own) := by
  obtain ⟨callers, frames⟩ := En.top
  unfold RowSite.types at ty
  rw [frames] at ty
  exact decl_of_type En.point En.body ty

omit [DecidableEq Ty] in
/-- The declarations give no root of a frozen value a type. -/
theorem site_unfrozen {R : Root} (typed : ∃ t, d.types u R = some t) : R.isFrozen = false := by
  obtain ⟨t, ty⟩ := typed
  cases R with
  | frozen o => simp [RowSite.types, stackRootTy] at ty
  | _ => rfl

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
structure Bridge (d : RowSite P Ty) (gone : List String) (p : RPlace Ty) (s u : Store) (prior acc : List RowEvent)
    (need : Prop := True) : Prop where
  refs : ∀ x, d.b.isRef x = true → u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x)
  types : d.types u = d.types s
  bound : boundSoFar d.f.act acc = boundSoFar d.f.act prior
  captured : ∀ x, Captured d.context p x → x ∉ gone → u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x)
  back : need → ∀ {W : Place} {t : Ty} {h : Held}, (∀ y ∈ gone, W.root ≠ .binding d.f.act y) →
    RowFormedStep.PlaceAt d.tc u (d.types u) t W → u.get? W = some h →
    (RowEdit.wordPos d.tc u (d.types u) W = true ∨
      (∃ t, RowEdit.addressTy d.tc u (d.types u) W = some t ∧ d.tc.handle t = true) ∨ ∃ rt x, (∀ r : Root, r.isFrozen = false → rt r = d.types u r) ∧
      RowEdit.fresh d.context d.val d.entry u rt d.f.act (boundSoFar d.f.act acc) p = some x ∧ W ∈ x.places) →
    RowFormedStep.PlaceAt d.tc s (d.types s) t W ∧ s.get? W = some h

theorem Bridge.require {need : Prop} (B : Bridge d gone p s u prior acc need) (h : need) :
    Bridge d gone p s u prior acc :=
  ⟨B.refs, B.types, B.bound, B.captured, fun _ => B.back h⟩

/-- What the store `s` holds of the state `a` before any access of an event, or
of a guard, that is judged from `a`: what the reads of such a place need.

- `valid`: a valid reference variable holds a reference of its declared type.
- `state`: where one selects a place of a state that the binding of an atomic
  statement names, that place lies in one that fits its type. -/
structure Holds (d : RowSite P Ty) (a : AState Ty) (s : Store) (prior : List RowEvent) : Prop where
  constants : constantsHeld d.tc d.prog s = true
  live : liveFit d.tc s d.b d.f.act [] a = true
  own : ∀ y ∈ a.live, d.b.isOwn y = true
  entries : ∀ l ∈ rowHoles d.entry d.b d.f.act [], ∃ t, holdsFitExcept d.tc s t l [] = true ∧
    placeTyped d.tc s (d.types s) t l = true
  params : ∀ x, rootSel s d.f.act (.refParam x) = rootSel d.entry d.f.act (.refParam x)
  formed : heldWellFormed s d.f.act = true
  newest : ∀ (x : String) (sel : Sel) (ks : List Place),
    s.root? (.binding d.f.act x) = some (sel.capture ks) →
      (boundSoFar d.f.act prior).lookup x = none ∨ (boundSoFar d.f.act prior).lookup x = some (some sel)
  refs : RefsKinded d.tc d.b d.runs s d.f.act
  valid : ∀ r, FirstEvent.Valid a.holders r → ∃ (t : Ty) (held : Held) (z : Sel),
    s.root? (.binding d.f.act r) = some held ∧ d.b.decl? r = some (t, .ref) ∧ held.sel? = some z
  state : ∀ y ∈ d.b.atomicBinders, ∀ o ks, s.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ ks) →
    ∀ r held z, FirstEvent.Valid a.holders r → s.root? (.binding d.f.act r) = some held → held.sel? = some z →
    ∀ q ∈ z.places, q.root = .state o →
      ∃ Z T, RowFormedStep.PlaceAt d.tc s (d.types s) T Z ∧ holdsFitExcept d.tc s T Z [] = true ∧ Z.covers q = true

/-- The facts before an event say so of the state after the events before it. -/
theorem BoundaryFacts.holds (F : BoundaryFacts d pre s trace prior) (own : ∀ y ∈ (d.after pre).live, d.b.isOwn y = true) :
    Holds d (d.after pre) s prior where
  constants := F.constants
  live := F.live
  own := own
  entries := F.entries
  params := F.params
  formed := F.wellFormed
  newest := F.newest
  refs := F.refs
  valid := by
    rintro r ⟨g, found, ok⟩
    have name : g.name = r := by simpa using List.find?_some found
    subst name
    rcases F.held g (List.mem_of_find?_eq_some found) ok with
      ⟨w, selected, qualified, _, _⟩ | ⟨held, stored, inside, ref, _⟩
    rotate_left
    · obtain ⟨t, decl⟩ := RowOperands.isRef_decl ref
      obtain ⟨sel, eq, _⟩ := RowBinding.frozen_start inside
      exact ⟨t, held, sel, stored, decl, by rw [eq]; cases sel <;> rfl⟩
    obtain ⟨stored, _⟩ := selectedIn_iff.mp selected
    obtain ⟨t, z, decl, sel, _⟩ := qualified_placed qualified
    exact ⟨t, w.held, z, stored, decl, sel⟩
  state := by
    rintro y binder o ks bound r held z ⟨g, found, ok⟩ stored' sel' q hq rootq
    by_cases opened : (⟨.state o, []⟩ : Place) ∈ d.b.openState d.j d.entry d.f.act
    · obtain ⟨t, _, _, ty, fit⟩ := F.opened _ opened
      exact ⟨_, t, .inl (at_root ty), fit, ov_covers_iff.mpr ⟨rootq, List.nil_prefix⟩⟩
    -- the statement's object is no place a parameter was passed
    have name : g.name = r := by simpa using List.find?_some found
    subst name
    rcases F.held g (List.mem_of_find?_eq_some found) ok with
      ⟨w, selected, qualified, _, _⟩ | ⟨held', stored, _, _, frozen, _⟩
    rotate_left
    · obtain rfl := Option.some.inj (stored.symm.trans stored')
      have inside := (frozen q (by rw [(RowFormedStep.held_parts sel').1]; exact hq)).1
      rw [rootq] at inside
      cases inside
    obtain ⟨stored, places, _, _, _, _, _, fits⟩ := selectedIn_iff.mp selected
    obtain ⟨t, z', decl, sel, placed⟩ := qualified_placed qualified
    obtain rfl := Option.some.inj (stored.symm.trans stored')
    obtain rfl := Option.some.inj (sel.symm.trans sel')
    have targets : w.targets = z'.places := Option.some.inj (places.symm.trans (RowFormedStep.held_parts sel).1)
    have fits := fits (CutRow.Standing.all_outside places qualified (by rw [targets]; exact hq) (by simp [outsideAct, rootq]))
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
        exact F.apart.1 name t' y o ks w' z param binder bound saved (.inl target) eq
      · obtain ⟨_, o', rfl, _⟩ := F.opened _ inside
        obtain rfl : o' = o := Root.state.inj eq
        exact opened inside
    refine ⟨q, v, at_ q hq, ?_, ov_covers_refl q⟩
    unfold holdsFitExcept at fit ⊢
    rw [none_] at fit
    exact fit

/-- A reference variable holds in the event the selection it held before it. -/
theorem still_selects (H : Holds d a s prior)
    (refs : ∀ x, d.b.isRef x = true → u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x))
    (bound : boundSoFar d.f.act acc = boundSoFar d.f.act prior) {r : String} {held : Held} {z z0 : Sel}
    (ref : d.b.isRef r = true) (stored : s.root? (.binding d.f.act r) = some held) (sel : held.sel? = some z0)
    (hz : heldSel u d.f.act (boundSoFar d.f.act acc) r = some z) : z = z0 := by
  rw [bound] at hz
  exact chosen_held (H.newest r z0 held.selectors (stored.trans (congrArg some (RowOperands.held_of sel))))
    ((refs r ref).trans stored) sel hz

/-- A place outside every frozen value that written steps select, but the length
of selected entries, is at or under one that their reference variable holds before the event. -/
theorem starts_above (H : Holds d a s prior)
    (refs : ∀ x, d.b.isRef x = true → u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x))
    (bound : boundSoFar d.f.act acc = boundSoFar d.f.act prior) {q : RPlace Ty} {rt : Root → Option Ty} {x : Sel}
    (fresh : RowEdit.fresh d.context d.val d.entry u rt d.f.act (boundSoFar d.f.act acc) q = some x) {W : Place}
    (hW : W ∈ x.places) (nf : W.root.isFrozen = false) (nl : RowEdit.lengthPlace d.tc u rt W = false) {r : String}
    {held : Held} {z : Sel}
    (through : holderOf d.context q = some r) (stored : s.root? (.binding d.f.act r) = some held)
    (sel : held.sel? = some z) : ∃ q' ∈ z.places, q'.covers W = true := by
  obtain ⟨ref, root, _⟩ := RowOperands.holder_some through
  have plain := RowOperands.fresh_noDeref fresh
  unfold RowEdit.fresh at fresh
  rw [RowOperands.resolve_split] at fresh
  cases start : RowOperands.startSel d.context (formationStore d.entry u d.f.act q.root) d.f.act (boundSoFar d.f.act acc) q with
  | none =>
    rw [start, FormedFit.fold_none] at fresh
    cases fresh
  | some z' =>
    rw [start] at fresh
    have hz : heldSel u d.f.act (boundSoFar d.f.act acc) r = some z' := by
      rw [root] at start
      simp only [RowOperands.startSel, through] at start
      exact start
    obtain rfl := still_selects H refs bound ref stored sel hz
    have stays := stays_out (held_sibs (Bool.and_eq_true_iff.mp H.formed).2 stored sel) plain
      (RowEdit.fresh_fold _ _ fresh) hW nf
    have all := steps_cover (G := fun d => ∃ q' ∈ z'.places, q'.covers d = true)
      (fun c ⟨q', m, c'⟩ => ⟨q', m, ov_covers_trans c' c⟩) _ z' stays fresh (fun d hd => .inl ⟨d, hd, ov_covers_refl d⟩) W hW
    refine all.resolve_right fun len => ?_
    have len : RowEdit.lengthPlace d.tc u rt W = true := len
    rw [nl] at len
    cases len

/-- Before the event, a place that a location of `p` could be written at lies
in one that fits its own type: a live binding, a constant, a place a parameter
was passed, or the state of an atomic statement, where `p`'s reference variable
selects a place. It is in none of the bindings taken. -/
theorem covered (En : d.Entered) (H : Holds d a s prior) (U : Judges d.context a b gone p)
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
    refine ⟨⟨.constant c, []⟩, T, .inl (at_root top), constantsHeld_fit H.constants top,
      ov_covers_iff.mpr ⟨same.trans hc, List.nil_prefix⟩, fun y _ eq => ?_⟩
    rw [same, hc] at eq
    cases eq
  cases kroot : l.known.root with
  | binding y =>
    rw [kroot] at hr
    obtain rfl : r = Place.binding d.f.act y := ov_mem_one.mp hr
    have decl := site_decl En top
    have now := live y kroot (by simp [Body.isOwn, decl])
    refine ⟨_, T, .inl (at_root top), live_fit H.live (U.operands.restricts.live y now) decl, cover, fun z hz eq => ?_⟩
    have name : y = z := (Root.binding.inj (same.symm.trans eq)).2
    subst name
    exact (U.operands.dead y hz).2 now
  | constant c =>
    rw [kroot] at hr
    obtain rfl : r = ⟨.constant c, []⟩ := ov_mem_one.mp hr
    exact constant c rfl
  | refParam n =>
    have inRow : d.b.inRow n = true := RowShape.inRow_of (c := d.context) under kroot
    rw [kroot, RowOperands.rootSel_formationStore] at hr
    cases hx : rootSel d.entry d.f.act (.refParam n) with
    | none =>
      rw [hx] at hr
      exact absurd hr ov_mem_none
    | some x0 =>
      rw [hx] at hr
      have hole : r ∈ rowHoles d.entry d.b d.f.act [] := EntryOccupancy.hole_of En.bodies.formed
        (List.mem_of_getElem? En.body) inRow (EntryOccupancy.rootSel_targets hx r hr)
      obtain ⟨t, fit, ty⟩ := H.entries r hole
      by_cases con : ∃ c, r.root = .constant c
      · obtain ⟨c, hc⟩ := con
        exact constant c hc
      · have out := ov_root_ok (Bool.and_eq_true_iff.mp H.formed).1 (.refParam n) r (by
          rw [H.params, hx]
          exact ov_places_reach hr)
        exact ⟨r, t, RowShape.placeAt_of_typed (fun c hc => con ⟨c, hc⟩) (site_unfrozen ⟨T, top⟩) ty, fit, cover,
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
      have valid := U.valid r0 (.inl through)
      obtain ⟨_, held, z, stored, _, sel⟩ := H.valid r0 valid
      obtain ⟨q, hq, over⟩ := above r0 held z through stored sel
      obtain ⟨Z, T, atZ, fit, top⟩ := H.state y binder o ks bound r0 held z valid stored sel q hq
        ((ov_covers_iff.mp over).1.symm.trans same)
      exact ⟨Z, T, atZ, fit, ov_covers_trans top over, off⟩
    · exact absurd hr ov_mem_none

/-- A read or a consumption of a written place gives a value of its type. The
place is `p` itself, a frozen handle or a descriptor word on the way to it. What it reads in a
frozen value fits as that value fits the type the handles recorded name
(`contents`) [SHARE-1]. -/
theorem place_value (En : d.Entered) (H : Holds d a s prior) (U : Judges d.context a b gone p)
    (good : Joins.Good (RowBinding.StateRoot d.b) a) (B : Bridge d gone p s u prior acc)
    (plain : holderOf d.context p = none → .deref ∉ p.steps) {q : RPlace Ty} (root : q.root = p.root)
    (through : holderOf d.context q = holderOf d.context p) (self : q = p ∨ (∃ i, q.steps.getLast? = some (.measure i)) ∨
      ∃ t, d.b.placeTy d.tc q = some t ∧ d.tc.handle t = true)
    {sa : SAccess Ty} (place : sa.place = some q) (locs : sa.locs = resolve a q)
    (under : ∀ l ∈ sa.locs, underRow d.tc (d.pr d.fn d.j) d.b.row (sa.kind != .read) l = true) {y : Access}
    (makes : Makes d u acc y sa) (contents : y.place.root.isFrozen = true → FrozenFits d.tc (d.types u) u)
    {h : Held} (get : u.get? y.place = some h) {t : Ty} (ty : d.b.placeTy d.tc q = some t)
    (nb : q.steps.getLast? ≠ some (.measure Layout.bounds)) : ∃ v, h = .owned v ∧ fitsTy d.tc t v = true := by
  have law := En.bodies.cells
  obtain ⟨_, matched, held⟩ := makes
  have parts := held
  simp only [accessHeld, place] at parts
  split at parts
  case h_2 => cases parts
  rename_i x fresh
  obtain ⟨inside, typed⟩ := heldAddressParts parts
  have mem := List.contains_iff_mem.mp inside
  rcases named_place fresh mem typed ty nb with ⟨len, word⟩ | written
  · rw [show t = d.tc.word from word]
    exact length_fits law len get
  cases nf : y.place.root.isFrozen with
  | true =>
    obtain ⟨o, frozen⟩ : ∃ o, y.place.root = .frozen o := by
      cases hr : y.place.root <;> simp [hr, Root.isFrozen] at nf
      exact ⟨_, rfl⟩
    obtain ⟨T, top⟩ := written.rooted
    rw [frozen] at top
    obtain ⟨v, value, fit⟩ := (contents nf).of_reachTy _ o T top
    have whole : u.get? ⟨.frozen o, []⟩ = some (.owned v) := by simp [Store.get?, value]
    exact fits_at law (.inl (at_root top)) (RowHeldFit.holdsFit_mk (k := v.size + 1) whole
      (by simpa [exemptUnder, fitsTy] using fit))
      (ov_covers_iff.mpr ⟨frozen, List.nil_prefix⟩) written get
  | false =>
  have same := RowEdit.writtenTy_of (c := d.context) (val := d.val) (entry := d.entry) (now := u) (rt := d.types u)
    (act := d.f.act) (refs := boundSoFar d.f.act acc) (prior := boundSelectors d.f.act acc) (p := q) nf
  have at_ : RowFormedStep.PlaceAt d.tc u (d.types u) t y.place := placeAt_congr rfl same.symm written
  by_cases len : RowEdit.lengthPlace d.tc u (d.types u) y.place = true
  · rw [placeAt_type at_ (.inr ⟨rfl, lengthPlace_word len⟩)]
    exact length_fits law len get
  have off : sa.isWord = false := matched_off matched (Access.off_word fun _ eq => by
    obtain ⟨_, typedRoot⟩ := at_.rooted
    rw [eq] at typedRoot
    cases typedRoot)
  obtain ⟨l, hl, stores⟩ :=
    ((access_stored (c := d.context) matched held off (.inr (.inl ⟨q, place⟩))).resolve_left len).resolve_left
      (by simp [nf])
  have len' := (RowEdit.lengthPlace_root same).trans (Bool.eq_false_iff.mpr len)
  obtain ⟨live, state⟩ := U.operands.stands good U.ready U.no_state plain root through (locs ▸ hl)
  obtain ⟨Z, T, atZ, fit, cover, off⟩ := covered En H U B.refs (by rw [← B.types]; exact at_.rooted) live state
    (under l hl) stores fun r held z through' stored sel =>
      starts_above H B.refs B.bound fresh mem nf len' (through.trans through') stored sel
  obtain ⟨at', get'⟩ := B.back trivial off at_ get (by
    rcases self with rfl | ⟨i, last⟩ | ⟨v, decl, handle⟩
    · exact .inr (.inr ⟨_, x, fun _ => RowEdit.writtenTy_of, fresh, mem⟩)
    · left
      obtain ⟨ys, steps⟩ := List.getLast?_eq_some_iff.mp last
      obtain ⟨b, rfl⟩ : ∃ b : RPlace Ty, q = b.extend [.measure i] := ⟨⟨q.root, ys⟩, congrArg (RPlace.mk q.root) steps⟩
      have word := measure_ty ty
      rcases written with address | ⟨_, atWord⟩
      · exfalso
        rcases word_base fresh mem with ⟨z, _, eq, parent⟩ | ⟨isLen, _⟩
        · rw [eq, RowEdit.measure_untyped parent] at address
          cases address
        · exact len ((RowEdit.lengthPlace_root same).symm.trans isLen)
      · exact (RowEdit.wordPos_root same).symm.trans atWord
    · obtain rfl := Option.some.inj (decl.symm.trans ty)
      rcases at_ with address | ⟨_, word⟩
      · exact .inr (.inl ⟨_, address, handle⟩)
      · exact .inl word)
  exact fits_at law atZ fit cover at' get'

/-- A binding an operand takes holds a value before the event. -/
theorem taken_values (H : Holds d a s prior) (O : Operands d.context a b gone) :
    ∀ y ∈ gone, NoRef (s.root? (.binding d.f.act y)) := by
  intro y hy
  have alive := O.alive y hy
  obtain ⟨t, decl⟩ := own_decl (H.own y alive)
  obtain ⟨v, get, _⟩ := holdsFit_get (live_fit H.live alive decl) rfl
  exact owned_root get

omit [DecidableEq Ty] in
/-- Taking bindings that hold values changes no root's type. -/
theorem types_taken (before : ∀ y ∈ gone, NoRef (s.root? (.binding d.f.act y)))
    (after : ∀ y ∈ gone, NoRef (u.root? (.binding d.f.act y)))
    (same : ∀ R, (∀ y ∈ gone, R ≠ .binding d.f.act y) → u.root? R = s.root? R) : d.types u = d.types s :=
  types_apart fun R => by
    by_cases taken : ∃ y ∈ gone, R = .binding d.f.act y
    · obtain ⟨y, hy, rfl⟩ := taken
      exact .inr ⟨after y hy, before y hy⟩
    · exact .inl (same R fun y hy eq => taken ⟨y, hy, eq⟩)

/-- After reads and taken operands alone, the store holds elsewhere what it
held before the event. -/
theorem bridge_took {need : Prop} (H : Holds d a s prior) (O : Operands d.context a b gone) {r : StrandReach}
    {row row' : Row P} {left : List (SAccess Ty)} (M : EventMoves d r row s prior left row' u acc) (struck : Struck gone left) :
    Bridge d gone p s u prior acc need := by
  have before := taken_values H O
  obtain ⟨same, none_, bound⟩ := moves_taken M struck before
  have types := types_taken before none_ same
  refine ⟨fun x ref => same _ fun y hy eq => ?_, types, bound, fun x _ no => same _ fun y hy eq => ?_, fun _ {_ _ _} off at_ get _ => ?_⟩
  · have plain : d.b.isRef y = false := O.plain hy
    rw [(Root.binding.inj eq).2, plain] at ref
    cases ref
  · exact no ((Root.binding.inj eq).2 ▸ hy)
  · exact ⟨placeAt_congr (same _ off).symm (by rw [types]) at_, (RowOperands.get_congr (same _ off).symm).trans get⟩

/-! ## After an update took its target -/

/-- A resolution in the event starts from what it starts from before it. -/
theorem started (H : Holds d a s prior)
    (refs : ∀ x, d.b.isRef x = true → u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x))
    (bound : boundSoFar d.f.act acc = boundSoFar d.f.act prior)
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (valid : ∀ r, holderOf d.context p = some r → FirstEvent.Valid a.holders r) {z : Sel}
    (start : RowOperands.startSel d.context (formationStore d.entry u d.f.act p.root) d.f.act (boundSoFar d.f.act acc) p =
      some z) : RowOperands.startSel d.context s d.f.act [] p = some z ∧ SibsO (some z) := by
  cases through : holderOf d.context p with
  | none =>
    have start := start_root through start
    rcases root with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [hy] at start
      obtain rfl : Sel.one (Place.binding d.f.act y) = z := Option.some.inj start
      refine ⟨?_, trivial⟩
      simp only [RowOperands.startSel, through, hy]
      rfl
    · rw [hy] at start
      obtain rfl : Sel.one ⟨.constant y, []⟩ = z := Option.some.inj start
      refine ⟨?_, trivial⟩
      simp only [RowOperands.startSel, through, hy]
      rfl
  | some r =>
    obtain ⟨_, held, z0, stored, _, sel⟩ := H.valid r (valid r through)
    obtain ⟨ref, at_, _⟩ := RowOperands.holder_some through
    have hz : heldSel u d.f.act (boundSoFar d.f.act acc) r = some z := by
      have s := start
      rw [at_] at s
      simp only [RowOperands.startSel, through] at s
      exact s
    obtain rfl := still_selects H refs bound ref stored sel hz
    refine ⟨?_, held_sibs (Bool.and_eq_true_iff.mp H.formed).2 stored sel⟩
    simp only [RowOperands.startSel, through, List.lookup, stored, Option.bind_some, sel]

/-- What a place resolves to in the event it resolves to before it, where its
written steps select alike. -/
theorem resolved_before (H : Holds d a s prior)
    (refs : ∀ x, d.b.isRef x = true → u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x))
    (bound : boundSoFar d.f.act acc = boundSoFar d.f.act prior)
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (valid : ∀ r, holderOf d.context p = some r → FirstEvent.Valid a.holders r) {rt : Root → Option Ty} {x : Sel}
    (fresh : RowEdit.fresh d.context d.val d.entry u rt d.f.act (boundSoFar d.f.act acc) p = some x) {W : Place}
    (hW : W ∈ x.places) (nf : W.root.isFrozen = false)
    (back : ∀ z, RowOperands.under W.root z → .content ∉ (writtenSteps d.context p).2 → CallReplay.Walk d.tc d.val u rt z (writtenSteps d.context p).2 x →
      stepsFrom d.tc d.val s z (writtenSteps d.context p).2 = some x) :
    resolvePlaceWith (formationStep d.context.tc d.val s) d.context.body s d.f.act [] p = some x := by
  have plain := RowOperands.fresh_noDeref fresh
  unfold RowEdit.fresh at fresh
  rw [RowOperands.resolve_split] at fresh
  cases start : RowOperands.startSel d.context (formationStore d.entry u d.f.act p.root) d.f.act (boundSoFar d.f.act acc) p with
  | none =>
    rw [start, FormedFit.fold_none] at fresh
    cases fresh
  | some z =>
    rw [start] at fresh
    obtain ⟨start, sibs⟩ := started H refs bound root valid start
    have here := sibs_under sibs
    have stays := stays_out sibs plain (RowEdit.fresh_fold _ _ fresh) hW nf
    have whole := RowOperands.fold_under _ _ _ here plain stays (RowEdit.fresh_fold _ _ fresh)
    rw [← RowOperands.under_places whole hW] at here
    rw [RowOperands.resolve_split, start]
    exact back z here stays (CallReplay.Walk.of_fresh fresh)

/-- Places outside every frozen value whose locations the judgment says do not
overlap do not overlap before the event. -/
theorem compared_apart (En : d.Entered) (F : BoundaryFacts d pre s trace prior) (Ju : d.Judged)
    (good : Joins.Good (RowBinding.StateRoot d.b) (d.after pre)) {p q : RPlace Ty}
    (validp : ∀ r, holderOf d.context p = some r → FirstEvent.Valid (d.after pre).holders r)
    (validq : ∀ r, holderOf d.context q = some r → FirstEvent.Valid (d.after pre).holders r)
    (plainp : .deref ∉ (writtenSteps d.context p).2) (plainq : .deref ∉ (writtenSteps d.context q).2) {x y : Sel}
    (hx : resolvePlaceWith (formationStep d.context.tc d.val s) d.context.body s d.f.act [] p = some x)
    (hy : resolvePlaceWith (formationStep d.context.tc d.val s) d.context.body s d.f.act [] q = some y)
    (apart : ∀ l ∈ resolve (d.after pre) q, ∀ r ∈ resolve (d.after pre) p,
      overlapsLoc d.context.tc d.context.proves l r = false) :
    ∀ T ∈ y.places, T.root.isFrozen = false → ∀ W ∈ x.places, W.root.isFrozen = false → T.overlaps W = false := by
  intro T hT nfT W hW nfW
  obtain ⟨G, shared⟩ := F.shared
  have ranges := (Bool.and_eq_true_iff.mp F.wellFormed).2
  have weak : Joins.Good (fun _ => True) (d.after pre) := good.weaken fun _ _ => trivial
  have held : ∀ {q : RPlace Ty}, (∀ r, holderOf d.context q = some r → FirstEvent.Valid (d.after pre).holders r) →
      (holderOf d.context q).all (fun r => ((d.after pre).holders.find? (·.name == r)).any (·.invalid.isNone)) = true := by
    intro q valid
    cases through : holderOf d.context q with
    | none => rfl
    | some r =>
      obtain ⟨g, found, ok⟩ := valid r through
      simp [found, ok]
  obtain ⟨sibsy, located⟩ := RowComparison.operand (c := d.context) weak shared ranges plainq (held validq) hy
  obtain ⟨l, hl, sl⟩ := located ((ov_place_frozen sibsy hT).symm.trans nfT)
  obtain ⟨sibsx, located⟩ := RowComparison.operand (c := d.context) weak shared ranges plainp (held validp) hx
  obtain ⟨r, hr, sr⟩ := located ((ov_place_frozen sibsx hW).symm.trans nfW)
  have comparisons : RowComparisons d.context d.val d.entry s d.f.act := fun p q _ _ answer px qy =>
    groundedComparison (extra := []) F.apart (by
      rw [show q.extend ([] : List (StepR Ty)) = q by simp [RPlace.extend]]
      exact Ju.grounds p q answer)
      (fun _ _ _ _ cover _ => by simpa [RPlace.extend] using cover) px qy
  have facts : RowComparison.Facts d.context.tc d.context.proves d.val d.entry s d.f.act :=
    ⟨En.bodies.cells, F.wellFormed, Ju.answers _ (KeyVals.refl _), fun _ _ _ _ ha hx hy =>
      RowComparison.compared comparisons ha (hx.comparedAt F.params) (hy.comparedAt F.params)⟩
  exact ov_unfrozen nfT (((RowComparison.compare facts sl sr).2.2 (apart l hl r hr)).1 T hT W hW)

/-- What an access reads or consumes after a place was emptied is not under
that place. -/
theorem not_emptied {T W : Place} {h : Held} (put : s.put T none = some u) (get : u.get? W = some h) :
    T.covers W = false := by
  cases h with
  | owned v => exact CallReplay.uncovered put get
  | _ =>
    refine Bool.eq_false_iff.mpr fun cover => ?_
    obtain ⟨root, path⟩ := ov_covers_iff.mp cover
    have none_ : W.path = [] := by
      clear root path cover
      obtain ⟨R, steps⟩ := W
      cases steps with
      | nil => rfl
      | cons i rest =>
        exfalso
        cases top : u.root? R with
        | none => simp [Store.get?, top] at get
        | some v => cases v <;> simp [Store.get?, top] at get
    rw [none_, List.prefix_nil] at path
    have same : W = T := congr (congrArg Place.mk root) (none_.trans path.symm)
    rw [same, StateProof.get?_put_self put] at get
    cases get

/-- As the row starts, no parameter was passed a place of the activation. -/
theorem entry_outside (En : d.Entered) : passedRefsOutside d.entry d.f.act = true := by
  have agree := En.agrees
  unfold frameAgrees at agree
  simp only [Bool.and_eq_true] at agree
  exact (Bool.and_eq_true_iff.mp agree.1.2.2).1

/-- After an update took its target, a place judged apart from the target is as
before the event: its value is still there, so it is not under the target, and
the target is not under it. -/
theorem bridge_emptied {need : Prop} (En : d.Entered) (F : BoundaryFacts d pre s trace prior) (Ju : d.Judged)
    (own : ∀ y ∈ (d.after pre).live, d.b.isOwn y = true)
    (good : Joins.Good (RowBinding.StateRoot d.b) (d.after pre)) (U : Judges d.context (d.after pre) b gone p)
    {r : StrandReach} {row row' : Row P} {q : RPlace Ty} {A B : List (SAccess Ty)}
    (M : EventMoves d r row s prior (A ++ ⟨.consume, resolve (d.after pre) q, true, some q, none⟩ :: B) row' u acc)
    (quiet : ∀ x ∈ A, x.kind = .read) (before : Judges d.context (d.after pre) (d.after pre) [] q) (struck : Struck gone B)
    (under : ∀ l ∈ resolve (d.after pre) q, underRow d.tc (d.pr d.fn d.j) d.b.row true l = true)
    (apart : need → ∀ l ∈ resolve (d.after pre) q, ∀ r ∈ resolve (d.after pre) p,
      overlapsLoc d.context.tc d.context.proves l r = false)
    (captured : ∀ y, Captured d.context p y → ∀ m ∈ resolve (d.after pre) q, m.root ≠ .binding y) :
    Bridge d gone p s u prior acc need := by
  have H := BoundaryFacts.holds F own
  have law := En.bodies.cells
  obtain ⟨row₁, s₁, acc₁, M₁, M'⟩ := moves_split M A _ rfl
  obtain ⟨row₂, s₂, acc₂, M₂, M₃⟩ := moves_split M' [_] B rfl
  -- the reads of the target's resolution leave the store as it was
  have B₁ : Bridge d [] q s s₁ prior acc₁ := bridge_took H before.operands M₁ (Struck.reads quiet)
  obtain ⟨same₁, _, _⟩ := moves_taken (gone := []) M₁ (Struck.reads quiet) (by simp)
  have same₁ : ∀ R, s₁.root? R = s.root? R := fun R => same₁ R (by simp)
  -- the target
  obtain ⟨c, added, makes, move, rfl⟩ := moves_one M₂
  obtain ⟨_, matched, held⟩ := id makes
  have kind : c.kind = .consume := (matched_kind matched).1
  have put := (RowShape.advance_consume move kind).1
  obtain ⟨y, tT, freshT, inT, ty, nm, typed⟩ := consumed_address kind held
  have nfT : c.place.root.isFrozen = false := move.unfrozen (by rw [kind]; simp)
  replace typed := (RowEdit.address_root (RowEdit.writtenTy_of nfT)).symm.trans typed
  obtain ⟨h0, get0⟩ : ∃ h, s₁.get? c.place = some h := by
    cases move with
    | consume _ _ hg _ => exact ⟨_, hg⟩
    | read ha => rw [ha] at kind; cases kind
    | write ha => rw [ha] at kind; cases kind
    | claim ha => rw [ha] at kind; cases kind
  have plainq : holderOf d.context q = none → .deref ∉ q.steps := fun none_ => by
    have plain := RowOperands.fresh_noDeref freshT
    rwa [written_none none_] at plain
  obtain ⟨w, rfl, _⟩ := place_value En H before good B₁ plainq rfl rfl (.inl rfl) rfl rfl under makes
    (fun frozen => by rw [nfT] at frozen; cases frozen) get0 ty
    (nm Layout.bounds)
  obtain ⟨T0, topT, _⟩ := Option.bind_eq_some_iff.mp typed
  have not_ref : ∀ x, d.b.isRef x = true → c.place.root ≠ .binding d.f.act x := by
    intro x ref eq
    rw [eq] at topT
    have decl := site_decl En topT
    simp [Body.isRef, decl] at ref
  have same₂ : ∀ R, c.place.root ≠ R → s₂.root? R = s₁.root? R := fun R ne => RowOperands.advance_root move R fun _ => ne
  have emptied := put_none put
  have types₂ : d.types s₂ = d.types s₁ := types_apart fun R => by
    by_cases eq : c.place.root = R
    · exact .inr ⟨eq ▸ emptied, eq ▸ owned_root get0⟩
    · exact .inl (same₂ R eq)
  have types₁ := B₁.types
  -- the operands taken since
  have before₂ : ∀ y ∈ gone, NoRef (s₂.root? (.binding d.f.act y)) := by
    intro y hy
    by_cases eq : c.place.root = .binding d.f.act y
    · exact eq ▸ emptied
    · rw [same₂ _ eq, same₁]
      exact taken_values H U.operands y hy
  obtain ⟨same₃, none₃, bound₃⟩ := moves_taken M₃ struck before₂
  have types₃ := types_taken before₂ none₃ same₃
  have bound : boundSoFar d.f.act acc = boundSoFar d.f.act prior :=
    bound₃.trans ((advance_bound move (by rw [kind]; simp)).trans B₁.bound)
  have refs : ∀ x, d.b.isRef x = true → u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x) := by
    intro x ref
    refine (same₃ _ fun y hy eq => ?_).trans ((same₂ _ (not_ref x ref)).trans (same₁ _))
    have plain : d.b.isRef y = false := U.operands.plain hy
    rw [(Root.binding.inj eq).2, plain] at ref
    cases ref
  refine ⟨refs, types₃.trans (types₂.trans types₁), bound, fun x cap no => ?_, fun required {W t h} off at_ get way => ?_⟩
  · refine (same₃ _ fun y hy eq => no (by
      rw [(Root.binding.inj eq).2]
      exact hy)).trans ((same₂ _ fun root => ?_).trans (same₁ _))
    obtain ⟨_, l, hl, conc⟩ := RowOwners.match_loc matched rfl
    exact captured x cap l hl ((RowKept.root_known l).trans (known_binding (entry_outside En)
      (rootCovers (RowOwners.plain_of_under (under l hl)) conc nfT) root))
  · have nfW := site_unfrozen at_.rooted
    have get₂ : s₂.get? W = some h := (RowOperands.get_congr (same₃ _ off).symm).trans get
    have above := not_emptied put get₂
    have safe : c.place.covers W = true → W.path.length ≤ c.place.path.length := fun cover => by
      rw [above] at cover
      cases cover
    have down : ∀ {v : Ty}, RowFormedStep.PlaceAt d.tc u (d.types u) v W → RowFormedStep.PlaceAt d.tc s₁ (d.types s₁) v W := by
      intro v at_
      have at₂ : RowFormedStep.PlaceAt d.tc s₂ (d.types s₁) v W :=
        placeAt_congr (same₃ _ off).symm (by rw [types₃, types₂]) at_
      rcases at₂ with ty | ⟨eq, word⟩
      · exact .inl ((RowEdit.addressTy_put put safe).symm.trans ty)
      · exact .inr ⟨eq, (RowEdit.wordPos_put put safe).symm.trans word⟩
    have beside : c.place.overlaps W = false := by
      rcases way with word | ⟨tW, addr, handle⟩ | ⟨rt, x, agree, fresh, hW⟩
      · have below : W.covers c.place = false := by
          have word₂ : RowEdit.wordPos d.tc s₂ (d.types s₁) W = true := by
            refine (wordPos_congr fun z hz => ?_).trans word
            exact RowOperands.addressTy_congr (by rw [hz]; exact (same₃ _ off).symm) (by rw [types₃, types₂])
          exact RowHeldFit.word_covers_none ((RowEdit.wordPos_put put safe).symm.trans word₂) typed
        simp only [Place.overlaps, above, below, Bool.or_self]
      · have addr₂ : RowEdit.addressTy d.tc s₂ (d.types s₁) W = some tW :=
          (RowOperands.addressTy_congr (same₃ _ off).symm (by rw [types₃, types₂])).trans addr
        have addr₁ := (RowEdit.addressTy_put put safe).symm.trans addr₂
        have below : W.covers c.place = false := by
          refine Bool.eq_false_iff.mpr fun cov => ?_
          obtain ⟨root, tail, path⟩ := ov_covers_iff.mp cov
          have eq : c.place = W.below tail := congr (congrArg Place.mk root) path.symm
          have child := typed
          rw [eq] at child
          obtain rfl := RowEdit.handle_leaf addr₁ handle child
          have same : c.place = W := by simpa [Place.below] using eq
          rw [same, ov_covers_refl] at above
          cases above
        simp only [Place.overlaps, above, below, Bool.or_self]
      · have validp : ∀ r, holderOf d.context p = some r → FirstEvent.Valid (d.after pre).holders r :=
          fun r through => U.valid r (.inl through)
        have validq : ∀ r, holderOf d.context q = some r → FirstEvent.Valid (d.after pre).holders r :=
          fun r through => before.valid r (.inl through)
        have plain := RowOperands.fresh_noDeref fresh
        have plainT := RowOperands.fresh_noDeref freshT
        refine compared_apart En F Ju good validp validq plain plainT ?_ ?_ (apart required) _ inT nfT _ hW nfW
        · refine resolved_before H refs bound U.named.root validp fresh hW nfW fun z here stays walk => ?_
          have back := walk_congr (u := s₂) (rt' := d.types s₁) (same₃ _ off).symm
            (by rw [agree _ nfW, types₃, types₂]) walk stays here
          have walk := (back.before law ⟨put, .inr ⟨w, _, get0, typed⟩⟩).steps
          unfold stepsFrom at walk ⊢
          exact RowOperands.fold_congr _ _ _ plain walk (fun _ _ _ _ => same₁ _) (same₁ _)
        · refine resolved_before H B₁.refs B₁.bound before.named.root validq freshT inT nfT fun z _ _ walk => ?_
          have walk := walk.steps
          unfold stepsFrom at walk ⊢
          exact RowOperands.fold_congr _ _ _ plainT walk (fun _ _ _ _ => same₁ _) (same₁ _)
    have get₁ : s₁.get? W = some h := (StateProof.get?_put_apart put beside).symm.trans get₂
    exact ⟨placeAt_congr (same₁ _).symm (by rw [types₁]) (down at_), (RowOperands.get_congr (same₁ _).symm).trans get₁⟩

/-! ## The kind of what a read gives -/

/-- A binding that holds a value or a reference before the event, as the
analysis says, and is as it was, holds one of the kind it is declared to. -/
theorem whole_value (H : Holds d a s prior) {x : String} (readable : a.readable x = true)
    (root : u.root? (.binding d.f.act x) = s.root? (.binding d.f.act x)) {h : Held}
    (get : u.get? (Place.binding d.f.act x) = some h) : Kind.admitsAt d.tc (bindingKind d.b d.runs x) h := by
  have stored : s.root? (.binding d.f.act x) = some h := root.symm.trans get
  unfold AState.readable at readable
  rcases Bool.or_eq_true_iff.mp readable with alive | valid
  · have alive := List.contains_iff_mem.mp alive
    obtain ⟨t, decl⟩ := own_decl (H.own x alive)
    have kind : bindingKind d.b d.runs x = some (.value t) := by simp [bindingKind, decl]
    have here : s.get? (Place.binding d.f.act x) = some h := stored
    obtain ⟨v, rfl, fit⟩ := value_of_fit (live_fit H.live alive decl) here
    rw [kind]
    exact fit
  · obtain ⟨g, found, ok⟩ := any_witness valid
    obtain ⟨t, held, z, stored', decl, sel⟩ := H.valid x ⟨g, found, Option.isNone_iff_eq_none.mp ok⟩
    obtain rfl := Option.some.inj (stored'.symm.trans stored)
    cases run : d.runs x with
    | none =>
      have kind : bindingKind d.b d.runs x = some .ref := by simp [bindingKind, decl, run]
      rw [kind]
      exact H.refs x _ _ z kind (.inl rfl) stored sel
    | some entries =>
      have kind : bindingKind d.b d.runs x = some (.run entries) := by simp [bindingKind, decl, run]
      rw [kind]
      exact H.refs x _ _ z kind (.inr ⟨_, rfl⟩) stored sel

/-- What an access that names a place gives is of the kind of that place. -/
theorem place_kind (En : d.Entered) (H : Holds d a s prior) (U : Judges d.context a b gone p)
    (good : Joins.Good (RowBinding.StateRoot d.b) a) (B : Bridge d gone p s u prior acc)
    (plain : holderOf d.context p = none → .deref ∉ p.steps) {q : RPlace Ty} (root : q.root = p.root)
    (through : holderOf d.context q = holderOf d.context p) (self : q = p ∨ (∃ i, q.steps.getLast? = some (.measure i)) ∨
      ∃ t, d.b.placeTy d.tc q = some t ∧ d.tc.handle t = true)
    {sa : SAccess Ty} (place : sa.place = some q) (locs : sa.locs = resolve a q)
    (under : ∀ l ∈ sa.locs, underRow d.tc (d.pr d.fn d.j) d.b.row (sa.kind != .read) l = true) {y : Access}
    (makes : Makes d u acc y sa) (contents : y.place.root.isFrozen = true → FrozenFits d.tc (d.types u) u)
    {h : Held} (get : u.get? y.place = some h) : Kind.admitsAt d.tc (accessKind d.context d.runs sa) h := by
  have general : accessKind d.context d.runs sa =
      (if q.steps.getLast? = some (.measure Layout.bounds) then none else (d.b.placeTy d.tc q).map .value) →
      Kind.admitsAt d.tc (accessKind d.context d.runs sa) h := by
    intro kind
    rw [kind]
    split
    · trivial
    · rename_i nb
      cases ty : d.b.placeTy d.tc q with
      | none => trivial
      | some t =>
        obtain ⟨v, rfl, fit⟩ := place_value En H U good B plain root through self place locs under makes contents get ty nb
        exact fit
  obtain ⟨R, ss⟩ := q
  cases R with
  | state x => exact absurd root.symm (U.no_state x)
  | refParam x => exact general (by unfold accessKind; rw [place]; rfl)
  | constant x => exact general (by unfold accessKind; rw [place]; rfl)
  | binding x =>
    cases ss with
    | cons e ss => exact general (by unfold accessKind; rw [place]; rfl)
    | nil =>
      -- a whole binding, which owns its value
      obtain ⟨_, _, held⟩ := id makes
      simp only [accessHeld, place] at held
      split at held
      case h_2 => cases held
      rename_i sel fresh
      obtain ⟨inside, typed⟩ := heldAddressParts held
      have here : y.place.root = .binding d.f.act x := by
        unfold RowEdit.fresh at fresh
        rw [RowBinding.direct_resolution (p := ⟨.binding x, []⟩) (by simp)] at fresh
        have fresh : some (Sel.one (Place.binding d.f.act x)) = some sel := fresh
        obtain rfl := Option.some.inj fresh
        exact congrArg Place.root (List.mem_singleton.mp (List.contains_iff_mem.mp inside))
      obtain ⟨t, ty⟩ : ∃ t, d.b.placeTy d.tc ⟨.binding x, []⟩ = some t := by
        unfold RowEdit.editTyped at typed
        split at typed
        · obtain ⟨t, ty, _⟩ := any_witness typed
          exact ⟨t, ty⟩
        · obtain ⟨t, ty, _⟩ := any_witness typed
          exact ⟨t, ty⟩
      obtain ⟨v, rfl, fit⟩ := place_value En H U good B plain root through self place locs under makes contents get ty (by simp)
      obtain ⟨T, top⟩ := (RowShape.edit_placed (c := d.context) typed (by simp) ty).rooted
      rw [here] at top
      have decl := site_decl En ((RowEdit.writtenTy_of (r := .binding d.f.act x) rfl).symm.trans top)
      have own : t = T := by
        simp only [Body.placeTy, decl, Option.map_some, Option.bind_some, stepsTy, List.foldl_nil] at ty
        exact (Option.some.inj ty).symm
      subst own
      have kind : accessKind d.context d.runs sa = some (.value t) := by
        have whole : accessKind d.context d.runs sa = bindingKind d.b d.runs x := by unfold accessKind; rw [place]; rfl
        rw [whole]
        simp [bindingKind, decl]
      rw [kind]
      exact fit

/-- The place an access of a judged place names is that place, a frozen handle or a descriptor
word on the way to it. -/
theorem named_by (U : Judges d.context a b gone p) {sa : SAccess Ty} (names : DirectNames (keyWidths d.val) d.context a p sa)
    {y : Access} (makes : Makes d u acc y sa) {q : RPlace Ty} (place : sa.place = some q) :
    (holderOf d.context p = none → .deref ∉ p.steps) ∧ q.root = p.root ∧ holderOf d.context q = holderOf d.context p ∧
      (q = p ∨ (∃ i, q.steps.getLast? = some (.measure i)) ∨
      ∃ t, d.b.placeTy d.tc q = some t ∧ d.tc.handle t = true) ∧ sa.locs = resolve a q := by
  cases names with
  | itself kind mark _ eq =>
    subst eq
    obtain rfl := Option.some.inj place
    refine ⟨fun none_ => ?_, rfl, rfl, .inl rfl, rfl⟩
    obtain ⟨_, _, held⟩ := makes
    simp only [accessHeld] at held
    split at held
    · rename_i fresh
      have plain := RowOperands.fresh_noDeref fresh
      rwa [written_none none_] at plain
    · cases held
  | resolves mem =>
    rcases resolve_kinds mem with ⟨_, _, no, _⟩ | ⟨m, w, e, rfl, index, slot, through⟩ | ⟨_, no⟩ | ⟨m, rfl, index, through⟩
    · rw [no] at place
      cases place
    · obtain rfl : (p.take m).extend [.measure w] = q := Option.some.inj place
      exact ⟨U.named.direct ⟨e, List.mem_of_getElem? index, .inl slot⟩, rfl, through, .inr (.inl ⟨w, by simp [RPlace.extend]⟩),
        StateLanding.resolve_extend_step _ _ (by simp)⟩
    · rw [no] at place
      cases place

    · obtain rfl : p.take m = q := Option.some.inj place
      refine ⟨U.named.direct ⟨_, List.mem_of_getElem? index, .inr rfl⟩, rfl, through, .inr (.inr ?_), rfl⟩
      obtain ⟨_, _, held⟩ := makes
      simp only [accessHeld] at held
      split at held
      · obtain ⟨_, t, ty, handle, _⟩ := heldHandle held
        exact ⟨t, ty, handle⟩
      · cases held

/-- A read or a consumption of a written place gives a value of its type. -/
theorem read_value (En : d.Entered) (H : Holds d a s prior) (U : Judges d.context a b gone p)
    (good : Joins.Good (RowBinding.StateRoot d.b) a) (B : Bridge d gone p s u prior acc) {sa : SAccess Ty}
    (names : DirectNames (keyWidths d.val) d.context a p sa)
    (under : ∀ l ∈ sa.locs, underRow d.tc (d.pr d.fn d.j) d.b.row (sa.kind != .read) l = true) {y : Access}
    (makes : Makes d u acc y sa) (contents : y.place.root.isFrozen = true → FrozenFits d.tc (d.types u) u)
    {h : Held} (get : u.get? y.place = some h) {q : RPlace Ty} (place : sa.place = some q) {t : Ty} (ty : d.b.placeTy d.tc q = some t) (nb : q.steps.getLast? ≠ some (.measure Layout.bounds)) :
    ∃ v, h = .owned v ∧ fitsTy d.tc t v = true := by
  obtain ⟨plain, root, through, self, locs⟩ := named_by U names makes place
  exact place_value En H U good B plain root through self place locs under makes contents get ty nb

/-- Each read and each consumption of a judged place, its resolution's reads
included, gives a value of the kind chapter 7's view gives its place. -/
theorem read_kind (En : d.Entered) (H : Holds d a s prior) (U : Judges d.context a b gone p)
    (good : Joins.Good (RowBinding.StateRoot d.b) a) {sa : SAccess Ty}
    (B : Bridge d gone p s u prior acc (sa.place ≠ none))
    (names : DirectNames (keyWidths d.val) d.context a p sa)
    (under : ∀ l ∈ sa.locs, underRow d.tc (d.pr d.fn d.j) d.b.row (sa.kind != .read) l = true) {y : Access}
    (makes : Makes d u acc y sa) (contents : y.place.root.isFrozen = true → FrozenFits d.tc (d.types u) u)
    {h : Held} (get : u.get? y.place = some h) : Kind.admitsAt d.tc (accessKind d.context d.runs sa) h := by
  cases place : sa.place with
  | some q =>
    obtain ⟨plain, root, through, self, locs⟩ := named_by U names makes place
    exact place_kind En H U good (B.require (by rw [place]; simp)) plain root through self place locs under makes contents get
  | none =>
    have binding : sa.subject = none ∨ (∃ x i, sa.subject = some (.key ⟨x, i, none⟩)) →
        Kind.admitsAt d.tc (accessKind d.context d.runs sa) h := by
      intro subject
      cases names with
      | itself _ _ _ eq => rw [eq] at place; cases place
      | resolves mem =>
        rcases resolve_kinds mem with ⟨x, locs, _, why⟩ | ⟨m, w, e, eq, _⟩ | ⟨⟨k, i, n, byte⟩, _⟩ | ⟨_, eq, _⟩
        · obtain ⟨_, matched, _⟩ := makes
          rw [at_binding matched locs] at get
          have kind : accessKind d.context d.runs sa = bindingKind d.b d.runs x := by
            unfold accessKind
            rcases subject with key | ⟨_, _, key⟩ <;> rw [place, key, locs] <;> rfl
          rw [kind]
          rcases why with holder | captured | state
          · obtain ⟨g, found, ok⟩ := U.valid x (.inl holder)
            refine whole_value H ?_ (B.refs x (RowOperands.holder_some holder).1) get
            simp [AState.readable, found, ok]
          · obtain ⟨readable, stays⟩ := U.captured x captured
            exact whole_value H readable (B.captured x captured stays) get
          · exact absurd state (U.no_state x)
        · rw [eq] at place
          cases place
        · rcases subject with key | ⟨_, _, key⟩ <;> rw [key] at byte <;> cases byte
        · rw [eq] at place
          cases place
    cases key : sa.subject with
    | none => exact binding (.inl key)
    | some k =>
      cases k with
      | preparation x =>
        cases names with
        | itself _ _ _ eq => rw [eq] at place; cases place
        | resolves mem =>
          rcases resolve_subjects mem with ⟨_, _, _, no, _⟩ | ⟨_, _, _, eq, _⟩ | ⟨⟨_, _, _, byte⟩, _⟩ | ⟨_, eq, _⟩
          · rcases no with no | ⟨_, no⟩ <;> rw [no] at key <;> cases key
          · rw [eq] at key; cases key
          · rw [byte] at key; cases key
          · rw [eq] at key; cases key
      | word => unfold accessKind; rw [place, key]; trivial
      | crossing => unfold accessKind; rw [place, key]; trivial
      | key r =>
        obtain ⟨x, i, n⟩ := r
        cases n with
        | none => exact binding (.inr ⟨x, i, key⟩)
        | some n =>
          unfold accessKind
          rw [place, key]
          have held := makes.2.2
          simp only [accessHeld, place, key, Option.all_some, keyHeld] at held
          cases fresh : RowEdit.fresh d.context d.val d.entry u
              (RowEdit.writtenTy d.context d.val d.entry u (d.types u) d.f.act (boundSoFar d.f.act acc)
                (boundSelectors d.f.act acc) (keyPlace x)) d.f.act (boundSoFar d.f.act acc) (keyPlace x) with
          | none => simp [fresh] at held
          | some sel =>
            cases sel with
            | one => simp [fresh] at held
            | elems =>
              simp only [fresh, Option.any_eq_true, Bool.and_eq_true, get] at held
              obtain ⟨byte, _, _, valid⟩ := held
              cases h with
              | owned v =>
                change (Prelude.KeySet.byte (some v)).isSome = true
                have eq : Prelude.KeySet.byte (some v) = some byte := eq_of_beq valid
                rw [eq]
                rfl
              | ref | range => cases valid

end Site

end EventCut
end Kernel
