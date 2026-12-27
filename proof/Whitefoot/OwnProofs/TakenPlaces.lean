import Whitefoot.OwnProofs.CallProjection
import Whitefoot.OwnProofs.CallReplay
import Whitefoot.OwnProofs.EventSelections

/-!
# What an event uses after it emptied a place (part L4)

An end take empties the last slot of a window and then writes the window's
length. An update takes the old value out of its target and then evaluates its
other arguments. The later accesses are at places resolved in a store that
lacks the value taken (`Emptied`).

What is not under the place taken is still there (`Emptied.carries`), and a
place resolved now resolved alike before the take (`Emptied.reaches`), since a
step through a missing value forms nothing. So the judgment, which compares the
places in the state before the event, says that the place taken is above no
later one (`place_beside`), nor above a descriptor word read on the way to one
(`word_beside`). A reference the judgment leaves valid after the take selects no
place at or under the one taken (`prefix_beside`), so the bytes of a map's key
are still there.

The place taken is not under a later one either. The judgment says so of two
places (`place_beside`), a descriptor word has no typed part (`word_beside`),
and a byte has no part at all (`byte_beside`).
-/

namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

section Walks
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {s u : Store} {rt rt' : Root → Option Ty}
  {R : Root}

/-- A step from a selection under the root `R` that enters no frozen value reads
the store at `R` alone. -/
theorem projection_congr (root : u.root? R = s.root? R) (types : rt' R = rt R) {x y : Sel} {a : StepR Ty}
    (hx : RowTail.under R x) (stay : a ≠ .content) (h : CallReplay.Projection tc val s rt x a y) :
    CallReplay.Projection tc val u rt' x a y ∧ RowTail.under R y := by
  have plain : (.deref : StepR Ty) ∉ [a] := fun m => h.direct (List.mem_singleton.mp m).symm
  have formed : [a].foldl (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val s sel a) (some x) =
      some y := h.formed
  have stays : (.content : StepR Ty) ∉ [a] := fun m => stay (List.mem_singleton.mp m).symm
  have below := RowTail.fold_under [a] x y hx plain stays formed
  refine ⟨⟨?_, h.direct, ?_, ?_, ?_, ?_⟩, below⟩
  · exact RowTail.fold_congr [a] x y plain formed (fun _ at_ => absurd (List.mem_of_getElem? at_) stays) (by rw [RowTail.under_anchor below]; exact root.symm)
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
  · have atX : (RowTail.anchor x).root = R := RowTail.under_anchor hx
    have side : x.storage.root = R := by cases x <;> exact atX
    exact (RowTail.parentFits_congr (z := x) (s := u) (u := s) (by rw [atX]; exact root)).trans
      ((RowEdit.parentFits_root (z := x) (rt' := rt') (rt := rt) (by rw [side]; exact types)).trans h.fits)

theorem walk_congr (root : u.root? R = s.root? R) (types : rt' R = rt R) {x y : Sel} {ss : List (StepR Ty)}
    (h : CallReplay.Walk tc val s rt x ss y) (stays : .content ∉ ss) :
    RowTail.under R x → CallReplay.Walk tc val u rt' x ss y := by
  induction h with
  | nil => exact fun _ => .nil _
  | cons head _ ih =>
    intro hx
    obtain ⟨head, hy⟩ := projection_congr root types hx (fun eq => stays (eq ▸ List.mem_cons_self)) head
    exact .cons head (ih (fun mem => stays (List.mem_cons_of_mem _ mem)) hy)

variable {c : Ctx Ty} {entry : Store} {act : ActId} {refs : List (String × Option Sel)} {b : RPlace Ty} {sel : Sel}
  {W : Place}

/-- A descriptor word a place names is a part of the one place before it, which
has such a word, or the length of the entries selected before it. -/
theorem word_base {w : Nat} (fresh : RowEdit.fresh c val entry s rt act refs (b.extend [.measure w]) = some sel)
    (mem : W ∈ sel.places) : (∃ q, RowEdit.fresh c val entry s rt act refs b = some (.one q) ∧ W = q.below [w] ∧
        RowEdit.parentFits c.tc s rt (.one q) (.measure w) = true) ∨
      (RowEdit.lengthPlace c.tc s rt W = true ∧
        ∃ q es, RowEdit.fresh c val entry s rt act refs b = some (.elems q es) ∧ W.root = q.root) := by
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
          exact .inr ⟨by rw [List.mem_singleton.mp mem]; exact measure_length parent, q, es, hz, by rw [List.mem_singleton.mp mem]; rfl⟩
        · cases last
    · cases last
  · cases last

/-- The last slot a place names is a slot of the storage before it, whose length
is one more than the slot's offset. Selecting it by that offset selects the same
place. -/
theorem last_base {t : Ty} (fresh : RowEdit.fresh c val entry s rt act refs (b.extend [.part t .last]) = some sel)
    (mem : W ∈ sel.places) : ∃ q n, RowEdit.fresh c val entry s rt act refs b = some (.one q) ∧
      RowEdit.storageAt c.tc s rt q = some t ∧ (∃ k, W = q.below [Layout.slots, k]) ∧
      RowEdit.parentFits c.tc s rt (.one q) (.index t 0) = true ∧
      (Sel.one q).stepBound c.tc (fun _ => n) s (.index t 0) = true ∧
      (Sel.one q).stepShaped c.tc (fun _ => n) s (.index t 0) = true ∧
      selStep c.tc (fun _ => n) s (.one q) (.index t 0) = some (.one W) := by
  have whole := fresh
  unfold RowEdit.fresh at fresh
  rw [resolve_final_step _ _ _ _ _ b (.part t .last) (by simp)] at fresh
  obtain ⟨z, hz, last⟩ := Option.bind_eq_some_iff.mp fresh
  have first : RowEdit.fresh c val entry s rt act refs b = some z := hz
  unfold RowEdit.freshStep at last
  split at last
  · rename_i parent
    cases z with
    | elems b es =>
      unfold formationStep at last
      split at last
      · simp [selStep] at last
      · cases last
    | one q =>
      obtain ⟨base, n, h, k, desc, pos, rfl⟩ := RowShape.part_slot whole (RowEdit.fresh_resolves first) last mem
      have shaped : (Sel.one q).stepShaped c.tc val s (.part t .last) = true := by
        unfold formationStep at last
        split at last
        · exact (Bool.and_eq_true_iff.mp ‹_›).2
        · cases last
      refine ⟨q, n - 1, first, base, ⟨_, rfl⟩, parent, ?_, shaped, ?_⟩
      · have len : wordAt s q Layout.len = some n := (ov_desc_words desc).1
        simp only [Sel.stepBound, Sel.len?, len, Option.any_some, decide_eq_true_eq]
        omega
      · show (descriptor s q).bind _ = _
        rw [desc]
        rfl
  · cases last

end Walks

/-- Steps below a place, the first of which selects a slot, extend each of its
locations. -/
theorem resolve_extend_slot {Ty : Type} (st : AState Ty) (p : RPlace Ty) {a : StepR Ty} (slot : a.isSlot = true)
    (ss : List (StepR Ty)) : resolve st (p.extend (a :: ss)) = (resolve st p).map (·.extend (a :: ss)) := by
  obtain ⟨r, xs⟩ := p
  cases r with
  | binding x =>
    cases xs with
    | nil => cases a <;> first | (cases slot; done) | simp [RPlace.extend, resolve, Loc.extend]
    | cons b rest =>
      cases b with
      | deref =>
        simp only [RPlace.extend, List.cons_append, resolve]
        cases st.holders.find? (·.name == x) with
        | none => rfl
        | some g =>
          rw [List.map_map]
          apply congrArg (fun f : Loc Ty → Loc Ty => g.targets.map f)
          funext l
          cases l <;> simp [Function.comp_apply, Loc.extend, RPlace.extend, List.append_assoc]
      | _ => rfl
  | _ => rfl

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
variable {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)} {sa : SAccess Ty}
  {acc : Access} {value : Option Held}

/-- Outside a frozen value, a selected place is at or above no storage that steps
judged apart from it go through, and overlaps no place judged apart from it. -/
theorem chosen_misses (I : Inside d pre post e) {G : TargetMap} {p b : RPlace Ty} {x : Sel} {q : Place}
    (hx : Chosen I G p x) (hy : Chosen I G b (.one q)) (dx : .deref ∉ (writtenSteps d.context p).2)
    (dy : .deref ∉ (writtenSteps d.context b).2) {a : StepR Ty} {extra : List (StepR Ty)} (slot : a.isSlot = true)
    (apart : ∀ l ∈ resolve (d.after pre) p, ∀ r ∈ resolve (d.after pre) (b.extend (a :: extra)),
      overlapsLoc d.R.tc d.context.proves l r = false) {W : Place} (hW : W ∈ x.places) : W.strikes q = false := by
  obtain ⟨⟨l, hl, sx⟩, _⟩ := hx
  obtain ⟨⟨r, hr, sy⟩, _⟩ := hy
  have good : Joins.Good (fun _ => True) (d.after pre) := by
    have h := RowEdit.prefix_good (d := I.S.row.toRowRun) (pre := pre) (List.prefix_refl _)
    rw [I.S.state] at h
    exact h
  have cells : LawfulCells d.R.tc := law d
  have answers := RowKeyEdits.answers_under I.S.row (KeyVals.refl _)
  have opened := StatesApart.at_boundary I.S.row I.S.row.finalBoundary
  have compared := (RowKeyEdits.compare_under I.S.row (KeyVals.refl _) (standing_ranges I).1 (standing_ranges I).2
    opened).1
  have facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store I.S.store d.f.act :=
    ⟨cells, (standing_ranges I).2, answers, fun _ _ _ _ ha hx hy =>
      compared _ _ _ _ ha (hx.comparedAt (standing_ranges I).1) (hy.comparedAt (standing_ranges I).1)⟩
  have ground : RowComparison.Ground d.context (d.R.val d.m d.f) d.m.store d.f.act := fun p q answer =>
    I.S.row.grounded p q answer
  refine RowComparison.before_slot (c := d.context) facts (standing_ranges I).1 ground opened sx sy
    (RowComparison.argumentSuffix good dx hl) (RowComparison.argumentSuffix good dy hr) slot (extra := extra) ?_ W hW
  have no := apart l hl (r.extend (a :: extra)) (by
    rw [resolve_extend_slot _ _ slot]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩)
  unfold overlapsLoc at no
  change judgeLoc d.R.tc d.context.proves l (r.extend (a :: extra)) = .disjoint
  generalize judgeLoc d.R.tc d.context.proves l (r.extend (a :: extra)) = v at no ⊢
  cases v <;> first | rfl | exact absurd no (by decide)

/-- An access that consumes a place itself has the type written at its
address. -/
theorem consume_address {p : RPlace Ty} (nf : acc.place.root.isFrozen = false) (kind : acc.kind = .consume) {k : AccessKind} {locs : List (Loc Ty)} {mark : Bool}
    {key : Option KeyRead}
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc ⟨k, locs, mark, some p, key⟩ = true) : ∃ t, d.b.placeTy d.R.tc p = some t ∧
    RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) acc.place = some t := by
  simp only [accessHeld] at held
  split at held
  · have typed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).2
    rw [RowEdit.editTyped_root (RowEdit.writtenTy_of nf)] at typed
    unfold RowEdit.editTyped at typed
    rw [ite_eq_right (by simp [kind])] at typed
    split at typed
    · simp [kind] at typed
    · obtain ⟨u, tu, at_⟩ := any_witness typed
      exact ⟨u, tu, beq_iff_eq.mp at_⟩
  · cases held

/-- The event consumed the place `T` in a store that held at every root what the
boundary left there. Since then only bindings of `left` changed. -/
structure Emptied (I : Inside d pre post e) (left : List String) (T : Place) where
  before : Store
  after : Store
  type : Ty
  same : ∀ R, before.root? R = I.s₁.root? R
  acts₁ : before.acts = I.s₁.acts
  acts₂ : after.acts = d.store.acts
  put : before.put T none = some after
  typed : RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) T = some type
  occupied : ∃ w, before.get? T = some (.owned w)
  rest : ∀ R, Off d left R → d.store.root? R = after.root? R
  plain : ∀ y ∈ left, d.b.isRef y = false

namespace Emptied
variable {I : Inside d pre post e} {gone : List String} {T : Place} (E : Emptied I gone T)
include E

theorem types₁ : d.R.rootTy d.st.frames E.before = d.R.rootTy d.st.frames I.s₁ :=
  types_since (d := d) (gone := []) (by simp) fun R _ => E.same R

theorem types₂ : d.R.rootTy d.st.frames E.after = d.R.rootTy d.st.frames E.before :=
  RowShares.stackRootTy_put E.put (RowShares.typed_apart I.S.row.toRowRun E.typed)

theorem types₃ : d.R.rootTy d.st.frames d.store = d.R.rootTy d.st.frames E.after := types_since E.plain E.rest

theorem types : d.R.rootTy d.st.frames d.store = d.R.rootTy d.st.frames I.s₁ :=
  E.types₃.trans (E.types₂.trans E.types₁)

theorem rooted : ∃ t, d.R.rootTy d.st.frames I.s₁ T.root = some t := by
  obtain ⟨t, top, _⟩ := Option.bind_eq_some_iff.mp E.typed
  rw [E.types₁] at top
  exact ⟨t, top⟩

/-- The place taken has a declared type, so it is of no frozen value. -/
theorem unfrozen : T.root.isFrozen = false := by
  obtain ⟨_, top⟩ := E.rooted
  exact Realized.unfrozen_of_type top

/-- The place taken is in no reference variable. -/
theorem not_ref {x : String} (ref : d.b.isRef x = true) : T.root ≠ .binding d.f.act x := by
  intro eq
  obtain ⟨t, top⟩ := E.rooted
  rw [eq] at top
  have decl := CutRow.own_of_type (d := d) top
  simp [Body.isRef, decl] at ref

theorem refs (x : String) (ref : d.b.isRef x = true) :
    d.store.root? (.binding d.f.act x) = I.s₁.root? (.binding d.f.act x) := by
  refine (E.rest _ fun y mem eq => ?_).trans (Eq.trans ?_ (E.same _))
  · rw [(Root.binding.inj eq).2, E.plain y mem] at ref
    cases ref
  · obtain ⟨w, eq, _⟩ := HandleCount.put_root_value E.put
    rw [eq]
    exact Store.root?_setRoot_other _ w fun h => E.not_ref ref h.symm

/-- What is not under the place taken is as the boundary left it. -/
theorem carries : Carries d I.s₁ d.store gone [T] where
  refs := E.refs
  sound q off good := by
    have good₂ : Sound d.R.tc E.before (d.R.rootTy d.st.frames E.before) [] q := by
      refine Sound.congr ?_ (E.same _) (by rw [E.types₁]) good
      cases q.root <;> simp only [Store.rootExists, E.acts₁]
    have after := good₂.after E.put E.typed E.occupied
    refine Sound.congr ?_ (E.rest _ off) (by rw [E.types₃, E.types₂]) after
    cases q.root <;> simp only [Store.rootExists, E.acts₂]
  place q v off beside at_ := by
    have no := beside T (List.mem_singleton_self _)
    have safe : T.covers q = true → q.path.length ≤ T.path.length := fun h => by rw [no] at h; cases h
    have at₂ : RowFormedStep.PlaceAt d.R.tc E.before (d.R.rootTy d.st.frames E.before) v q :=
      placeAt_congr (E.same _) (by rw [E.types₁]) at_
    have at₃ : RowFormedStep.PlaceAt d.R.tc E.after (d.R.rootTy d.st.frames E.before) v q := by
      rcases at₂ with ty | ⟨eq, word⟩
      · exact .inl ((RowEdit.addressTy_put E.put safe).trans ty)
      · exact .inr ⟨eq, (RowEdit.wordPos_put E.put safe).trans word⟩
    exact placeAt_congr (E.rest _ off) (by rw [E.types₃, E.types₂]) at₃

/-- What a place selects now outside every frozen value it selected at the
boundary, where the root it is under is none of the bindings changed since. -/
theorem reaches_under {p : RPlace Ty} (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x) {x : Sel}
    {rt : Root → Option Ty} (agree : ∀ r, r.isFrozen = false → rt r = d.R.rootTy d.st.frames d.store r)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store rt d.f.act (boundSoFar d.f.act d.events) p =
      some x) {R : Root} (at_ : ∀ S, RowTail.under S x → S = R) (nf : R.isFrozen = false) (off : Off d gone R) :
    Reaches I p x := by
  have plain := RowTail.fresh_noDeref fresh
  unfold RowEdit.fresh at fresh
  rw [RowTail.resolve_split] at fresh
  cases start : RowTail.startSel d.context (formationStore d.m.store d.store d.f.act p.root) d.f.act
      (boundSoFar d.f.act d.events) p with
  | none =>
    rw [start, FormedFit.fold_none] at fresh
    cases fresh
  | some z =>
    rw [start] at fresh
    have from_ := begins I root valid E.refs start
    have here := sibs_under from_.sibs
    have formed := RowEdit.fresh_fold _ _ fresh
    have stays : .content ∉ (writtenSteps d.context p).2 := fun mem => by
      rcases RowTail.fold_inside _ _ _ here plain formed with ⟨no, _⟩ | ⟨_, o, under⟩
      · exact no mem
      · rw [← at_ _ under] at nf
        cases nf
    have whole := RowTail.fold_under _ _ _ here plain stays formed
    rw [at_ _ whole] at here
    have back := walk_congr (u := E.after) (rt' := d.R.rootTy d.st.frames E.before) (E.rest _ off).symm
      (by rw [agree R nf, E.types₃, E.types₂]) (CallReplay.Walk.of_fresh fresh) stays here
    obtain ⟨w, get⟩ := E.occupied
    have walk := (back.before (law d) ⟨E.put, .inr ⟨w, _, get, E.typed⟩⟩).steps
    refine ⟨plain, z, from_, ?_⟩
    unfold stepsFrom at walk ⊢
    exact RowTail.fold_congr _ _ _ plain walk (fun _ _ _ _ => E.same _) (E.same _)

/-- The same from a place it selects. -/
theorem reaches {p : RPlace Ty} (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x) {x : Sel}
    {rt : Root → Option Ty} (agree : ∀ r, r.isFrozen = false → rt r = d.R.rootTy d.st.frames d.store r)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store rt d.f.act (boundSoFar d.f.act d.events) p =
      some x) {W : Place} (hW : W ∈ x.places)
    (nf : W.root.isFrozen = false) (off : Off d gone W.root) :
    Reaches I p x :=
  E.reaches_under root valid agree fresh (fun _ h => (RowTail.under_places h hW).symm) nf off

/-- A place in the root of the one taken is in no binding emptied since. -/
theorem off {l : Loc Ty} (placed : Placed d.context gone l) {write : Bool}
    (under : underRow d.R.tc (d.R.pr d.fn d.j) d.b.row write l = true) {W : Place}
    (conc : concretizesB d.R.tc (d.R.val d.m d.f) (formationStore d.m.store d.store d.f.act l.known.root) d.f.act l
      W = true) (same : W.root = T.root) : Off d gone W.root := by
  intro y mem root
  refine placed.1 y (matched_root (d := d.cut I.path₁) (u := d.store) under conc root) ?_ mem
  obtain ⟨t, top⟩ := E.rooted
  rw [← same, root] at top
  have decl : d.context.body.decl? y = some (t, .own) := CutRow.own_of_type (d := d) top
  simp [Body.isOwn, decl]

section Beside
variable {p : RPlace Ty} {y : Sel} (target : Reaches I p y) (hT : T ∈ y.places)
  (validp : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x)
include target hT validp

/-- Where the place taken and a place `W` selected now are in one root,
locations of the state before the event select both. -/
theorem both_selected {q : RPlace Ty} (root : (∃ x, q.root = .binding x) ∨ ∃ x, q.root = .constant x)
    (valid : ∀ x, holderOf d.context q = some x → FirstEvent.Valid (d.after pre).holders x) {x : Sel}
    {rt : Root → Option Ty} (agree : ∀ r, r.isFrozen = false → rt r = d.R.rootTy d.st.frames d.store r)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store rt d.f.act (boundSoFar d.f.act d.events) q =
      some x) {W : Place} (hW : W ∈ x.places)
    (off : Off d gone W.root) (same : W.root = T.root) :
    ∃ G, ∃ l ∈ resolve (d.after pre) p, ∃ r ∈ resolve (d.after pre) q,
      RowComparison.Selected d.R.tc (d.R.val d.m d.f) I.S.store d.f.act G l y ∧
        RowComparison.Selected d.R.tc (d.R.val d.m d.f) I.S.store d.f.act G r x := by
  obtain ⟨G, entry⟩ : ∃ G, targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act
    G d.input = true := I.S.row.shares
  obtain ⟨t, top⟩ := E.rooted
  have hx := target.chosen entry validp hT (Option.isSome_iff_exists.mpr ⟨t, top⟩)
  have nf : W.root.isFrozen = false := by rw [same]; exact E.unfrozen
  have hy := (E.reaches root valid agree fresh hW nf off).chosen entry valid hW
    (Option.isSome_iff_exists.mpr ⟨t, by rw [same]; exact top⟩)
  obtain ⟨⟨l, hl, sx⟩, _⟩ := hx
  obtain ⟨⟨r, hr, sy⟩, _⟩ := hy
  exact ⟨G, l, hl, r, hr, sx, sy⟩

/-- The place taken is not at or above a place that the judgment says it is no
prefix of. -/
theorem prefix_beside {q : RPlace Ty} (root : (∃ x, q.root = .binding x) ∨ ∃ x, q.root = .constant x)
    (valid : ∀ x, holderOf d.context q = some x → FirstEvent.Valid (d.after pre).holders x)
    (apart : ∀ l ∈ resolve (d.after pre) p, ∀ r ∈ resolve (d.after pre) q,
      mayPrefixOrSelf d.R.tc d.context.proves l r = false) {x : Sel}
    {rt : Root → Option Ty} (agree : ∀ r, r.isFrozen = false → rt r = d.R.rootTy d.st.frames d.store r)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store rt d.f.act (boundSoFar d.f.act d.events) q =
      some x) {W : Place} (hW : W ∈ x.places)
    (off : T.covers W = true → Off d gone W.root) : T.covers W = false := by
  refine Bool.eq_false_iff.mpr fun cover => ?_
  obtain ⟨G, l, hl, r, hr, sx, sy⟩ := E.both_selected target hT validp root valid agree fresh hW (off cover)
    (ov_covers_iff.mp cover).1
  have no := (chosen_compared I sx sy).2.1 (apart l hl r hr)
  rw [ov_unfrozen E.unfrozen (no.1 T hT W hW)] at cover
  cases cover

/-- The place taken does not overlap a place judged apart from it. -/
theorem place_beside {q : RPlace Ty} (root : (∃ x, q.root = .binding x) ∨ ∃ x, q.root = .constant x)
    (valid : ∀ x, holderOf d.context q = some x → FirstEvent.Valid (d.after pre).holders x)
    (apart : ∀ l ∈ resolve (d.after pre) p, ∀ r ∈ resolve (d.after pre) q,
      overlapsLoc d.R.tc d.context.proves l r = false) {x : Sel}
    {rt : Root → Option Ty} (agree : ∀ r, r.isFrozen = false → rt r = d.R.rootTy d.st.frames d.store r)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store rt d.f.act (boundSoFar d.f.act d.events) q =
      some x) {W : Place} (hW : W ∈ x.places)
    (off : W.root = T.root → Off d gone W.root) : T.overlaps W = false := by
  by_cases same : W.root = T.root
  · obtain ⟨G, l, hl, r, hr, sx, sy⟩ := E.both_selected target hT validp root valid agree fresh hW (off same) same
    exact ov_unfrozen E.unfrozen ((chosen_beside I sx sy (apart l hl r hr)).1 T hT W hW)
  · exact ov_overlaps_of_root fun eq => same eq.symm

/-- The place taken does not overlap a descriptor word read on the way to a
place judged apart from it. -/
theorem word_beside {b : RPlace Ty} (root : (∃ x, b.root = .binding x) ∨ ∃ x, b.root = .constant x)
    (valid : ∀ x, holderOf d.context b = some x → FirstEvent.Valid (d.after pre).holders x) {a : StepR Ty}
    {extra : List (StepR Ty)} (slot : a.isSlot = true)
    (apart : ∀ l ∈ resolve (d.after pre) p, ∀ r ∈ resolve (d.after pre) (b.extend (a :: extra)),
      overlapsLoc d.R.tc d.context.proves l r = false) {ls : List (Loc Ty)} {w : Nat}
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc (wordRead ls b w) = true) (off : acc.place.root = T.root → Off d gone acc.place.root) :
    T.overlaps acc.place = false := by
  by_cases same : acc.place.root = T.root
  rotate_left
  · exact ov_overlaps_of_root fun eq => same eq.symm
  have off := off same
  have now : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) T = some E.type := by
    have offT : Off d gone T.root := by
      rw [← same]
      exact off
    rw [← E.typed, ← RowEdit.addressTy_put (q := T) E.put fun _ => Nat.le_refl _]
    exact RowTail.addressTy_congr (E.rest _ offT) (by rw [E.types₃, E.types₂])
  simp only [accessHeld, wordRead] at held
  split at held
  case h_2 => cases held
  rename_i sel fresh
  have mem := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).1
  rcases word_base fresh mem with ⟨q, base, at_, parent⟩ | ⟨len, _⟩
  · rw [at_] at same off ⊢
    have rootT : q.root = T.root := same
    have above : T.covers (q.below [w]) = false := by
      refine Bool.eq_false_iff.mpr fun cover => ?_
      obtain ⟨G, entry⟩ : ∃ G, targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b
        d.f.act G d.input = true := I.S.row.shares
      obtain ⟨t, top⟩ := E.rooted
      have hx := target.chosen entry validp hT (Option.isSome_iff_exists.mpr ⟨t, top⟩)
      have reach := E.reaches root valid base (List.mem_singleton_self q) off
      have hy := reach.chosen entry valid (List.mem_singleton_self q)
        (Option.isSome_iff_exists.mpr ⟨t, by rw [rootT]; exact top⟩)
      rcases cover_one cover with above | eq
      · rw [chosen_misses I hx hy target.1 reach.1 slot apart hT] at above
        cases above
      · have none_ : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) (q.below [w]) = none :=
          RowEdit.measure_untyped parent
        rw [← eq, now] at none_
        cases none_
    have below : (q.below [w]).covers T = false := by
      obtain ⟨t, ty, path | ⟨storage, part⟩⟩ := measure_word parent
      · exact RowEditAccess.path_apart path ty now
      · exact RowEditAccess.word_apart storage (by rw [RowEdit.bounds_index part]; decide) now
    simp only [Place.overlaps, above, below, Bool.or_self]
  · obtain ⟨z, n, t, eq, storage, _, value⟩ := lengthPlace_iff.mp len
    have above : T.covers acc.place = false :=
      -- the length is still there, so it was not taken
      CallReplay.uncovered E.put ((RowTail.get_congr (E.rest _ off)).symm.trans value)
    have below : acc.place.covers T = false := by
      refine Bool.eq_false_iff.mpr fun cover => ?_
      have part : (z.below [Layout.lengths]).covers acc.place = true := by
        rw [eq]
        exact ov_covers_iff.mpr ⟨rfl, [n], by simp [Place.below]⟩
      have no := RowEditAccess.word_apart storage (i := Layout.lengths) (by decide) now
      rw [ov_covers_trans part cover] at no
      cases no
    simp only [Place.overlaps, above, below, Bool.or_self]

end Beside

/-- The place taken does not overlap a byte that it is not at or above: a
value with a part taken out of it is no byte. -/
theorem byte_beside {W : Place} (byte : ∀ v, d.store.get? W = some (.owned v) →
      (Prelude.KeySet.byte (some v)).isSome = true) (off : W.root = T.root → Off d gone W.root)
    (above : T.covers W = false) : T.overlaps W = false := by
  have below : W.covers T = false := by
    refine Bool.eq_false_iff.mpr fun cover => ?_
    obtain ⟨root, l, path⟩ := ov_covers_iff.mp cover
    have ne : l ≠ [] := by
      rintro rfl
      rw [List.append_nil] at path
      have cover : T.covers W = true := ov_covers_iff.mpr ⟨root.symm, by rw [path]; exact List.prefix_refl _⟩
      rw [cover] at above
      cases above
    obtain ⟨w, get⟩ := E.occupied
    obtain ⟨v, top, _⟩ := rel_get?_owned (r := T.root) (path := T.path) get
    obtain ⟨i, rest, eq⟩ := List.exists_cons_of_ne_nil (show T.path ≠ [] by
      rw [← path]
      exact fun h => ne (List.append_eq_nil_iff.mp h).2)
    have put := E.put
    simp only [Store.put, eq, top] at put
    obtain ⟨v', edit, after⟩ := Option.map_eq_some_iff.mp put
    rw [← eq, ← path] at edit
    obtain ⟨x, x', _, at_, inner⟩ := RowEdit.setAt_inside ne edit
    have here : E.after.get? W = some (.owned x') := rel_get?_of_root (r := W.root) (path := W.path) (by
      rw [← after, ← root]
      simp only [Store.root?_setRoot_self]) at_
    have yes := byte x' ((RowTail.get_congr (E.rest _ (off root.symm))).trans here)
    obtain ⟨j, tail, rfl⟩ := List.exists_cons_of_ne_nil ne
    rcases StateProof.setAt_tag inner with ⟨t, _, tag⟩ | ⟨_, n, _, rfl⟩
    · cases x' <;> first | (cases tag; done) | (cases yes; done)
    · cases yes
  simp only [Place.overlaps, above, below, Bool.or_self]

end Emptied

/-- A row cut after an event consumed a place itself, before which it only
read, and the access that consumed it. -/
theorem emptied_at (I : Inside d pre post e) {A B : List (SAccess Ty)} {locs : List (Loc Ty)} {mark : Bool} {p : RPlace Ty}
    {key : Option KeyRead} (eq : accs d pre e = A ++ ⟨.consume, locs, mark, some p, key⟩ :: B)
    (reads : ∀ s ∈ A, s.kind = .read) (lt : (nodeAccesses d.widths d.context d.input pre).length + A.length < d.made)
    {gone : List String} (plain : ∀ y ∈ gone, d.b.isRef y = false)
    (since : ∀ i s, (nodeAccesses d.widths d.context d.input pre).length + A.length < i → i < d.made →
      (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some s → s.kind ≠ .read → ∃ y ∈ gone, Strikes s y)
    (occupied : ∀ {row : Row P} {s : Store} {acc : List RowEvent}
      (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) (a : Access),
      (d.cut path).made = (nodeAccesses d.widths d.context d.input pre).length + A.length → a.kind = .consume →
      accessMatches d.R.tc (d.R.val d.m d.f) d.m.store s d.f.act [a.place] a ⟨.consume, locs, mark, some p, key⟩ = true →
      accessHeld d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act acc a
        ⟨.consume, locs, mark, some p, key⟩ = true → ∃ w, s.get? a.place = some (.owned w)) :
    ∃ (row : Row P) (s : Store) (acc : List RowEvent)
      (_ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) (a : Access),
      (RowEvent.accesses d.events)[(nodeAccesses d.widths d.context d.input pre).length + A.length]? = some a ∧
      (∀ R, s.root? R = I.s₁.root? R) ∧
      accessMatches d.R.tc (d.R.val d.m d.f) d.m.store s d.f.act [a.place] a ⟨.consume, locs, mark, some p, key⟩ = true ∧
      accessHeld d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act acc a
        ⟨.consume, locs, mark, some p, key⟩ = true ∧ Nonempty (Emptied I gone a.place) := by
  obtain ⟨row₂, s₂, acc₂, a, added, next, t, _, path₂, move, size, made⟩ := CutRow.cut_at d.path lt
  have made := (CutRow.access_made move made).1
  obtain ⟨_, sb, index, matched, held, kind, _⟩ := CutRow.access_at d path₂ move
  have here : (accs d pre e)[A.length]? = some ⟨.consume, locs, mark, some p, key⟩ := by
    rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  rw [size] at made
  rw [size, node_at I.split (List.getElem?_eq_some_iff.mp here).1, here] at index
  obtain rfl := Option.some.inj index
  have kind : a.kind = .consume := kind
  have same : ∀ R, s₂.root? R = I.s₁.root? R := reads_roots (I.recut path₂) eq size reads
  have nf : a.place.root.isFrozen = false :=
    (I.recut path₂).unfrozen matched (by simp) (I.under (by rw [eq]; simp))
  obtain ⟨U, _, typed⟩ := consume_address (d := d.cut path₂) nf kind held
  have after := AttemptsRealized.count_step acc₂ move
  rw [size] at after
  refine ⟨_, s₂, acc₂, path₂, a, made, same, matched, held, ⟨{
    before := s₂
    after := t
    type := U
    same
    acts₁ := (d.cut path₂).acts.trans (d.cut I.path₁).acts.symm
    acts₂ := (d.cut (.step path₂ move)).acts.trans d.acts.symm
    put := (RowShape.advance_consume move kind).1
    typed
    occupied := occupied path₂ a size kind matched held
    rest := ?_
    plain }⟩⟩
  exact roots_since (N := d.made) (.step path₂ move) (fun i s low high at_ nonread =>
    since i s (by omega) high at_ nonread) d.path (by rw [after]; exact lt) (Nat.le_refl _)

end EventCut
end Kernel
