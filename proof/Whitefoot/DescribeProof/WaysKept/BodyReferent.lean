module

public import Whitefoot.DescribeProof.WaysKept.BodyTarget
public import Whitefoot.DescribeProof.WaysKept.ReturnedParts
public import Whitefoot.DescribeProof.WaysKept.WordReturned

/-!
# What a caller's reference refers to after a call [REF-2, TYPE-12]

A call to a function with a body writes below the places its written arguments name,
each of which holds a value of its parameter's type at the return (`ArgumentPlace`).
Where such a place is at or above one the caller's reference holds, what the
reference refers to is a part of that value (`ArgumentPlace.below`). Otherwise the
call changed only parts below it, each of its type (`returned_parts`). So it keeps
its type (`body_referent`).
-/

@[expose] public section


namespace Kernel.WaysKept

open DescribeProof DescribeProof.Formed DescribeProof.HeldReferences StateProof.Extend
open DescribeProof.ReferencesSelect (tagsAt_owned)

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- What a written argument's place holds after the call is of the place's type. -/
theorem ArgumentPlace.after_typed (h : DescribePremises w permits src env start received)
    {rt : Root → Option R.BodyTy} {placeTy : (R.setting src).Ty → Option R.BodyTy} {store last s t : Store}
    {passed : List (String × Held)} {A : Place → (R.setting src).Ty → Prop} {y : Place} {tp : (R.setting src).Ty}
    {U : R.BodyTy} {a b : Owned} (at_ : ArgumentPlace R src rt placeTy store last s t passed A y tp U a b) :
    (R.setting src).typed b tp = true :=
  (h.typed tp U at_.own b).trans at_.fits'

/-- **What a caller's reference refers to below a written argument keeps its type.**
Steps of types lead to it, or it is a descriptor word, which is one in the value the
call left as in the one before (`unled_word`). No write is to a constant (`off`). -/
theorem ArgumentPlace.below (h : DescribePremises w permits src env start received)
    (law : LawfulCells (R.cells src)) {rt : Root → Option R.BodyTy} {placeTy : (R.setting src).Ty → Option R.BodyTy}
    (places : PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf)
    {store last s t : Store} {passed : List (String × Held)} {A : Place → (R.setting src).Ty → Prop} {y : Place}
    {tp : (R.setting src).Ty} {U : R.BodyTy} {a b : Owned}
    (at_ : ArgumentPlace R src rt placeTy store last s t passed A y tp U a b) (aligned : Aligned (R.setting src) s A)
    (off : OffConstants A)
    {held : Held} (heads : HeadsKept s t held) {z : Place} {el : (R.setting src).Ty} (mem : z ∈ heldPlaces held)
    (placed : DescribeProof.HeldReferences.Placed (R.setting src) s A (z, el)) (over : y.covers z = true) {c d : Owned}
    (left : ownedAt s z = some c) (old : (R.setting src).typed c el = true) (right : ownedAt t z = some d) :
    (R.setting src).typed d el = true := by
  have atY : Reached (R.setting src) s A y tp := ⟨y, tp, at_.inA, ledFrom_self _ _ _⟩
  rcases placed with member | word
  · exact below_argument h.laws heads mem (ov_covers_refl z)
      (aligned_reached h.laws aligned y tp z el atY ⟨z, el, member, ledFrom_self _ _ _⟩ over) at_.after
      (at_.after_typed h) right
  have type : WordType (R.setting src) el := word.type.resolve_left fun constant => by
    have constant : z.root.isConstant = true := constant
    rw [(ov_covers_iff.mp over).1, off y tp at_.inA] at constant
    cases constant
  have int : c.isInt 64 false = true := (type.typed c).symm.trans old
  suffices fits : d.isInt 64 false = true from (type.typed d).trans fits
  obtain ⟨down, isBelow⟩ : ∃ down, z = y.below down := StateProof.covers_split over
  subst isBelow
  have foundC : a.at? down = some c := by
    rw [owned_below, at_.before, Option.bind_some] at left
    exact left
  have foundD : b.at? down = some d := by
    rw [owned_below, at_.after, Option.bind_some] at right
    exact right
  rcases at_.typed with eq | isWord | ⟨known, _⟩
  · subst eq
    obtain rfl := Option.some.inj (foundC.symm.trans foundD)
    exact int
  · cases down with
    | nil =>
      obtain rfl : b = d := Option.some.inj ((StateProof.Writes.at_nil b).symm.trans foundD)
      have fit := at_.fits'
      rw [isWord] at fit
      exact word_int law fit
    | cons i rest =>
      have fit := at_.fits
      rw [isWord] at fit
      rw [word_whole law fit] at foundC
      cases foundC
  have led : ∀ {x : Path} {u : (R.setting src).Ty}, TypeLeads (R.setting src) (tagsIn a) tp x u →
      Reached (R.setting src) s A (y.below x) u := by
    intro x u way
    refine ⟨y, tp, at_.inA, x, rfl, ?_⟩
    rw [tagsAt_owned at_.before]
    exact way
  refine unled_word places.steps places.within law down.length down (Nat.le_refl _) known at_.fits at_.fits'
    ?_ foundC int foundD ?_ ?_
  · intro x rest eq ne
    have above : (y.below x).covers (y.below down) = true :=
      ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj y.path).mpr ⟨rest, eq.symm⟩⟩
    have keep := heads.tags _ mem (y.below x) above fun same => ne (by
      have paths : x = down := List.append_cancel_left (congrArg Place.path same)
      rw [← paths] at eq
      exact List.append_cancel_left (eq.symm.trans (List.append_nil x).symm))
    rw [← tagsAt_owned at_.before, ← tagsAt_owned at_.after]
    exact keep
  · intro u way
    have no := word.beside _ u (led way)
    exact Bool.false_ne_true (no.symm.trans (ov_covers_refl _))
  · intro x n eq past u way
    have no := word.table (y.below x) n (by
      show y.below down = _
      rw [eq]
      simp [Place.below]) past _ u (led way)
    exact Bool.false_ne_true (no.symm.trans (ov_covers_refl _))

/-- **A call to a function with a body leaves what a caller's surviving reference
refers to typed.** Each place a written argument names is in the aligned set
(`written`). -/
theorem body_referent (h : DescribePremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier k rs atEnd)
    {q : SPt} {a1 a2 : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (leaves : R.CallLeaves src atEnd atEnd (SPt.of g.point) q a1 args a2)
    (actual : R.BodyArguments src (SPt.of g.point) q a1 args store passed dests)
    (kept : R.BodyStore src prior s earlier g (.call entry passed dests resume) store atEnd a2)
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st)
    (taken : ActsTaken (R.setting src) st before (R.reading src made earlier s g) a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 { a2 with history := view } params result)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    (heads : HeadsKept a1.store a2.store held) {tg : RefTarget} {ty : (R.setting src).Ty}
    {A : Place → (R.setting src).Ty → Prop} (aligned : Aligned (R.setting src) a1.store A)
    (off : OffConstants A)
    (written : ∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, WritesPlace (R.setting src) (st.applyAll before) info v a1.store arg t d →
      ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → A p tp)
    (settled : DescribeProof.HeldReferences.Settled (R.setting src) (st.applyAll before) v a1.store A tg held ty)
    (there : ReferentThere (R.setting src) a1.store ty held) :
    ReferentThere (R.setting src) a2.store ty held := by
  obtain ⟨placeTy, places⟩ := h.places
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  have law : LawfulCells (R.cells src) := CountRows.cells_lawful ((h.runsAt free reach).owned).1
  have present := body_present h know free ex row ends leaves actual into state taken admits covers
    returned mem place holds valid1 valid2
  refine referent_moves ?_ there
  intro z el hz c left typed
  have held' := places_held hz
  obtain ⟨d, right⟩ := Option.isSome_iff_exists.mp (present z held' (Option.isSome_iff_exists.mpr ⟨c, left⟩))
  refine ⟨d, right, ?_⟩
  have old : (R.setting src).typed c el = true := (Bool.and_eq_true_iff.mp typed).2
  suffices fits : (R.setting src).typed d el = true from
    Bool.and_eq_true_iff.mpr ⟨StateProof.inTypeRange_of_typed h.laws fits, fits⟩
  have argument := fun (x : String × Place)
      (hx : x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store) =>
    argument_place h know free ex row ends actual kept into state admits covers places hx
      fun arg t rty refers writes p tp listed _ => written arg t rty refers _ writes p tp listed
  have placed := settled.places (z, el) hz
  by_cases up : ∃ y tp U a b, ArgumentPlace R src ((w.realized src env start received).run.rootTy strand.frames store)
      placeTy store atEnd.store a1.store a2.store passed A y tp U a b ∧ y.covers z = true
  · obtain ⟨y, tp, U, a, b, at_, over⟩ := up
    exact at_.below h law places aligned off heads held' placed over left old right
  refine returned_parts h.laws returned left right old
    (Y := fun y => ∃ tp U a b, ArgumentPlace R src ((w.realized src env start received).run.rootTy strand.frames store)
      placeTy store atEnd.store a1.store a2.store passed A y tp U a b)
    (fun x hx => ?_) (fun y at_ => ?_) ?_
  · obtain ⟨y, tp, U, a, b, over, at_⟩ := argument x hx
    exact ⟨y, ⟨tp, U, a, b, at_⟩, over⟩
  · obtain ⟨tp, U, a, b, at_⟩ := at_
    exact Bool.eq_false_iff.mpr fun over => up ⟨y, tp, U, a, b, at_, over⟩
  rintro r ⟨tp, U, a, b, at_⟩
  have over := ov_covers_below z r
  have reached : Reached (R.setting src) a1.store A (z.below r) tp := ⟨_, tp, at_.inA, ledFrom_self _ _ _⟩
  have way : LedFrom (R.setting src) a1.store z el (z.below r) tp := by
    rcases placed with member | word
    · exact aligned_leads h.laws aligned member reached over
    · exact absurd over (Bool.eq_false_iff.mp (word.beside _ tp reached))
  obtain ⟨r', eq, steps⟩ := way
  obtain rfl : r = r' := List.append_cancel_left (congrArg Place.path eq)
  rw [tagsAt_owned left] at steps
  have at1 := at_.before
  have at2 := at_.after
  rw [owned_below, left, Option.bind_some] at at1
  rw [owned_below, right, Option.bind_some] at at2
  exact ⟨by rw [at1]; rfl, tp, b, steps, at2, at_.after_typed h⟩

end Kernel.WaysKept
