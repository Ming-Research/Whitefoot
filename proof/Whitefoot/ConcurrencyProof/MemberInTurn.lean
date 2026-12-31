module

public import Whitefoot.ConcurrencyProof.MemberFresh

/-!
# The accesses and object uses of two steps in turn (#1958)

Of two steps in turn (`MemberStands.InTurn`) that access no word both, no two
accesses overlap with a write (`InTurn.accesses`), and each two uses of one
object only count its handles (`InTurn.objects`). Neither step ended an
object's last handle where the other used the object before or after it: for
the earlier step that is `InTurn.firstLast`.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

@[expose] public section


namespace Kernel
namespace MemberStands

open Lineage HeldLive StrandTrace StrandOrder MemberBeside MemberObjects MemberCleanup MemberWords MemberFresh

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n m₁ m₂ : Machine P}
  {src src' : StepSource} {s : StrandId} {o : ObjId} {x y : Strand P}

/-- No word is accessed by both the step from `m` to `m₁` and the one from `n`
to `m₂`. -/
def WordsApart (m m₁ n m₂ : Machine P) : Prop :=
  ∀ e ∈ stepEvents m m₁, ∀ e' ∈ stepEvents n m₂, ∀ (a a' : Access) (w : ObjId), e.kind = .access a →
    e'.kind = .access a' → a.place.root = .word w → a'.place.root = .word w → False

theorem Quiet.none (h : Quiet m s) (look : m.strand? s = some x) (holds : HeldLive.Holds x o) : False := by
  obtain ⟨empty, no⟩ := h x look
  rcases holds with held | begun
  · rw [empty] at held
    cases held
  · cases mode : x.mode with
    | atomic i h seen next => exact no i h seen next mode
    | _ => simp [mode, Mode.begun] at begun

/-- An event that uses an object as `ObjectUse.counts` has it only counts
handles. -/
theorem counts_only {k : EvKind} (h : k = .share o ∨ k = .atomicBegin o ∨ k = .handleEnd o ∨ k = .close o) :
    k.countsHandles = true ∧ k.boundsLife = false := by
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem statement_only {k : EvKind} (h : (∃ point, k = .atomicEffect o point) ∨ k = .atomicEnd o) : k.boundsLife = false := by
  rcases h with ⟨_, rfl⟩ | rfl <;> rfl

/-- A shared object whose last handle a step ended has none after it. -/
theorem last_zero (mem : o ∈ lastSharedEnds m m₁) : OtherStep.Zero m₁ o := by
  obtain ⟨d, _, last⟩ := List.mem_filterMap.mp mem
  split at last
  · split at last
    · rename_i i _ zero
      cases last
      cases found : m₁.obj? o with
      | none => simp [found] at zero
      | some ob =>
        simp only [found, Option.any_some, Bool.and_eq_true, beq_iff_eq] at zero
        exact ⟨ob, found, zero.2⟩
    · cases last
  · cases last

namespace InTurn

variable {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {R : CellDomain}
  (T : InTurn c env m m₁ n m₂ src src')
include T

/-- An atomic statement of the second strand was there before the first
step. -/
theorem holdsBefore (look : n.strand? src'.concerns = some y) (holds : HeldLive.Holds y o) :
    ∃ y', m.strand? src'.concerns = some y' ∧ HeldLive.Holds y' o := by
  obtain ⟨_, y', look', after, _, _⟩ := T.record look
  refine ⟨y', look', ?_⟩
  unfold HeldLive.Holds at holds ⊢
  rw [← after.holding, ← after.mode]
  exact holds

variable (U : Uses c env J V den R m m₂ src.concerns src'.concerns) (W : WordsApart m m₁ n m₂)
include U W

/-- No two accesses of the two steps overlap with a write or a consumption. -/
theorem accesses {e e' : Event} (he : e ∈ stepEvents m m₁) (he' : e' ∈ stepEvents n m₂) {a a' : Access}
    (kind : e.kind = .access a) (kind' : e'.kind = .access a') (over : a.overlaps a' = true) :
    a.writes = false ∧ a'.writes = false := by
  have same : a'.place.root = a.place.root := by
    simp only [Access.overlaps, Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at over
    rcases over with h | h
    · exact h.1
    · exact h.1.symm
  cases r : a.place.root with
  | binding act name =>
    exact bindingsInTurn U.facts T.start T.first T.live T.path T.second T.live' T.ne T.sides.apart he he' kind
      kind' (by rw [r]; trivial) over
  | constant name =>
    exact bindingsInTurn U.facts T.start T.first T.live T.path T.second T.live' T.ne T.sides.apart he he' kind
      kind' (by rw [r]; trivial) over
  | state i => exact T.states U.atomic U.facts U.receives U.quiet he he' kind kind' r (same.trans r) over
  | frozen i => exact T.frozen U he he' kind kind' r (same.trans r)
  | word i => exact (W e he e' he' a a' i kind kind' r (same.trans r)).elim

/-- An object that the second step ends a handle of existed before the
first. -/
theorem endOld (there : n.obj? o ≠ none) {j : Nat} {e : Event} (low : n.trace.size ≤ j)
    (hj : m₂.trace[j]? = some e) (ends : e.kind = .handleEnd o ∨ e.kind = .close o) : m.obj? o ≠ none := by
  intro absent
  rcases ((U.moves C P c env.unordered n m₂ src' T.reachN T.second (T.good n T.reachN).counted
    (T.good m₂ T.reach₂).counted o).2.2.2.2 there j e low hj ends).2 with
    held | ⟨p, l, d, a, held, low', _, hd, dk, _, cov⟩
  · simp only [Machine.heldAt] at held
    cases look : n.strand? src'.concerns with
    | none => simp [look] at held
    | some y =>
      obtain ⟨y', look', holds⟩ := T.holdsBefore look (o := o) (by simpa [look, HeldLive.Holds] using held)
      exact counted_there ((T.good m T.start).holds look' holds) absent
  · exact T.noNew U absent held (mem_events low' hd) dk (fun w covers => JoinProtection.overlapsOfCommon covers cov)
      fun d' hd' b kb _ over => (T.accesses U W hd' (mem_events low' hd) kb dk over).1

/-- An object the second step uses existed before the first, or the second
creates it. -/
theorem useOld {e : Event} (he : e ∈ stepEvents n m₂) {b : Bool} (use : e.kind.objectUse = some (o, b))
    (there : n.obj? o ≠ none) : m.obj? o ≠ none := by
  obtain ⟨j, low, hj⟩ := HandleOrder.step_index he
  have uses : e.kind.usesObject o = true := by
    unfold EvKind.usesObject
    split
    · rename_i eq
      rw [eq] at use
      cases use
    · simp [use]
  obtain ⟨s, x, before, source, look, here, seen, _, _⟩ := HandleOrder.origin T.reachN T.second low hj uses
  have own : src'.concerns = s := by rw [source]; rfl
  have look' : n.strand? src'.concerns = some x := by rw [own]; exact look
  have mem := List.mem_of_find?_eq_some look
  have id : x.id = s := StepWalk.found_id look
  have taken : StepTaken c env.unordered m₂ n x.id := by
    have second := T.second
    rw [source] at second
    rw [id]
    exact ⟨T.reachN, m₂, second, .refl _⟩
  have reads {prior : List Access} (all : ∀ b ∈ prior, .access b ∈ before) : Reads n m₂ (ReadIn prior) := by
    intro p h
    obtain ⟨l, d, low', _, hd, dk⟩ := seen _ (all _ h)
    exact ⟨d, mem_events low' hd, dk⟩
  have statement (holds : HeldLive.Holds x o) : m.obj? o ≠ none := by
    obtain ⟨y', look'', holds'⟩ := T.holdsBefore look' holds
    exact counted_there ((T.good m T.start).holds look'' holds')
  have from' := here.src
  generalize kind : e.kind = ks at from' use uses
  have named {i : ObjId} {d : Bool} (h : ks.objectUse = some (i, d)) : i = o := by
    rw [h] at use
    cases use
    rfl
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | row | made | word | test | release | emptied => cases use
  | share ran _ all =>
    have eq := named rfl
    have rows := U.facts.faithful.stayLocal.1 n x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row
    have sel := (U.facts.faithful.layered.1 n x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row).2
    rw [id, ← own] at sel
    rw [← eq]
    exact T.selects_old U sel (reads all) (HandleOrder.links_of rows.2.2.1)
  | begin ran selected all =>
    have eq := named rfl
    have rows := U.facts.faithful.stayLocal.1 n x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row
    have sel := ((U.facts.faithful.layered.1 n x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row).2 _
      selected).1
    rw [id, ← own] at sel
    rw [← eq]
    exact T.selects_old U sel (reads all) (HandleOrder.links_of rows.2.2.1)
  | create fresh =>
    have eq := named rfl
    rw [eq] at fresh
    exact absurd fresh there
  | effect mode selected =>
    have eq := named rfl
    exact statement (.inr (by rw [mode, ← eq]; exact List.contains_iff_mem.mpr selected))
  | complete held =>
    have eq := named rfl
    rw [eq] at held
    exact statement (.inl held)
  | close i =>
    have eq := named rfl
    exact T.endOld U W there low hj (.inr (by rw [kind, eq]))
  | handleEnd i =>
    have eq := named rfl
    exact T.endOld U W there low hj (.inl (by rw [kind, eq]))
  | life owes found live =>
    have eq := named rfl
    rw [eq] at owes found
    exact zero_there (T.owing_zero ⟨s, x, source, look, .life owes found live⟩)

omit W in
/-- What the first step's use of an object says of it at `m`, and the second
step's at `n`. -/
theorem useFirst {e : Event} (he : e ∈ stepEvents m m₁) {b : Bool} (use : e.kind.objectUse = some (o, b)) :
    ObjectUse m m₁ src o e.kind :=
  objectUse U.moves T.start T.first (T.faith₁ U) (T.good m T.start).counted (T.good m₁ T.reach₁).counted
    (T.good m T.start).all he use

omit W in
theorem useSecond {e : Event} (he : e ∈ stepEvents n m₂) {b : Bool} (use : e.kind.objectUse = some (o, b)) :
    ObjectUse n m₂ src' o e.kind :=
  objectUse U.moves T.reachN T.second U.facts.faithful.stayLocal (T.good n T.reachN).counted
    (T.good m₂ T.reach₂).counted (T.good n T.reachN).all he use

/-- Both steps use an object only where it has a handle at each. -/
theorem bothCounted {e e' : Event} (he : e ∈ stepEvents m m₁) (he' : e' ∈ stepEvents n m₂) {b b' : Bool}
    (use : e.kind.objectUse = some (o, b)) (use' : e'.kind.objectUse = some (o, b')) :
    HeldLive.Counted m o ∧ HeldLive.Counted n o ∧ e.kind.useApart e'.kind = true := by
  have old := T.useOld U W he' use'
  have second := T.useSecond U he' use'
  have pass : m₁.obj? o ≠ none → n.obj? o ≠ none := HandlePlaces.stays T.reach₁ T.path.reaches
  have whole : m.obj? o ≠ none → n.obj? o ≠ none := HandlePlaces.stays T.start T.between
  have zero (h : OtherStep.Zero m o) : OtherStep.Zero n o := zeroAlong T.start T.between h
  have owed (h : Owing m src o) : OtherStep.Zero m o := by
    obtain ⟨s, x, _, look, over⟩ := h
    exact over.zero T.start (List.mem_of_find?_eq_some look)
  have quietFirst {x : Strand P} (look : m.strand? src.concerns = some x) (holds : HeldLive.Holds x o)
      {y : Strand P} (look' : n.strand? src'.concerns = some y) (holds' : HeldLive.Holds y o) : False := by
    rcases U.quiet with q | q
    · exact q.none look holds
    · obtain ⟨y', look'', holds''⟩ := T.holdsBefore look' holds'
      exact q.none look'' holds''
  cases T.useFirst U he use with
  | made _ absent there => exact absurd absent (old (pass there))
  | over eq owes =>
    cases second with
    | made _ absent => exact absurd absent (whole (zero_there (owed owes)))
    | counts _ counted => exact absurd (zero (owed owes)) (not_zero counted)
    | statement _ _ _ counted => exact absurd (zero (owed owes)) (not_zero counted)
    | over _ owes' => exact (T.over_over owes owes').elim
  | counts eq counted =>
    obtain ⟨only, no⟩ := counts_only eq
    cases second with
    | made _ absent => exact absurd absent (whole (counted_there counted))
    | counts eq' counted' => exact ⟨counted, counted', by simp [EvKind.useApart, only, no, (counts_only eq').2]⟩
    | statement eq' _ _ counted' =>
      exact ⟨counted, counted', by simp [EvKind.useApart, only, no, statement_only eq']⟩
    | over _ owes' => exact absurd (T.owing_zero owes') (not_zero counted)
  | statement eq look holds counted =>
    have no := statement_only eq
    cases second with
    | made _ absent => exact absurd absent (whole (counted_there counted))
    | counts eq' counted' =>
      exact ⟨counted, counted', by simp [EvKind.useApart, no, counts_only eq']⟩
    | statement _ look' holds' => exact (quietFirst look holds look' holds').elim
    | over _ owes' => exact absurd (T.owing_zero owes') (not_zero counted)

/-- The first step ended no last handle of an object that the second uses. -/
theorem firstLast {e e' : Event} (he : e ∈ stepEvents m m₁) (he' : e' ∈ stepEvents n m₂) {b b' : Bool}
    (use : e.kind.objectUse = some (o, b)) (use' : e'.kind.objectUse = some (o, b')) :
    o ∉ lastSharedEnds m m₁ := by
  intro mem
  have zero := last_zero mem
  exact not_zero (T.bothCounted U W he he' use use').2.1 (zeroAlong T.reach₁ T.path.reaches zero)

end InTurn

end MemberStands
end Kernel
