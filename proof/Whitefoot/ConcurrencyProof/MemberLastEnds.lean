module

public import Whitefoot.ConcurrencyProof.MemberSharedHandles
public import Whitefoot.ConcurrencyProof.MemberSteps
public import Whitefoot.ConcurrencyProof.OwedReceivers
public import Whitefoot.ConcurrencyProof.MemberInTurn

/-!
# A member's step and a step outside it in turn (#1958)

Of a step of a taken member and a step outside it one follows the other, with
only the cleanup its own strand owes between them (`MemberStands.InTurn`).
Where both use one shared object, the second does not end its last handle: a
place outside the member that the member accessed holds one, and neither step
takes it (`MemberSharedHandles`). With `InTurn.accesses`, `InTurn.bothCounted`
and `InTurn.firstLast` that gives `DrainedLabel.Apart` in either order
(`memberStepsApart_inTurn`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

@[expose] public section


namespace Kernel
namespace MemberLastEnds

open Lineage HeldLive StrandTrace StrandOrder MemberBeside MemberObjects MemberStands MemberCleanup MemberWords
open MemberHolders MemberOutside MemberSharedHandles
open MemberStands.InTurn (Uses)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {R : CellDomain}
  {u m n m₁ m₂ : Machine P} {src src' : StepSource} {s t w v z : StrandId} {k : MemberKey}
  {o : ObjId} {p : Place}

/-! ## Cleanup between the two steps -/

theorem underTrans (h : Under m s t) (h' : Under m t w) : Under m s w := by
  induction h' with
  | self => exact h
  | member look is _ ih => exact .member look is ih

/-- A machine from which a step follows after cleanup has not ended. -/
theorem runsBefore {who : StrandId → Prop} (path : CleanupReaches c env who u n) (running : n.ended = none) :
    u.ended = none := by
  cases path with
  | refl => exact running
  | step =>
    rename_i step _
    exact runs step

/-- The cleanup of a strand outside the member adds no access of the
member's. -/
theorem tracedCleanup (path : CleanupReaches c env (· = t) u n) :
    Reaches c env.unordered (Machine.start c) u → Present u z → ¬ z <+: t → Traced u z → Traced n z := by
  induction path with
  | refl => exact fun _ _ _ traced => traced
  | step a b d s own _ step _ ih =>
    intro reach here out traced
    have own : s = t := own
    have live : StepSource.strand s ≠ .terminate := by
      intro h
      cases h
    obtain ⟨_, _, mv⟩ := moves reach step live
    obtain ⟨st, look⟩ := here
    obtain ⟨st', look', _⟩ := (keepsStep reach step live).records _ _ look
    refine ih (reach.tail step) ⟨st', look'⟩ out
      (traced_step reach step live traced fun d hd under b kind i root => ?_)
    exfalso
    rcases StepEvents.source step hd with ⟨_, eo, _⟩ | ⟨_, v, other⟩
    · rw [eo] at under
      have pre : z <+: s := (ownerOf reach mv.before).longest z ⟨st, look⟩ under
      exact out (own ▸ pre)
    · rw [kind] at other
      cases other

/-- An object whose last shared handle a step ended is shared after it. -/
theorem last_shared (mem : o ∈ lastSharedEnds m m₁) : OfShared m₁ o := by
  obtain ⟨d, _, last⟩ := List.mem_filterMap.mp mem
  split at last
  · split at last
    · rename_i i _ zero
      cases last
      cases found : m₁.obj? o with
      | none => simp [found] at zero
      | some ob =>
        simp only [found, Option.any_some, Bool.and_eq_true, beq_iff_eq] at zero
        exact ⟨ob, found, zero.1⟩
    · cases last
  · cases last

section
variable (rest : Rest u n)
include rest

theorem rest_shared (shared : OfShared n o) : OfShared u o := by
  obtain ⟨ob, found, kind⟩ := shared
  exact ⟨ob, (rest.shared o ob kind).mp found, kind⟩

theorem rest_get (none : ¬ ∃ i, p.root = .frozen i ∨ p.root = .word i) :
    n.store.get? p = u.store.get? p :=
  FrameStep.get?_of_root (t := u.store) (t' := n.store) (q := p)
    (rest.store p.root (fun i h => none ⟨i, .inl h⟩) fun i h => none ⟨i, .inr h⟩)

/-- Cleanup leaves the places that hold a handle of a shared object. -/
theorem rest_before (reach : Reaches c env (Machine.start c) n) (frozen : FrozenHoldsNoShared n)
    (shared : OfShared n o) (held : n.heldAt o (.place p) = true) : u.heldAt o (.place p) = true := by
  have get : n.store.get? p = some (.owned (.handle o)) := of_decide_eq_true held
  have none := heldRoot reach frozen shared get (List.mem_singleton.mpr rfl)
  exact decide_eq_true ((rest_get rest none).symm.trans get)

theorem rest_after (reach : Reaches c env (Machine.start c) u) (frozen : FrozenHoldsNoShared u)
    (shared : OfShared u o) (held : u.heldAt o (.place p) = true) : n.heldAt o (.place p) = true := by
  have get : u.store.get? p = some (.owned (.handle o)) := of_decide_eq_true held
  have none := heldRoot reach frozen shared get (List.mem_singleton.mpr rfl)
  exact decide_eq_true ((rest_get rest none).trans get)

end

/-! ## What holds of two steps in turn whichever is the member's -/

section
variable (T : InTurn c env m m₁ n m₂ src src')
include T

theorem keepsN : Keeps m n :=
  (keepsStep T.start T.first T.live).trans (keepsCleanup T.path T.reach₁)

/-- The two labels are apart where no word is accessed by both and the second
step ended no last handle of an object both use. -/
theorem apart {V : Views Q} {den : Denotes Q} (U : Uses c env J V den R m m₂ src.concerns src'.concerns)
    (W : WordsApart m m₁ n m₂)
    (last : ∀ e ∈ stepEvents m m₁, ∀ e' ∈ stepEvents n m₂, ∀ (o : ObjId) (b b' : Bool),
      e.kind.objectUse = some (o, b) → e'.kind.objectUse = some (o, b') → o ∉ lastSharedEnds n m₂) :
    (drainedLabelOf m m₁ src).Apart (drainedLabelOf n m₂ src') := by
  refine ⟨T.ne, ?_, ?_, ?_⟩
  · intro e he e' he' a b ka kb over
    exact T.accesses U W he he' ka kb over
  · intro e he e' he' o b b' use use'
    exact ⟨(T.bothCounted U W he he' use use').2.2, T.firstLast U W he he' use use',
      last e he e' he' o b b' use use'⟩
  · intro e he e' he' a b w ka kb ra rb
    exact (W e he e' he' a b w ka kb ra rb).elim

end

/-! ## The member's step first -/

section
variable (L : Law (P := P) c env.unordered J R) (T : InTurn c env m m₁ n m₂ src src')
  (B : Beside c env.unordered m z k src.concerns src'.concerns) (K : SharedHandlesKept m z)
include L T B

theorem innerFirst : Inner c env.unordered J R z k m m₁ src :=
  ⟨L, T.start, B.mem, B.taken, B.busy, T.first, T.live, B.inside⟩

include K

theorem keptFirst : SharedHandlesKept m₁ z :=
  (innerFirst L T B).after K (runsBefore T.path (runs T.second))

/-- The step outside, taken after the member's and its own cleanup. -/
theorem outerSecond : Outer c env.unordered J R m z k n m₂ src' := by
  have K₁ := keptFirst L T B K
  have log := logged T.start
  obtain ⟨st, lookz, busy⟩ := B.busy
  obtain ⟨_, _, mv⟩ := moves T.start T.first T.live
  obtain ⟨y, _, mv'⟩ := moves T.reachN T.second T.live'
  obtain ⟨rest, y', look', after, active', _⟩ := T.record mv'.before
  have look₁ := mv.adds.kept _ _ (Ne.symm T.ne) look'
  obtain ⟨st₁, lookz₁, _⟩ := (keepsStep T.start T.first T.live).records _ _ lookz
  refine {
    law := L, base := T.start, running := runs T.first, mem := B.mem, taken := B.taken
    busy := ⟨st, lookz, busy⟩, path := T.between, keeps := keepsN T, step := T.second, live := T.live'
    sides := ?_, outside := B.notBelow, others := ?_, holds := fun _ _ look holds => T.holdsBefore look holds
    stand := ?_, known := K.known, places := ?_, owed := ?_
    traced := tracedCleanup T.path T.reach₁ ⟨st₁, lookz₁⟩ B.notBelow K₁.traced }
  · refine MemberBeside.sides log lookz busy look' active' (fun under => B.notBelow (under.pre log)) fun under => ?_
    obtain ⟨x, hx⟩ := B.sides.left
    exact B.sides.up (underTrans under (underBelow log ⟨st, lookz⟩ (membersUnder B.state B.mem B.taken) _ _ x
      (Nat.lt_succ_self _) hx B.below))
  · intro w y ne out look
    exact (T.others (fun eq => out (by rw [eq]; exact B.below)) ne look).1
  · intro i a use
    cases use with
    | made absent there => exact .inl ⟨absent, there⟩
    | held look holds =>
      obtain ⟨_, x, lookm, after, active, _⟩ := T.record look
      exact .inr (.held lookm active (by rw [← after.reach]; exact holds))
    | test look mode named _ alone =>
      obtain ⟨_, x, lookm, after, _, _⟩ := T.record look
      refine .inr (.test lookm (by rw [← after.mode]; exact mode) named fun h hh ne _ => ?_)
      have found := strand?_of_nodup (strandIds_nodup T.start) hh
      by_cases eq : h.id = src.concerns
      · rw [(B.quiet h (by rw [← eq]; exact found)).1]
        exact List.not_mem_nil
      · exact alone h (List.mem_of_find?_eq_some (T.others eq ne found).1) ne
    | over owes shared => exact .inr (.owed (T.owing_zero owes) ⟨owes, shared⟩)
  · intro i shared own q held
    exact (K₁.known.places (L.owned T.reach₁) i (rest_shared rest shared) own q
      (rest_before rest T.reachN (L.handles n T.reachN).frozen shared held)).imp id
        fun near => near_grow near (keepsCleanup T.path T.reach₁)
  · intro i shared owes own
    obtain ⟨t, x, eq, look, over⟩ := owes
    have here : n.strand? src'.concerns = some x := by rw [eq]; exact look
    cases Option.some.inj (mv'.before.symm.trans here)
    have shared₁ := rest_shared rest shared
    obtain ⟨ob, found, kind⟩ := shared
    have found₁ := (rest.shared i ob kind).mp found
    have owes₁ : Owes m₁ y' i := by
      rcases over_owes over with ⟨r, mem⟩ | ⟨⟨ob', found', dead⟩, walk, mem⟩
      · rcases after.owes _ mem with old | clean
        · exact .inl ⟨r, old⟩
        · exfalso
          obtain ⟨ob', found', other⟩ := unshared_iff.mp (show m₁.unshared i = true from clean)
          have same := Option.some.inj (found₁.symm.trans found')
          rw [← same] at other
          exact other kind
      · have same := Option.some.inj (found.symm.trans found')
        rw [← same] at dead
        rcases after.owes _ mem with old | ⟨j, clean | clean⟩
        · exact .inr ⟨⟨ob, found₁, dead⟩, walk, old⟩
        · cases clean
        · cases clean
    have below := (K₁.owed y' (List.mem_of_find?_eq_some look₁) i shared₁ owes₁).mp own
    rw [foundId look₁] at below
    exact B.notBelow below

theorem wordsFirst : WordsApart m m₁ n m₂ := by
  intro e he e' he' a a' w ka ka' ra ra'
  obtain ⟨_, _, facts₁⟩ := L.facts m₁ T.reach₁
  obtain ⟨_, _, facts₂⟩ := L.facts m₂ T.reach₂
  exact B.wordOutside facts₂ T.between T.reachN (keepsN T) T.second T.live' rfl (outerSecond L T B K).out T.own'
    he' ka' ra' (B.wordInside facts₁ (.refl _) T.start T.first B.mem B.busy rfl B.inside T.own he ka ra)

/-- The step of the member and the step outside it that follows are apart. -/
theorem apartFirst : (drainedLabelOf m m₁ src).Apart (drainedLabelOf n m₂ src') := by
  obtain ⟨V, den, facts⟩ := L.facts m₂ T.reach₂
  have U : Uses c env J V den R m m₂ src.concerns src'.concerns :=
    ⟨L.atomic, L.moves, facts, L.receives, .inl B.quiet⟩
  have W := wordsFirst L T B K
  have O := outerSecond L T B K
  refine apart T U W fun e he e' he' o b b' use use' mem => ?_
  have shared := last_shared mem
  have both := T.bothCounted U W he he' use use'
  have sharedN := sharedBefore T.reachN T.second shared (counted_there both.2.1)
  have rest := T.rest
  have shared₁ := rest_shared rest sharedN
  obtain ⟨q, held, _, near⟩ :=
    (innerFirst L T B).uses K shared₁ (O.uses shared he' use') he use
  have heldN := rest_after rest T.reach₁ (L.handles m₁ T.reach₁).frozen shared₁ held
  have still := O.stillHeld (live_place (L.owned T.reachN) heldN) sharedN heldN
    (.inr ⟨q, rfl, near_grow near (keepsCleanup T.path T.reach₁)⟩)
  exact not_zero (place_counted (L.counted T.reach₂) (L.owned T.reach₂) still) (last_zero mem)

end

/-! ## The step outside first -/

section
variable (L : Law (P := P) c env.unordered J R) (T : InTurn c env m m₁ n m₂ src src')
  (B : Beside c env.unordered m z k src'.concerns src.concerns)
include L T B

/-- The member's step, taken after the one outside and its own cleanup. -/
theorem innerSecond : Inner c env.unordered J R z k n m₂ src' := by
  obtain ⟨st, look, busy⟩ := B.busy
  obtain ⟨_, _, mv⟩ := moves T.start T.first T.live
  obtain ⟨y, _, mv'⟩ := moves T.reachN T.second T.live'
  refine ⟨L, T.reachN, (keepsN T).members _ B.mem, B.taken, ?_, T.second, T.live',
    Lineage.chain B.below (ObjectPlaces.originAlong (env' := env.unordered) T.reachN (.refl _) _)⟩
  have look₁ := mv.adds.kept _ _ (fun eq => B.notBelow (by rw [← eq]; exact Lineage.self z)) look
  by_cases eq : z = src'.concerns
  · exact ⟨y, by rw [eq]; exact mv'.before, mv'.adds.active _ _ rfl mv'.before⟩
  · exact ⟨st, cleanupSpares T.path T.reach₁ eq look₁, busy⟩

theorem wordsSecond : WordsApart m m₁ n m₂ := by
  intro e he e' he' a a' w ka ka' ra ra'
  obtain ⟨_, _, facts₁⟩ := L.facts m₁ T.reach₁
  obtain ⟨_, _, facts₂⟩ := L.facts m₂ T.reach₂
  exact B.wordOutside facts₁ (.refl _) T.start (.refl m) T.first T.live rfl B.outside T.own he ka ra
    (B.wordInside facts₂ T.between T.reachN T.second (innerSecond L T B).mem
      (innerSecond L T B).busy rfl (innerSecond L T B).origin T.own' he' ka' ra')

/-- The step outside the member and the member's step that follows are
apart. -/
theorem apartSecond : (drainedLabelOf m m₁ src).Apart (drainedLabelOf n m₂ src') := by
  obtain ⟨V, den, facts⟩ := L.facts m₂ T.reach₂
  have U : Uses c env J V den R m m₂ src.concerns src'.concerns :=
    ⟨L.atomic, L.moves, facts, L.receives, .inr B.quiet⟩
  have W := wordsSecond L T B
  have I := innerSecond L T B
  refine apart T U W fun e he e' he' o b b' use use' mem => ?_
  have shared := last_shared mem
  have both := T.bothCounted U W he he' use use'
  have shared₁ := rest_shared T.rest (sharedBefore T.reachN T.second shared (counted_there both.2.1))
  have K := sharedHandlesKept L T.start (runs T.first) z k B.mem B.taken B.busy
  have out := (outer L T.start B.mem B.taken B.busy T.first T.live B.outside K).uses shared₁ he use
  have Kn := sharedHandlesKept L T.reachN (runs T.second) z k I.mem I.taken I.busy
  obtain ⟨q, held, _⟩ := I.uses Kn shared out he' use'
  exact not_zero (place_counted (L.counted T.reach₂) (L.owned T.reach₂) held) (last_zero mem)

end

/-! ## A pair of labels -/

/-- What the premises of `MemberStepsApart` say of the execution with every
order open. -/
theorem law (atomic : AtomicExclusive) (moves : HandlesMove) (facts : ChoiceFaithful (P := P) c env J R)
    (handles : HandlesFaithful (P := P) c env) :
    Law (P := P) c env.unordered J R ∧ HandlesFaithful (P := P) c env.unordered := by
  obtain ⟨⟨_, _, start⟩, _⟩ := facts env (Machine.start c) (.refl env) (.refl _)
  have within := Env.Within.unordered start.inexhaustible
  exact ⟨⟨atomic, moves, fun u reach => (facts _ u within reach).1, fun u reach => handles _ u within reach,
    fun _ => OwedReceivers.receives_reached⟩, fun env' u w reach => handles env' u (w.trans within) reach⟩

variable {a b : DrainedLabel}

theorem inTurn (L : Law (P := P) c env.unordered J R) (H : HandlesFaithful (P := P) c env.unordered)
    (reach : Reaches c env.unordered (Machine.start c) m) (first : TakesStep c env m m₁ a)
    (path : CleanupReaches c env (· = b.source.concerns) m₁ n) (second : TakesStep c env n m₂ b)
    (sides : Sides m a.source.concerns b.source.concerns) (ne : a.source.concerns ≠ b.source.concerns) :
    InTurn c env m m₁ n m₂ a.source b.source :=
  ⟨first.step, first.own, first.strand, path, second.step, second.strand, second.own, sides, ne,
    fun _ reached => L.good reached, H, reach⟩

/-- The pair's member runs beside the strand outside it. -/
theorem beside (L : Law (P := P) c env.unordered J R) (pair : MemberPair c env m a b) :
    a.source.concerns ≠ b.source.concerns ∧
      ∃ z k, Beside c env.unordered m z k a.source.concerns b.source.concerns := by
  have state := L.state pair.reached pair.live
  obtain ⟨ne, sides⟩ := separated state pair
  obtain ⟨z, k, st, mem, taken, look, busy, inside, outside, _⟩ := pair.member
  exact ⟨ne, z, k, pair.reached, state, mem, taken, ⟨st, look, busy⟩, inside, outside, sides⟩

/-- Of a member's step and a step outside it, one after the other, the labels
are apart. This takes neither that a member's next step is defined nor that
members match their runs alone, and nothing of what the labels say besides. -/
theorem _root_.Kernel.memberStepsApart_inTurn (L : Law (P := P) c env.unordered J R)
    (H : HandlesFaithful (P := P) c env.unordered) (pair : MemberPair c env m a b)
    (placed :
      (∃ m₁ n m₂, TakesStep c env m m₁ a ∧ CleanupReaches c env (· = b.source.concerns) m₁ n ∧
        TakesStep c env n m₂ b) ∨
      ∃ m₁ n m₂, TakesStep c env m m₁ b ∧ CleanupReaches c env (· = a.source.concerns) m₁ n ∧
        TakesStep c env n m₂ a) : a.Apart b := by
  obtain ⟨ne, z, k, B⟩ := beside L pair
  rcases placed with ⟨m₁, n, m₂, first, path, second⟩ | ⟨m₁, n, m₂, first, path, second⟩
  · have K := sharedHandlesKept L pair.reached pair.live z k B.mem B.taken B.busy
    have done := apartFirst L (inTurn L H pair.reached first path second B.sides ne) B K
    rwa [← first.label, ← second.label] at done
  · have done := apartSecond L (inTurn L H pair.reached first path second B.sides.symm (Ne.symm ne)) B
    rw [← first.label, ← second.label] at done
    exact done.symm

end MemberLastEnds
end Kernel
