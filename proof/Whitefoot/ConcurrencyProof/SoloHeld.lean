module

public import Whitefoot.ConcurrencyProof.ReplaySides
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.ConcurrencyProof.MemberBirths
public import Whitefoot.ConcurrencyProof.MemberOrdinaryControl
public import Whitefoot.ConcurrencyProof.MemberOtherSteps
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.OwnStep

/-! # Objects a member reaches through a statement live while it runs alone (#1629)

A member reaches an object through a statement in one of two ways. Its own
atomic statement holds the object, or has begun on it. Or the member inherits
the object its starter's statement holds (`within`), which another strand
holds.

Every object a strand's statement holds or has begun on is live where the
handles are counted (`HeldLive.All`), along the actual execution up to the
member's launch and along the member's run alone from it. At the launch each
inherited object is held by a strand (`Ordinary.AtPoint`), which is not the
member, since the member holds nothing when it is born. Run alone, only the
member steps, so the holder's record stays and goes on holding the object
(`Kept`).
-/

@[expose] public section


namespace Kernel
namespace SoloHeld

open HeldLive (Alive)

variable {C P : Type}

/-! ## Along the member's run alone -/

/-- What a member `y` keeps along its run alone, `w` the objects it inherited
at its launch: each object it holds or has begun on lives, its inherited
objects stay the same, and each of them lives, held by another strand whose
record stays the same. -/
structure Kept (y : StrandId) (w : List ObjId) (x : Machine P) : Prop where
  own : ∀ t, x.strand? y = some t → t.within = w ∧ ∀ o, HeldLive.Holds t o → Alive x o
  inherited : ∀ o ∈ w, Alive x o ∧ ∃ z : Strand P, x.strand? z.id = some z ∧ z.id ≠ y ∧ o ∈ z.holding

theorem Kept.step [Code C P] {c : C} {env : Env} {y : StrandId} {w : List ObjId} {a a' : Machine P}
    (frame : FrameStep.Inv a) (live : HeldLive.All a') (move : stepBy c env a y = some a')
    (h : Kept y w a) : Kept y w a' := by
  have rel := FrameStep.stepAt_rel frame (show stepAt c env a (.strand y) = some a' from move)
  obtain ⟨t, t', lookA, _, lookB, fol, _⟩ := HeldLive.ownStep move
  refine ⟨fun x look => ?_, fun o ho => ?_⟩
  · obtain rfl := Option.some.inj (lookB.symm.trans look)
    exact ⟨fol.same.within.trans (h.own t lookA).1, live _ (List.mem_of_find?_eq_some look)⟩
  · obtain ⟨_, z, lz, nz, oz⟩ := h.inherited o ho
    have kept : a'.strand? z.id = some z := by
      rw [← lz]
      exact Classical.byContradiction fun ne => by
        have gone := (rel.strands z.id nz ne).1
        rw [lz] at gone
        cases gone
    exact ⟨live z (List.mem_of_find?_eq_some kept) o (.inl oz), z, kept, nz, oz⟩

/-- Along a member's run alone from its actual launch, the objects it
inherited there stay the same, and each of them and each object it holds or
has begun on lives (`Kept`), also once it has completed. It holds no object
of its own at the launch. -/
theorem keptAlong {Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : CellDomain} {m : Machine P}
    (facts : MemberFacts c env J V den T m) (live : m.ended = none) {y : StrandId} {k : MemberKey}
    {start : Machine P} (birth : MemberStart c env m y k start) :
    ∃ t₀ : Strand P, start.strand? y = some t₀ ∧ t₀.holding = [] ∧
      ∀ n, StepsAlone c env.solo y (fun _ => True) start n → Kept y t₀.within n := by
  obtain ⟨before, s, reached, step, suffix, absent, mem, taken⟩ := id birth
  have toStart : Reaches c env (Machine.start c) start :=
    Lineage.append reached (.step _ _ _ (.strand s) step (.refl _))
  obtain ⟨t₀, look₀, done₀, _, _, empty₀⟩ :=
    Birth.bornFree (src := .strand s) reached step mem absent taken
  have point := (Ordinary.onPath facts (Ordinary.advances facts live)).point start ⟨toStart, suffix⟩
  have mem₀ : t₀ ∈ start.strands := List.mem_of_find?_eq_some look₀
  have reach₀ : t₀.reach.holding = t₀.within := by simp [Strand.reach, empty₀]
  have nodup := strandIds_nodup toStart
  have live₀ := HeldLive.All.passed facts.faithful.counted ⟨toStart, suffix⟩
  have base : Kept y t₀.within start := by
    refine ⟨fun t lt => ?_, fun o' ho => ?_⟩
    · obtain rfl := Option.some.inj (look₀.symm.trans lt)
      exact ⟨rfl, live₀ t₀ mem₀⟩
    · obtain ⟨r, hr, own⟩ := point.holders t₀ mem₀ done₀ o' (by rw [reach₀]; exact ho)
      refine ⟨live₀ r hr o' (.inl own), r, strand?_of_nodup nodup hr, fun e => ?_, own⟩
      have lr : start.strand? y = some r := by
        rw [← e]
        exact strand?_of_nodup nodup hr
      obtain rfl := Option.some.inj (lr.symm.trans look₀)
      rw [empty₀] at own
      simp at own
  have key : ∀ a, StepsAlone c env.solo y (fun _ => True) start a → Kept y t₀.within a →
      ∀ b, StepsAlone c env.solo y (fun _ => True) a b → Kept y t₀.within b := by
    intro a pre ha b path
    revert pre ha
    induction path with
    | refl => exact fun _ ha => ha
    | step a₁ a₂ b₁ _ move _ ih =>
      intro pre ha
      have next := pre.trans (.step _ _ _ trivial move (.refl _))
      have alive : HeldLive.All a₂ := HeldLive.All.alone next
        (ReplaySides.soloFacts facts birth live (.refl _)).inv
        (fun _ path => (ReplaySides.soloFacts facts birth live path).counted) live₀
      exact ih next (Kept.step (ReplaySides.soloFacts facts birth live pre).frame alive move ha)
  exact ⟨t₀, look₀, empty₀, key start (.refl _) base⟩

end SoloHeld

open SoloHeld in
/-- #1629. Run alone from its actual launch, a member that has not completed
reaches only live objects through a statement. -/
theorem soloHeldObjectsLive : SoloHeldObjectsLive := by
  intro C P Q _ c env J V den T m facts live y k start birth n solo st look active o held
  obtain ⟨t₀, _, _, kept⟩ := keptAlong facts live birth
  have final := kept n solo
  obtain ⟨wn, holdsN⟩ := final.own st look
  unfold Strand.reach at held
  split at held
  · rw [wn] at held
    exact (final.inherited o held).1
  · exact holdsN o (Or.inl held)

end Kernel
