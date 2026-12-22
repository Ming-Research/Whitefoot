import Whitefoot.ConcurrencyProof.ReplaySides
import Whitefoot.ConcurrencyProof.JoinSegments
import Whitefoot.ConcurrencyProof.ObjectRoots

/-! # The position at the child's turn on the starter's stack (#1166)

The shared statement is `MemberReplayEntry` in `ConcurrencyLemmas.lean`.

At the child's turn neither execution has taken a step: the child's machine
is the actual launch with the varied copies, the starter's is the cut `q`.
The two launches give the child's frame above the starter's suffix, its
reach, its queue and its copies (`JoinLaunch`), and the replay's input gives
the cut's counts, arguments and accesses (`JoinReplayInput`).

The child's subtree has no identity of its own yet but its first activation.
An origin's counts are the empty record until a parent starts it, since a
step changes only its own origin's counts (`Entered`). Before the launch the
child's origin has not been started, the launch changes only the counts of
the starter's origin, and the cut keeps the subtree's counts as the launch
left them, so the frame invariant's numbering of activations
(`FrameStep.Inv.acts`) leaves only the first activation (`only_first`). A
release walk is recorded only under the origin of the step that creates its
object (`FrameStep.Rel.walks`), and no step on either path runs under the
subtree, so the subtree has no walk (`walk_none_along`). An object is born
only under the origin of the step that creates it (#1599's
`ObjectPlaces.Change.born`), so by the same paths the subtree has no object,
and the stored handles of both machines name live objects
(`MemberFacts.soloHandles`), so no root holds a handle of one (`older_of`).
The starter's machine is still `q`, so every place it observes and every
older word are as at `q` (`observed`, `words`).
-/

namespace Kernel
namespace ReplayEntry

open Lineage (Reserved)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {a m u v : Machine P}

/-! ## Origins not yet started -/

/-- What every machine reached from the start keeps: the frame invariant, an
origin no parent has started has the empty counts, and a release walk is
recorded only for an object whose creating origin has been started. -/
structure Entered (m : Machine P) : Prop where
  inv : FrameStep.Inv m
  blank : ∀ x, ¬ Reserved m x → m.counts x = {}
  walks : ∀ x : ObjId, m.walk? x ≠ none → Reserved m x.1

/-- The origin of a step's strand has been started. -/
theorem origin_reserved {src : StepSource} (inv : FrameStep.Inv a) (step : stepAt c env a src = some m) :
    Reserved a (a.originOf src.concerns) := by
  cases hs : a.strand? src.concerns with
  | some x => exact inv.origin hs
  | none =>
    cases src with
    | strand s =>
      obtain ⟨_, _, raw⟩ := stepBy_next step
      obtain ⟨_, ⟨x, hx, _⟩, _⟩ := stepStrand_next_shape raw
      simp only [StepSource.concerns] at hs
      rw [hs] at hx
      cases hx
    | host s =>
      simp only [StepSource.concerns] at hs
      simp [stepAt, produceStep, hs] at step
    | terminate =>
      simp only [StepSource.concerns] at hs
      simp only [StepSource.concerns, Machine.originOf, hs]
      exact FrameStep.reservedNil a

theorem Entered.start (c : C) : Entered (Machine.start c : Machine P) where
  inv := FrameStep.inv_start c
  blank := fun _ _ => by simp [Machine.counts, Machine.start]
  walks := fun _ h => absurd (by simp [Machine.walk?, Machine.start]) h

theorem Entered.step {src : StepSource} (h : Entered a) (step : stepAt c env a src = some m) :
    Entered m := by
  have rel := FrameStep.stepAt_rel h.inv step
  have origin := origin_reserved h.inv step
  have grow : ∀ x, Reserved a x → Reserved m x := fun x r =>
    FrameStep.reservedGrow r (fun y => (rel.grow y).2)
  refine ⟨rel.now, fun x hx => ?_, fun x hx => ?_⟩
  · have ha : ¬ Reserved a x := fun r => hx (grow x r)
    have ne : x ≠ a.originOf src.concerns := fun e => ha (by rw [e]; exact origin)
    rw [rel.counts x ne]
    exact h.blank x ha
  · by_cases same : m.walk? x = a.walk? x
    · exact grow _ (h.walks x (by rwa [same] at hx))
    · rw [rel.walks x same]
      exact grow _ origin

theorem Entered.reaches (path : Reaches c env u v) (h : Entered u) : Entered v := by
  induction path with
  | refl => exact h
  | step _ _ _ _ first _ ih => exact ih (h.step first)

/-- A strand's steps alone, none under the origin of object `x`, record no
walk of it. -/
theorem walk_none_along {s : StrandId} {inside : Machine P → Prop} {x : ObjId}
    (away : ∀ w, inside w → x.1 ≠ w.originOf s) (path : StepsAlone c env s inside u v) :
    Entered u → u.walk? x = none → v.walk? x = none := by
  induction path with
  | refl => exact fun _ h => h
  | step w w' _ here move _ ih =>
    intro h absent
    have rel := FrameStep.stepAt_rel (src := .strand s) h.inv move
    refine ih (h.step (src := .strand s) move) ?_
    by_cases same : w'.walk? x = w.walk? x
    · rw [same]
      exact absent
    · exact absurd (rel.walks x same) (away w here)

/-- An activation of a subtree whose root origin has the empty counts is the
root's first. -/
theorem only_first (inv : FrameStep.Inv m) {z : StrandId} (blank : m.counts z = {})
    {act : ActId} (mem : act ∈ m.store.acts) (pre : z <+: act.1) : act = (z, 0) := by
  obtain ⟨number, reserved⟩ := inv.acts act mem
  obtain ⟨a1, a2⟩ := act
  dsimp only at number reserved pre
  obtain ⟨s, hs⟩ := pre
  cases s with
  | nil =>
    rw [List.append_nil] at hs
    subst hs
    rw [blank] at number
    have lt : a2 < 1 := number
    rw [show a2 = 0 by omega]
  | cons i s =>
    have below := reserved z i ⟨s, by rw [← hs]; simp⟩
    rw [blank] at below
    have lt : i < 0 := below
    omega

/-! ## Stores -/

/-- What a place holds at a path below a place holding `h`. -/
def descend (h : Option Held) : Path → Option Held
  | [] => h
  | i :: d => h.bind fun x => match x with
    | .owned w => (w.at? (i :: d)).map Held.owned
    | _ => none

/-- What a store holds below a place is a function of what the place holds. -/
theorem get?_append (s : Store) (r : Root) (l d : Path) :
    s.get? ⟨r, l ++ d⟩ = descend (s.get? ⟨r, l⟩) d := by
  cases d with
  | nil => simp [descend]
  | cons j d =>
    cases l with
    | nil =>
      cases h : s.root? r with
      | none => simp [Store.get?, h, descend]
      | some x =>
        cases x with
        | owned w => simp [Store.get?, h, descend]
        | ref | range => simp [Store.get?, h, descend]
    | cons i l =>
      cases h : s.root? r with
      | none => simp [Store.get?, h, descend]
      | some x =>
        cases x with
        | owned w =>
          simp only [Store.get?, h, descend]
          change (w.at? ((i :: l) ++ j :: d)).map Held.owned = _
          rw [rel_at?_append]
          cases w.at? (i :: l) <;> rfl
        | ref | range => simp [Store.get?, h, descend]

/-- Two places that hold the same hold the same down their subtrees. -/
theorem below_of {s t : Store} {p p' : Place} (same : s.get? p = t.get? p') (d : Path) :
    s.get? ⟨p.root, p.path ++ d⟩ = t.get? ⟨p'.root, p'.path ++ d⟩ := by
  rw [get?_append, get?_append]
  exact congrArg (descend · d) same

/-- No root of an object holds a handle of an object that does not exist,
where the store's object roots are a machine's whose stored handles live. -/
theorem older_of {z : StrandId} {holding : List ObjId} {s : Store}
    (live : StoredHandlesLive m) (absent : ∀ x : ObjId, z <+: x.1 → m.obj? x = none)
    (same : ∀ (o : ObjId) (r : Root), (r = .state o ∨ r = .frozen o ∨ r = .word o) →
      s.root? r = m.store.root? r) :
    OlderRootsApart z holding s := by
  intro o x r h _ _ kind hr zx hx
  rw [same o r kind] at hr
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨ob, hob, _⟩ := live e (List.mem_of_find?_eq_some he) x hx
  rw [absent x zx] at hob
  cases hob

/-- The child's actual launch has no object of the child's subtree: none was
recorded before the launch, whose step creates only under the starter's
origin. -/
theorem startUnborn {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : Place → Owned → Prop} {m : Machine P} {y : StrandId} {k : MemberKey}
    {st : Strand P} {b : MemberSite P} {ids : List StrandId} {n start after : Machine P} {z : StrandId}
    {varied : Store} {v q : Machine P} {current : Strand P} {rest : List (Frame P)}
    (g : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {o : ObjId} (zo : z <+: o.1) : b.start.obj? o = none := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp g.input.child
  have lt : j < b.entries.length := by
    rw [← g.launch.size]
    exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, indexed⟩ := g.launch.stack
  obtain ⟨zeq, _⟩ := indexed j z b.entries[j].1 b.entries[j].2 hj (List.getElem?_eq_getElem lt)
  obtain ⟨reached, _, _, _, _, _, _, launchStep, _⟩ := g.ready.wait.launch
  have eBefore : Entered b.before := (Entered.start c).reaches reached
  have oBefore := origin_reserved (src := .strand b.starter.id) eBefore.inv launchStep
  have preZ : b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] <+: z :=
    ⟨[], by rw [List.append_nil, zeq]⟩
  have law : ObjectPlaces.StepLaw (P := P) c := ObjectPlaces.stepLaw c
  obtain ⟨_, okB, resB⟩ := ObjectPlaces.reachedRes law (o := o) reached
  have lifeB := ObjectPlaces.noneOfUnreserved resB (preZ.trans zo) (Nat.le_add_right _ _)
  refine (ObjectPlaces.life_none _ _).mp (Classical.byContradiction fun h => ?_)
  have born := (law okB launchStep).born lifeB h
  have res : Lineage.Reserved b.before o.1 := by
    rw [born]
    exact oBefore
  have below := (res.above zo) _ _ preZ
  omega

end ReplayEntry

/-! ## The position -/

open Lineage (Reserved) in
open ReplayEntry in
/-- #1166. The position at the child's turn. -/
theorem memberReplayEntry : MemberReplayEntry := by
  intro C P Q _ c env J V den T m y k st b ids n start after z varied v q current rest g
  -- The child's entry and its strand at the actual launch.
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp g.input.child
  have lt : j < b.entries.length := by
    rw [← g.launch.size]
    exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, indexed⟩ := g.launch.stack
  obtain ⟨zeq, _, _, _, _, _, inStart, _,
      ⟨t, ht, _, tframes, _, tmember, tpending, tredirect, tmode, tdone, tholding, treadOnly⟩, _⟩ :=
    indexed j z b.entries[j].1 b.entries[j].2 hj (List.getElem?_eq_getElem lt)
  -- The starter at the cut, the child's one frame above its suffix.
  obtain ⟨hcur, cmode, cpending, _, creach⟩ := g.input.running
  obtain ⟨_, t', f, ht', fframes, cframes⟩ := g.input.frame
  obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
  -- The child's origin has not been started before the launch.
  obtain ⟨reached, _, _, _, _, _, _, launchStep, _⟩ := g.ready.wait.launch
  have eBefore : Entered b.before := (Entered.start c).reaches reached
  have relLaunch := FrameStep.stepAt_rel (src := .strand b.starter.id) eBefore.inv launchStep
  have oBefore := origin_reserved (src := .strand b.starter.id) eBefore.inv launchStep
  have preZ : b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] <+: z :=
    ⟨[], by rw [List.append_nil, zeq]⟩
  have zFree : ¬ Reserved b.before z := fun r => by
    have below := r _ _ preZ
    omega
  have freeBefore : ∀ x, z <+: x → ¬ Reserved b.before x := fun x zx r => zFree (r.above zx)
  have blankStart : ∀ x, z <+: x → b.start.counts x = {} := fun x zx => by
    have ne : x ≠ b.before.originOf (StepSource.concerns (.strand b.starter.id)) := fun e =>
      freeBefore x zx (by rw [e]; exact oBefore)
    rw [relLaunch.counts x ne]
    exact eBefore.blank x (freeBefore x zx)
  have blankQ : q.counts z = {} :=
    (g.input.counts z (List.prefix_refl z)).trans (blankStart z (List.prefix_refl z))
  -- The facts of the starter's and the child's runs alone at their machines.
  obtain ⟨sameY, birthY, pathY, _⟩ := ReplaySides.starterPath g (.refl q)
  have soloQ := ReplaySides.soloFacts g.facts birthY g.ready.live pathY
  obtain ⟨_, birthZ, _, _⟩ := ReplaySides.childBirth g
  have soloStart := ReplaySides.soloFacts g.facts birthZ g.ready.live (.refl _)
  -- The subtree's activations: the first alone.
  have onlyQ : ∀ act ∈ q.store.acts, z <+: act.1 → act = (z, 0) := fun act ha za =>
    only_first soloQ.frame blankQ ha za
  have onlyStart : ∀ act ∈ b.start.store.acts, z <+: act.1 → act = (z, 0) := fun act ha za =>
    only_first soloStart.frame (blankStart z (List.prefix_refl z)) ha za
  -- The varied store is the launch's but at the child's copies.
  have variedActs : varied.acts = b.start.store.acts := by
    rcases g.input.legal.1 with same | ⟨init, hv⟩
    · rw [same]
    · rw [hv]
      exact Segments.copyStore_acts (s := b.start.store) (z := z) (init := init) (n := b.cells.length)
  have variedRoots : ∀ r : Root, (∀ act name, r ≠ .binding act name) →
      varied.root? r = b.start.store.root? r := by
    intro r nb
    rcases g.input.legal.1 with same | ⟨init, hv⟩
    · rw [same]
    · rw [hv]
      exact Segments.copyStore_root_other (s := b.start.store) (z := z) (init := init)
        (n := b.cells.length) (fun i _ e => nb (z, 0) (copyName i) e)
  have zVaried : (z, 0) ∈ varied.acts := by
    rw [variedActs]
    exact inStart
  -- No walk of the subtree: before the launch, at it, and on the starter's path.
  have walkBefore : ∀ x : ObjId, z <+: x.1 → b.before.walk? x = none := fun x zx =>
    Classical.byContradiction fun h => freeBefore x.1 zx (eBefore.walks x h)
  have walkStart : ∀ x : ObjId, z <+: x.1 → b.start.walk? x = none := fun x zx => by
    by_cases same : b.start.walk? x = b.before.walk? x
    · rw [same]
      exact walkBefore x zx
    · exact absurd (relLaunch.walks x same) (fun e => freeBefore x.1 zx (by rw [e]; exact oBefore))
  have places := memberPlacesStable_of memberPlaceFrame memberLineage memberPlaceSources
    memberOrdinaryPlaces memberObjectPlaces
  obtain ⟨_, _, _, pre, _⟩ :=
    Launch.launch memberFactsRestrict places g.facts g.ready.wait g.paused
  have yPre : y <+: b.frame.origin := sameY ▸ pre
  obtain ⟨before0, s0, reach0, step0, _, _, _, _⟩ := g.paused.birth
  have eBirth : Entered start :=
    ((Entered.start c).reaches reach0).step (src := .strand s0) step0
  have eN : Entered n := eBirth.reaches g.paused.alone.reaches
  have countN : n.counts b.frame.origin = b.before.counts b.frame.origin :=
    (g.paused.counts _ yPre).symm
  have zFreeN : ¬ Reserved n z := fun r => by
    have below := r _ _ preZ
    rw [countN] at below
    omega
  have walkN : ∀ x : ObjId, z <+: x.1 → n.walk? x = none := fun x zx =>
    Classical.byContradiction fun h => zFreeN ((eN.walks x h).above zx)
  have oN := origin_reserved (src := .strand y) eN.inv g.first
  have relFirst := FrameStep.stepAt_rel (src := .strand y) eN.inv g.first
  have eAfter : Entered after := eN.step (src := .strand y) g.first
  have walkAfter : ∀ x : ObjId, z <+: x.1 → after.walk? x = none := fun x zx => by
    by_cases same : after.walk? x = n.walk? x
    · rw [same]
      exact walkN x zx
    · exact absurd (relFirst.walks x same)
        (fun e => zFreeN (Lineage.Reserved.above (by rw [e]; exact oN) zx))
  have walkQ : ∀ x : ObjId, z <+: x.1 → q.walk? x = none := fun x zx =>
    walk_none_along (fun w here e => here (by rw [← e]; exact zx)) g.input.earlier eAfter
      (walkAfter x zx)
  -- No object of the subtree, along the same paths (#1599's step law).
  have law : ObjectPlaces.StepLaw (P := P) c := ObjectPlaces.stepLaw c
  have toStart : Reaches c env (Machine.start c) start :=
    ObjectPlaces.appendPath reach0 (.step _ _ _ (.strand s0) step0 (.refl _))
  have objs : ∀ o : ObjId, z <+: o.1 → b.start.obj? o = none ∧ q.obj? o = none := by
    intro o zo
    have opre : b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] <+: o.1 :=
      preZ.trans zo
    obtain ⟨inv1, ok1, res1⟩ := ObjectPlaces.reachedRes law (o := o) toStart
    obtain ⟨_, okN, resN⟩ := ObjectPlaces.resAlong law inv1 ok1 res1 g.paused.alone.reaches
    have lifeN := ObjectPlaces.noneOfUnreserved resN opre (by rw [countN]; exact Nat.le_add_right _ _)
    have lifeAfter : ObjectPlaces.life after o = none := by
      refine Classical.byContradiction fun h => ?_
      have born := (law okN g.first).born lifeN h
      exact zFreeN (Lineage.Reserved.above (by rw [born]; exact oN) zo)
    have okA := (ObjectPlaces.along law okN (.step _ _ _ (.strand y) g.first (.refl _))).1
    have lifeQ := ObjectPlaces.aloneNone law okA lifeAfter
      (fun w here e => here (by rw [← e]; exact zo)) g.input.earlier
    exact ⟨startUnborn g zo, (ObjectPlaces.life_none _ _).mp lifeQ⟩
  -- No older root holds a handle of the subtree's objects.
  have olderQ : OlderRootsApart z current.reach.holding q.store :=
    older_of soloQ.handlesLive (fun x zx => (objs x zx).2) (fun _ _ _ => rfl)
  have olderVaried : OlderRootsApart z current.reach.holding varied :=
    older_of soloStart.handlesLive (fun x zx => (objs x zx).1) (fun o r kind => variedRoots r
      (by rcases kind with rfl | rfl | rfl <;> intro act name e <;> cases e))
  refine
    { begun := .refl _
      remaining := g.input.isolated
      child := ⟨t, ht, fun _ => ?_, fun h => by rw [tdone] at h; cases h⟩
      counts := fun o => ?_
      entry := fun act za ha => onlyQ act ha za
      storage := ?_ }
  · refine
      { stack := ⟨current, hcur, ?_, by rw [creach, tholding], by rw [creach, treadOnly],
          by rw [cpending, tpending]; rfl⟩
        member := tmember
        redirect := tredirect
        own := fun act za => ⟨fun ha => by rw [onlyQ act ha za]; exact zVaried, fun ha => by
          have hs : act ∈ b.start.store.acts := by
            rw [← variedActs]
            exact ha
          rw [onlyStart act hs za]
          exact g.input.arguments.1⟩
        others := fun _ _ => Iff.rfl
        frames := fun act za ha => by
          have hs : act ∈ b.start.store.acts := by
            rw [← variedActs]
            exact ha
          left
          rw [tframes, onlyStart act hs za]
          simp }
    rw [fframes, tmode, List.singleton_append, ← cframes, ← cmode]
  · split
    · rename_i h
      exact g.input.counts o (List.isPrefixOf_iff_prefix.mp h)
    · rfl
  · exact
      { copies := fun i cl hi => by
          obtain ⟨present, same⟩ := g.input.copies i cl hi
          exact ⟨present.trans (Segments.copyExists zVaried i).symm, fun d => below_of same d⟩
        ahead := fun i e a le he k hr away cmp => g.input.places i e a le he k hr away
          fun o fr present => absurd (objs o (by rw [fr] at cmp; exact cmp)).1 present
        untouched := fun _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩
        written := fun _ _ _ _ i e _ le he => by
          have beyond : b.start.trace[i]? = none := Array.getElem?_eq_none le
          exact absurd (beyond.symm.trans he) (by simp)
        fresh := fun x zx =>
          ⟨(objs x zx).2.trans (objs x zx).1.symm, (walkQ x zx).trans (walkStart x zx).symm⟩
        older := ⟨olderVaried, olderQ⟩
        words := fun _ _ _ => rfl
        observed := fun _ _ _ _ _ _ _ => rfl }

end Kernel
