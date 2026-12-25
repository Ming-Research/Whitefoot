import Whitefoot.ConcurrencyProof.MemberObjectPlaces
import Whitefoot.ConcurrencyProof.FrameStep

/-! # How a step changes an object's record and roots (#1599)

The shared statements are `ObjectRootSteps`, `AbsentRootsEmpty`,
`JoinChildrenFresh` and (#1643) `AbsentStateRootsEmpty` in `ConcurrencyLemmas.lean`.

The one-step law of `MemberObjectPlaces.lean` (`StepLaw`, `Change`) says how
a step changes an object's record and its frozen and word roots. From it
`ObjectRootSteps` follows; carried along a path, with the fact that an
object that has no record has no root, it gives `AbsentRootsEmpty`.

An object's identity names the origin that created it, and a step creates
an object only under the origin of the strand that takes it
(`Change.born`). An origin is reserved when each edge of it names a child
its parent has started (`Lineage.Reserved`), and the machine keeps the
origins of its strands and frames reserved (`FrameStep.Inv`). So the
origin of an object that has a record is reserved, and a child's subtree,
whose origins extend an edge the starter has not yet started at the launch,
holds no object at the launch. A replayed sibling takes steps only under
its own origin, which no other sibling's origin extends, so the cuts before
a child's turn hold none either.
-/

namespace Kernel
namespace ObjectPlaces

variable {C P Q : Type} [Code C P] {c : C}

theorem life_none (m : Machine P) (o : ObjId) : Machine.life m o = none ↔ m.obj? o = none := by
  unfold Machine.life
  rcases m.obj? o with _ | ob <;> simp

theorem dead_iff (m : Machine P) (o : ObjId) :
    (m.obj? o).all Obj.live = false ↔ Machine.life m o = some false := by
  unfold Machine.life
  rcases m.obj? o with _ | ob <;> simp

/-- No object with no record has a frozen root or a word. -/
def RootsEmpty (m : Machine P) : Prop :=
  ∀ o : ObjId, Machine.life m o = none →
    m.store.root? (.frozen o) = none ∧ m.store.root? (.word o) = none

theorem emptyStart (c : C) : RootsEmpty (Machine.start c : Machine P) := by
  intro o _
  exact ⟨Machine.start_root?_none (fun x h => by cases h),
    Machine.start_root?_none (fun x h => by cases h)⟩

theorem validStep (law : StepLaw c) {env : Env} {m n : Machine P} {src : StepSource}
    {o : ObjId} {r : Root} (ok : Valid o r m) (step : stepAt c env m src = some n) :
    Valid o r n :=
  (stepSplit step).elim (fun h => (law ok h).valid) (fun q => (q ok).valid ok)

/-- A step keeps an object's root empty while the object has no record. -/
theorem emptyOne (law : StepLaw c) {env : Env} {m n : Machine P} {src : StepSource}
    {o : ObjId} {r : Root} (ok : Valid o r m) (e : Machine.life m o = none → m.store.root? r = none)
    (step : stepAt c env m src = some n) (hn : Machine.life n o = none) : n.store.root? r = none := by
  rcases stepSplit step with strand | quiet
  · have ch := law ok strand
    have absent : Machine.life m o = none := by
      refine Classical.byContradiction fun h => ?_
      exact ch.stays h hn
    exact ch.empty absent (e absent) hn
  · have q := quiet ok
    rw [q.live] at hn
    rw [q.root]
    exact e hn

theorem emptyAlong (law : StepLaw c) {env : Env} {u v : Machine P}
    (ok : ∀ o r, Target o r → Valid o r u) (e : RootsEmpty u)
    (path : Reaches c env u v) : RootsEmpty v := by
  induction path with
  | refl => exact e
  | step m m' m'' src step _ ih =>
    refine ih (fun o r t => validStep law (ok o r t) step) ?_
    intro o hn
    exact ⟨emptyOne law (ok o (.frozen o) (Or.inl rfl)) (fun h => (e o h).1) step hn,
      emptyOne law (ok o (.word o) (Or.inr rfl)) (fun h => (e o h).2) step hn⟩

/-- At every machine an execution reaches, an object with no record has empty
roots, and the one-step law applies to every object's roots. -/
theorem reachedFacts (law : StepLaw c) {env : Env} {u : Machine P}
    (path : Reaches c env (Machine.start c) u) :
    RootsEmpty u ∧ ∀ o r, Target o r → Valid o r u :=
  ⟨emptyAlong law (fun _ _ t => initial c t) (emptyStart c) path,
    fun _ _ t => (along law (initial c t) path).1⟩

/-- How one step can change an object's record, frozen root and word, and
an object's creation [EXEC-2, SHARE-1, SHARE-3]. -/
theorem objectRootStepsOf : ObjectRootSteps := by
  intro C P _ c env env' a m m' src o reached before step
  have law : StepLaw (P := P) c := stepLaw c
  obtain ⟨eA, okA⟩ := reachedFacts law reached
  have okM : ∀ o r, Target o r → Valid o r m := fun o r t => (along law (okA o r t) before).1
  have eM : RootsEmpty m := emptyAlong law okA eA before
  have ok1 := okM o (.frozen o) (Or.inl rfl)
  have ok2 := okM o (.word o) (Or.inr rfl)
  rcases stepSplit step with strand | quiet
  · have c1 := law ok1 strand
    have c2 := law ok2 strand
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => (life_ne m' o).mp (c1.stays ((life_ne m o).mpr h))
    · exact fun h => (dead_iff m' o).mpr (c1.dead ((dead_iff m o).mp h))
    · intro absent present
      have a1 := (life_none m o).mpr absent
      have a2 := (life_ne m' o).mpr present
      exact ⟨c1.born a1 a2, c1.made a1 a2⟩
    · intro diff
      by_cases hm : Machine.life m o = none
      · exact .inl ⟨(life_none m o).mp hm, fun h0 => diff
          ((eM o hm).1.trans (c1.empty hm (eM o hm).1 ((life_none m' o).mpr h0)).symm)⟩
      · right
        rcases c1.changed diff with ⟨absent, _⟩ | dead | ⟨rootEq, _⟩
        · exact (hm absent).elim
        · exact (dead_iff m' o).mpr dead
        · cases rootEq
    · intro diff
      by_cases hm : Machine.life m o = none
      · exact .inl ⟨(life_none m o).mp hm, fun h0 => diff
          ((eM o hm).2.trans (c2.empty hm (eM o hm).2 ((life_none m' o).mpr h0)).symm)⟩
      · by_cases hd : Machine.life m' o = some false
        · exact .inr (.inl ((dead_iff m' o).mpr hd))
        · obtain ⟨b, ⟨e, mem, kind⟩, root, k⟩ := c2.wrote rfl diff hm hd
          refine .inr (.inr ⟨e, mem, b, kind, ?_, root⟩)
          unfold Access.writes
          rw [k]
          decide
  · have q1 := quiet ok1
    have q2 := quiet ok2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => (life_ne m' o).mp (by rw [q1.live]; exact (life_ne m o).mpr h)
    · exact fun h => (dead_iff m' o).mpr (by rw [q1.live]; exact (dead_iff m o).mp h)
    · intro absent present
      exact ((life_ne m' o).mpr present
        (q1.live.trans ((life_none m o).mpr absent))).elim
    · exact fun diff => (diff q1.root.symm).elim
    · exact fun diff => (diff q2.root.symm).elim

/-- An object with no record has an empty frozen root and an empty word,
at every machine an execution passes through and on a member's run alone
from its actual launch [EXEC-2]. -/
theorem absentRootsEmptyOf : AbsentRootsEmpty := by
  intro C P Q _ c env J V den T m facts o
  have law : StepLaw (P := P) c := stepLaw c
  refine ⟨fun u hu hn => ?_, fun y k start hs u path hn => ?_⟩
  · obtain ⟨hu1, _⟩ := hu
    exact (reachedFacts law hu1).1 o ((life_none u o).mpr hn)
  · obtain ⟨before, s, reach, step, _⟩ := hs
    have toStart : Reaches c env (Machine.start c) start :=
      Reaches.append reach (.step _ _ _ (.strand s) step (.refl _))
    obtain ⟨eS, okS⟩ := reachedFacts law toStart
    exact (emptyAlong law okS eS (StepsAlone.reaches path)) o ((life_none u o).mpr hn)

/-! ## An object with no record has no state root

A shared object's state is written only under an object a strand holds, and a
strand holds and begins an atomic statement only on an object that has a
record (`HeldAway` in `MemberObjectPlaces.lean`). So while an object has no
record no step writes its state root except the creation that gives it the
record, and the state root stays empty, exactly as the frozen root and the word
do. The invariant below holds of every machine an execution reaches, for the
frozen root of the object, which keeps the object's record from disappearing,
and, while the object has no record, for its state root. -/

/-- The object's record stays once it exists (the frozen root's law), and
while the object has no record the state root is tracked and empty. -/
def StateInv (o : ObjId) (m : Machine P) : Prop :=
  Valid o (.frozen o) m ∧
    (Machine.life m o = none → ValidAny o (.state o) m ∧ m.store.root? (.state o) = none)

theorem stateStart (c : C) (o : ObjId) : StateInv o (Machine.start c : Machine P) :=
  ⟨initial c (Or.inl rfl), fun _ => ⟨initialAny c (Or.inr rfl),
    Machine.start_root?_none (fun x h => by cases h)⟩⟩

theorem stateStep (law : StepLaw c) {env : Env} {m n : Machine P} {src : StepSource}
    {o : ObjId} (inv : StateInv o m) (step : stepAt c env m src = some n) : StateInv o n := by
  obtain ⟨okF, e⟩ := inv
  refine ⟨validStep law okF step, fun hn => ?_⟩
  have absent : Machine.life m o = none := by
    refine Classical.byContradiction fun h => ?_
    rcases stepSplit step with strand | quiet
    · exact (law okF strand).stays h hn
    · have same := (quiet okF).live
      rw [same] at hn
      exact h hn
  obtain ⟨okS, root⟩ := e absent
  rcases stepCasesAny okS (fun x hx => by cases hx; exact absent) step with strand | quiet
  · have ch := stateStepLaw c okS absent strand
    exact ⟨ch.valid, ch.empty absent root hn⟩
  · exact ⟨quiet.validAny okS, by rw [quiet.root]; exact root⟩

theorem stateAlong (law : StepLaw c) {env : Env} {u v : Machine P} {o : ObjId}
    (inv : StateInv o u) (path : Reaches c env u v) : StateInv o v := by
  induction path with
  | refl => exact inv
  | step m m' m'' src step _ ih => exact ih (stateStep law inv step)

theorem reachedState (law : StepLaw c) {env : Env} {u : Machine P} {o : ObjId}
    (path : Reaches c env (Machine.start c) u) : StateInv o u :=
  stateAlong law (stateStart c o) path

/-- An object with no record has no state root, at every machine an
execution passes through and on a member's run alone from its actual launch
[EXEC-2]. -/
theorem absentStateRootsEmptyOf : AbsentStateRootsEmpty := by
  intro C P Q _ c env J V den T m facts o
  have law : StepLaw (P := P) c := stepLaw c
  refine ⟨fun u hu hn => ?_, fun y k start hs u path hn => ?_⟩
  · obtain ⟨hu1, _⟩ := hu
    exact ((reachedState (o := o) law hu1).2 ((life_none u o).mpr hn)).2
  · obtain ⟨before, s, reach, step, _⟩ := hs
    have toStart : Reaches c env (Machine.start c) start :=
      Reaches.append reach (.step _ _ _ (.strand s) step (.refl _))
    exact ((stateAlong law (reachedState (o := o) law toStart) (StepsAlone.reaches path)).2
      ((life_none u o).mpr hn)).2

/-! ## Objects of a child's subtree before its turn -/

theorem strandOf {env : Env} {m n : Machine P} {s : StrandId}
    (h : stepBy c env m s = some n) : ∃ x, m.strand? s = some x := by
  obtain ⟨n', e, move⟩ := stepBy_next h
  obtain ⟨_, ⟨st, lookup, _⟩, _⟩ := stepStrand_next_shape move
  exact ⟨st, lookup⟩

/-- The origin that created an object that has a record is reserved. -/
def Res (m : Machine P) (o : ObjId) : Prop := Machine.life m o ≠ none → Lineage.Reserved m o.1

theorem resStep (law : StepLaw c) {env : Env} {m n : Machine P} {src : StepSource} {o : ObjId}
    (inv : FrameStep.Inv m) (ok : Valid o (.frozen o) m) (res : Res m o)
    (step : stepAt c env m src = some n) : Res n o := by
  have rel := FrameStep.stepAt_rel inv step
  have grow : ∀ y, (m.counts y).started ≤ (n.counts y).started := fun y => (rel.grow y).2
  intro present
  by_cases old : Machine.life m o = none
  · rcases stepSplit step with strand | quiet
    · have born := (law ok strand).born old present
      obtain ⟨x, hx⟩ := strandOf strand
      rw [born]
      exact FrameStep.reservedGrow (inv.origin hx) grow
    · exact ((present ((quiet ok).live.trans old)).elim)
  · exact FrameStep.reservedGrow (res old) grow

theorem resAlong (law : StepLaw c) {env : Env} {u v : Machine P} {o : ObjId}
    (inv : FrameStep.Inv u) (ok : Valid o (.frozen o) u) (res : Res u o)
    (path : Reaches c env u v) :
    FrameStep.Inv v ∧ Valid o (.frozen o) v ∧ Res v o := by
  induction path with
  | refl => exact ⟨inv, ok, res⟩
  | step m m' m'' src step _ ih =>
    exact ih (FrameStep.stepAt_rel inv step).now (validStep law ok step)
      (resStep law inv ok res step)

theorem reachedRes (law : StepLaw c) {env : Env} {u : Machine P} {o : ObjId}
    (path : Reaches c env (Machine.start c) u) :
    FrameStep.Inv u ∧ Valid o (.frozen o) u ∧ Res u o :=
  resAlong law (FrameStep.inv_start c) (initial c (Or.inl rfl)) (fun h => (h rfl).elim) path

/-- An object whose creating origin has more than `base` edges' worth of
children not yet started has no record. -/
theorem noneOfUnreserved {u : Machine P} {o : ObjId} (res : Res u o) {origin : StrandId}
    {base : Nat} (pre : origin ++ [base] <+: o.1) (le : (u.counts origin).started ≤ base) :
    Machine.life u o = none := by
  refine Classical.byContradiction fun h => ?_
  have := res h origin base pre
  omega

/-- A strand alone takes only steps whose origin is not the object's creator,
so an object with no record stays without one. -/
theorem aloneNone (law : StepLaw c) {env : Env} {y : StrandId} {inside : Machine P → Prop}
    {o : ObjId} {u v : Machine P} (ok : Valid o (.frozen o) u) (absent : Machine.life u o = none)
    (blocked : ∀ w, inside w → o.1 ≠ w.originOf y)
    (path : StepsAlone c env y inside u v) : Machine.life v o = none := by
  induction path with
  | refl => exact absent
  | step a a' a'' go move _ ih =>
    have ch := law ok move
    refine ih ch.valid ?_
    refine Classical.byContradiction fun h => ?_
    exact blocked a go (ch.born absent h)

theorem sameGeneration {z z' w origin : StrandId} {a b : Nat}
    (hz : z = origin ++ [a]) (hz' : z' = origin ++ [b]) (pz : z <+: w) (pz' : z' <+: w) :
    z = z' := by
  have le : z.length ≤ z'.length := by simp [hz, hz']
  exact Lineage.equal (Lineage.shorter pz pz' le) (by simp [hz, hz'])

/-- The strands of a launch are the next children of the starter's origin. -/
theorem launchIds {b : MemberSite P} {ids : List StrandId} {n after : Machine P}
    (launch : JoinLaunch b ids n after) {z : StrandId} (hz : z ∈ ids) :
    ∃ j, j < ids.length ∧
      z = b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
  have lt : j < ids.length := (List.getElem?_eq_some_iff.mp hj).1
  have lt' : j < b.entries.length := launch.size ▸ lt
  obtain ⟨⟨entry, args⟩, he⟩ : ∃ p, b.entries[j]? = some p :=
    ⟨b.entries[j], List.getElem?_eq_getElem lt'⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hall⟩ := launch.stack
  exact ⟨j, lt, (hall j z entry args hj he).1⟩

/-- No object of a child's subtree exists at the actual launch, nor at a cut
of the replay before the child's turn. -/
theorem joinChildrenFreshOf : JoinChildrenFresh := by
  intro C P Q _ c env J V den T m y k st b ids n start after next t inputs z hz o hzo
  have law : StepLaw (P := P) c := stepLaw c
  obtain ⟨j, hj, zeq⟩ := launchIds inputs.launched hz
  obtain ⟨reach, present, _, _, ⟨fs, frames⟩, _, _, step, _⟩ := inputs.ready.wait.launch
  have horig : b.before.originOf b.starter.id = b.frame.origin := by
    simp [Machine.originOf, present, Strand.origin, frames]
  have zpre : b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] <+: o.1 := by
    rw [← zeq]; exact hzo
  -- At the actual launch: before it the origin has not started the child.
  obtain ⟨invB, okB, resB⟩ := reachedRes law (o := o) reach
  have lifeB : Machine.life b.before o = none := noneOfUnreserved resB zpre (Nat.le_add_right _ _)
  have startNone : Machine.life b.start o = none := by
    refine Classical.byContradiction fun h => ?_
    have born := (law okB step).born lifeB h
    rw [horig] at born
    have hl := Lineage.lengthLe zpre
    rw [born, List.length_append, List.length_singleton] at hl
    omega
  -- At the first cut: the isolated run keeps the starter's counts.
  obtain ⟨before0, s0, reach0, step0, _, _, _, _⟩ := inputs.paused.birth
  have toStart : Reaches c env (Machine.start c) start :=
    Reaches.append reach0 (.step _ _ _ (.strand s0) step0 (.refl _))
  obtain ⟨inv1, ok1, res1⟩ := reachedRes law (o := o) toStart
  obtain ⟨invN, okN, resN⟩ :=
    resAlong law inv1 ok1 res1 (StepsAlone.reaches inputs.paused.alone)
  have hy : y <+: b.frame.origin := by
    have := okB.origin b.starter.id
    rw [horig, inputs.paused.id] at this
    exact this
  have hcnt : n.counts b.frame.origin = b.before.counts b.frame.origin :=
    (inputs.paused.counts _ hy).symm
  have lifeN : Machine.life n o = none :=
    noneOfUnreserved resN zpre (by rw [hcnt]; exact Nat.le_add_right _ _)
  obtain ⟨xN, hxN⟩ := strandOf inputs.launch
  have afterNone : Machine.life after o = none := by
    refine Classical.byContradiction fun h => ?_
    have born := (law okN inputs.launch).born lifeN h
    have fresh : Lineage.Fresh b.frame.origin (n.counts b.frame.origin).started (j + 1) z :=
      ⟨j, Nat.lt_succ_self j, by rw [zeq, hcnt]⟩
    exact Lineage.Reserved.excludes (invN.origin hxN) fresh (by rw [← born]; exact hzo)
  have pathAfter : Reaches c env.solo n after := .step _ _ _ (.strand y) inputs.launch (.refl _)
  have invA := FrameStep.inv_reaches pathAfter invN
  have okA := (along law okN pathAfter).1
  -- The later cuts: each replayed sibling takes steps under its own origin.
  have main : ∀ done rest q, JoinPrefix c env T m st b ids after done rest q →
      FrameStep.Inv q ∧ Valid o (.frozen o) q ∧ done ++ rest = ids ∧
        (z ∈ rest → Machine.life q o = none) := by
    intro done rest q pre
    induction pre with
    | launch => exact ⟨invA, okA, by simp, fun _ => afterNone⟩
    | extend done rest z' q child key u varied v current frames out prev pos inp con rep link ih =>
      obtain ⟨invQ, okQ, hdone, hlife⟩ := ih
      have nd : (done ++ z' :: rest).Nodup := by
        rw [hdone]; exact inputs.launched.distinct
      have nd2 : (z' :: rest).Nodup := List.Nodup.sublist (List.sublist_append_right _ _) nd
      have hz' : z' ∈ ids := by
        rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨j', _, z'eq⟩ := launchIds inputs.launched hz'
      refine ⟨FrameStep.inv_reaches (StepsAlone.reaches rep.path) invQ,
        (along law okQ (StepsAlone.reaches rep.path)).1, ?_, ?_⟩
      · rw [List.append_assoc, List.singleton_append]; exact hdone
      · intro zr
        refine aloneNone law okQ (hlife (List.mem_cons_of_mem _ zr)) ?_ rep.path
        intro w hw eq
        have hw' : z' <+: o.1 := by rw [eq]; exact hw
        have same := sameGeneration zeq z'eq hzo hw'
        exact (List.nodup_cons.mp nd2).1 (by rw [← same]; exact zr)
  refine ⟨(life_none _ _).mp startNone, ?_⟩
  intro done rest q pre zr
  exact (life_none _ _).mp ((main done rest q pre).2.2.2 zr)

/-- An event of the steps from one machine to another is recorded at an index of the later
trace from the earlier trace's length on. -/
theorem mem_stepEvents {m m' : Machine P} {e : Event} (h : e ∈ stepEvents m m') :
    ∃ i, m.trace.size ≤ i ∧ m'.trace[i]? = some e := by
  unfold stepEvents at h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  refine ⟨m.trace.size + j, Nat.le_add_right _ _, ?_⟩
  rw [List.getElem?_drop] at hj
  simpa only [Array.getElem?_toList] using hj

end ObjectPlaces

/-- #1599. How one step can change an object's record, frozen root and
word, its creation, death and the later release of its root, and a claim. -/
theorem objectRootSteps : ObjectRootSteps := ObjectPlaces.objectRootStepsOf

/-- #1599. An object with no record has empty roots on actual paths and on a
member's run alone. -/
theorem absentRootsEmpty : AbsentRootsEmpty := ObjectPlaces.absentRootsEmptyOf

/-- #1599. No object of a child's subtree exists at the launch or at a cut
before its turn. -/
theorem joinChildrenFresh : JoinChildrenFresh := ObjectPlaces.joinChildrenFreshOf

/-- #1643. An object with no record has no state root, at every machine an
execution passes through and on a member's run alone. -/
theorem absentStateRootsEmpty : AbsentStateRootsEmpty := ObjectPlaces.absentStateRootsEmptyOf

end Kernel
