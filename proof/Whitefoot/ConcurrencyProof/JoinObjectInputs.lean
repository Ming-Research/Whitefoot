import Whitefoot.ConcurrencyProof.ChildObjectEvents
import Whitefoot.ConcurrencyProof.ObjectEvents

/-! # The frozen and word inputs of a later child (#1600)

The shared statement is `JoinObjectInputsHold` in `ConcurrencyLemmas.lean`:
at the cut `q` before a child `z`'s turn, the frozen values and words that
`z`'s isolated return accesses hold the contents they hold at the actual
launch.

The accesses of the return, apart from the consumption by which an object's
release takes its root, are of three kinds (`ChildEvents.childObjectEvents`):
a frozen value or a word born in `z`'s subtree, a read of a frozen value that
lives where it is read, or the write that creates an object.

* An object born in `z`'s subtree has no record at the launch and at the
  cut, so both roots are empty.
* A frozen value older than `z`'s subtree keeps its root while it lives
  (`frozenRootKept`). The replay lives to read it (`LivesInReplay`), which
  gives that it lives at the cut. If it existed when the starter was born, its
  root is the one it had then. If the starter's own run created it, the
  starter's position at the pause compares the actual and the isolated runs
  at it (`MemberPosition.control`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace JoinObjects

open ReplaySides

variable {C P : Type} [Code C P] {c : C}

/-! ## An object's record along a path -/

/-- A dead object stays dead. -/
theorem deadFwd (roots : ObjectRootSteps) {env env' : Env} {a m n : Machine P} {o : ObjId}
    (reach : Reaches c env (Machine.start c) a) (past : Reaches c env' a m)
    (path : Reaches c env' m n) (dead : (m.obj? o).all Obj.live = false) :
    (n.obj? o).all Obj.live = false := by
  revert past dead
  induction path with
  | refl => exact fun _ h => h
  | step u v w src step rest ih =>
    intro past dead
    exact ih (ObjectPlaces.appendPath past (.step _ _ _ src step (.refl _)))
      ((roots C P c env env' a u v src o reach past step).2.1 dead)

/-- An object that is not dead later was not dead before. -/
theorem liveBack (roots : ObjectRootSteps) {env env' : Env} {a m n : Machine P} {o : ObjId}
    (reach : Reaches c env (Machine.start c) a) (past : Reaches c env' a m)
    (path : Reaches c env' m n) (later : (n.obj? o).all Obj.live = true) :
    (m.obj? o).all Obj.live = true := by
  refine Classical.byContradiction fun h => ?_
  have dead : (m.obj? o).all Obj.live = false := by simpa using h
  have := deadFwd roots reach past path dead
  rw [this] at later
  exact absurd later (by decide)

/-- An object that has a record keeps it. -/
theorem presentFwd (roots : ObjectRootSteps) {env env' : Env} {a m n : Machine P} {o : ObjId}
    (reach : Reaches c env (Machine.start c) a) (past : Reaches c env' a m)
    (path : Reaches c env' m n) (present : m.obj? o ≠ none) : n.obj? o ≠ none := by
  revert past present
  induction path with
  | refl => exact fun _ h => h
  | step u v w src step rest ih =>
    intro past present
    exact ih (ObjectPlaces.appendPath past (.step _ _ _ src step (.refl _)))
      ((roots C P c env env' a u v src o reach past step).1 present)

/-- An object with no record at one machine of a strand's run alone and a
record at a later one is born at a step of the run, by the strand's origin. -/
theorem bornAlong (roots : ObjectRootSteps) {env env' : Env} {a : Machine P}
    (reach : Reaches c env (Machine.start c) a) {s : StrandId} {inside : Machine P → Prop}
    {m n : Machine P} {o : ObjId} (past : Reaches c env' a m)
    (path : StepsAlone c env' s inside m n) (absent : m.obj? o = none)
    (present : n.obj? o ≠ none) :
    ∃ w, Reaches c env' m w ∧ inside w ∧ o.1 = w.originOf s := by
  revert past absent present
  induction path with
  | refl => exact fun _ absent present => absurd absent present
  | step u v w here move rest ih =>
    intro past absent present
    have step : stepAt c env' u (.strand s) = some v := move
    have past' := ObjectPlaces.appendPath past (.step _ _ _ (.strand s) step (.refl _))
    by_cases hv : v.obj? o = none
    · obtain ⟨x, hx, hin, ho⟩ := ih past' hv present
      exact ⟨x, .step _ _ _ (.strand s) step hx, hin, ho⟩
    · have born := (roots C P c env env' a u v (.strand s) o reach past step).2.2.1 absent hv
      exact ⟨u, .refl _, here, born.1⟩

/-- An object has a record exactly when its index is below its origin's
creation count, at a machine reached from one the execution reaches. -/
theorem lifeIndex {env env' : Env} {a m : Machine P}
    (reach : Reaches c env (Machine.start c) a) (path : Reaches c env' a m) (o : ObjId) :
    m.obj? o ≠ none ↔ o.2 < (m.counts o.1).creations := by
  have law : ObjectPlaces.StepLaw (P := P) c := ObjectPlaces.stepLaw c
  have oka := (ObjectPlaces.along law (ObjectPlaces.initial (P := P) c (o := o) (r := .frozen o)
    (Or.inl rfl)) reach).1
  have okm := (ObjectPlaces.along law oka path).1
  constructor
  · intro h
    exact okm.bound ((ObjectPlaces.life_ne m o).mpr h)
  · intro lt h
    have le := okm.unborn ((ObjectPlaces.life_none m o).mpr h)
    exact absurd lt (Nat.not_lt.mpr le)

/-! ## The cut of a replay -/

section Cut

variable {env : Env} {T : Place → Owned → Prop} {m : Machine P} {st : Strand P} {b : MemberSite P}
  {ids : List StrandId} {after : Machine P}

/-- The children still to replay are the launch's. -/
theorem cutIds {done rest : List StrandId} {q : Machine P}
    (pre : JoinPrefix c env T m st b ids after done rest q) : ∀ x ∈ rest, x ∈ ids := by
  induction pre with
  | launch => exact fun x hx => hx
  | extend done rest z q child key u varied v current frames out prev position input
      contribution replayed link ih =>
    exact fun x hx => ih x (List.mem_cons_of_mem _ hx)

/-- The starter's run alone from the isolated launch to the cut. -/
theorem cutAlone {done rest : List StrandId} {q : Machine P}
    (pre : JoinPrefix c env T m st b ids after done rest q) :
    StepsAlone c env.solo b.starter.id (fun _ => True) after q := by
  induction pre with
  | launch => exact .refl _
  | extend done rest z q child key u varied v current frames out prev position input
      contribution replayed link ih =>
    exact ih.trans (loosen replayed.path)

end Cut

/-- A root that is no ordinary root is a frozen value's or a word's. -/
theorem nonOrdinary {r : Root} (h : ¬ OrdinaryRoot r) : ∃ o, r = Root.frozen o ∨ r = Root.word o := by
  cases r with
  | frozen o => exact ⟨o, Or.inl rfl⟩
  | word o => exact ⟨o, Or.inr rfl⟩
  | binding act name => exact absurd trivial h
  | state o => exact absurd trivial h
  | constant name => exact absurd trivial h

end JoinObjects

open JoinObjects ReplaySides

/-- (#1600) At every cut of the replay, the next child's frozen and word
inputs agree with the actual launch's. -/
theorem joinObjectInputsHold : JoinObjectInputsHold := by
  intro roots empty fresh _ _ C P Q inst c env J V den T m y k st b ids n start after next t ctx
    done z rest q pre child key u position _
  unfold JoinObjectInput
  intro i e a le he kind hrel nonord lives
  obtain ⟨o, hroot⟩ := nonOrdinary nonord
  -- the launch
  have occ : b.Occurs c env m := ctx.ready.wait.launch
  have live : m.ended = none := ctx.ready.live
  have same : b.starter.id = y := ctx.paused.id
  have hz : z ∈ ids := cutIds pre z (by simp)
  obtain ⟨_, key', _, born, freshKey, _⟩ := ctx.ready.wait.children z hz
  have starts : b.Starts z key' := JoinProtection.startsAt ctx.ready.wait born freshKey
  have empty0 : ∀ t', b.start.strand? z = some t' → t'.pending = [] :=
    fun t' h => Launch.childEmpty ctx.ready.wait ctx.paused hz h
  have events := ChildEvents.childObjectEvents ctx.facts occ starts live empty0 position.alone
    i e a o le he kind hrel hroot
  have occ2 := occ
  obtain ⟨reachB, _, _, _, _, _, _, launchStep, launchRest⟩ := occ2
  have launchReach : Reaches c env b.before b.start :=
    .step _ _ _ (.strand b.starter.id) launchStep (.refl _)
  have reachStart : Reaches c env (Machine.start c) b.start := Lineage.append reachB launchReach
  -- the starter's run alone from its birth to the cut
  obtain ⟨before, s, reached, birthStep, suffix, absent, mem, taken⟩ := ctx.paused.birth
  have toStart : Reaches c env (Machine.start c) start :=
    Lineage.append reached (.step _ _ _ (.strand s) birthStep (.refl _))
  have birth : MemberStart c env m y k start :=
    ⟨before, s, reached, birthStep, Lineage.append suffix (.step _ _ _ (.strand b.starter.id)
      launchStep launchRest), absent, mem, taken⟩
  have afterQ : StepsAlone c env.solo y (fun _ => True) after q := by
    have a2 := cutAlone pre
    rw [same] at a2
    exact a2
  have toCut : StepsAlone c env.solo y (fun _ => True) start q :=
    (ctx.paused.alone.trans (.step _ _ _ trivial ctx.launch (.refl _))).trans afterQ
  have nToQ : Reaches c env.solo n q := .step _ _ _ (.strand y) ctx.launch afterQ.reaches
  by_cases hzo : z <+: o.1
  · -- an object born in the child's subtree has no record, so its roots are empty
    obtain ⟨absStart, absCut⟩ := fresh C P Q c env J V den T m y k st b ids n start after next t ctx
      z hz o hzo
    have absQ : q.obj? o = none := absCut done (z :: rest) q pre (by simp)
    have rs := (empty C P Q c env J V den T m ctx.facts o).1 b.start ⟨reachStart, launchRest⟩ absStart
    have rq := (empty C P Q c env J V den T m ctx.facts o).2 y k start birth q toCut absQ
    have eq : q.store.root? a.place.root = b.start.store.root? a.place.root := by
      rcases hroot with h | h <;> rw [h]
      · rw [rq.1, rs.1]
      · rw [rq.2, rs.2]
    exact agreesRoot hroot eq
  · rcases events with h | ⟨_, hfrozen, xi, pxi, ob, hob, hlive⟩
    · exact absurd h hzo
    · -- a frozen value older than the child's subtree, read where it lives
      have presStart : b.start.obj? o ≠ none := by
        refine Classical.byContradiction fun hn => ?_
        have hn' : b.start.obj? o = none := by simpa using hn
        have pres : xi.obj? o ≠ none := by rw [hob]; simp
        obtain ⟨w, hw, _, ho⟩ := bornAlong roots reachStart (.refl _) pxi hn' pres
        apply hzo
        rw [ho]
        exact ObjectPlaces.originAlong reachStart hw z
      obtain ⟨w, pw, ob2, hob2, hlive2⟩ := lives o hfrozen presStart
      have presQ : q.obj? o ≠ none := by
        refine Classical.byContradiction fun hn => ?_
        have hn' : q.obj? o = none := by simpa using hn
        have pres : w.obj? o ≠ none := by rw [hob2]; simp
        obtain ⟨w', _, hin, ho⟩ := bornAlong roots toStart toCut.reaches pw hn' pres
        apply hzo
        rw [ho]
        exact hin
      have liveQ : (q.obj? o).all Obj.live = true :=
        liveBack roots toStart toCut.reaches pw.reaches (by rw [hob2]; simp [hlive2])
      have liveStart : (b.start.obj? o).all Obj.live = true :=
        liveBack roots reachStart (.refl _) pxi.reaches (by rw [hob]; simp [hlive])
      have hq : q.store.root? (.frozen o) = b.start.store.root? (.frozen o) := by
        by_cases hs : start.obj? o = none
        · -- the starter's own run made it: compare its actual and isolated runs at the pause
          have own : y <+: o.1 := by
            obtain ⟨w', hw', _, ho⟩ := bornAlong roots toStart (.refl _) toCut hs presQ
            rw [ho]
            exact ObjectPlaces.originAlong toStart hw' y
          have presBefore : b.before.obj? o ≠ none := fun h =>
            presStart (((ObjectPlaces.launchKeeps occ).1 o).mpr h)
          have liveBefore : (b.before.obj? o).all Obj.live = true :=
            liveBack roots reachB (.refl _) launchReach liveStart
          have presN : n.obj? o ≠ none := by
            have lb := (lifeIndex (env' := env) reachB (.refl _) o).mp presBefore
            have eqc := ctx.paused.counts o.1 own
            exact (lifeIndex (env' := env.solo) toStart ctx.paused.alone.reaches o).mpr
              (by rw [← eqc]; exact lb)
          have liveN : (n.obj? o).all Obj.live = true :=
            liveBack roots toStart ctx.paused.alone.reaches nToQ liveQ
          have outside : OutsidePreserves c env start b.before y ⟨.frozen o, []⟩ := by
            intro u' v' src hu step' hv out
            refine agreesRoot (o := o) (Or.inl rfl) ?_
            refine Classical.byContradiction fun ne => ?_
            have law := roots C P c env env start u' v' src o toStart hu step'
            rcases law.2.2.2.1 ne with ⟨hab, hpr⟩ | dead
            · have bornAt := law.2.2.1 hab hpr
              exact out (by rw [← bornAt.1]; exact own)
            · have past : Reaches c env start v' :=
                ObjectPlaces.appendPath hu (.step _ _ _ src step' (.refl _))
              have gone := deadFwd roots toStart past hv dead
              rw [gone] at liveBefore
              exact absurd liveBefore (by decide)
          obtain ⟨t', ht', _, agree⟩ := ctx.paused.control
          have pa : PlaceAgrees b.before.store n.store ⟨.frozen o, []⟩ :=
            agree ⟨.frozen o, []⟩ ⟨liveBefore, liveN⟩ outside
          have r1 : b.start.store.root? (.frozen o) = b.before.store.root? (.frozen o) :=
            frozenRootKept C P c env env b.before b.before b.start o reachB (.refl _)
              launchReach presBefore liveStart
          have r2 : b.before.store.root? (.frozen o) = n.store.root? (.frozen o) := by
            simpa [Store.get?] using pa.2 ⟨.frozen o, []⟩ (by simp [Place.covers])
          have r3 : q.store.root? (.frozen o) = n.store.root? (.frozen o) :=
            frozenRootKept C P c env env.solo start n q o toStart ctx.paused.alone.reaches nToQ
              presN liveQ
          rw [r3, r1, r2]
        · -- it existed when the starter was born
          have s1 := frozenRootKept C P c env env start start b.start o toStart (.refl _)
            (Lineage.append suffix launchReach) hs liveStart
          have s2 := frozenRootKept C P c env env.solo start start q o toStart (.refl _)
            toCut.reaches hs liveQ
          rw [s1, s2]
      exact agreesRoot (Or.inl hfrozen) (by rw [hfrozen]; exact hq)

end Kernel
