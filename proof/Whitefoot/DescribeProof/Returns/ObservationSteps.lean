import Whitefoot.DescribeProof.Returns.ObservationInterval

/-!
# Descriptor contents throughout a call

The address follows from exclusion of ancestor writes. For contents,
compare every actual event, including writes from host production.
-/

namespace Kernel.ReferentVersions

open CallWrites FrameStep

variable {C P T : Type} [Code C P] [DecidableEq T] {R : Realized C P T}
  {w : Ongoing R} {c : Place} {b : T} {j : Nat} {m n : Machine P}

omit [Code C P] [DecidableEq T] in
private theorem get_after_edits {s t : Store} {p : Place} {S : Place → Option Held → Prop}
    (edits : Edits S p.root s t) (off : ∀ q v, S q v → q.overlaps p = false) :
    t.get? p = s.get? p := by
  induction edits with
  | refl => rfl
  | put _ here _ put ih => exact (get?_put_apart put (off _ _ here)).trans ih
  | same _ eq ih => exact (get?_of_root eq).trans ih

private theorem SupportWindow.contents {x : StrandId} {new : List Event}
    (h : SupportWindow w c j b) (during : w.At m) (reach : R.Reached m)
    (live : m.ended = none) (history : R.AgreedRun m)
    (addr : RowEdit.addressTy R.tc m.store (R.rootTy w.below m.store) c = some b)
    (fixed : ∀ y, c.root ≠ .constant y)
    (there : Standing c.root m.store) (stands : Standing c.root n.store)
    (rel : Rel x m n) (grows : n.trace = m.trace ++ new.toArray)
    (all : ∀ e ∈ new, w.Leaves m n e) :
    ownedAt n.store (c.below [j]) = ownedAt m.store (c.below [j]) := by
  have edits := rel.edits c.root fun a y eq => ⟨there a y eq, stands a y eq⟩
  have events : stepEvents m n = new := StepCounts.stepEvents_append (by rw [grows]; simp)
  rw [events] at edits
  have same := get_after_edits (p := c.below [j]) edits (by
    rintro _ _ ⟨e, he, a, kind, writes, rfl, _⟩
    exact h.event during reach live history addr fixed (all e he) kind
      fun read => by simp [Access.writes, read] at writes)
  unfold ownedAt
  rw [same]

/-- The chosen writes miss reference bindings used to read the types
of open states in the lower frames. -/
def BindersOutside (w : Ongoing R) : Prop :=
  ∀ k ∈ w.below, ∀ fk jk bk, R.nodeOf k.point = some (fk, jk) → R.prog[fk]? = some bk →
    ∀ x ∈ bk.atomicBinders, w.Old (.binding k.act x) ∧ ∀ q, w.chosen q → q.root ≠ .binding k.act x

private theorem below_types (during : w.At m) (binders : BindersOutside w)
    (start : Reaches R.code R.env (Machine.start R.code) m)
    (path : DirectPath R.code R.env w.call.strand w.call.depth m n) (reach : R.Reached n)
    (goes : w.below = [] → n.ended = none) :
    R.rootTy w.below n.store = R.rootTy w.below m.store := by
  apply WaitingKept.rootTy_same
  intro k hk fk jk bk point body x hx
  obtain ⟨old, free⟩ := binders k hk fk jk bk point body x hx
  have standing : Standing (.binding k.act x) m.store := by
    intro a y eq
    obtain ⟨rfl, _⟩ := Root.binding.inj eq
    obtain ⟨st, above, g, found, frames, _⟩ := during.stack
    exact StrandOrigins.frameLive start found (by rw [frames]; simp [hk])
  obtain ⟨_, edits, _⟩ := during.moves start path reach goes old standing
  exact CallKeeps.edits_none edits fun p _ ⟨q, chosen, over⟩ eq =>
    free q chosen ((ov_covers_iff.mp over).1.symm.trans eq)

/-- Throughout a direct execution the active window keeps its address
and the entire subtree at the auxiliary layout word keeps its value. -/
theorem SupportWindow.steps (h : SupportWindow w c j b) (during : w.At m)
    (fixed : ∀ y, c.root ≠ .constant y) (binders : BindersOutside w)
    (start : Reaches R.code R.env (Machine.start R.code) m)
    (path : DirectPath R.code R.env w.call.strand w.call.depth m n) (reach : R.Reached n)
    (goes : w.below = [] → n.ended = none) (there : Standing c.root m.store)
    (addr : RowEdit.addressTy R.tc m.store (R.rootTy w.below m.store) c = some b) :
    RowEdit.addressTy R.tc n.store (R.rootTy w.below n.store) c = some b ∧
      ownedAt n.store (c.below [j]) = ownedAt m.store (c.below [j]) := by
  have spared : WritesUnder.Spared w.chosen c := by
    intro q chosen p above _ cover
    exact Bool.false_ne_true ((h.off q chosen).symm.trans (ov_covers_trans cover above))
  induction path with
  | refl => exact ⟨addr, rfl⟩
  | step m m' n src step deep direct rest ih =>
    have here : R.Reached m := reach.earlier start (CallScope.reaches_of_above (.step _ _ _ src step deep rest.above))
    have next : R.Reached m' := reach.earlier (start.tail step) (CallScope.reaches_of_above rest.above)
    have one : DirectPath R.code R.env w.call.strand w.call.depth m m' := .step _ _ _ src step deep direct (.refl _)
    have going := fun empty => goes_before rest (goes empty)
    have now := (during.steps start one next going).1
    obtain ⟨stands, edits, _⟩ := during.moves start one next going h.old there
    have moved : RowEdit.addressTy R.tc m'.store (R.rootTy w.below m'.store) c = some b := by
      rw [below_types during binders start one next going]
      exact (WritesUnder.address_after edits rfl spared).trans addr
    obtain ⟨last, same⟩ := ih now (start.tail step) reach goes stands moved
    refine ⟨last, same.trans ?_⟩
    have rel := stepAt_rel (inv_reaches start (inv_start R.code)) step
    have run := allAgree_of_agreeing returnAgrees R m here
    cases src with
    | strand s =>
      have byStep : stepBy R.code R.env m s = some m' := step
      obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
      obtain ⟨live, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
      obtain ⟨_, new, grows, all⟩ := during.step
        ⟨here, run.agree, found, byStep, run.share, run, next.edge here.2.2.1 byStep⟩ direct deep going
      exact h.contents during here live run addr fixed there stands rel grows all
    | host s =>
      obtain ⟨_, new, grows, all⟩ := during.production here step
      obtain ⟨_, _, _, _, _, _, live, _⟩ := Strands.stepAt_host step
      exact h.contents during here live run addr fixed there stands rel grows all
    | terminate =>
      obtain ⟨_, _, _, _, _, _, store, _⟩ := stepAt_terminate step
      rw [store]

end Kernel.ReferentVersions
