module

public import Whitefoot.OwnProofs.DirectRuns
public import Whitefoot.OwnProofs.CallBegins
public import Whitefoot.DescribeProof.Returns.ObservationInterval

/-!
# Descriptor contents throughout a call

The address follows from exclusion of ancestor writes. For contents,
compare every actual event, including writes from host production.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open CallWrites FrameStep

variable {C P T : Type} [Code C P] [DecidableEq T] {R : Realized C P T}
  {w : Ongoing R.run} {c : Place} {b : T} {j : Nat} {m n : Machine P}

omit [Code C P] [DecidableEq T] in
private theorem get_after_edits {s t : Store} {p : Place} {S : Place → Option Held → Prop}
    (edits : Edits S p.root s t) (off : ∀ q v, S q v → q.overlaps p = false) :
    t.get? p = s.get? p := by
  induction edits with
  | refl => rfl
  | put _ here _ put ih => exact (get?_put_apart put (off _ _ here)).trans ih
  | same _ eq ih => exact (get?_of_root eq).trans ih

theorem SupportWindow.contents {x : StrandId} {new : List Event}
    (h : SupportWindow w c j b) (during : w.At m) (reach : R.run.Reached m)
    (live : m.ended = none) (history : R.run.AgreedRun m)
    (addr : RowEdit.addressTy R.tc m.store (R.run.rootTy w.below m.store) c = some b)
    (fixed : ∀ y, c.root ≠ .constant y)
    (there : Standing c.root m.store) (stands : Standing c.root n.store)
    (rel : FrameStep.Rel x m n) (grows : n.trace = m.trace ++ new.toArray)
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
def BindersOutside (w : Ongoing R.run) : Prop :=
  ∀ k ∈ w.below, ∀ fk jk bk, R.nodeOf k.point = some (fk, jk) → R.prog[fk]? = some bk →
    ∀ x ∈ bk.atomicBinders, w.Old (.binding k.act x) ∧ ∀ q, w.chosen q → q.root ≠ .binding k.act x

theorem binders_at_entry {st : Strand P} {f : Frame P} (during : w.At m)
    (reach : R.run.Reached m) (run : RunningFrame R.code R.env m w.call.strand st f)
    (here : f.act = w.call.act)
    (chosen : ∀ q, w.chosen q → q ∈ writeEntryPlaces m.store w.body w.call.act) :
    BindersOutside w := by
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  obtain ⟨above, g, shape, act, point, _⟩ := during.parts run.2.2.1
  have order := WaitingWrites.order_of reach run.2.1 run.2.2.1
  rw [stack] at shape order
  obtain ⟨_, _, _, only⟩ := front_order shape order.acts
  obtain ⟨rfl, rfl⟩ := only (here.trans act.symm)
  obtain ⟨_, rfl⟩ := List.cons.inj shape
  have all := (allAgree_of_agreeing returnAgrees R.run m reach).agree.2 run.2.1 _ _ run.2.2.1
  rw [Strand.awaited_run run.2.2.2.2.1, run.2.2.2.1, stack] at all
  obtain ⟨_, node⟩ := point
  intro k hk fk jk bk at' body x binder
  constructor
  · show k.act.1 = w.call.act.1 ∧ k.act.2 < w.call.act.2
    rw [← here]
    exact (List.pairwise_cons.mp order.acts).1 k hk
  · intro q hq
    have write : WaitingWrites.Writes R.run m id f q :=
      ⟨w.call.fn, w.body, by simp [NodeMap.functionAt, node], during.body, by rw [here]; exact chosen q hq⟩
    exact CallKeeps.writes_binder reach all.2 order.tail write hk at' body binder

private theorem below_types (during : w.At m) (binders : BindersOutside w)
    (start : Reaches R.code R.env (Machine.start R.code) m)
    (path : DirectPath R.code R.env w.call.strand w.call.depth m n) (reach : R.run.Reached n)
    (goes : w.below = [] → n.ended = none) :
    R.run.rootTy w.below n.store = R.run.rootTy w.below m.store := by
  apply WaitingKept.rootTy_same
  intro k hk fk jk bk point body x hx
  obtain ⟨old, free⟩ := binders k hk fk jk bk point body x hx
  have standing : Standing (.binding k.act x) m.store := by
    intro a y eq
    obtain ⟨rfl, _⟩ := Root.binding.inj eq
    obtain ⟨st, above, g, found, frames, _⟩ := during.stack
    exact StrandOrigins.frameLive start found (by rw [frames]; simp [hk])
  obtain ⟨_, edits, _⟩ := during.moves (Realized.run_at.mpr start) (path.onRun R) reach goes old standing
  exact CallKeeps.edits_none edits fun p _ ⟨q, chosen, over⟩ eq =>
    free q chosen ((ov_covers_iff.mp over).1.symm.trans eq)

/-- Throughout a direct execution the active window keeps its address
and the entire subtree at the auxiliary layout word keeps its value. -/
theorem SupportWindow.steps (h : SupportWindow w c j b) (during : w.At m)
    (fixed : ∀ y, c.root ≠ .constant y) (binders : BindersOutside w)
    (start : Reaches R.code R.env (Machine.start R.code) m)
    (path : DirectPath R.code R.env w.call.strand w.call.depth m n) (reach : R.run.Reached n)
    (goes : w.below = [] → n.ended = none) (there : Standing c.root m.store)
    (addr : RowEdit.addressTy R.tc m.store (R.run.rootTy w.below m.store) c = some b) :
    RowEdit.addressTy R.tc n.store (R.run.rootTy w.below n.store) c = some b ∧
      ownedAt n.store (c.below [j]) = ownedAt m.store (c.below [j]) := by
  have spared : WritesUnder.Spared w.chosen c := by
    intro q chosen p above _ cover
    exact Bool.false_ne_true ((h.off q chosen).symm.trans (ov_covers_trans cover above))
  induction path with
  | refl => exact ⟨addr, rfl⟩
  | step m m' n src step deep direct rest ih =>
    have here : R.run.Reached m := reach.earlier (Realized.run_at.mpr start)
      (CallScope.reaches_of_above (Realized.run_passesAbove.mpr (.step _ _ _ src step deep rest.above)))
    have next : R.run.Reached m' := reach.earlier (Realized.run_at.mpr (start.tail step))
      (CallScope.reaches_of_above (Realized.run_passesAbove.mpr rest.above))
    have one : DirectPath R.code R.env w.call.strand w.call.depth m m' := .step _ _ _ src step deep direct (.refl _)
    have going := fun empty => goes_before next.2.2.1 (Realized.run_passesAbove.mpr rest.above) (goes empty)
    have now := (during.steps here.2.2.1 (one.onRun R) next going).1
    obtain ⟨stands, edits, _⟩ := during.moves here.2.2.1 (one.onRun R) next going h.old there
    have moved : RowEdit.addressTy R.tc m'.store (R.run.rootTy w.below m'.store) c = some b := by
      rw [below_types during binders start one next going]
      exact (WritesUnder.address_after edits rfl spared).trans addr
    obtain ⟨last, same⟩ := ih now (start.tail step) reach goes stands moved
    refine ⟨last, same.trans ?_⟩
    have rel := stepAt_rel (inv_reaches start (inv_start R.code)) step
    have run := allAgree_of_agreeing returnAgrees R.run m here
    cases src with
    | strand s =>
      have byStep : stepBy R.code R.env m s = some m' := step
      obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
      obtain ⟨live, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
      obtain ⟨_, new, grows, all⟩ := during.step
        ⟨here, run.agree, found, byStep, run.share, run, next.edge (src := .strand s) here.2.2.1 step, step⟩ (direct.onRun R) deep going
      exact h.contents during here live run addr fixed there stands rel grows all
    | host s =>
      obtain ⟨_, new, grows, all⟩ := during.production here step
      obtain ⟨_, _, _, _, _, _, live, _⟩ := Strands.stepAt_host step
      exact h.contents during here live run addr fixed there stands rel grows all
    | terminate =>
      obtain ⟨_, _, _, _, _, _, store, _⟩ := stepAt_terminate step
      rw [store]

/-- Start at the running frame whose own row supplied the choices.
Neither a valid holder of the descriptor nor a separate assumption
about writes to the waiting stack is required. -/
theorem SupportWindow.from_entry {st : Strand P} {f : Frame P}
    (h : SupportWindow w c j b) (during : w.At m)
    (run : RunningFrame R.code R.env m w.call.strand st f) (here : f.act = w.call.act)
    (chosen : ∀ q, w.chosen q → q ∈ writeEntryPlaces m.store w.body w.call.act)
    (fixed : ∀ y, c.root ≠ .constant y)
    (path : DirectPath R.code R.env w.call.strand w.call.depth m n) (reach : R.run.Reached n)
    (goes : w.below = [] → n.ended = none)
    (addr : RowEdit.addressTy R.tc m.store (R.run.rootTy w.below m.store) c = some b) :
    RowEdit.addressTy R.tc n.store (R.run.rootTy w.below n.store) c = some b ∧
      ownedAt n.store (c.below [j]) = ownedAt m.store (c.below [j]) := by
  have entry := reach.earlier (Realized.run_at.mpr run.1) (CallScope.reaches_of_above (Realized.run_passesAbove.mpr path.above))
  obtain ⟨above, g, shape, _⟩ := during.parts run.2.2.1
  have low : w.below <:+ st.frames := by rw [shape]; exact ⟨above ++ [g], by simp⟩
  obtain ⟨_, root⟩ := RowHeldFit.root_typed addr
  exact h.steps during fixed (binders_at_entry during entry run here chosen) run.1 path reach goes
    (CallKeeps.typed_standing entry run.2.2.1 low root) addr

end Kernel.ReferentVersions
