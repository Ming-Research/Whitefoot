module

public import Whitefoot.ConcurrencyProof.JoinReads
public import Whitefoot.ConcurrencyProof.JoinAvailable
public import Whitefoot.ConcurrencyProof.CopyEdits

/-! # The actual interval between launch and reduction [WAIT-2]

Keep the launch edge while the same record waits, even after the last
child returns. A context joining a spawned call has no cells. The
induction also applies to a context that launched an overlapped loop.
-/

@[expose] public section


namespace Kernel.JoinCopies

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n : Machine P}
  {st : Strand P} {ids : List StrandId} {cells : List Cell} {next : P}

/-- A strand that stays at a join through a step is not the one that took it. -/
theorem waiting_other (before : Reaches c env (Machine.start c) m) {src : StepSource}
    (step : stepAt c env m src = some n) (live : n.ended = none)
    (was : m.strand? st.id = some st) (now : n.strand? st.id = some st)
    (mode : st.mode = .joining ids cells next) : src.concerns ≠ st.id := by
  intro eq
  cases src with
  | terminate =>
    obtain ⟨_, end_, _⟩ := stepAt_terminate step
    cases live.symm.trans end_
  | host s =>
    change s = st.id at eq
    subst s
    exact (SerialJoins.produced step was now).2 ids cells next mode
  | strand s =>
    change s = st.id at eq
    subst s
    rcases StrandSteps.ownCount before step was with ended | ⟨v, get, count⟩
    · simp [live] at ended
    · cases Option.some.inj (now.symm.trans get)
      omega

/-- The step is in the actual waiting interval. The member may be
complete, in which case it has no further steps of its own. -/
structure IntervalStep (c : C) (env : Env) (last : Machine P) (b : MemberSite P)
    (z : StrandId) (k : MemberKey) (m n : Machine P) (src : StepSource) : Prop where
  launch : b.Occurs c env last
  starts : b.Starts z k
  path : Reaches c env b.start m
  before : Reaches c env (Machine.start c) m
  step : stepAt c env m src = some n
  after : Reaches c env n last
  state : Lineage.State c env last m
  advance : Lineage.Advance c env last m n src.concerns
  taken : Lineage.Taken m z k
  waiting : ∃ parent : Strand P, ∃ js, m.strand? parent.id = some parent ∧
    parent.mode = .joining js b.cells b.next ∧ z ∈ js ∧ src.concerns ≠ parent.id

variable {b : MemberSite P} {z : StrandId} {k : MemberKey} {src : StepSource}

theorem IntervalStep.protectedOrRunning (h : IntervalStep c env last b z k m n src) :
    Lineage.Protected m n z ∨ (Lineage.Active m z ∧ z <+: src.concerns) := by
  obtain ⟨child, get, _⟩ := h.state.taken z k h.taken
  cases done : child.completed with
  | true =>
    obtain ⟨parent, js, found, mode, listed, diff⟩ := h.waiting
    exact .inl (afterReturn h.state h.advance found mode diff listed h.taken get done)
  | false =>
    have active : Lineage.Active m z := ⟨child, get, done⟩
    by_cases inside : z <+: m.originOf src.concerns
    · obtain ⟨actor, found, _⟩ := h.advance.stepping
      have owner := (h.state.get found).owner
      rw [Lineage.foundId found] at owner
      simp only [Machine.originOf, found] at inside
      exact .inr ⟨active, owner.longest z ⟨child, get⟩ inside⟩
    · exact .inl (h.advance.protect z active inside)

theorem IntervalStep.lookup (h : IntervalStep c env last b z k m n src)
    (first : (z, 0) ∈ m.store.acts) (x : CellPart)
    (outside : ¬ (Lineage.Active m z ∧ z <+: src.concerns)) :
    n.store.get? (x.copy (z, 0)) = m.store.get? (x.copy (z, 0)) :=
  protectedCopy (FrameStep.stepAt_rel (FrameStep.inv_reaches h.before (FrameStep.inv_start c)) h.step)
    (h.protectedOrRunning.resolve_right outside) first x

/-- The same completed child and its first activation survive until the
starter performs the join. No assumption on the returned value is needed,
so an absent mark stays absent too. -/
theorem IntervalStep.returned (h : IntervalStep c env last b z k m n src)
    {child : Strand P} (found : m.strand? z = some child) (done : child.completed = true)
    (first : (z, 0) ∈ m.store.acts) :
    n.strand? z = some child ∧ (z, 0) ∈ n.store.acts ∧
      ∀ x : CellPart, n.store.get? (x.copy (z, 0)) = m.store.get? (x.copy (z, 0)) := by
  have inactive : ¬ Lineage.Active m z := by
    rintro ⟨other, get, live⟩
    obtain rfl := Option.some.inj (found.symm.trans get)
    cases done.symm.trans live
  have diff : z ≠ src.concerns := by
    intro eq
    obtain ⟨actor, get, live, _⟩ := h.advance.stepping
    rw [← eq] at get
    exact inactive ⟨actor, get, live⟩
  have outside : ¬ (Lineage.Active m z ∧ z <+: src.concerns) := fun own => inactive own.1
  have safe := h.protectedOrRunning.resolve_right outside
  exact ⟨StrandSteps.otherKeeps h.before h.step found diff,
    (safe (z, 0) (Lineage.self z)).1.mp first, fun x => h.lookup first x outside⟩

/-- Each listed child belongs to this very launch, including its index,
origin and site counter. `I` is carried through the return boundary. -/
theorem history (reach : Reaches c env (Machine.start c) last) (live : last.ended = none)
    (steps : Lineage.Preserves c env last)
    (I : MemberSite P → StrandId → MemberKey → Machine P → Prop)
    (init : ∀ b : MemberSite P, b.Occurs c env last → ∀ z k, b.Starts z k → I b z k b.start)
    (keep : ∀ b z k m n src, IntervalStep c env last b z k m n src → I b z k m → I b z k n)
    (get : last.strand? st.id = some st) (mode : st.mode = .joining ids cells next)
    (nonempty : cells ≠ []) :
    ∃ b : MemberSite P, b.Occurs c env last ∧ b.starter.id = st.id ∧ b.cells = cells ∧
      b.next = next ∧ st.frames = b.starter.frames ∧ st.reach = b.starter.reach ∧
      ∀ z ∈ ids, ∃ k, b.Starts z k ∧ I b z k last := by
  let Waiting := fun (u : Machine P) (p : Strand P) =>
    ∀ js cs pt, p.mode = .joining js cs pt → p.pending = [] ∧ (cs ≠ [] →
      ∃ b : MemberSite P, b.Occurs c env last ∧ b.starter.id = p.id ∧ b.cells = cs ∧
        b.next = pt ∧ p.frames = b.starter.frames ∧ p.reach = b.starter.reach ∧
        Reaches c env b.start u ∧ ∀ z ∈ js, ∃ k, b.Starts z k ∧ Lineage.Taken u z k ∧ I b z k u)
  have all : ∀ p : Strand P, last.strand? p.id = some p → Waiting last p := by
    refine SerialJoins.along (last := last)
      (I := fun u => ∀ p : Strand P, u.strand? p.id = some p → Waiting u p)
      ?_ reach (.refl _) ?_ (.refl _)
    · intro u v source before step after old p now js cs pt how
      have state := steps.state ⟨before, .step _ _ _ source step after⟩
      have adv := steps u v source before step after state
      rcases SerialJoins.records before step now with same | ⟨x, eq, here, _, entered⟩ |
          ⟨_, _, _, never⟩ | ⟨run, _⟩
      · obtain ⟨empty, was⟩ := old p same js cs pt how
        refine ⟨empty, fun ne => ?_⟩
        obtain ⟨a, occ, starter, rfl, rfl, frames, reach_, path, kids⟩ := was ne
        refine ⟨a, occ, starter, rfl, rfl, frames, reach_,
          Lineage.append path (.step _ _ _ source step (.refl _)), ?_⟩
        intro y hy
        obtain ⟨key, starts, tk, invariant⟩ := kids y hy
        exact ⟨key, starts, ⟨adv.records _ tk.1, tk.2⟩,
          keep a y key u v source ⟨occ, starts, path, before, step, after, state, adv, tk,
            p, js, same, how, hy, waiting_other before step (Lineage.openOfReaches after live) same now how⟩ invariant⟩
      · subst source
        have id_ := Lineage.foundId here
        have self := Lineage.lookupSelf here
        rcases entered js cs pt how with ⟨owes, kept⟩ |
            ⟨run, idle, empty, _, f, fs, store, evs, ctl, frames, row, origin⟩
        · exact absurd (old x self js cs pt (kept.symm.trans how)).1 owes
        refine ⟨empty, fun ne => ?_⟩
        rcases origin with ⟨none, _⟩ | ⟨entries, over, chosen, sameFrames, sameReach, _, children⟩
        · exact (ne none).elim
        subst ctl
        let a : MemberSite P := ⟨u, x, f, entries, cs, pt, store, v⟩
        have occ : a.Occurs c env last :=
          ⟨before, self, run, idle, ⟨fs, frames⟩, ⟨evs, row⟩, chosen, by
            change stepBy c env u x.id = some v
            rw [id_]
            exact step, after⟩
        refine ⟨a, occ, id_, rfl, rfl, sameFrames, sameReach, .refl _, ?_⟩
        intro y hy
        obtain ⟨absent, child, found, member⟩ := children y hy
        obtain ⟨key, tk⟩ := adv.state.marked child (Lineage.lookupSelf found) member
        rw [Lineage.foundId found] at tk
        have fresh : (y, key) ∉ u.members := by
          intro prior
          obtain ⟨_, present, _⟩ := state.taken y key ⟨prior, tk.2⟩
          cases absent.symm.trans present
        have starts := JoinProtection.startsOf occ tk.1 fresh
        exact ⟨key, starts, tk, init a occ y key starts⟩
      · exact absurd how (never js cs pt)
      · cases run.symm.trans how
    · intro p look js cs pt how
      cases (SerialJoins.start_strand look).1.symm.trans how
  obtain ⟨a, occ, starter, cells_, next_, frames, reach_, _, kids⟩ :=
    (all st get ids cells next mode).2 nonempty
  exact ⟨a, occ, starter, cells_, next_, frames, reach_, fun y hy => by
    obtain ⟨key, starts, _, inv⟩ := kids y hy
    exact ⟨key, starts, inv⟩⟩

end Kernel.JoinCopies
