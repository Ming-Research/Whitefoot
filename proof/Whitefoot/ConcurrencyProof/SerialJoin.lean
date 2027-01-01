module

public import Whitefoot.ConcurrencyProof.SerialLower
public import Whitefoot.OwnProofs.ExitExclusive

/-!
# Joins between two adjacent levels

`SerialJoin` says what a join does to a pair of related machines. At a site
that the level below executes in order that level takes no step: the join
reduces the copies `LevelSite.lower` has already reduced and drops the
activations it has already dropped. Every other join is a step of both. The
strand below tells the two apart: it waits at the join too or it does not.

A strand that waits at a join and has not completed is under no member of an
open site (`apart_members`), since such a member overlaps nothing inside. So it
is an open site's starter or outside every open site. The starter's join, once
its members completed, is the site put back (`join_closes`): it leaves the list
of open sites, and `outsideKeepsOpen` keeps the others. A join outside every
open site is a step below too (`outsideStepLowers`).
-/

@[expose] public section


namespace Kernel

variable {P : Type}

/-- Strand `s` waits at the join of a site that has members and that an
origin of length `L` reached, and every member has completed. -/
def SiteReady (L : Nat) (n : Machine P) (s : StrandId) : Prop :=
  ∃ st ids cells next, n.strand? s = some st ∧ st.completed = false ∧ st.pending = [] ∧
    st.mode = .joining ids cells next ∧ (∃ z ∈ ids, n.levelMember L z = true) ∧ waitingAtJoin n ids = none

/-- Strand `s` waits at a join. -/
def Machine.AtJoin (m : Machine P) (s : StrandId) : Prop :=
  ∃ st ids cells next, m.strand? s = some st ∧ st.mode = .joining ids cells next

/-- Strand `s` waits at a join whose joined strands all completed, of which
there may be none, and the execution has not ended: nothing stops the join. -/
def Machine.JoinReady (n : Machine P) (s : StrandId) : Prop :=
  n.ended = none ∧ ∃ st ids cells next, n.strand? s = some st ∧ st.completed = false ∧ st.pending = [] ∧
    st.mode = .joining ids cells next ∧ waitingAtJoin n ids = none

/-- Where the same strand waits at no join below, a ready join takes a step, a
serial one, and the machine below stays related without a step: the site
differs between the levels, or it has no member and was joined there before.
Where it waits at a join there too, it takes the matching step. -/
def SerialJoin : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q)
    (T : CellDomain) (L : Nat) (m n : Machine P),
    ChoiceFaithful (P := P) c env J T → LevelPair c env T L m n →
    (∀ s, n.JoinReady s → ¬ m.AtJoin s →
      ¬ AfterIncomplete n (n.originOf s) ∧
        ∃ n', stepAt c (env.below (L + 1)) n (.strand s) = some n' ∧ LevelRelated c env T L m n') ∧
    ∀ (s : StrandId) (n' : Machine P), ¬ AfterIncomplete n (n.originOf s) →
      serialKind c n (.strand s) = .join → stepAt c (env.below (L + 1)) n (.strand s) = some n' → m.AtJoin s →
      ¬ AfterIncomplete m (m.originOf s) ∧
        ∃ m', stepAt c (env.below L) m (.strand s) = some m' ∧ LevelRelated c env T L m' n'

namespace SerialJoins

section taken
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : CellDomain} {a m n : Machine P} {s : StrandId} {st : Strand P}

/-- A member of a taken site has no binding its result goes to, so its join
writes no result. -/
theorem noResult (facts : MemberFacts c env J V den T n) (unended : n.ended = none) :
    ∀ z k, Lineage.Taken n z k → ∀ st, n.strand? z = some st → st.resultTo = none := by
  have steps := preserves facts unended
  refine along (last := n)
    (I := fun m => ∀ z k, Lineage.Taken m z k → ∀ st, m.strand? z = some st → st.resultTo = none) ?_
    facts.reached (.refl _) ?_ (.refl _)
  · intro m m' src before step after old z k taken st look
    have here := memberFactsRestrict C P Q c env J V den T n facts m ⟨before, .step _ _ _ src step after⟩
    have there := memberFactsRestrict C P Q c env J V den T n facts m' ⟨before.tail step, after⟩
    have open' := Lineage.openOfReaches after unended
    have open_ := Lineage.openOfReaches (.step _ _ _ src step after) unended
    by_cases known : (z, k) ∈ m.members
    · rcases records before step look with same | ⟨x, _, was, keeps, _⟩ | ⟨x, was, keeps, _⟩ | ⟨_, none⟩
      · exact old z k ⟨known, taken.2⟩ st same
      · exact keeps.trans (old z k ⟨known, taken.2⟩ x was)
      · exact keeps.trans (old z k ⟨known, taken.2⟩ x was)
      · obtain ⟨x, was, _⟩ :=
          (steps.state ⟨before, .step _ _ _ src step after⟩).taken z k ⟨known, taken.2⟩
        rw [none] at was
        cases was
    · obtain ⟨_, st', _, pos⟩ :=
        (memberBirths C P Q c env J V den T m m' src here there open_ open' step).2.1 z k taken.1 known taken.2
      have eq : st' = st := Option.some.inj (pos.strand.symm.trans look)
      subst eq
      obtain ⟨_, _, control, _⟩ := pos.control
      exact control.2.2.2.2.2.2.2.2.2.2.1
  · intro z k taken
    exact absurd taken.1 (by simp [Machine.start, Machine.startAt])

/-- A join of members of taken sites writes no result. -/
theorem results_none {r : StrandReach} {y : StrandId} : ∀ {ids : List StrandId},
    (∀ z ∈ ids, ∀ st, m.strand? z = some st → st.resultTo = none) → joinResults m y r ids = .ok m
  | [], _ => rfl
  | z :: ids, unread => by
    have rest := results_none (r := r) (y := y) (ids := ids) fun i hi => unread i (List.mem_cons_of_mem _ hi)
    rw [joinResults]
    cases look : m.strand? z with
    | none => exact rest
    | some x =>
      simp only [unread z List.mem_cons_self x look]
      exact rest

/-- Where the sites of origins of length `L` are the last ones taken, no
unfinished member of one of them waits at a join. -/
theorem member_runs {L : Nat} (facts : MemberFacts c (env.below (L + 1)) J V den T n)
    (unended : n.ended = none) {z : StrandId} (member : n.levelMember L z = true)
    (look : n.strand? z = some st) (live : st.completed = false) :
    ∀ ids cells next, st.mode ≠ .joining ids cells next := by
  intro ids cells next mode
  obtain ⟨⟨y, k⟩, mem, test⟩ := List.any_eq_true.mp member
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  obtain ⟨⟨rfl, taken⟩, level⟩ := test
  have hid := Lineage.foundId look
  have state := (preserves facts unended).state ⟨facts.reached, .refl _⟩
  obtain ⟨b, _, starts, _⟩ := state.launch st (Lineage.lookupSelf look) live k ⟨by rw [hid]; exact mem, taken⟩
  have long : st.id.length = L + 1 := by
    rw [starts.2.2.2.2.1]
    simp [level]
  rcases (source facts unended y st look ids cells next mode).2 with ⟨_, context⟩ | ⟨d, occurs, _, _, _, frames, _⟩
  · rw [state.member look ⟨mem, taken⟩] at context
    cases context
  · obtain ⟨_, _, _, _, ⟨fs, top⟩, _, chosen, _⟩ := occurs
    have under := ((state.get look).stack.frame d.frame (by rw [frames, top]; exact List.mem_cons_self)).owner.under
    have le := Lineage.lengthLe under
    simp only [Env.below, Bool.and_eq_true, decide_eq_true_eq] at chosen
    omega

/-- What a ready join leaves of `n`: the starter has the record `S`, and the
store, the trace, binding ends and member notifications may differ, with `n`'s history. -/
structure Closed (n v : Machine P) (S : Strand P) : Prop where
  rest : v = { n with store := v.store, trace := v.trace, endedBindings := v.endedBindings,
                      memberWindows := v.memberWindows,
                      strands := (n.setStrand S).strands }
  history : history v.trace = history n.trace

theorem Closed.of_changed {w : Machine P} {W : Root → Prop} (h : Changed W n w) (acts : List ActId)
    (S : Strand P) : Closed n ((w.dropActivations acts).setStrand S) S := by
  refine ⟨?_, h.history⟩
  have eq := h.rest
  rw [eq]
  rfl

theorem commit_none (w : Machine P) : commit w [] = w := rfl

/-- A ready join of members of taken sites whose reductions are defined at `n`
takes a step, for the members leave no result to write. Its store is that of
the reductions with the members' activations gone. -/
theorem ready_step (facts : MemberFacts c env J V den T n) (unended : n.ended = none)
    {ids : List StrandId} {cells : List Cell} {next : P} (look : n.strand? s = some st)
    (live : st.completed = false) (idle : st.pending = []) (mode : st.mode = .joining ids cells next)
    (members : ∀ z ∈ ids, ∃ k, Lineage.Taken n z k) (done : waitingAtJoin n ids = none)
    {q : Machine P} (reduced : reduceCells n s st.reach (ids.map fun i => (i, 0)) 0 cells = .ok q) :
    ∃ v, stepAt c env n (.strand s) = some v ∧
      StrandLocal.SameOn (fun _ => True) (q.dropActivations (ids.map fun i => (i, 0))).store v.store ∧
      Closed n v (Strand.goto { st with steps := st.steps + 1, mode := .run } next) := by
  have room : n.exhausted env = false := by
    simp only [Machine.exhausted, List.any_eq_false]
    intro x _
    simp [facts.inexhaustible x.id x.steps]
  have first : Changed (fun _ => True) n (n.emit s (ids.map EvKind.join)) := by
    refine changed_emit _ _ _ fun k hk => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
    rfl
  have start : StrandLocal.SameOn (fun _ => True) n.store (n.emit s (ids.map EvKind.join)).store := by
    rw [FrameStep.emit_store]
    exact ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
  obtain ⟨u, run, same⟩ := same_cells (y' := s) start (fun _ _ => trivial) (fun _ _ _ => trivial) reduced
  have strands : u.strands = n.strands := by
    rw [OwnStep.reduceCells_strands cells run, Machine.emit_strands]
  have none : joinResults u s st.reach ids = .ok u := by
    apply results_none
    intro z hz x hx
    obtain ⟨k, taken⟩ := members z hz
    exact noResult facts unended z k taken x ((StrandOrigins.strand?_same strands z).symm.trans hx)
  have step := FrameSample.stepAt_of (c := c) (env := env)
    (SerialLower.stepJoin (c := c) (env := env) unended look live room idle mode done run none) (by simp [stepInTurn])
  rw [commit_none] at step
  have last : Changed (fun _ => True) u
      (u.emit s ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd u))) :=
    changed_emit _ _ _ (SerialLike.quiet_end u _)
  refine ⟨_, step, ?_,
    .of_changed ((first.trans ((changed_cells run).mono fun _ _ => trivial)).trans last) _ _⟩
  have same' : StrandLocal.SameOn (fun _ => True) q.store
      (u.emit s ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd u))).store := by
    rw [FrameStep.emit_store]
    exact same
  exact same_dropped same' _

theorem serial_tail {src : StepSource} (path : SerialReaches c env a m)
    (early : ¬ AfterIncomplete m (m.originOf src.concerns)) (step : stepAt c env m src = some n) :
    SerialReaches c env a n := by
  induction path with
  | refl => exact .step _ _ _ src early step (.refl _)
  | step _ _ _ src' serial first _ ih => exact .step _ _ _ src' serial first (ih early step)

end taken

/-! ## A site whose members all completed -/

section site
open SerialSites
variable {P : Type} {m n v : Machine P} {o : LevelSite P} {st S : Strand P}

theorem split_done (clear : Lineage.Clear n o.ids) : (o.split n).2 = [] := by
  cases rest : (o.split n).2 with
  | nil => rfl
  | cons z later =>
    obtain ⟨mem, look⟩ := split_mem (o := o) (n := n) (x := z) (.inr (by rw [rest]; exact List.mem_cons_self))
    rw [split_eq] at rest
    exact (clear z.id mem ⟨z, look, first_drop rest⟩).elim

theorem first_acts : ∀ {l : List StrandId}, (∀ z ∈ l, ∃ x, n.strand? z = some x) →
    ((l.filterMap n.strand?).map fun x => ((x.id, 0) : ActId)) = l.map fun i => (i, 0)
  | [], _ => rfl
  | z :: l, h => by
    obtain ⟨x, hx⟩ := h z List.mem_cons_self
    rw [List.filterMap_cons_some hx, List.map_cons, List.map_cons,
      first_acts fun y hy => h y (List.mem_cons_of_mem _ hy), Lineage.foundId hx]

/-- Where every member completed, putting the site back reduces the copies of
all, as the join does. -/
theorem ended_all (present : ∀ z ∈ o.ids, ∃ x, n.strand? z = some x) (done : (o.split n).2 = []) :
    ended o n = o.ids.map fun i => (i, 0) := by
  have both : (o.split n).1 ++ (o.split n).2 = o.ids.filterMap n.strand? := by
    rw [split_eq]
    exact List.takeWhile_append_dropWhile
  rw [done, List.append_nil] at both
  unfold ended
  rw [both]
  exact first_acts present

theorem goto_bare (st : Strand P) (k : Nat) (p : P) :
    (Strand.goto { st with steps := k, mode := .run } p).bare = (Strand.goto { st with mode := .run } p).bare := by
  cases st with
  | mk id frames => cases frames <;> rfl

theorem Closed.shared (h : Closed n v S) (shared : m.LevelShared n) : m.LevelShared v := by
  obtain ⟨rest, same⟩ := h
  generalize v.store = s, v.trace = t, v.endedBindings = e, v.memberWindows = windows at rest same
  subst rest
  refine ⟨shared.objects, shared.walks, shared.counts, ?_, shared.ended, shared.taken, shared.record⟩
  show (Kernel.history m.trace).map Event.proj = (Kernel.history t).map Event.proj
  rw [same]
  exact shared.history

end site

/-! ## The two kinds of join -/

section levels
open SerialSites
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {st x : Strand P} {ps : List Place}

theorem related_of (above : LevelAbove c env J T L n) (shared : m.LevelShared n)
    (sites : n.LevelSites c env T L os) (holds : m.LevelAt L n os)
    (held : ∀ o ∈ os, o.Holds c env ps) : LevelRelatedAt c env T L ps m n :=
  have both := (relatedByRegion C P Q c env J T L m n os above sites).mpr holds
  ⟨shared, os, sites.distinct, fun o ho => ⟨(sites.sites o ho).level, (sites.sites o ho).isOpen⟩, sites.covers,
    both.1, both.2, held⟩

/-- A strand that waits at a join and has not completed is under no member of
an open site: the member would be the strand itself or wait at a join for the
strand's ancestor, and it waits at none. -/
theorem apart_members (b : Between c env J T L m n n os) (ho : o ∈ os) (gx : n.strand? x.id = some x)
    (lx : x.completed = false) {ids : List StrandId} {cells : List Cell} {next : P}
    (mode : x.mode = .joining ids cells next) : ∀ z ∈ o.ids, ¬ z <+: x.id := by
  intro z hz sub
  obtain ⟨_, _, facts⟩ := b.all n b.reach
  obtain ⟨st, w, _⟩ := b.waiter ho
  obtain ⟨t, ht, member⟩ := w.present z hz
  obtain ⟨k, taken⟩ := b.state.marked t (Lineage.lookupSelf ht) member
  rw [Lineage.foundId ht] at taken
  obtain ⟨i, e⟩ := key_child b.all b.reach b.live taken
  obtain ⟨j, e'⟩ := w.members z hz
  have level : n.levelMember L z = true :=
    level_member.mpr ⟨k, taken, by rw [(Lineage.sameEdge (e.symm.trans e')).1]; exact w.level⟩
  have runs : ∀ y : Strand P, n.strand? y.id = some y → y.completed = false → y.id = z →
      ∀ js cs p, y.mode ≠ .joining js cs p := by
    intro y hy ly id
    exact member_runs facts b.live (by rw [id]; exact level) hy ly
  refine runs x gx lx ?_ _ _ _ mode
  refine b.state.climb (fun y => z <+: y.id → y.id = z) ?_ ?_ x gx lx sub
  · intro y hy _ ctx pre
    obtain ⟨t', ht', free⟩ := b.state.contexts y hy ctx z ⟨t, ht⟩ pre
    rw [← Option.some.inj (ht.symm.trans ht'), member] at free
    cases free
  · intro y _ _ _ _ p js _ _ wait ih pre
    have ok := b.state.get wait.lookup
    rcases (wait.edge ok).parent ok.owner ⟨t, ht⟩ pre with up | eq
    · exact absurd wait.mode (runs p wait.atParent wait.active (ih up) _ _ _)
    · exact eq.symm

/-- The join of an open site whose members all completed is a serial step, and
the machine below, which holds the site put back, stays related with the other
sites. -/
theorem join_closes (above : LevelAbove c env J T L n) (shared : m.LevelShared n)
    (b : Between c env J T L m n n os) (ho : o ∈ os) (w : Waiter L o n st) (k : Known o n st)
    (clear : Lineage.Clear n o.ids) (held : ∀ p ∈ os, p.Holds c env ps) :
    ¬ AfterIncomplete n (n.originOf st.id) ∧
      ∃ v, stepAt c (env.below (L + 1)) n (.strand st.id) = some v ∧ LevelRelatedAt c env T L ps m v := by
  obtain ⟨_, _, facts⟩ := b.all n b.reach
  have sites := b.sites
  have holds := b.holds
  have early := joining_not_late facts b.live b.path st.id st _ _ _ w.look w.live w.mode
  -- The site put back is the join's store and record.
  obtain ⟨r, low, roots, acts, starter⟩ := holds.sites o ho
  have done := split_done clear
  obtain ⟨st₁, q, _, red, eq⟩ := lower_some.mp low
  obtain ⟨st₂, q₀, look₂, cells, eq'⟩ := reduced_some.mp red
  obtain rfl : st = st₂ := Option.some.inj (k.look.symm.trans look₂)
  rw [ended_all (fun z hz => (w.present z hz).imp fun _ h => h.1) done] at cells eq'
  have store : r.store = q.store := by
    rw [eq, done]
    rfl
  have here : r.strand? o.site.starter.id = some (stacked o st []) := by
    have h := k.lower_starter low
    rwa [done] at h
  obtain ⟨v, step, same, closed⟩ := ready_step facts b.live w.look w.live w.idle w.mode
    (fun z hz => by
      obtain ⟨t, ht, member⟩ := w.present z hz
      obtain ⟨l, taken⟩ := b.state.marked t (Lineage.lookupSelf ht) member
      rw [Lineage.foundId ht] at taken
      exact ⟨l, taken⟩)
    (SerialLower.waiting_of_clear clear) cells
  rw [← eq', ← store] at same
  refine ⟨early, v, step, ?_⟩
  -- What the join leaves of the strands and the members.
  have strands := (congrArg Machine.strands closed.rest).trans rfl
  have members : v.members = n.members := (congrArg Machine.members closed.rest).trans rfl
  have self := (StrandOrigins.strand?_same strands st.id).trans (strand_self w.look (StepWalk.goto_id _ _))
  have others : ∀ t, t ≠ st.id → v.strand? t = n.strand? t := fun t ne =>
    (StrandOrigins.strand?_same strands t).trans
      (strand_other _ _ fun e => ne (e.trans (StepWalk.goto_id _ _)))
  have level : ∀ z, v.levelMember L z = n.levelMember L z := by
    intro z
    unfold Machine.levelMember
    rw [members]
  -- The other sites.
  obtain ⟨rest, kept, distinct⟩ : ∃ rest : List (LevelSite P),
      (∀ p, p ∈ rest ↔ p ∈ os ∧ p.site.starter.id ≠ o.site.starter.id) ∧
        (rest.map (·.site.starter.id)).Nodup :=
    ⟨os.filter fun p => p.site.starter.id != o.site.starter.id, fun p => by simp [List.mem_filter],
      List.Pairwise.sublist (List.Sublist.map (fun p : LevelSite P => p.site.starter.id) List.filter_sublist)
        sites.distinct⟩
  have keeps : ∀ p ∈ rest, p.OpenAt c env T L v ∧ p.SameAt n v ∧
      ∀ r, p.lower n = some r → ∃ r', p.lower v = some r' ∧ p.SameLowered r r' := by
    intro p hp
    obtain ⟨hp, ne⟩ := (kept p).mp hp
    exact outsideKeepsOpen C P Q c env J T L n v p (.strand st.id) above (sites.sites p hp)
      (fun h => by cases h) ⟨fun e => ne ((show st.id = _ from e).symm.trans w.id),
        apart_members b hp w.look w.live w.mode⟩ early step
  have only : ∀ p ∈ os, p ∈ rest ∨ p = o := by
    intro p hp
    by_cases e : p.site.starter.id = o.site.starter.id
    · exact .inr (nodup_inj sites.distinct p hp o ho e)
    · exact .inl ((kept p).mpr ⟨hp, e⟩)
  obtain ⟨rootsOff, actsOff, _⟩ := k.lower_other low
  have sites' : v.LevelSites c env T L rest := by
    refine ⟨distinct, fun p hp => (keeps p hp).1, fun y hy z member waits => ?_⟩
    rw [level] at member
    rw [strands] at hy
    rcases Strands.mem_setL (xs := n.strands) (st := Strand.goto { st with steps := st.steps + 1, mode := .run } _)
        hy with ⟨rfl, _⟩ | ⟨old, ne⟩
    · rw [HeldLive.goto_mode] at waits
      cases waits
    · obtain ⟨p, hp, id⟩ := sites.covers y old z member waits
      have away : y.id ≠ st.id := fun e => ne (e.trans (StepWalk.goto_id
        { st with steps := st.steps + 1, mode := .run } o.site.next).symm)
      exact ⟨p, (kept p).mpr ⟨hp, fun e => away (id.symm.trans (e.trans w.id.symm))⟩, id⟩
  refine related_of ⟨above.faithful, serial_tail (src := .strand st.id) above.outside early step⟩
    (closed.shared shared) sites' ⟨fun p hp => ?_, fun x off => ?_, fun a off => ?_, fun t member => ?_,
      fun t none other => ?_, fun x => ?_⟩ fun p hp => held p ((kept p).mp hp).1
  · obtain ⟨r₁, low₁, roots₁, acts₁, starter₁⟩ := holds.sites p ((kept p).mp hp).1
    obtain ⟨r₂, low₂, same₂⟩ := (keeps p hp).2.2 r₁ low₁
    refine ⟨r₂, low₂, fun x hx => (roots₁ x hx).trans (same₂.roots x hx).symm,
      fun a ha => (acts₁ a ha).trans (same₂.acts a ha).symm, ?_⟩
    rw [same₂.starter]
    exact starter₁
  · refine Eq.trans ?_ (same.root x trivial).symm
    by_cases hx : o.region x
    · exact roots x hx
    · refine (holds.roots x fun p hp => ?_).trans (rootsOff x hx).symm
      rcases only p hp with hp | rfl
      · exact off p hp
      · exact hx
  · refine Iff.trans ?_ (same.act a "" trivial).symm
    by_cases ha : o.actRegion a
    · exact acts a ha
    · refine (holds.acts a fun p hp => ?_).trans (actsOff a ha).symm
      rcases only p hp with hp | rfl
      · exact off p hp
      · exact ha
  · rw [level] at member
    exact holds.gone t member
  · rw [level] at none
    by_cases e : t = st.id
    · subst e
      rw [self]
      rw [here, ← w.id] at starter
      exact starter.trans (congrArg some (goto_bare _ _ _).symm)
    · rw [others t e]
      refine holds.strands t none fun p hp id => ?_
      rcases only p hp with hp | rfl
      · exact other p hp id
      · exact e (id.symm.trans w.id.symm)
  · rw [members]
    exact holds.members x

end levels

end SerialJoins

open SerialSites SerialJoins in
/-- `serialJoin` with the sites compared at a list of places. -/
theorem serialJoin_at {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain}
    {L : Nat} {m n : Machine P} (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    (ps : List Place) :
    (∀ s, n.JoinReady s → ¬ m.AtJoin s →
      ¬ AfterIncomplete n (n.originOf s) ∧
        ∃ n', stepAt c (env.below (L + 1)) n (.strand s) = some n' ∧ LevelRelatedAt c env T L ps m n') ∧
    ∀ (s : StrandId) (n' : Machine P), ¬ AfterIncomplete n (n.originOf s) → serialKind c n (.strand s) = .join →
      stepAt c (env.below (L + 1)) n (.strand s) = some n' → m.AtJoin s →
      ¬ AfterIncomplete m (m.originOf s) ∧
        ∃ m', stepAt c (env.below L) m (.strand s) = some m' ∧ LevelRelatedAt c env T L ps m' n' := by
  obtain ⟨shared, os, distinct, opens, cover, defined, together, held⟩ := pair.related ps
  have above : LevelAbove c env J T L n := ⟨faithful, pair.outside⟩
  have sites : n.LevelSites c env T L os := ⟨distinct, fun o ho => ⟨(opens o ho).1, (opens o ho).2⟩, cover⟩
  have holds : m.LevelAt L n os := (relatedByRegion C P Q c env J T L m n os above sites).mp ⟨defined, together⟩
  have between : n.ended = none → Between c env J T L m n n os := fun live =>
    ⟨everywhere faithful _, pair.outside, live, .refl n, pair.outside.reaches, sites, holds⟩
  refine ⟨?_, ?_⟩
  · rintro s ⟨live, x, ids, cells, next, look, active, _, mode, ready⟩ away
    have b := between live
    obtain rfl : x.id = s := Lineage.foundId look
    by_cases here : ∃ o ∈ os, o.site.starter.id = x.id
    · obtain ⟨o, ho, id⟩ := here
      obtain ⟨st, w, k⟩ := b.waiter ho
      have look' := w.look
      rw [w.id, id, look] at look'
      obtain rfl : x = st := Option.some.inj look'
      refine join_closes above shared b ho w k ?_ held
      rw [← (Mode.joining.inj (mode.symm.trans w.mode)).1]
      exact Lineage.clear ready
    · exfalso
      obtain ⟨_, _, facts⟩ := b.all n b.reach
      have none : n.levelMember L x.id = false := by
        cases l : n.levelMember L x.id with
        | false => rfl
        | true => exact absurd mode (member_runs facts live l look active _ _ _)
      have same := b.plain none fun o ho e => here ⟨o, ho, e⟩
      rw [look] at same
      cases found : m.strand? x.id with
      | none =>
        rw [found] at same
        cases same
      | some y =>
        rw [found] at same
        exact away ⟨y, ids, cells, next, found, (congrArg Strand.mode (Option.some.inj same) :).trans mode⟩
  · rintro s n' early kind step ⟨y, ids, cells, next, lookM, mode⟩
    have live : n.ended = none := by
      cases was : n.ended with
      | none => rfl
      | some e =>
        rw [endedTakesNoStep C P c (env.below (L + 1)) n (.strand s) (by rw [was]; rfl)] at step
        cases step
    have b := between live
    have host : StepSource.strand s ≠ .terminate := fun h => by cases h
    obtain ⟨x, look', active, idle⟩ := stepping b.all b.reach step host
    have look : n.strand? s = some x := look'
    obtain rfl : x.id = s := Lineage.foundId look
    by_cases here : ∃ o ∈ os, o.site.starter.id = x.id
    · exfalso
      obtain ⟨o, ho, id⟩ := here
      obtain ⟨st, w, k⟩ := b.waiter ho
      have look₂ := w.look
      rw [w.id, id, look] at look₂
      obtain rfl : x = st := Option.some.inj look₂
      obtain ⟨y', hy, bare, _⟩ := b.starter ho w k
      obtain rfl : y = y' := Option.some.inj (lookM.symm.trans hy)
      rw [split_done (idle _ _ _ w.mode w.idle)] at bare
      have runs : y.mode = .run := (congrArg Strand.mode bare :).trans (HeldLive.goto_mode _ _)
      rw [mode] at runs
      cases runs
    · have none := (b.back lookM).1
      have same := b.plain none fun o ho e => here ⟨o, ho, e⟩
      rw [lookM, look] at same
      have waits : x.mode = .joining ids cells next :=
        (congrArg Strand.mode (Option.some.inj same) :).symm.trans mode
      obtain ⟨m', stepM, shared', sites', holds'⟩ := outsideStepLowers C P Q c env J T L m n n' os (.strand x.id)
        faithful pair sites holds host
        (fun o ho => ⟨fun e => here ⟨o, ho, e.symm⟩, apart_members b ho look active waits⟩) early
        (fun launch => by
          rw [kind] at launch
          cases launch) step
      refine ⟨fun late => early ?_, m', stepM,
        related_of ⟨faithful, serial_tail (src := .strand x.id) pair.outside early step⟩ shared' sites' holds' held⟩
      rw [b.plain_origin none look idle] at late
      rw [Machine.originOf, look]
      exact b.late_above late

theorem serialJoin : SerialJoin := by
  intro C P Q _ c env J T L m n faithful pair
  have at_ := serialJoin_at faithful pair
  exact ⟨fun s ready away => ⟨((at_ []).1 s ready away).1,
      LevelRelated.of_each_above fun ps => ((at_ ps).1 s ready away).2⟩,
    fun s n' early kind step join => ⟨((at_ []).2 s n' early kind step join).1,
      LevelRelated.of_each fun ps => ((at_ ps).2 s n' early kind step join).2⟩⟩

end Kernel
