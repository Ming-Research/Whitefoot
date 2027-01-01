module

public import Whitefoot.ConcurrencyProof.SerialBelow
public import Whitefoot.ConcurrencyProof.SerialReduce
public import Whitefoot.ConcurrencyProof.MemberTransfer
public import Whitefoot.ConcurrencyProof.ReplayKeep

/-!
# The member that runs, its two runs alone, and its starter below

A member of an open site has two runs alone: `actual` from its launch and
`varied` from copies that hold what the cells hold in order. Each of its steps
raises the count of its record (`solo_counts`), so a run alone is known by the
record it reached (`solo_one`): the machine `varied` is the one that
`MemberSite.Contributions` pairs with `actual` (`Twin`, `twin`).

`memberStands` reads the starter's record below from the site put back and the
member's from the launch.
-/

@[expose] public section


namespace Kernel.SerialMember

open SerialSites

section solo
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {T : CellDomain} {a v w n : Machine P}
  {b : MemberSite P} {z : StrandId} {t : Strand P} {k : MemberKey} {s : Store}

theorem stepped_live (step : stepAt c env v (.strand z) = some w) : v.ended = none := by
  cases was : v.ended with
  | none => rfl
  | some e =>
    rw [endedTakesNoStep C P c env v (.strand z) (by rw [was]; rfl)] at step
    cases step

/-- A member's step ends no execution: a member makes no host call, and only
the entry's last return ends one. -/
theorem member_unended (step : stepAt c env v (.strand z) = some w) (look : v.strand? z = some t)
    (member : t.member = true) (ne : z ≠ []) : w.ended = none := by
  cases ended : w.ended with
  | none => rfl
  | some e =>
    exfalso
    rcases endsOnlyByItsSource C P c env v w (.strand z) step (stepped_live step)
      (by rw [ended]; exact Option.some_ne_none e) with eq | ⟨s, fs, ctl, eq, last, how⟩
    · cases eq
    · obtain rfl : z = s := StepSource.strand.inj eq
      obtain ⟨y, f, store, evs, look', idle, mode, frames, row⟩ := last
      obtain rfl : t = y := Option.some.inj (look.symm.trans look')
      rcases how with ⟨root, _⟩ | ⟨fn, args, status, dest, rfl⟩
      · exact ne root
      · obtain ⟨m₂, e₂, raw, _⟩ := ReplaySteps.rowNextOfPlain step look idle mode frames row rfl
        simp [applyControl, member] at raw

theorem inv_along (path : StepsAlone c env z (fun _ => True) v w) : FrameStep.Inv v → FrameStep.Inv w := by
  induction path with
  | refl => exact id
  | step _ _ _ _ move _ ih => exact fun inv => ih (FrameStep.stepAt_rel (src := .strand z) inv move).now

/-- A run alone that takes a step leaves the member's record with a higher
count of steps. -/
theorem solo_counts (ne : z ≠ []) (path : StepsAlone c env.solo z (fun _ => True) v w) :
    FrameStep.Inv v → ∀ t, v.strand? z = some t → ReplayControl.ChildRecord z t →
      ∃ t', w.strand? z = some t' ∧ (v = w ∨ t.steps < t'.steps) := by
  induction path with
  | refl => exact fun _ t look _ => ⟨t, look, .inl rfl⟩
  | step a b d _ move _ ih =>
    intro inv t look ok
    obtain ⟨t', look', ok'⟩ := ReplayControl.childStep look ok move
    have open' : b.ended = none := member_unended (env := env.solo) move look ok.member ne
    have one : t'.steps = t.steps + 1 :=
      (SerialJoins.own_counted inv move look look').2.2.resolve_left fun h => h open'
    obtain ⟨t'', look'', h⟩ := ih (FrameStep.stepAt_rel (src := .strand z) inv move).now t' look' ok'
    refine ⟨t'', look'', .inr ?_⟩
    rcases h with eq | lt
    · rw [← eq, look'] at look''
      rw [← Option.some.inj look'', one]
      exact Nat.lt_succ_self _
    · omega

/-- Two runs alone from one machine that reach the same record of the member
reach the same machine. -/
theorem solo_one (ne : z ≠ []) (inv : FrameStep.Inv a) (look : a.strand? z = some t)
    (ok : ReplayControl.ChildRecord z t) (hv : StepsAlone c env.solo z (fun _ => True) a v)
    (hw : StepsAlone c env.solo z (fun _ => True) a w) (same : v.strand? z = w.strand? z) : v = w := by
  have key : ∀ {v w : Machine P}, StepsAlone c env.solo z (fun _ => True) a v →
      StepsAlone c env.solo z (fun _ => True) v w → v.strand? z = w.strand? z → v = w := by
    intro v w first more same
    obtain ⟨p, hp, kp⟩ := ReplayControl.childAlong first t look ok
    obtain ⟨q, hq, h⟩ := solo_counts ne more (inv_along first inv) p hp kp
    rcases h with eq | lt
    · exact eq
    · rw [← same, hp] at hq
      rw [Option.some.inj hq] at lt
      exact absurd lt (Nat.lt_irrefl _)
  rcases ReplaySides.soloComparable hv hw with more | more
  · exact key hv more same
  · exact (key hw more same.symm).symm

/-! ## The launch -/

theorem member_nonroot (starts : b.Starts z k) : z ≠ [] := by
  rw [starts.2.2.2.2.1]
  simp

/-- A member's launch, as the start of its runs alone. -/
theorem member_start (occ : b.Occurs c env n) (starts : b.Starts z k) : MemberStart c env n z k b.start :=
  ⟨b.before, b.starter.id, occ.1, occ.2.2.2.2.2.2.2.1, occ.2.2.2.2.2.2.2.2, starts.2.2.2.2.2.1,
    starts.2.2.2.2.2.2, starts.2.2.1⟩

/-- A member has its record and its first activation at its launch. -/
theorem born (occ : b.Occurs c env n) (starts : b.Starts z k) :
    (∃ t, b.start.strand? z = some t ∧ ReplayControl.ChildRecord z t) ∧ (z, 0) ∈ b.start.store.acts := by
  have birth := member_start occ starts
  obtain ⟨reach, look, _, _, _, _, _, step, _⟩ := occ
  obtain ⟨t, look', _⟩ := Birth.bornFrame (src := .strand b.starter.id) reach step starts.2.2.2.2.2.2
    starts.2.2.2.2.2.1 starts.2.2.1
  have absent := Birth.bornAbsent (src := .strand b.starter.id) reach step starts.2.2.2.2.2.2
    starts.2.2.2.2.2.1 starts.2.2.1
  refine ⟨⟨t, look', PendingStep.soloRecord birth (.refl _) look'⟩, ?_⟩
  obtain ⟨_, _, _, mv⟩ := (StrandOrigins.moved (src := .strand b.starter.id)
    (FrameStep.inv_reaches reach (FrameStep.inv_start c)) (StrandOrigins.everyone reach) step).resolve_left
      (fun h => by cases h)
  have ne : z ≠ b.starter.id := by
    intro eq
    rw [eq, look] at absent
    cases absent
  rcases mv.others z t ne look' with old | ⟨begun, _⟩
  · rw [absent] at old
    cases old
  · exact begun.live

/-- The launch with other values at the member's copies keeps the frame
invariant. -/
theorem copies_inv (occ : b.Occurs c env n) (starts : b.Starts z k) (legal : b.CopyStarts T z s) :
    FrameStep.Inv ({ b.start with store := s } : Machine P) := by
  have inv := (ReplayCleanup.birthSafe (member_start occ starts)).2
  rcases legal.1 with eq | ⟨init, eq⟩
  · rw [eq]
    exact inv
  · have e : s = Segments.copyStore b.start.store z init b.cells.length := eq
    rw [e]
    refine ⟨inv.record, Segments.copyStore_bound inv.bound (born occ starts).2 _, fun act h => inv.acts act ?_,
      inv.ids, inv.frames, inv.first⟩
    rw [← Segments.copyStore_acts (s := b.start.store) (z := z) (init := init) (n := b.cells.length)]
    exact h

/-! ## The two runs -/

/-- Two runs alone of one member from two values of its copies, compared. -/
structure Twin (z : StrandId) (a v : Machine P) : Prop where
  strand : v.strand? z = a.strand? z
  trace : v.trace = a.trace
  origins : v.origins = a.origins
  objects : v.objects = a.objects
  walks : v.walks = a.walks
  acts : v.store.acts = a.store.acts
  reads : ∀ p : Place, (∀ act name, p.root = .binding act name → ¬ z <+: act.1) →
    v.store.get? p = a.store.get? p

theorem Twin.symm (h : Twin z a v) : Twin z v a :=
  ⟨h.strand.symm, h.trace.symm, h.origins.symm, h.objects.symm, h.walks.symm, h.acts.symm, fun p off => (h.reads p off).symm⟩

/-- Each access of a member's run alone keeps off the parts of the cells, and
stands for one place under a part where it is under a copy. -/
def CopyAccesses (b : MemberSite P) (z : StrandId) (a : Machine P) : Prop :=
  ∀ e ∈ a.trace.toList.drop b.start.trace.size, ∀ x, e.kind = .access x →
    ReplayKeep.OnSite b (·.In b.cells) z x.place

/-- An access of a member's run alone under its copy of a cell is under that of
a part the site's join may combine. -/
theorem CopyAccesses.used (all : CopyAccesses b z a) (starts : b.Starts z k)
    (path : StepsAlone c env.solo z (fun _ => True) b.start a) {e : Event}
    (he : e ∈ a.trace.toList.drop b.start.trace.size) {x : Access} (kind : e.kind = .access x) :
    ReplayKeep.OnSite b (b.Uses c env) z x.place := by
  refine ⟨(all e he x kind).1, fun i lt root => ?_⟩
  obtain ⟨X, inside, index, cover⟩ := (all e he x kind).2 i lt root
  exact ⟨X, ⟨inside, .inr ⟨z, k, a, starts.2.2.2.2.2.2, starts.2.2.2.2.2.1, path, e, he, x, kind, cover⟩⟩, index,
    cover⟩

/-- Such a place, where it is among those a site is compared at, is under the
copy of a part the site is compared at. -/
theorem held_onSite {o : LevelSite P} {p : Place} (on : ReplayKeep.OnSite o.site (o.site.Uses c env) z p)
    (listed : z ∈ o.ids) (held : o.Holds c env [p]) : ReplayKeep.OnSite o.site (· ∈ o.parts) z p := by
  refine ⟨on.1, fun i lt root => ?_⟩
  obtain ⟨X, used, index, cover⟩ := on.2 i lt root
  exact ⟨X, held X used z listed p (List.mem_singleton_self p) cover, index, cover⟩

theorem partner (sound : b.Contributions c env T) (starts : b.Starts z k) (legal : b.CopyStarts T z s)
    (path : StepsAlone c env.solo z (fun _ => True) b.start a) :
    ∃ v, StepsAlone c env.solo z (fun _ => True) { b.start with store := s } v ∧ Twin z a v ∧
      CopyAccesses b z a := by
  obtain ⟨_, own, pairs⟩ := sound z k starts.2.2.2.2.2.2 starts.2.2.2.2.2.1
  obtain ⟨_, v, path', strand, trace, origins, objects, acts, reads, access, _⟩ := pairs b.start.store s own legal a path
  exact ⟨v, path', ⟨strand, trace, origins, objects.1, objects.2, acts, reads⟩, access⟩

/-- The run from other copies that reached the record of `a` is the one
compared with it. -/
theorem twin (sound : b.Contributions c env T) (occ : b.Occurs c env n) (starts : b.Starts z k)
    (legal : b.CopyStarts T z s) (path : StepsAlone c env.solo z (fun _ => True) b.start a)
    (alone : StepsAlone c env.solo z (fun _ => True) { b.start with store := s } v)
    (same : v.strand? z = a.strand? z) : Twin z a v ∧ CopyAccesses b z a := by
  obtain ⟨v', path', twin, access⟩ := partner sound starts legal path
  obtain ⟨⟨t, look, ok⟩, _⟩ := born occ starts
  have eq : v' = v := solo_one (member_nonroot starts) (copies_inv occ starts legal) look ok path' alone
    (twin.strand.trans same.symm)
  rw [← eq]
  exact ⟨twin, access⟩

/-- What a step a strand owes is, a program's or an object's cleanup, depends
on the objects alone. -/
theorem program_same (h : v.objects = a.objects) : Pending.programPlace v = Pending.programPlace a := by
  have same : ∀ p, v.cleanupObject? p = a.cleanupObject? p := by
    intro p
    unfold Machine.cleanupObject? Machine.obj?
    rw [h]
  funext p
  cases p with
  | release p walk => exact congrArg Option.isNone (same p)
  | _ => rfl

end solo

/-! ## The member and its starter -/

section running
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n u : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y st : Strand P} {later : List (Strand P)}
  {k : MemberKey}

theorem goto_frames {p q : Strand P} (h : p.frames = q.frames) (next : P) :
    (p.goto next).frames = (q.goto next).frames := by
  have each : ∀ r : Strand P, (r.goto next).frames =
      match r.frames with
      | f :: rest => { f with point := next } :: rest
      | [] => [] := by
    intro r
    unfold Strand.goto
    cases eq : r.frames <;> simp [eq]
  rw [each, each, h]

/-- The starter a member that has not completed waits under is the site's, at
any machine whose lineage is recorded. -/
theorem starter_at (h : Lineage.State c env u u) (w : Waiter L o u st) (listed : x.id ∈ o.ids)
    (gx : u.strand? x.id = some x) (lx : x.completed = false) (taken : Lineage.Taken u x.id k) :
    ∃ b ids, Lineage.Waiting b u x st ids ∧ b.cells = o.site.cells := by
  obtain ⟨b, _, _, _, parent, ids, wait⟩ := h.launch x gx lx k taken
  obtain ⟨i, e⟩ := w.members _ listed
  obtain ⟨_, j, e'⟩ := wait.edge (h.get wait.lookup)
  have origins := (Lineage.sameEdge (e.symm.trans e')).1
  have own := (h.get wait.atParent).owner
  rw [← origins] at own
  have same := own.unique (h.get w.look).owner ⟨_, wait.atParent⟩ ⟨_, w.look⟩
  have found := wait.atParent
  rw [same, w.look] at found
  obtain rfl := Option.some.inj found
  exact ⟨b, ids, wait, (Mode.joining.inj (wait.mode.symm.trans w.mode)).2.1⟩

/-- `starter_at` between the two machines of the comparison. -/
theorem waits_under (h : Between c env J T L m n u os) (w : Waiter L o u st) (listed : x.id ∈ o.ids)
    (gx : u.strand? x.id = some x) (lx : x.completed = false) (taken : Lineage.Taken u x.id k) :
    ∃ b ids, Lineage.Waiting b u x st ids ∧ b.cells = o.site.cells :=
  starter_at h.state w listed gx lx taken

/-- An execution at the level `L + 1` stands at `n`, which has not ended, and
`os` are its open sites. -/
structure Stage (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat) (n : Machine P)
    (os : List (LevelSite P)) : Prop where
  all : Everywhere (P := P) c (env.below (L + 1)) J T
  reach : Reaches c (env.below (L + 1)) (Machine.start c) n
  live : n.ended = none
  sites : n.LevelSites c env T L os

theorem Stage.waiter (h : Stage c env J T L n os) (ho : o ∈ os) : ∃ st, Waiter L o n st ∧ Known o n st := by
  have site := h.sites.sites o ho
  obtain ⟨st, w⟩ := SerialSites.waiter h.all h.reach h.live (.refl n) site.level site.isOpen
  obtain ⟨st', k⟩ := known h.all h.reach site.isOpen
  have look := w.look
  rw [w.id, k.look] at look
  obtain rfl : st' = st := Option.some.inj look
  exact ⟨st', w, k⟩

/-- What the proofs about the running member read of a machine: its record,
its site and the two runs. -/
structure Runner (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat) (n : Machine P)
    (os : List (LevelSite P)) (o : LevelSite P) (x st : Strand P) (k : MemberKey) : Prop where
  stage : Stage c env J T L n os
  waiter : Waiter L o n st
  known : Known o n st
  site : o.Open c (env.below (L + 1)) T n
  listed : x.id ∈ o.ids
  look : n.strand? x.id = some x
  live : x.completed = false
  starts : o.site.Starts x.id k
  taken : Lineage.Taken n x.id k
  level : k.origin.length = L
  position : MemberPosition c (env.below (L + 1)) n x.id k x o.site.start o.actual
  twin : Twin x.id o.actual o.varied
  access : CopyAccesses o.site x.id o.actual

theorem runner_at (s : Stage c env J T L n os) (mem : o ∈ os) (first : (o.split n).2 = x :: later) :
    ∃ st k, Runner c env J T L n os o x st k := by
  obtain ⟨st, w, known⟩ := s.waiter mem
  have at' := s.sites.sites o mem
  obtain ⟨listed, look⟩ := split_mem (o := o) (n := n) (x := x) (.inr (by rw [first]; exact List.mem_cons_self))
  have live : x.completed = false := by
    have eqs := first
    rw [split_eq] at eqs
    exact first_drop eqs
  obtain ⟨_, ⟨k, starts, pos⟩, copies, r, legal, _, _, alone, record, _⟩ :=
    at'.isOpen.running x later first
  have occ := at'.isOpen.launch
  have taken : Lineage.Taken n x.id k :=
    ⟨(s.all.preserves s.reach s.live).recorded occ occ.2.2.2.2.2.2.2.2 (.refl _) starts, starts.2.2.1⟩
  obtain ⟨_, _, facts⟩ := s.all n s.reach
  obtain ⟨twin, access⟩ := twin (facts.sites o.site occ).2 occ starts legal pos.alone alone record
  exact ⟨st, k, s, w, known, at'.isOpen, listed, look, live, starts, taken, by rw [starts.1]; exact at'.level, pos,
    twin, access⟩

theorem running_between (faithful : ChoiceFaithful (P := P) c env J T)
    (run : m.Running c env T L n os o x later y) : Between c env J T L m n n os :=
  ⟨everywhere faithful _, run.pair.outside, run.unended, .refl n, run.pair.outside.reaches, run.sites, run.holds⟩

theorem runner (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y) :
    ∃ st k, Runner c env J T L n os o x st k :=
  runner_at ⟨everywhere faithful _, run.pair.outside.reaches, run.unended, run.sites⟩ run.listed run.first

end running

end Kernel.SerialMember

namespace Kernel

open SerialSites SerialMember in
theorem memberStands : MemberStands := by
  intro C P Q _ c env J T L m n os o x later y faithful run
  obtain ⟨st, k, h⟩ := runner faithful run
  have between := running_between faithful run
  obtain ⟨b, ids, wait, cells⟩ := waits_under between h.waiter h.listed h.look h.live h.taken
  obtain ⟨y', look, bare, agree⟩ := between.starter run.listed h.waiter h.known
  rw [h.waiter.id, run.starter] at look
  obtain rfl : y = y' := Option.some.inj look
  rw [run.first] at bare
  obtain ⟨st', look', _, _, frames⟩ := h.site.waiting
  obtain rfl : st' = st := Option.some.inj (look'.symm.trans h.known.look)
  obtain ⟨t, lookA, control, _⟩ := h.position.control
  have stacked : y.frames = x.frames ++ later.flatMap (·.frames) ++
      (Strand.goto { st' with mode := .run } o.site.next).frames := congrArg Strand.frames bare
  refine ⟨⟨level_member.mpr ⟨k, h.taken, h.level⟩, ?_, h.live, h.listed, ?_⟩, ?_,
    ⟨(congrArg Strand.mode bare :), (congrArg Strand.pending bare :), agree.completed.trans h.waiter.live⟩,
    ⟨?_, ?_, ?_⟩, t, h.twin.strand.trans lookA, ?_⟩
  · exact wait.starter.trans ((Lineage.foundId wait.lookup).symm.trans h.waiter.id)
  · rw [wait.exact, cells, h.waiter.redirect]
  · rw [stacked, goto_frames (p := { st' with mode := .run }) (q := o.site.starter) frames]
  · exact (congrArg StrandReach.holding agree.reach).trans wait.holding.symm
  · exact (congrArg StrandReach.readOnly agree.reach).trans wait.readOnly.symm
  · exact (congrArg StrandReach.redirect agree.reach).trans h.waiter.redirect
  · unfold MemberControl at control ⊢
    rw [program_same h.twin.objects]
    exact control

end Kernel
