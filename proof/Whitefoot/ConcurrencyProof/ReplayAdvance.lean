module

public import Whitefoot.ConcurrencyProof.ReplayControl
public import Whitefoot.ConcurrencyProof.ReplayWindows
public import Whitefoot.ConcurrencyProof.ReplayPlaces
public import Whitefoot.ConcurrencyProof.ReplaySides
public import Whitefoot.ConcurrencyProof.JoinAvailable
public import Whitefoot.ConcurrencyProof.StrandOrigins

/-! # One step of the child extends the replay (#1168)

`memberReplayControl` proves `MemberReplayControl` of
`ConcurrencyLemmas.lean`. A step the child owes that is not replayed needs no
step of the starter (`advanceSkip`); one that is replayed has the starter's
cleanup of older objects run first, then the step it stands for
(`advanceOwed`). A row of the child has the starter's cleanup run, then the
starter's row with the same control (`advanceRow`): the starter's member
obligations make that control one that does not wait and is no atomic
statement's end, so it is a return or has an effect (`controlEffect`), and the
two steps change the frames, queues, activations and counts alike.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay.
-/

@[expose] public section


namespace Kernel
namespace ReplayAdvance

open Strands (setL)

variable {C P Q : Type}

/-- The launch was reached in the original environment. Continue its
activation and frame facts along the starter's isolated execution. -/
private theorem soloStack [Code C P] {c : C} {env : Env} {y : StrandId}
    {a q : Machine P} (path : StepsAlone c env y (fun _ => True) a q)
    (inv : FrameStep.Inv a) (all : StrandOrigins.Everyone a)
    (home : ∀ s, a.strand? y = some s → StrandOrigins.Homed s.frames) :
    ∀ s, q.strand? y = some s →
      StrandOrigins.StrandAt q y s ∧ StrandOrigins.Homed s.frames := by
  induction path with
  | refl => exact fun s look => ⟨all y s look, home s look⟩
  | step u v _ _ move _ ih =>
    have step : stepAt c env u (.strand y) = some v := move
    obtain ⟨s, t, found, moved⟩ :=
      (StrandOrigins.moved inv all step).resolve_left (by intro h; cases h)
    apply ih (FrameStep.stepAt_rel inv step).now (StrandOrigins.everyone_step inv all step)
    intro r look
    have eq : t = r := Option.some.inj (moved.here.symm.trans look)
    rw [← eq]
    exact moved.homed.homed (home s found)

/-- On the starter's stack the replayed frames precede the paused
suffix. ChildRecord supplies their activation origins, so the only
separation needed from the suffix is that its origins lie outside z. -/
theorem rowWindows [Code C P] {z : StrandId} {t : Strand P} {f : Frame P}
    {fs rest : List (Frame P)} (child : ReplayControl.ChildRecord z t)
    (frames : t.frames = f :: fs) (apart : ∀ g ∈ rest, ¬ z <+: g.origin)
    (c : C) (before after : Store) (s : Strand P) (ctl : Control P) :
    (windowStrand { s with steps := s.steps + 1 } (fs ++ rest) ctl
      (windowBoundary c before after s f (fs ++ rest) ctl)).windows.filter
        (ReplayPlaces.outsideWindow z) = s.windows.filter (ReplayPlaces.outsideWindow z) := by
  apply ReplayPlaces.outsideWindows_row
  intro g loc same
  rcases List.mem_append.mp loc with inner | outer
  · obtain ⟨inside, origin⟩ := child.origins g (by rw [frames]; exact List.mem_cons_of_mem _ inner)
    rw [origin]
    exact inside
  · apply False.elim
    apply apart g outer
    rw [← same]
    exact (child.origins f (by rw [frames]; exact List.mem_cons_self)).1

theorem notDone {x : Bool} (h : x = false) (d : x = true) : False := by
  rw [h] at d
  cases d

theorem notRunning {x : Bool} (h : x = true) (d : x = false) : False := by
  rw [h] at d
  cases d

/-- Only a drop stands for a drop on the starter's stack. -/
theorem onStackDrop_inv {b : MemberSite P} {z : StrandId} {x : Pending} {a : ActId}
    (h : Pending.onStack b z x = .drop a) : x = .drop a := by
  cases x with
  | release p w => cases h
  | endOfLife o r => exact h
  | drop a' => exact h

/-- A drop of a strand that keeps a frame leaves its record. -/
theorem dropStrands {m n : Machine P} {st : Strand P} {a : ActId} {e : List Effect}
    (h : pendingStep m st (.drop a) = .next n e) (frames : st.frames.isEmpty = false) :
    n.strands = setL m.strands st := by
  rcases ReplaySteps.pending_strands h with ⟨_, _, notDrop, _⟩ | ⟨_, _, eq⟩
  · exact absurd rfl (notDrop a)
  · rw [eq, ReplaySteps.dropKeeps st frames]

/-- A release or an end of life queues what it owes in front. -/
theorem owedStrands {m n : Machine P} {st : Strand P} {p : Pending} {e : List Effect}
    (h : pendingStep m st p = .next n e) (notDrop : ∀ a, p ≠ .drop a) :
    ∃ pend, n.strands = setL m.strands { st with pending := pend ++ st.pending } := by
  rcases ReplaySteps.pending_strands h with ⟨pend, _, _, eq⟩ | ⟨a, eqp, _⟩
  · exact ⟨pend, eq⟩
  · exact absurd eqp (notDrop a)

/-- The record a step sets, found after its commit. -/
theorem foundAt {m n : Machine P} {s : StrandId} {old new : Strand P} (e : List Effect)
    (h : n.strands = setL m.strands new) (look : m.strand? s = some old) (same : new.id = old.id) :
    (commit n e).strand? s = some new :=
  ReplaySteps.found look (same.trans (ReplaySteps.foundId look)) h

/-- The record a row's control sets, found after its commit. -/
theorem foundRow {x n : Machine P} {s id : StrandId} {old new : Strand P} {store : Store}
    {evs : List RowEvent} (e : List Effect)
    (h : n.strands = setL (ReplaySteps.rowMachine x id store evs).strands new)
    (look : x.strand? s = some old) (same : new.id = old.id) : (commit n e).strand? s = some new :=
  foundAt e h ((ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands x id store evs) s).trans look)
    same

section
variable [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : CellDomain} {m : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
  {b : MemberSite P} {ids : List StrandId} {n start after : Machine P} {z : StrandId}
  {varied : Store} {v q : Machine P} {current : Strand P} {rest : List (Frame P)}

/-- A position one child step later, from the child's record and the
storage there. -/
theorem advanceAt
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w u' w' : Machine P} (pos : ReplayAt c env b z varied v q current rest u w)
    (step : stepBy c env.solo u z = some u')
    (child : ∃ t, u'.strand? z = some t ∧
      (t.completed = false → ReplayRunning b z q current rest u' w' t) ∧
      (t.completed = true → ReplayReturned b z q current rest w' ∧
        ∀ a : ActId, z <+: a.1 → a ∈ u'.store.acts → a = (z, 0)))
    (counts : ∀ o, w'.counts o = if z.isPrefixOf o then u'.counts o else q.counts o)
    (storage : ReplayStorage c env b z v q current u' w') :
    ReplayAt c env b z varied v q current rest u' w' :=
  ⟨ReplayControl.snoc pos.begun trivial step,
    ReplayControl.remaining_next pos.remaining step given.input.complete, child, counts, pos.entry,
    storage⟩

/-- The child's record at a position, while it runs. -/
theorem runningAt {u w : Machine P} (pos : ReplayAt c env b z varied v q current rest u w)
    {t : Strand P} (look : u.strand? z = some t) (active : t.completed = false) :
    ReplayRunning b z q current rest u w t := by
  obtain ⟨t₀, look₀, running, _⟩ := pos.child
  have same : t₀ = t := Option.some.inj (look₀.symm.trans look)
  rw [same] at running
  exact running active

theorem recordAt
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w : Machine P} (pos : ReplayAt c env b z varied v q current rest u w) {t : Strand P}
    (look : u.strand? z = some t) : ReplayControl.ChildRecord z t := by
  obtain ⟨t₀, look₀, rec₀⟩ := ReplayControl.childAt given pos.begun
  have same : t₀ = t := Option.some.inj (look₀.symm.trans look)
  rw [← same]
  exact rec₀

/-- No frame below the member at the cut runs in its subtree. The only
live activation there is the top frame's, and the stack has no repeats. -/
theorem cutSeparation
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    (entry : ∀ a : ActId, z <+: a.1 → a ∈ q.store.acts → a = (z, 0)) :
    (∀ g ∈ rest, ¬ z <+: g.origin) ∧
      ∀ x ∈ current.windows, ¬ z <+: x.1.1 := by
  obtain ⟨_, birth, path, _⟩ := ReplaySides.starterPath given (.refl q)
  have rows : ∀ w, StepsAlone c env.solo y (fun _ => True) start w → SoloRow c env w y :=
    fun w past => (ReplaySides.soloFacts given.facts birth given.ready.live past).rows
  have keys := ReplayWindows.waiting birth path rows (s := current)
  obtain ⟨_, src, reached, step, _⟩ := birth
  have launch : Reaches c env (Machine.start c) start :=
    ReplayControl.reachesAppend reached (.step _ _ _ (.strand src) step (.refl _))
  have look : q.strand? y = some current := by
    rw [← given.paused.id]
    exact given.input.running.1
  obtain ⟨held, home⟩ := soloStack path (FrameStep.inv_reaches launch (FrameStep.inv_start c))
    (StrandOrigins.everyone launch) (StrandOrigins.homes launch y) current look
  obtain ⟨_, child, f, found, single, frames⟩ := given.input.frame
  obtain ⟨t, atStart, record⟩ := ReplayControl.childStart given
  have eq : t = child := Option.some.inj (atStart.symm.trans found)
  subst t
  obtain ⟨under, origin⟩ := record.origins f (by rw [single]; exact List.mem_singleton_self _)
  have live : ∀ h ∈ current.frames, h.act ∈ q.store.acts := fun h mem =>
    held.live h.act (List.mem_append_left _ (List.mem_map.mpr ⟨h, mem, rfl⟩))
  have head := entry f.act (by rw [origin]; exact under)
    (live f (by rw [frames]; exact List.mem_cons_self))
  have unique := (List.nodup_append.mp held.nodup).1
  rw [frames, List.map_cons] at unique
  have apart : ∀ g ∈ rest, ¬ z <+: g.origin := by
    intro g mem inside
    have member : g ∈ current.frames := by rw [frames]; exact List.mem_cons_of_mem _ mem
    have same := entry g.act (by rw [home g member]; exact inside) (live g member)
    exact (List.nodup_cons.mp unique).1 (List.mem_map.mpr ⟨g, mem, same.trans head.symm⟩)
  refine ⟨apart, ?_⟩
  intro x mem inside
  obtain ⟨g, below, key⟩ := ReplayWindows.receiver (keys look x mem)
  rw [frames, List.tail_cons] at below
  have member : g ∈ current.frames := by rw [frames]; exact List.mem_cons_of_mem _ below
  apply apart g below
  rw [key, home g member] at inside
  exact inside

theorem suffixApart
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w : Machine P} (pos : ReplayAt c env b z varied v q current rest u w) :
    ∀ g ∈ rest, ¬ z <+: g.origin :=
  (cutSeparation given pos.entry).1

/-- The two window invariants after a return with at least one member
frame remaining. They concern the real starter strand, including any
entries that predate this replay. -/
theorem returnWindows
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w : Machine P} (pos : ReplayAt c env b z varied v q current rest u w)
    {t : Strand P} (look : u.strand? z = some t) (s : Strand P) (clear : s.attempt = none)
    {f g : Frame P} {gs : List (Frame P)} (frames : t.frames = f :: g :: gs)
    (afterStore : Store) (results : List Owned)
    (kept : s.windows.filter (ReplayPlaces.outsideWindow z) = current.windows)
    (waiting : ∀ x ∈ s.windows, z <+: x.1.1 → ReplayPlaces.WaitingWindow x.1 t.frames) :
    let callers := (g :: gs) ++ rest
    let next := windowStrand { s with steps := s.steps + 1 } callers (.ret results)
      (windowBoundary c w.store afterStore s f callers (.ret results))
    next.windows.filter (ReplayPlaces.outsideWindow z) = current.windows ∧
      ∀ x ∈ next.windows, z <+: x.1.1 → ReplayPlaces.WaitingWindow x.1 (g :: gs) := by
  have child := recordAt given pos look
  have apart := suffixApart given pos
  have inside := (child.origins g (by rw [frames]; exact List.mem_cons_of_mem _ List.mem_cons_self)).1
  rw [frames] at waiting
  exact ⟨(rowWindows child frames apart c w.store afterStore s (.ret results)).trans kept,
    ReplayPlaces.waitingWindowReturn c w.store afterStore s clear f g gs rest results inside apart waiting⟩

/-- The objects the starter's statement holds live along its run from `q`. -/
theorem starterHeld (held : SoloHeldObjectsLive)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {w : Machine P} {inside : Machine P → Prop} (path : StepsAlone c env.solo b.starter.id inside q w)
    {s : Strand P} (look : w.strand? b.starter.id = some s) (active : s.completed = false) :
    ∀ o ∈ s.reach.holding, ∃ ob, w.obj? o = some ob ∧ ob.live = true := by
  obtain ⟨birth, _⟩ := ReplayControl.starterBirth given
  have lookY : w.strand? y = some s := by
    rw [← given.paused.id]
    exact look
  exact held C P Q c env J V den T m given.facts given.ready.live y k start birth w
    (ReplayControl.starterPath given path) s lookY active

/-- The objects the child reaches through its starter's statement live along
its run from varied copies, whose objects are its actual run's. -/
theorem childHeld (held : SoloHeldObjectsLive)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u : Machine P} (begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u)
    {t : Strand P} (look : u.strand? z = some t) (active : t.completed = false) :
    ∀ o ∈ t.reach.holding, ∃ ob, u.obj? o = some ob ∧ ob.live = true := by
  obtain ⟨key, birth, _, starts⟩ := ReplaySides.childBirth given
  obtain ⟨u₀, path₀, strand₀, _, _, objects₀, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch starts given.input.legal begun
  intro o ho
  obtain ⟨ob, hob, hl⟩ := held C P Q c env J V den T m given.facts given.ready.live z key b.start birth
    u₀ path₀ t (strand₀.trans look) active o ho
  refine ⟨ob, ?_, hl⟩
  unfold Machine.obj? at hob ⊢
  rw [← objects₀]
  exact hob

/-- The starter's redirects are those of the site's starter. -/
theorem starterRedirect
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {s t : Strand P}
    (hs : s = { current with
      frames := t.frames ++ rest, mode := t.mode, pending := s.pending, holding := s.holding,
      readOnly := s.readOnly, steps := s.steps, windows := s.windows }) :
    s.redirect = b.starter.reach.redirect := by
  have same : s.redirect = current.redirect := by
    have h := congrArg Strand.redirect hs
    exact h
  rw [same, ← ReplayPlaces.redirectOf current, given.input.running.2.2.2.2]

/-! ## A step the child owes -/

/-- A step the child owes that is not replayed: the starter stays. -/
theorem advanceSkip (held : SoloHeldObjectsLive) (cleanup : MemberReplayCleanup)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w u' : Machine P}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    (pos : ReplayAt c env b z varied v q current rest u w) (step : stepBy c env.solo u z = some u')
    {t : Strand P} (look : u.strand? z = some t) (active : t.completed = false)
    {x : Pending} {xs : List Pending} (hp : t.pending = x :: xs)
    (skip : Pending.replayed z u x = false) :
    ∃ w', StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) w w' ∧
      ReplayAt c env b z varied v q current rest u' w' := by
  obtain ⟨storage, t', look', queue'⟩ :=
    ((cleanup held C P Q c env J V den T m y k st b ids n start after z varied v q current rest given u w t
      path pos look active).2 x xs u' hp step).1 skip
  have run := runningAt pos look active
  have notDrop : ∀ a, x ≠ .drop a := by
    intro a eq
    rw [eq] at skip
    simp [Pending.replayed] at skip
  obtain ⟨n₁, e₁, pstep, rfl⟩ := ReplaySteps.pendingNext step look hp
  obtain ⟨pend, strandsU⟩ := owedStrands pstep notDrop
  have lookX := foundAt e₁ strandsU look rfl
  have sameT : t' = _ := Option.some.inj (look'.symm.trans lookX)
  rw [sameT] at queue'
  have acts : (commit n₁ e₁).store.acts = u.store.acts := by
    have h := ReplaySteps.pendingKeepsActs pstep notDrop
    exact h
  have counts : ∀ o, (commit n₁ e₁).counts o = u.counts o := by
    have h := ReplaySteps.pendingCounts pstep
    exact h
  obtain ⟨s, lookS, hs, holdS, roS, windows, queueS⟩ := run.stack
  refine ⟨w, .refl _, advanceAt given pos step ⟨_, lookX, fun _ =>
    ⟨⟨s, lookS, hs, holdS, roS, windows, ?_⟩, run.member, run.redirect, ?_, run.others, ?_⟩,
    fun d => (notDone active d).elim⟩ ?_ storage⟩
  · rw [queueS, hp, ReplayPlaces.filterSkip skip, queue']
  · intro a pre
    rw [acts]
    exact run.own a pre
  · intro a pre mem
    rw [acts] at mem
    rcases run.frames a pre mem with inF | inP | inC
    · exact .inl inF
    · rw [hp] at inP
      rcases List.mem_cons.mp inP with eq | later
      · exact absurd eq.symm (notDrop a)
      · exact .inr (.inl (List.mem_append_right _ later))
    · exact .inr (.inr inC)
  · intro o
    rw [pos.counts o, counts o]

/-- A step the child owes that is replayed: the starter runs its cleanup of
older objects, then the step this one stands for. -/
theorem advanceOwed (held : SoloHeldObjectsLive) (cleanup : MemberReplayCleanup)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w u' : Machine P}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    (pos : ReplayAt c env b z varied v q current rest u w) (step : stepBy c env.solo u z = some u')
    {t : Strand P} (look : u.strand? z = some t) (active : t.completed = false)
    {x : Pending} {xs : List Pending} (hp : t.pending = x :: xs)
    (keep : Pending.replayed z u x = true) :
    ∃ w', StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) w w' ∧
      ReplayAt c env b z varied v q current rest u' w' := by
  have crec := recordAt given pos look
  obtain ⟨⟨w₁, path₁, pos₁, s₁, look₁, head₁⟩, _⟩ :=
    cleanup held C P Q c env J V den T m y k st b ids n start after z varied v q current rest given u w t
      path pos look active
  have pathQ₁ := path.trans path₁
  have run₁ := runningAt pos₁ look active
  obtain ⟨s₀, lookS₀, hs₀, holdS₀, roS₀, windows, queue₀⟩ := run₁.stack
  have sameS : s₀ = s₁ := Option.some.inj (lookS₀.symm.trans look₁)
  rw [sameS] at hs₀ holdS₀ roS₀ windows queue₀
  obtain ⟨f, fs, hfr⟩ : ∃ f fs, t.frames = f :: fs := by
    cases h : t.frames with
    | nil => exact absurd h (crec.frames active)
    | cons f fs => exact ⟨f, fs, rfl⟩
  have top := crec.origins f (by rw [hfr]; exact List.mem_cons_self)
  have framesEq : s₁.frames = t.frames ++ rest := by
    have h := congrArg Strand.frames hs₀
    exact h
  have inside₁ := ReplayPlaces.insideAt look₁ framesEq hfr top.1
  have queueX : s₁.pending.filter (Pending.replayed z w₁) =
      Pending.onStack b z x :: (xs.filter (Pending.replayed z u)).map (Pending.onStack b z) := by
    rw [queue₀, hp, ReplayPlaces.filterKeep keep, List.map_cons]
  obtain ⟨h, ys, hs⟩ : ∃ h ys, s₁.pending = h :: ys := by
    cases e : s₁.pending with
    | nil =>
      rw [e] at queueX
      exact absurd queueX (List.cons_ne_nil _ _).symm
    | cons h ys => exact ⟨h, ys, rfl⟩
  have keepH : Pending.replayed z w₁ h = true := by
    rw [hs] at head₁
    exact head₁
  have hh : h = Pending.onStack b z x := by
    rw [hs, ReplayPlaces.filterKeep keepH] at queueX
    exact (List.cons.inj queueX).1
  have owes : s₁.pending = Pending.onStack b z x :: ys := by rw [hs, hh]
  obtain ⟨w', stepW, storage', t', s', look', lookS', queue'⟩ :=
    ((cleanup held C P Q c env J V den T m y k st b ids n start after z varied v q current rest given u w₁ t
      pathQ₁ pos₁ look active).2 x xs u' hp step).2 keep s₁ ys look₁ owes
  have pathW : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) w w' :=
    path₁.trans (.step _ _ _ inside₁ stepW (.refl _))
  obtain ⟨n₁, e₁, pstep, rfl⟩ := ReplaySteps.pendingNext step look hp
  obtain ⟨n₂, e₂, pstepS, rfl⟩ := ReplaySteps.pendingNext stepW look₁ owes
  have countsU := ReplaySteps.pendingCounts pstep
  have countsW := ReplaySteps.pendingCounts pstepS
  refine ⟨_, pathW, ?_⟩
  by_cases isDrop : ∃ a, x = .drop a
  · obtain ⟨a, rfl⟩ := isDrop
    have strandsU := dropStrands pstep (by show t.frames.isEmpty = false; simp [hfr])
    have strandsW := dropStrands (a := a) pstepS (by show s₁.frames.isEmpty = false; simp [framesEq, hfr])
    have lookX := foundAt e₁ strandsU look rfl
    have lookY := foundAt e₂ strandsW look₁ rfl
    have sameT : t' = _ := Option.some.inj (look'.symm.trans lookX)
    have sameS' : s' = _ := Option.some.inj (lookS'.symm.trans lookY)
    rw [sameT, sameS'] at queue'
    have actsU : (commit n₁ e₁).store.acts = u.store.acts.filter (· != a) :=
      by
        have h := ReplaySteps.dropStepActs pstep
        exact h
    have actsW : (commit n₂ e₂).store.acts = w₁.store.acts.filter (· != a) :=
      by
        have h := ReplaySteps.dropStepActs (act := a) pstepS
        exact h
    have dropPre : z <+: a.1 := crec.drops a (by rw [hp]; exact List.mem_cons_self)
    refine advanceAt given pos step ⟨_, lookX, fun _ =>
      ⟨⟨_, lookY, ?_, holdS₀, roS₀, windows, queue'⟩, run₁.member, run₁.redirect, ?_, ?_, ?_⟩,
      fun d => (notDone active d).elim⟩ ?_ storage'
    · exact ReplayPlaces.stackMove (tf := t.frames) hs₀ rfl framesEq (s₁.steps + 1) ys s₁.windows
    · intro a' pre
      rw [actsW, actsU, ReplaySteps.memDrop, ReplaySteps.memDrop]
      exact and_congr (run₁.own a' pre) Iff.rfl
    · intro a' away
      rw [actsW, ReplaySteps.memDrop, ← run₁.others a' away]
      exact ⟨fun h => h.1, fun h => ⟨h, fun eq => away (by rw [eq]; exact dropPre)⟩⟩
    · intro a' pre mem
      rw [actsU, ReplaySteps.memDrop] at mem
      rcases run₁.frames a' pre mem.1 with inF | inP | inC
      · exact .inl inF
      · rw [hp] at inP
        rcases List.mem_cons.mp inP with eq | later
        · exact absurd (Pending.drop.inj eq) mem.2
        · exact .inr (.inl later)
      · exact .inr (.inr inC)
    · intro o
      show n₂.counts o = if z.isPrefixOf o then n₁.counts o else q.counts o
      rw [countsW o, countsU o]
      exact pos₁.counts o
  · have notDrop : ∀ a, x ≠ .drop a := fun a eq => isDrop ⟨a, eq⟩
    have notDropS : ∀ a, Pending.onStack b z x ≠ .drop a := fun a eq => notDrop a (onStackDrop_inv eq)
    obtain ⟨pend, strandsU⟩ := owedStrands pstep notDrop
    obtain ⟨pend', strandsW⟩ := owedStrands pstepS notDropS
    have lookX := foundAt e₁ strandsU look rfl
    have lookY := foundAt e₂ strandsW look₁ rfl
    have sameT : t' = _ := Option.some.inj (look'.symm.trans lookX)
    have sameS' : s' = _ := Option.some.inj (lookS'.symm.trans lookY)
    rw [sameT, sameS'] at queue'
    have actsU : (commit n₁ e₁).store.acts = u.store.acts := by
      have h := ReplaySteps.pendingKeepsActs pstep notDrop
      exact h
    have actsW : (commit n₂ e₂).store.acts = w₁.store.acts :=
      by
        have h := ReplaySteps.pendingKeepsActs pstepS notDropS
        exact h
    refine advanceAt given pos step ⟨_, lookX, fun _ =>
      ⟨⟨_, lookY, ?_, holdS₀, roS₀, windows, queue'⟩, run₁.member, run₁.redirect, ?_, ?_, ?_⟩,
      fun d => (notDone active d).elim⟩ ?_ storage'
    · exact ReplayPlaces.stackMove (tf := t.frames) hs₀ rfl framesEq (s₁.steps + 1) _ s₁.windows
    · intro a' pre
      rw [actsW, actsU]
      exact run₁.own a' pre
    · intro a' away
      rw [actsW]
      exact run₁.others a' away
    · intro a' pre mem
      rw [actsU] at mem
      rcases run₁.frames a' pre mem with inF | inP | inC
      · exact .inl inF
      · rw [hp] at inP
        rcases List.mem_cons.mp inP with eq | later
        · exact absurd eq.symm (notDrop a')
        · exact .inr (.inl (List.mem_append_right _ later))
      · exact .inr (.inr inC)
    · intro o
      show n₂.counts o = if z.isPrefixOf o then n₁.counts o else q.counts o
      rw [countsW o, countsU o]
      exact pos₁.counts o

/-! ## A row of the child -/

/-- A row of the child: the starter, its cleanup of older objects run, takes
its row with the same control. -/
theorem advanceRow (kept : FrozenRootKept) (held : SoloHeldObjectsLive) (access : MemberReplayAccess)
    (cleanup : MemberReplayCleanup)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w u' : Machine P}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    (pos : ReplayAt c env b z varied v q current rest u w) (step : stepBy c env.solo u z = some u')
    {t : Strand P} (look : u.strand? z = some t) (active : t.completed = false)
    (hp : t.pending = []) :
    ∃ w', StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) w w' ∧
      ReplayAt c env b z varied v q current rest u' w' := by
  have crec := recordAt given pos look
  obtain ⟨⟨w₁, path₁, pos₁, s₁, look₁, head₁⟩, _⟩ :=
    cleanup held C P Q c env J V den T m y k st b ids n start after z varied v q current rest given u w t
      path pos look active
  have pathQ₁ := path.trans path₁
  have run₁ := runningAt pos₁ look active
  obtain ⟨s₀, lookS₀, hs₀, holdS₀, roS₀, windows, queue₀⟩ := run₁.stack
  have sameS : s₀ = s₁ := Option.some.inj (lookS₀.symm.trans look₁)
  rw [sameS] at hs₀ holdS₀ roS₀ windows queue₀
  obtain ⟨s₂, lookS₂, modeS, holdC, roC, marked, clear⟩ := ReplayControl.memberKeepsAt given pathQ₁
  have sameS₂ : s₂ = s₁ := Option.some.inj (lookS₂.symm.trans look₁)
  rw [sameS₂] at modeS holdC roC marked clear
  have modeT : t.mode = .run := by
    have h := congrArg Strand.mode hs₀
    exact h.symm.trans modeS
  -- The starter owes nothing once its cleanup has run.
  have idle : s₁.pending = [] := by
    cases e : s₁.pending with
    | nil => rfl
    | cons h ys =>
      rw [e] at head₁ queue₀
      have keepH : Pending.replayed z w₁ h = true := head₁
      rw [hp, ReplayPlaces.filterKeep keepH] at queue₀
      exact absurd queue₀ (List.cons_ne_nil _ _)
  obtain ⟨f, fs, hfr⟩ : ∃ f fs, t.frames = f :: fs := by
    cases h : t.frames with
    | nil => exact absurd h (crec.frames active)
    | cons f fs => exact ⟨f, fs, rfl⟩
  have top := crec.origins f (by rw [hfr]; exact List.mem_cons_self)
  have ownAct : z <+: f.act.1 := by
    rw [top.2]
    exact top.1
  have framesEq : s₁.frames = t.frames ++ rest := by
    have h := congrArg Strand.frames hs₀
    exact h
  have framesS : s₁.frames = f :: (fs ++ rest) := by
    rw [framesEq, hfr, List.cons_append]
  have inside₁ := ReplayPlaces.insideAt look₁ framesEq hfr top.1
  have pre : z.isPrefixOf f.origin = true := List.isPrefixOf_iff_prefix.mpr top.1
  have sameCount : w₁.counts f.origin = u.counts f.origin := by
    rw [pos₁.counts, ite_eq_left pre]
  -- The two rows.
  obtain ⟨store, evs, ctl, m₂, e, row, ctlStep, rfl⟩ := ReplaySteps.rowNext step look hp modeT hfr
  obtain ⟨w', stepW, sameCtl, storage'⟩ := access kept C P Q c env J V den T m y k st b ids n start after
    z varied v q current rest given u w₁ _ t s₁ pathQ₁ pos₁ look active hp look₁ idle step
  obtain ⟨store', evs', row'⟩ := sameCtl f fs store evs ctl modeT hfr row
  have lookY : w₁.strand? y = some s₁ := by
    rw [← given.paused.id]
    exact look₁
  obtain ⟨_, rows, names⟩ := ReplayControl.starterRows given pathQ₁
  obtain ⟨now, _, _, notEnd⟩ := rows s₁ f (fs ++ rest) store' evs' ctl lookY modeS idle framesS row'
  have plainCtl : ctl.outsideCopies = true :=
    ReplayPlaces.checkedControl (names s₁ f (fs ++ rest) store' evs' ctl lookY modeS idle framesS row')
  have pathW : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) w w' :=
    path₁.trans (.step _ _ _ inside₁ stepW (.refl _))
  obtain ⟨m₂', e', ctlStepS, rfl⟩ := ReplaySteps.rowNextOf stepW look₁ idle modeS framesS row'
  have pathQ' := path.trans pathW
  refine ⟨_, pathW, ?_⟩
  by_cases isRet : ∃ r, ctl = .ret r
  · obtain ⟨r, rfl⟩ := isRet
    cases fs with
    | cons g gs =>
      -- A return within the child.
      obtain ⟨childless, strandsU, countsU, actsU⟩ := ReplayEffects.ret_cons ctlStep rfl crec.member
      obtain ⟨_, strandsW, countsW, actsW⟩ :=
        ReplayEffects.ret_cons (g := g) (gs := gs ++ rest) ctlStepS rfl marked
      simp only [ReplaySteps.stamped_strands] at strandsU strandsW
      simp only [ReplaySteps.stamped_store, (PlaceFrame.rowFrame row).1] at actsU
      simp only [ReplaySteps.stamped_store, (PlaceFrame.rowFrame row').1] at actsW
      have lookX := foundAt e strandsU look rfl
      have lookS' := foundAt e' strandsW look₁ rfl
      have actsU' : ∀ a, a ∈ (commit m₂ e).store.acts ↔ a ∈ u.store.acts ∧ a ≠ f.act := by
        intro a
        exact actsU a
      have actsW' : ∀ a, a ∈ (commit m₂' e').store.acts ↔ a ∈ w₁.store.acts ∧ a ≠ f.act := by
        intro a
        exact actsW a
      refine advanceAt given pos step ⟨_, lookX, fun _ =>
        ⟨⟨_, lookS', ?_, holdS₀, roS₀, ?_, ?_⟩, run₁.member, run₁.redirect, ?_, ?_, ?_⟩,
        fun d => (notDone active d).elim⟩ ?_ storage'
      · exact ReplayPlaces.stackMove (F := (g :: gs) ++ rest) (tf := g :: gs) hs₀ rfl rfl
          (s₁.steps + 1) s₁.pending _
      · exact returnWindows given pos₁ look s₁ clear hfr store' r windows.1 windows.2
      · show s₁.pending.filter _ = (t.pending.filter _).map _
        simp only [idle, hp, List.filter_nil, List.map_nil]
      · intro a pre
        rw [actsU' a, actsW' a]
        exact and_congr (run₁.own a pre) Iff.rfl
      · intro a away
        rw [actsW' a, ← run₁.others a away]
        exact ⟨fun h => h.1, fun h => ⟨h, fun eq => away (by rw [eq]; exact ownAct)⟩⟩
      · intro a pre mem
        obtain ⟨memU, ne⟩ := (actsU' a).mp mem
        rcases run₁.frames a pre memU with inF | inP | ⟨f₀, hf₀, x, hx, eqa⟩
        · obtain ⟨f₀, hf₀, eqa⟩ := List.mem_map.mp inF
          rw [hfr] at hf₀
          rcases List.mem_cons.mp hf₀ with same | later
          · exact absurd (eqa.symm.trans (congrArg Frame.act same)) ne
          · exact .inl (List.mem_map.mpr ⟨f₀, later, eqa⟩)
        · exact .inr (.inl inP)
        · rw [hfr] at hf₀
          rcases List.mem_cons.mp hf₀ with same | later
          · rw [same, childless] at hx
            cases hx
          · exact .inr (.inr ⟨f₀, later, x, hx, eqa⟩)
      · intro o
        show m₂'.counts o = if z.isPrefixOf o then m₂.counts o else q.counts o
        rw [countsW o, countsU o, ReplaySteps.stamped_counts, ReplaySteps.stamped_counts]
        exact pos₁.counts o
    | nil =>
      -- The child's last return, and the starter's return to the suffix.
      obtain ⟨g, gs, hrest⟩ : ∃ g gs, rest = g :: gs := by
        cases h : rest with
        | nil => exact absurd h given.input.frame.1
        | cons g gs => exact ⟨g, gs, rfl⟩
      obtain ⟨_, _, _, starts⟩ := ReplaySides.childBirth given
      have named : ({ t with steps := t.steps + 1 } : Strand P).id.isEmpty = false := by
        show t.id.isEmpty = false
        rw [ReplaySteps.foundId look, starts.2.2.2.2.1]
        simp
      obtain ⟨⟨res, strandsU⟩, countsU, actsU⟩ := ReplayEffects.ret_last ctlStep crec.member named
      have different : f.origin ≠ g.origin := by
        intro eq
        apply suffixApart given pos₁ g (by rw [hrest]; exact List.mem_cons_self)
        rw [← eq]
        exact top.1
      have unchanged : windowStrand { s₁ with steps := s₁.steps + 1 } ([] ++ rest) (.ret r)
          (windowBoundary c w₁.store store' s₁ f ([] ++ rest) (.ret r)) =
          { s₁ with steps := s₁.steps + 1 } := by
        rw [List.nil_append, hrest, ReplayPlaces.windowBoundary_other _ _ _ _ _ _ _ _ different]
        rfl
      rw [unchanged] at ctlStepS
      obtain ⟨childless, strandsW, countsW, actsW⟩ :=
        ReplayEffects.ret_cons (g := g) (gs := gs) ctlStepS ((List.nil_append rest).trans hrest) marked
      simp only [ReplaySteps.stamped_strands] at strandsU strandsW
      simp only [ReplaySteps.stamped_store, (PlaceFrame.rowFrame row).1] at actsU
      simp only [ReplaySteps.stamped_store, (PlaceFrame.rowFrame row').1] at actsW
      have lookX := foundAt e strandsU look rfl
      have lookS' := foundAt e' strandsW look₁ rfl
      have actsW' : ∀ a, a ∈ (commit m₂' e').store.acts ↔ a ∈ w₁.store.acts ∧ a ≠ f.act := by
        intro a
        exact actsW a
      have actsRet : ∀ a, a ∈ (commit m₂' e').store.acts ↔ a ∈ q.store.acts ∧ a ≠ (z, 0) := by
        intro a
        rw [actsW' a]
        by_cases inside : z <+: a.1
        · constructor
          · rintro ⟨mem, ne⟩
            have memU := (run₁.own a inside).mp mem
            rcases run₁.frames a inside memU with inF | inP | ⟨f₀, hf₀, x, hx, _⟩
            · obtain ⟨f₀, hf₀, eqa⟩ := List.mem_map.mp inF
              rw [hfr, List.mem_singleton] at hf₀
              exact absurd (eqa.symm.trans (congrArg Frame.act hf₀)) ne
            · rw [hp] at inP
              cases inP
            · rw [hfr, List.mem_singleton] at hf₀
              rw [hf₀, childless] at hx
              cases hx
          · rintro ⟨memQ, ne⟩
            exact absurd (pos.entry a inside memQ) ne
        · have z0 : a ≠ (z, 0) := fun eq => inside (by rw [eq]; exact List.prefix_refl z)
          have fa : a ≠ f.act := fun eq => inside (by rw [eq]; exact ownAct)
          rw [← run₁.others a inside]
          exact ⟨fun h => ⟨h.1, z0⟩, fun h => ⟨h.1, fa⟩⟩
      have restored : s₁.windows = current.windows := by
        apply ReplayPlaces.outsideWindows_back (z := z) windows.1
        intro x mem inside
        have waiting := windows.2 x mem inside
        rw [hfr] at waiting
        exact waiting.single
      have returned : ReplayReturned b z q current rest (commit m₂' e') := by
        refine ⟨⟨s₁.steps + 1, lookS'.trans (congrArg some ?_)⟩, actsRet, ?_⟩
        · exact ReplayPlaces.stackBack hs₀ restored (modeT.trans given.input.running.2.1.symm)
            (idle.trans given.input.running.2.2.1.symm) holdC roC (s₁.steps + 1)
        · intro name
          obtain ⟨birth, _⟩ := ReplayControl.starterBirth given
          have inv := (ReplaySides.soloFacts given.facts birth given.ready.live
            (ReplayControl.starterPath given pathQ')).frame
          cases hr : (commit m₂' e').store.root? (.binding (z, 0) name) with
          | none => rfl
          | some h =>
            have mem := inv.bound (z, 0) name (by simp [hr])
            exact (((actsRet (z, 0)).mp mem).2 rfl).elim
      -- The child's execution keeps no activation of its subtree but its first.
      have firstOnly : ∀ a : ActId, z <+: a.1 → a ∈ (commit m₂ e).store.acts → a = (z, 0) := by
        intro a inside mem
        obtain ⟨memR, toFirst⟩ := actsU a mem
        rcases run₁.frames a inside memR with inF | inP | ⟨f₀, hf₀, x, hx, _⟩
        · obtain ⟨f₀, hf₀, eqa⟩ := List.mem_map.mp inF
          rw [hfr, List.mem_singleton] at hf₀
          have eqf : a = f.act := eqa.symm.trans (congrArg Frame.act hf₀)
          have first := toFirst eqf
          have idZ : t.id = z := ReplaySteps.foundId look
          rw [eqf, first]
          show (t.id, 0) = (z, 0)
          rw [idZ]
        · rw [hp] at inP
          cases inP
        · rw [hfr, List.mem_singleton] at hf₀
          rw [hf₀, childless] at hx
          cases hx
      refine advanceAt given pos step
        ⟨_, lookX, fun d => (notRunning rfl d).elim, fun _ => ⟨returned, firstOnly⟩⟩ ?_ storage'
      intro o
      show m₂'.counts o = if z.isPrefixOf o then m₂.counts o else q.counts o
      rw [countsW o, countsU o, ReplaySteps.stamped_counts, ReplaySteps.stamped_counts]
      exact pos₁.counts o
  · -- A control with an effect.
    have notRet : ∀ r, ctl ≠ .ret r := fun r h => isRet ⟨r, h⟩
    obtain ⟨E, hE⟩ := ReplayEffects.controlEffect_some f (u.counts f.origin) now notEnd notRet
    have shapeU : ReplayEffects.controlEffect f
        ((u.afterStampedRow t.id store evs (rowStamp c u store t f fs ctl)).counts f.origin) ctl = some E := by
      rw [ReplaySteps.stamped_counts]
      exact hE
    have shapeW : ReplayEffects.controlEffect f
        ((w₁.afterStampedRow s₁.id store' evs' (rowStamp c w₁ store' s₁ f (fs ++ rest) ctl)).counts f.origin) ctl = some E := by
      rw [ReplaySteps.stamped_counts, sameCount]
      exact hE
    obtain ⟨strandsU, countsU, actsU, _, childrenU⟩ :=
      ReplayEffects.local_moves (env := env.solo) (fun _ _ => rfl) shapeU ctlStep
    obtain ⟨strandsW, countsW, actsW, _, _⟩ :=
      ReplayEffects.local_moves (env := env.solo) (fun _ _ => rfl) shapeW ctlStepS
    obtain ⟨begunTop, keepAct, _, _⟩ := ReplayEffects.effect_shape hE
    simp only [ReplaySteps.stamped_strands] at strandsU strandsW
    simp only [ReplaySteps.stamped_store, (PlaceFrame.rowFrame row).1] at actsU
    simp only [ReplaySteps.stamped_store, (PlaceFrame.rowFrame row').1] at actsW
    have lookX := foundAt e strandsU look rfl
    have lookS' := foundAt e' strandsW look₁ rfl
    have activeS : s₁.completed = false :=
      by
        have h := congrArg Strand.completed hs₀
        exact h.trans given.input.running.2.2.2.1
    have liveU := childHeld held given (ReplayControl.snoc pos.begun trivial step) lookX active
    have liveW := starterHeld held given pathQ' lookS' activeS
    obtain ⟨_, _, _, starts⟩ := ReplaySides.childBirth given
    have apart := JoinProtection.starterRedirectsApart given.facts given.ready.live
      given.ready.wait.launch starts
    have plainRel := ReplayPlaces.relPlain hE plainCtl
    have keepU : ∀ x ∈ E.rel, Pending.replayed z (commit m₂ e)
        (.release (({ t with steps := t.steps + 1 } : Strand P).reached x.1) x.2) = true :=
      fun x hx => ReplayPlaces.replayedRelease (ReplayEffects.released_admitted shapeU ctlStep x hx) liveU
    have keepW : ∀ x ∈ E.rel, Pending.replayed z (commit m₂' e')
        (.release (({ s₁ with steps := s₁.steps + 1 } : Strand P).reached x.1) x.2) = true :=
      fun x hx => ReplayPlaces.replayedRelease (ReplayEffects.released_admitted shapeW ctlStepS x hx) liveW
    have sameP : ∀ x ∈ E.rel, b.onStack z (({ t with steps := t.steps + 1 } : Strand P).reached x.1) =
        ({ s₁ with steps := s₁.steps + 1 } : Strand P).reached x.1 :=
      fun x hx => ReplayPlaces.onStack_reached b z (plainRel x hx) run₁.redirect
        (by have h := starterRedirect given hs₀; exact h) (ReplayPlaces.layerCells b z) apart
    have actsU' : ∀ a, a ∈ (commit m₂ e).store.acts ↔ a ∈ u.store.acts ∨ a ∈ E.begun := by
      intro a
      exact actsU a
    have actsW' : ∀ a, a ∈ (commit m₂' e').store.acts ↔ a ∈ w₁.store.acts ∨ a ∈ E.begun := by
      intro a
      exact actsW a
    refine advanceAt given pos step ⟨_, lookX, fun _ =>
      ⟨⟨_, lookS', ?_, holdS₀, roS₀, ?_,
        ReplayPlaces.newQueue (ss := { s₁ with steps := s₁.steps + 1 })
          (tt := { t with steps := t.steps + 1 }) idle hp keepU keepW sameP⟩,
        run₁.member, run₁.redirect, ?_, ?_, ?_⟩,
      fun d => (notDone active d).elim⟩ ?_ storage'
    · exact ReplayPlaces.stackMove (F := E.top ++ (fs ++ rest)) (tf := E.top ++ fs) hs₀ rfl
        (List.append_assoc E.top fs rest).symm (s₁.steps + 1) _ _
    · have away := suffixApart given pos₁
      have waiting := windows.2
      rw [hfr] at waiting
      exact ⟨(rowWindows crec hfr away c w₁.store store' s₁ ctl).trans windows.1,
        ReplayPlaces.waitingWindowEffect c w₁.store store' s₁ f fs rest ctl hE top.1 away waiting⟩
    · intro a pre
      rw [actsU' a, actsW' a]
      exact or_congr (run₁.own a pre) Iff.rfl
    · intro a away
      rw [actsW' a, ← run₁.others a away]
      exact ⟨fun h => h.resolve_right (fun hb => away (top.1.trans (begunTop a hb).2)), Or.inl⟩
    · intro a pre mem
      rcases (actsU' a).mp mem with memU | newA
      · rcases run₁.frames a pre memU with inF | inP | ⟨f₀, hf₀, x, hx, eqa⟩
        · obtain ⟨f₀, hf₀, eqa⟩ := List.mem_map.mp inF
          rw [hfr] at hf₀
          rcases List.mem_cons.mp hf₀ with same | later
          · have eqf : a = f.act := eqa.symm.trans (congrArg Frame.act same)
            rcases keepAct with inTop | inDrops
            · obtain ⟨g, hg, eqg⟩ := List.mem_map.mp inTop
              exact .inl (List.mem_map.mpr ⟨g, List.mem_append_left _ hg, eqg.trans eqf.symm⟩)
            · exact .inr (.inl (List.mem_append_right _
                (List.mem_map.mpr ⟨f.act, inDrops, congrArg Pending.drop eqf.symm⟩)))
          · exact .inl (List.mem_map.mpr ⟨f₀, List.mem_append_right _ later, eqa⟩)
        · rw [hp] at inP
          cases inP
        · rw [hfr] at hf₀
          rcases List.mem_cons.mp hf₀ with same | later
          · rw [same] at hx
            obtain ⟨g, hg, hxg⟩ := childrenU x hx
            exact .inr (.inr ⟨g, List.mem_append_left _ hg, x, hxg, eqa⟩)
          · exact .inr (.inr ⟨f₀, List.mem_append_right _ later, x, hx, eqa⟩)
      · obtain ⟨g, hg, eqg⟩ := List.mem_map.mp (begunTop a newA).1
        exact .inl (List.mem_map.mpr ⟨g, List.mem_append_left _ hg, eqg⟩)
    · intro o
      show m₂'.counts o = if z.isPrefixOf o then m₂.counts o else q.counts o
      rw [countsW o, countsU o]
      by_cases ho : o = f.origin
      · rw [ite_eq_left ho, ite_eq_left ho, ho, ite_eq_left pre]
      · rw [ite_eq_right ho, ite_eq_right ho, ReplaySteps.stamped_counts, ReplaySteps.stamped_counts]
        exact pos₁.counts o

end

end ReplayAdvance

/-- #1168. One step of the child extends the replay by a finite segment of
the starter's. -/
theorem memberReplayControl : MemberReplayControl := by
  intro kept held access cleanup C P Q _ c env J V den T m y k st b ids n start after z varied v q current
    rest given u w u' path pos step
  obtain ⟨t, look, _, _⟩ := pos.child
  have active := ReplayControl.active_of_step step look
  cases hp : t.pending with
  | nil => exact ReplayAdvance.advanceRow kept held access cleanup given path pos step look active hp
  | cons x xs =>
    cases keep : Pending.replayed z u x with
    | false => exact ReplayAdvance.advanceSkip held cleanup given path pos step look active hp keep
    | true => exact ReplayAdvance.advanceOwed held cleanup given path pos step look active hp keep

end Kernel
