module

public import Whitefoot.ConcurrencyProof.SerialFirst
public import Whitefoot.ConcurrencyProof.MemberBeside
public import Whitefoot.ConcurrencyProof.MemberBirths
public import Whitefoot.ConcurrencyProof.FrameReach
public import Whitefoot.ConcurrencyProof.SerialJoins
public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.SourceLaunches
public import Whitefoot.PremiseFormsProof
public import Whitefoot.ConcurrencyProof.JoinLaunch

/-! An active strand can still use every inherited copy. The member
that installed it is waiting for this branch or is the strand itself.
Track that member's first frame without assuming member safety. -/

@[expose] public section


namespace Kernel.MemberEntry
open StrandOrder SerialFirst

namespace CopyFrame

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
  {src : StepSource} {s t : StrandId} {x y : Strand SourcePt}

def OwnerAt (m : Machine SourcePt) (t : StrandId) (p : Place) : Prop :=
  ∃ s z k i, p = copyPlace (s, 0) i ∧ Under m s t ∧ m.strand? s = some z ∧
    z.member = true ∧ (s, k) ∈ m.members ∧ bottom z.frames = some (s, 0)

def Tracked (m : Machine SourcePt) : Prop :=
  ∀ t z, m.strand? t = some z → z.completed = false → ∀ e ∈ z.redirect, OwnerAt m t e.2

private theorem climb (keep : MemberBeside.Keeps m n) (h : Under m s t) : Under n s t := by
  induction h with
  | self => exact .self
  | member old member _ ih =>
    obtain ⟨z, now, same, _⟩ := keep.records _ _ old
    exact .member now (same.member.trans member) (same.starter.symm ▸ ih)

private theorem unfinished (reach : Reaches c env (Machine.start c) m)
    (below : Under m s t) (look : m.strand? s = some x) (here : m.strand? t = some y)
    (live : y.completed = false) : x.completed = false := by
  cases done : x.completed with
  | false => rfl
  | true =>
    have end_ := MemberBeside.doneBelow (StrandTrace.logged reach) below look done y here
    rw [live] at end_
    cases end_

private theorem bottomKept (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (go : src ≠ .terminate)
    (look : m.strand? s = some x) (now : n.strand? s = some y) (live : y.completed = false)
    (member : x.member = true) {k : MemberKey} (key : (s, k) ∈ m.members)
    (was : bottom x.frames = some (s, 0)) : bottom y.frames = some (s, 0) := by
  by_cases same : s = src.concerns
  · subst s
    cases src with
    | terminate => exact (go rfl).elim
    | host id => rw [(SerialJoins.produced step look now).1.1]; exact was
    | strand id =>
      change stepBy c env m id = some n at step
      rcases SerialFirst.own step look member now with over | kept | ⟨f, store, evs, ctl, frames, _, _, row, tail⟩
      · rw [live] at over; cases over
      · exact kept.trans was
      rw [frames] at was
      have act : f.act = (id, 0) := Option.some.inj was
      have rows : RowsKeepFirst c SourcePt.OfMember :=
        ⟨(siteCode_rowsKeepFirst c.code).begins, (siteCode_rowsKeepFirst c.code).stays⟩
      have own := (firstFrames rows reach x (List.mem_of_find?_eq_some look)).frames f
        (by rw [frames]; exact List.mem_cons_self) ⟨by rw [act], k, by rw [act]; exact key⟩
      have stays := own_execRow_finishes x.reach (rows.stays f.point f.act own) row
      cases ctl <;> first | exact (stays : False).elim | (cases tail; done)
  obtain ⟨_, _, mv⟩ := StrandTrace.moves reach step go
  rw [Option.some.inj (now.symm.trans (mv.adds.kept _ _ same look))]
  exact was

private theorem carry (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (go : src ≠ .terminate)
    (here : n.strand? t = some y) (live : y.completed = false)
    {p : Place} (old : OwnerAt m t p) : OwnerAt n t p := by
  obtain ⟨u, z, k, i, eq, under, look, member, key, was⟩ := old
  have keep := MemberBeside.keepsStep reach step go
  obtain ⟨Z, now, same, _⟩ := keep.records _ _ look
  have below := climb keep under
  have active := unfinished (reach.tail step) below now here live
  exact ⟨u, Z, k, i, eq, below, now, same.member.trans member, keep.members _ key,
    bottomKept reach step go look now active member key was⟩

/-- A new strand cannot appear while the starter is draining its queue. -/
private theorem clearQueue (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (look : m.strand? src.concerns = some x)
    (absent : m.strand? t = none) (now : n.strand? t = some y) : x.pending = [] := by
  have w := FrameReach.struct_reaches reach
  have id := Lineage.foundId now
  rcases FrameReach.taken w.inv w.nd w.org step with ⟨same, _⟩ | ⟨u, v, _, _, B, get, moves, _⟩
  · rw [StrandOrigins.strand?_same same, absent] at now; cases now
  cases Option.some.inj (get.symm.trans look)
  rcases moves.strands y (List.mem_of_find?_eq_some now) with rfl | ⟨old, _⟩ | born
  · rw [moves.id, Lineage.foundId get] at id
    rw [← id, get] at absent
    cases absent
  · have prior := strand?_of_nodup w.nd old
    rw [id, absent] at prior
    cases prior
  · cases moves.turn <;> first | assumption | cases born

open Strands (strandAt setL) in
/-- A waiting control that leaves the caller joining adds no strand.
An ordinary start can add a strand, but its caller is still running. -/
private theorem waitJoining {X : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {ctl : Control SourcePt} {accs : List Access} {eff e : List Effect}
    {ids : List StrandId} {cells : List Cell} {next : SourcePt}
    (waits : ctl.waits = true) (run : x.mode = .run)
    (here : strandAt m.strands x.id = some x) (after : strandAt n.strands x.id = some X)
    (mode : X.mode = .joining ids cells next)
    (absent : strandAt m.strands t = none)
    (raw : applyControl env m (Launch.tick x) f fs ctl accs eff = .next n e) :
    strandAt n.strands t = none := by
  have set : ∀ z, n.strands = setL m.strands z → strandAt n.strands t = none := by
    intro z hs
    rw [hs, Strands.strandAt_setL, absent]
    rfl
  cases ctl <;> try (cases waits; done)
  case start =>
    obtain ⟨S, hs, _⟩ := Strands.start_strands raw
    rw [hs] at after
    have eq := Option.some.inj (after.symm.trans
      (Strands.strandAt_setL_self (Strands.strandAt_append_some here) rfl))
    rw [eq] at mode
    change x.mode = _ at mode
    rw [run] at mode
    cases mode
  case join => exact set _ (Strands.join_strands raw)
  case joinOne =>
    obtain ⟨_, _, _, _, _, hs⟩ := Strands.joinOne_strands raw
    exact set _ hs
  case close =>
    obtain ⟨_, _, _, hs⟩ := ReplaySteps.close_strands raw
    exact set _ hs
  case atomicBegin => exact set _ (Strands.ctlAtomicBegin_strands raw).2
  case host fn args w dest writes p =>
    change w = true at waits
    subst w
    simp only [applyControl, ↓reduceIte] at raw
    split at raw
    · cases raw
    · cases raw
      rw [Strands.setStrand_strands, Machine.emit_strands, Strands.setCounts_strands,
        Strands.strandAt_setL, absent]
      rfl
  case endExecution =>
    simp only [applyControl] at raw
    split at raw
    · cases raw
    · cases raw
      simpa only [Strands.setCounts_strands, Machine.emit_strands] using absent

private theorem arrived (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (go : src ≠ .terminate)
    {X : Strand SourcePt} (mv : StrandTrace.Move m n src.concerns x X)
    (absent : m.strand? t = none) (now : n.strand? t = some y)
    (born : HeldLive.Arrived m n x X y) (nonempty : y.redirect ≠ []) :
    y.member = true ∧ y.starter = src.concerns ∧ bottom y.frames = some (t, 0) ∧
      ∃ k, (t, k) ∈ n.members := by
  obtain ⟨ids, cells, next, mode, _⟩ := born.layer.resolve_left nonempty
  have empty := clearQueue reach step mv.before absent now
  cases src with
  | terminate => exact (go rfl).elim
  | host id => exact ((SerialJoins.produced step mv.before mv.here).2 ids cells next mode).elim
  | strand id =>
    change stepBy c env m id = some n at step
    have inv := FrameReach.struct_reaches reach
    have entered := (SerialJoins.own inv.inv step mv.before mv.here).2 ids cells next mode
    obtain ⟨run, _, _, _, f, fs, store, events, ctl, frames, row, kind⟩ :=
      entered.resolve_left (fun h => h.1 empty)
    have self := Lineage.foundId mv.before
    have turn : stepBy c env m x.id = some n := by rw [self]; exact step
    have nowX : n.strand? x.id = some X := by rw [self]; exact mv.here
    have current := Lineage.lookupSelf mv.before
    have active := mv.adds.active _ _ rfl mv.before
    obtain ⟨v, eff, raw⟩ := stepBy_next turn
    obtain ⟨on, _, room⟩ := stepStrand_next_shape raw
    rcases kind with ⟨_, waits, _⟩ | ⟨es, rfl, choice, _⟩
    · have done := ReplaySteps.commitOf turn raw
      rw [done] at now nowX
      rw [stepStrand_row on current active room empty run] at raw
      have control : applyControl env (m.afterRow x.id store events) (Launch.tick x) f fs ctl
          (RowEvent.accesses events)
          (((RowEvent.accesses events).filter Access.shared).map fun _ => Effect.shared) = .next v eff := by
        have plain : ctl.endsWindow = false := by cases ctl <;> first | rfl | cases waits
        simp only [rowStep, Launch.tick, frames, Strand.reach] at row raw ⊢
        rw [row] at raw
        dsimp only at raw
        rw [rowStamp_plain _ _ _ _ _ _ plain, WindowStamp.kinds_none, windowStrand_plain _ _ _ plain] at raw
        exact raw
      have none := waitJoining (m := m.afterRow x.id store events) (n := v) (t := t)
        waits run
        (by rw [Machine.afterRow_strands]; exact current) nowX mode
        (by rw [Machine.afterRow_strands]; exact absent) control
      cases none.symm.trans now
    have ready : Launch.Running c env m x f fs store events (.overlap es cells next) :=
      ⟨on, current, active, room, empty, run, frames, row⟩
    have left := Launch.takenExact ready choice turn
    have mem := List.mem_of_find?_eq_some now
    rw [left.strands] at mem
    obtain ⟨w, hw, eq⟩ := List.mem_map.mp mem
    have yt := Lineage.foundId now
    split at eq
    · have idEq : x.id = t := (congrArg Strand.id eq).trans yt
      rw [← idEq, Lineage.lookupSelf mv.before] at absent
      cases absent
    subst w
    rcases List.mem_append.mp hw with old | fresh
    · have get := strand?_of_nodup inv.nd old
      rw [yt, absent] at get
      cases get
    obtain ⟨i, e, at_, shape⟩ := Launch.columnMem fresh
    rw [shape] at yt ⊢
    change f.origin ++ [((m.counts f.origin).started + i)] = t at yt
    have installed := (Launch.takenLaunch (Launch.reachedValid reach) ready choice turn
      nowX mode).1
    rw [← yt]
    exact ⟨rfl, self, rfl, _, (installed.entry i e at_).1⟩

private theorem tracked (reach : Reaches c env (Machine.start c) m) : Tracked m := by
  refine reaches_invariant Tracked ?_ ?_ reach
  · intro t z look _ e he
    have mem : z ∈ (Machine.start c : Machine SourcePt).strands := List.mem_of_find?_eq_some look
    rw [List.mem_singleton.mp mem] at he
    cases he
  intro u v src past old step t z look live e he
  by_cases go : src ≠ .terminate
  · obtain ⟨a, A, mv⟩ := StrandTrace.moves past step go
    by_cases same : t = src.concerns
    · subst t
      cases Option.some.inj (look.symm.trans mv.here)
      rw [mv.same.redirect] at he
      exact carry past step go mv.here live
        (old _ _ mv.before (mv.adds.active _ _ rfl mv.before) _ he)
    rcases mv.each t z same look with prior | ⟨absent, born⟩
    · exact carry past step go look live (old _ _ prior live _ he)
    obtain ⟨member, starter, first, k, key⟩ :=
      arrived past step go mv absent look born (fun empty => by rw [empty] at he; cases he)
    rcases born.copies e he with inherited | ⟨i, hit⟩
    · rw [Strand.reach_redirect, mv.same.redirect] at inherited
      have active : A.completed = false := (born.starter member).2.1
      have prior := old _ _ mv.before (mv.adds.active _ _ rfl mv.before) _ inherited
      obtain ⟨s, w, l, i, hit, below, get, isMember, listed, bottomEq⟩ :=
        carry past step go mv.here active prior
      exact ⟨s, w, l, i, hit, .member look member (starter.symm ▸ below), get, isMember, listed, bottomEq⟩
    · rw [Lineage.foundId look] at hit
      exact ⟨t, z, k, i, hit, .self, look, member, key, first⟩
  · have event : src = .terminate := Classical.byContradiction go
    subst src
    have same := HeldLive.terminateStrands step
    have keep : MemberBeside.Keeps u v :=
      ⟨fun s x h => ⟨x, (StrandOrigins.strand?_same same s).trans h, .refl x, id⟩,
       fun _ h => by rw [Birth.terminate_members step]; exact h,
       (FrameStep.stepAt_rel (FrameReach.struct_reaches past).inv step).trace⟩
    rw [StrandOrigins.strand?_same same] at look
    obtain ⟨s, w, k, i, hit, below, get, member, key, first⟩ := old _ _ look live _ he
    exact ⟨s, w, k, i, hit, climb keep below, (StrandOrigins.strand?_same same s).trans get,
      member, keep.members _ key, first⟩

end CopyFrame

open CopyFrame in
theorem liveRedirects {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {s : StrandId} {x : Strand SourcePt} (reach : Reaches c env (Machine.start c) m)
    (look : m.strand? s = some x) (active : x.completed = false) :
    ∀ e ∈ x.redirect, ∀ a name, e.2.root = .binding a name → a ∈ m.store.acts := by
  intro e he a name root
  obtain ⟨t, z, _, i, hit, _, get, _, _, first⟩ := tracked reach _ _ look active e he
  rw [hit] at root
  change Root.binding (t, 0) (copyName i) = _ at root
  rw [← (Root.binding.inj root).1]
  exact (StrandOrigins.everyone reach t z get).live _
    (List.mem_append_left _ (bottom_mem first))

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.liveRedirects
