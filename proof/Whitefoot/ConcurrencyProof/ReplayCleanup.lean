import Whitefoot.ConcurrencyProof.ReplayControl
import Whitefoot.ConcurrencyProof.ReplayPlaces
import Whitefoot.ConcurrencyProof.ReplayOwed
import Whitefoot.Reachability
import Whitefoot.ConcurrencyProof.JoinSegments

/-! # Cleanup owed by either execution of one child (#1614)

The shared statement is `MemberReplayCleanup` in `ConcurrencyLemmas.lean`.
Its three parts are `leading`, `alone` and `matched` below;
`memberReplayCleanup_of` proves it from `MemberReplayRelease`, which gives the
paired release `matched` needs and is proved in `ReplayRelease.lean`.

The starter's leading cleanup of objects older than the replay ends: each
of its steps either ends the life of an object that lived or releases the
root of one whose life has ended, so twice the number of live objects and
the number of releases it owes decrease together. The child's cleanup of an
older object needs no step of the starter, and every other step the child
owes has the step it stands for on the starter's stack beside it. An older
object's cleanup on one side alone changes only that object's root, which
the comparison of the two runs leaves out, and ends no handle of an object
born in the child's subtree: no older root holds one (`OlderRootsApart`),
and the starter's and the child's actual runs count every handle before and
after the release (`HandlesCountedIn`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ReplayCleanup

variable {C P Q : Type}

/-- The starter's record at a position, beside the child's: it reaches what
the record it had on entry reaches. -/
theorem starterReach {s t current : Strand P} {rest : List (Frame P)}
    (hs : s = { current with
      frames := t.frames ++ rest, mode := t.mode, pending := s.pending, holding := s.holding,
      readOnly := s.readOnly, steps := s.steps })
    (holding : s.holding = current.holding) (readOnly : s.readOnly = current.readOnly) :
    s.reach = current.reach := by
  rw [hs, holding, readOnly]
  rfl

/-! ## Which steps a queue owes as cleanup -/

theorem cleanup_clean {m : Machine P} {o : ObjId} {ob : Obj} (hob : m.obj? o = some ob)
    (dead : ob.live = false) (zero : ob.handles = 0) :
    m.cleanupObject? ⟨ob.kind.root o, []⟩ = some o := by
  cases hk : ob.kind <;>
    simp [Machine.cleanupObject?, ObjKind.root, hob, dead, zero, hk]

theorem cleanup_live {m : Machine P} {p : Place} {o : ObjId}
    (root : p.root = .state o ∨ p.root = .frozen o ∨ p.root = .word o)
    (live : ∃ ob, m.obj? o = some ob ∧ ob.live = true) : m.cleanupObject? p = none := by
  obtain ⟨ob, hob, hl⟩ := live
  unfold Machine.cleanupObject?
  rcases root with h | h | h <;> simp [h, hob, hl]

theorem cleanup_binding {m : Machine P} {p : Place} {a : ActId} {name : String}
    (root : p.root = .binding a name) : m.cleanupObject? p = none := by
  unfold Machine.cleanupObject?
  simp [root]

/-- An object whose life has ended with no handle stays so across a step. -/
theorem clean_kept {m n : Machine P} (life : OtherStep.Life m n) {o : ObjId} {ob : Obj}
    (hob : m.obj? o = some ob) (dead : ob.live = false) (zero : ob.handles = 0) :
    ∃ ob', n.obj? o = some ob' ∧ ob'.live = false ∧ ob'.handles = 0 ∧ ob'.kind = ob.kind := by
  have g := life o
  rw [hob] at g
  cases hn : n.obj? o with
  | none =>
    rw [hn] at g
    exact False.elim g
  | some ob' =>
    rw [hn] at g
    exact ⟨ob', rfl, g.2.2.1 dead, g.2.1 zero, g.1⟩

/-- Across a step that keeps every object's progress, each step a strand
owes keeps whether it is cleanup of an older object, where the objects its
write holdings name live before and after: an owed release is the root of an
object whose life has ended with no handle, which stays so, or a place the
strand may consume, of a binding or of a held state, which is no cleanup. -/
theorem replayedKept {m n : Machine P} {t : Strand P} {z : StrandId}
    (owes : OtherStep.Owes m t) (life : OtherStep.Life m n)
    (liveM : ∀ o ∈ t.reach.holding, ∃ ob, m.obj? o = some ob ∧ ob.live = true)
    (liveN : ∀ o ∈ t.reach.holding, ∃ ob, n.obj? o = some ob ∧ ob.live = true) :
    ∀ x ∈ t.pending, Pending.replayed z n x = Pending.replayed z m x := by
  intro x hx
  cases x with
  | endOfLife o r => rfl
  | drop a => rfl
  | release p w =>
    rcases (show OtherStep.Clean m p ∨ (t.completed = false ∧
        ({ kind := .consume, place := p } : Access).admitted t.writes = true) from owes _ hx) with
      ⟨o, ob, hob, dead, zero, rfl⟩ | ⟨_, adm⟩
    · obtain ⟨ob', hob', dead', zero', kind⟩ := clean_kept life hob dead zero
      have eqp : (⟨ob.kind.root o, []⟩ : Place) = ⟨ob'.kind.root o, []⟩ := by rw [kind]
      simp only [Pending.replayed]
      rw [cleanup_clean hob dead zero, eqp, cleanup_clean hob' dead' zero']
    · have none : ∀ x : Machine P, (∀ o ∈ t.reach.holding, ∃ ob, x.obj? o = some ob ∧ ob.live = true) →
          x.cleanupObject? p = none := by
        intro x live
        unfold Access.admitted at adm
        dsimp only at adm
        cases hr : p.root with
        | binding a name => exact cleanup_binding hr
        | state o =>
          simp only [hr] at adm
          exact cleanup_live (.inl hr) (live o (ReplayPlaces.writesHeld (List.contains_iff_mem.mp adm)))
        | constant x' => simp [hr] at adm
        | frozen o => simp [hr] at adm
        | word o => simp [hr] at adm
      simp only [Pending.replayed]
      rw [none n liveN, none m liveM]

/-- A strand that owes a step and is not stuck there takes it, alone with
all orders open: the step it owes, committed. -/
theorem owedExists [Code C P] {c : C} {env : Env} {x : Machine P} {s : StrandId} {st : Strand P}
    {p : Pending} {ps : List Pending} (live : x.ended = none) (look : x.strand? s = some st)
    (active : st.completed = false) (owes : st.pending = p :: ps)
    (defined : ∀ why, stepStrand c env.solo x s ≠ .stop (.stuck why)) :
    ∃ n e, pendingStep x { st with steps := st.steps + 1, pending := ps } p = .next n e ∧
      stepBy c env.solo x s = some (commit n e) := by
  have raw := stepStrand_pending (c := c) live look active (ReplayControl.soloRoom env x) owes
  cases hstep : pendingStep x { st with steps := st.steps + 1, pending := ps } p
  case next n e =>
    refine ⟨n, e, rfl, ?_⟩
    simp only [stepBy, raw, hstep, ReplayControl.soloTurn, ↓reduceIte]
  all_goals
    exfalso
    rw [hstep] at raw
    cases p <;> simp only [pendingStep] at hstep <;> (repeat' split at hstep) <;>
      first
        | (cases hstep; done)
        | (cases hstep; exact defined _ raw)

/-! ## Distinct strands and roots along a run alone -/

/-- A member's actual launch is reached by an execution, so its strands and
its store's roots are distinct there. -/
theorem birthSafe [Code C P] {c : C} {env : Env} {m start : Machine P} {y : StrandId} {k : MemberKey}
    (birth : MemberStart c env m y k start) : Reachability.Safe start ∧ FrameStep.Inv start := by
  obtain ⟨_, s, reached, step, _, _, _, _⟩ := birth
  have toStart : Reaches c env (Machine.start c) start :=
    Lineage.append reached (.step _ _ _ (.strand s) step (.refl _))
  exact ⟨Reachability.reached toStart, FrameStep.inv_reaches toStart (FrameStep.inv_start c)⟩

/-- Every step keeps strands and roots distinct, under any inputs. -/
theorem safeAlong [Code C P] {c : C} {env : Env} {s : StrandId} {a x : Machine P}
    (path : StepsAlone c env.solo s (fun _ => True) a x) (safe : Reachability.Safe a)
    (inv : FrameStep.Inv a) : Reachability.Safe x ∧ FrameStep.Inv x := by
  induction path with
  | refl => exact ⟨safe, inv⟩
  | step a b _ _ move _ ih =>
    exact ih ((Reachability.walk c env.solo s).step ⟨FrameStep.Rel.refl inv, safe⟩ move).2
      (FrameStep.stepAt_rel (src := .strand s) inv move).now


/-! ## The starter's queue gives no state to a close -/

theorem controlCalm {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (now : ctl.waits = false) (notEnd : ∀ n, ctl ≠ .atomicEnd n)
    (h : applyControl env.solo m1 st f callers ctl accs eff = .next m₂ e) :
    m₂.strands = m1.strands ∨ ∃ X : Strand P, m₂.strands = Strands.setL m1.strands X ∧ X.id = st.id ∧
      ∀ p ∈ X.pending, p ∈ st.pending ∨ ReplayOwed.calm p = true := by
  cases ctl
  case goto n => exact .inr ⟨_, Strands.goto_strands h, rfl, fun p hp => .inl hp⟩
  case call entry args dests resume => exact .inr ⟨_, Strands.call_strands h, rfl, fun p hp => .inl hp⟩
  case ret results =>
    rcases Strands.ret_strands h with same | ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩
    · exact .inl same
    · exact .inr ⟨_, eq, rfl, fun p hp => .inl hp⟩
    · refine .inr ⟨_, eq, rfl, fun p hp => .inr ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl
    · exact .inr ⟨_, eq, rfl, fun p hp => .inl hp⟩
  case tail entry args rel =>
    refine .inr ⟨_, ReplaySteps.tail_strands h, rfl, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with front | last
    · exact ReplayOwed.calm_append (fun q hq => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; rfl) p front
    · rw [List.mem_singleton] at last
      subst last
      exact .inr rfl
  case start => simp [Control.waits] at now
  case join => simp [Control.waits] at now
  case joinOne => simp [Control.waits] at now
  case close => simp [Control.waits] at now
  case atomicBegin => simp [Control.waits] at now
  case endExecution => simp [Control.waits] at now
  case atomicEnd n => exact absurd rfl (notEnd n)
  case overlap members cells next =>
    exact .inr ⟨_, ReplaySteps.inOrder_strands rfl h, rfl, fun p hp => .inl hp⟩
  case create kind walk value dest next =>
    exact .inr ⟨_, Strands.ctlCreate_strands h, rfl, fun p hp => .inl hp⟩
  case share o dest next => exact .inr ⟨_, Strands.ctlShare_strands h, rfl, fun p hp => .inl hp⟩
  case scopeExit ends rel next =>
    refine .inr ⟨_, ReplaySteps.scopeExit_exact h, rfl, fun p hp => ?_⟩
    exact ReplayOwed.calm_append (fun q hq => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; rfl) p hp
  case host fn args waits dest writes next =>
    exact .inr ⟨_, ReplaySteps.hostNow_strands (waits := waits) now h, rfl, fun p hp => .inl hp⟩
  case input dest next => exact .inr ⟨_, ReplaySteps.input_strands h, rfl, fun p hp => .inl hp⟩

/-- No step strand `y` owes gives an object's state to a close. -/
def Quiet (y : StrandId) (x : Machine P) : Prop :=
  ∀ s, x.strand? y = some s → ∀ p ∈ s.pending, ReplayOwed.calm p = true

/-- A step of a strand whose rows do not wait keeps its queue quiet: no
such row closes, the steps owed queue only calm ones, and a resumption
queues nothing. -/
theorem quietStep [Code C P] {c : C} {env : Env} {x x' : Machine P} {y : StrandId}
    (quiet : Quiet y x) (rows : SoloRow c env x y) (step : stepBy c env.solo x y = some x') :
    Quiet y x' := by
  obtain ⟨n', e, raw, rfl⟩ := ReplayControl.soloStepBy step
  obtain ⟨hend, ⟨s, look, active⟩, room⟩ := stepStrand_next_shape raw
  have old := quiet s look
  have done : ∀ X : Strand P, n'.strands = Strands.setL x.strands X → X.id = s.id →
      (∀ p ∈ X.pending, p ∈ s.pending ∨ ReplayOwed.calm p = true) → Quiet y (commit n' e) := by
    intro X eq id pend t lookT p hp
    have lookX : (commit n' e).strand? y = some X :=
      ReplaySteps.found look (id.trans (ReplaySteps.foundId look)) eq
    obtain rfl : t = X := Option.some.inj (lookT.symm.trans lookX)
    rcases pend p hp with h | h
    · exact old p h
    · exact h
  have keep : ∀ X : Strand P, n'.strands = Strands.setL x.strands X → X.id = s.id →
      X.pending = s.pending → Quiet y (commit n' e) :=
    fun X eq id pend => done X eq id fun p hp => .inl (by rw [← pend]; exact hp)
  cases hp : s.pending with
  | cons p ps =>
    rw [stepStrand_pending hend look active room hp] at raw
    obtain ⟨X, eq, id, pend⟩ := ReplayOwed.pendingCalm raw
    refine done X eq id fun q hq => ?_
    rcases pend q hq with h | h
    · exact .inl (by rw [hp]; exact List.mem_cons_of_mem _ h)
    · exact .inr h
  | nil =>
    cases hm : s.mode with
    | run =>
      rw [stepStrand_row hend look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      · rename_i f fs frames
        split at raw
        · cases raw
        · rename_i store evs ctl row
          obtain ⟨now, _, _, notEnd⟩ := rows s f fs store evs ctl look hm hp frames row
          rcases controlCalm now notEnd raw with same | ⟨X, eq, id, pend⟩
          · rw [Machine.noteClaims_strands, Machine.emit_strands] at same
            intro t lookT p hpT
            have lookS : (commit n' e).strand? y = some s := (ReplayControl.strand?_congr same y).trans look
            obtain rfl : t = s := Option.some.inj (lookT.symm.trans lookS)
            exact old p hpT
          · rw [Machine.noteClaims_strands, Machine.emit_strands] at eq
            exact done X eq id pend
    | joining ids cells next =>
      exact keep _ (ReplaySteps.joining_strands hend look active room hp hm raw) (StepWalk.goto_id _ _)
        (StepWalk.goto_pending _ _)
    | host k d ws next produced =>
      exact keep _ (ReplaySteps.resume_strands hend look active room hp hm raw) (StepWalk.goto_id _ _)
        (StepWalk.goto_pending _ _)
    | atomic o hd seen next =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      simp only [atomicStep] at raw
      have set' : ∀ (M : Machine P) (X : Strand P) (e' : List Effect), M.strands = x.strands →
          X.id = s.id → X.pending = s.pending → Quiet y (commit (M.setStrand X) e') := by
        intro M X e' same id pend t lookT p hpT
        have lookX : (commit (M.setStrand X) e').strand? y = some X :=
          ReplaySteps.found look (id.trans (ReplaySteps.foundId look))
            (by show (M.setStrand X).strands = _; rw [Strands.setStrand_strands, same])
        obtain rfl : t = X := Option.some.inj (lookT.symm.trans lookX)
        exact old p (by rw [← pend]; exact hpT)
      repeat' split at raw
      all_goals first
        | (cases raw; done)
        | (cases raw
           refine set' _ _ _ ?_ ?_ ?_
           · first
               | rfl
               | exact Machine.emit_strands _ _ _
           · first
               | rfl
               | exact StepWalk.goto_id _ _
           · first
               | rfl
               | exact hp.symm
               | exact StepWalk.goto_pending _ _
               | exact (StepWalk.goto_pending _ _).trans hp.symm)

/-- A strand's queue stays quiet along a run alone whose rows do not wait. -/
theorem quietRun [Code C P] {c : C} {env : Env} {y : StrandId} {inside : Machine P → Prop}
    {a : Machine P} (rowsAt : ∀ x, StepsAlone c env.solo y inside a x → SoloRow c env x y) :
    ∀ {x w : Machine P}, StepsAlone c env.solo y inside x w → StepsAlone c env.solo y inside a x →
      Quiet y x → Quiet y w := by
  intro x w path
  induction path with
  | refl => exact fun _ quiet => quiet
  | step x₁ _ _ here move _ ih =>
    intro pre quiet
    exact ih (ReplayControl.snoc pre here move) (quietStep quiet (rowsAt x₁ pre) move)

/-! ## One step of the starter's cleanup of an older object -/

theorem notPrefix {z a : StrandId} (h : ¬ z <+: a) : z.isPrefixOf a = false := by
  cases e : z.isPrefixOf a
  · rfl
  · exact absurd (List.isPrefixOf_iff_prefix.mp e) h

theorem prefixOf {z a : StrandId} (h : z.isPrefixOf a = false) : ¬ z <+: a := by
  intro p
  rw [List.isPrefixOf_iff_prefix.mpr p] at h
  cases h

theorem filterNone {f : Pending → Bool} : ∀ {L : List Pending}, (∀ p ∈ L, f p = false) → L.filter f = []
  | [], _ => rfl
  | p :: L, h => by
    have hp := h p List.mem_cons_self
    simp only [List.filter, hp]
    exact filterNone fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- A place a strand may consume names no object whose life has ended,
where the objects its write holdings name live. -/
theorem cleanup_admitted {x : Machine P} {t : Strand P} {p : Place}
    (adm : ({ kind := .consume, place := p } : Access).admitted t.writes = true)
    (live : ∀ o ∈ t.reach.holding, ∃ ob, x.obj? o = some ob ∧ ob.live = true) :
    x.cleanupObject? p = none := by
  unfold Access.admitted at adm
  dsimp only at adm
  cases hr : p.root with
  | binding a name => exact cleanup_binding hr
  | state o =>
    simp only [hr] at adm
    exact cleanup_live (.inl hr) (live o (ReplayPlaces.writesHeld (List.contains_iff_mem.mp adm)))
  | constant x' => simp [hr] at adm
  | frozen o => simp [hr] at adm
  | word o => simp [hr] at adm

/-- An end of life that gives the state to no close, as a strand's step. -/
theorem lifeStep {w nn : Machine P} {st : Strand P} {o : ObjId} {e : List Effect}
    (h : pendingStep w st (.endOfLife o none) = .next nn e) :
    ∃ ob walk, w.obj? o = some ob ∧ ob.live = true ∧ w.walk? o = some walk ∧
      nn.strands = Strands.setL w.strands
        { st with pending := Pending.release ⟨ob.kind.root o, []⟩ walk :: st.pending } ∧
      nn.store = w.store ∧ nn.walks = w.walks ∧ (∀ x, x ≠ o → nn.obj? x = w.obj? x) ∧
      nn.obj? o = some { ob with live := false } ∧ ReplaySides.Adds ReplayOwed.NoAccess w nn := by
  simp only [pendingStep] at h
  cases life : endOfLife w st.id o none with
  | error msg =>
    rw [life] at h
    cases h
  | ok res =>
    obtain ⟨m', pend⟩ := res
    rw [life] at h
    dsimp only at h
    injection h with h1 _
    subst h1
    obtain ⟨ob, walk, hob, alive, hw, rfl, mstore, mwalks, mstrands, others, objO, adds⟩ :=
      ReplayOwed.lifeNone life
    refine ⟨ob, walk, hob, alive, hw, ?_, mstore, mwalks, others, objO, adds.set _⟩
    (rw [Strands.setStrand_strands, mstrands]) <;> rfl

/-- A release, as a strand's step: it clears its place and accesses nothing
but that place. -/
theorem releaseStep {w nn : Machine P} {st : Strand P} {p : Place} {walk : Owned → List ObjId}
    {e : List Effect} (h : pendingStep w st (.release p walk) = .next nn e) :
    ∃ (held : Held) (mid m' : Machine P) (pend : List Pending),
      w.store.get? p = some held ∧ w.store.put p none = some mid.store ∧
      mid.walks = w.walks ∧ mid.objects = w.objects ∧
      ReplayOwed.Ended mid m' (ReplayOwed.walked walk held) pend ∧
      (∀ x, m'.outstanding x + (ReplayOwed.walked walk held).count x = mid.outstanding x) ∧
      nn.strands = Strands.setL w.strands { st with pending := pend ++ st.pending } ∧
      (∀ x, nn.obj? x = m'.obj? x) ∧ nn.walks = m'.walks ∧ nn.store = m'.store ∧
      ReplaySides.Adds (fun k => ∀ a, k = .access a → a = { kind := .consume, place := p }) w nn := by
  simp only [pendingStep] at h
  cases rel : release walk w st.id p with
  | error msg =>
    rw [rel] at h
    cases h
  | ok res =>
    obtain ⟨m', pend⟩ := res
    rw [rel] at h
    dsimp only at h
    injection h with h1 _
    subst h1
    obtain ⟨held, store, mid, hg, hs, mstore, mwalks, mstrands, mobjects, addsMid, E, count, _, _⟩ :=
      ReplayOwed.released rel
    refine ⟨held, mid, m', pend, hg, hs.trans (congrArg some mstore.symm), mwalks, mobjects, E, count, ?_,
      fun _ => rfl, rfl, rfl,
      (addsMid.trans (E.trace.mono fun k nk a e => absurd e (nk a))).set _⟩
    (rw [Strands.setStrand_strands, E.strands, mstrands]) <;> rfl

/-- The release of the root of an older object outside the statement's
holdings, dead after it, changes only that root. -/
theorem rootsReleased {z : StrandId} {holding : List ObjId} {w w₁ : Machine P} {o : ObjId} {ob : Obj}
    (store : w₁.store = w.store.setRoot (ob.kind.root o) none) (older : ¬ z <+: o.1) (out : o ∉ holding)
    (dead : (w₁.obj? o).all Obj.live = false) : ReplayEdits.OlderRoots z holding w w₁ := by
  intro r ne
  rw [store] at ne ⊢
  by_cases hr : r = ob.kind.root o
  · subst hr
    refine ⟨Store.root?_setRoot_self _ _ _, o, older, out, dead, ?_⟩
    cases hk : ob.kind <;> simp [ObjKind.root]
  · exact absurd (Store.root?_setRoot_other _ _ hr) ne

/-- What ending handles of no object of the child's subtree keeps. -/
theorem sideEnded {z : StrandId} {w w₁ mid m' : Machine P} {os : List ObjId} {pend : List Pending}
    (E : ReplayOwed.Ended mid m' os pend) (mwalks : mid.walks = w.walks) (mobjects : mid.objects = w.objects)
    (obj₁ : ∀ k, w₁.obj? k = m'.obj? k) (walks₁ : w₁.walks = m'.walks)
    (acts : w₁.store.acts = w.store.acts) (apart : ∀ k, z <+: k.1 → k ∉ os) :
    ReplayEdits.OneSide z w w₁ := by
  have midObj : ∀ k, mid.obj? k = w.obj? k := fun k => by unfold Machine.obj?; rw [mobjects]
  refine ⟨acts, fun k hk => ⟨?_, ?_⟩, fun k hk => ?_⟩
  · rw [obj₁, E.others k (apart k hk), midObj]
  · unfold Machine.walk?
    rw [walks₁, E.walks, mwalks]
  · rw [obj₁] at hk
    have l := E.live k
    rw [midObj] at l
    cases h1 : m'.obj? k with
    | none =>
      cases h2 : w.obj? k with
      | none => rfl
      | some _ =>
        rw [h1, h2] at l
        cases l
    | some a =>
      rw [h1] at l hk
      cases h2 : w.obj? k with
      | none => rfl
      | some b' =>
        rw [h2] at l
        simp only [Option.map_some, Option.some.injEq] at l
        simp only [Option.all] at hk ⊢
        rw [← l]
        exact hk


/-! ## What a step owed keeps of every object -/

theorem progressSame : ∀ x : Option Obj, OtherStep.Progress x x
  | none => trivial
  | some x =>
    show x.kind = x.kind ∧ (x.handles = 0 → x.handles = 0) ∧ (x.live = false → x.live = false) ∧
      (x.live = false → x.live = false ∨ x.handles = 0) from ⟨rfl, id, id, Or.inl⟩

/-- An end of life of an object with no handle keeps every object's
progress. -/
theorem lifeEnd {m n : Machine P} {o : ObjId} {ob : Obj} (hob : m.obj? o = some ob) (zero : ob.handles = 0)
    (others : ∀ x, x ≠ o → n.obj? x = m.obj? x) (objO : n.obj? o = some { ob with live := false }) :
    OtherStep.Life m n := by
  intro x
  by_cases h : x = o
  · rw [h, hob, objO]
    show ob.kind = ob.kind ∧ (ob.handles = 0 → ob.handles = 0) ∧ (ob.live = false → false = false) ∧
      (false = false → ob.live = false ∨ ob.handles = 0)
    exact ⟨rfl, id, fun _ => rfl, fun _ => .inr zero⟩
  · rw [others x h]
    exact progressSame _

/-- Ends of handles keep every object's progress. -/
theorem lifeEnded {w mid m' : Machine P} {os : List ObjId} {pend : List Pending}
    (mobjects : mid.objects = w.objects) (E : ReplayOwed.Ended mid m' os pend)
    (count : ∀ k, m'.outstanding k + os.count k = mid.outstanding k) : OtherStep.Life w m' := by
  intro k
  have midObj : mid.obj? k = w.obj? k := by unfold Machine.obj?; rw [mobjects]
  have l := E.live k
  have kd := E.kinds k
  have c := count k
  unfold Machine.outstanding at c
  rw [midObj] at l kd c
  cases hw : w.obj? k with
  | none =>
    cases hn : m'.obj? k with
    | none => exact trivial
    | some _ =>
      rw [hn, hw] at l
      cases l
  | some ob =>
    cases hn : m'.obj? k with
    | none =>
      rw [hn, hw] at l
      cases l
    | some ob' =>
      rw [hn, hw] at l kd c
      simp only [Option.map_some, Option.some.injEq] at l kd
      simp only [Option.map_some, Option.getD_some] at c
      show ob'.kind = ob.kind ∧ (ob.handles = 0 → ob'.handles = 0) ∧ (ob.live = false → ob'.live = false) ∧
        (ob'.live = false → ob.live = false ∨ ob.handles = 0)
      exact ⟨kd, fun _ => by omega, fun h => by rw [l]; exact h, fun h => .inl (by rw [← l]; exact h)⟩

/-- A place a machine owes as cleanup is the root of a dead object with no
handle. -/
theorem cleanup_some {m : Machine P} {p : Place} {o : ObjId} (h : m.cleanupObject? p = some o) :
    ∃ ob, m.obj? o = some ob ∧ ob.live = false ∧ ob.handles = 0 ∧ p = ⟨ob.kind.root o, []⟩ := by
  have key : ∀ o', (m.obj? o').any (fun ob => !ob.live && ob.handles == 0 && p == ⟨ob.kind.root o', []⟩) =
      true → ∃ ob, m.obj? o' = some ob ∧ ob.live = false ∧ ob.handles = 0 ∧ p = ⟨ob.kind.root o', []⟩ := by
    intro o' hc
    cases hmo : m.obj? o' with
    | none =>
      rw [hmo] at hc
      simp at hc
    | some ob =>
      rw [hmo] at hc
      simp only [Option.any, Bool.and_eq_true] at hc
      obtain ⟨⟨d, z0⟩, pe⟩ := hc
      exact ⟨ob, rfl, by simpa using d, by simpa using z0, by simpa using pe⟩
  unfold Machine.cleanupObject? at h
  cases hr : p.root with
  | binding a name =>
    rw [hr] at h
    cases h
  | constant x =>
    rw [hr] at h
    cases h
  | state o' =>
    rw [hr] at h
    dsimp only at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      exact key _ hc
    · cases h
  | frozen o' =>
    rw [hr] at h
    dsimp only at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      exact key _ hc
    · cases h
  | word o' =>
    rw [hr] at h
    dsimp only at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      exact key _ hc
    · cases h

/-- What a machine owes as cleanup stays owed across a step that keeps
every object's progress. -/
theorem cleanup_kept {m n : Machine P} (life : OtherStep.Life m n) {p : Place} {o : ObjId}
    (h : m.cleanupObject? p = some o) : n.cleanupObject? p = some o := by
  obtain ⟨ob, hob, dead, zero, rfl⟩ := cleanup_some h
  obtain ⟨ob', hob', dead', zero', kind⟩ := clean_kept life hob dead zero
  have eqp : (⟨ob.kind.root o, []⟩ : Place) = ⟨ob'.kind.root o, []⟩ := by rw [kind]
  rw [eqp]
  exact cleanup_clean hob' dead' zero'

/-- An event that released an object's root stays one as the trace grows
and every object keeps its progress. -/
theorem releaseAt_kept {m n : Machine P} (life : OtherStep.Life m n) {es : List Event}
    (trace : n.trace.toList = m.trace.toList ++ es) (i : Nat) (h : m.objectReleaseAt i = true) :
    n.objectReleaseAt i = true := by
  unfold Machine.objectReleaseAt at h ⊢
  split at h
  · rename_i s p origin heq
    have hn := ReplayEdits.trace_old trace heq
    have lt : i ≤ m.trace.toList.length := by
      have h' := heq
      rw [← Array.getElem?_toList] at h'
      exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp h').1
    rw [hn]
    dsimp only
    rw [trace, List.take_append_of_le_length lt]
    cases hc : m.cleanupObject? p with
    | none =>
      rw [hc] at h
      cases h
    | some o =>
      rw [hc] at h
      rw [cleanup_kept life hc]
      exact h
  · cases h

/-- What a strand owes reads only the object records. -/
theorem owesSame {m n : Machine P} {t : Strand P} (e : ∀ i, m.obj? i = n.obj? i)
    (h : OtherStep.Owes m t) : OtherStep.Owes n t := by
  intro q hq
  have g := h q hq
  cases q with
  | release p w =>
    rcases (show OtherStep.Clean m p ∨ (t.completed = false ∧
        ({ kind := .consume, place := p } : Access).admitted t.writes = true) from g) with
      ⟨o, b, hb, d, z, rfl⟩ | r
    · exact Or.inl ⟨o, b, by rw [← e]; exact hb, d, z, rfl⟩
    · exact Or.inr r
  | endOfLife i r =>
    obtain ⟨b, hb, z⟩ := (show OtherStep.Zero m i from g)
    exact ⟨b, by rw [← e]; exact hb, z⟩
  | drop a => trivial

/-- Whether a step owed is cleanup of an older object reads only the records
of the objects older than the replay. -/
theorem replayed_older {m n : Machine P} {z : StrandId} (h : ∀ o, ¬ z <+: o.1 → n.obj? o = m.obj? o)
    (p : Pending) : Pending.replayed z n p = Pending.replayed z m p := by
  cases p with
  | endOfLife o r => rfl
  | drop a => rfl
  | release p w =>
    have key : ∀ (x y : Machine P), (∀ o, ¬ z <+: o.1 → y.obj? o = x.obj? o) →
        ((x.cleanupObject? p).map fun o => z.isPrefixOf o.1).getD true = false →
        ((y.cleanupObject? p).map fun o => z.isPrefixOf o.1).getD true = false := by
      intro x y hxy hx
      cases hc : x.cleanupObject? p with
      | none =>
        rw [hc] at hx
        cases hx
      | some o =>
        rw [hc] at hx
        simp only [Option.map_some, Option.getD_some] at hx
        obtain ⟨ob, hob, dead, zero, rfl⟩ := cleanup_some hc
        rw [cleanup_clean ((hxy o (prefixOf hx)).trans hob) dead zero]
        simp only [Option.map_some, Option.getD_some]
        exact hx
    show ((n.cleanupObject? p).map fun o => z.isPrefixOf o.1).getD true =
      ((m.cleanupObject? p).map fun o => z.isPrefixOf o.1).getD true
    cases e1 : ((m.cleanupObject? p).map fun o => z.isPrefixOf o.1).getD true with
    | false => exact key m n h e1
    | true =>
      cases e2 : ((n.cleanupObject? p).map fun o => z.isPrefixOf o.1).getD true with
      | false =>
        have back := key n m (fun o ho => (h o ho).symm) e2
        rw [e1] at back
        cases back
      | true => rfl

/-- A drop, as a strand's step: it ends the activation's bindings, keeps
every object and walk, and appends events that access nothing. -/
theorem dropFacts {m n : Machine P} {st : Strand P} {a : ActId} {e : List Effect}
    (h : pendingStep m st (.drop a) = .next n e) :
    n.store = m.store.dropActivation a ∧ n.objects = m.objects ∧ n.walks = m.walks ∧
      ReplaySides.Adds ReplayOwed.NoAccess m n := by
  simp only [pendingStep] at h
  split at h
  · cases h
  · cases h
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((m.emit st.id (activationEnd m a)).dropActivation a).store = _
      rw [Machine.dropActivation_store, Machine.emit_store]
    · show (m.emit st.id (activationEnd m a)).objects = m.objects
      exact ReplayOwed.emit_objects _ _ _
    · show (m.emit st.id (activationEnd m a)).walks = m.walks
      unfold Machine.emit
      split <;> rfl
    · refine ((ReplaySides.Adds.refl m).emit fun k hk => ?_).same rfl
      obtain ⟨roots, rfl⟩ := activationEnd_scope hk
      intro x hx
      cases hx

/-- An activation a run has ended is not begun again where the run's counts
have numbered it: no step begins an activation its source machine has
numbered (`FrameStep.Rel.numbered`). Here the first activation of a strand whose
identity the run has reserved. -/
theorem firstGone [Code C P] {c : C} {env : Env} {s z : StrandId} {inside : Machine P → Prop} :
    ∀ {x w : Machine P}, StepsAlone c env s inside x w → FrameStep.Inv x → Lineage.Reserved x z →
      (z, 0) ∉ x.store.acts → (z, 0) ∉ w.store.acts := by
  intro x w path
  induction path with
  | refl => exact fun _ _ gone => gone
  | step a d _ _ move _ ih =>
    intro inv res gone
    have rel := FrameStep.stepAt_rel (c := c) (src := .strand s) inv move
    refine ih rel.now (FrameStep.reservedGrow res fun y => (rel.grow y).2) fun mem => ?_
    rcases rel.numbered _ mem with old | fresh
    · exact gone old
    · exact fresh ⟨inv.first z, res⟩

/-- A place whose root is no copy of the child's stands for itself on the
starter's stack. -/
theorem onStack_plain (b : MemberSite P) (z : StrandId) {p : Place}
    (away : ∀ i, p.root ≠ (copyPlace (z, 0) i).root) : b.onStack z p = p := by
  unfold MemberSite.onStack
  split
  · rename_i j cl hB
    have sat := List.find?_some hB
    simp only [beq_iff_eq] at sat
    exact absurd sat (away j)
  · rfl

/-- A value at every copy of child `z`: the varied one at an operation's
copy, which holds one, and the mark at a mark's. -/
def filledInit (cells : List Cell) (varied : Store) (z : StrandId) (j : Nat) : Option Held :=
  match cells[j]? with
  | some cl =>
    match cl.family with
    | .op _ _ => varied.get? (copyPlace (z, 0) j)
    | .mark w => some (.owned w)
  | none => none

/-! ## One step of object cleanup

A strand's step that is no release of a program's place ends the life of an
object with no handle or releases the root of one whose life has ended. The
actual execution and a run alone take it by the same rule. -/

/-- What object cleanup `x` leaves of `w` at `w₁`, queuing `pend`. -/
inductive Cleaned (w w₁ : Machine P) : Pending → List Pending → Prop where
  | ended {o : ObjId} {ob : Obj} {walk : Owned → List ObjId}
      (found : w.obj? o = some ob) (alive : ob.live = true) (zero : ob.handles = 0)
      (store : w₁.store = w.store) (walks : w₁.walks = w.walks)
      (others : ∀ k, k ≠ o → w₁.obj? k = w.obj? k)
      (now : w₁.obj? o = some { ob with live := false }) :
      Cleaned w w₁ (.endOfLife o none) [.release ⟨ob.kind.root o, []⟩ walk]
  | released {o : ObjId} {ob : Obj} {walk : Owned → List ObjId} {held : Held} {mid m' : Machine P}
      {pend : List Pending} (found : w.obj? o = some ob) (dead : ob.live = false) (zero : ob.handles = 0)
      (value : w.store.root? (ob.kind.root o) = some held)
      (midStore : mid.store = w.store.setRoot (ob.kind.root o) none) (midWalks : mid.walks = w.walks)
      (midObjects : mid.objects = w.objects)
      (ends : ReplayOwed.Ended mid m' (ReplayOwed.walked walk held) pend)
      (count : ∀ k, m'.outstanding k + (ReplayOwed.walked walk held).count k = mid.outstanding k)
      (objects : ∀ k, w₁.obj? k = m'.obj? k) (walks : w₁.walks = m'.walks) (store : w₁.store = m'.store) :
      Cleaned w w₁ (.release ⟨ob.kind.root o, []⟩ walk) pend

/-- A step a strand owes that is no program place, and gives no state to a
close, is object cleanup. -/
theorem cleanedStep {w nn : Machine P} {st s : Strand P} {x : Pending} {e : List Effect}
    (owes : OtherStep.Owes w s) (mem : x ∈ s.pending) (calm : ReplayOwed.calm x = true)
    (skip : Pending.programPlace w x = false) (h : pendingStep w st x = .next nn e) :
    ∃ pend, nn.strands = Strands.setL w.strands { st with pending := pend ++ st.pending } ∧
      Cleaned w (commit nn e) x pend := by
  cases x with
  | drop a => simp [Pending.programPlace] at skip
  | endOfLife o r =>
    cases r with
    | some r => simp [ReplayOwed.calm] at calm
    | none =>
      obtain ⟨ob, walk, hob, alive, _, strands₁, store₁, walks₁, others₁, objO₁, _⟩ := lifeStep h
      obtain ⟨b, hb, zero⟩ : OtherStep.Zero w o := owes _ mem
      obtain rfl : ob = b := Option.some.inj (hob.symm.trans hb)
      exact ⟨[.release ⟨ob.kind.root o, []⟩ walk], strands₁,
        .ended hob alive zero store₁ walks₁ others₁ objO₁⟩
  | release p walk =>
    cases clean : w.cleanupObject? p with
    | none => simp [Pending.programPlace, clean] at skip
    | some o =>
      obtain ⟨ob, hob, dead, zero, rfl⟩ := cleanup_some clean
      obtain ⟨held, mid, m', pend, hg, clear, mwalks, mobjects, E, count, strands₁, obj₁, walks₁, store₁,
        _⟩ := releaseStep h
      rw [Store.get?_root] at hg
      rw [Store.put_root] at clear
      have mstore := (Option.some.inj clear).symm
      exact ⟨pend, strands₁, .released hob dead zero hg mstore mwalks mobjects E count obj₁ walks₁ store₁⟩

namespace Cleaned
variable {w w₁ : Machine P} {x : Pending} {pend : List Pending}

/-- Object cleanup keeps every object's progress. -/
theorem progress (C : Cleaned w w₁ x pend) : OtherStep.Life w w₁ := by
  cases C with
  | ended found _ zero _ _ others now => exact lifeEnd found zero others now
  | released _ _ _ _ _ _ midObjects ends count objects _ _ =>
    intro k
    have l := lifeEnded midObjects ends count k
    rw [← objects k] at l
    exact l

/-- Object cleanup records no object. -/
theorem recorded (C : Cleaned w w₁ x pend) (k : ObjId) (hk : (w₁.obj? k).isSome = true) :
    (w.obj? k).isSome = true := by
  cases C with
  | @ended o ob _ found _ _ _ _ others _ =>
    by_cases ne : k = o
    · simp [ne, found]
    · rw [others k ne] at hk
      exact hk
  | @released o ob walk held mid m' _ _ _ _ _ _ _ midObjects ends _ objects _ _ =>
    have l := ends.live k
    rw [show mid.obj? k = w.obj? k by unfold Machine.obj?; rw [midObjects]] at l
    rw [objects] at hk
    cases h1 : m'.obj? k with
    | none =>
      rw [h1] at hk
      cases hk
    | some a =>
      rw [h1] at l
      cases h2 : w.obj? k with
      | none =>
        rw [h2] at l
        cases l
      | some _ => rfl

/-- Object cleanup lowers the weight of the objects by at least the steps it
queues. -/
theorem less (C : Cleaned w w₁ x pend) (dead : OtherStep.DeadZero w) {K : List ObjId}
    (cover : ∀ k, (w.obj? k).isSome = true → k ∈ K) :
    ReplayOwed.msum (fun k => ReplayOwed.weight (w₁.obj? k)) K + pend.length ≤
      ReplayOwed.msum (fun k => ReplayOwed.weight (w.obj? k)) K := by
  cases C with
  | @ended o ob _ found alive zero _ _ others now =>
    have memK : o ∈ K := cover o (by simp [found])
    have drop := ReplayOwed.msum_drop (f := fun k => ReplayOwed.weight (w₁.obj? k))
      (g := fun k => ReplayOwed.weight (w.obj? k)) (d := 2) memK
      (fun k _ => by
        by_cases ne : k = o
        · show ReplayOwed.weight (w₁.obj? k) ≤ ReplayOwed.weight (w.obj? k)
          rw [ne, now]
          simp [ReplayOwed.weight]
        · show ReplayOwed.weight (w₁.obj? k) ≤ ReplayOwed.weight (w.obj? k)
          rw [others k ne]
          exact Nat.le_refl _)
      (by
        show ReplayOwed.weight (w₁.obj? o) + 2 ≤ ReplayOwed.weight (w.obj? o)
        rw [now, found]
        simp [ReplayOwed.weight, alive, zero])
    simp only [List.length_cons, List.length_nil]
    omega
  | @released o ob walk held mid m' _ _ _ _ _ _ _ midObjects ends count objects _ _ =>
    have midObj : ∀ k, mid.obj? k = w.obj? k := fun k => by unfold Machine.obj?; rw [midObjects]
    have coverW : ∀ a ∈ ReplayOwed.walked walk held, a ∈ K := fun a ha =>
      cover a (by rw [← midObj]; exact ReplayOwed.ended_recorded count ha)
    have dec := ReplayOwed.msum_ended dead midObjects ends count coverW
    have same : ReplayOwed.msum (fun k => ReplayOwed.weight (w₁.obj? k)) K =
        ReplayOwed.msum (fun k => ReplayOwed.weight (m'.obj? k)) K := by
      congr 1
      funext k
      rw [objects]
    have plen := ends.length
    rw [same]
    omega

/-- Object cleanup queues only object cleanup. -/
theorem queued (C : Cleaned w w₁ x pend) : ∀ p ∈ pend, Pending.programPlace w₁ p = false := by
  cases C with
  | @ended o ob walk _ _ zero _ _ _ now =>
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    have cl : w₁.cleanupObject? ⟨ob.kind.root o, []⟩ = some o :=
      cleanup_clean (ob := { ob with live := false }) now rfl zero
    show (w₁.cleanupObject? ⟨ob.kind.root o, []⟩).isNone = false
    rw [cl]
    rfl
  | released _ _ _ _ _ _ _ ends _ _ _ _ =>
    intro p hp
    obtain ⟨o, _, rfl⟩ := ends.queued p hp
    rfl

/-- Object cleanup changes no place but the root of an object whose life has
ended. -/
theorem agrees (C : Cleaned w w₁ x pend) {p : Place}
    (kept : ∀ o, p.root = .state o ∨ p.root = .frozen o ∨ p.root = .word o →
      ∀ ob, w.obj? o = some ob → ob.live = true) : PlaceAgrees w₁.store w.store p := by
  cases C with
  | ended _ _ _ store _ _ _ =>
    rw [store]
    exact ⟨rfl, fun _ _ => rfl⟩
  | @released o ob _ _ _ _ _ found dead _ _ midStore _ _ ends _ _ _ store =>
    have cleared : w₁.store = w.store.setRoot (ob.kind.root o) none :=
      store.trans (ends.store.trans midStore)
    rw [cleared]
    have ne : p.root ≠ ob.kind.root o := by
      intro eq
      have alive := kept o (by rw [eq]; cases ob.kind <;> simp [ObjKind.root]) ob found
      rw [dead] at alive
      cases alive
    exact ReplayEdits.agrees_of_root (Store.root?_setRoot_other _ _ ne) (ReplayEdits.rootExists_acts rfl _)

end Cleaned

/-- A step owed as cleanup of an older object is no program place. -/
theorem program_replayed {w : Machine P} {z : StrandId} {x : Pending}
    (h : Pending.replayed z w x = false) : Pending.programPlace w x = false := by
  cases x with
  | endOfLife o r => rfl
  | drop a => simp [Pending.replayed] at h
  | release p walk =>
    show (w.cleanupObject? p).isNone = false
    cases hc : w.cleanupObject? p with
    | none => simp [Pending.replayed, hc] at h
    | some o => rfl

/-- A member run alone takes the object cleanup its queue leads with. -/
theorem cleanupStep [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {key : MemberKey} {w : Machine P} {y : StrandId} {s : Strand P} {x : Pending} {ys : List Pending}
    (F : ReplaySides.SoloFacts c env J V den key w y) (look : w.strand? y = some s)
    (active : s.completed = false) (owes : s.pending = x :: ys) (calm : ReplayOwed.calm x = true)
    (skip : Pending.programPlace w x = false) :
    ∃ nn e pend, pendingStep w { s with steps := s.steps + 1, pending := ys } x = .next nn e ∧
      stepBy c env.solo w y = some (commit nn e) ∧
      (commit nn e).strand? y = some { s with steps := s.steps + 1, pending := pend ++ ys } ∧
      (∀ o, (commit nn e).counts o = w.counts o) ∧ (commit nn e).store.acts = w.store.acts ∧
      Cleaned w (commit nn e) x pend := by
  obtain ⟨nn, e, hstep, stepW⟩ := owedExists F.live look active owes F.defined
  have mem : x ∈ s.pending := by rw [owes]; exact List.mem_cons_self
  obtain ⟨pend, strands₁, C⟩ :=
    cleanedStep (F.inv.owes s (List.mem_of_find?_eq_some look)) mem calm skip hstep
  have look₁ := ReplaySteps.found (n := commit nn e) look
    (by show s.id = _; exact ReplaySteps.foundId look) strands₁
  have counts := ReplaySteps.pendingCounts hstep
  have acts := ReplaySteps.pendingKeepsActs hstep fun a h => by
    rw [h] at skip
    simp [Pending.programPlace] at skip
  exact ⟨nn, e, pend, hstep, stepW, look₁, counts, acts, C⟩

section
variable [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {m : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
  {b : MemberSite P} {ids : List StrandId} {n start after : Machine P} {z : StrandId}
  {varied : Store} {v q : Machine P} {current : Strand P} {rest : List (Frame P)}

/-- Each target of the site is a binding or the state of an object the
statement around the site holds: the launch writes each target under the
starter's write holdings (`MemberSite.Targets`). -/
theorem targetRoots
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    ReplayEdits.TargetRoots b current.reach.holding := by
  intro cl mem
  have targets := (given.facts.sites b given.ready.wait.launch).1
  have hw : ({ kind := .write, place := cl.cell.redirectBy b.starter.reach.redirect } : Access) ∈
      cl.reductionAccesses b.starter.reach := by
    unfold Cell.reductionAccesses
    cases cl.family <;> simp
  have d : Access.defined { kind := .write, place := cl.cell.redirectBy b.starter.reach.redirect }
      b.store b.starter.writes = true := by
    simpa [Access.writes] using ((targets.2 cl mem).2 _ hw).2.1
  have adm : Access.admitted { kind := .write, place := cl.cell.redirectBy b.starter.reach.redirect }
      b.starter.writes = true := by
    simp only [Access.defined, Bool.and_eq_true] at d
    exact d.2
  have reach : current.reach = b.starter.reach := given.input.running.2.2.2.2
  show (∃ a name, (cl.cell.redirectBy b.starter.reach.redirect).root = .binding a name) ∨
    ∃ o ∈ current.reach.holding, (cl.cell.redirectBy b.starter.reach.redirect).root = .state o
  unfold Access.admitted at adm
  dsimp only at adm
  generalize (cl.cell.redirectBy b.starter.reach.redirect).root = r at adm ⊢
  cases r with
  | binding a name => exact .inl ⟨a, name, rfl⟩
  | state o =>
    refine .inr ⟨o, ?_, rfl⟩
    rw [reach]
    exact ReplayPlaces.writesHeld (List.contains_iff_mem.mp adm)
  | constant x => simp at adm
  | frozen o => simp at adm
  | word o => simp at adm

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

/-- The starter's queue is quiet along its run from `q`, where it owes
nothing. -/
theorem quietAt
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {inside : Machine P → Prop} {w : Machine P} (path : StepsAlone c env.solo b.starter.id inside q w) :
    Quiet b.starter.id w := by
  refine quietRun (fun x pre => ?_) path (.refl _) ?_
  · have rows := (ReplayControl.starterRows given pre).2.1
    rw [← given.paused.id] at rows
    exact rows
  intro s look p hp
  obtain rfl : current = s := Option.some.inj (given.input.running.1.symm.trans look)
  rw [given.input.running.2.2.1] at hp
  cases hp

/-- A step of the starter that owes the child nothing keeps the position:
it queues only cleanup of older objects in front of the rest of its queue,
whose classification it keeps, and leaves the counts and activations. -/
theorem keptPosition {u w w₁ : Machine P} {t s : Strand P} {x : Pending} {ys pend : List Pending}
    (pos : ReplayAt c env b z varied v q current rest u w) (look : u.strand? z = some t)
    (active : t.completed = false) (lookS : w.strand? b.starter.id = some s)
    (owes : s.pending = x :: ys) (skip : Pending.replayed z w x = false)
    (lookS₁ : w₁.strand? b.starter.id = some { s with steps := s.steps + 1, pending := pend ++ ys })
    (queued : ∀ p ∈ pend, Pending.replayed z w₁ p = false)
    (kept : ∀ p ∈ ys, Pending.replayed z w₁ p = Pending.replayed z w p)
    (counts : ∀ o, w₁.counts o = w.counts o) (acts : w₁.store.acts = w.store.acts)
    (storage : ReplayStorage b z v q current u w₁) :
    ReplayAt c env b z varied v q current rest u w₁ := by
  obtain ⟨t₀, look₀, running, _⟩ := pos.child
  obtain rfl : t = t₀ := Option.some.inj (look.symm.trans look₀)
  have R := running active
  obtain ⟨s₀, lookS₀, eqS, holdS, roS, filterS⟩ := R.stack
  obtain rfl : s = s₀ := Option.some.inj (lookS.symm.trans lookS₀)
  have filter₁ : (pend ++ ys).filter (Pending.replayed z w₁) =
      (t.pending.filter (Pending.replayed z u)).map (Pending.onStack b z) := by
    rw [List.filter_append, filterNone queued, List.nil_append, List.filter_congr kept, ← filterS, owes]
    simp [skip]
  refine ⟨pos.begun, pos.remaining, ⟨t, look, fun _ => ?_, fun done => ?_⟩, ?_, pos.entry, storage⟩
  · refine ⟨⟨_, lookS₁, ?_, holdS, roS, filter₁⟩, R.member, R.redirect, ?_, ?_, R.frames⟩
    · (rw [eqS]) <;> rfl
    · intro a h
      rw [acts]
      exact R.own a h
    · intro a h
      rw [acts]
      exact R.others a h
  · rw [active] at done
    cases done
  · intro o
    rw [counts]
    exact pos.counts o

/-- One step of the starter's cleanup of an older object ahead of what it
replays: it is defined, keeps the position, records no new object, and
lowers the weight of the objects plus the length of the queue. -/
theorem leadStep (held : SoloHeldObjectsLive)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w : Machine P} {t s : Strand P} {x : Pending} {ys : List Pending}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    (pos : ReplayAt c env b z varied v q current rest u w) (look : u.strand? z = some t)
    (active : t.completed = false) (lookS : w.strand? b.starter.id = some s)
    (owes : s.pending = x :: ys) (skip : Pending.replayed z w x = false)
    {K : List ObjId} (cover : ∀ k, (w.obj? k).isSome = true → k ∈ K) :
    ∃ w₁ s₁, z <+: w.originOf b.starter.id ∧ stepBy c env.solo w b.starter.id = some w₁ ∧
      ReplayAt c env b z varied v q current rest u w₁ ∧ w₁.strand? b.starter.id = some s₁ ∧
      (∀ k, (w₁.obj? k).isSome = true → (w.obj? k).isSome = true) ∧
      ReplayOwed.msum (fun k => ReplayOwed.weight (w₁.obj? k)) K + s₁.pending.length <
        ReplayOwed.msum (fun k => ReplayOwed.weight (w.obj? k)) K + s.pending.length := by
  obtain ⟨t₀, look₀, running, _⟩ := pos.child
  obtain rfl : t = t₀ := Option.some.inj (look.symm.trans look₀)
  obtain ⟨s₀, lookS₀, eqS, _, _, _⟩ := (running active).stack
  obtain rfl : s = s₀ := Option.some.inj (lookS.symm.trans lookS₀)
  obtain ⟨t₂, look₂, record⟩ := ReplayControl.childAt given pos.begun
  obtain rfl : t = t₂ := Option.some.inj (look.symm.trans look₂)
  have sActive : s.completed = false := by
    have e : s.completed = current.completed := by rw [eqS]
    rw [e]
    exact given.input.running.2.2.2.1
  have inside : z <+: w.originOf b.starter.id := by
    have fr : s.frames = t.frames ++ rest := by rw [eqS]
    cases hf : t.frames with
    | nil => exact absurd hf (record.frames active)
    | cons g gs =>
      have org := (record.origins g (by rw [hf]; exact List.mem_cons_self)).1
      unfold Machine.originOf
      rw [lookS]
      simp only [Strand.origin, fr, hf, List.cons_append]
      exact org
  obtain ⟨birth, _⟩ := ReplayControl.starterBirth given
  have idY : b.starter.id = y := given.paused.id
  have solo := ReplayControl.starterPath given path
  have F : ReplaySides.SoloFacts c env J V den k w b.starter.id := by
    rw [idY]
    exact ReplaySides.soloFacts given.facts birth given.ready.live solo
  obtain ⟨safe, _⟩ := safeAlong solo (birthSafe birth).1 (birthSafe birth).2
  have memX : x ∈ s.pending := by rw [owes]; exact List.mem_cons_self
  obtain ⟨nn, e, pend, hstep, stepW, lookS₁, counts₁, acts₁, cleaned⟩ :=
    cleanupStep F lookS sActive owes (quietAt given path s lookS x memX) (program_replayed skip)
  have path₁ := ReplayControl.snoc path inside stepW
  have F₁ := ReplaySides.soloFacts given.facts birth given.ready.live (ReplayControl.starterPath given path₁)
  obtain ⟨sK, lookK, _, holdK, roK⟩ := ReplayControl.keepsAt given path
  obtain rfl : s = sK := Option.some.inj (lookS.symm.trans lookK)
  have reachS : s.reach = current.reach := starterReach eqS holdK roK
  have liveW := starterHeld held given path lookS sActive
  have liveN := starterHeld held given path₁ lookS₁ sActive
  have kept : ∀ p ∈ ys, Pending.replayed z (commit nn e) p = Pending.replayed z w p := fun p hp =>
    replayedKept (F.inv.owes s (List.mem_of_find?_eq_some lookS)) cleaned.progress liveW liveN p
      (by rw [owes]; exact List.mem_cons_of_mem _ hp)
  refine ⟨commit nn e, { s with steps := s.steps + 1, pending := pend ++ ys }, inside, stepW, ?_, lookS₁,
    cleaned.recorded, ?_⟩
  · cases cleaned with
    | @ended o ob walk hob alive zero store₁ walks₁ others₁ objO =>
      have older : ¬ z <+: o.1 := prefixOf (show z.isPrefixOf o.1 = false from skip)
      refine keptPosition (pend := [Pending.release ⟨ob.kind.root o, []⟩ walk]) pos look active lookS owes
        skip lookS₁ ?_ kept counts₁ acts₁ ?_
      · intro p hp
        rw [List.mem_singleton] at hp
        subst hp
        have cl : (commit nn e).cleanupObject? ⟨ob.kind.root o, []⟩ = some o :=
          cleanup_clean (m := commit nn e) (ob := { ob with live := false }) objO rfl zero
        show (((commit nn e).cleanupObject? ⟨ob.kind.root o, []⟩).map fun o => z.isPrefixOf o.1).getD true
          = false
        rw [cl]
        exact notPrefix older
      · refine ReplayEdits.starterOlder pos.storage (targetRoots given) ?_ ?_
        · intro r ne
          exact absurd (congrArg (fun st : Store => st.root? r) store₁) ne
        · refine ⟨acts₁, fun k hk => ?_, fun k hk => ?_⟩
          · have ne : k ≠ o := fun h => older (h ▸ hk)
            refine ⟨others₁ k ne, ?_⟩
            unfold Machine.walk?
            rw [walks₁]
          · by_cases ne : k = o
            · rw [ne, objO] at hk
              simp at hk
            · rw [others₁ k ne] at hk
              exact hk
    | @released o ob walk held' mid m' _ hob dead zero hg mstore mwalks mobjects E count objN walks₁ store₁ =>
      have older : ¬ z <+: o.1 := by
        apply prefixOf
        have r : (((w.cleanupObject? ⟨ob.kind.root o, []⟩).map fun o => z.isPrefixOf o.1).getD true) = false :=
          skip
        rw [cleanup_clean hob dead zero] at r
        exact r
      have notHeld : o ∉ current.reach.holding := by
        intro h
        obtain ⟨ob', hob', live'⟩ := liveW o (by rw [reachS]; exact h)
        rw [hob] at hob'
        obtain rfl := Option.some.inj hob'
        rw [dead] at live'
        cases live'
      have rootKind : ob.kind.root o = .state o ∨ ob.kind.root o = .frozen o ∨ ob.kind.root o = .word o := by
        cases hk : ob.kind <;> simp [ObjKind.root]
      have apart : ∀ x, z <+: x.1 → x ∉ ReplayOwed.walked walk held' := fun x hx =>
        ReplayOwed.walkApart lookS hstep safe.ids safe.1.1 F.counted F₁.counted F.inv.dead hg
          (pos.storage.older.2 o x _ held' older notHeld rootKind hg hx)
      have deadN : ((commit nn e).obj? o).all Obj.live = false := by
        rw [objN]
        have l := E.live o
        rw [show mid.obj? o = w.obj? o by unfold Machine.obj?; rw [mobjects], hob] at l
        cases h : m'.obj? o with
        | none =>
          rw [h] at l
          cases l
        | some ob'' =>
          rw [h] at l
          simp only [Option.map_some, Option.some.injEq] at l
          simp [Option.all, l, dead]
      refine keptPosition pos look active lookS owes skip lookS₁ ?_ kept counts₁ acts₁ ?_
      · intro p hp
        obtain ⟨x, hx, rfl⟩ := E.queued p hp
        exact notPrefix fun h => apart x h hx
      · refine ReplayEdits.starterOlder pos.storage (targetRoots given)
          (rootsReleased (store₁.trans (E.store.trans mstore)) older notHeld deadN) ?_
        exact sideEnded E mwalks mobjects objN walks₁ acts₁ apart
  · have dec := cleaned.less F.inv.dead cover
    show _ + (pend ++ ys).length < _
    rw [owes, List.length_append, List.length_cons]
    omega

/-- The starter's cleanup of older objects, by induction on its weight. -/
theorem leadingAux (held : SoloHeldObjectsLive)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u : Machine P} {t : Strand P} (look : u.strand? z = some t) (active : t.completed = false)
    (K : List ObjId) :
    ∀ (N : Nat) (w : Machine P) (s : Strand P),
      StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w →
      ReplayAt c env b z varied v q current rest u w → w.strand? b.starter.id = some s →
      (∀ k, (w.obj? k).isSome = true → k ∈ K) →
      ReplayOwed.msum (fun k => ReplayOwed.weight (w.obj? k)) K + s.pending.length ≤ N →
      ∃ w₁, StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) w w₁ ∧
        ReplayAt c env b z varied v q current rest u w₁ ∧
        ∃ s₁, w₁.strand? b.starter.id = some s₁ ∧ (s₁.pending.head?.all (Pending.replayed z w₁)) = true := by
  intro N
  induction N with
  | zero =>
    intro w s _ pos lookS _ bound
    cases hp : s.pending with
    | nil => exact ⟨w, .refl _, pos, s, lookS, by simp [hp]⟩
    | cons x ys =>
      rw [hp, List.length_cons] at bound
      omega
  | succ N ih =>
    intro w s path pos lookS cover bound
    cases hp : s.pending with
    | nil => exact ⟨w, .refl _, pos, s, lookS, by simp [hp]⟩
    | cons x ys =>
      cases rep : Pending.replayed z w x with
      | true => exact ⟨w, .refl _, pos, s, lookS, by simp [hp, rep]⟩
      | false =>
        obtain ⟨w₁, s₁, inside, stepW, pos₁, lookS₁, cover₁, less⟩ :=
          leadStep held given path pos look active lookS hp rep cover
        obtain ⟨w₂, path₂, pos₂, rest₂⟩ := ih w₁ s₁ (ReplayControl.snoc path inside stepW) pos₁ lookS₁
          (fun k hk => cover k (cover₁ k hk)) (by omega)
        exact ⟨w₂, .step _ _ _ inside stepW path₂, pos₂, rest₂⟩

/-- (1) The starter's cleanup of older objects ahead of what it replays ends
after finitely many of its steps, each kept by the position. -/
theorem leading (held : SoloHeldObjectsLive)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w : Machine P} {t : Strand P}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    (pos : ReplayAt c env b z varied v q current rest u w) (look : u.strand? z = some t)
    (active : t.completed = false) :
    ∃ w₁, StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) w w₁ ∧
      ReplayAt c env b z varied v q current rest u w₁ ∧
      ∃ s₁, w₁.strand? b.starter.id = some s₁ ∧
        (s₁.pending.head?.all (Pending.replayed z w₁)) = true := by
  obtain ⟨t₀, look₀, running, _⟩ := pos.child
  obtain rfl : t = t₀ := Option.some.inj (look.symm.trans look₀)
  obtain ⟨s, lookS, _⟩ := (running active).stack
  exact leadingAux held given look active (w.objects.map Prod.fst) _ w s path pos lookS
    (fun _ hk => ReplayOwed.keyOf hk) (Nat.le_refl _)

/-- The child owes nothing at its launch. -/
theorem childEmpty
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    ∃ t, b.start.strand? z = some t ∧ t.pending = [] := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp given.input.child
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  rw [given.launch.size] at lt
  obtain ⟨entry, args, ha⟩ : ∃ entry args, b.entries[j]? = some (entry, args) :=
    ⟨b.entries[j].1, b.entries[j].2, List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, indexed⟩ := given.launch.stack
  obtain ⟨_, _, _, _, _, _, _, _, ⟨child, look, _, _, _, _, pending, _⟩, _⟩ :=
    indexed j z entry args hj ha
  exact ⟨child, look, pending⟩

/-- The child's queue is quiet along its actual run from its launch. -/
theorem quietChild
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u₀ : Machine P} (path₀ : StepsAlone c env.solo z (fun _ => True) b.start u₀) : Quiet z u₀ := by
  obtain ⟨_, birth, _, _⟩ := ReplaySides.childBirth given
  refine quietRun (fun x pre => (ReplaySides.soloFacts given.facts birth given.ready.live pre).rows)
    path₀ (.refl _) ?_
  intro s look p hp
  obtain ⟨t0, look0, pend0⟩ := childEmpty given
  obtain rfl : t0 = s := Option.some.inj (look0.symm.trans look)
  rw [pend0] at hp
  cases hp

/-- (2) The child's cleanup of an older object, without the starter. Its
actual run, whose record, objects and older roots are the child's, owes the
same step, which counts every handle before and after it. -/
theorem alone (held : SoloHeldObjectsLive)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w u' : Machine P} {t : Strand P} {x : Pending} {xs : List Pending}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    (pos : ReplayAt c env b z varied v q current rest u w) (look : u.strand? z = some t)
    (active : t.completed = false) (hp : t.pending = x :: xs) (step : stepBy c env.solo u z = some u')
    (skip : Pending.replayed z u x = false) :
    ReplayStorage b z v q current u' w ∧
      ∃ t', u'.strand? z = some t' ∧
        t'.pending.filter (Pending.replayed z u') = xs.filter (Pending.replayed z u) := by
  obtain ⟨t₀, look₀, running, _⟩ := pos.child
  obtain rfl : t = t₀ := Option.some.inj (look.symm.trans look₀)
  have R := running active
  obtain ⟨s, lookS, eqS, holdS, _, _⟩ := R.stack
  obtain ⟨sK, lookK, _, holdK, roK⟩ := ReplayControl.keepsAt given path
  obtain rfl : s = sK := Option.some.inj (lookS.symm.trans lookK)
  have reachS : s.reach = current.reach := starterReach eqS holdK roK
  have holdT : t.reach.holding = current.reach.holding := by rw [← holdS, reachS]
  obtain ⟨_, birth, _, starts⟩ := ReplaySides.childBirth given
  obtain ⟨u₀, path₀, strand₀, _, _, objects₀, _, agree₀, _, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch starts given.input.legal pos.begun
  have F₀ := ReplaySides.soloFacts given.facts birth given.ready.live path₀
  have look₀' : u₀.strand? z = some t := strand₀.trans look
  have objEq : ∀ k, u₀.obj? k = u.obj? k := fun k => by unfold Machine.obj?; rw [objects₀]
  have owesT : OtherStep.Owes u t := owesSame objEq (F₀.inv.owes t (List.mem_of_find?_eq_some look₀'))
  have liveU := childHeld held given pos.begun look active
  have begun₁ := ReplayControl.snoc pos.begun trivial step
  obtain ⟨nn, e, hstep, rfl⟩ := ReplaySteps.pendingNext step look hp
  have memX : x ∈ t.pending := by rw [hp]; exact List.mem_cons_self
  have keptOf : ∀ t₁ : Strand P, (commit nn e).strand? z = some t₁ → t₁.reach = t.reach →
      t₁.completed = false → OtherStep.Life u (commit nn e) →
      ∀ p ∈ xs, Pending.replayed z (commit nn e) p = Pending.replayed z u p := by
    intro t₁ lookT₁ reach₁ act₁ life p hp'
    have liveN := childHeld held given begun₁ lookT₁ act₁
    rw [reach₁] at liveN
    exact replayedKept owesT life liveU liveN p (by rw [hp]; exact List.mem_cons_of_mem _ hp')
  have filterOf : ∀ pend : List Pending, (∀ p ∈ pend, Pending.replayed z (commit nn e) p = false) →
      (∀ p ∈ xs, Pending.replayed z (commit nn e) p = Pending.replayed z u p) →
      (pend ++ xs).filter (Pending.replayed z (commit nn e)) = xs.filter (Pending.replayed z u) := by
    intro pend queued kept
    rw [List.filter_append, filterNone queued, List.nil_append, List.filter_congr kept]
  cases x with
  | drop a => simp [Pending.replayed] at skip
  | endOfLife o r =>
    have older : ¬ z <+: o.1 := prefixOf (show z.isPrefixOf o.1 = false from skip)
    cases r with
    | some r =>
      have calm := quietChild given path₀ t look₀' _ memX
      simp [ReplayOwed.calm] at calm
    | none =>
      have actsN := ReplaySteps.pendingKeepsActs hstep fun _ h => by cases h
      have acts₁ : (commit nn e).store.acts = u.store.acts := actsN
      obtain ⟨ob, walk, hob, _, _, strands₁, store₁, walks₁, others₁, objO₁, adds⟩ := lifeStep hstep
      obtain ⟨b0, hb0, zero⟩ : OtherStep.Zero u o := owesT _ memX
      obtain rfl : ob = b0 := Option.some.inj (hob.symm.trans hb0)
      have objO : (commit nn e).obj? o = some { ob with live := false } := objO₁
      have objK : ∀ k, k ≠ o → (commit nn e).obj? k = u.obj? k := others₁
      have life : OtherStep.Life u (commit nn e) := lifeEnd hob zero objK objO
      have lookT₁ := ReplaySteps.found (n := commit nn e) look
        (by show t.id = _; exact ReplaySteps.foundId look) strands₁
      obtain ⟨es, tr, kinds⟩ := adds
      refine ⟨?_, _, lookT₁, ?_⟩
      · refine ReplayEdits.childOlder pos.storage ?_ ?_ tr ?_ (releaseAt_kept life tr)
        · intro r ne
          exact absurd (congrArg (fun st : Store => st.root? r) store₁) ne
        · refine ⟨acts₁, fun k hk => ?_, fun k hk => ?_⟩
          · have ne : k ≠ o := fun h => older (h ▸ hk)
            refine ⟨objK k ne, ?_⟩
            unfold Machine.walk?
            rw [show (commit nn e).walks = u.walks from walks₁]
          · by_cases ne : k = o
            · rw [ne, objO] at hk
              simp at hk
            · rw [objK k ne] at hk
              exact hk
        · intro ev hev a hk _
          exact absurd hk (kinds ev hev a)
      · refine filterOf [Pending.release ⟨ob.kind.root o, []⟩ walk] (fun p hp' => ?_)
          (keptOf _ lookT₁ rfl active life)
        rw [List.mem_singleton] at hp'
        subst hp'
        have cl : (commit nn e).cleanupObject? ⟨ob.kind.root o, []⟩ = some o :=
          cleanup_clean (m := commit nn e) (ob := { ob with live := false }) objO rfl zero
        show (((commit nn e).cleanupObject? ⟨ob.kind.root o, []⟩).map fun o => z.isPrefixOf o.1).getD true
          = false
        rw [cl]
        exact notPrefix older
  | release p walk =>
    have clean : OtherStep.Clean u p := by
      rcases (show OtherStep.Clean u p ∨ (t.completed = false ∧
          ({ kind := .consume, place := p } : Access).admitted t.writes = true) from owesT _ memX) with
        clean | ⟨_, adm⟩
      · exact clean
      · have noCl := cleanup_admitted (x := u) adm liveU
        simp [Pending.replayed, noCl] at skip
    obtain ⟨o, ob, hob, dead, zero, rfl⟩ := clean
    have cl := cleanup_clean hob dead zero
    have older : ¬ z <+: o.1 := by
      apply prefixOf
      have r : (((u.cleanupObject? ⟨ob.kind.root o, []⟩).map fun o => z.isPrefixOf o.1).getD true) = false :=
        skip
      rw [cl] at r
      exact r
    have notHeld : o ∉ current.reach.holding := by
      intro h
      obtain ⟨ob', hob', live'⟩ := liveU o (by rw [holdT]; exact h)
      rw [hob] at hob'
      obtain rfl := Option.some.inj hob'
      rw [dead] at live'
      cases live'
    have rootKind : ob.kind.root o = .state o ∨ ob.kind.root o = .frozen o ∨ ob.kind.root o = .word o := by
      cases hk : ob.kind <;> simp [ObjKind.root]
    have actsN := ReplaySteps.pendingKeepsActs hstep fun _ h => by cases h
    have acts₁ : (commit nn e).store.acts = u.store.acts := actsN
    obtain ⟨held', mid, m', pend, hg, clear, mwalks, mobjects, E, count, strands₁, obj₁, walks₁, store₁, adds⟩ :=
      releaseStep hstep
    rw [Store.get?_root] at hg
    rw [Store.put_root] at clear
    have mstore := (Option.some.inj clear).symm
    have notBinding : ∀ a nm, (⟨ob.kind.root o, []⟩ : Place).root = .binding a nm → ¬ z <+: a.1 := by
      intro a nm h
      rcases rootKind with h' | h' | h' <;> rw [h'] at h <;> cases h
    have hg₀ : u₀.store.root? (ob.kind.root o) = some held' := (agree₀ ⟨ob.kind.root o, []⟩ notBinding).trans hg
    obtain ⟨n₀, e₀, hstep₀, stepW₀⟩ := owedExists F₀.live look₀' active hp F₀.defined
    have F₀' := ReplaySides.soloFacts given.facts birth given.ready.live (ReplayControl.snoc path₀ trivial stepW₀)
    obtain ⟨safe₀, _⟩ := safeAlong path₀ (birthSafe birth).1 (birthSafe birth).2
    have apart : ∀ x, z <+: x.1 → x ∉ ReplayOwed.walked walk held' := fun x hx =>
      ReplayOwed.walkApart look₀' hstep₀ safe₀.ids safe₀.1.1 F₀.counted F₀'.counted F₀.inv.dead hg₀
        (pos.storage.older.1 o x _ held' older notHeld rootKind hg hx)
    have midObj : ∀ k, mid.obj? k = u.obj? k := fun k => by unfold Machine.obj?; rw [mobjects]
    have objN : ∀ k, (commit nn e).obj? k = m'.obj? k := obj₁
    have life₀ : OtherStep.Life u m' := lifeEnded mobjects E count
    have life : OtherStep.Life u (commit nn e) := fun k => by rw [objN]; exact life₀ k
    have deadN : ((commit nn e).obj? o).all Obj.live = false := by
      rw [objN]
      have l := E.live o
      rw [midObj, hob] at l
      cases h : m'.obj? o with
      | none =>
        rw [h] at l
        cases l
      | some ob'' =>
        rw [h] at l
        simp only [Option.map_some, Option.some.injEq] at l
        simp [Option.all, l, dead]
    have lookT₁ := ReplaySteps.found (n := commit nn e) look
      (by show t.id = _; exact ReplaySteps.foundId look) strands₁
    have storeN : (commit nn e).store = u.store.setRoot (ob.kind.root o) none :=
      store₁.trans (E.store.trans mstore)
    obtain ⟨es, tr, kinds⟩ := adds
    refine ⟨?_, _, lookT₁, ?_⟩
    · refine ReplayEdits.childOlder pos.storage (rootsReleased storeN older notHeld deadN)
        (sideEnded E mwalks mobjects objN walks₁ acts₁ apart) tr ?_ (releaseAt_kept life tr)
      intro ev hev a hk _
      have ha := kinds ev hev a hk
      subst ha
      show (commit nn e).store.root? (ob.kind.root o) ≠ u.store.root? (ob.kind.root o)
      rw [storeN, Store.root?_setRoot_self, hg]
      simp
    · refine filterOf pend (fun p hp' => ?_) (keptOf _ lookT₁ rfl active life)
      obtain ⟨x, hx, rfl⟩ := E.queued p hp'
      exact notPrefix fun h => apart x h hx

/-- The child's first activation is in its launch. -/
theorem startActs
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    (z, 0) ∈ b.start.store.acts := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp given.input.child
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  rw [given.launch.size] at lt
  obtain ⟨entry, args, ha⟩ : ∃ entry args, b.entries[j]? = some (entry, args) :=
    ⟨b.entries[j].1, b.entries[j].2, List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, indexed⟩ := given.launch.stack
  obtain ⟨_, _, _, _, _, _, inStart, _⟩ := indexed j z entry args hj ha
  exact inStart

/-- The child's launch with other values at its copies keeps the frame
invariant: the copies are bindings of its first activation. -/
theorem copiedInv
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    (init : Nat → Option Held) :
    FrameStep.Inv ({ b.start with store := Segments.copyStore b.start.store z init b.cells.length } :
      Machine P) := by
  obtain ⟨_, birth, _, _⟩ := ReplaySides.childBirth given
  have inv := (birthSafe birth).2
  refine ⟨inv.record, Segments.copyStore_bound inv.bound (startActs given) _, fun act h => inv.acts act ?_,
    inv.ids, inv.frames, inv.first⟩
  rw [← Segments.copyStore_acts (s := b.start.store) (z := z) (init := init) (n := b.cells.length)]
  exact h

/-- The child's run from varied copies starts where the frame invariant
holds. -/
theorem variedInv
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    FrameStep.Inv ({ b.start with store := varied } : Machine P) := by
  rcases given.input.legal.1 with eq | ⟨init, eq⟩
  · obtain ⟨_, birth, _, _⟩ := ReplaySides.childBirth given
    rw [eq]
    exact (birthSafe birth).2
  · have e : varied = Segments.copyStore b.start.store z init b.cells.length := eq
    rw [e]
    exact copiedInv given init

/-- The child's run from varied copies ends with its first activation where
the site has a cell: started instead from a value at every copy, the run
leaves a value at each, which a binding holds only while its activation
exists, and the two runs have the same activations. -/
theorem firstAtEnd
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {i : Nat} {cl : Cell} (hi : b.cells[i]? = some cl) : (z, 0) ∈ v.store.acts := by
  obtain ⟨key, _, fresh, starts⟩ := ReplaySides.childBirth given
  obtain ⟨siteTargets, contributions⟩ := given.facts.sites b given.ready.wait.launch
  obtain ⟨_, _, run⟩ := contributions z key starts.2.2.2.2.2.2 fresh
  have legal : b.CopyStarts T z
      (Segments.copyStore b.start.store z (filledInit b.cells varied z) b.cells.length) := by
    refine ⟨.inr ⟨filledInit b.cells varied z, rfl⟩, fun j cl' hj => ?_⟩
    show Segments.Legal (T cl'.cell) cl'.family
      ((Segments.copyStore b.start.store z (filledInit b.cells varied z) b.cells.length).get?
        (copyPlace (z, 0) j))
    rw [Segments.copyStore_get_copy (List.getElem?_eq_some_iff.mp hj).1]
    have vl : Segments.Legal (T cl'.cell) cl'.family (varied.get? (copyPlace (z, 0) j)) :=
      given.input.legal.2 j cl' hj
    cases hf : cl'.family with
    | op identity combine =>
      have e : filledInit b.cells varied z j = varied.get? (copyPlace (z, 0) j) := by
        simp only [filledInit, hj, hf]
      rw [e]
      rw [hf] at vl
      exact vl
    | mark w =>
      have e : filledInit b.cells varied z j = some (.owned w) := by
        simp only [filledInit, hj, hf]
      rw [e]
      exact ⟨trivial, .inr ⟨w, rfl, (Segments.markTargets siteTargets (List.mem_of_getElem? hj) hf).1⟩⟩
  obtain ⟨tc, hv, finished⟩ := given.input.complete
  obtain ⟨_, v', path', _, _, _, _, acts, _, _, leaves⟩ :=
    run varied _ given.input.legal legal v given.input.isolated
  have filled : (v'.store.get? (copyPlace (z, 0) i)).isSome = true := by
    refine Segments.leaves_isSome ?_ (leaves tc hv finished i cl hi)
    rw [Segments.copyStore_get_copy (List.getElem?_eq_some_iff.mp hi).1]
    have vl : Segments.Legal (T cl.cell) cl.family (varied.get? (copyPlace (z, 0) i)) :=
      given.input.legal.2 i cl hi
    cases hf : cl.family with
    | op identity combine =>
      have e : filledInit b.cells varied z i = varied.get? (copyPlace (z, 0) i) := by
        simp only [filledInit, hi, hf]
      rw [e]
      rw [hf] at vl
      cases hg : varied.get? (copyPlace (z, 0) i) with
      | none =>
        rw [hg] at vl
        exact False.elim vl.1
      | some _ => rfl
    | mark w => simp [filledInit, hi, hf]
  have invV : FrameStep.Inv v' := FrameStep.inv_reaches path'.reaches (copiedInv given _)
  rw [← acts]
  exact invV.bound (z, 0) (copyName i) filled

/-- While the child runs, it has dropped its first activation only where the
site has no cell: its run ends with that activation, which no step begins
again. -/
theorem keepsFirst
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u' : Machine P} (begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u')
    (remaining : StepsAlone c env.solo z (fun _ => True) u' v)
    (gone : (z, 0) ∉ u'.store.acts) : b.cells = [] := by
  cases hc : b.cells with
  | nil => rfl
  | cons cl cls =>
    exfalso
    have hi : b.cells[0]? = some cl := by rw [hc]; rfl
    have kept := firstAtEnd given hi
    have inv : FrameStep.Inv u' := FrameStep.inv_reaches begun.reaches (variedInv given)
    obtain ⟨t', look', _⟩ := ReplayControl.childAt given begun
    have res : Lineage.Reserved u' z := by
      have r := inv.ids t' (List.mem_of_find?_eq_some look')
      rwa [ReplaySteps.foundId look'] at r
    exact firstGone remaining inv res gone kept

/-- (3) Every other step the child owes, beside the step it stands for on
the starter's stack: a drop and an end of life here, a release by
`MemberReplayRelease`. -/
theorem matched (held : SoloHeldObjectsLive) (release : MemberReplayRelease)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w u' : Machine P} {t : Strand P} {x : Pending} {xs : List Pending}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    (pos : ReplayAt c env b z varied v q current rest u w) (look : u.strand? z = some t)
    (active : t.completed = false) (hp : t.pending = x :: xs) (step : stepBy c env.solo u z = some u')
    (keep : Pending.replayed z u x = true) {s : Strand P} {ys : List Pending}
    (lookS : w.strand? b.starter.id = some s) (owes : s.pending = Pending.onStack b z x :: ys) :
    ∃ w', stepBy c env.solo w b.starter.id = some w' ∧ ReplayStorage b z v q current u' w' ∧
      ∃ t' s', u'.strand? z = some t' ∧ w'.strand? b.starter.id = some s' ∧
        s'.pending.filter (Pending.replayed z w') =
          (t'.pending.filter (Pending.replayed z u')).map (Pending.onStack b z) := by
  obtain ⟨t₀, look₀, running, _⟩ := pos.child
  obtain rfl : t = t₀ := Option.some.inj (look.symm.trans look₀)
  have R := running active
  obtain ⟨s₀, lookS₀, eqS, _, _, filterS⟩ := R.stack
  obtain rfl : s = s₀ := Option.some.inj (lookS.symm.trans lookS₀)
  obtain ⟨t₂, look₂, record⟩ := ReplayControl.childAt given pos.begun
  obtain rfl : t = t₂ := Option.some.inj (look.symm.trans look₂)
  have sActive : s.completed = false := by
    have e : s.completed = current.completed := by rw [eqS]
    rw [e]
    exact given.input.running.2.2.2.1
  have fT : t.frames.isEmpty = false := by
    cases hf : t.frames with
    | nil => exact absurd hf (record.frames active)
    | cons _ _ => rfl
  have fS : s.frames.isEmpty = false := by
    have fr : s.frames = t.frames ++ rest := by rw [eqS]
    rw [fr]
    cases hf : t.frames with
    | nil => exact absurd hf (record.frames active)
    | cons _ _ => rfl
  obtain ⟨birth, _⟩ := ReplayControl.starterBirth given
  have idY : b.starter.id = y := given.paused.id
  have F := ReplaySides.soloFacts given.facts birth given.ready.live (ReplayControl.starterPath given path)
  have defined : ∀ why, stepStrand c env.solo w b.starter.id ≠ .stop (.stuck why) := by
    rw [idY]
    exact F.defined
  obtain ⟨nn₂, e₂, hstepS, stepW⟩ := owedExists F.live lookS sActive owes defined
  obtain ⟨nn₁, e₁, hstep, rfl⟩ := ReplaySteps.pendingNext step look hp
  obtain ⟨_, birthZ, _, startsZ⟩ := ReplaySides.childBirth given
  obtain ⟨u₀, path₀, strand₀, _, _, objects₀, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch startsZ given.input.legal pos.begun
  have F₀ := ReplaySides.soloFacts given.facts birthZ given.ready.live path₀
  have look₀' : u₀.strand? z = some t := strand₀.trans look
  have objEq : ∀ k, u₀.obj? k = u.obj? k := fun k => by unfold Machine.obj?; rw [objects₀]
  have owesT : OtherStep.Owes u t := owesSame objEq (F₀.inv.owes t (List.mem_of_find?_eq_some look₀'))
  have memX : x ∈ t.pending := by rw [hp]; exact List.mem_cons_self
  have tailEq : ∀ _ : Pending.replayed z w (Pending.onStack b z x) = true,
      ys.filter (Pending.replayed z w) = (xs.filter (Pending.replayed z u)).map (Pending.onStack b z) := by
    intro hx
    have f := filterS
    rw [owes, hp, ReplayPlaces.filterKeep hx, ReplayPlaces.filterKeep keep, List.map_cons] at f
    exact (List.cons.inj f).2
  cases x with
  | drop a =>
    have hS : pendingStep w { s with steps := s.steps + 1, pending := ys } (.drop a) = .next nn₂ e₂ := hstepS
    have pre : z <+: a.1 := record.drops a memX
    have strandsU : nn₁.strands = Strands.setL u.strands { t with steps := t.steps + 1, pending := xs } := by
      rcases ReplaySteps.pending_strands hstep with ⟨_, _, notDrop, _⟩ | ⟨_, _, eq⟩
      · exact absurd rfl (notDrop a)
      · rw [eq, ReplaySteps.dropKeeps { t with steps := t.steps + 1, pending := xs } fT]
    have strandsW : nn₂.strands = Strands.setL w.strands { s with steps := s.steps + 1, pending := ys } := by
      rcases ReplaySteps.pending_strands hS with ⟨_, _, notDrop, _⟩ | ⟨_, _, eq⟩
      · exact absurd rfl (notDrop a)
      · rw [eq, ReplaySteps.dropKeeps { s with steps := s.steps + 1, pending := ys } fS]
    have lookT := ReplaySteps.found (n := commit nn₁ e₁) look
      (by show t.id = _; exact ReplaySteps.foundId look) strandsU
    have lookW := ReplaySteps.found (n := commit nn₂ e₂) lookS
      (by show s.id = _; exact ReplaySteps.foundId lookS) strandsW
    obtain ⟨storeU, objsU, walksU, addsU⟩ := dropFacts hstep
    obtain ⟨storeW, objsW, walksW, _⟩ := dropFacts hS
    have objU : ∀ k, (commit nn₁ e₁).obj? k = u.obj? k := fun k => by
      unfold Machine.obj?
      rw [show (commit nn₁ e₁).objects = u.objects from objsU]
    have objW : ∀ k, (commit nn₂ e₂).obj? k = w.obj? k := fun k => by
      unfold Machine.obj?
      rw [show (commit nn₂ e₂).objects = w.objects from objsW]
    have walkU : ∀ k, (commit nn₁ e₁).walk? k = u.walk? k := fun k => by
      unfold Machine.walk?
      rw [show (commit nn₁ e₁).walks = u.walks from walksU]
    have walkW : ∀ k, (commit nn₂ e₂).walk? k = w.walk? k := fun k => by
      unfold Machine.walk?
      rw [show (commit nn₂ e₂).walks = w.walks from walksW]
    have copiesKept : b.cells ≠ [] → a ≠ (z, 0) := by
      intro ne eq
      subst eq
      refine ne (keepsFirst given (ReplayControl.snoc pos.begun trivial step)
        (ReplayControl.remaining_next pos.remaining step given.input.complete) fun mem => ?_)
      have h' : (commit nn₁ e₁).store.acts = u.store.acts.filter (· != (z, 0)) := by
        have h := ReplaySteps.dropStepActs hstep
        exact h
      rw [h', ReplaySteps.memDrop] at mem
      exact mem.2 rfl
    have Fq := ReplaySides.soloFacts given.facts birth given.ready.live
      (ReplayControl.starterPath given (inside := fun _ => True) (.refl q))
    have entry : a ≠ (z, 0) → a ∉ q.store.acts ∧ ∀ n, q.store.root? (.binding a n) = none := by
      intro ne
      have notIn : a ∉ q.store.acts := fun mem => ne (pos.entry a pre mem)
      refine ⟨notIn, fun nm => ?_⟩
      cases hr : q.store.root? (.binding a nm) with
      | none => rfl
      | some _ => exact absurd (Fq.frame.bound a nm (by rw [hr]; rfl)) notIn
    have targets : ∀ cl ∈ b.cells, ∀ nm, (b.starter.reached cl.cell).root ≠ .binding a nm := by
      intro cl mem nm hr
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
      have rootEx := FrameStep.placeExists_root (given.input.copies i cl hi).1
      rw [hr] at rootEx
      have inQ : a ∈ q.store.acts := List.contains_iff_mem.mp rootEx
      exact copiesKept (List.ne_nil_of_mem mem) (pos.entry a pre inQ)
    obtain ⟨es, tr, kinds⟩ := addsU
    have storage : ReplayStorage b z v q current (commit nn₁ e₁) (commit nn₂ e₂) :=
      ReplayEdits.bothDrop pos.storage copiesKept entry targets storeU storeW objU objW walkU walkW tr
        (fun ev hev x' => kinds ev hev x')
        (releaseAt_kept (fun k => by rw [objU k]; exact progressSame _) tr)
    refine ⟨commit nn₂ e₂, stepW, storage, _, _, lookT, lookW, ?_⟩
    show ys.filter (Pending.replayed z (commit nn₂ e₂)) =
      (xs.filter (Pending.replayed z (commit nn₁ e₁))).map (Pending.onStack b z)
    rw [List.filter_congr (fun p _ => replayed_older (fun o _ => objW o) p),
      List.filter_congr (fun p _ => replayed_older (fun o _ => objU o) p)]
    exact tailEq rfl
  | endOfLife o r =>
    have pre : z <+: o.1 := List.isPrefixOf_iff_prefix.mp (show z.isPrefixOf o.1 = true from keep)
    cases r with
    | some r =>
      have calm := quietChild given path₀ t look₀' _ memX
      simp [ReplayOwed.calm] at calm
    | none =>
      have hS : pendingStep w { s with steps := s.steps + 1, pending := ys } (.endOfLife o none) =
          .next nn₂ e₂ := hstepS
      obtain ⟨ob, walk, hob, _, hwalk, strands₁, store₁, walks₁, others₁, objO₁, adds₁⟩ := lifeStep hstep
      obtain ⟨ob', walk', hob', _, hwalk', strandsS, storeS, walksS, othersS, objOS, _⟩ := lifeStep hS
      obtain ⟨objF, walkF⟩ := pos.storage.fresh o pre
      obtain rfl : ob = ob' := Option.some.inj (hob.symm.trans (objF.symm.trans hob'))
      obtain rfl : walk = walk' := Option.some.inj (hwalk.symm.trans (walkF.symm.trans hwalk'))
      obtain ⟨b0, hb0, zero⟩ : OtherStep.Zero u o := owesT _ memX
      obtain rfl : ob = b0 := Option.some.inj (hob.symm.trans hb0)
      have objO : (commit nn₁ e₁).obj? o = some { ob with live := false } := objO₁
      have objOW : (commit nn₂ e₂).obj? o = some { ob with live := false } := objOS
      have objK : ∀ k, k ≠ o → (commit nn₁ e₁).obj? k = u.obj? k := others₁
      have objKW : ∀ k, k ≠ o → (commit nn₂ e₂).obj? k = w.obj? k := othersS
      have life : OtherStep.Life u (commit nn₁ e₁) := lifeEnd hob zero objK objO
      have liveOf : ∀ (x x' : Machine P), (∀ k, k ≠ o → x'.obj? k = x.obj? k) →
          x'.obj? o = some { ob with live := false } →
          ∀ k, (x'.obj? k).all Obj.live = true → (x.obj? k).all Obj.live = true := by
        intro x x' others dead k h
        by_cases hk : k = o
        · rw [hk, dead] at h
          simp at h
        · rw [← others k hk]
          exact h
      obtain ⟨es, tr, kinds⟩ := adds₁
      have storage : ReplayStorage b z v q current (commit nn₁ e₁) (commit nn₂ e₂) :=
        ReplayEdits.bothLife pos.storage pre store₁ storeS objK objKW (objOW.trans objO.symm)
          (liveOf _ _ objK objO) (liveOf _ _ objKW objOW)
          (fun k => by unfold Machine.walk?; rw [show (commit nn₁ e₁).walks = u.walks from walks₁])
          (fun k => by unfold Machine.walk?; rw [show (commit nn₂ e₂).walks = w.walks from walksS])
          tr (fun ev hev x' => kinds ev hev x') (releaseAt_kept life tr)
      have lookT := ReplaySteps.found (n := commit nn₁ e₁) look
        (by show t.id = _; exact ReplaySteps.foundId look) strands₁
      have lookW := ReplaySteps.found (n := commit nn₂ e₂) lookS
        (by show s.id = _; exact ReplaySteps.foundId lookS) strandsS
      refine ⟨commit nn₂ e₂, stepW, storage, _, _, lookT, lookW, ?_⟩
      have headU : Pending.replayed z (commit nn₁ e₁) (.release ⟨ob.kind.root o, []⟩ walk) = true := by
        show (((commit nn₁ e₁).cleanupObject? ⟨ob.kind.root o, []⟩).map fun o => z.isPrefixOf o.1).getD true
          = true
        rw [cleanup_clean (m := commit nn₁ e₁) (ob := { ob with live := false }) objO rfl zero]
        exact keep
      have headW : Pending.replayed z (commit nn₂ e₂) (.release ⟨ob.kind.root o, []⟩ walk) = true := by
        show (((commit nn₂ e₂).cleanupObject? ⟨ob.kind.root o, []⟩).map fun o => z.isPrefixOf o.1).getD true
          = true
        rw [cleanup_clean (m := commit nn₂ e₂) (ob := { ob with live := false }) objOW rfl zero]
        exact keep
      have head : Pending.onStack b z (.release ⟨ob.kind.root o, []⟩ walk) =
          .release ⟨ob.kind.root o, []⟩ walk := by
        show Pending.release (b.onStack z ⟨ob.kind.root o, []⟩) walk = _
        rw [onStack_plain b z fun i => FrameStep.root_not_binding ob.kind o _ _]
      have older : ∀ (x x' : Machine P), (∀ k, k ≠ o → x'.obj? k = x.obj? k) →
          ∀ k, ¬ z <+: k.1 → x'.obj? k = x.obj? k :=
        fun x x' others k hk => others k fun e => hk (e ▸ pre)
      show (Pending.release ⟨ob.kind.root o, []⟩ walk :: ys).filter (Pending.replayed z (commit nn₂ e₂)) =
        ((Pending.release ⟨ob.kind.root o, []⟩ walk :: xs).filter
          (Pending.replayed z (commit nn₁ e₁))).map (Pending.onStack b z)
      rw [ReplayPlaces.filterKeep headW, ReplayPlaces.filterKeep headU, List.map_cons, head,
        List.filter_congr (fun p _ => replayed_older (older _ _ objKW) p),
        List.filter_congr (fun p _ => replayed_older (older _ _ objK) p), tailEq keep]
  | release p walk =>
    exact release held C P Q c env J V den T m y k st b ids n start after z varied v q current rest given
      u w _ t p walk xs path pos look active hp step keep s ys lookS owes

end

theorem memberReplayCleanup_of (release : MemberReplayRelease) : MemberReplayCleanup := by
  intro held C P Q _ c env J V den T m y k st b ids n start after z varied v q current rest given
    u w t path pos look active
  exact ⟨leading held given path pos look active, fun x xs u' hp step =>
    ⟨alone held given path pos look active hp step,
      fun keep s ys lookS owes => matched held release given path pos look active hp step keep lookS owes⟩⟩

end ReplayCleanup
end Kernel
