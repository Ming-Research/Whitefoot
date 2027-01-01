module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.MemberBirths
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.MemberLineage
public import Whitefoot.OwnProofs.Strands
public import Whitefoot.ConcurrencyProof.ReplaySteps

/-! # One step of the child as a segment of the starter's (#1168)

The shared statement is `MemberReplayControl` in `ConcurrencyLemmas.lean`,
which `ReplayAdvance.lean` proves from these facts. A strand run alone with all orders open is not stopped by an order, by
exhaustion or by the host's termination, so each of its steps is the strand
step itself. The starter runs alone from its own launch, so the member
obligations give each of its rows there.
-/

@[expose] public section


namespace Kernel
namespace ReplayControl

variable {C P Q : Type}

/-! ## Steps alone with all orders open -/

theorem soloTurn (env : Env) (m : Machine P) (s : StrandId) (eff : List Effect) :
    stepInTurn env.solo m s eff = true := by
  apply List.all_eq_true.mpr
  intro i hi
  rw [List.getElem?_eq_getElem (List.mem_range.mp hi)]
  cases eff[i]'(List.mem_range.mp hi) <;>
    simp [inTurn, Env.solo, Env.unordered, namesNext, terminatesBy] <;> split <;> rfl

theorem soloRoom (env : Env) (m : Machine P) : m.exhausted env.solo = false := by
  simp [Machine.exhausted, Env.solo, Env.unordered, Exhaust.never]

/-- A step alone is the strand's step, committed. -/
theorem soloStepBy [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId}
    (h : stepBy c env.solo m s = some n) :
    ∃ n' e, stepStrand c env.solo m s = .next n' e ∧ n = commit n' e := by
  obtain ⟨n', e, hs⟩ := stepBy_next h
  refine ⟨n', e, hs, ?_⟩
  simp only [stepBy, hs, soloTurn, ↓reduceIte, Option.some.injEq] at h
  exact h.symm

/-- A strand that takes a step has not completed. -/
theorem active_of_step [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId}
    {t : Strand P} (h : stepBy c env m s = some n) (found : m.strand? s = some t) :
    t.completed = false := by
  obtain ⟨n', e, hs⟩ := stepBy_next h
  obtain ⟨_, ⟨t', found', active⟩, _⟩ := stepStrand_next_shape hs
  obtain rfl : t = t' := Option.some.inj (found.symm.trans found')
  exact active

/-- The rest of a run to a machine at which the strand has completed
begins with the strand's next step. -/
theorem remaining_next [Code C P] {c : C} {env : Env} {s : StrandId} {u u' v : Machine P}
    (path : StepsAlone c env s (fun _ => True) u v) (step : stepBy c env u s = some u')
    (complete : ∃ x, v.strand? s = some x ∧ x.completed = true) :
    StepsAlone c env s (fun _ => True) u' v := by
  cases path with
  | refl =>
    obtain ⟨x, found, done⟩ := complete
    have active := active_of_step step found
    rw [done] at active
    cases active
  | step _ m' _ _ first rest =>
    obtain rfl : m' = u' := Option.some.inj (first.symm.trans step)
    exact rest

theorem snoc [Code C P] {c : C} {env : Env} {s : StrandId} {inside : Machine P → Prop}
    {a m n : Machine P} (path : StepsAlone c env s inside a m) (here : inside m)
    (step : stepBy c env m s = some n) : StepsAlone c env s inside a n :=
  path.trans (.step _ _ _ here step (.refl _))

theorem weaken [Code C P] {c : C} {env : Env} {s : StrandId} {inside : Machine P → Prop}
    {a m : Machine P} (path : StepsAlone c env s inside a m) :
    StepsAlone c env s (fun _ => True) a m := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ _ move _ ih => exact .step _ _ _ trivial move ih

theorem reachesAppend [Code C P] {c : C} {env : Env} {a m n : Machine P}
    (first : Reaches c env a m) (second : Reaches c env m n) : Reaches c env a n := by
  induction first with
  | refl => exact second
  | step _ _ _ src move _ ih => exact .step _ _ _ src move (ih second)

/-! ## The two records along their runs -/

theorem strand?_congr {m n : Machine P} (h : n.strands = m.strands) (s : StrandId) :
    n.strand? s = m.strand? s := by
  unfold Machine.strand?
  rw [h]

/-- The record a start's step sets is found by its identity. -/
theorem foundAppend {m n : Machine P} {s : StrandId} {old new S : Strand P}
    (look : m.strand? s = some old) (id : new.id = s)
    (h : n.strands = Strands.setL (m.strands ++ [S]) new) : n.strand? s = some new := by
  have hold : old.id = s := ReplaySteps.foundId look
  show Strands.strandAt n.strands s = some new
  rw [h]
  exact Strands.strandAt_setL_self (Strands.strandAt_append_some look) (hold.trans id.symm)

/-- The starter's record along its run from `q`: it runs rows, and the
object its statement holds and its access are those of `current`. -/
def Keeps (y : StrandId) (current : Strand P) (x : Machine P) : Prop :=
  ∃ s, x.strand? y = some s ∧ s.mode = .run ∧ s.holding = current.holding ∧
    s.readOnly = current.readOnly

/-- A solo run simulating a taken member remains a member even when
it pushes nested in-order frames. -/
def MemberKeeps (y : StrandId) (current : Strand P) (x : Machine P) : Prop :=
  ∃ s, x.strand? y = some s ∧ s.mode = .run ∧ s.holding = current.holding ∧
    s.readOnly = current.readOnly ∧ s.member = true ∧ s.attempt = none

/-- A step of the starter whose rows do not wait keeps its mode and its
statement. -/
theorem keepsStep [Code C P] {c : C} {env : Env} {x x' : Machine P} {y : StrandId}
    {current : Strand P} (keeps : MemberKeeps y current x) (rows : SoloRow c env x y)
    (step : stepBy c env.solo x y = some x') : MemberKeeps y current x' := by
  obtain ⟨s, look, mode, holding, readOnly, member, clear⟩ := keeps
  obtain ⟨n', e, raw, rfl⟩ := soloStepBy step
  obtain ⟨hend, ⟨s', look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : s = s' := Option.some.inj (look.symm.trans look')
  have done : ∀ X : Strand P, n'.strands = Strands.setL x.strands X → X.id = s.id →
      X.mode = s.mode → X.holding = s.holding → X.readOnly = s.readOnly → X.member = true → X.attempt = s.attempt →
      MemberKeeps y current (commit n' e) :=
    fun X eq id md hd ro marked same => ⟨X, ReplaySteps.found look (id.trans (ReplaySteps.foundId look)) eq,
      md.trans mode, hd.trans holding, ro.trans readOnly, marked, same.trans clear⟩
  cases hp : s.pending with
  | cons p ps =>
    rw [stepStrand_pending hend look active room hp] at raw
    rcases ReplaySteps.pending_strands raw with ⟨_, _, _, eq⟩ | ⟨_, _, eq⟩
    · exact done _ eq rfl rfl rfl rfl member rfl
    · exact done _ eq rfl rfl rfl rfl member rfl
  | nil =>
    rw [stepStrand_row hend look active room hp mode] at raw
    unfold rowStep at raw
    split at raw
    · cases raw
    · rename_i f fs frames
      split at raw
      · cases raw
      · rename_i store evs ctl row
        obtain ⟨now, _, _, notEnd⟩ := rows s f fs store evs ctl look mode hp frames row
        let running := windowStrand { s with steps := s.steps + 1 } fs ctl
          (windowBoundary c x.store store s f fs ctl)
        rcases ReplaySteps.controlKeeps (env := env.solo) (st := running) member now notEnd (fun _ _ => rfl) raw with
          same | ⟨X, eq, id, md, hd, ro, marked, saved⟩
        · rw [Machine.noteClaims_strands, Machine.emit_strands] at same
          exact ⟨s, (strand?_congr same y).trans look, mode, holding, readOnly, member, clear⟩
        · rw [Machine.noteClaims_strands, Machine.emit_strands] at eq
          exact done X eq id md hd ro marked saved

/-- The child's record on its run from its launch: a member with a frame
until it completes, each frame an activation of its own origin in the
child's subtree, owing drops only of activations of that subtree. -/
structure ChildRecord (z : StrandId) (t : Strand P) : Prop where
  member : t.member = true
  frames : t.completed = false → t.frames ≠ []
  origins : ∀ g ∈ t.frames, z <+: g.origin ∧ g.act.1 = g.origin
  drops : ∀ a, Pending.drop a ∈ t.pending → z <+: a.1

namespace ChildRecord
variable {z : StrandId} {t X : Strand P}

theorem keep (ok : ChildRecord z t) (member : X.member = t.member)
    (completed : X.completed = t.completed) (frames : X.frames = t.frames)
    (pending : X.pending = t.pending) : ChildRecord z X where
  member := member.trans ok.member
  frames := fun d => by
    rw [frames]
    exact ok.frames (completed.symm.trans d)
  origins := fun g hg => ok.origins g (by rw [← frames]; exact hg)
  drops := fun a ha => ok.drops a (by rw [← pending]; exact ha)

theorem goto (ok : ChildRecord z t) (member : X.member = t.member)
    (completed : X.completed = t.completed) (frames : X.frames = t.frames)
    (pending : X.pending = t.pending) (next : P) : ChildRecord z (X.goto next) := by
  unfold Strand.goto
  split
  · rename_i g rest eq
    rw [frames] at eq
    refine ⟨member.trans ok.member, fun _ => List.cons_ne_nil _ _, ?_,
      fun a ha => ok.drops a (by rw [← pending]; exact ha)⟩
    intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact ok.origins g (by rw [eq]; exact List.mem_cons_self)
    · exact ok.origins g' (by rw [eq]; exact List.mem_cons_of_mem _ hg')
  · exact ok.keep member completed frames pending

end ChildRecord

/-- A control keeps a member's record one of the child's run, in an
execution that runs every overlap site in order. -/
theorem controlRecord {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P}
    {fs : List (Frame P)} {ctl : Control P} {accs : List Access} {eff e : List Effect} {z : StrandId}
    (order : ∀ o i, env.overlap o i = false) (ok : ChildRecord z st) (stack : st.frames = f :: fs)
    (h : applyControl env m1 st f fs ctl accs eff = .next m₂ e) :
    m₂.strands = m1.strands ∨
      (∃ X, m₂.strands = Strands.setL m1.strands X ∧ X.id = st.id ∧ ChildRecord z X) ∨
      ∃ S X, m₂.strands = Strands.setL (m1.strands ++ [S]) X ∧ X.id = st.id ∧ ChildRecord z X := by
  have top := ok.origins f (by rw [stack]; exact List.mem_cons_self)
  have below : ∀ g ∈ fs, z <+: g.origin ∧ g.act.1 = g.origin :=
    fun g hg => ok.origins g (by rw [stack]; exact List.mem_cons_of_mem _ hg)
  have push : ∀ (g : Frame P) (gs : List (Frame P)), z <+: g.origin → g.act.1 = g.origin →
      (∀ x ∈ gs, z <+: x.origin ∧ x.act.1 = x.origin) →
      ∀ x ∈ g :: gs, z <+: x.origin ∧ x.act.1 = x.origin := by
    intro g gs o a rest x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨o, a⟩
    · exact rest x hx
  have heads : ∀ g : Frame P, g.origin = f.origin → g.act = f.act →
      ∀ x ∈ g :: fs, z <+: x.origin ∧ x.act.1 = x.origin :=
    fun g o a => push g fs (by rw [o]; exact top.1) (by rw [o, a]; exact top.2) below
  have ownAct : z <+: f.act.1 := by rw [top.2]; exact top.1
  have line : ∀ X : Strand P, m₂.strands = Strands.setL m1.strands X → X.id = st.id →
      ChildRecord z X → m₂.strands = m1.strands ∨
        (∃ X, m₂.strands = Strands.setL m1.strands X ∧ X.id = st.id ∧ ChildRecord z X) ∨
        ∃ S X, m₂.strands = Strands.setL (m1.strands ++ [S]) X ∧ X.id = st.id ∧ ChildRecord z X :=
    fun X eq id rec => Or.inr (Or.inl ⟨X, eq, id, rec⟩)
  cases ctl
  case goto n =>
    exact line _ (Strands.goto_strands h) rfl
      ⟨ok.member, fun _ => List.cons_ne_nil _ _, heads _ rfl rfl, ok.drops⟩
  case call entry args dests resume =>
    exact line _ (Strands.call_strands h) rfl
      ⟨ok.member, fun _ => List.cons_ne_nil _ _, push _ _ top.1 rfl (heads _ rfl rfl), ok.drops⟩
  case ret results =>
    rcases ReplaySteps.ret_member ok.member h with same | ⟨_, res, eq⟩ | ⟨g, rest, eqc, eq⟩
    · exact .inl same
    · exact line _ eq rfl ⟨ok.member, fun d => (by cases d), fun _ hg => (by cases hg), ok.drops⟩
    · subst eqc
      exact line _ eq rfl ⟨ok.member, fun _ => List.cons_ne_nil _ _, below, ok.drops⟩
  case tail entry args rel =>
    refine line _ (Strands.tail_strands h) rfl
      ⟨ok.member, fun _ => List.cons_ne_nil _ _, push _ _ top.1 rfl below, ?_⟩
    intro a mem
    rcases List.mem_append.mp mem with mem | last
    · rcases List.mem_append.mp mem with old | rel'
      · exact ok.drops a old
      · obtain ⟨_, _, eq⟩ := List.mem_map.mp rel'
        cases eq
    · rw [List.mem_singleton] at last
      cases last
      exact ownAct
  case start entry args dest next walk =>
    obtain ⟨S, eq, _⟩ := Strands.start_strands h
    exact .inr (.inr ⟨S, _, eq, rfl,
      ⟨ok.member, fun _ => List.cons_ne_nil _ _, heads _ rfl rfl, ok.drops⟩⟩)
  case join next =>
    exact line _ (Strands.join_strands h) rfl
      ⟨ok.member, fun _ => List.cons_ne_nil _ _, heads _ rfl rfl, ok.drops⟩
  case joinOne dest next =>
    obtain ⟨_, _, _, _, _, eq⟩ := Strands.joinOne_strands h
    exact line _ eq rfl ⟨ok.member, fun _ => List.cons_ne_nil _ _, heads _ rfl rfl, ok.drops⟩
  case overlap members cells next =>
    refine line _ (ReplaySteps.inOrder_strands (order _ _) h) rfl
      ⟨ok.member, fun _ eq => (by simp at eq), ?_, ok.drops⟩
    intro x hx
    rcases List.mem_append.mp hx with new | old
    · obtain ⟨j, origin, act⟩ := ReplaySteps.inOrder_frames _ _ _ _ _ x new
      rw [origin, act]
      exact ⟨top.1.trans (List.prefix_append _ _), rfl⟩
    · exact heads { f with point := next } rfl rfl x old
  case create kind walk value dest next =>
    exact line _ (Strands.ctlCreate_strands h) rfl
      ⟨ok.member, fun _ => List.cons_ne_nil _ _, heads _ rfl rfl, ok.drops⟩
  case share o dest next =>
    exact line _ (Strands.ctlShare_strands h) rfl
      ⟨ok.member, fun _ => List.cons_ne_nil _ _, heads _ rfl rfl, ok.drops⟩
  case close handle dest next =>
    obtain ⟨_, pend, closed, eq⟩ := ReplaySteps.close_strands h
    refine line _ eq rfl ⟨ok.member, fun _ => List.cons_ne_nil _ _, heads _ rfl rfl, ?_⟩
    intro a mem
    rcases List.mem_append.mp mem with new | old
    · exact absurd new (ReplaySteps.close_noDrop closed a)
    · exact ok.drops a old
  case scopeExit ends rel next =>
    refine line _ (ReplaySteps.scopeExit_exact h) rfl
      ⟨ok.member, fun _ => List.cons_ne_nil _ _, heads _ rfl rfl, ?_⟩
    intro a mem
    rcases List.mem_append.mp mem with old | rel'
    · exact ok.drops a old
    · obtain ⟨_, _, eq⟩ := List.mem_map.mp rel'
      cases eq
  case atomicBegin target header next =>
    obtain ⟨_, eq⟩ := Strands.ctlAtomicBegin_strands h
    exact line _ eq rfl (ok.keep rfl rfl rfl rfl)
  case atomicEnd next =>
    obtain ⟨_, pend, done, eq⟩ := ReplaySteps.atomicEnd_pend h
    refine line _ eq rfl ⟨ok.member, fun _ => List.cons_ne_nil _ _, heads _ rfl rfl, ?_⟩
    intro a mem
    rcases List.mem_append.mp mem with new | old
    · exact absurd new (ReplaySteps.complete_noDrop _ done a)
    · exact ok.drops a old
  case host fn args waits dest writes next =>
    cases waits
    · exact line _ (ReplaySteps.hostNow_strands rfl h) rfl
        ⟨ok.member, fun _ => List.cons_ne_nil _ _, heads _ rfl rfl, ok.drops⟩
    · have member := ok.member
      simp only [applyControl] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | contradiction
  case input dest next =>
    exact line _ (ReplaySteps.input_strands h) rfl
      ⟨ok.member, fun _ => List.cons_ne_nil _ _, heads _ rfl rfl, ok.drops⟩
  case endExecution fn args status dest =>
    have member := ok.member
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | contradiction

/-- A step of the child alone keeps its record one of the child's run. -/
theorem childStep [Code C P] {c : C} {env : Env} {x x' : Machine P} {z : StrandId} {t : Strand P}
    (look : x.strand? z = some t) (ok : ChildRecord z t) (step : stepBy c env.solo x z = some x') :
    ∃ t', x'.strand? z = some t' ∧ ChildRecord z t' := by
  obtain ⟨n', e, raw, rfl⟩ := soloStepBy step
  obtain ⟨hend, ⟨t₀, look₀, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : t = t₀ := Option.some.inj (look.symm.trans look₀)
  have tid : t.id = z := ReplaySteps.foundId look
  have set : ∀ X : Strand P, n'.strands = Strands.setL x.strands X → X.id = t.id →
      ChildRecord z X → ∃ t', (commit n' e).strand? z = some t' ∧ ChildRecord z t' :=
    fun X eq id rec => ⟨X, ReplaySteps.found look (id.trans tid) eq, rec⟩
  cases hp : t.pending with
  | cons p ps =>
    rw [stepStrand_pending hend look active room hp] at raw
    rcases ReplaySteps.pending_strands raw with ⟨pend, nodrop, _, eq⟩ | ⟨act, _, eq⟩
    · refine set _ eq rfl ⟨ok.member, ok.frames, ok.origins, fun a mem => ?_⟩
      rcases List.mem_append.mp mem with l | r
      · exact absurd l (nodrop a)
      · exact ok.drops a (by rw [hp]; exact List.mem_cons_of_mem _ r)
    · refine set _ eq rfl ⟨ok.member, fun d => ?_, ok.origins,
        fun a mem => ok.drops a (by rw [hp]; exact List.mem_cons_of_mem _ mem)⟩
      have d' : t.completed = false := by
        simp only [Bool.or_eq_false_iff] at d
        exact d.1
      exact ok.frames d'
  | nil =>
    cases hm : t.mode with
    | run =>
      rw [stepStrand_row hend look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      · rename_i f fs frames
        have stack : t.frames = f :: fs := frames
        split at raw
        · cases raw
        · rename_i store evs ctl row
          let running := windowStrand { t with steps := t.steps + 1 } fs ctl
            (windowBoundary c x.store store t f fs ctl)
          rcases controlRecord (env := env.solo) (st := running)
            (fun _ _ => rfl) (ok.keep rfl rfl rfl rfl) stack raw with
            same | ⟨X, eq, id, rec⟩ | ⟨S, X, eq, id, rec⟩
          · rw [Machine.noteClaims_strands, Machine.emit_strands] at same
            exact ⟨t, (strand?_congr same z).trans look, ok⟩
          · rw [Machine.noteClaims_strands, Machine.emit_strands] at eq
            exact set X eq id rec
          · rw [Machine.noteClaims_strands, Machine.emit_strands] at eq
            exact ⟨X, foundAppend look (id.trans tid) eq, rec⟩
    | joining ids cells next =>
      have eq := ReplaySteps.joining_strands hend look active room hp hm raw
      exact set _ eq (StepWalk.goto_id _ _) (by refine ChildRecord.goto ok ?_ ?_ ?_ ?_ next <;> rfl)
    | host k d ws next produced =>
      have eq := ReplaySteps.resume_strands hend look active room hp hm raw
      exact set _ eq (StepWalk.goto_id _ _) (by refine ChildRecord.goto ok ?_ ?_ ?_ ?_ next <;> rfl)
    | atomic o hd seen next =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      simp only [atomicStep] at raw
      have set' : ∀ (M : Machine P) (X : Strand P) (e' : List Effect), M.strands = x.strands →
          X.id = t.id → ChildRecord z X →
          ∃ t', (commit (M.setStrand X) e').strand? z = some t' ∧ ChildRecord z t' :=
        fun M X e' same id rec => ⟨X, ReplaySteps.found look (id.trans tid)
          (by show (M.setStrand X).strands = _; rw [Strands.setStrand_strands, same]), rec⟩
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
               | (refine ChildRecord.keep ok ?_ ?_ ?_ ?_ <;>
                   first | rfl | exact active.symm | exact hp.symm)
               | (refine ChildRecord.goto ok ?_ ?_ ?_ ?_ next <;>
                   first | rfl | exact active.symm | exact hp.symm))

/-- The child keeps its record along its run. -/
theorem childAlong [Code C P] {c : C} {env : Env} {z : StrandId} :
    ∀ {x w : Machine P}, StepsAlone c env.solo z (fun _ => True) x w →
      ∀ t, x.strand? z = some t → ChildRecord z t →
        ∃ t', w.strand? z = some t' ∧ ChildRecord z t' := by
  intro x w path
  induction path with
  | refl => exact fun t look ok => ⟨t, look, ok⟩
  | step _ _ _ _ move _ ih =>
    intro t look ok
    obtain ⟨t', look', ok'⟩ := childStep look ok move
    exact ih t' look' ok'

/-! ## The starter's own run -/

section
variable [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : CellDomain} {m : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
  {b : MemberSite P} {ids : List StrandId} {n start after : Machine P} {z : StrandId}
  {varied : Store} {v q : Machine P} {current : Strand P} {rest : List (Frame P)}

/-- The starter's launch, as a launch before `m`, and its proved
obligations. -/
theorem starterBirth
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    MemberStart c env m y k start ∧ J.obligations ((V k.origin k.site).member k.index) = .proved := by
  obtain ⟨before, s, reached, step, suffix, absent, mem, taken⟩ := given.paused.birth
  obtain ⟨_, _, _, _, _, _, _, launchStep, later⟩ := given.ready.wait.launch
  have birth : MemberStart c env m y k start :=
    ⟨before, s, reached, step,
      reachesAppend suffix (.step _ _ _ (.strand b.starter.id) launchStep later),
      absent, mem, taken⟩
  refine ⟨birth, ?_⟩
  obtain ⟨_, occurs, _, origin, site, _, index, _⟩ :=
    Lineage.launchAtBirth given.facts given.ready.live birth
  have free := MemberSite.unbarred occurs given.facts.faithful.sites given.facts.permitted index
  simp [Member.barred] at free
  rw [site, origin]
  exact free.2

/-- The starter's run alone from its launch to a machine of its path from
`q`. -/
theorem starterPath
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {w : Machine P} {inside : Machine P → Prop} (path : StepsAlone c env.solo b.starter.id inside q w) :
    StepsAlone c env.solo y (fun _ => True) start w := by
  have id : b.starter.id = y := given.paused.id
  rw [id] at path
  have first : StepsAlone c env.solo y (fun _ => True) n after := .step _ _ _ trivial given.first (.refl _)
  have earlier := given.input.earlier
  rw [id] at earlier
  exact (given.paused.alone.trans first).trans ((weaken earlier).trans (weaken path))

/-- At each machine of the starter's run from `q`, its rows are defined and
non-waiting. -/
theorem starterRows
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {w : Machine P} {inside : Machine P → Prop} (path : StepsAlone c env.solo b.starter.id inside q w) :
    (∀ why, stepStrand c env.solo w y ≠ .stop (.stuck why)) ∧ SoloRow c env w y ∧ CopyNamesApart c w y := by
  obtain ⟨birth, proved⟩ := starterBirth given
  have sound := given.facts.obligations y k start birth proved w (starterPath given path)
  exact ⟨sound.1, sound.2.1, sound.2.2.1⟩

/-- The obligations at the starter's actual birth cover every row
of its isolated path, including nested in-order launches. -/
theorem starterKeeps
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w : Machine P} {t : Strand P} (path : StepsAlone c env.solo y (fun _ => True) u w)
    (pre : StepsAlone c env.solo y (fun _ => True) start u) (kept : MemberKeeps y t u) :
    MemberKeeps y t w := by
  obtain ⟨birth, proved⟩ := starterBirth given
  induction path with
  | refl => exact kept
  | step a _ _ here move _ ih =>
    have rows := (given.facts.obligations y k start birth proved a pre).2.1
    exact ih (snoc pre here move) (keepsStep kept rows move)

theorem memberKeepsAt
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {inside : Machine P → Prop} {w : Machine P}
    (path : StepsAlone c env.solo b.starter.id inside q w) : MemberKeeps b.starter.id current w := by
  have earlier := given.input.earlier
  have running := given.input.running.1
  rw [given.paused.id] at earlier running path ⊢
  have first : StepsAlone c env.solo y (fun _ => True) n after := .step _ _ _ trivial given.first (.refl _)
  have pre := first.trans (weaken earlier)
  obtain ⟨before, src, reached, step, _, absent, present, taken⟩ := (starterBirth given).1
  have move : stepAt c env before (.strand src) = some start := step
  obtain ⟨t, look, id, _, _, mode, marked, _⟩ := Birth.bornInitial reached move present absent taken
  have clear : t.attempt = none := by
    cases active : t.attempt with
    | none => rfl
    | some g =>
      have nd := strandIds_nodup reached
      have prior := (OwnStep.keptWalk c env src).step
        (.initial _ (FrameStep.inv_reaches reached (FrameStep.inv_start c)) nd) step
      obtain ⟨x, mem, eq, _⟩ := prior.attempts t (List.mem_of_find?_eq_some look) g active
      have old : before.strand? y = some x := by
        rw [← id, eq]
        exact OwnStep.find?_of_nodup nd mem
      rw [Birth.bornAbsent reached move present absent taken] at old
      cases old
  have initial : MemberKeeps y t start := ⟨t, look, mode, rfl, rfl, marked, clear⟩
  obtain ⟨s, hs, _, _, _, flag, plain⟩ :=
    starterKeeps given (given.paused.alone.trans pre) (.refl _) initial
  have same : s = current := Option.some.inj (hs.symm.trans running)
  rw [same] at flag plain
  have atQ : MemberKeeps y current q := ⟨current, running, given.input.running.2.1, rfl, rfl, flag, plain⟩
  exact starterKeeps given (weaken path) (given.paused.alone.trans pre) atQ

theorem keepsAt
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {inside : Machine P → Prop} {w : Machine P}
    (path : StepsAlone c env.solo b.starter.id inside q w) : Keeps b.starter.id current w := by
  obtain ⟨d, hd, run, hold, ro, _⟩ := memberKeepsAt given path
  exact ⟨d, hd, run, hold, ro⟩

/-- The child's record at its launch. -/
theorem childStart
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    ∃ t, b.start.strand? z = some t ∧ ChildRecord z t := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp given.input.child
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  rw [given.launch.size] at lt
  obtain ⟨entry, args, ha⟩ : ∃ entry args, b.entries[j]? = some (entry, args) :=
    ⟨b.entries[j].1, b.entries[j].2, List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, indexed⟩ := given.launch.stack
  obtain ⟨_, _, _, _, _, _, _, _, ⟨child, look, _, frames, _, member, pending, _⟩, _⟩ :=
    indexed j z entry args hj ha
  refine ⟨child, look, ⟨member, fun _ => (by rw [frames]; exact List.cons_ne_nil _ _), ?_, ?_⟩⟩
  · intro g hg
    rw [frames] at hg
    rw [List.mem_singleton.mp hg]
    exact ⟨List.prefix_refl _, rfl⟩
  · intro a ha
    rw [pending] at ha
    cases ha

/-- The child's record at each machine of its run from the launch. -/
theorem childAt
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u : Machine P} (begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u) :
    ∃ t, u.strand? z = some t ∧ ChildRecord z t := by
  obtain ⟨t, look, ok⟩ := childStart given
  exact childAlong begun t look ok

end

end ReplayControl
end Kernel
