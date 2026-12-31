import Whitefoot.MachineKeyProof
import Whitefoot.CallProof.LocalHistory
import Fixtures.StatementCover
import Whitefoot.SafetyProof.Contexts

/-! # What a write by the later child requires of the enclosing iteration

The enclosing iteration's own run, which `SiteValue` once took alone
(`Fixtures/PreviousVisit.lean`), does not reach the write where the earlier
child never returns. -/

namespace StatementCover.NestedStall

open Kernel

variable {c : Started SiteCode} {env : Env} {y z : StrandId} {k : MemberKey}
  {m post last : Machine SourcePt} {tab : ExecutingStatements}

/-- Finite certificates can have cycles. Check every eligible birth and every
successful successor, including the edge from the last state back into the set. -/
def ClosedBeforePut (c : Started SiteCode) (env : Env) (last : Machine SourcePt) (k : MemberKey) : Prop :=
  ∀ b g, Launched c env last k.origin k.site b g →
    ∃ states : StrandId → Machine SourcePt → Prop,
      (∀ w start, MemberStarts c env b g k.index w start → states w start.forget) ∧
      (∀ w u, states w u → ∀ v, (stepBy c env.solo u w).map Machine.forget = some v → states w v) ∧
      ∀ w u, states w u → PreviousVisit.standsAt w "main" later u = false

/-- Check the two machines themselves. No equality of release functions
across unrelated rows or reachability in a different environment is needed. -/
theorem plain_fixed (hdr : SourcePt → ActId → Atomic) (walk : Owned → List ObjId)
    (plain : plainCycle m = true) : m.fixUp hdr walk = m := by
  obtain ⟨empty, all⟩ := Bool.and_eq_true_iff.mp plain
  have walks : m.walks = [] := List.isEmpty_iff.mp empty
  have strands : m.strands.map (MachineKey.strand hdr walk) = m.strands := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x mem
    have test := List.all_eq_true.mp all x mem
    obtain ⟨both, mode⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨queue, result⟩ := Bool.and_eq_true_iff.mp both
    have pending : x.pending = [] := List.isEmpty_iff.mp queue
    have none_ : x.resultRelease = none := Option.isNone_iff_eq_none.mp result
    have kept : MachineKey.mode hdr x.frames x.mode = x.mode := by
      cases h : x.mode <;> rw [h] at mode
      case atomic => cases mode
      all_goals cases x.frames <;> rfl
    have hp : x.pending.map (MachineKey.pending walk) = x.pending := by rw [pending]; rfl
    have hr : x.resultRelease.map (fun _ => walk) = x.resultRelease := by rw [none_]; rfl
    simp only [MachineKey.strand, kept, hp, hr, id]
  have hw : (m.walks.map fun e => (e.1, walk)) = m.walks := by rw [walks]; rfl
  simp only [Machine.fixUp, strands, hw]

/-- A key ignores the implementation of an object walk. Even matching
object ids never suffice for this cycle check when walks are present. -/
example (id : ObjId) (walk : Owned → List ObjId) :
    plainCycle { m with walks := [(id, walk)] } = false := rfl

example (x : Strand SourcePt) (walk : Owned → List ObjId) :
    plainCycle { m with strands := [{ x with resultRelease := some walk }] } = false := by
  simp [plainCycle]

#print axioms plain_fixed

theorem probe_closed {fuel : Nat} (looped : soloProbe c env y fuel m = some false) :
    ∃ states : List (Machine SourcePt), m.forget ∈ states ∧
      (∀ u ∈ states, ∀ v, (stepBy c env.solo u y).map Machine.forget = some v → v ∈ states) ∧
      ∀ u ∈ states, PreviousVisit.standsAt y "main" later u = false := by
  induction fuel generalizing m with
  | zero => cases looped
  | succ fuel ih =>
    cases here : PreviousVisit.standsAt y "main" later m with
    | true => simp [soloProbe, here] at looped
    | false =>
      have miss := (samePoint m y "main" later).trans here
      cases edge : stepBy c env.solo m y with
      | none => simp [soloProbe, here, edge] at looped
      | some u =>
        have unique : ∀ v, (stepBy c env.solo m.forget y).map Machine.forget = some v →
            v = u.forget := by
          intro v eq
          rw [stepBy_forget c env.solo m y (fun _ _ => rfl), edge] at eq
          exact (Option.some.inj eq).symm
        cases repeat_ : spinRepeat y m u with
        | true =>
          obtain ⟨checked, key⟩ := Bool.and_eq_true_iff.mp repeat_
          obtain ⟨first, right⟩ := Bool.and_eq_true_iff.mp checked
          have left := (Bool.and_eq_true_iff.mp first).2
          have eq := fixUp_of_sameKeyB c.code.headerAt Owned.handles key
          rw [plain_fixed _ _ left, plain_fixed _ _ right] at eq
          refine ⟨[m.forget], List.mem_singleton.mpr rfl, ?_, ?_⟩
          · intro w mem v step
            rw [List.mem_singleton.mp mem] at step
            exact List.mem_singleton.mpr ((unique v step).trans eq.symm)
          · intro w mem
            rw [List.mem_singleton.mp mem]
            exact miss
        | false =>
          have rest : soloProbe c env y fuel u = some false := by
            simpa [soloProbe, here, edge, repeat_] using looped
          obtain ⟨states, first, closed, absent⟩ := ih rest
          refine ⟨m.forget :: states, List.mem_cons_self, ?_, ?_⟩
          · intro w mem v step
            apply List.mem_cons_of_mem
            rcases List.mem_cons.mp mem with rfl | old
            · rw [unique v step]
              exact first
            · exact closed w old v step
          · intro w mem
            rcases List.mem_cons.mp mem with rfl | old
            · exact miss
            · exact absent w old

/-- Take the union of the certified sets for the eligible births.
No particular launch history or first matching child is privileged. -/
theorem closed_of_probes
    (checks : ∀ b g, Launched c env last k.origin k.site b g →
      ∀ w birth, MemberStarts c env b g k.index w birth →
        ∃ fuel, soloProbe c env w fuel birth = some false) :
    ClosedBeforePut c env last k := by
  intro b g launched
  let safe := fun (w : StrandId) (u : Machine SourcePt) =>
    ∃ states : List (Machine SourcePt), u ∈ states ∧
      (∀ t ∈ states, ∀ v, (stepBy c env.solo t w).map Machine.forget = some v → v ∈ states) ∧
      ∀ t ∈ states, PreviousVisit.standsAt w "main" later t = false
  refine ⟨safe, ?_, ?_, ?_⟩
  · intro w birth begins
    obtain ⟨_, looped⟩ := checks b g launched w birth begins
    exact probe_closed looped
  · rintro w u ⟨states, mem, closed, miss⟩ v edge
    exact ⟨states, closed u mem v edge, closed, miss⟩
  · rintro w u ⟨_, mem, _, miss⟩
    exact miss u mem

#print axioms closed_of_probes
#print axioms probe_closed

/-- One probe per eligible launch suffices. Its strand is computed
from the launch counter and the requested index, not a list search. -/
theorem closed_of_launches
    (checks : ∀ b g, Launched c env last k.origin k.site b g →
      ∀ st entries cells next after, AtSite c b st g entries cells next →
        stepAt c env b (.strand st.id) = some after →
        ∃ fuel,
          soloProbe c env (g.origin ++ [(b.counts g.origin).started + k.index]) fuel after = some false) :
    ClosedBeforePut c env last k := by
  apply closed_of_probes
  intro b g launched w birth born
  obtain ⟨st, entries, cells, next, after, site, edge, _⟩ := launched.passed
  obtain ⟨same, id⟩ := CallProof.LocalHistory.birthAtLaunch launched.reached site edge born
  rw [same, id]
  exact checks b g launched st entries cells next after site edge

#print axioms closed_of_launches

/-- A finite initial segment on which every successful source of a
step has the indicated successor. This includes host and stop steps.
Only the prefix up to the outer launch needs this property. -/
inductive Forced (c : Started SiteCode) (env : Env) : Machine SourcePt → Machine SourcePt → Prop where
  | done (b) : Forced c env b b
  | next {u v b} (step : ∃ src, stepAt c env u src = some v)
      (only : ∀ src w, stepAt c env u src = some w → w = v)
      (rest : Forced c env v b) : Forced c env u b

theorem Forced.reached {u b : Machine SourcePt} (path : Forced c env u b) :
    Reaches c env u b := by
  induction path with
  | done => exact .refl _
  | next step _ _ ih =>
    obtain ⟨src, edge⟩ := step
    exact .step _ _ _ src edge ih

/-- Stop on the first growing member table. Zero or several successful
step sources at an earlier machine leave the check inconclusive. -/
def firstBatch (c : Started SiteCode) (env : Env) :
    Nat → Machine SourcePt → Option (Machine SourcePt × Machine SourcePt)
  | 0, _ => none
  | fuel + 1, u =>
    match nextMachines c env u with
    | [v] => if u.members.length < v.members.length then some (u, v) else firstBatch c env fuel v
    | _ => none

theorem firstBatch_sound {fuel : Nat} {u b after : Machine SourcePt}
    (check : firstBatch c env fuel u = some (b, after)) :
    Forced c env u b ∧ (∃ src, stepAt c env b src = some after) ∧
      (∀ src w, stepAt c env b src = some w → w = after) ∧ b.members.length < after.members.length := by
  induction fuel generalizing u with
  | zero => cases check
  | succ fuel ih =>
    rw [firstBatch] at check
    split at check
    · rename_i v one
      have step : ∃ src, stepAt c env u src = some v := by
        have mem : v ∈ nextMachines c env u := by rw [one]; exact List.mem_cons_self
        obtain ⟨src, _, edge⟩ := List.mem_filterMap.mp mem
        exact ⟨src, edge⟩
      have only : ∀ src w, stepAt c env u src = some w → w = v := by
        intro src w edge
        have mem := mem_nextMachines edge
        rw [one] at mem
        exact List.mem_singleton.mp mem
      split at check
      · rename_i grew
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj check)
        exact ⟨.done _, step, only, grew⟩
      · obtain ⟨rest, result⟩ := ih check
        exact ⟨.next step only rest, result⟩
    · cases check

#print axioms firstBatch_sound

#eval show IO Unit from do
  for returns in [true, false] do
    let machine := code returns
    let chosen := MemberProbe.taking.unordered
    let some (before, after) := firstBatch machine chosen 32 (Machine.start machine)
      | throw <| IO.userError s!"outer prefix not established, returns={returns}"
    unless (rowFrame? before (.strand [])).any (fun f => f.point.fn == "main" && f.point.pos == [1]) do
      throw <| IO.userError "the forced prefix reached a different batch"
    let ready := strandSteps machine chosen after
    unless [0, 1].all (fun i => after.members.any fun (y, k) =>
        k.taken && k.origin == [] && k.index == i && ready.any (fun (z, _) => z == y)) do
      throw <| IO.userError "the two iterations did not both get a turn choice"

/-- If another path reaches a step before the end of the forced
prefix, even its successor lies on the prefix. -/
theorem Forced.compare {u b d v : Machine SourcePt} {src : StepSource}
    (path : Forced c env u b) (reach : Reaches c env u d)
    (edge : stepAt c env d src = some v) :
    Reaches c env v b ∨ Reaches c env b d := by
  induction path with
  | done => exact .inr reach
  | next step only rest ih =>
    cases reach with
    | refl =>
      rw [only _ _ edge]
      exact .inl rest.reached
    | step _ w _ source first tail =>
      have same := only source w first
      subst w
      exact ih tail

/-- Pin the outer batch on *any* history leading to either endpoint.
After the launch other strands can interleave freely. -/
theorem unique_outer {b after d : Machine SourcePt} {st : Strand SourcePt}
    {f g : Frame SourcePt} {entries cells next}
    (lead : Forced c env (Machine.start c) b)
    (site : AtSite c b st f entries cells next)
    (edge : stepAt c env b (.strand st.id) = some after)
    (only : ∀ src w, stepAt c env b src = some w → w = after)
    (origin : f.origin = k.origin) (count : (b.counts k.origin).sites = k.site)
    (launch : Launched c env last k.origin k.site d g) : d = b ∧ g = f := by
  obtain ⟨actor, _, _, _, post, there, issued, _⟩ := launch.passed
  rcases lead.compare launch.reached issued with before | laterPath
  · have le := CallProof.sites_rise before k.origin
    rw [(LaunchViews.launch_recorded there issued).sites, launch.origin, ite_eq_left rfl,
      launch.count, count] at le
    omega
  · cases laterPath with
    | refl =>
      exact ⟨rfl, (LaunchViews.atSite_unique lead.reached there site
        (launch.origin.trans origin.symm)).2⟩
    | step _ u _ src first tail =>
      have le := CallProof.sites_rise tail k.origin
      rw [only src u first, (LaunchViews.launch_recorded site edge).sites, origin,
        ite_eq_left rfl, count, launch.count] at le
      omega

/-- The projection check can now run at one actual birth. The
conclusion still excludes all eligible launches and all ledgers. -/
theorem closed_of_outer {b after : Machine SourcePt} {st : Strand SourcePt}
    {f : Frame SourcePt} {entries cells next}
    (lead : Forced c env (Machine.start c) b)
    (site : AtSite c b st f entries cells next)
    (edge : stepAt c env b (.strand st.id) = some after)
    (only : ∀ src w, stepAt c env b src = some w → w = after)
    (origin : f.origin = k.origin) (count : (b.counts k.origin).sites = k.site)
    {fuel}
    (probe : soloProbe c env (f.origin ++ [(b.counts f.origin).started + k.index]) fuel after = some false) :
    ClosedBeforePut c env last k := by
  apply closed_of_launches
  intro d g launch actor _ _ _ post _ issued
  obtain ⟨rfl, rfl⟩ := unique_outer (k := k) lead site edge only origin count launch
  rw [only _ _ issued]
  exact ⟨fuel, probe⟩

/-- Connect the executable prefix and loop checks at the exact same
batch. The endpoint may be either the ordinary successor or child birth. -/
theorem closed_of_firstBatch {b after : Machine SourcePt} {st : Strand SourcePt}
    {f : Frame SourcePt} {entries cells next} {steps fuel : Nat}
    (batch : firstBatch c env steps (Machine.start c) = some (b, after))
    (site : AtSite c b st f entries cells next)
    (edge : stepAt c env b (.strand st.id) = some after)
    (origin : f.origin = k.origin) (count : (b.counts k.origin).sites = k.site)
    (probe : soloProbe c env (f.origin ++ [(b.counts f.origin).started + k.index]) fuel after = some false) :
    ClosedBeforePut c env last k := by
  obtain ⟨lead, _, only, _⟩ := firstBatch_sound batch
  exact closed_of_outer lead site edge only origin count probe

#print axioms closed_of_firstBatch
#print axioms unique_outer
#print axioms closed_of_outer

/-- Observations of one write, including every external writing entry of
the actual statement. The ordinal counts events added by the step. -/
structure ChildWrite (c : Started SiteCode) (m post : Machine SourcePt)
    (y z : StrandId) (tab : ExecutingStatements) (n : Nat) (e : Event) (a : Access) : Prop where
  event : post.trace[m.trace.size + n]? = some e
  kind : e.kind = .access a
  program : post.objectReleaseAt (m.trace.size + n) = false
  origin : y <+: e.origin
  write : a.writes = true
  outside : ¬ OwnRoot y (m.standsFor a.place).root
  candidates : ∀ x p, c.code.ctxOf? m y = some x → tab.next y m z = some p →
    ∀ u ∈ c.code.tells x p, u.own = false → u.use.writes = true →
      ∃ q, u.place = some q ∧ q.fn = "main" ∧ q.here = later

variable {n : Nat} {e : Event} {a : Access}

theorem ChildWrite.excludes (w : ChildWrite c m post y z tab n e a)
    (closed : ClosedBeforePut c env last k)
    (cover : StatementCovers c.code (denotesAt c env (launchDenotes (PreviousVisit.reading c env)) last)
      m post y z k (tab.next y m z)) : False := by
  have one := cover _ e a (Nat.le_add_right _ _) w.event w.kind w.program w.origin
  obtain ⟨x, p, ctx, pt, u, mem, external, writes, why⟩ := necessary w.outside w.write one
  obtain ⟨q, loc, fn, pos⟩ := w.candidates x p ctx pt u mem external writes
  rcases why with absent | ⟨r, b, g, v, place, launched, value⟩
  · rw [loc] at absent
    contradiction
  · have eq := Option.some.inj (place.symm.trans loc)
    subst r
    obtain ⟨states, births, steps, miss⟩ := closed b g launched
    refine noValue (c := c) (env := env) (m := b) (g := g) (k := k.index) (q := q) states births
      (fun s t u h edge => steps s t h u edge) ?_ v value
    intro s t h
    rw [fn, pos]
    exact miss s t h

/-- In an ordinary execution the successor of the writing step determines
the launch used to interpret the statement. -/
theorem ChildWrite.run (w : ChildWrite c m post y z tab n e a)
    (hist : ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) m tab)
    (free : ¬ Race m.trace) (member : (y, k) ∈ m.members)
    (step : stepBy c env m z = some post) (closed : ClosedBeforePut c env post k) :
    ¬ StatementsCovered c env (launchDenotes (PreviousVisit.reading c env)) := by
  intro covers
  exact w.excludes closed (covers.run y k m post tab z hist free member step).1

/-- For the child alone, use the ordinary launch step into its birth
machine. No race hypothesis or ordinary reachability is needed at m. -/
theorem ChildWrite.alone {before birth : Machine SourcePt} {g : Frame SourcePt}
    {i : Nat} {initial : ExecutingStatements} (w : ChildWrite c m post y z tab n e a)
    (reach : Reaches c env (Machine.start c) before) (free : ¬ Race before.trace)
    (born : MemberStarts c env before g i z birth) (outer : (y, k) ∈ birth.members)
    (under : y <+: z)
    (pre : ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) birth initial)
    (solo : ExecutingRuns c env.solo y (· = z) birth initial m tab)
    (step : stepBy c env.solo m z = some post) (closed : ClosedBeforePut c env birth k) :
    ¬ StatementsCovered c env (launchDenotes (PreviousVisit.reading c env)) := by
  intro covers
  obtain ⟨st, _, _, edge⟩ := born.launch
  obtain ⟨child, mem, fresh, taken, _⟩ := born.member
  have start : MemberStart c env birth z child birth :=
    ⟨before, st.id, reach, edge, .refl _, fresh, mem, taken⟩
  exact w.excludes closed (covers.alone before birth (.strand st.id) reach free edge
    z y child k birth initial start outer under pre m post tab solo step).1

#print axioms ChildWrite.run
#print axioms ChildWrite.alone

/-- Execute a specified strand schedule with the reader's own rows.
A failed step makes the schedule fail, including its very last step. -/
def replay (code : SiteCode) (env : Env) (y : StrandId) :
    List StrandId → Machine SourcePt → ExecutingStatements → Option (Machine SourcePt × ExecutingStatements)
  | [], u, t => some (u, t)
  | s :: rest, u, t => do
    let v ← stepBy code env u s
    replay code env y rest v (t.after y u s)

theorem replay_from {who : StrandId → Prop} {schedule : List StrandId}
    {before : Machine SourcePt} {initial : ExecutingStatements}
    (allowed : ∀ s ∈ schedule, who s)
    (ran : replay c.code env y schedule before initial = some (m, tab)) :
    ∀ u t, ExecutingRuns c env y who u t before initial →
      Reaches c env before m ∧ ExecutingRuns c env y who u t m tab := by
  induction schedule generalizing before initial with
  | nil =>
    change some (before, initial) = some (m, tab) at ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ran)
    exact fun _ _ priorPath => ⟨.refl _, priorPath⟩
  | cons s rest ih =>
    intro u t priorPath
    cases edge : stepBy c.code env before s with
    | none => simp [replay, edge] at ran
    | some v =>
      have step := (stepBy_started c env before s).trans edge
      have tail : replay c.code env y rest v (initial.after y before s) = some (m, tab) := by
        rw [replay, edge] at ran
        exact ran
      obtain ⟨path, log⟩ := ih (fun x mem => allowed x (List.mem_cons_of_mem _ mem)) tail u t
        (.step s priorPath (allowed s List.mem_cons_self) step)
      exact ⟨.step _ _ _ (.strand s) step path, log⟩

theorem replay_sound {who : StrandId → Prop} {schedule : List StrandId}
    {before : Machine SourcePt} {initial : ExecutingStatements}
    (allowed : ∀ s ∈ schedule, who s)
    (ran : replay c.code env y schedule before initial = some (m, tab)) :
    Reaches c env before m ∧ ExecutingRuns c env y who before initial m tab := by
  exact replay_from (c := c) allowed ran before initial .refl

section Child

variable {before birth : Machine SourcePt} {initial : ExecutingStatements}
  {g : Frame SourcePt} {i : Nat} {schedule : List StrandId}

/-- The ordinary and isolated continuations both inherit the table
updated by the inner launch. -/
structure ChildStart (c : Started SiteCode) (env : Env) (before birth : Machine SourcePt)
    (g : Frame SourcePt) (i : Nat) (y z : StrandId) (k : MemberKey)
    (initial : ExecutingStatements) : Prop where
  reach : Reaches c env (Machine.start c) before
  born : MemberStarts c env before g i z birth
  outer : (y, k) ∈ birth.members
  under : y <+: z
  lead : ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) birth initial

theorem childStart {st : Strand SourcePt} {entries cells next} {child : MemberKey}
    (reach : Reaches c env (Machine.start c) before)
    (history : ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) before initial)
    (site : AtSite c before st g entries cells next)
    (edge : stepAt c env before (.strand st.id) = some birth)
    (parent : (y, k) ∈ before.members) (origin : g.origin = y)
    (present : (z, child) ∈ birth.members) (fresh : (z, child) ∉ before.members)
    (taken : child.taken = true) (index : child.index = i) :
    ChildStart c env before birth g i y z k (initial.after y before st.id) := by
  obtain ⟨callers, frames⟩ := site.2.2.2.1
  have born : MemberStarts c env before g i z birth :=
    ⟨⟨st, site.1, by rw [frames]; rfl, edge⟩, child, present, fresh, taken, index⟩
  have id := (CallProof.LocalHistory.birthAtLaunch reach site edge born).2
  refine ⟨reach, born, members_of_reaches reach (.step before birth birth (.strand st.id) edge (.refl birth)) parent,
    ?_, .step st.id history trivial edge⟩
  rw [id, origin]
  exact ⟨_, rfl⟩

/-- The ordinary continuation may schedule other strands. Only this
case needs race freedom at the input of the writing step. -/
theorem ChildStart.ordinary (b : ChildStart c env before birth g i y z k initial)
    (ran : replay c.code env y schedule birth initial = some (m, tab))
    (w : ChildWrite c m post y z tab n e a) (free : ¬ Race m.trace)
    (step : stepBy c env m z = some post) (closed : ClosedBeforePut c env post k) :
    ¬ StatementsCovered c env (launchDenotes (PreviousVisit.reading c env)) := by
  obtain ⟨st, _, _, edge⟩ := b.born.launch
  have reached := b.reach.tail (s := .strand st.id) edge
  obtain ⟨path, history⟩ := replay_from (c := c) (who := fun _ => True) (fun _ _ => trivial) ran _ _ b.lead
  exact w.run history free (members_of_reaches reached path b.outer) step closed

/-- An isolated continuation is checked with the same starting
table. Its statement reading stays at the ordinary birth endpoint. -/
theorem ChildStart.isolated (b : ChildStart c env before birth g i y z k initial)
    (allowed : ∀ s ∈ schedule, s = z)
    (ran : replay c.code env.solo y schedule birth initial = some (m, tab))
    (w : ChildWrite c m post y z tab n e a) (free : ¬ Race before.trace)
    (step : stepBy c env.solo m z = some post) (closed : ClosedBeforePut c env birth k) :
    ¬ StatementsCovered c env (launchDenotes (PreviousVisit.reading c env)) := by
  have solo := (replay_sound (c := c) (who := (· = z)) allowed ran).2
  exact w.alone b.reach free b.born b.outer b.under b.lead solo step closed

#print axioms childStart
#print axioms ChildStart.ordinary
#print axioms ChildStart.isolated

end Child

/-- Permission by a reader's own views is permission by the views of its code. -/
theorem permitted_of_agree {Q : Type} {code : SiteCode} {views : SourcePt → SiteView Q} {J : Judges Q}
    (same : c.code = code)
    (agree : ∀ pt, (views pt).permits J = (code.launchView pt).permits code.judges)
    (choice : PermittedLaunches c env J views (Machine.start c)) :
    PermittedLaunches c env c.code.judges c.code.launchView (Machine.start c) := by
  subst same
  exact fun u st f members cells next reach site taken =>
    (agree f.point).symm.trans (choice u st f members cells next reach site taken)

/-- What acceptance says of one source record, for any bytes: stated of these
programs' bytes, the comparison would evaluate them. -/
theorem recordRead {R : Reader} {src : SourceProgram} {file : Modules.FileId} {bytes : Bytes}
    (accepted : R.Accepts src) (record : (file, RecordKind.source, bytes) ∈ src.records) :
    ∃ tree toks, judgeRecord .source bytes = .derived tree toks ∧
      canonical tree bytes = true ∧ giveFailures tree = [] :=
  accepted.records _ record

/-- The control uses the source record and the selected entry of one
reader. Agreement of permissions is required at every reachable taken
site, including those away from the schedule being replayed. -/
theorem readerPrefix {R : Reader} {src : SourceProgram} {start : EntryStart}
    {permits : HostPermits} {file : Modules.FileId} {returns : Bool}
    (accepted : R.Accepts src) (base : R.TrustedBase permits src env start)
    (record : (file, RecordKind.source, linesBytes (lines returns)) ∈ src.records)
    (agree : ∀ pt, (R.views src pt).permits (R.judges src) =
      ((R.code src).launchView pt).permits (R.code src).judges)
    {schedule : List StrandId}
    (ran : replay (R.code src) env y schedule (R.startOf src start) (fun _ => none) = some (m, tab)) :
    let actual := R.started src start base.entry.2.formed
    (∃ tree toks, judgeRecord .source (linesBytes (lines returns)) = .derived tree toks ∧
      canonical tree (linesBytes (lines returns)) = true ∧ giveFailures tree = []) ∧
    PermittedLaunches actual env actual.code.judges actual.code.launchView (Machine.start actual) ∧
    Reaches actual env (Machine.start actual) m ∧
    ExecutingRuns actual env y (fun _ => True) (Machine.start actual) (fun _ => none) m tab := by
  intro actual
  have same : (R.started src start base.entry.2.formed).code = R.code src := rfl
  have startEq : R.startOf src start = Machine.start (R.started src start base.entry.2.formed) :=
    startWith_started (R.code src) start base.entry.2.formed
  rw [startEq, ← same] at ran
  exact ⟨recordRead accepted record,
    permitted_of_agree same agree (permittedLaunches_started base.choice),
    replay_sound (c := R.started src start base.entry.2.formed) (schedule := schedule) (fun _ _ => trivial) ran⟩

/-- Apply the shared birth construction to the reader's replay from
the selected entry. Retain permission at all reachable taken sites. -/
theorem readerChild {R : Reader} {src : SourceProgram} {start : EntryStart}
    {permits : HostPermits} {file : Modules.FileId} {returns : Bool}
    (accepted : R.Accepts src) (base : R.TrustedBase permits src env start)
    (record : (file, RecordKind.source, linesBytes (lines returns)) ∈ src.records)
    (agree : ∀ pt, (R.views src pt).permits (R.judges src) =
      ((R.code src).launchView pt).permits (R.code src).judges)
    {schedule : List StrandId} {birth : Machine SourcePt}
    (ran : replay (R.code src) env y schedule (R.startOf src start) (fun _ => none) = some (m, tab))
    {st : Strand SourcePt} {g : Frame SourcePt} {entries cells next} {child : MemberKey}
    (site : AtSite (R.started src start base.entry.2.formed) m st g entries cells next)
    (edge : stepAt (R.started src start base.entry.2.formed) env m (.strand st.id) = some birth)
    (parent : (y, k) ∈ m.members) (origin : g.origin = y)
    (present : (z, child) ∈ birth.members) (fresh : (z, child) ∉ m.members)
    (taken : child.taken = true) (index : child.index = 1) :
    let actual := R.started src start base.entry.2.formed
    PermittedLaunches actual env actual.code.judges actual.code.launchView (Machine.start actual) ∧
    ChildStart actual env m birth g 1 y z k (tab.after y m st.id) := by
  obtain ⟨_, permitted, reach, history⟩ := readerPrefix accepted base record agree ran
  exact ⟨permitted, childStart reach history site edge parent origin present fresh taken index⟩

#print axioms readerChild

/-- A successful probe supplies an actual finite solo path, including
the ledger updates from the specified birth. -/
theorem probe_arrival {fuel : Nat} {os : List SiteOffset} {birth : Machine SourcePt}
    {initial L : Ledger} {seen : List (Option Nat)}
    (priorPath : PreviousVisit.OffsetsSeen c env y "main" os birth initial m seen L)
    (arrived : soloProbe c env y fuel m = some true) :
    ∃ u values result, PreviousVisit.OffsetsSeen c env y "main" os birth initial u values result ∧
      PreviousVisit.standsAt y "main" later u = true := by
  induction fuel generalizing m seen L with
  | zero => cases arrived
  | succ fuel ih =>
    cases here : PreviousVisit.standsAt y "main" later m with
    | true => exact ⟨m, seen, L, priorPath, here⟩
    | false =>
      cases step : stepBy c env.solo m y with
      | none => simp [soloProbe, here, step] at arrived
      | some u =>
        cases again : spinRepeat y m u with
        | true => simp [soloProbe, here, step, again] at arrived
        | false =>
          apply ih (.step priorPath step)
          simpa [soloProbe, here, step, again] using arrived

/-- A value read at the current point supersedes every earlier observation
of that same offset, including an observation made at birth. -/
theorem current_read {fn : String} {os : List SiteOffset} {birth : Machine SourcePt}
    {initial L : Ledger} {seen : List (Option Nat)} {j value : Nat} {o : SiteOffset}
    (priorPath : PreviousVisit.OffsetsSeen c env y fn os birth initial m seen L)
    (index : os[j]? = some o) (read : PreviousVisit.offsetAt y fn m o = some value) :
    seen[j]?.join = some value := by
  have update : ∀ u prior, PreviousVisit.offsetAt y fn u o = some value →
      (PreviousVisit.seenAt y fn os u prior)[j]?.join = some value := by
    intro u prior hit
    simp [PreviousVisit.seenAt, List.getElem?_zipIdx, index, hit]
  cases priorPath with
  | start => exact update _ _ read
  | step => exact update _ _ read

/-- Read a local subscript from the top frame that is actually evaluating
the statement. A pending sibling frame cannot supply this observation. -/
theorem index_at_put {os : List SiteOffset} {birth : Machine SourcePt}
    {initial L : Ledger} {seen : List (Option Nat)} {j value : Nat} {r : String}
    {g : Frame SourcePt}
    (priorPath : PreviousVisit.OffsetsSeen c env y "main" os birth initial m seen L)
    (here : PreviousVisit.standsAt y "main" later m = true)
    (index : os[j]? = some (.value r later))
    (head : rowFrame? m (.strand y) = some g)
    (binding : countIn m.store g r = some value) :
    memberOffset c.code.base.params c.code.base.source m L y seen j (.value r later) = some value := by
  change seen[j]?.join = some value
  apply current_read priorPath index
  cases lookup : m.strand? y with
  | none => simp [rowFrame?, lookup] at head
  | some st =>
    have first : st.frames.head? = some g := by
      simp only [rowFrame?, lookup, Option.bind_some] at head
      split at head
      · exact head
      · contradiction
    obtain ⟨rest, stack⟩ := List.head?_eq_some_iff.mp first
    simp only [PreviousVisit.standsAt, head, lookup, Option.any_some, Bool.and_eq_true] at here
    obtain ⟨⟨⟨fn, pos⟩, phase⟩, callers⟩ := here
    rw [stack] at callers
    simp only [PreviousVisit.offsetAt, lookup, Option.bind_some, stack, callers, fn, pos, phase,
      Bool.and_true, ↓reduceIte, binding]

#print axioms probe_arrival
#print axioms index_at_put

/-- A finite positive trace records the offsets and the ledger after
each step. Exhaustion alone gives no evidence of an arrival. -/
def advance (c : Started SiteCode) (env : Env) (y : StrandId) (q : SitePlace) :
    Nat → Machine SourcePt → List (Option Nat) → Ledger →
      Option (Machine SourcePt × List (Option Nat) × Ledger)
  | 0, u, seen, L => some (u, seen, L)
  | n + 1, u, seen, L => do
    let v ← stepBy c env.solo u y
    advance c env y q n v (PreviousVisit.seenAt y q.fn q.offsets v seen)
      (L.step c.code u (.strand y) v)

theorem advance_sound {birth u : Machine SourcePt} {q : SitePlace}
    {initial L result : Ledger} {seen final : List (Option Nat)}
    (path : PreviousVisit.OffsetsSeen c env y q.fn q.offsets birth initial u seen L)
    (steps : advance c env y q n u seen L = some (m, final, result)) :
    PreviousVisit.OffsetsSeen c env y q.fn q.offsets birth initial m final result := by
  induction n generalizing u seen L with
  | zero =>
    rw [advance] at steps
    obtain ⟨rfl, pair⟩ := Prod.mk.inj (Option.some.inj steps)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    exact path
  | succ n ih =>
    cases edge : stepBy c env.solo u y with
    | none => simp [advance, edge] at steps
    | some v =>
      rw [advance, edge] at steps
      exact ih (.step path edge) steps

/-- The returning control must reach the actual top row, with the
correct phase and member stack, and supply each offset at its own source. -/
theorem returningValue {b birth : Machine SourcePt} {f g : Frame SourcePt}
    {i : Nat} {q : SitePlace} {v : Valuation} {seen : List (Option Nat)}
    {L : Ledger} {st : Strand SourcePt}
    (born : MemberStarts c env b f i y birth)
    (steps : advance c env y q n birth (PreviousVisit.seenAt y q.fn q.offsets birth [])
      ((ledgerAt c env b).step c.code b (.strand f.act.1) birth) =
        some (m, seen, L))
    (head : rowFrame? m (.strand y) = some g)
    (fn : g.point.fn = q.fn) (pos : g.point.pos = q.here) (phase : g.point.phase = 0)
    (actor : m.strand? y = some st) (frames : st.frames.all (·.point.caller.isSome) = true)
    (fixed : ∀ j o, q.offsets[j]? = some o → q.localOffset o = false →
      launchOffset (launchLedger c env b f) f.act o = some (v (.at j)))
    (localValues : ∀ j o, q.offsets[j]? = some o → q.localOffset o = true →
      memberOffset c.code.base.params c.code.base.source m L y seen j o = some (v (.at j))) :
    PreviousVisit.Value c env b f i q v := by
  refine ⟨fixed, y, birth, m, seen, born, L, advance_sound .start steps, ?_, localValues⟩
  simp [PreviousVisit.standsAt, head, fn, pos, phase, actor, frames]

/-- At the returning put, every local offset that the statement
reads now can be established directly by the machine binding. -/
theorem returningIndices {b birth : Machine SourcePt} {f g : Frame SourcePt}
    {i : Nat} {q : SitePlace} {v : Valuation} {seen : List (Option Nat)} {L : Ledger}
    (born : MemberStarts c env b f i y birth)
    (steps : advance c env y q n birth (PreviousVisit.seenAt y q.fn q.offsets birth [])
      ((ledgerAt c env b).step c.code b (.strand f.act.1) birth) =
        some (m, seen, L))
    (fn : q.fn = "main") (pos : q.here = later)
    (head : rowFrame? m (.strand y) = some g)
    (name : g.point.fn = "main") (atPut : g.point.pos = later) (phase : g.point.phase = 0)
    {st : Strand SourcePt} (actor : m.strand? y = some st)
    (frames : st.frames.all (·.point.caller.isSome) = true)
    (fixed : ∀ j o, q.offsets[j]? = some o → q.localOffset o = false →
      launchOffset (launchLedger c env b f) f.act o = some (v (.at j)))
    (bindings : ∀ j o, q.offsets[j]? = some o → q.localOffset o = true →
      ∃ r, o = .value r later ∧ countIn m.store g r = some (v (.at j))) :
    PreviousVisit.Value c env b f i q v := by
  refine returningValue born steps head (name.trans fn.symm) (atPut.trans pos.symm)
    phase actor frames fixed ?_
  intro j o hit localRead
  obtain ⟨r, rfl, binding⟩ := bindings j o hit localRead
  have path := advance_sound .start steps
  rw [fn] at path
  have here : PreviousVisit.standsAt y "main" later m = true := by
    simp [PreviousVisit.standsAt, head, name, atPut, phase, actor, frames]
  exact index_at_put path here hit head binding

#print axioms returningIndices
#print axioms replay_sound
#print axioms readerPrefix
#print axioms returningValue

end StatementCover.NestedStall
