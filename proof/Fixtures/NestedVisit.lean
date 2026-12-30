import Whitefoot.CallProof.LocalHistory
import Fixtures.StatementCover
import Whitefoot.SafetyProof.Contexts

/-! # What a write by the later child requires of the enclosing iteration -/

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
      ∀ w u, states w u → standsAt w "main" later u = false

/-- A detected repeat gives a closed set only after restoring both
machines. The restoration premise is on the isolated continuation from
birth, which need not be an ordinary run from the program entry. -/
theorem probe_closed {birth : Machine SourcePt} {fuel : Nat}
    {hdr : SourcePt → ActId → Atomic} {walk : Owned → List ObjId}
    (restore : ∀ u, Reaches c env.solo birth u → u.fixUp hdr walk = u)
    (path : Reaches c env.solo birth m) (looped : soloProbe c env y fuel m = some false) :
    ∃ states : List (Machine SourcePt), m.forget ∈ states ∧
      (∀ u ∈ states, ∀ v, (stepBy c env.solo u y).map Machine.forget = some v → v ∈ states) ∧
      ∀ u ∈ states, standsAt y "main" later u = false := by
  induction fuel generalizing m with
  | zero => cases looped
  | succ fuel ih =>
    cases here : standsAt y "main" later m with
    | true => simp [soloProbe, here] at looped
    | false =>
      have miss := (samePoint m y "main" later).trans here
      cases edge : stepBy c env.solo m y with
      | none => simp [soloProbe, here, edge] at looped
      | some u =>
        have next := path.tail (s := .strand y) edge
        have unique : ∀ v, (stepBy c env.solo m.forget y).map Machine.forget = some v →
            v = u.forget := by
          intro v eq
          rw [stepBy_forget c env.solo m y (fun _ _ => rfl), edge] at eq
          exact (Option.some.inj eq).symm
        cases repeat_ : spinRepeat y m u with
        | true =>
          have key := (Bool.and_eq_true_iff.mp repeat_).2
          have eq := fixUp_of_sameKeyB hdr walk key
          rw [fixUp_forget, fixUp_forget, restore m path, restore u next] at eq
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
          obtain ⟨states, first, closed, absent⟩ := ih next rest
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
        ∃ fuel hdr walk, soloProbe c env w fuel birth = some false ∧
          ∀ u, Reaches c env.solo birth u → u.fixUp hdr walk = u) :
    ClosedBeforePut c env last k := by
  intro b g launched
  let safe := fun (w : StrandId) (u : Machine SourcePt) =>
    ∃ states : List (Machine SourcePt), u ∈ states ∧
      (∀ t ∈ states, ∀ v, (stepBy c env.solo t w).map Machine.forget = some v → v ∈ states) ∧
      ∀ t ∈ states, standsAt w "main" later t = false
  refine ⟨safe, ?_, ?_, ?_⟩
  · intro w birth begins
    obtain ⟨fuel, hdr, walk, looped, restore⟩ := checks b g launched w birth begins
    exact probe_closed restore (.refl _) looped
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
        ∃ fuel hdr walk,
          soloProbe c env (g.origin ++ [(b.counts g.origin).started + k.index]) fuel after = some false ∧
          ∀ u, Reaches c env.solo after u → u.fixUp hdr walk = u) :
    ClosedBeforePut c env last k := by
  apply closed_of_probes
  intro b g launched w birth born
  obtain ⟨st, entries, cells, next, after, site, edge, _⟩ := launched.passed
  obtain ⟨same, id⟩ := CallProof.LocalHistory.birthAtLaunch launched.reached site edge born
  rw [same, id]
  exact checks b g launched st entries cells next after site edge

#print axioms closed_of_launches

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
    (cover : StatementCovers c.code (denotesAt c env (launchDenotes (siteReading c env)) last)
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
    ¬ StatementsCovered c env (launchDenotes (siteReading c env)) := by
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
    ¬ StatementsCovered c env (launchDenotes (siteReading c env)) := by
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

theorem replay_sound {who : StrandId → Prop} {schedule : List StrandId}
    {before : Machine SourcePt} {initial : ExecutingStatements}
    (allowed : ∀ s ∈ schedule, who s)
    (ran : replay c.code env y schedule before initial = some (m, tab)) :
    Reaches c env before m ∧ ExecutingRuns c env y who before initial m tab := by
  suffices all : ∀ u t, ExecutingRuns c env y who u t before initial →
      Reaches c env before m ∧ ExecutingRuns c env y who u t m tab from
    all before initial .refl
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
  let actual := R.started src start base.entry.2.formed
  have startEq : R.startOf src start = Machine.start actual :=
    startWith_started (R.code src) start base.entry.2.formed
  rw [startEq] at ran
  refine ⟨accepted.records _ record, ?_, replay_sound (c := actual) (schedule := schedule)
    (fun _ _ => trivial) ran⟩
  intro u st f members cells next reach site taken
  change ((R.code src).launchView f.point).permits (R.code src).judges = true
  rw [← agree f.point]
  exact permittedLaunches_started (R := R) (src := src) (start := start)
    (received := base.entry.2.formed) base.choice u st f members cells next reach site taken

/-- A successful probe supplies an actual finite solo path, including
the ledger updates from the specified birth. -/
theorem probe_arrival {fuel : Nat} {os : List SiteOffset} {birth : Machine SourcePt}
    {initial L : Ledger} {seen : List (Option Nat)}
    (priorPath : OffsetsSeen c env y "main" os birth initial m seen L)
    (arrived : soloProbe c env y fuel m = some true) :
    ∃ u values result, OffsetsSeen c env y "main" os birth initial u values result ∧
      standsAt y "main" later u = true := by
  induction fuel generalizing m seen L with
  | zero => cases arrived
  | succ fuel ih =>
    cases here : standsAt y "main" later m with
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
    (priorPath : OffsetsSeen c env y fn os birth initial m seen L)
    (index : os[j]? = some o) (read : offsetAt y fn m o = some value) :
    seen[j]?.join = some value := by
  have update : ∀ u prior, offsetAt y fn u o = some value →
      (seenAt y fn os u prior)[j]?.join = some value := by
    intro u prior hit
    simp [seenAt, List.getElem?_zipIdx, index, hit]
  cases priorPath with
  | start => exact update _ _ read
  | step => exact update _ _ read

/-- Read a local subscript from the top frame that is actually evaluating
the statement. A pending sibling frame cannot supply this observation. -/
theorem index_at_put {os : List SiteOffset} {birth : Machine SourcePt}
    {initial L : Ledger} {seen : List (Option Nat)} {j value : Nat} {r : String}
    {g : Frame SourcePt}
    (priorPath : OffsetsSeen c env y "main" os birth initial m seen L)
    (here : standsAt y "main" later m = true)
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
    simp only [standsAt, head, lookup, Option.any_some, Bool.and_eq_true] at here
    obtain ⟨⟨⟨fn, pos⟩, phase⟩, callers⟩ := here
    rw [stack] at callers
    simp only [offsetAt, lookup, Option.bind_some, stack, callers, fn, pos, phase,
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
    advance c env y q n v (seenAt y q.fn q.offsets v seen)
      (L.step c.code.base.params c.code.base.source u (.strand y) v)

theorem advance_sound {birth u : Machine SourcePt} {q : SitePlace}
    {initial L result : Ledger} {seen final : List (Option Nat)}
    (path : OffsetsSeen c env y q.fn q.offsets birth initial u seen L)
    (steps : advance c env y q n u seen L = some (m, final, result)) :
    OffsetsSeen c env y q.fn q.offsets birth initial m final result := by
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
    (steps : advance c env y q n birth (seenAt y q.fn q.offsets birth [])
      ((ledgerAt c env b).step c.code.base.params c.code.base.source b (.strand f.act.1) birth) =
        some (m, seen, L))
    (head : rowFrame? m (.strand y) = some g)
    (fn : g.point.fn = q.fn) (pos : g.point.pos = q.here) (phase : g.point.phase = 0)
    (actor : m.strand? y = some st) (frames : st.frames.all (·.point.caller.isSome) = true)
    (fixed : ∀ j o, q.offsets[j]? = some o → q.localOffset o = false →
      launchOffset (launchLedger c env b f) f.act o = some (v (.at j)))
    (localValues : ∀ j o, q.offsets[j]? = some o → q.localOffset o = true →
      memberOffset c.code.base.params c.code.base.source m L y seen j o = some (v (.at j))) :
    SiteValue c env b f i q v := by
  refine ⟨fixed, y, birth, m, seen, born, L, advance_sound .start steps, ?_, localValues⟩
  simp [standsAt, head, fn, pos, phase, actor, frames]

/-- At the returning put, every local offset that the statement
reads now can be established directly by the machine binding. -/
theorem returningIndices {b birth : Machine SourcePt} {f g : Frame SourcePt}
    {i : Nat} {q : SitePlace} {v : Valuation} {seen : List (Option Nat)} {L : Ledger}
    (born : MemberStarts c env b f i y birth)
    (steps : advance c env y q n birth (seenAt y q.fn q.offsets birth [])
      ((ledgerAt c env b).step c.code.base.params c.code.base.source b (.strand f.act.1) birth) =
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
    SiteValue c env b f i q v := by
  refine returningValue born steps head (name.trans fn.symm) (atPut.trans pos.symm)
    phase actor frames fixed ?_
  intro j o hit localRead
  obtain ⟨r, rfl, binding⟩ := bindings j o hit localRead
  have path := advance_sound .start steps
  rw [fn] at path
  have here : standsAt y "main" later m = true := by
    simp [standsAt, head, name, atPut, phase, actor, frames]
  exact index_at_put path here hit head binding

#print axioms returningIndices
#print axioms replay_sound
#print axioms readerPrefix
#print axioms returningValue

end StatementCover.NestedStall
