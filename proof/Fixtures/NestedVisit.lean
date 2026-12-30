import Fixtures.StatementCover
import Whitefoot.SafetyPremises.Common

/-! # What a write by the later child requires of the enclosing iteration -/

namespace StatementCover.NestedStall

open Kernel

variable {c : Started SiteCode} {env : Env} {y z : StrandId} {k : MemberKey}
  {m post last : Machine SourcePt} {tab : ExecutingStatements}

/-- Finite certificates can have cycles. Check every eligible birth and every
successful successor, including the edge from the last state back into the set. -/
def ClosedBeforePut (c : Started SiteCode) (env : Env) (last : Machine SourcePt) (k : MemberKey) : Prop :=
  ∀ b g, Launched c env last k.origin k.site b g →
    ∃ states : StrandId → List (Machine SourcePt),
      (∀ w start, MemberStarts c env b g k.index w start → start.forget ∈ states w) ∧
      (∀ w u, u ∈ states w → ∀ v, (stepBy c env.solo u w).map Machine.forget = some v → v ∈ states w) ∧
      ∀ w u, u ∈ states w → standsAt w "main" later u = false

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
    refine noValue (q := q) (fun s t => t ∈ states s) births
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

end StatementCover.NestedStall
