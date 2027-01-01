module

public import Whitefoot.CallProof.PrefixComparison
public import Whitefoot.ConcurrencyProof.MemberConsequences
public import Whitefoot.SafetyProof.History
public import Whitefoot.StatementCover
public import Whitefoot.CalleeCover

/-! # One step of the statement coverage and what it takes of earlier machines (#2410)

`Finished` is what #2321's induction hands to a step after permission was
taken. `memberFacts` says which fields of `MemberFacts` follow from it and the
accepted source. `Supplement` holds the remaining local facts. -/

@[expose] public section


namespace Kernel.PrefixInduction.StatementHistory

open Kernel Kernel.PrefixInduction ReadyArrivalsProof

variable {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {J : Judges Q} {r : LaunchReading SourcePt Q T} {D : CellDomain}

/-- The facts of an earlier machine that `Finished` and the accepted source
do not give. -/
structure Supplement (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (D : CellDomain) (m : Machine SourcePt) : Prop where
  obligations : ObligationsSound c J (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) env m
  lawful : CellsLawfulIn c D env m
  sites : ∀ b : MemberSite SourcePt, b.Occurs c env m →
    b.Targets c env (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) D ∧ b.Contributions c env D
  resources : ∀ n, PassesThrough c env m n → ∀ st ∈ n.strands, st.member = true → MemberResources n st
  soloHandles : ∀ y k start, MemberStart c env m y k start →
    ∀ n, StepsAlone c env.solo y (fun _ => True) start n → StoredHandlesLive n ∧ HandlesCountedIn n

/-- `MemberFacts` with the views and the reading of the machine itself. -/
abbrev FactsAt (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (D : CellDomain) (m : Machine SourcePt) : Prop :=
  MemberFacts c env.noExhaustion J (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) D m

theorem memberFacts (h : SiteInputs c env J r) (g : Grounds c env J r)
    {v w : Machine SourcePt} {src : StepSource} (reach : Reaches c env (Machine.start c) v)
    (edge : stepAt c env v src = some w) (past : Before c env (Finished c env J r) w)
    (now : Finished c env J r w)
    (cover : CoveredIn (viewsAt c r.views w) (denotesAt c env (launchDenotes r) w) w)
    (layers : RowsKeptBy (FrozenBorrow.Order.Supported c env (viewsAt c r.views w)
      (denotesAt c env (launchDenotes r) w) w) c env w)
    (rest : Supplement c env J r D w) (cut : PrefixRoom.Cut env w) : FactsAt c env J r D w := by
  have free := (past v w src reach edge (.refl _)).order.1
  have counts : Before c env HandlesCountedIn w := fun _ _ _ a b d => (past _ _ _ a b d).count
  have inputs := raceInputsFromLaunches h.choice h.formed h.views h.names h.plain
    (h.cells v w src reach free edge) (h.waits v w src reach free edge counts)
    (h.places v w src reach free edge) layers reach edge free
    (fun _ _ _ a b d => g.atSite (past _ _ _ a b d).facts) cover
  exact cut.facts (reach.tail edge) inputs.sound inputs.choice inputs.values
    ⟨inputs.covered, inputs.positions, inputs.sites, inputs.localRows, inputs.layered,
      counts.inclusive now.count, inputs.tails, inputs.names⟩
    rest.obligations rest.lawful rest.sites rest.resources rest.soloHandles

/-! ## The two coverage statements at one step -/

/-- `StatementsCovered` at the step from `u` to `m`. -/
structure StatementsCoveredAt (c : Started SiteCode) (env : Env)
    (den : Machine SourcePt → Frame SourcePt → PlaceReading SitePlace) (u m : Machine SourcePt)
    (src : StepSource) : Prop where
  run : ∀ s, src = .strand s → ∀ (y : StrandId) (k : MemberKey) (now : ExecutingStatements),
    ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) u now → (y, k) ∈ u.members →
    StatementCovers c.code (denotesAt c env den m) u m y s k (now.next y u s) ∧
      OperandCovers c.code (denotesAt c env den m) u y s k
  alone : ∀ (y z : StrandId) (k j : MemberKey) (start : Machine SourcePt) (now : ExecutingStatements),
    MemberStart c env m y k start → (z, j) ∈ start.members → z <+: y →
    ExecutingRuns c env z (fun _ => True) (Machine.start c) (fun _ => none) start now →
    ∀ (n n' : Machine SourcePt) (at_ : ExecutingStatements), ExecutingRuns c env.solo z (· = y) start now n at_ →
      stepBy c env.solo n y = some n' →
      StatementCovers c.code (denotesAt c env den m) n n' z y j (at_.next z n y) ∧
        OperandCovers c.code (denotesAt c env den m) n z y j

/-- `CalleeStatementsCovered` at the step from `u` to `m`. -/
structure CalleeStatementsCoveredAt (c : Started SiteCode) (env : Env) (u m : Machine SourcePt)
    (src : StepSource) : Prop where
  run : ∀ s, src = .strand s → ∀ (y : StrandId) (k : MemberKey) (f : Frame SourcePt) (now : StrandId → Option Begun),
    FollowedRuns c env (Machine.beginning? y f.act) (fun _ => True) (Machine.start c) (fun _ => none) u now →
    (y, k) ∈ u.members → u.CalledBy y s f →
    CalleeCovers c.code u m y f ((u.beginning? y f.act s).or (now s)) ∧ CalleeOperandCovers c.code u y s f
  alone : ∀ (y z : StrandId) (k j : MemberKey) (start : Machine SourcePt) (f : Frame SourcePt)
      (now : StrandId → Option Begun),
    MemberStart c env m y k start → (z, j) ∈ start.members → z <+: y →
    FollowedRuns c env (Machine.beginning? z f.act) (fun _ => True) (Machine.start c) (fun _ => none) start now →
    ∀ (n n' : Machine SourcePt) (at_ : StrandId → Option Begun),
      FollowedRuns c env.solo (Machine.beginning? z f.act) (· = y) start now n at_ →
      n.CalledBy z y f → stepBy c env.solo n y = some n' →
      CalleeCovers c.code n n' z f ((n.beginning? z f.act y).or (at_ y)) ∧ CalleeOperandCovers c.code n z y f

theorem reachesOf {X : Type} {row : Machine SourcePt → StrandId → Option X} {who : StrandId → Prop}
    {m n : Machine SourcePt} {now at_ : StrandId → Option X} (run : FollowedRuns c env row who m now n at_) :
    Reaches c env m n := by
  induction run with
  | refl => exact .refl _
  | step s _ _ edge ih => exact ih.tail (s := .strand s) edge
  | host src _ _ edge ih => exact ih.tail (s := src) edge

/-- What the joint induction composes: every step after a race-free machine. -/
def EveryStep (c : Started SiteCode) (env : Env) (P : Machine SourcePt → Machine SourcePt → StepSource → Prop) : Prop :=
  ∀ u m src, Reaches c env (Machine.start c) u → ¬ Race u.trace → stepAt c env u src = some m → P u m src

theorem statements_iff {den : Machine SourcePt → Frame SourcePt → PlaceReading SitePlace} :
    StatementsCovered c env den ↔ EveryStep c env (StatementsCoveredAt c env den) := by
  constructor
  · intro all u m src reach free step
    refine ⟨?_, all.alone u m src reach free step⟩
    rintro s rfl y k now run member
    exact all.run y k u m now s run free member step
  · intro each
    refine ⟨?_, fun u m src reach free step => (each u m src reach free step).alone⟩
    intro y k u m now s run free member step
    exact (each u m (.strand s) (reachesOf run) free step).run s rfl y k now run member

theorem callees_iff : CalleeStatementsCovered c env ↔ EveryStep c env (CalleeStatementsCoveredAt c env) := by
  constructor
  · intro all u m src reach free step
    refine ⟨?_, all.alone u m src reach free step⟩
    rintro s rfl y k f now run member called
    exact all.run y k u m s f now run free member called step
  · intro each
    refine ⟨?_, fun u m src reach free step => (each u m src reach free step).alone⟩
    intro y k u m s f now run free member called step
    exact (each u m (.strand s) (reachesOf run) free step).run s rfl y k f now run member called

/-- The single step supplied by #2410 receives the proved member comparison.
At a join, #2409 also supplies coverage of the join's own accesses. -/
def StepOwed (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T) (D : CellDomain)
    (den : Machine SourcePt → Frame SourcePt → PlaceReading SitePlace) : Prop :=
  MemberPrefixesMatch → ∀ u m src, Reaches c env (Machine.start c) u → stepAt c env u src = some m →
    Before c env (Finished c env J r) m →
    Before c env (fun w => w ≠ Machine.start c → PrefixRoom.Cut env w → FactsAt c env J r D w) m →
    StatementsCoveredAt c env den u m src ∧ CalleeStatementsCoveredAt c env u m src

/-- The two statements about every execution follow once the joint induction
has the facts at every machine. -/
theorem compose {den : Machine SourcePt → Frame SourcePt → PlaceReading SitePlace}
    (step : StepOwed c env J r D den)
    (finished : ∀ m, Reaches c env (Machine.start c) m → Finished c env J r m)
    (facts : ∀ m, Reaches c env (Machine.start c) m → m ≠ Machine.start c → PrefixRoom.Cut env m → FactsAt c env J r D m) :
    StatementsCovered c env den ∧ CalleeStatementsCovered c env := by
  have each (u m : Machine SourcePt) (src : StepSource) (reach : Reaches c env (Machine.start c) u)
      (edge : stepAt c env u src = some m) :=
    step memberPrefixesMatch u m src reach edge
      (fun a _ _ first _ _ => finished a first) (fun a _ _ first _ _ => facts a first)
  exact ⟨statements_iff.mpr fun u m src reach _ edge => (each u m src reach edge).1,
    callees_iff.mpr fun u m src reach _ edge => (each u m src reach edge).2⟩


abbrev Earlier (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (D : CellDomain) (w : Machine SourcePt) : Prop :=
  w ≠ Machine.start c → PrefixRoom.Cut env w → FactsAt c env J r D w

/-- Only strict predecessors have to admit a further step. The coverage
itself includes the step into exhaustion. -/
theorem statements {X : TraceProperty} {J : Judges SitePlace} {r : LaunchReading SourcePt SitePlace T}
    (h : SiteInputs c env J r) (g : Grounds c env J r)
    (rules : OrderedRules c env J r X)
    (taken : TakenRules c env J r X (Earlier c env J r D))
    (step : StepOwed c env J r D (launchDenotes r))
    (supply : ∀ u m src, Reaches c env (Machine.start c) u → stepAt c env u src = some m →
      Before c env (Finished c env J r) m → Before c env (Earlier c env J r D) m →
      Finished c env J r m → StatementsCoveredAt c env (launchDenotes r) u m src →
      CalleeStatementsCoveredAt c env u m src → Supplement c env J r D m) :
    StatementsCovered c env (launchDenotes r) ∧ CalleeStatementsCovered c env := by
  have all (m) (reach : Reaches c env (Machine.start c) m) :
      Finished c env J r m ∧ Earlier c env J r D m := by
    obtain ⟨xs, run⟩ := execution_of_reaches reach
    refine fullHistoryWith h g rules taken (fun ne => False.elim (ne rfl)) ?_ run
    intro u z s prev edge before earlier done cover layers _ cut
    obtain ⟨rows, calls⟩ := step memberPrefixesMatch u z s prev edge before earlier
    exact memberFacts h g prev edge before done cover layers
      (supply u z s prev edge before earlier done rows calls) cut
  exact compose step (fun m reach => (all m reach).1) (fun m reach => (all m reach).2)

end Kernel.PrefixInduction.StatementHistory
