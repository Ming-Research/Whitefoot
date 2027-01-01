module

public import Whitefoot.SafetyPremises.Composition
public import Whitefoot.Unlaunched

/-!
# What the safety theorem takes of executions with parallel groups (#1890)

Chapter 7 types the reads of an execution that launches no parallel group,
and with that its atomic statements begin and its guards are read where they
are defined. Two open statements say the same of the others:
`InOrderGroupsGiveFacts` where every group runs its members in order, which
#2253 owes, and `OverlappedGroupsGiveFacts` where some launch takes a site's
permission, which #2118 owes. `ChaptersGiveSafety` takes both.

Each speaks of a whole execution, so the steps before its first launch, or
before its first taken one, are under the same statement as the later ones.
Both are of programs in which no call goes through a function parameter
(`Reader.CallsDirect`), as the theorem that takes them is.

Nothing here formalizes a sentence of the specification.
-/

@[expose] public section


namespace Kernel

section

variable {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
  (received : start.Formed)

/-- What the safety theorem takes from chapter 7 beside the ownership stops: no
strand is stuck for a reason of typing, the values chapter 9's nodes dispatch
on are of their operands' types, and no strand is stuck where an atomic
statement begins or at its guard. -/
structure LaunchedRunFacts : Prop where
  typing : StopsExcluded (P := SourcePt) (R.started src start received) env .typing
  values : ValuesWellTyped (R.cells src) (R.started src start received) (R.functions src) (w.realization src) env
  statements : StatementsAreDefined (P := SourcePt) (R.started src start received) env
  guards : GuardsAreDefined (P := SourcePt) (R.started src start received) env

end

/-- Owed by #2253: the facts of an execution that launches a parallel group and
runs the members of every group in order, under what the safety theorem has of
it [PAR-1], where no call goes through a function parameter. -/
def InOrderGroupsGiveFacts : Prop :=
  ∀ (R : Reader) (src : SourceProgram) (permits : HostPermits) (env : Env) (start : EntryStart)
    (base : R.TrustedBase permits src env start) (w : Witness R),
    R.Accepts src → R.CallsDirect src → ChapterPremises w src env start base.entry.2.formed →
    RaceFreeRuns (R.started src start base.entry.2.formed) env →
    ¬ LaunchesNone (R.started src start base.entry.2.formed) env →
    (∀ m : Machine SourcePt, Reaches (R.started src start base.entry.2.formed) env
      (Machine.start (R.started src start base.entry.2.formed)) m → NoneTaken m) →
    LaunchedRunFacts w src env start base.entry.2.formed

/-- Owed by #2118: the facts of an execution in which some launch takes a site's
permission, under what the safety theorem has of it [PAR-1], where no call goes
through a function parameter. -/
def OverlappedGroupsGiveFacts : Prop :=
  ∀ (R : Reader) (src : SourceProgram) (permits : HostPermits) (env : Env) (start : EntryStart)
    (base : R.TrustedBase permits src env start) (w : Witness R),
    R.Accepts src → R.CallsDirect src → ChapterPremises w src env start base.entry.2.formed →
    RaceFreeRuns (R.started src start base.entry.2.formed) env →
    ¬ LaunchesNone (R.started src start base.entry.2.formed) env →
    (∃ m : Machine SourcePt, Reaches (R.started src start base.entry.2.formed) env
      (Machine.start (R.started src start base.entry.2.formed)) m ∧ MembersOverlapped m) →
    LaunchedRunFacts w src env start base.entry.2.formed

end Kernel
