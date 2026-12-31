module

public import Whitefoot.ArgumentPaths
public import Whitefoot.LaunchPlaces
public import Whitefoot.ViewsAgree

/-!
# What the members of an overlapped run leave each other [PAR-1, EFF-5]

A step under one member of a run whose permission was taken keeps the paths
passed for an activation under another (`SiblingsKeepArguments`). This file
states what that is proved from, for any code: the judgment that permitted the
run, read at the point of its launch (`RunsViewedAt`, `LaunchesJudgedTrulyAt`),
and what the view of the run lists of each member (`MembersListedAt`). Each
speaks of the machines of one execution up to a turn.

A member is one call statement. Its call node contributes the accesses of the
callee's row with the actual paths put in, and the view lists those that a
reference parameter of the enclosing function names, at a location that reads
in the launch's store as the member's own path does (`Loc.ReadsAs`). What a
contract reads is no access of the view, so the statement speaks of the
parameters the callee's row names (`ParamKept`).
-/

@[expose] public section


namespace Kernel

variable {T K C P Q : Type}

/-- Two resolved places read alike under two valuations: one root, steps of the
same shapes, and positions of the same values. -/
def RPlace.ReadsAs (v w : Valuation) (p q : RPlace T) : Prop :=
  p.root = q.root ∧ SameShapes p.steps q.steps ∧ SamePositions v w p.steps q.steps

/-- Two locations read alike under two valuations and two readings of the
loop-header summaries' targets. In every store in which their root selects the
same, they select the same. -/
def Loc.ReadsAs (v w : Valuation) (tg tg' : Nat × String → Option Sel) : Loc T → Loc T → Prop
  | .path p, .path q => p.ReadsAs v w q
  | .cover a t s _, .cover a' t' s' _ =>
    a.ReadsAs v w a' ∧ tg t = tg' t' ∧ SameShapes s s' ∧ SamePositions v w s s'
  | _, _ => False

/-- The step of frame `g` at turn `j` began strand `y`, a member with key `key`
of a run whose permission was taken. -/
structure MemberBegins [Code C P] (c : C) (env : Env) (ms : Nat → Machine P) (n j : Nat) (s : StrandId)
    (st : Strand P) (g : Frame P) (y : StrandId) (key : MemberKey) : Prop where
  lt : j < n
  begins : BeginsAt c env (ms j) s st g (ms (j + 1)) (y, 0)
  listed : (y, key) ∈ (ms (j + 1)).members
  taken : key.taken = true

/-- Owed by the reading of a program's sites (#762): where a running frame at a
node launches a run whose permission is taken, the view of its point is that
of a run of statements, one for each member launched, and the state the views
are judged in is the node's, with the answers of the function's row. -/
def RunsViewedAt [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (R : RunReading P Q T) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (g : Frame P) (members : List (P × List (String × Held))) (cells : List Cell)
    (next : P) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T),
    RunningFrame c env m s st g → AtSite c m st g members cells next →
    env.overlap g.origin (m.counts g.origin).sites = true → AtNode prog r g.point fn i f b →
    (∃ xs, R.views g.point = .run xs ∧ xs.length = members.length) ∧
    R.states g.point = (r.states fn i).withRow f.boundary

/-- Where a running frame launches a run whose permission is taken, each pair
of locations that the judges separate, and OWN-7's judgment with them
(`RunReading.SeparatesAt`), is separated by answers of the state's and the row's that are
true at the machine (`SeparatedByTrue`). It is `CallsJudgedTrulyAt` for the
judgment of a site: #1967 owes it of a machine at which no permission was
taken (`NoneTaken`), and #2118 of every machine of an execution that took
one. -/
def LaunchesJudgedTrulyAt [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (J : Judges Q) (R : RunReading P Q T) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (g : Frame P) (members : List (P × List (String × Held))) (cells : List Cell)
    (next : P) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T) (l l' : Loc T),
    RunningFrame c env m s st g → AtSite c m st g members cells next →
    env.overlap g.origin (m.counts g.origin).sites = true → AtNode prog r g.point fn i f b →
    R.Separated J g.point l l' →
    judgeLoc (r.states fn i).tc ((r.states fn i).withRow f.boundary).pr l l' = .disjoint →
    SeparatedByTrue (r.states fn i).tc ((r.states fn i).withRow f.boundary).pr (r.val m g) m.store g.act l l'

/-- Owed by the reading of a program (#762) [PAR-1]: each access that a node of
a member's own frame contributes under a reference parameter is one the view
of the run lists for the member, outside the storage the member creates and of
no accumulated cell, which is a binding, a write as a write, at a place whose
location at the launch reads as the access's path does at the node
(`Loc.ReadsAs`). -/
def MembersListedAt [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (R : RunReading P Q T) (ms : Nat → Machine P) (n : Nat) : Prop :=
  ∀ (j t : Nat) (s₀ s : StrandId) (st₀ st : Strand P) (g fr : Frame P) (y : StrandId) (key : MemberKey)
    (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T) (x : PathAccess) (z : String) (l : Loc T),
    MemberBegins c env ms n j s₀ st₀ g y key → j < t → t ≤ n → RunningFrame c env (ms t) s st fr →
    fr.act = (y, 0) → AtNode prog r fr.point fn i f b → x ∈ nodeContributes prog b i →
    x.path.root = .refParam z → (r.states fn i).resolve x.path = some l →
    ∃ u ∈ ((R.views g.point).member key.index).accesses, ∃ q l', u.own = false ∧ u.use.cell? = none ∧
      (x.write = true → u.use.writes = true) ∧ u.place = some q ∧ R.loc g.point q = some l' ∧
      l.ReadsAs (r.val (ms t) fr) (r.val (ms j) g) (r.targets (ms t) fr) (r.targets (ms j) g) l'

/-- Owed by the reading of a program (#762) [PAR-1, WAIT-2]: a member of a run
is one call statement, so its own frame begins an activation only at a call
node, and launches no run of its own. The function it calls may. -/
def MembersCallAt [Code C P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) (ms : Nat → Machine P)
    (n : Nat) : Prop :=
  ∀ (j t : Nat) (s₀ s : StrandId) (st₀ st : Strand P) (g fr : Frame P) (y : StrandId) (key : MemberKey)
    (act : ActId) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T),
    MemberBegins c env ms n j s₀ st₀ g y key → t < n → BeginsAt c env (ms t) s st fr (ms (t + 1)) act →
    fr.act = (y, 0) → AtNode prog r fr.point fn i f b → (b.node i).callSite? ≠ none

/-- Owed by the reading of a program (#762) [SHARE-2, WAIT-1]: a function with a
state open at a node its entry reaches waits. A state's `opened` lists the
atomic statements of the whole function, and an atomic statement is a waiting
step. Where the node is one of chapter 7's it follows from the agreement of the
two views (`CallProof.opensWait_of_views`). -/
def OpensOnlyWhereWaiting (prog : Prog T K) (r : Realization T P) : Prop :=
  ∀ (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T) (a : String), prog.fn? fn = some f → f.body = some b →
    i ∈ reachableVertices b → (r.states fn i).openedNames.contains a = true → f.boundary.waits = true

/-- Owed by the reading of a program (#762) [WAIT-1, PAR-1]: where a member's
own frame calls a function that waits, the view of the run says of the member
that it may wait, and lists another member beside it. -/
def MembersWaitAsViewedAt [Code C P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P)
    (R : RunReading P Q T) (ms : Nat → Machine P) (n : Nat) : Prop :=
  ∀ (j t : Nat) (s₀ s : StrandId) (st₀ st : Strand P) (g fr : Frame P) (y : StrandId) (key : MemberKey)
    (act : ActId) (fn : String) (i : Nat) (f callee : Fn T K) (b : BodyView T) (site : CallSite),
    MemberBegins c env ms n j s₀ st₀ g y key → t < n → BeginsAt c env (ms t) s st fr (ms (t + 1)) act →
    fr.act = (y, 0) → AtNode prog r fr.point fn i f b → (b.node i).callSite? = some site →
    prog.fn? site.callee = some callee → callee.boundary.waits = true →
    (∃ xs, R.views g.point = .run xs ∧ 2 ≤ xs.length) ∧ ((R.views g.point).member key.index).mayWait = true

/-- No activation begun below a member of a run whose permission was taken runs
a node at which its function has a state open [SHARE-2, WAIT-1, PAR-1]. An
atomic statement is a waiting step, and a member that contains one has no
permission, whatever the others do (`Member.barred`). It says nothing of the
member's own frame, which stands in the function that launched the run and may
open a state elsewhere. `CallProof.calleesOpenNoState` proves it. -/
def CalleesOpenNoStateAt [Code C P] (c : C) (env : Env) (r : Realization T P) (ms : Nat → Machine P) (n : Nat) :
    Prop :=
  ∀ (j t : Nat) (s₀ s : StrandId) (st₀ st : Strand P) (g fr : Frame P) (y : StrandId) (key : MemberKey)
    (fn : String) (i : Nat) (a : String), MemberBegins c env ms n j s₀ st₀ g y key → t ≤ n →
    RunningFrame c env (ms t) s st fr → BegunFrom c env ms n (y, 0) fr.act → fr.act ≠ (y, 0) →
    r.site fr.point = some (fn, i) → (r.states fn i).openedNames.contains a = false

/-- Owed by #2118, which changes how a member's frame reads what its starter
holds [SHARE-2, PAR-1]: no path that a node of a member's own frame contributes
starts at a state. A group inside an atomic statement whose member names the
opened state does not meet it: the member's activation holds no such binding,
so the path selects nothing there. -/
def MembersPassNoStateAt [DecidableEq T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (ms : Nat → Machine P) (n : Nat) : Prop :=
  ∀ (j t : Nat) (s₀ s : StrandId) (st₀ st : Strand P) (g fr : Frame P) (y : StrandId) (key : MemberKey)
    (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T) (x : PathAccess) (a : String),
    MemberBegins c env ms n j s₀ st₀ g y key → t ≤ n → RunningFrame c env (ms t) s st fr → fr.act = (y, 0) →
    AtNode prog r fr.point fn i f b → x ∈ nodeContributes prog b i → x.path.root ≠ .state a

/-- What a reading `R` of a program's sites gives of an execution up to its
turn `n`, for judges `J`: each launch of a run whose permission is taken was
judged on grounds that hold there, and the view of the run lists what its
members do. -/
structure RunsReadBy [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (J : Judges Q) (R : RunReading P Q T) (ms : Nat → Machine P) (n : Nat) (needed : Nat → Prop) : Prop where
  viewed : ∀ j, j < n → RunsViewedAt c env prog r R (ms j)
  separates : ∀ j s st g members cells next, j < n → RunningFrame c env (ms j) s st g →
    AtSite c (ms j) st g members cells next → env.overlap g.origin ((ms j).counts g.origin).sites = true →
    R.SeparatesAt J g.point
  judged : ∀ j, needed j → LaunchesJudgedTrulyAt c env prog r J R (ms j)
  listed : MembersListedAt c env prog r R ms n
  calls : MembersCallAt c env prog r ms n
  waits : MembersWaitAsViewedAt c env prog r R ms n
  opens : OpensOnlyWhereWaiting prog r
  passes : MembersPassNoStateAt c env prog r ms n

abbrev RunsRead [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (J : Judges Q) (R : RunReading P Q T) (ms : Nat → Machine P) (n : Nat) :=
  RunsReadBy c env prog r J R ms n (fun j => j < n)

end Kernel
