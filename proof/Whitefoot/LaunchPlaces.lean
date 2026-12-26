import Whitefoot.ContextParts
import Whitefoot.Interfaces

/-!
# The places a view's place stands for at a launch (part L12)

`SeparationSound` takes what each place of a view stands for (`Denotes`). This
file gives the one reading the composition uses (`launchDenotes`): the view's
place is resolved at the point the site is launched from, by the state OWN-7's
judgment reads there, and selects its machine places in the store of the
launching machine, a last `next` or `last` standing for what the call may
reach (`Loc.duringCall`) [PAR-1, WIN-2], and selected entries of a map for
the map's numbers too, where their length is (`Sel.reach`) [REF-4]. `ContextPremises` states with it
both that each access of a member is covered and that what the judges separate
is apart.

`launchesSeparate` (`LaunchPlacesProof.lean`) proves the second from three
conditions on a reader and the executions of its code:

- `SeparatesAsOwn7`: where the judges separate two places of a site, OWN-7's
  judgment separates them at the point of its launch;
- `LaunchFactsHold`: at a launching machine the cells are lawful, the state's
  answers are true and the references are well formed;
- `WidenedApartHolds`: where two places of different roots are separated by
  the state's answer that they are apart, that answer is true of the paths
  `Loc.duringCall` gives too.

`launchWordsApart` proves from the same and `WritesSpareWords` that no place
one member writes overlaps a word another finds its places through.

That two places of different roots are apart is itself a statement of
non-overlap, whose ground is the function's effect row and what every caller
compared [STATE-6, EFF-5]. The conditions take it only of two locations that
the state's answer separates; what the steps of one root's places or the roots
themselves separate is proved.
-/

namespace Kernel

variable {P Q T : Type}

/-- What reads the views of a code's sites in the stores of its machines: the
view of each point; the state of OWN-7's judgment there; the location each
place of the view names there, if it resolves to one; and, at each machine and
frame, the values of the captured symbols and the targets of loop-header
summaries. -/
structure LaunchReading (P Q T : Type) where
  views : P → SiteView Q
  states : P → OverlapAt T
  loc : P → Q → Option (Loc T)
  val : Machine P → Frame P → Valuation
  targets : Machine P → Frame P → Nat × String → Option Sel

/-- Member `k` of a view accesses place `q`. -/
def SiteView.Lists (v : SiteView Q) (k : Nat) (q : Q) : Prop :=
  ∃ u ∈ (v.member k).accesses, u.place = some q

/-- The two paths OWN-7's judgment asks the state about where it compares two
locations of different roots: two paths whole, and against a loop-header
summary the known prefixes as far as both go (`separatedBefore`). -/
def comparedPaths : Loc T → Loc T → RPlace T × RPlace T
  | .path p, .path q => (p, q)
  | .path q, .cover a _ _ _ =>
    (a.take (min a.steps.length q.steps.length), q.take (min a.steps.length q.steps.length))
  | .cover a _ _ _, r =>
    (a.take (min a.steps.length r.known.steps.length), r.known.take (min a.steps.length r.known.steps.length))

variable [DecidableEq T]

/-- What OWN-7's judgment separates two locations by where neither their steps
nor their roots do: their roots differ and the state answers that they are
apart. -/
structure ApartAnswered (tc : TypeCells T) (pr : Query T → Bool) (l r : Loc T) : Prop where
  different : (comparedPaths l r).1.root ≠ (comparedPaths l r).2.root
  roots : rootsApartFor (comparedPaths l r).1 (comparedPaths l r).2 = false
  answer : pr (.apart (comparedPaths l r).1 (comparedPaths l r).2) = true

namespace LaunchReading

variable (r : LaunchReading P Q T) (m₀ : Machine P) (f : Frame P)

/-- A location stands in the launch's store: it meets its bounds and shapes,
and a loop-header summary has its target. -/
structure Stands (l : Loc T) : Prop where
  held : l.heldAt (r.states f.point).tc (r.val m₀ f) m₀.store f.act (r.targets m₀ f) = true
  target : l.targetHeld (r.states f.point).tc (r.val m₀ f) m₀.store f.act (r.targets m₀ f) = true

/-- A location selects machine place `x` in the launch's store, or `x` holds
the map's numbers beside the entries it selects (`Sel.reach`). -/
def Selects (l : Loc T) (x : Place) : Prop :=
  ∃ sel, l.select (r.states f.point).tc (r.val m₀ f) m₀.store f.act (r.targets m₀ f) = some sel ∧ x ∈ sel.reach

/-- A question of the state is true in the launch's store. -/
def Holds (q : Query T) : Prop :=
  q.holds (r.states f.point).tc (r.val m₀ f) m₀.store f.act = true

end LaunchReading

/-- What place `q` of a view stands for, for member `k`, at machine `m₀`,
whose frame `f` launches the site: the machine places the location `q` names
at the launch's point selects in `m₀`'s store (`Selects`), with a last `next` as `free`
and a last `last` as `filled` (`Loc.duringCall`), where the member lists `q`
and the location stands there. Its words are those of `Loc.positionReads`, of
a location that selects something there. -/
def launchDenotes (r : LaunchReading P Q T) : Machine P → Frame P → PlaceReading Q := fun m₀ f =>
  { place := fun k q x => (r.views f.point).Lists k q ∧
      ∃ l, r.loc f.point q = some l ∧ r.Stands m₀ f l.duringCall ∧ r.Selects m₀ f l.duringCall x
    words := fun k q w => (r.views f.point).Lists k q ∧
      ∃ l, r.loc f.point q = some l ∧ r.Stands m₀ f l.duringCall ∧
        (∃ sel, l.duringCall.select (r.states f.point).tc (r.val m₀ f) m₀.store f.act (r.targets m₀ f) = some sel) ∧
        ∃ wl ∈ l.duringCall.positionReads (r.states f.point).tc, r.Selects m₀ f wl w }

/-- No place the view of the site `f` launches writes is a word that a place
of the view is found through, or lies under one: a program writes no `head`,
`cap` or boundary, for a path through a measure is read only, whether its
steps show the measure or a reference parameter names it [TYPE-2, EFF-1]. It
asks this of the places and not of the steps, since a parameter's root does
not show what its caller passed. A write over the whole storage is another
matter: the judgment refuses it beside a read below the storage
(`launchWordsApart`). -/
def WritesSpareWordsAt (r : LaunchReading P Q T) (m₀ : Machine P) (f : Frame P) : Prop :=
  ∀ k k' p q w y, (launchDenotes r m₀ f).words k p w → launchDenotes r m₀ f k' q y →
    (∃ v ∈ ((r.views f.point).member k').accesses, v.own = false ∧ v.place = some q ∧ v.use.writes = true) →
    w.covers y = false

/-- Two members of the view at `pt` access places that name `l` and `l'`
there, and the judges separate the two places. -/
def LaunchReading.Separated (r : LaunchReading P Q T) (J : Judges Q) (pt : P) (l l' : Loc T) : Prop :=
  ∃ k k' p q, k ≠ k' ∧ (r.views pt).Lists k p ∧ (r.views pt).Lists k' q ∧ J.separate p q = .proved ∧
    r.loc pt p = some l ∧ r.loc pt q = some l'

/-- Where the judges separate two places at a point, OWN-7's judgment
separates the locations they name there. -/
def SeparatesAt (J : Judges Q) (r : LaunchReading P Q T) (pt : P) : Prop :=
  ∀ l l', r.Separated J pt l l' → judgeLoc (r.states pt).tc (r.states pt).pr l l' = .disjoint

/-- `SeparatesAt` at each point a source's code launches a site from. -/
def SeparatesAsOwn7 (c : SiteCode) (J : Judges Q) (r : LaunchReading SourcePt Q T) : Prop :=
  ∀ (pt : SourcePt) (s : SourceSite), c.siteAt pt = some s → pt.caller = none → SeparatesAt J r pt

/-- What the state at a launch says is true at the launching machine `m₀`.

- `cells`: the types' cells are lawful.
- `answers`: each question the state proves is true, but for whether two
  places are apart, which `apart` states.
- `apart`: two locations of the site that stand there and are separated by the
  state's answer that they are apart are apart. The answer says nothing of a
  path that does not meet its bounds.
- `references`: the references the store holds are well formed. -/
structure LaunchFactsHoldAt (J : Judges Q) (r : LaunchReading P Q T) (m₀ : Machine P) (f : Frame P) : Prop where
  cells : LawfulCells (r.states f.point).tc
  answers : ∀ q : Query T, q.isApart = false → (r.states f.point).pr q = true → r.Holds m₀ f q
  apart : ∀ l l', r.Separated J f.point l l' → ApartAnswered (r.states f.point).tc (r.states f.point).pr l l' →
    r.Stands m₀ f l.duringCall → r.Stands m₀ f l'.duringCall →
    r.Holds m₀ f (.apart (comparedPaths l l').1 (comparedPaths l l').2)
  references : heldWellFormed m₀.store f.act = true

/-- Two locations of a site that stand at its launch, and are separated by the
state's answer that they are apart, are apart as the calls reach them too
(`Loc.duringCall`), where that is another pair of paths. A caller compared the
paths the row names [EFF-5], `a.next` and `b[i]` say; that `a.free` is apart
from `b[i]` as well takes that `i` is below the length of the window `a`
names. -/
def WidenedApartHoldsAt (J : Judges Q) (r : LaunchReading P Q T) (m₀ : Machine P) (f : Frame P) : Prop :=
  ∀ l l', r.Separated J f.point l l' → ApartAnswered (r.states f.point).tc (r.states f.point).pr l l' →
    comparedPaths l.duringCall l'.duringCall ≠ comparedPaths l l' →
    r.Stands m₀ f l.duringCall → r.Stands m₀ f l'.duringCall →
    r.Holds m₀ f (.apart (comparedPaths l.duringCall l'.duringCall).1 (comparedPaths l.duringCall l'.duringCall).2)

section
variable {C : Type} [Code C P] (c : C) (env : Env)

/-- An execution reaches machine `m₀` with no race on the way, and its next
step may launch a site by frame `f`. -/
structure LaunchingAt (m₀ : Machine P) (f : Frame P) : Prop where
  reached : Reaches c env (Machine.start c) m₀
  raceFree : ¬ Race m₀.trace
  site : ∃ st members cells next, AtSite c m₀ st f members cells next

/-- `LaunchFactsHoldAt` at each launching machine. It speaks of that machine
only: it takes nothing of another machine of the execution, and not that the
execution's later steps have no race. -/
def LaunchFactsHold (J : Judges Q) (r : LaunchReading P Q T) : Prop :=
  ∀ m₀ f, LaunchingAt c env m₀ f → LaunchFactsHoldAt J r m₀ f

/-- `WritesSpareWordsAt` at each launching machine. -/
def WritesSpareWords (r : LaunchReading P Q T) : Prop :=
  ∀ m₀ f, LaunchingAt c env m₀ f → WritesSpareWordsAt r m₀ f

/-- `WidenedApartHoldsAt` at each launching machine. -/
def WidenedApartHolds (J : Judges Q) (r : LaunchReading P Q T) : Prop :=
  ∀ m₀ f, LaunchingAt c env m₀ f → WidenedApartHoldsAt J r m₀ f

end

end Kernel
