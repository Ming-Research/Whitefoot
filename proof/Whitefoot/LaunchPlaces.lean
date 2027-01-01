module

public import Whitefoot.ContextParts
public import Whitefoot.Interfaces
public import Whitefoot.SideSymbols

/-!
# The places a view's place stands for at a launch (part L12)

`SeparationSound` takes what each place of a view stands for (`Denotes`). This
file gives the one reading the composition uses (`launchDenotes`), in two
parts. The containers of a place, an array say, are selected in the store of
the launching machine, a last `next` or `last` standing for what a call may
reach (`Loc.duringCall`) [PAR-1, WIN-2], and selected entries of a map for the
map's numbers too, where their length is (`Sel.reach`) [REF-4]. The offsets of
the place have the values `LaunchReading.value` gives. One that the member
evaluates has the value it has in the member's own run from the launch: the
binder of its iteration and what it computes from it have no value at the
launch [PAR-2]. One that the formation of an outer reference fixed has the value
that reference holds at the launch [REF-1]. A member that is a call computes
none, so its places are read at the launch alone (`launchDenotes_ofLaunch`).
`ContextPremises` states with this reading both that each access of a member is
covered and that what the judges separate is apart.

Two members may name one offset and give it two values, so the judgment
compares their places with each side's symbols renamed (`side`), under one
valuation made of the two (`joined`). A reader may give a symbol of each of two
places one name, where the values the two capture are one [OWN-7]: the
valuation has to agree with each side on the symbols of its own place only.

`launchesSeparate` (`LaunchPlacesProof.lean`) proves the second from three
conditions on a reader and the executions of its code, for a run of statements,
a counted loop and one with a certificate alike:

- `SeparatesAsOwn7`: where the judges separate two places of a site, OWN-7's
  judgment separates them by the answers to its questions there;
- `LaunchFactsHold`: at a launching machine the cells are lawful, those
  answers are true of the values two members give, and the references are well
  formed;
- `WidenedApartHolds`: where two places of different roots are separated by
  the answer that they are apart, that answer is true of the paths
  `Loc.duringCall` gives too.

`launchWordsApart` proves from the same and `WritesSpareWords` that no place
one member writes overlaps a word another finds its places through.

That two places of different roots are apart is itself a statement of
non-overlap, whose ground is the function's effect row and what every caller
compared [STATE-6, EFF-5]. The conditions take it only of two locations that
the answer separates; what the steps of one root's places or the roots
themselves separate is proved.
-/

@[expose] public section


namespace Kernel

variable {P Q T : Type}

/-- What reads the views of a code's sites in the stores of its machines.

- `views`: the view of each point.
- `cells`: the types' cells OWN-7's judgment reads there.
- `answers`: what the derivation answers to the judgment's questions about two
  places of two members, from what holds where both accesses are made [PAR-1]:
  with no certificate's relations, or with those of its steps, the first place
  then the lower iteration's [PAR-3].
- `never`: for two places at a point, under a certificate's relations where some
  are given, whether what the members establish says that no two of them make
  both accesses [PAR-1].
- `loc`: the location each place of the view names there, if it resolves to
  one.
- `value`: the values the captured symbols may have where member `k`, run
  alone from the launch, accesses a place of its view: those the member reads
  itself, and those an outer reference holds at the launch. An access inside a
  loop of the member is made at several.
- `side` and `joined`: for two places, the renaming of the first one's symbols
  (`false`) and of the second's, and the one valuation that gives each its own.
- `targets`: the targets of loop-header summaries.
- `store` and `place`: the launching machine's store with its roots named as
  the launching frame names them, and the machine place a place of that store
  is. A place names its root's binding and no activation, and a frame that is a
  member of an outer site launches a site whose places name bindings of the
  activations that reached the outer one. `keeps` and `covers`: two places
  apart in the store read so are apart in the machine, and one over another is
  over it there. -/
structure LaunchReading (P Q T : Type) where
  views : P → SiteView Q
  cells : P → TypeCells T
  answers : P → Option (List Stated) → Q → Q → Query T → Bool
  never : P → Option (List Stated) → Q → Q → Bool
  loc : P → Q → Option (Loc T)
  value : Machine P → Frame P → Nat → Q → Valuation → Prop
  side : Q → Q → Bool → Sym → Sym
  joined : Q → Q → Valuation → Valuation → Valuation
  targets : Machine P → Frame P → Nat × String → Option Sel
  store : Machine P → Frame P → Store
  place : P → ActId → Place → Place
  frozen : ∀ pt act x, (place pt act x).root.isFrozen = x.root.isFrozen
  keeps : ∀ pt act x y, (place pt act x).overlaps (place pt act y) = true → x.overlaps y = true
  covers : ∀ pt act x y, x.covers y = true → (place pt act x).covers (place pt act y) = true

/-- The reading of views whose members compute no offset, as calls do: every
symbol has the value the launching machine gives it, whichever member reads
it, and the state at the launch answers the questions. -/
def LaunchReading.ofLaunch (views : P → SiteView Q) (states : P → OverlapAt T) (loc : P → Q → Option (Loc T))
    (val : Machine P → Frame P → Valuation) (targets : Machine P → Frame P → Nat × String → Option Sel) :
    LaunchReading P Q T where
  views := views
  cells pt := (states pt).tc
  answers pt _ _ _ := (states pt).pr
  never _ _ _ _ := false
  loc := loc
  value m₀ f _ _ v := v = val m₀ f
  side _ _ _ := id
  joined _ _ v _ := v
  targets := targets
  store m _ := m.store
  place _ _ x := x
  frozen _ _ _ := rfl
  keeps _ _ _ _ h := h
  covers _ _ _ _ h := h

/-- What reads the views of a code whose members are calls: the view of each
point; the state of OWN-7's judgment there; the location each place of the view
names there, if it resolves to one; and, at each machine and frame, the values
of the captured symbols and the targets of loop-header summaries. A call's
operands are evaluated in the launching activation, so a member has no values of
its own. -/
structure RunReading (P Q T : Type) where
  views : P → SiteView Q
  states : P → OverlapAt T
  loc : P → Q → Option (Loc T)
  val : Machine P → Frame P → Valuation
  targets : Machine P → Frame P → Nat × String → Option Sel

/-- A reading of calls as one of any members. -/
def RunReading.launch (r : RunReading P Q T) : LaunchReading P Q T :=
  .ofLaunch r.views r.states r.loc r.val r.targets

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

/-- Final separation alone loses the address of a handle on the
way to a frozen value. Keep both directions of clearance at the same
joined valuation, including for a pair widened by the call. -/
def LaunchApart (tc : TypeCells T) (v : Valuation) (s : Store) (act : ActId)
    (ps : RPlace T × RPlace T) : Prop :=
  (Query.apart ps.1 ps.2).holds tc v s act = true ∧
  ∀ x y, concretize tc v s act ps.1 = some x → concretize tc v s act ps.2 = some y →
    (∀ k z, concretize tc v s act (ps.1.take k) = some z → y.clears z) ∧
    (∀ k z, concretize tc v s act (ps.2.take k) = some z → x.clears z)

/-- What OWN-7's judgment separates two locations by where neither their steps
nor their roots do: their roots differ and the state answers that they are
apart. -/
structure ApartAnswered (tc : TypeCells T) (pr : Query T → Bool) (l r : Loc T) : Prop where
  different : (comparedPaths l r).1.root ≠ (comparedPaths l r).2.root
  roots : rootsApartFor (comparedPaths l r).1 (comparedPaths l r).2 = false
  answer : pr (.apart (comparedPaths l r).1 (comparedPaths l r).2) = true

namespace LaunchReading

variable (r : LaunchReading P Q T) (m₀ : Machine P) (f : Frame P)

/-- A location stands in the launch's store under some values of its symbols:
it meets its bounds and shapes, and a loop-header summary has its target. -/
structure Stands (v : Valuation) (l : Loc T) : Prop where
  held : l.heldAt (r.cells f.point) v (r.store m₀ f) f.act (r.targets m₀ f) = true
  target : l.targetHeld (r.cells f.point) v (r.store m₀ f) f.act (r.targets m₀ f) = true

/-- A location selects machine place `x` in the launch's store, or `x` holds
the map's numbers beside the entries it selects (`Sel.reach`), each as the
machine names it (`place`). -/
def Selects (v : Valuation) (l : Loc T) (x : Place) : Prop :=
  ∃ sel, l.select (r.cells f.point) v (r.store m₀ f) f.act (r.targets m₀ f) = some sel ∧
    ∃ y ∈ sel.reach, x = r.place f.point f.act y

/-- A location selects something in the launch's store, and machine place `w` is
a word that is read to find it (`Loc.positionReads`). -/
def Reads (v : Valuation) (l : Loc T) (w : Place) : Prop :=
  (∃ sel, l.select (r.cells f.point) v (r.store m₀ f) f.act (r.targets m₀ f) = some sel) ∧
    ∃ wl ∈ l.positionReads (r.cells f.point), r.Selects m₀ f v wl w

/-- A question of the judgment is true in the launch's store. -/
def Holds (v : Valuation) (q : Query T) : Prop :=
  q.holds (r.cells f.point) v (r.store m₀ f) f.act = true

end LaunchReading

/-- What place `q` of a view stands for, for member `k`, at machine `m₀`,
whose frame `f` launches the site: the machine places the location `q` names
at the launch's point selects in `m₀`'s store (`Selects`), with a last `next` as
`free` and a last `last` as `filled` (`Loc.duringCall`), its symbols having
values that `LaunchReading.value` gives them for that member. The member lists
`q`, and the location stands there. Its words are those of
`Loc.positionReads` at such values, of a location that selects something there
(`Reads`), and a word finds the places it selects at the same ones. -/
def launchDenotes (r : LaunchReading P Q T) : Machine P → Frame P → PlaceReading Q := fun m₀ f =>
  { place := fun k q x => (r.views f.point).Lists k q ∧
      ∃ l v, r.loc f.point q = some l ∧ r.value m₀ f k q v ∧ r.Stands m₀ f v l.duringCall ∧
        r.Selects m₀ f v l.duringCall x
    words := fun k q w => (r.views f.point).Lists k q ∧
      ∃ l v, r.loc f.point q = some l ∧ r.value m₀ f k q v ∧ r.Stands m₀ f v l.duringCall ∧
        r.Reads m₀ f v l.duringCall w
    found := fun k q x w => (r.views f.point).Lists k q ∧
      ∃ l v, r.loc f.point q = some l ∧ r.value m₀ f k q v ∧ r.Stands m₀ f v l.duringCall ∧
        r.Selects m₀ f v l.duringCall x ∧ r.Reads m₀ f v l.duringCall w }

/-- Where members compute no offset, a view's place stands for what it selects
in the launch's store under the launch's own values. -/
theorem launchDenotes_ofLaunch {views : P → SiteView Q} {states : P → OverlapAt T} {loc : P → Q → Option (Loc T)}
    {val : Machine P → Frame P → Valuation} {targets : Machine P → Frame P → Nat × String → Option Sel}
    {m₀ : Machine P} {f : Frame P} {k : Nat} {q : Q} {x : Place} :
    let r := LaunchReading.ofLaunch views states loc val targets
    launchDenotes r m₀ f k q x ↔ (views f.point).Lists k q ∧ ∃ l, loc f.point q = some l ∧
      r.Stands m₀ f (val m₀ f) l.duringCall ∧ r.Selects m₀ f (val m₀ f) l.duringCall x := by
  constructor
  · rintro ⟨lists, l, v, el, rfl, stands, selects⟩
    exact ⟨lists, l, el, stands, selects⟩
  · rintro ⟨lists, l, el, stands, selects⟩
    exact ⟨lists, l, _, el, rfl, stands, selects⟩

/-- No place the view of the site `f` launches lists selects in the value of a
frozen object. A write apart from what such a place selects need not spare the
handle it was reached through. #2121 proves of these places that the other
members' writes clear every prefix they resolve through, and removes this
condition. -/
def ListsOrdinaryAt (r : LaunchReading P Q T) (m₀ : Machine P) (f : Frame P) : Prop :=
  ∀ k q l v x, (r.views f.point).Lists k q → r.loc f.point q = some l → r.value m₀ f k q v →
    r.Stands m₀ f v l.duringCall →
    l.duringCall.select (r.cells f.point) v (r.store m₀ f) f.act (r.targets m₀ f) = some x → x.inFrozen = false

/-- No place the view of the site `f` launches writes is a word that a place
of the view is found through, or lies under one: a program writes no `head`,
`cap` or boundary, for a path through a measure is read only, whether its
steps show the measure or a reference parameter names it [TYPE-2, EFF-1]. It
asks this of the places and not of the steps, since a parameter's root does
not show what its caller passed. A write over the whole storage is another
matter: the judgment refuses it beside a read below the storage
(`launchWordsApart`). The last part is `ListsOrdinaryAt`. -/
def WritesSpareWordsAt (r : LaunchReading P Q T) (m₀ : Machine P) (f : Frame P) : Prop :=
  (∀ k k' p q w y, (launchDenotes r m₀ f).words k p w → launchDenotes r m₀ f k' q y →
    (∃ v ∈ ((r.views f.point).member k').accesses, v.own = false ∧ v.place = some q ∧ v.use.writes = true) →
    w.covers y = false) ∧
  ListsOrdinaryAt r m₀ f

/-- What the judges are asked of place `p` of member `k` and place `q` of
member `k'` and prove: that the two are disjoint, or, with the relations of a
certificate's steps, that they are where `k` is the lower iteration
(`SeparationSound`). -/
def LaunchReading.Asked (r : LaunchReading P Q T) (J : Judges Q) (pt : P) (k k' : Nat) (p q : Q) :
    Option (List Stated) → Prop
  | none => J.separate p q = .proved
  | some rels => k < k' ∧ ∃ l b, r.views pt = .certified l ∧ judgeProofSteps (J.steps l) b l.steps = .ok rels ∧
      J.separateWith rels p q = .proved

/-- Members `k` and `k'` of the view at `pt` access places that name `l` and
`l'` there, and the judges separate the two places. -/
structure LaunchReading.Pair (r : LaunchReading P Q T) (J : Judges Q) (pt : P) (k k' : Nat) (p q : Q)
    (ask : Option (List Stated)) (l l' : Loc T) : Prop where
  different : k ≠ k'
  first : (r.views pt).Lists k p
  second : (r.views pt).Lists k' q
  asked : r.Asked J pt k k' p q ask
  firstLoc : r.loc pt p = some l
  secondLoc : r.loc pt q = some l'

/-- Where the judges separate two places at a point, OWN-7's judgment
separates the locations they name there, each side's symbols its own, or the two
accesses are answered never both made. -/
def SeparatesAt (J : Judges Q) (r : LaunchReading P Q T) (pt : P) : Prop :=
  ∀ k k' p q ask l l', r.Pair J pt k k' p q ask l l' →
    r.never pt ask p q = true ∨
      judgeLoc (r.cells pt) (r.answers pt ask p q) (l.mapSyms (r.side p q false)) (l'.mapSyms (r.side p q true)) = .disjoint

/-- Two members of the view at `pt` access places that name `l` and `l'`
there, and the judges separate the two places. -/
def RunReading.Separated (r : RunReading P Q T) (J : Judges Q) (pt : P) (l l' : Loc T) : Prop :=
  ∃ k k' p q, k ≠ k' ∧ (r.views pt).Lists k p ∧ (r.views pt).Lists k' q ∧ J.separate p q = .proved ∧
    r.loc pt p = some l ∧ r.loc pt q = some l'

/-- `SeparatesAt` of a reading of calls: the state at the launch judges the two
locations as they are named there. -/
def RunReading.SeparatesAt (r : RunReading P Q T) (J : Judges Q) (pt : P) : Prop :=
  ∀ l l', r.Separated J pt l l' → judgeLoc (r.states pt).tc (r.states pt).pr l l' = .disjoint

theorem RunReading.separatesAt_of {r : RunReading P Q T} {J : Judges Q} {pt : P}
    (h : Kernel.SeparatesAt J r.launch pt) : r.SeparatesAt J pt := by
  rintro l l' ⟨k, k', p, q, different, first, second, separate, named, named'⟩
  have judged : judgeLoc (r.states pt).tc (r.states pt).pr (l.mapSyms id) (l'.mapSyms id) = .disjoint :=
    (h k k' p q none l l' ⟨different, first, second, separate, named, named'⟩).resolve_left Bool.false_ne_true
  rwa [Loc.mapSyms_id, Loc.mapSyms_id] at judged

/-- `SeparatesAt` at each point a source's code launches a site from. -/
def SeparatesAsOwn7 (c : SiteCode) (J : Judges Q) (r : LaunchReading SourcePt Q T) : Prop :=
  ∀ (pt : SourcePt) (s : SourceSite), c.siteAt pt = some s → SeparatesAt J r pt

/-- Two members launched by frame `f` of machine `m₀` access the places of a
pair the judges separate, where their symbols have the values `v` and `v'`. -/
def LaunchReading.Compared (r : LaunchReading P Q T) (J : Judges Q) (m₀ : Machine P) (f : Frame P) (p q : Q)
    (ask : Option (List Stated)) (l l' : Loc T) (v v' : Valuation) : Prop :=
  ∃ k k', r.Pair J f.point k k' p q ask l l' ∧ r.value m₀ f k p v ∧ r.value m₀ f k' q v'

/-- What is taken at a launching machine `m₀` of the answers there.

- `cells`: the types' cells are lawful.
- `joins`: the joined valuation gives the symbols of each of two compared
  locations the values its side has.
- `answers`: each question answered yes of the places of two members is true
  of the values both have where they make the accesses, but for whether two
  places are apart, which `apart` states.
- `made`: two accesses that two members do make are not answered never both
  made.
- `apart`: two locations of the site that stand there and are separated by the
  answer that they are apart are apart. The answer says nothing of a path that
  does not meet its bounds.
- `references`: the references the store holds are well formed. -/
structure LaunchFactsHoldAt (J : Judges Q) (r : LaunchReading P Q T) (m₀ : Machine P) (f : Frame P) : Prop where
  cells : LawfulCells (r.cells f.point)
  joins : ∀ p q ask l l' v v', r.Compared J m₀ f p q ask l l' v v' →
    (∀ s ∈ l.syms, r.joined p q v v' (r.side p q false s) = v s) ∧
      ∀ s ∈ l'.syms, r.joined p q v v' (r.side p q true s) = v' s
  answers : ∀ p q ask l l' v v', r.Compared J m₀ f p q ask l l' v v' →
    ∀ x : Query T, x.isApart = false → r.answers f.point ask p q x = true → r.Holds m₀ f (r.joined p q v v') x
  made : ∀ p q ask l l' v v', r.Compared J m₀ f p q ask l l' v v' → r.never f.point ask p q = false
  apart : ∀ p q ask l l' v v', r.Compared J m₀ f p q ask l l' v v' →
    let a := l.mapSyms (r.side p q false)
    let b := l'.mapSyms (r.side p q true)
    ApartAnswered (r.cells f.point) (r.answers f.point ask p q) a b →
    r.Stands m₀ f v l.duringCall → r.Stands m₀ f v' l'.duringCall →
    r.Holds m₀ f (r.joined p q v v') (.apart (comparedPaths a b).1 (comparedPaths a b).2)
  references : heldWellFormed (r.store m₀ f) f.act = true

/-- Two locations of a site that stand at its launch, and are separated by the
answer that they are apart, are apart as the calls reach them too
(`Loc.duringCall`), where that is another pair of paths. A caller compared the
paths the row names [EFF-5], `a.next` and `b[i]` say; that `a.free` is apart
from `b[i]` as well takes that `i` is below the length of the window `a`
names. -/
def WidenedApartHoldsAt (J : Judges Q) (r : LaunchReading P Q T) (m₀ : Machine P) (f : Frame P) : Prop :=
  ∀ p q ask l l' v v', r.Compared J m₀ f p q ask l l' v v' →
    let a := l.mapSyms (r.side p q false)
    let b := l'.mapSyms (r.side p q true)
    ApartAnswered (r.cells f.point) (r.answers f.point ask p q) a b →
    comparedPaths a.duringCall b.duringCall ≠ comparedPaths a b →
    r.Stands m₀ f v l.duringCall → r.Stands m₀ f v' l'.duringCall →
    r.Holds m₀ f (r.joined p q v v')
      (.apart (comparedPaths a.duringCall b.duringCall).1 (comparedPaths a.duringCall b.duringCall).2)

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
