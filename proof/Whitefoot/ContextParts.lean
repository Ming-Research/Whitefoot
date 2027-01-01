module

public import Whitefoot.LaunchViews
public import Whitefoot.SourceSites
public import Whitefoot.StopStatements

/-!
# What chapter 12's race statement takes, part by part (part L12)

`ChapterTwelveRaceFree` takes that an execution's own steps are faithful to
the views of its overlap sites (`StepsFaithful`) and that what the judges
separate is apart (`SeparationSound`). Each statement here is one part of
those two, about every machine one step from a reached machine whose trace
has no race: before the race that the statement excludes, and at its first
step. A site's view and what its places stand for are read at the site's
launch (`viewsAt`, `denotesAt`). `StepsFaithful.of_parts` puts the parts
together.

Two conditions here are on the reader of a program and not on its executions: its
sites are of the source's statements, each a run or a counted loop
(`SitesFormed`), and the view it gives of a site's place is one of the site's
form and accumulates the cells its launch lists (`ViewsHaveTheirMembers`).
`SourceLaunches.lean` proves from them, and from each access of a cell naming
the place listed (`CellsStandForThemselves`), that each launch fits its view. `SourceCopies.lean` has a third, on the names the
source and the reader's instances use and on the releases it gives
(`ReaderNames`), and proves from it and `RowsNameTheirPlaces` that no step
names a copy.
-/

@[expose] public section


namespace Kernel

section Parts

variable {C P Q : Type} [Code C P] (c : C) (env : Env)

/-- `K` holds of every machine one step from a machine of an execution whose
trace has no race. -/
def AfterRaceFree (K : Machine P → Prop) : Prop :=
  ∀ (m m' : Machine P) (src : StepSource), Reaches c env (Machine.start c) m → ¬ Race m.trace →
    stepAt c env m src = some m' → K m'

variable (J : Judges Q) (views : P → SiteView Q) (den : Machine P → Frame P → PlaceReading Q)

/-- What the judges separate at a site is apart in the places its view stands
for at the site's launch. -/
def LaunchesSeparate : Prop :=
  AfterRaceFree c env fun m => SeparationSound J (viewsAt c views m) (denotesAt c env den m)

/-- At launch a positioning word can overlap a listed write of another
member or the place it finds only inside frozen storage. Actual writes
and single binding cells have ordinary roots. -/
def LaunchWordsApart : Prop :=
  AfterRaceFree c env fun m => PositionReadsApart J (viewsAt c views m) (denotesAt c env den m)

/-- Each program access of a taken member is to its own storage, reads an
external immutable root, or has a listed cover (`FootAccess.Covers`), including
reads of words that select the view's places. -/
def MemberAccessesCovered : Prop :=
  AfterRaceFree c env fun m => CoveredIn (viewsAt c views m) (denotesAt c env den m) m

/-- Each launch has as many members as its view, more than one where it is
taken, and the cells its view accumulates. -/
def LaunchesFitTheirViews : Prop :=
  AfterRaceFree c env fun m => LaunchesFitIn c J (viewsAt c views m) (denotesAt c env den m) env m

/-- At `m`, each access a view tells as one of cell `i` of a launch names a
place that stands for the cell the launch lists under that number [PAR-4]. -/
def CellsStandIn (m : Machine P) : Prop :=
  ∀ (m₀ : Machine P) (st : Strand P) (f : Frame P)
      (members : List (P × List (String × Held))) (cells : List Cell) (next : P),
    PassesThrough c env m m₀ → AtSite c m₀ st f members cells next →
    ∀ (i : Nat) (cl : Cell), cells[i]? = some cl →
      ∀ (k : Nat) (u : FootAccess Q), u ∈ ((views f.point).member k).accesses → u.use.cell? = some i →
        ∃ q, u.place = some q ∧
          ∀ x, denotesAt c env den m f.origin (m₀.counts f.origin).sites k q x → x = cl.cell

/-- The cells of each launch stand for the places listed, after each step from
a trace without a race. The reader owes this correspondence (#762). -/
def CellsStandForThemselves : Prop :=
  AfterRaceFree c env fun m => CellsStandIn c env views den m

/-- The wait flag covers every waiting row below a member. -/
def MembersWaitAsTold : Prop :=
  AfterRaceFree c env fun m => WaitingRowsIn c (viewsAt c views m) env m

/-- An external word access is covered by the member's call boundary. -/
def WordCallsAreTold : Prop :=
  AfterRaceFree c env fun m => ∀ n, PassesThrough c env m n → wordCallsIn J (viewsAt c views m) n = true

/-- A member waits, and reads or claims a one-word cell of others, only where
its view says that it may. -/
def WaitsAreInTheView : Prop :=
  AfterRaceFree c env fun m => WaitsInViewIn c J (viewsAt c views m) env m

theorem WaitsAreInTheView.of_parts (rows : MembersWaitAsTold c env views)
    (words : WordCallsAreTold c env J views) : WaitsAreInTheView c env J views :=
  fun m n src reach free step => ⟨rows m n src reach free step, words m n src reach free step⟩

/-- Each row names places of its own frame, or places that what it reads
gives it. -/
def RowsNameTheirPlaces : Prop :=
  AfterRaceFree c env fun m : Machine P => RowsStayLocalIn c env m

/-- `D` reads each site launched on the way to `m` at a machine that launched
it. Which one it takes can differ from site to site. -/
def ReadAtLaunches (m : Machine P) (D : Denotes Q) : Prop :=
  ∀ o n, (∃ y : Machine P × Frame P, Launched c env m o n y.1 y.2) →
    ∃ y : Machine P × Frame P, Launched c env m o n y.1 y.2 ∧ D o n = den y.1 y.2

/-- Each frozen value that a step used by a borrow, with no read of its handle,
had a route of live handles from a binding or a state outside, and the views
of the taken sites around the step leave the holders of that same route alone.
This holds in whichever launching machine each site's places are read. -/
def RoutesLayered : Prop :=
  AfterRaceFree c env fun m => ∀ D : Denotes Q, ReadAtLaunches c env den m D →
    RowsKeptBy (FrozenBorrow.Order.Supported c env (viewsAt c views m) D m) c env m

/-- Each live object's count of handles is the number of handles held. -/
def HandlesAreCounted : Prop :=
  AfterRaceFree c env fun m : Machine P => ∀ m₀, PassesThrough c env m m₀ → HandlesCountedIn m₀

/-- A member's first frame makes a self-tail transfer only where its view may
leave the statement. -/
def FirstFramesMakeNoTail : Prop :=
  AfterRaceFree c env fun m => FirstFrameTailsIn c (viewsAt c views m) env m

/-- No row a strand runs names a member's copy of a cell, which only the
machine's redirection reaches [WAIT-2]. -/
def CopiesAreUnnamed : Prop :=
  AfterRaceFree c env fun m : Machine P => CopiesUnnamedIn c env m

theorem PlaceReading.same {a b : PlaceReading Q} (place : a.place = b.place) (words : a.words = b.words)
    (found : a.found = b.found) : a = b := by
  cases a
  cases b
  cases place
  cases words
  cases found
  rfl

/-- What a launched site's places stand for is read at one machine that
launched it. -/
theorem denotesAt_launched {c : C} {env : Env} {den : Machine P → Frame P → PlaceReading Q} {m : Machine P}
    {o : StrandId} {n : Nat} (h : ∃ y : Machine P × Frame P, Launched c env m o n y.1 y.2) :
    denotesAt c env den m o n = den h.choose.1 h.choose.2 := by
  apply PlaceReading.same
  · funext k p x
    exact propext ⟨fun ⟨_, v⟩ => v, fun v => ⟨h, v⟩⟩
  · funext k p x
    exact propext ⟨fun ⟨_, v⟩ => v, fun v => ⟨h, v⟩⟩
  · funext k p x w
    exact propext ⟨fun ⟨_, v⟩ => v, fun v => ⟨h, v⟩⟩

theorem denotesAt_reads (c : C) (env : Env) (den : Machine P → Frame P → PlaceReading Q) (m : Machine P) :
    ReadAtLaunches c env den m (denotesAt c env den m) :=
  fun _ _ h => ⟨h.choose, h.choose_spec, denotesAt_launched h⟩

/-- The parts give what chapter 12's race statement takes of an execution's
steps. -/
theorem StepsFaithful.of_parts {c : C} {env : Env} {J : Judges Q} {views : P → SiteView Q}
    {den : Machine P → Frame P → PlaceReading Q}
    (covered : MemberAccessesCovered c env views den) (positions : LaunchWordsApart c env J views den)
    (launches : LaunchesFitTheirViews c env J views den)
    (waits : WaitsAreInTheView c env J views) (places : RowsNameTheirPlaces (P := P) c env)
    (layered : RoutesLayered c env views den)
    (counted : HandlesAreCounted (P := P) c env) (tails : FirstFramesMakeNoTail c env views)
    (names : CopiesAreUnnamed (P := P) c env) :
    AfterRaceFree c env fun m => StepsFaithful c env J (viewsAt c views m) (denotesAt c env den m) m :=
  fun m m' src reach free step =>
    { covered := covered m m' src reach free step
      positions := positions m m' src reach free step
      sites := ⟨launches m m' src reach free step, waits m m' src reach free step⟩
      stayLocal := places m m' src reach free step
      layered := layered m m' src reach free step _ (denotesAt_reads c env den m')
      counted := counted m m' src reach free step
      firstFrame := tails m m' src reach free step
      names := names m m' src reach free step }

end Parts

/-! ## The reader's sites and their views -/

/-- Each site of a code is of statements of a function of the source, none of
which starts a context or is atomic, since either waits [WAIT-1]: a run has two statements or more, the first at a
position in a block, the launch makes an entry of each, and the last has a
normal successor, where the starter goes on; a counted loop is one, with a body
to enter. A context is joined at the end of the activation that starts it, or
at a read [WAIT-3], and a member's own activation would owe the join. -/
def SitesFormed (c : SiteCode) : Prop :=
  ∀ s ∈ c.sites, ∃ f, c.base.source.fn? s.fn = some f ∧
    (∀ m ∈ s.solo, ∀ p t, m.region <+: p → stmtAt f.body p = some t →
      (spawnBinding? t = none ∧ spawnStatement? t = none) ∧ t.stmt.prod ≠ "atomic_stmt") ∧
    match s.form with
    | .run => 2 ≤ s.count ∧ s.first ≠ [] ∧
        (∀ (inside : Option MemberAt) (act : ActId) (refs : List (String × Held)), ∀ p ∈ s.positions,
          ∃ e, siteMember c.base.params c.base.source s f inside act refs p = .ok e) ∧
        (s.positions.getLast?.bind (followingWith f.body)).isSome = true
    | _ => ∃ pi, posInfo f s.first = some pi ∧ pi.stmt.prod = "for_stmt" ∧
        (enterWith f.body s.first 0).isSome = true

/-- Even in order, a member must not take the enclosing function's
return edge, which can join contexts started outside the member. -/
def MembersStayInRegion (c : SiteCode) : Prop :=
  ∀ s ∈ c.sites, ∀ f, c.base.source.fn? s.fn = some f → ∀ m ∈ s.solo, m.leaves f = false

/-- Each waiting statement of a run is marked at its own index. A counted
loop has one source member for every dynamic iteration. -/
def ViewsTellWaits {Q : Type} (c : SiteCode) (views : SourcePt → SiteView Q) : Prop :=
  ∀ pt s, c.siteAt pt = some s → ∀ f, c.base.source.fn? s.fn = some f →
    ∀ (i : Nat) (m : SoloMember), s.solo[if s.form = .run then i else 0]? = some m →
    (MemberCtx.of c.base.params c.base.source f s.outer m).waits = true →
    ((views pt).member i).mayWait = true

/-- Whether a view is one of the site's form: a run's has one member for each
statement of the site, and a counted loop's is of its iteration, with the
certificate where the loop has one. -/
def SourceSite.HasView {Q : Type} (s : SourceSite) (v : SiteView Q) : Prop :=
  match s.form with
  | .run => ∃ ms, v = .run ms ∧ ms.length = s.count
  | .loop => ∃ it, v = .loop it
  | .certified => ∃ l, v = .certified l

/-- Whether the judges accumulate a cell in the way a site's own reading does:
both by a row, or both by a mark. -/
def CellBy.Agrees : CellBy → AccBy → Prop
  | .op _ _, .op _ => True
  | .mark _, .mark _ => True
  | _, _ => False

/-- The view a reader gives of the place where a site is launched is one of
the site's form, and the cells the judges accumulate in it are the ones the
row of the site lists (`SourceSite.launchCells`), by their numbers, each
accumulated in the same way [PAR-4]. -/
def ViewsHaveTheirMembers {Q : Type} (c : SiteCode) (J : Judges Q) (views : SourcePt → SiteView Q) : Prop :=
  ∀ (pt : SourcePt) (s : SourceSite), c.siteAt pt = some s →
    let cells := s.cells c.base.params c.base.source
    s.HasView (views pt) ∧ (∀ i, ((views pt).acc J i).isSome = decide (i < cells.length)) ∧
      ∀ i x, cells[i]? = some x → ∃ a, (views pt).acc J i = some a ∧ x.how.Agrees a

end Kernel
