module

public import Whitefoot.SourceArguments
public import Whitefoot.SiblingStatements
public import Whitefoot.SourceLaunches

/-!
# The runs of a source's code, for its members' premises [PAR-1]

For the code of a source with sites (`SiteCode`), whatever its entry receives,
the conditions its reader's views and judges meet already
(`ViewsHaveTheirMembers`, `SeparatesAsOwn7`) give two of the premises on an
overlapped run (`RunsRead`): `runsViewedAt` and `separatesAt_launch`. The first
takes two conditions more: that a node the reading gives where a site is
launched is of a run, and that the state the reader gives a launch is that of
the node there.
-/

@[expose] public section


namespace Kernel

variable {T K Q : Type}

/-- A whole call statement, including a call into a supplied implementation.
The dispatch depends on the source even when the member runs its own rows. -/
def SiteCode.wholeCall (c : SiteCode) (fn : String) (stmt : Tree) : Bool :=
  stmt.prod == "expr_stmt" && stmt.kids.head?.any fun child =>
    callsFunction c.base.params c.base.source fn (.node "expr" [child])

/-- The statement at this actual launch and index, or an iteration. -/
inductive SourceMember (c : SiteCode) (g : Frame SourcePt) (members : List (SourcePt × List (String × Held)))
    (i : Nat) (hi : i < members.length) : Bool → Prop where
  | iteration (s : SourceSite) (here : c.siteAt g.point = some s) (loop : s.form ≠ .run) :
      SourceMember c g members i hi false
  | statement (s : SourceSite) (here : c.siteAt g.point = some s) (form : s.form = .run)
      (f : SourceFn) (fn : c.base.source.fn? s.fn = some f) (k : i < s.positions.length)
      (pi : PosInfo) (info : posInfo f s.positions[i] = some pi)
      (entry : SiteCode.Entered c s f g.point.inside g.act g.point.refs s.positions[i] members[i]) :
      SourceMember c g members i hi (c.wholeCall s.fn pi.stmt)

theorem sourceMemberAt {c : Started SiteCode} {m : Machine SourcePt} {st : Strand SourcePt} {g : Frame SourcePt}
    {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (site : AtSite c m st g members cells next) {i : Nat} (hi : i < members.length) :
    ∃ call, SourceMember c.code g members i hi call := by
  obtain ⟨_, _, _, _, store, events, row⟩ := site
  obtain ⟨s, here, _⟩ := SiteCode.launch_row (c := c.code) row
  by_cases form : s.form = .run
  · obtain ⟨_, _, _, _, ⟨f, fn, len, each⟩, _⟩ :=
      sourceSiteArguments c.code g.point s g.act st.reach m.store store [] events members cells next here form row
    have k : i < s.positions.length := len ▸ hi
    have entry := each i hi k
    obtain ⟨pi, info⟩ := entry.statement
    exact ⟨_, .statement s here form f fn k pi info entry⟩
  · exact ⟨false, .iteration s here form⟩

theorem SourceMember.unique {c : SiteCode} {g : Frame SourcePt} {members : List (SourcePt × List (String × Held))}
    {i : Nat} {hi : i < members.length} {a b : Bool}
    (x : SourceMember c g members i hi a) (y : SourceMember c g members i hi b) : a = b := by
  cases x with
  | iteration s here loop =>
    cases y with
    | iteration => rfl
    | statement t there form =>
      obtain rfl := Option.some.inj (here.symm.trans there)
      exact absurd form loop
  | statement s here form f fn k pi info =>
    cases y with
    | iteration t there loop =>
      obtain rfl := Option.some.inj (here.symm.trans there)
      exact absurd form loop
    | statement t there _ f' fn' _ pi' info' =>
      obtain rfl := Option.some.inj (here.symm.trans there)
      obtain rfl := Option.some.inj (fn.symm.trans fn')
      obtain rfl := Option.some.inj (info.symm.trans info')
      rfl

/-- The view at one run, independently of the form of every other site. -/
theorem runViewAt {c : Started SiteCode} {J : Judges Q} {R : RunReading SourcePt Q T}
    {m : Machine SourcePt} {st : Strand SourcePt} {g : Frame SourcePt}
    {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (read : ViewsHaveTheirMembers c.code J R.views)
    (site : AtSite c m st g members cells next)
    (formAt : ∀ s, c.code.siteAt g.point = some s → s.form = .run) :
    ∃ xs, R.views g.point = .run xs ∧ xs.length = members.length ∧
      ∀ cell, (J.accOf .statements xs cell).isSome = decide (cell < cells.length) := by
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  obtain ⟨s, here, ⟨_, _, entries⟩, listed, _⟩ := SiteCode.launch_row (c := c.code) row
  have form := formAt s here
  obtain ⟨viewed, count, _⟩ := read g.point s here
  unfold SourceSite.HasView at viewed
  simp only [form] at viewed entries
  obtain ⟨xs, view, length⟩ := viewed
  refine ⟨xs, view, ?_, fun cell => ?_⟩
  · rw [length, mapM_ok_length entries]
    simp [SourceSite.positions]
  · have atCell := count cell
    rw [view] at atCell
    simpa [SiteView.acc, listed, SourceSite.launchCells] using atCell

/-- A run launched from a point of a source's code has the view of its
statements, and the state of the node there. -/
theorem runsViewedAt [DecidableEq T] [TypeSys T] [ContractReads K] {c : Started SiteCode} {env : Env} {prog : Prog T K}
    {r : Realization T SourcePt} {J : Judges Q} {R : RunReading SourcePt Q T} {m : Machine SourcePt}
    (read : ViewsHaveTheirMembers c.code J R.views)
    (runs : ∀ pt s fn i f b, c.code.siteAt pt = some s → AtNode prog r pt fn i f b → s.form = .run)
    (states : ∀ pt s fn i f b, c.code.siteAt pt = some s → AtNode prog r pt fn i f b →
      R.states pt = (r.states fn i).withRow f.boundary) :
    RunsViewedAt c env prog r R m := by
  intro _ st g members cells next fn i f b _ site _ node
  obtain ⟨_, _, row⟩ := site.2.2.2.2
  obtain ⟨s, here, _⟩ := SiteCode.launch_row (c := c.code) row
  obtain ⟨xs, view, count, _⟩ := runViewAt (R := R) read site (fun s h => runs g.point s fn i f b h node)
  exact ⟨⟨xs, view, count⟩, states g.point s fn i f b here node⟩

/-- What the judges separate at a launch of a source's code, OWN-7's judgment
separates there. -/
theorem separatesAt_launch [DecidableEq T] {c : Started SiteCode} {J : Judges Q} {R : RunReading SourcePt Q T}
    (own7 : SeparatesAsOwn7 c.code J R.launch) {m : Machine SourcePt} {st : Strand SourcePt} {g : Frame SourcePt}
    {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (site : AtSite c m st g members cells next) : R.SeparatesAt J g.point := by
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  obtain ⟨s, here, _⟩ := SiteCode.launch_row (c := c.code) row
  exact RunReading.separatesAt_of (own7 g.point s here)

end Kernel
