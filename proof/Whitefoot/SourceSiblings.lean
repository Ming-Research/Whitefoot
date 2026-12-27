import Whitefoot.SiblingStatements
import Whitefoot.SourceLaunches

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

namespace Kernel

variable {T K Q : Type}

/-- A run launched from a point of a source's code has the view of its
statements, and the state of the node there. -/
theorem runsViewedAt [DecidableEq T] [TypeSys T] [ContractReads K] {c : Started SiteCode} {env : Env} {prog : Prog T K}
    {r : Realization T SourcePt} {J : Judges Q} {R : RunReading SourcePt Q T} {m : Machine SourcePt}
    (read : ViewsHaveTheirMembers c.code J R.views)
    (runs : ∀ pt s fn i f b, c.code.siteAt pt = some s → AtNode prog r pt fn i f b → s.form = .run)
    (states : ∀ pt s fn i f b, c.code.siteAt pt = some s → AtNode prog r pt fn i f b →
      R.states pt = (r.states fn i).withRow f.boundary) :
    RunsViewedAt c env prog r J R m := by
  intro _ st g members cells next fn i f b _ site _ node
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  obtain ⟨s, here, ⟨_, _, entries⟩, _⟩ := SiteCode.launch_row (c := c.code) row
  have form := runs g.point s fn i f b here node
  obtain ⟨viewed, plain⟩ := read g.point s here
  unfold SourceSite.HasView at viewed
  simp only [form] at viewed entries
  obtain ⟨xs, view, length⟩ := viewed
  refine ⟨⟨xs, view, ?_, fun cell => ?_⟩, states g.point s fn i f b here node⟩
  · rw [length, mapM_ok_length entries]
    simp [SourceSite.positions]
  · have noCell := plain cell
    rw [view] at noCell
    exact noCell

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
