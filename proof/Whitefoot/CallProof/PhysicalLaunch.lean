module

public import Whitefoot.PhysicalReading
public import Whitefoot.SourceLaunches
public import Whitefoot.ConcurrencyProof.StrandOrigins

/-! # The redirects and active cell numbers of a launch [PAR-4] -/

@[expose] public section


namespace Kernel.CallProof

variable {Q : Type} {c : Started SiteCode} {env : Env}
  {m : Machine SourcePt} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}

def cellCount (c : Started SiteCode) (pt : SourcePt) : Nat :=
  ((c.code.siteAt pt).map fun site => (site.cells c.code.base.params c.code.base.source).length).getD 0

theorem cellCount_at (site : AtSite c m st g members cells next) :
    cellCount c g.point = cells.length := by
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  obtain ⟨s, here, _, eq, _⟩ := SiteCode.launch_row (c := c.code) row
  simp [cellCount, here, eq, SourceSite.launchCells]

/-- In-order members can have a frame origin different from the
strand id. Read the strand containing this frame. -/
noncomputable def starterRedirect (m : Machine SourcePt) (g : Frame SourcePt) :
    List (CellPlaces × Place) := by
  classical
  exact if h : ∃ z : Strand SourcePt, m.strand? z.id = some z ∧ g ∈ z.frames
    then h.choose.redirect else []

theorem starterRedirect_at (reach : Reaches c env (Machine.start c) m)
    (site : AtSite c m st g members cells next) : starterRedirect m g = st.redirect := by
  obtain ⟨look, _, _, ⟨fs, frames⟩, _⟩ := site
  have mem : g ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  have exists_ : ∃ z : Strand SourcePt, m.strand? z.id = some z ∧ g ∈ z.frames := ⟨st, look, mem⟩
  rw [starterRedirect, dite_eq_left exists_]
  obtain ⟨get, inside⟩ := exists_.choose_spec
  have id := (StrandOrigins.frameOwner reach get inside).unique
    (StrandOrigins.frameOwner reach look mem) ⟨_, get⟩ ⟨_, look⟩
  have eq : exists_.choose = st := Option.some.inj (get.symm.trans ((congrArg m.strand? id).trans look))
  exact congrArg Strand.redirect eq

noncomputable def physical (c : Started SiteCode) (views : SourcePt → SiteView Q)
    (den : Machine SourcePt → Frame SourcePt → PlaceReading Q) :=
  Physical.atLaunch views (cellCount c) starterRedirect den

/-- Even for a site reached but not yet launched, any chosen launch
at that origin and number has the same active cell indices. -/
theorem physical_cells {views : SourcePt → SiteView Q}
    {den : Machine SourcePt → Frame SourcePt → PlaceReading Q}
    (h : CellsStandIn c env views den m) :
    CellsStandIn c env views (physical c views den) m := by
  intro start actor f entries cs pc path site i cl at_ k u mem use
  obtain ⟨q, place, selects⟩ := h start actor f entries cs pc path site i cl at_ k u mem use
  refine ⟨q, place, ?_⟩
  rintro x ⟨launch, image⟩
  have same := LaunchViews.sitePoint_atSite (c := c) (siteCode_sitesAnyStore c.code) path.2 path.1 site
  have point := Option.some.inj ((LaunchViews.launched_point launch.choose_spec).symm.trans same)
  have active : i < cellCount c launch.choose.2.point := by
    rw [point, cellCount_at site]
    exact (List.getElem?_eq_some_iff.mp at_).1
  apply selects x
  exact ⟨launch, Physical.cell (v := views launch.choose.2.point) (u := u) active
    (by rw [point]; exact mem) place use image⟩

end Kernel.CallProof
