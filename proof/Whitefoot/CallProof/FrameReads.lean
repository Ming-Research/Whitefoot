module

public import Whitefoot.ArgumentPaths
public import Whitefoot.CallProof.FrameSelections
public import Whitefoot.CalleeRoles

/-! # The owners of a source frame's roots [REF-1, PAR-1]

What a function was passed stays with the activation that reached the
outermost site, which is the one each member's statement is read in.
A rebound parameter does not change that. A variable has the owner that
the member's own table gives its name.
-/

@[expose] public section


namespace Kernel.CallProof.FrameNames

open DescribeProof.MemberStacks

/-- The reading of a source's points. Nothing on the machine changes. -/
@[reducible] def reading : RootReading SourcePt where
  act pt own
    | .refParam _ => PointReading.act pt own
    | x => (ofFrame { point := pt, act := own, origin := [] }).owner x
  saved pt own := PointReading.act pt own
  saved_eq _ _ _ := rfl

/-- A launch gives each member the starter's passed references, whether it
runs the member in order or on a strand of its own. -/
theorem saved_launched {g h : Frame SourcePt} (role : CalleeRows.Wraps g.readAct h.point) :
    reading.saved h.point h.act = reading.saved g.point g.act := by
  obtain ⟨_, _, entry⟩ := role
  exact readAct_of_some entry

/-- Outside a member every root is read in the frame's own activation. -/
theorem reading_ordinary (g : Frame SourcePt) (plain : g.point.callAct? = none)
    (outside : g.point.inside = none) (x : SRoot) : reading.act g.point g.act x = g.act := by
  have alone : g.point.memberOf = none := by
    rw [memberOf_uncalled plain, outside]
    rfl
  cases x with
  | refParam _ => exact readAct_of_none alone
  | binding _ => exact owner_ordinary g plain outside _
  | constant _ => exact owner_ordinary g plain outside _
  | state _ => exact owner_ordinary g plain outside _

#print axioms saved_launched
#print axioms reading_ordinary

end Kernel.CallProof.FrameNames
