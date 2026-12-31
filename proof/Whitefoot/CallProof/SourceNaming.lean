module

public import Whitefoot.CallProof.FrameHomes
public import Whitefoot.CalleeRoles

/-! # The names of a source frame [REF-1, PAR-1]

What a function was passed stays with the activation that reached the
outermost site, which is the one a member's statement is read in
(`PointReading.act`). A rebound parameter does not change that. Any other
name has the owner that the member's own table gives it (`homeIn`). A call that
is a member of its own evaluates its operands as the caller's statement, so
every name there is the caller's.
-/

@[expose] public section


namespace Kernel.CallProof

namespace SourceNaming

open DescribeProof.MemberStacks

/-- The activation whose binding name `x` of a point's code stands for. -/
def home (pt : SourcePt) (act : ActId) (x : String) : ActId :=
  match pt.callAct? with
  | some caller => caller
  | none => if isEntryName x then PointReading.act pt act else homeIn pt.inside act x

theorem home_entry (pt : SourcePt) (act : ActId) (x : String) :
    home pt act (entryName x) = PointReading.act pt act := by
  unfold home
  cases called : pt.callAct? with
  | none => rw [ite_eq_left (ov_isEntryName x)]
  | some a =>
    show a = pt.callAct?.getD _
    rw [called]
    rfl

/-- The reading of a source's points. Nothing on the machine changes. -/
@[reducible] def naming : FrameNaming SourcePt where
  home := home
  saved pt act := PointReading.act pt act
  root pt act := swapOwner act (home pt act)
  view pt act s := s.renamed (swapOwner act (home pt act))
  sel pt act := MemberSelections.renamed (swapOwner act (home pt act))
  targets pt act tg t := (tg t).map (MemberSelections.renamed (swapOwner act (home pt act)))
  saved_eq := home_entry
  root_eq _ _ := rfl
  view_eq _ _ _ := rfl
  sel_eq _ _ := rfl
  targets_eq _ _ _ _ := rfl

variable {g h : Frame SourcePt}

/-- Outside a member every name is the frame's own. -/
theorem ordinary (plain : g.point.callAct? = none) (outside : g.point.inside = none) (x : String) :
    home g.point g.act x = g.act := by
  have saved : PointReading.act g.point g.act = g.act := by
    show g.point.callAct?.getD ((g.point.inside.map (·.base)).getD g.act) = g.act
    rw [plain, outside]
    rfl
  unfold home
  simp [plain, outside, saved, homeIn]

private theorem seen_lookup (inside : Option MemberAt) (a : ActId) (x : String)
    (names : List String) (mem : x ∈ names) :
    (seenNames inside a names).lookup x = some (homeIn inside a x) := by
  induction names with
  | nil => cases mem
  | cons n ns ih =>
    by_cases eq : x = n
    · subst n
      simp [seenNames]
    · have tail := ih ((List.mem_cons.mp mem).resolve_left eq)
      have miss : (x == n) = false := beq_false_of_ne eq
      simpa [seenNames, List.lookup, miss] using tail

/-- A name declared outside a member uses the installed table. -/
theorem inherited {w : MemberAt} {names : List String} {x : String} (var : isEntryName x = false)
    (parent : g.point.callAct? = none) (child : h.point.callAct? = none)
    (inside : h.point.inside = some w) (seen : w.seen = seenNames g.point.inside g.act names)
    (mem : x ∈ names) (outside : w.keeps x = false) :
    home h.point h.act x = home g.point g.act x := by
  simp [home, var, parent, child, inside, homeIn, MemberAt.home, outside, seen,
    seen_lookup g.point.inside g.act x names mem]

theorem kept {w : MemberAt} {x : String} (var : isEntryName x = false) (plain : g.point.callAct? = none)
    (inside : g.point.inside = some w) (local_ : w.keeps x = true) : home g.point g.act x = g.act := by
  simp [home, var, plain, inside, homeIn, MemberAt.home, local_]

/-- A launch gives each member the starter's passed references, whether it
runs the member in order or on a strand of its own. -/
theorem saved_launched (role : CalleeRows.Wraps g.readAct h.point) : h.readAct = g.readAct := by
  obtain ⟨_, _, entry⟩ := role
  exact readAct_of_some entry

#print axioms ordinary
#print axioms inherited
#print axioms saved_launched

end SourceNaming

end Kernel.CallProof
