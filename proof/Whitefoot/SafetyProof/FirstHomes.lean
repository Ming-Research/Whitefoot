module

public import Whitefoot.SafetyProof.LaunchHomes
public import Whitefoot.SafetyProof.SourceFirst

/-! # The enclosing homes that a member's first step uses -/

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}

/-- An object that the first row creates or shares goes to a home that
stands as its member is launched. -/
theorem enclosingHomes (w : Witness R) (accepted : R.Accepts src)
    (rows : RowPremises w src env start received) (formed : SitesFormed (R.code src)) :
    EnclosingHomes w src start received env m b y k :=
  fun _ c _ => launchHomes (CalleeRows.inputs rows accepted.contexts formed) c.run c.launch

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.enclosingHomes

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey} {w : Witness R}

/-- An assignment to a whole name has a live destination even when the
right side has consumed its old contents. Follow the selected frame's
home table before applying the child's own redirects. -/
theorem FirstCut.bindingWrite {dest : Place} {v : Held} {next : Row SourcePt}
    (c : FirstCut w src start received env m b y k (.write dest v next))
    (accepted : R.Accepts src) (rows : RowPremises w src env start received)
    (formed : SitesFormed (R.code src))
    (target : ∃ x, dest = Place.binding c.f.act x ∨ ∃ z : MemberAt,
      c.f.point.caller = some (.member z) ∧ dest = Place.binding (z.home c.f.act x) x) :
    CutOperands R src c.child c.f c.t (.write dest v next) := by
  have homes := launchHomes (CalleeRows.inputs rows accepted.contexts formed) c.run c.launch
  obtain ⟨_, _, _, ready⟩ := c.launch.running
  have prior := liveRedirects c.launch.begins.begins.running.1 ready.lookup ready.active
  have external : ExternalLive c.t c.child dest := by
    have batch := c.batch
    have lookup := c.lookup
    have path := c.path
    rw [← c.post] at batch lookup path
    exact launchDestination c.launch batch formed lookup c.frames path target homes prior
  have whole : ∃ a x, c.child.reached dest = Place.binding a x := by
    rcases target with ⟨x, localEq | ⟨z, _, outerEq⟩⟩
    · rw [localEq]
      exact c.edge.wholeBinding c.lookup c.f.act x
    · rw [outerEq]
      exact c.edge.wholeBinding c.lookup (z.home c.f.act x) x
  obtain ⟨a,x,eq⟩ := whole
  have live : a ∈ c.t.acts := by
    by_cases own : a = (c.child.id, 0)
    · rw [own]
      exact c.edge.activeChild c.lookup c.path
    · exact external a x eq own
  rw [CutOperands, eq]
  refine ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨FirstAccess.binding_there live x, rfl⟩, rfl⟩, ?_⟩
  suffices ∀ h, FitsWrite c.t (Place.binding a x) h from this v
  intro h
  cases h <;> rfl

#print axioms FirstCut.bindingWrite
end Kernel.MemberEntry
