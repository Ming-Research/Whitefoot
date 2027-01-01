module

public import Whitefoot.CallProof.HandBackHomes
public import Whitefoot.FormedRows

/-! # Sites whose members hand back no reference

The judgment gives no view to a member that binds a reference which outlives it
(`MemberCtx.bindsReference`), so it permits no site with one. The check here
asks this of the names a launch gives a member to hand back. Where it holds, no
step writes back a reference of a member.
-/

@[expose] public section


namespace Kernel

/-- Whether a member at a region is given no name to hand back, by the scope of
either form of launch. -/
def SourceFn.handsNothing (f : SourceFn) (region : SPos) : Bool :=
  (posInfo f region).all (fun pi => (boundRefs f region pi.here).isEmpty) &&
    (region.getLast? != some 0 || (posInfo f region.dropLast).all fun pi => (boundRefs f region pi.header).isEmpty)

/-- Whether no member of a site of the code is given a name to hand back. -/
def SiteCode.handsNothing (c : SiteCode) : Bool :=
  c.sites.all fun s => (c.base.source.fn? s.fn).all fun f => s.solo.all fun m => f.handsNothing m.region

namespace CallProof.HandBackNone

theorem names {c : SiteCode} (checked : c.handsNothing = true) {w : MemberAt} (member : c.hasMember w = true)
    {f : SourceFn} (fn : c.base.source.fn? w.fn = some f) {outside : List String}
    (scope : HandBackHomes.LaunchScope f w.region outside) : boundRefs f w.region outside = [] := by
  obtain ⟨s, hs, name, m, hm, region⟩ := FormedRows.member_region member
  have site := List.all_eq_true.mp checked s hs
  simp only [name, fn, Option.all_some] at site
  have both : f.handsNothing m.region = true := List.all_eq_true.mp site m hm
  rw [region] at both
  obtain ⟨here, loop⟩ := Bool.and_eq_true_iff.mp both
  rcases scope with ⟨pi, info, rfl⟩ | ⟨q, pi, at_, info, rfl⟩
  · rw [info] at here
    exact List.isEmpty_iff.mp here
  · have last : (q ++ [0]).getLast? = some 0 := by simp
    have drop : (q ++ [0]).dropLast = q := by simp
    rw [at_, last, drop, info] at loop
    rw [at_]
    rcases Bool.or_eq_true_iff.mp loop with no | yes
    · exact absurd no (by decide)
    · exact List.isEmpty_iff.mp yes

variable {T : Type} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt} {ms : Nat → Machine SourcePt}
  {t n : Nat} {ty : SourceTyping} {s : StrandId} {x : ActId} {a : Access}

/-- No access of an execution is a member's handing back of a reference. -/
theorem noHandBack (inputs : CalleeRows.Inputs c ty) (checked : c.code.handsNothing = true) (run : RunTo c env ms t)
    (ends : ∀ s st fr name, RunningFrame c env (ms t) s st fr →
      r.memberEnd fr.point = some name → c.code.memberEnd fr.point = some name) :
    ¬ PassedHandBack c r env ms t n s x a := by
  intro back
  have occurrence := back
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, dest⟩ := occurrence
  obtain ⟨_, _, w, f, outside, _, _, _, _, placed, fn, bound, scope, mem, _⟩ :=
    HandBackHomes.receiverInitial inputs run
      (fun _ _ _ _ _ _ _ _ _ _ _ h => HandBackHomes.identifyEnd ends h) back dest
  rw [bound, names checked placed fn scope] at mem
  cases mem

#print axioms noHandBack

end CallProof.HandBackNone

end Kernel
