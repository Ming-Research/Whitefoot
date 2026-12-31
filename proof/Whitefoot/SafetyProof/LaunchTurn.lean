module

public import Whitefoot.ConcurrencyProof.StandingFrames
public import Whitefoot.DescribeProof.LoopHeader
public import Whitefoot.SafetyProof.FirstHomes
public import Whitefoot.SafetyProof.LaunchHeader

/-! # The row that saves what a launch gives its members

Only the guard of a counted loop and the reference reads before a run go
on at a point that holds launch arguments. No other frame waits there,
and none owes a release there. The last change of a starter's record
before its launch is therefore the execution of one of these rows. -/

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
  {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- The types of the two endpoint reads at the turn that saved them. -/
def EndpointsTyped (code : Started SiteCode) (ms : Nat → Machine SourcePt) (j : Nat)
    (st : Strand SourcePt) (g : Frame SourcePt) : Prop :=
  ∀ site, code.code.siteAt g.point = some site → site.form ≠ .run →
  ∀ fn pi, code.code.base.source.fn? site.fn = some fn → posInfo fn site.first = some pi →
  ∀ n : Fin j, ∀ parent frame fs, (ms n.val).strand? st.id = some parent → parent.frames = frame :: fs →
    frame.point.fn = site.fn → frame.point.pos = site.first → frame.point.phase = 2 →
    UnsignedAt (ms n.val).store (parent.reached (Place.binding
      (homeIn frame.point.inside frame.act (loopBinder pi.stmt site.first)) (loopBinder pi.stmt site.first))) ∧
    UnsignedAt (ms n.val).store (parent.reached (Place.binding
      (homeIn frame.point.inside frame.act (hiddenName "upper" site.first)) (hiddenName "upper" site.first)))

end Kernel.MemberEntry
