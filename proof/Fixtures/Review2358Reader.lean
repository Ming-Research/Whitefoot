import Whitefoot.ReadProgram.Released
import Whitefoot.SafetyProof.SourceFirst
import Fixtures.MemberLaunch

namespace Probe.Review2358Reader
open Kernel Kernel.MemberEntry
local instance : DecidableEq Ty := Ty.decEq

/-- Actual successful parallel readings already supply both binding roots,
    without identifying the abstract reader's type cell table. -/
theorem readRoots {g : ReadProgram.Given} {program : SourceProgram} {r : ReadProgram.Parallel}
    (read : ReadProgram.readParallel g program = .ok r) :
    ReleaseRoots r.code.base.params := by
  obtain ⟨tc,eq⟩ := ReadProgram.Laws.releases read
  rw [eq]
  exact bodyReleases r.calls.points.bodies tc rfl rfl

/-- A creation cut with a local destination needs no evidence that an
    activation exists. The later proof of writability is separate. -/
example {R : Reader} {src : SourceProgram} {child : Strand SourcePt} {f : Frame SourcePt}
    {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {next : SourcePt}
    {dest : Place} {x : String} (target : child.reached dest = Place.binding (child.id,0) x) :
    CutOperands R src child f {} (.finish (.create kind walk value dest next)) ∧
    ¬ ({} : Store).placeExists (child.reached dest) = true := by
  constructor
  · intro a name hit different
    have eq : Root.binding (child.id,0) x = .binding a name := congrArg Place.root (target.symm.trans hit)
    exact (different (Root.binding.inj eq).1.symm).elim
  · rw [target]
    intro eq
    cases eq

/-- The host condition can use any lookup with the right host name,
    independently of its caller, offset, waits flag or end flag. -/
theorem anyLookup {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey} {w : Witness R}
    (decls : DeclarationsAgree R src)
    (host : HostAtFinish w src start received env m b y k)
    {fn args dest ps q}
    (c : FirstCut w src start received env m b y k (.finish (.host fn args false dest ps q)))
    {caller offset target writes ends}
    (_found : (R.params src).target caller offset = some target)
    (kind : target.kind = .host fn writes ends)
    {sig ty written d} (declared : R.declaration src target.name = some (sig,ty,written))
    (_state : (R.stateParams src).declared target.name = some d)
    (agrees : DeclarationAgrees R src target sig ty written d) :
    ∃ params targets, HostPassed (R.setting src) sig args ps params targets ∧
      HostSlots (R.setting src) c.child (c.child.reached dest) ty targets c.t := by
  obtain ⟨u,i,t,wr,ed,look,h,pass⟩ := host _ _ _ _ _ c
  obtain ⟨s,v,z,d',a,b',ok⟩ := decls u i t look
  have same := (ok.host fn wr ed h).1.symm.trans (agrees.host fn writes ends kind).1
  have res := pass s v z d' a b' ok
  rw [same] at a
  cases Option.some.inj (a.symm.trans declared)
  exact res

end Probe.Review2358Reader
