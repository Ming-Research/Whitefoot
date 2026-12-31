import Whitefoot.FirstCase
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

/-- After resolving the executed site, the passed values and slots
    transfer to another declaration of the same host name. -/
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
  obtain ⟨i,t,wr,look,h,_,pass⟩ := host _ _ _ _ _ c
  obtain ⟨s,v,z,d',a,b',ok⟩ := decls c.f.point.fn i t look.lookup
  have same := (ok.host fn wr false h).1.symm.trans (agrees.host fn writes ends kind).1
  have res := pass s v z d' a b' ok
  rw [same] at a
  cases Option.some.inj (a.symm.trans declared)
  exact res

end Probe.Review2358Reader

namespace Probe.Review2358Reader
open Kernel Kernel.MemberEntry

/-- A second occurrence of the same name at another offset cannot
supply the callback's lookup, even if the targets are identical. -/
theorem uniqueSite {prm src pt i j x y} (a : HostSite prm src pt i x)
    (b : HostSite prm src pt j y) : i = j ∧ x = y := by
  obtain ⟨f,p,e,k,args,t,fn,pos,expr,kids,inst,tok,rfl⟩ := a
  obtain ⟨g,q,u,l,bs,v,gn,loc,other,children,second,token,rfl⟩ := b
  cases Option.some.inj (fn.symm.trans gn)
  cases Option.some.inj (pos.symm.trans loc)
  cases Option.some.inj (expr.symm.trans other)
  cases kids.symm.trans children
  cases Option.some.inj (inst.symm.trans second)
  cases Option.some.inj (tok.symm.trans token)
  exact ⟨rfl,rfl⟩

end Probe.Review2358Reader

namespace Probe.Review2358Reader
open Kernel Kernel.MemberEntry

def target : CallTarget :=
  {name := "tell", params := [], copy := true, kind := .host "tell" [] false}

def params : RowParams := { firstCaseParams with
  callee := fun _ _ => .external "tell"
  target := fun _ _ => some target }

def token (i : Nat) : Tok := ⟨.lower,"tell",i,i+4⟩
def call (i : Nat) : Tree := .node "call" [.node "callee" [.leaf (token i)]]
def caller : SourceFn := {
  name := "caller", params := [], results := [],
  body := [.node "return_stmt" [.node "expr" [call 7], .node "expr" [call 19]]]}
def calls : Source := {aliases := [], fns := [caller]}
def point (phase : Nat) : SourcePt := {fn := "caller",pos := [0],phase}

/-- Both lookups succeed for the same declaration. Only the callee
at the selected stage is the site of this host control. -/
theorem stages :
    HostSite params calls (point 0) 7 target ∧ HostSite params calls (point 22) 19 target ∧
    ¬ HostSite params calls (point 0) 19 target ∧ ¬ HostSite params calls (point 22) 7 target := by
  have first : HostSite params calls (point 0) 7 target :=
    ⟨caller,_,.node "expr" [call 7],_,[],token 7,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have second : HostSite params calls (point 22) 19 target :=
    ⟨caller,_,.node "expr" [call 19],_,[],token 19,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨first,second,fun bad => absurd (uniqueSite first bad).1 (by decide),
    fun bad => absurd (uniqueSite second bad).1 (by decide)⟩

end Probe.Review2358Reader
