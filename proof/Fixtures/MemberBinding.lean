import Fixtures.LaunchRun

/-! # A member binds the value of a subscript [PAR-2, STATE-1]

The input slots differ. Keep the machines on both sides of the binding so
that a read with no destination write cannot pass the same check. -/

namespace MemberBinding

open Kernel

def source : Source :=
  DerivedSites.mainOf ([DerivedSites.array "a" 2, "  set a[1_u64] = 7_u64;"] ++
    DerivedSites.times 2 ["    let q = i;", "    let y = a[q];", "    let z = y;"])

structure Binding where
  code : SiteCode
  strand : StrandId
  before : Machine SourcePt
  after : Machine SourcePt
  frame : Frame SourcePt
  q : String

def binding (i : Nat) : Option Binding := do
  let site ← LaunchRun.siteIn source
  let code := LaunchRun.codeOf source site
  let (launch, _) ← SharedOffsets.launched code
  let first ← stepBy code SharedOffsets.env launch []
  let (strand, _) ← first.members.find? fun x =>
    !launch.members.contains x && x.2.taken && x.2.index == i
  let start ← rowFrame? first (.strand strand)
  let before ← stepBy code SharedOffsets.env.solo first strand
  let frame ← rowFrame? before (.strand strand)
  let after ← stepBy code SharedOffsets.env.solo before strand
  return { code, strand, before, after, frame, q := binderName "q" start.point.pos }

def slot (b : Binding) (i : Nat) : Option Held :=
  let a := memberBinding b.frame (binderName "a" [0])
  b.before.store.get? { a with path := a.path ++ Layout.slotPath i }

def destination (b : Binding) (m : Machine SourcePt) : Option Held :=
  m.store.get? (memberBinding b.frame (binderName "y" b.frame.point.pos))

def checked (b : Binding) (i n : Nat) : Bool :=
  countIn b.before.store b.frame b.q == some i &&
  slot b i == some (.owned (.int 64 false n)) &&
  (destination b b.before).isNone && destination b b.after == slot b i

#guard (binding 1).any fun b =>
  checked b 1 7 && destination b b.after != slot b 0 && !checked { b with after := b.before } 1 7
#guard (binding 0).any fun b => checked b 0 0

open Kernel.SiteSteps

variable {src : Source}

def quiet : SiteState src → List (Act (siteStateSetting src)) → Bool
  | _, [] => true
  | st, act :: rest => st.known.isEmpty && !(taken st act).writes && quiet (siteAct st act) rest

theorem supported {st : SiteState src} {acts : List (Act (siteStateSetting src))}
    (ok : quiet st acts = true) (id : ActId) (a : ArrivalAt (siteStateSetting src)) (prior : SValuation → Prop) :
    StepsSupport [] id st acts a prior := by
  apply LaunchRun.support_of
  intro pre act post eq
  subst acts
  induction pre generalizing st with
  | nil =>
    simp only [List.nil_append, quiet, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at ok
    exact ok.1
  | cons x pre ih =>
    simp only [List.cons_append, quiet, Bool.and_eq_true] at ok
    exact ih ok.2

/-- Recover the actual incoming edge of the next statement. Require both
the subscript read and the declaration of the destination on that edge. -/
def edge (b : Binding) : Option (SiteState source × List (Act (siteStateSetting source))) := do
  let site ← LaunchRun.siteIn source
  let f ← source.fn? "main"
  let c := soloCode secondCaseParams source f [.iteration site.first]
  let next ← rowFrame? b.after (.strand b.strand)
  let .step p acts := (SymCode.into c (SPt.of next.point) : Into (siteStateSetting source) SPt) | none
  guard (p == SPt.of b.frame.point)
  let st ← siteAt c (siteDerivationFor source c) p
  guard (acts.any fun
    | .read _ r path => r == binderName "a" [0] && !path.isEmpty
    | _ => false)
  guard (acts.any fun
    | .declare _ r _ _ => r == binderName "y" b.frame.point.pos
    | _ => false)
  return (st, acts)

#guard ((binding 1).bind edge).any fun (st, acts) => quiet st acts

#print axioms supported

end MemberBinding
