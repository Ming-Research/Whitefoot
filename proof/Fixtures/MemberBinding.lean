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

end MemberBinding
