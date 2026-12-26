import Fixtures.OwnershipCounterexamples

/-!
# The selections of a self-call's reference arguments

`RowTailSelections`, part L4's block D, part 4d: at a self-tail call, each
reference argument's resolution before the call, at its operand and after
the operands is the selection its argument temporary holds, in the store the
operands leave and in the store the row leaves. `rowFindings` reports the
statement at every row it checks (`tailSelectionsHold`), so every run
`checkRebuild` checks also checks it at each self-tail call it reaches.

The runs here put a consumed box between two reference arguments, so one
argument is resolved before the consumption and the other after it, and
rebind the first argument's reference variable in the call's node. They do
so over a plain reference, an empty range and a range with one element. A
temporary written with what the old binding or the other parameter selects
fails the statement's check, as it fails realization.
-/

namespace OwnTail

open Kernel OwnFixture OwnCounter

/-- The statement's check at the first step at point `pt`. -/
def tailSelectionsAt (L : Lowered) (pt : Pt) : Option Bool := do
  let (m, f, res) ← stepAt L pt
  let .ok store _ ctl := res | none
  let (st, _) ← rootFrame m
  let b ← L.prog[pt.1]?
  let input ← ((analyzeBody cells (L.pr pt.1) b).pass.ins[pt.2]?).bind id
  return tailSelectionsHold cells L Sym.own m st f b input store ctl

/-- The argument kinds: a plain reference to a `u64`, an empty range and a
range with one element. -/
inductive ArgKind where
  | plain
  | empty
  | one

/-- The parameter type and the argument the entry passes for a binding. -/
def ArgKind.param : ArgKind → T
  | .plain => "u64"
  | _ => "Range<u64>"

def ArgKind.localTy : ArgKind → T
  | .plain => "u64"
  | _ => "Array<u64>"

def ArgKind.value : ArgKind → Nat → Owned
  | .plain, n => u n
  | _, n => full [u n]

def ArgKind.arg (k : ArgKind) (x : String) : Arg T :=
  match k with
  | .plain => .ref (B x)
  | .empty => .ref (at_ x [.range "Array<u64>" 0 0])
  | .one => .ref (at_ x [.range "Array<u64>" 0 1])

def ArgKind.facts : ArgKind → List (Nat × Query T)
  | .plain => []
  | .empty => [(0, .le 0 0), (0, .leLen 0 (B "a")), (0, .leLen 0 (B "b"))]
  | .one => [(0, .le 0 1), (0, .leLen 1 (B "a")), (0, .leLen 1 (B "b"))]

/-- The entry passes `a` and `b` and a box. In the loop, `r` takes `p`, `s`
takes `q` or `p`, and the node of the self-call rebinds `r` through `s`
before the call reads `r`. The box parameter `bx` is consumed between the
two reference arguments, `r^` and `q`; the second activation releases it. -/
def moveBetween (k : ArgKind) : Lowered :=
  let t := k.param
  { prog := [{
      locals := [("a", k.localTy, .own), ("b", k.localTy, .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (k.value 1))), .init "b" (.leaf (lit (k.value 2)))] [1],
        nd [.call 1 [k.arg "a", .own (lit (boxed (u 7))), k.arg "b", .own (lit (bool true))] [] none false] [2],
        nd [.scopeExit [["a", "b"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", t, .ref), ("bx", "Box<u64>", .own), ("q", t, .ref), ("more", "bool", .own)],
      locals := [("r", t, .ref), ("s", t, .ref)],
      nodes := [
        nd [.branch (B "more")] [1, 6],
        nd [.formRef "r" (via "p"), .branch (B "more")] [2, 3],
        nd [.formRef "s" (via "q")] [4],
        nd [.formRef "s" (via "p")] [4],
        nd [.formRef "r" (via "s"),
          .call 1 [.ref (via "r"), .own (mv (B "bx")), .ref (via "q"), .own (lit (bool false))] [] none true,
          .scopeExit [["p", "bx", "q", "r", "s", "more"]]] [5],
        nd [.transfer 1 4] [],
        nd [.scopeExit [["p", "bx", "q", "more"]]] [7],
        nd [retUnit] []] }],
    facts := k.facts }

/-- What a temporary holds that selects the entry's binding `x`: the
binding, or a range of no elements at it. -/
def ArgKind.stale (k : ArgKind) (x : String) : Held :=
  let q := Place.binding ([], 0) x
  match k with
  | .plain => .ref q
  | _ => .range q.run []

/-- The run with argument temporary `i` written with what `x` selects. -/
def staleTemp (k : ArgKind) (i : Nat) (x : String) : Lowered :=
  { moveBetween k with patch := [((1, 4), patchRow (fun q v =>
      match q with
      | ⟨.binding _ n, []⟩ => if n == tempName "arg" i then k.stale x else v
      | _ => v) id)] }

#eval checkRebuild "a box consumed between two plain references" (moveBetween .plain) []
#eval checkRebuild "a box consumed between two empty ranges" (moveBetween .empty) []
#eval checkRebuild "a box consumed between two ranges of one element" (moveBetween .one) []
#eval expectEq "the statement at the plain references' call" (tailSelectionsAt (moveBetween .plain) (1, 4)) (some true)
#eval expectEq "the statement at the empty ranges' call" (tailSelectionsAt (moveBetween .empty) (1, 4)) (some true)
#eval expectEq "the statement at the one-element ranges' call" (tailSelectionsAt (moveBetween .one) (1, 4)) (some true)

-- The rebound `r` names `q`'s target, `b`: a temporary that names `a` there,
-- before the consumption, or for `q`, after it, fails the statement.
#eval expectEq "a plain reference's stale temporary before the consumption"
  (tailSelectionsAt (staleTemp .plain 0 "a") (1, 4)) (some false)
#eval expectEq "a plain reference's stale temporary after the consumption"
  (tailSelectionsAt (staleTemp .plain 2 "a") (1, 4)) (some false)
#eval expectEq "an empty range's other base before the consumption"
  (tailSelectionsAt (staleTemp .empty 0 "a") (1, 4)) (some false)
#eval expectEq "an empty range's other base after the consumption"
  (tailSelectionsAt (staleTemp .empty 2 "a") (1, 4)) (some false)
#eval expectEq "a one-element range's other base before the consumption"
  (tailSelectionsAt (staleTemp .one 0 "a") (1, 4)) (some false)
#eval expectEq "a one-element range's other base after the consumption"
  (tailSelectionsAt (staleTemp .one 2 "a") (1, 4)) (some false)
#eval expectEq "a stale temporary does not realize its node"
  (firstUnrealized (staleTemp .plain 2 "a")) (some "function 1 node 4: what it leaves")

end OwnTail
