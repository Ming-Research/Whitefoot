import Whitefoot.OwnProofs.PassedValid
import Fixtures.OwnershipCounterexamples

/-!
# The selections of a self-call's reference arguments

A self-tail call resolves each argument in turn: a reference argument is formed
in the state its operand leaves, after the consumptions of the arguments before
it, and the transfer binds it in the next activation, to the parameter and to
its entry copy. `callArgsMatch` compares each with what the argument selects,
and `RowDone.tailValues` proves what the next activation finds there.

The runs here put a consumed box between two reference arguments, so one
argument is resolved before the consumption and the other after it, and
rebind the first argument's reference variable in the call's node. They do
so over a plain reference, an empty range and a range with one element. A
transfer that passes what the old binding or the other parameter selects
fails the comparison, and with it realization.
-/

namespace OwnTail

open Kernel OwnFixture OwnCounter

/-- Whether the first step at point `pt` passes what its node's call does
(`callArgsMatch`). -/
def argsMatchAt (L : Lowered) (pt : Pt) : Option Bool := do
  let (_, f, .ok store es ctl) ← stepAt L pt | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr pt.1 pt.2
  return callArgsMatch c L.prog Sym.own store f.act a node.evs es ctl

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
        nd [.call 1 [k.arg "a", .own (lit (boxed (u 7))), k.arg "b", .own (lit (bool true))] [] [] false] [2],
        nd [.scopeExit [["a", "b"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", t, .ref), ("bx", "Box<u64>", .own), ("q", t, .ref), ("more", "bool", .own)],
      locals := [("r", t, .ref), ("s", t, .ref)],
      nodes := [
        nd [.branch (B "more")] [1, 5],
        nd [.formRef "r" (via "p"), .branch (B "more")] [2, 3],
        nd [.formRef "s" (via "q")] [4],
        nd [.formRef "s" (via "p")] [4],
        nd [.formRef "r" (via "s"),
          .call 1 [.ref (via "r"), .own (mv (B "bx")), .ref (via "q"), .own (lit (bool false))] [] [] true,
          .scopeExit [["r", "s"], ["p", "bx", "q", "more"]]] [],
        nd [.scopeExit [["p", "bx", "q", "more"]]] [6],
        nd [retUnit] []] }],
    facts := k.facts }

/-- What a reference holds that selects the entry's binding `x`: the
binding, or a range of no elements at it. -/
def ArgKind.stale (k : ArgKind) (x : String) : Held :=
  let q := Place.binding ([], 0) x
  match k with
  | .plain => .ref q
  | _ => .range q.run []

/-- The run whose transfer passes what `y` selects as parameter `x`. -/
def staleArg (k : ArgKind) (x y : String) : Lowered :=
  { moveBetween k with patch := [((1, 4), patchRow (fun _ v => v) (tailBinds fun name v =>
      if name == x || name == entryName x then k.stale y else v))] }

#eval checkRebuild "a box consumed between two plain references" (moveBetween .plain) []
#eval checkRebuild "a box consumed between two empty ranges" (moveBetween .empty) []
#eval checkRebuild "a box consumed between two ranges of one element" (moveBetween .one) []
#eval expectEq "what the plain references' call passes" (argsMatchAt (moveBetween .plain) (1, 4)) (some true)
#eval expectEq "what the empty ranges' call passes" (argsMatchAt (moveBetween .empty) (1, 4)) (some true)
#eval expectEq "what the one-element ranges' call passes" (argsMatchAt (moveBetween .one) (1, 4)) (some true)

-- The rebound `r` names `q`'s target, `b`: a transfer that passes `a` there,
-- before the consumption, or for `q`, after it, passes another selection.
#eval expectEq "a plain reference's stale argument before the consumption"
  (argsMatchAt (staleArg .plain "p" "a") (1, 4)) (some false)
#eval expectEq "a plain reference's stale argument after the consumption"
  (argsMatchAt (staleArg .plain "q" "a") (1, 4)) (some false)
#eval expectEq "an empty range's other base before the consumption"
  (argsMatchAt (staleArg .empty "p" "a") (1, 4)) (some false)
#eval expectEq "an empty range's other base after the consumption"
  (argsMatchAt (staleArg .empty "q" "a") (1, 4)) (some false)
#eval expectEq "a one-element range's other base before the consumption"
  (argsMatchAt (staleArg .one "p" "a") (1, 4)) (some false)
#eval expectEq "a one-element range's other base after the consumption"
  (argsMatchAt (staleArg .one "q" "a") (1, 4)) (some false)
#eval expectEq "a stale argument does not realize its node"
  (firstUnrealized (staleArg .plain "q" "a")) (some "function 1 node 4: what it leaves")

/-- Only the holder can leave scope without invalidating the selection.
An empty range still depends on its base and a keyed selection on its key. -/
private def selectionChecks : Bool :=
  let holder := Root.binding ([], 1) (entryName "p")
  let target := Place.binding ([], 0) "x"
  let key := Place.binding ([], 0) "key"
  let obj : ObjId := ([], 0)
  let state : Place := ⟨.state obj, []⟩
  let kept := fun ts base kind =>
    CallWrites.selectionSurvives holder ts base ⟨[], kind, [], false⟩
  kept [target] ⟨none, []⟩ (.scopeEnd [holder]) &&
  !kept [target] ⟨none, []⟩ (.scopeEnd [target.root]) &&
  !kept [target] ⟨none, []⟩ (.access { kind := .consume, place := target }) &&
  kept [target] ⟨none, []⟩ (.access { kind := .write, place := target }) &&
  !kept [target] ⟨none, [key]⟩ (.access { kind := .write, place := key }) &&
  !kept [] ⟨some target.run, []⟩ (.access { kind := .write, place := target }) &&
  !kept [state] ⟨none, []⟩ (.atomicEnd obj) &&
  CallWrites.selectionSurvives holder [state] ⟨none, []⟩ ⟨[1], .atomicEnd obj, [1], false⟩

#guard selectionChecks
#print axioms Kernel.CallWrites.ReadyArgs.selection

/-- A valid entry alone cannot justify a read if a later event consumes
the selection. The alleged witness must account for that exact suffix. -/
example (entry : History) (r : Root) (ts : List Place) (base : RefSupport)
    (e : Event) (lost : CallWrites.selectionSurvives r ts base e = false) :
    ¬ CallWrites.ContractSelection entry (entry ++ [e].toArray) r ts base := by
  intro read
  obtain ⟨events, trace, safe⟩ := read.kept
  have same := congrArg Array.toList trace
  rw [Array.toList_append, Array.toList_append, List.toList_toArray, List.toList_toArray] at same
  have eq : [e] = events := List.append_cancel_left same
  have ok := safe e (by rw [← eq]; exact List.mem_cons_self)
  rw [lost] at ok
  cases ok

end OwnTail
