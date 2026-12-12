import Fixtures.OwnershipCounterexamples

/-!
# Tests of part L4's corrections and frame invariant against chapter 7 of the draft

Each `#guard` states what a sentence of `spec/next/kernel-spec.md` gives, and
the build fails where the model gives another answer. The unit guards judge
the definitions part L4's first block corrected or added: the prefix
judgment below two reference parameters [REF-1, REF-2], a window's shape
[WIN-1], a value's shape and the type at a path in it, and an effect row's
steps [EFF-1]. The program guards transcribe bodies as
`Fixtures/OwnershipCases.lean` does and judge them under every premise of
`RealizesProgram` the model decides (`OwnCounter.premisesHold`): bodies the
draft accepts, whose lowered run must keep the frame invariant at every step,
and bodies that rebind a reference parameter to another parameter's target,
whose writes and call arguments must be judged at the place the rebinding
names, not at the parameter's own entry.
-/

namespace OwnTesting

open Kernel OwnFixture OwnCounter

/-! ## A read in an accepted node (OWN-8, OWN-17, REF-2)

The read sees the state left by the preceding events, even when the same
place is read more than once. No premise about a run is needed. -/

example {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {prog : Program Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {c : Ctx Ty} {a : AState Ty} {node : Node Ty}
    (ha : accepted tc pr prog = true) (hn : nodeAt? tc prog pr fn j = some (c, a, node))
    (pre post : List (Ev Ty)) (p : RPlace Ty) (he : node.evs = pre ++ (.read p :: post)) :
    accessRejection c (pre.foldl (fun s e => (evStep c s e).1) a) p = none := by
  have h := event_not_rejected ha hn pre (.read p) post he
  change (accessRejection c (pre.foldl (fun s e => (evStep c s e).1) a) p).toList = [] at h
  cases hr : accessRejection c (pre.foldl (fun s e => (evStep c s e).1) a) p with
  | none => rfl
  | some r =>
    rw [hr] at h
    cases h

/-- The place `x^` followed by steps `s`, rooted at reference parameter `x`'s
target. -/
def rp (x : String) (s : List (StepR T) := []) : RPlace T := ⟨.refParam x, s⟩

/-- The derivation that answers no question. -/
def noFacts : Query T → Bool := fun _ => false

/-- The derivation that answers only that `p` and `q` are apart. -/
def apartOnly (p q : RPlace T) : Query T → Bool := fun x => x == .apart p q

/-- Whether a destructive write of `w` may be a proper prefix of `t` [REF-2]. -/
def mpp (pr : Query T → Bool) (w t : RPlace T) : Bool := mayProperPrefix cells pr (.path w) (.path t)

/-! ## REF-2's prefix judgment below two roots

REF-1: a reference parameter's target is whatever place a caller passes, so a
caller may pass `&w` and `&w.0.0` to two reference parameters. REF-2: a
destructive write invalidates every reference whose target it may have as a
proper prefix, judged conservatively. Below one root the depths are known;
below two different reference parameters they are not, so a write below one
may be a proper prefix of the other's target at any depth, unless the two are
proved apart. A binding of the body and a reference parameter's target are
in different activations and never overlap. -/

-- One root: depth decides.
#guard mpp noFacts (rp "p") (rp "p" [.field 0])
#guard !mpp noFacts (rp "p" [.field 0]) (rp "p")
#guard !mpp noFacts (rp "p" [.field 0]) (rp "p" [.field 1])
#guard !mpp noFacts (rp "p") (rp "p")

-- A binding of the body against a reference parameter's target.
#guard !mpp noFacts (B "x") (rp "p" [.field 0])
#guard !mpp noFacts (rp "p") (at_ "x" [.field 0])

-- Two reference parameters: `f(&w, &w.0)` makes `p^` a proper prefix of
-- `r^`, and `f(&w, &w.0.0)` makes `p^.0` one, whatever the written depths.
#guard mpp noFacts (rp "p") (rp "r")
#guard mpp noFacts (rp "r") (rp "p" [.field 0])
#guard mpp noFacts (rp "p" [.field 0]) (rp "r")
#guard mpp noFacts (rp "p" [.field 0, .field 0]) (rp "r")
#guard mayPrefixOrSelf cells noFacts (.path (rp "p" [.field 0])) (.path (rp "r"))

-- A write of a shared object's state, which a caller may also have passed a
-- part of as `r`.
#guard mpp noFacts ⟨.state "h", []⟩ (rp "r")

-- Proved apart (`Query.apart`), the two are not in a prefix relation.
#guard !mpp (apartOnly (rp "p" [.field 0, .field 0]) (rp "r")) (rp "p" [.field 0, .field 0]) (rp "r")
#guard !mayPrefixOrSelf cells (apartOnly (rp "p" [.field 0]) (rp "r")) (.path (rp "p" [.field 0])) (.path (rp "r"))

/-! ## WIN-1: a window's shape

Of a window's `cap` logical slots, the initialized storage is exactly the
`len` from `head`, so `len` is at most `cap`. A ring's `(head + i) mod cap`
would otherwise wrap a third offset onto a filled slot, and a slots window's
identity subscript would name a slot past `cap`. -/

#guard !windowShaped cells "Ring<u64>" (storage 3 2 0 [some (u 1), some (u 2)])
#guard !windowShaped cells "Slots<u64>" (storage 3 2 0 [some (u 1), some (u 2)])
#guard windowShaped cells "Slots<u64>" (storage 2 2 0 [some (u 1), some (u 2)])
#guard windowShaped cells "Ring<u64>" (storage 1 2 1 [none, some (u 1)])
#guard !windowShaped cells "Ring<u64>" (storage 1 2 1 [some (u 1), none])

/-! ## A value's shape and the type at a path

A struct holds one value of each field's type [TYPE-5], a storage a window of
WIN-1's shape whose filled slots hold its element type, and a value holds no
reference [EXEC-1]. A place exempt as a pending write's target may hold
anything, and its siblings are still judged. -/

#guard fitsTy cells "Pair" (strct [u 1, u 2])
#guard !fitsTy cells "Pair" (strct [u 1])
#guard !fitsTy cells "u64" (strct [u 1])
#guard fitsTy cells "Outer" (strct [strct [u 1], u 2])
#guard !fitsTy cells "Outer" (strct [u 1, u 2])
#guard fitsTy cells "Box<u64>" (boxed (u 1))
#guard !fitsTy cells "Slots<u64>" (storage 3 2 0 [some (u 1), some (u 2)])
#guard !fitsTy cells "Slots<u64>" (storage 2 2 0 [some (u 1), some (strct [u 1])])
#guard fitsTyExcept cells "Outer" (strct [u 7, u 2]) [[0]]
#guard !fitsTyExcept cells "Outer" (strct [u 7, strct [u 2]]) [[0]]

#guard typeAtPath cells "Outer" (strct [strct [u 1], u 2]) [0] == some "Inner"
#guard typeAtPath cells "Outer" (strct [strct [u 1], u 2]) [0, 0] == some "u64"
#guard typeAtPath cells "Outer" (strct [strct [u 1], u 2]) [2] == none
#guard typeAtPath cells "Slots<u64>" (full [u 1]) [Layout.slots, 0] == some "u64"
#guard typeAtPath cells "Slots<u64>" (full [u 1]) [Layout.len] == some "u64"

/-! ## An effect row's steps

A row's path keeps a field, a payload field or a measure; a subscript, a
range or a window's part cuts it [EFF-1]. The match below names every step a
row's path may hold and nothing else, so a constructor added to `RowStep`
fails the build. -/

def rowStepKind : RowStep → Nat
  | .field _ => 0
  | .payload _ _ => 1
  | .measure _ => 2

#guard [RowStep.field 0, .payload 1 0, .measure Layout.len].map rowStepKind == [0, 1, 2]

/-! ## Accepted runs the frame invariant must hold over

`main` passes `&x, &y` to `f(p, r)`, whose row is `writes(p^), reads(r^)`,
which passes both on to `g(q, s)`, whose row is `writes(q^), reads(s^)`,
which passes `&q^` to `h(t)`, whose row is `writes(t^)` and which assigns
`t^` whole; `g` then reads `s^.1` and `f` reads `r^.0` [EFF-5, REF-2]. Each
call's node answers that its function's two parameters are apart, as their
rows do. Three frames wait at once, each covering what the frame above it
may write. -/

def deepDelegate : Lowered := {
  prog := [{
      locals := [("x", "Pair", .own), ("y", "Pair", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.init "y" (.agg false 0 [lit (u 3), lit (u 4)])] [2],
        nd [.call 1 [.ref (B "x"), .ref (B "y")] [B "x"] none false] [3],
        nd [.scopeExit [["x", "y"]]] [4],
        nd [retStatus 0] []] },
    { params := [("p", "Pair", .ref), ("r", "Pair", .ref)], row := [rowWrites "p", rowReads "r"],
      nodes := [
        nd [.call 2 [.ref (via "p"), .ref (via "r")] [via "p"] none false] [1],
        nd [.read (via "r" [.field 0])] [2],
        nd [retUnit] []] },
    { params := [("q", "Pair", .ref), ("s", "Pair", .ref)], row := [rowWrites "q", rowReads "s"],
      nodes := [
        nd [.call 3 [.ref (via "q")] [via "q"] none false] [1],
        nd [.read (via "s" [.field 1])] [2],
        nd [retUnit] []] },
    { params := [("t", "Pair", .ref)], row := [rowWrites "t"],
      nodes := [
        nd [.assign (via "t") (.leaf (lit (strct [u 5, u 6]))), .scopeExit []] [1],
        nd [retUnit] []] }],
  facts := apartBoth 1 (rp "p") (rp "r") ++ apartBoth 2 (rp "q") (rp "s") }

/-- The run ends with status 0, every step realizes its node, no check finds
anything and every handle ends once. -/
def cleanRun (L : Lowered) : Bool :=
  let r := checkRun L
  r.machine.ended.isSome && r.exit == some 0 && r.findings.isEmpty && r.releasedOnce

#guard premisesHold deepDelegate
#guard apartOffRowIn deepDelegate == 0
#guard cleanRun deepDelegate

/-- `f(&x, &y)`, whose row is `writes(p^), reads(r^)`, rebinds `r = &p^`
[REF-1], assigns `r^.0`, which is `x.0`, and reads `r^.1`. -/
def rebindToOther : Lowered := {
  prog := [{
      locals := [("x", "Pair", .own), ("y", "Pair", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.init "y" (.agg false 0 [lit (u 3), lit (u 4)])] [2],
        nd [.call 1 [.ref (B "x"), .ref (B "y")] [B "x"] none false] [3],
        nd [.scopeExit [["x", "y"]]] [4],
        nd [retStatus 0] []] },
    { params := [("p", "Pair", .ref), ("r", "Pair", .ref)], row := [rowWrites "p", rowReads "r"],
      nodes := [
        nd [.formRef "r" (via "p")] [1],
        nd [.assign (via "r" [.field 0]) (.leaf (lit (u 9))), .scopeExit []] [2],
        nd [.read (via "r" [.field 1])] [3],
        nd [retUnit] []] }] }

#guard premisesHold rebindToOther
#guard cleanRun rebindToOther

/-! ## A rebound parameter is judged at the place it names

EFF-1 and EFF-2: a function's row covers every write its body makes through
its reference parameters, wherever the body names the place from. After
`r = &p^` [REF-1], a write of `r^.0` writes `p`'s referent, which a row
`reads(p^), writes(r^)` does not cover, though the write is spelled through
`r`. EFF-5: a call compares each written entry, substituted with its
argument, with every other argument's entries; after `r = &p^`, `g(&p^, &r^)`
passes one place for both, which no `.apart` answer about the parameters'
entry targets separates. -/

/-- `f(&x, &y)`, whose row is `reads(p^), writes(r^)`, rebinds `r = &p^` and
assigns `r^.0`, which is `x.0`. -/
def rebindWriteUnderReads : Lowered := {
  prog := [{
      locals := [("x", "Pair", .own), ("y", "Pair", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.init "y" (.agg false 0 [lit (u 3), lit (u 4)])] [2],
        nd [.call 1 [.ref (B "x"), .ref (B "y")] [B "y"] none false] [3],
        nd [.scopeExit [["x", "y"]]] [4],
        nd [retStatus 0] []] },
    { params := [("p", "Pair", .ref), ("r", "Pair", .ref)], row := [rowReads "p", rowWrites "r"],
      nodes := [
        nd [.formRef "r" (via "p")] [1],
        nd [.assign (via "r" [.field 0]) (.leaf (lit (u 9))), .scopeExit []] [2],
        nd [retUnit] []] }] }

#guard accepted cells rebindWriteUnderReads.pr rebindWriteUnderReads.prog
#guard rowsMissed rebindWriteUnderReads == ["rowsCover"]

/-- `f(&x, &y)`, whose row is `writes(p^), reads(r^)` and whose nodes answer
that `p^` and `r^` are apart, rebinds `r = &p^` and calls `g(&p^, &r^)`,
whose row is `writes(q^), reads(s^)` and which assigns `q^.0` from `s^.1`. -/
def rebindAliasDelegate : Lowered := {
  prog := [{
      locals := [("x", "Pair", .own), ("y", "Pair", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.init "y" (.agg false 0 [lit (u 3), lit (u 4)])] [2],
        nd [.call 1 [.ref (B "x"), .ref (B "y")] [B "x"] none false] [3],
        nd [.scopeExit [["x", "y"]]] [4],
        nd [retStatus 0] []] },
    { params := [("p", "Pair", .ref), ("r", "Pair", .ref)], row := [rowWrites "p", rowReads "r"],
      nodes := [
        nd [.formRef "r" (via "p")] [1],
        nd [.call 2 [.ref (via "p"), .ref (via "r")] [via "p"] none false] [2],
        nd [retUnit] []] },
    { params := [("q", "Pair", .ref), ("s", "Pair", .ref)], row := [rowWrites "q", rowReads "s"],
      nodes := [
        nd [.assign (via "q" [.field 0]) (.leaf (bare (via "s" [.field 1]))), .scopeExit []] [1],
        nd [retUnit] []] }],
  facts := apartBoth 1 (rp "p") (rp "r") ++ apartBoth 2 (rp "q") (rp "s") }

#guard accepted cells rebindAliasDelegate.pr rebindAliasDelegate.prog
#guard apartOffRowIn rebindAliasDelegate == 0
#guard rowsMissed rebindAliasDelegate == ["refArgsApart"]
-- What the premise keeps out: `g`'s two entries select one place.
#guard ((checkRun rebindAliasDelegate).of "FrameAgrees").contains "function 2 node 0"

/-! ## Release at termination (STOR-3, EXEC-2)

The terminal proof must fit the composition using just the frame, row,
scope and counting obligations, with no extra assumption about the final store. -/

example (hWF : ReachableWellFormed) (hRow : RowEventsAgree) (hEdge : EdgeKeepsAgreement)
    (hFrames : ∀ {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty), R.ReachableFrames)
    (hScope : ∀ {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty), R.ScopeAndReturn)
    (hCount : ∀ {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty), R.CountHandles) :
    ReleasedExactlyOnce :=
  releasedExactlyOnce_of_obligations hWF hRow hEdge hFrames hScope hCount terminalHandles

end OwnTesting
