import Whitefoot.OwnProofs.HandlesAtEnd
import Whitefoot.OwnProofs.Waiting
import Fixtures.OwnershipCounterexamples
import Whitefoot.Sparse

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

example {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty}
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

-- A write of a shared object's state: this judgment reads no body, so the
-- pair is left to the answer that the function opened the state and no
-- parameter names it [OWN-7].
#guard mpp noFacts ⟨.state "h", []⟩ (rp "r")
#guard !mpp (apartOnly ⟨.state "h", []⟩ (rp "r")) ⟨.state "h", []⟩ (rp "r")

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

/- Within a storage a value's fit exempts a slot, or a path under one, and
nothing at the slots component itself, while a place's fit (`exemptUnder`)
exempts every place under a hole. With a hole at the slots component, slot 1
below, which holds no `u64`, fits as a place and is still judged in the
storage's fit. No pending destination holds a slots component's aggregate
(`RowOwners.dest_holds`), so restoring a fit (`RowHeldFit.restore`) never
meets such a hole. -/
def holeSlotsValue : Owned := storage 2 2 0 [some (u 1), some (strct [u 1])]
def holeSlotsOwner : Place := Place.binding ([], 0) "s"
def holeSlotsStore : Store := { roots := [(.binding ([], 0) "s", .owned holeSlotsValue)] }

#guard !fitsTyExcept cells "Slots<u64>" holeSlotsValue [[Layout.slots]]
#guard fitsTyExcept cells "Slots<u64>" holeSlotsValue [[Layout.slots, 1]]
#guard holdsFitExcept cells holeSlotsStore "u64" (holeSlotsOwner.below [Layout.slots, 1])
  [holeSlotsOwner.below [Layout.slots]]
#guard !holdsFitExcept cells holeSlotsStore "Slots<u64>" holeSlotsOwner [holeSlotsOwner.below [Layout.slots]]

#guard typeAtPath cells "Outer" (strct [strct [u 1], u 2]) [0] == some "Inner"
#guard typeAtPath cells "Outer" (strct [strct [u 1], u 2]) [0, 0] == some "u64"
#guard typeAtPath cells "Outer" (strct [strct [u 1], u 2]) [2] == none
#guard typeAtPath cells "Slots<u64>" (full [u 1]) [Layout.slots, 0] == some "u64"
-- A descriptor word has no typed position: a reference to one is typed apart (`wordTyped`).
#guard typeAtPath cells "Slots<u64>" (full [u 1]) [Layout.len] == none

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

/-! ## Written paths of a call and agreement of its waiting frames

The programs checked by `runPremises` have no creations, symbol bindings or proved queries.
The valuation is the identity and the code starts at (0, 0). The fixture
cells use the identity slot map or addition modulo capacity, injective on
offsets below length at most capacity, and give no segment extent. -/

def traceChecks (L : Lowered) (r : Report) : Bool :=
  entryHasNoParameter L.prog && L.prog.all (·.syms.isEmpty) &&
    r.exit == some 0 && r.machine.record && !races r.machine.trace &&
    (r.of "CapturesKept").isEmpty

def runChecks (L : Lowered) : Bool :=
  let r := checkRun L
  traceChecks L r && realizedThroughout r

def runPremises (L : Lowered) : Bool :=
  L.facts.isEmpty && L.nodeFacts.isEmpty && premisesHold L && runChecks L

/-- Even when the row passes the wrong reference, require the program
premises and a complete trace. The findings identify the failing step. -/
def argumentFindings (L : Lowered) : Option (List Finding) :=
  let r := checkRun L
  if L.facts.isEmpty && L.nodeFacts.isEmpty && premisesHold L && traceChecks L r &&
      r.machine.ended.isSome && r.releasedOnce then some r.findings
  else none

/-- Does this caller node resume here and cover the write in the current store? -/
def nodeCovers (cells : TypeCells T) (m : Machine Pt) (vals : Vals) (f g : Frame Pt) (q : Place)
    (back : Bool) (node : Node T) : Bool :=
  (node.succ.contains g.point.2 || (back && node.back == some g.point.2)) &&
    match node.evs.getLast?.bind Ev.callee with
    | some (fn, ws) => fn == f.point.1 && ws.any fun w =>
      (selPlaces cells (valOf vals g.act) m.store g.act w).any (·.covers q)
    | none => false

/-- The accesses quantified over in CallAliasing. -/
def externalWrites (f : Frame Pt) (evs : List RowEvent) : List Place :=
  (RowEvent.accesses evs).filterMap fun a =>
    match a.place.root with
    | .binding act _ => if a.writes && act != f.act then some a.place else none
    | _ => none

/-- A call of the root strand that has not returned, as CallAliasing
quantifies over it: the depth and frame of its caller, the values of the
captured symbols and the store the calling row left, and the call's written
paths. -/
structure CallMade where
  depth : Nat
  caller : Frame Pt
  vals : Vals
  store : Store
  writes : List (RPlace T)

/-- The call the root strand's running frame makes at `m`: a row that ends
in a call or an update that resumes after its callee. -/
def callAt (L : Lowered) (m : Machine Pt) (vals : Vals) : Option CallMade := do
  let (st, f) ← rootFrame m
  guard (st.pending.isEmpty && st.mode matches .run)
  let .ok store _ (.call ..) := execRow st.reach (L.rowAt f.point f.act) m.store [] | none
  let b ← L.prog[f.point.1]?
  let node ← b.nodes[f.point.2]?
  let (_, writes) ← node.evs.getLast?.bind Ev.callee
  return { depth := st.frames.length, caller := f, vals, store, writes }

/-- The calls still in progress at `m`, newest first: a call lasts while the
root strand stays deeper than its caller's frame (`ReachesAbove`). -/
def callsAfter (m : Machine Pt) (calls : List CallMade) : List CallMade :=
  match m.strands with
  | st :: _ => calls.filter (·.depth < st.frames.length)
  | [] => []

/-- `arrivalFrom`, keeping the calls in progress along the run. -/
def arrivalCalls (L : Lowered) (pt : Pt) :
    Nat → Nat → Machine Pt → Vals → List CallMade → Option (Machine Pt × Vals × List CallMade)
  | 0, _, _, _, _ => none
  | fuel + 1, n, m, vals, calls =>
    if m.ended.isSome then none else
    let vals := stepVals L m vals
    let here := stepsAt m (· == pt)
    if here && n == 0 then some (m, vals, calls) else
    match pick L {} m with
    | some m' =>
      arrivalCalls L pt fuel (if here then n - 1 else n) m' vals
        (callsAfter m' ((callAt L m vals).toList ++ calls))
    | none => none

/-- Whether a place one of the call's written paths selects, in the store its
calling row left and under the values of the symbols there, covers `q`. -/
def callCovers (cells : TypeCells T) (c : CallMade) (q : Place) : Bool :=
  c.writes.any fun w => (selPlaces cells (valOf c.vals c.caller.act) c.store c.caller.act w).any (·.covers q)

/-- For each external write among the events `evs` of the running frame `f`
at depth `depth`, whether the call one frame below, whose callee's frame `f`
is, covers it. -/
def coveredBy (cells : TypeCells T) (calls : List CallMade) (depth : Nat) (f : Frame Pt)
    (evs : List RowEvent) : List Bool :=
  let call := calls.find? (·.depth + 1 == depth)
  (externalWrites f evs).map fun q => call.any (callCovers cells · q)

/-- `coveredBy` at the first step at `pt`. -/
def callCovered (L : Lowered) (pt : Pt) (cells : TypeCells T := OwnFixture.cells) : Option (List Bool) := do
  let (m, _, calls) ← arrivalCalls L pt 400 0 (Machine.start L) [] []
  let (st, f) ← rootFrame m
  let .ok _ evs _ := execRow st.reach (L.rowAt pt f.act) m.store [] | none
  return coveredBy cells calls st.frames.length f evs

/-- Agreement before the step, whether the call covers each external write
(`coveredBy`), and failures in the exact stack suffix of
SuspendedFramesAgree after the events. A missing step, caller or successful
row gives no result. -/
def waitingAt (L : Lowered) (pt : Pt) : Option (Bool × List Bool × List String) := do
  let (m, vals, calls) ← arrivalCalls L pt 400 0 (Machine.start L) [] []
  let (st, f) ← rootFrame m
  let (_ :: g :: rest) := st.frames | none
  let .ok store evs ctl := execRow st.reach (L.rowAt pt f.act) m.store [] | none
  let before := stackChecks L vals m st.frames st.frames [] [] none
  let after := stackChecks L vals (m.afterRow st.id store evs) st.frames (g :: rest)
    (ctl.pendingDest ++ f.dests) [] (some f)
  return (before.isEmpty, coveredBy cells calls st.frames.length f evs, after.map Prod.snd)

/-- Does argument i hold the selected reference, including a range's base
and ordered elements, in the store before and after the events? -/
def exactArgument (L : Lowered) (pt : Pt) (i : Nat) : Option (Bool × Bool) := do
  let (m, f, res) ← stepAt L pt
  let .ok store _ ctl := res | none
  let b ← L.prog[pt.1]?
  let node ← b.nodes[pt.2]?
  let (args, tail, off) ← node.evs.findSome? fun e =>
    match e with
    | .call _ args _ _ tail => some (args, tail, 0)
    | .update _ _ args _ => some (args, false, 1)
    | _ => none
  let .ref p ← args[i]? | none
  let h ← if tail then store.root? (.binding f.act (tempName "arg" i)) else
    match ctl with
    | .call _ actual _ _ => actual[i + off]?.map Prod.snd
    | _ => none
  let matchesAt := fun s => (resolvePlace cells b Sym.own s f.act p).any h.selects
  return (matchesAt m.store, matchesAt store)

/-- The last call of a loop body clears its guard. Its only resume edge
goes back to the head. -/
def callOnBackedge : Lowered :=
  { prog := [{
      locals := [("more", "bool", .own)],
      nodes := [
        nd [.init "more" (.leaf (lit (bool true)))] [1],
        nd [.branch (B "more")] [2, 3],
        nd [.call 1 [.ref (B "more")] [B "more"] none false] [] (some 1),
        nd [.scopeExit [["more"]]] [4],
        nd [retStatus 0] []] },
    { params := [("p", "bool", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.assign (via "p") (.leaf (lit (bool false))), .scopeExit []] [1],
        nd [retUnit] []] }] }

#guard runPremises callOnBackedge && cleanRun callOnBackedge
#eval expectEq "call on a backedge" (waitingAt callOnBackedge (1, 0)) (some (true, [true], []))

/- The executable search above takes the call recorded along the run one
frame below the callee's and selects its written paths in the store its
calling row left, under the values of the symbols there, whichever edge the
caller resumes along [OWN-9, EFF-5]. -/
example : CallAliasing =
    (∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m₀ m₁ m : Machine P)
      (s : StrandId) (st₀ st : Strand P) (g₀ f : Frame P) (fn' j' fn j : Nat) (store₀ : Store)
      (evs₀ : List RowEvent) (entry resume : P) (args : List (String × Held)) (dests : List Place)
      (b' : Body Ty) (node' : Node Ty) (e : Ev Ty) (callee : Nat) (writes : List (RPlace Ty)),
      RunningFrame R.code R.env m₀ s st₀ g₀ → R.nodeOf g₀.point = some (fn', j') →
      R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume) →
      R.prog[fn']? = some b' → b'.nodes[j']? = some node' → node'.evs.getLast? = some e →
      e.callee = some (callee, writes) →
      stepBy R.code R.env m₀ s = some m₁ → ReachesAbove R.code R.env s st₀.frames.length m₁ m →
      R.runs m st f fn j → RunningFrame R.code R.env m s st f → st.frames.length = st₀.frames.length + 1 →
      ∀ (store : Store) (evs : List RowEvent) (ctl : Control P), R.result m st f = .ok store evs ctl →
        ∀ a ∈ RowEvent.accesses evs, a.writes = true → OutsideActivation f.act a.place →
          ∃ w ∈ writes, ∃ q ∈ selPlaces R.tc (R.val m₀ g₀) store₀ g₀.act w, q.covers a.place = true) := by
  rfl

/-- The true branch binds r to x, the other to y. The call passes r. -/
def joinedCall : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own), ("c", "bool", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1))), .init "y" (.leaf (lit (u 2)))] [1],
        nd [.init "c" (.leaf (lit (bool true)))] [2],
        nd [.branch (B "c")] [3, 4],
        nd [.formRef "r" (B "x")] [5],
        nd [.formRef "r" (B "y")] [5],
        nd [.call 1 [.ref (via "r")] [via "r"] none false] [6],
        nd [.scopeExit [["x", "y", "c", "r"]]] [7],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.assign (via "p") (.leaf (lit (u 3))), .scopeExit []] [1],
        nd [retUnit] []] }] }

/-- Change only p and its entry binding, keeping the name, the remaining
arguments (including an update's old value) and the rest of the row. -/
def changePassedRef (L : Lowered) (j : Nat) (change : Held → Held) : Lowered :=
  { L with patch := [((0, j), patchRow (fun _ v => v) fun ctl =>
      match ctl with
      | .call e args d r => .call e (args.map fun (x, h) =>
          (x, if x == "p" || x == entryName "p" then change h else h)) d r
      | _ => ctl)] }

def passY (L : Lowered) (j : Nat) : Lowered :=
  changePassedRef L j fun _ => .ref (Place.binding ([], 0) "y")

def otherBranchCall : Lowered := passY joinedCall 5

#guard runPremises joinedCall && cleanRun joinedCall
#guard exactArgument joinedCall (0, 5) 0 == some (true, true)
#eval expectEq "joined call" (waitingAt joinedCall (1, 0)) (some (true, [true], []))
#eval expectEq "other branch's reference at the call" (argumentFindings otherBranchCall)
  (some [("realizes", "function 0 node 5: what it leaves")])
#guard exactArgument otherBranchCall (0, 5) 0 == some (false, false)
#eval expectEq "other branch's argument" (waitingAt otherBranchCall (1, 0)) (some (true, [false], []))

/-- Take the same join as joinedCall, with r naming x. The two calls
resume at node 8. Only the call at node 7 declares a write to y. -/
def sharedResume (viaR : Bool) : Lowered :=
  let b := joinedCall.prog.getD 0 {}
  let nodes := b.nodes.take 5 ++ [
    nd [.branch (B "c")] (if viaR then [6, 7] else [7, 6]),
    nd [.call 1 [.ref (via "r")] [via "r"] none false] [8],
    nd [.call 1 [.ref (B "y")] [B "y"] none false] [8],
    nd [.scopeExit [["x", "y", "c", "r"]]] [9],
    nd [retStatus 0] []]
  { prog := joinedCall.prog.set 0 { b with nodes := nodes } }

def wrongAtSharedResume : Lowered := passY (sharedResume true) 6

#guard runPremises (sharedResume true) && cleanRun (sharedResume true)
#guard runPremises (sharedResume false) && cleanRun (sharedResume false)
#eval expectEq "call via r" (callCovered (sharedResume true) (1, 0)) (some [true])
#eval expectEq "call on y" (callCovered (sharedResume false) (1, 0)) (some [true])
#eval expectEq "other branch's reference before a shared resume point" (argumentFindings wrongAtSharedResume)
  (some [("realizes", "function 0 node 6: what it leaves")])
#guard exactArgument wrongAtSharedResume (0, 6) 0 == some (false, false)
/- Node 6 made the call, and its written path selects only x. Node 7, which
shares its resume point and writes y, made none. -/
#eval expectEq "the call that ran does not cover the write"
  (callCovered wrongAtSharedResume (1, 0)) (some [false])

/-- The join receives x. Rebind r to y before passing it in the same node. -/
def rebindAndCall : Lowered :=
  let b := joinedCall.prog.getD 0 {}
  let call := nd [.formRef "r" (B "y"), .call 1 [.ref (via "r")] [via "r"] none false] [6]
  { prog := joinedCall.prog.set 0 { b with nodes := b.nodes.set 5 call } }

#guard runPremises rebindAndCall && cleanRun rebindAndCall
#eval expectEq "rebinding before a call" (exactArgument rebindAndCall (0, 5) 0) (some (false, true))
#eval expectEq "write after rebinding" (waitingAt rebindAndCall (1, 0)) (some (true, [true], []))

/-- On the taken edge r names x and s names y. Capture r in s, then
rebind r before passing it in the same node [REF-1]. -/
def bindThenCall (source : RPlace T) : Lowered :=
  let b := joinedCall.prog.getD 0 {}
  let before := nd [.init "c" (.leaf (lit (bool true))), .formRef "s" (B "y")] [2]
  let call := nd [.formRef "s" (via "r"), .formRef "r" source,
    .call 1 [.ref (via "r")] [via "r"] none false] [6]
  let exitNode := nd [.scopeExit [["x", "y", "c", "r", "s"]]] [7]
  let nodes := ((b.nodes.set 1 before).set 5 call).set 6 exitNode
  { prog := joinedCall.prog.set 0 { b with locals := b.locals ++ [("s", "u64", .ref)], nodes := nodes } }

/-- The second binding reads the first one's result. -/
def chainedCall : Lowered := bindThenCall (via "s")

/-- Rebinding r to y leaves s naming x, the earlier selection of r. -/
def capturedCall : Lowered := bindThenCall (B "y")

/-- Write the old target of s into r. The ordinary lowering reads r
for the call and copies the passed reference into the entry binding. -/
def staleChainedCall : Lowered :=
  { chainedCall with patch := [((0, 5), patchRow (fun p v =>
      if p == Place.binding ([], 0) "r" then .ref (Place.binding ([], 0) "y") else v) id)] }

/-- Observe the two bindings and both copies of the argument independently
of the realization verdict. -/
def chainTargets (L : Lowered) : Option (List Place) := do
  let (m, f, .ok store _ (.call (1, 0) args _ _)) ← stepAt L (0, 5) | none
  let some (.ref r _) := m.store.root? (.binding f.act "r") | none
  let some (.ref s _) := m.store.root? (.binding f.act "s") | none
  let some (.ref s' _) := store.root? (.binding f.act "s") | none
  let some (.ref r' _) := store.root? (.binding f.act "r") | none
  let [("p", .ref q _), (name, .ref entry _)] := args | none
  guard (name == entryName "p")
  return [r, s, s', r', q, entry]

/-- Separate checking how r was bound from checking the argument read
from r. Both lowerings pass what r holds. -/
def chainChecks (L : Lowered) : Option (Bool × Bool) := do
  let (m, f, .ok store rows ctl) ← stepAt L (0, 5) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 5
  let captures := nodeCaptures c Sym.own f.act (stepStoreBefore L m) a node.evs
  return (boundRefsHeld c.tc Sym.own m.store f.act store captures,
    callArgsMatch c L.prog Sym.own store f.act a node.evs rows ctl)

#guard (let x := Place.binding ([], 0) "x"
        let y := Place.binding ([], 0) "y"
        chainTargets chainedCall == some [x, y, x, x, x, x] &&
          chainTargets staleChainedCall == some [x, y, x, y, y, y] &&
          chainTargets capturedCall == some [x, y, x, y, y, y])
#eval expectEq "read the new s" (chainChecks chainedCall) (some (true, true))
#eval expectEq "read the old s" (chainChecks staleChainedCall) (some (false, true))
#eval expectEq "keep the earlier r in s" (argumentFindings capturedCall) (some [])
#eval expectEq "call through consecutive bindings" (argumentFindings chainedCall) (some [])
#eval expectEq "stale source in the second binding" (argumentFindings staleChainedCall)
  (some [("realizes", "function 0 node 5: what it leaves")])

/-- Only p is written. While the call runs, its caller keeps r at x.0.
The self-tail call reads both references and passes each on unchanged. -/
def passBoth : Lowered :=
  { prog := [{
      locals := [("x", "Pair", .own), ("y", "Pair", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.init "y" (.agg false 0 [lit (u 3), lit (u 4)])] [2],
        nd [.formRef "r" (at_ "x" [.field 0])] [3],
        nd [.call 1 [.own (lit (bool true)), .ref (B "x"), .ref (B "y")] [B "y"] none false] [4],
        nd [.scopeExit [["x", "y", "r"]]] [5],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("other", "Pair", .ref), ("p", "Pair", .ref)],
      row := [rowWrites "p"],
      nodes := [
        nd [.branch (B "more")] [1, 3],
        nd [.call 1 [.own (lit (bool false)), .ref (via "other"), .ref (via "p")] [via "p"] none true,
          .scopeExit [["more", "other", "p"]]] [2],
        nd [.transfer 1 3] [],
        nd [.assign (via "p" [.field 0]) (.leaf (lit (u 5))), .scopeExit []] [4],
        nd [retUnit] []] }] }

/-- Put the reference read from other into p's argument temporary.
The transfer still copies each temporary to the corresponding parameter. -/
def otherTemporary : Lowered :=
  { passBoth with patch := [((1, 1), patchRow (fun q h =>
      match q.root with
      | .binding _ x => if x == tempName "arg" 2 then .ref (Place.binding ([], 0) "x") else h
      | _ => h) id)] }

#guard runPremises passBoth && cleanRun passBoth
#guard exactArgument passBoth (1, 1) 2 == some (true, true)
#eval expectEq "preparing the transfer" (waitingAt passBoth (1, 1)) (some (true, [], []))
#eval expectEq "transferring" (waitingAt passBoth (1, 2)) (some (true, [], []))
#eval expectEq "writing after transfer" (waitingAt passBoth (1, 3)) (some (true, [true], []))
#guard premisesHold otherTemporary
#eval expectEq "wrong reference at preparation" (firstUnrealized otherTemporary)
  (some "function 1 node 1: what it leaves")
#guard exactArgument otherTemporary (1, 1) 2 == some (false, false)
#eval expectEq "preparing the other temporary" (waitingAt otherTemporary (1, 1))
  (some (true, [], ["function 0 node 4: what the frame above writes"]))
#eval expectEq "writing through the other temporary" (waitingAt otherTemporary (1, 3))
  (some (false, [false], ["function 0 node 4: what the frame above writes"]))

/-- The outermost caller keeps a reference to the whole value that
updateWhole's middle frame passes to its callee by value. -/
def waitingUpdate : Lowered :=
  { prog := updateWhole.prog.set 0 {
      locals := [("o", "Inner", .own), ("s", "Inner", .ref)],
      nodes := [
        nd [.init "o" (.leaf (lit (strct [u 1])))] [1],
        nd [.formRef "s" (B "o")] [2],
        nd [.call 1 [.ref (B "o")] [B "o"] none false] [3],
        nd [.scopeExit [["o", "s"]]] [4],
        nd [retStatus 0] []] } }

#guard runPremises updateThroughParam.low && runPremises waitingUpdate
#guard (match stepAt waitingUpdate (1, 0) with
  | some (m, _, .ok store evs _) =>
    let s := Root.binding ([], 0) "s"
    let post := m.afterRow [] store evs
    refValid m.trace s && refValid post.trace s && (store.get? (Place.binding ([], 0) "o")).isNone
  | _ => false)
#eval expectNone "outer reference through return" (checkUpdate waitingUpdate)
#eval expectEq "update of a field" (waitingAt updateThroughParam.low (1, 0)) (some (true, [true], []))
#eval expectEq "update with a waiting reference" (waitingAt waitingUpdate (1, 0))
  (some (true, [true], []))
#eval expectEq "two callers at a field write" (waitingAt narrowRowDelegate.low (2, 0))
  (some (true, [true], []))
#eval expectEq "transfer of a range" (waitingAt subRangeTransfer.low (1, 2)) (some (true, [], []))
#eval expectEq "writing one transferred slot" (waitingAt subRangeTransfer.low (1, 3))
  (some (true, [true], []))
#guard exactArgument subRangeTransfer.low (1, 1) 1 == some (true, true)
#guard exactArgument exchangeTransfer.low (1, 3) 2 == some (true, true)

/-- The callee rebuilds o while writing a disjoint second argument. -/
def updateWithWrite : Lowered :=
  { prog := [{
      locals := [("o", "Inner", .own), ("x", "u64", .own)],
      nodes := [
        nd [.init "o" (.leaf (lit (strct [u 1]))), .init "x" (.leaf (lit (u 2)))] [1],
        nd [.update (B "o") 1 [.ref (B "x")] [B "x"]] [2],
        nd [.scopeExit [["o", "x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("old", "Inner", .own), ("p", "u64", .ref)], result := some "Inner", row := [rowWrites "p"],
      nodes := [
        nd [.assign (via "p") (.leaf (lit (u 4))), .scopeExit []] [1],
        nd [.ret (some (.leaf (mv (B "old")))) none] []] }] }

#guard runPremises updateWithWrite && cleanRun updateWithWrite
#guard exactArgument updateWithWrite (0, 1) 0 == some (true, true)
#eval expectEq "disjoint write during the update" (waitingAt updateWithWrite (1, 0))
  (some (true, [true], []))

/-- The same join as in joinedCall, but the call updates a separate o.
The reference r is the first explicit argument and the second parameter. -/
def joinedUpdate : Lowered :=
  let b := joinedCall.prog.getD 0 {}
  let first := b.nodes.getD 0 {}
  let start := { first with evs := .init "o" (.leaf (lit (strct [u 1]))) :: first.evs }
  let nodes := start :: (b.nodes.drop 1).take 4 ++ [
    nd [.update (B "o") 1 [.ref (via "r")] [via "r"]] [6],
    nd [.scopeExit [["o", "x", "y", "c", "r"]]] [7],
    nd [retStatus 0] []]
  { prog := { b with locals := ("o", "Inner", .own) :: b.locals, nodes := nodes } ::
      updateWithWrite.prog.drop 1 }

def otherBranchUpdate : Lowered := passY joinedUpdate 5

/-- Check the unchanged parts of the update on the actual row. Both x and
y belong to the static set, and the marked take still supplies old. -/
def updateChecks (L : Lowered) : Option Bool := do
  let (m, f, .ok _ rows (.call (1, 0) args [dest] (0, 6))) ← stepAt L (0, 5) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 5
  let [.update target 1 [.ref p] _] := node.evs | none
  let cb ← L.prog[1]?
  let [("old", .owned v), ("p", .ref q _), _] := args | none
  let [take] := (RowEvent.accesses rows).filter (·.updateTarget) | none
  return node.evs.all (evTyped cells L.prog 0 c.body) &&
    (resolve a p).any (fun l => locHolds cells Sym.own m.store f.act l [q] none) &&
    entryArgsMatch cb args && targetConsumed c target && fitsTy cells "Inner" v &&
    take.kind == .consume && take.place == dest && dest == Place.binding f.act "o" &&
    updateArgMatches rows v

#guard runPremises joinedUpdate && cleanRun joinedUpdate
#guard updateChecks joinedUpdate == some true && updateChecks otherBranchUpdate == some true
#guard exactArgument joinedUpdate (0, 5) 0 == some (true, true)
#guard exactArgument otherBranchUpdate (0, 5) 0 == some (false, false)
#eval expectEq "write through the update's second parameter" (callCovered joinedUpdate (1, 0))
  (some [true])
#eval expectEq "other branch's reference after the old value" (argumentFindings otherBranchUpdate)
  (some [("realizes", "function 0 node 5: what it leaves")])
#eval expectEq "write through the wrong update argument" (callCovered otherBranchUpdate (1, 0))
  (some [false])

/-- Pass cur^[0..hi] at the loop head's cover in rangeThroughCover.
Membership below the cover's anchor alone cannot determine the order or the
base. -/
def rangeCall (hi : Nat) : Lowered :=
  let b := rangeThroughCover.prog.getD 0 {}
  let call := nd [.call 1 [.ref (via "cur" [.range "Range<u8>" 0 hi])] [] none false] [5]
  let exitNode := nd [.scopeExit [["values", "more", "cur"]]] [8]
  { prog := [{ b with locals := b.locals.take 3, nodes := (b.nodes.set 4 call).set 7 exitNode },
      { params := [("p", "Range<u8>", .ref)], nodes := [nd [retUnit] []] }],
    facts := [(0, .le 0 hi), (0, .leLen hi (via "cur"))] ++ rangeThroughCover.facts }

#guard [rangeCall 0, rangeCall 2].all fun L =>
  premisesHold L && coveredAt L 0 4 "cur" && cleanRun L && exactArgument L (0, 4) 0 == some (true, true)

def changedRanges : List Lowered :=
  [changePassedRef (rangeCall 0) 4 (fun
      | .range b [] ks => .range (b.below [Layout.slots]) [] ks
      | h => h),
    changePassedRef (rangeCall 2) 4 (fun
      | .range b [x, _] ks => .range b [x, x] ks
      | h => h),
    changePassedRef (rangeCall 2) 4 (fun
      | .range b [x, y] ks => .range b [y, x] ks
      | h => h),
    changePassedRef (rangeCall 2) 4 (fun
      | .range b [x, _] ks => .range b [x, (Place.binding oneAct "other").below [Layout.slots, 1]] ks
      | h => h)]

#guard changedRanges.all fun L =>
  premisesHold L && exactArgument L (0, 4) 0 == some (false, false)
#eval expectEq "changed empty base, repeated slot, reversed slots, foreign slot" (changedRanges.map firstUnrealized)
  (List.replicate 4 (some "function 0 node 4: what it leaves"))

/-! ### A segment below a loop cover [REF-4, OWN-9]

Both tables partition two slots into two disjoint segments. Only one
table moves the middle boundary when the first slot changes. -/
namespace SegmentCall

def boundary (moving : Bool) (v : Owned) : Nat :=
  if moving && decide (v.at? [Layout.slots, 0] = some (u 1)) then 0 else 1

def extent (moving : Bool) (v : Owned) (i : Nat) : Option (Nat × Nat) :=
  if storedTotal v = some 2 then
    match i with
    | 0 => some (0, boundary moving v)
    | 1 => some (boundary moving v, 2)
    | _ => none
  else none

def table (moving : Bool) : TypeCells T :=
  { cells with
    fields := fun t => match t with
      | "Runs" => ["Box<Segments<u64>>", "Box<Segments<u64>>"]
      | "Box<Segments<u64>>" => ["Segments<u64>"]
      | _ => cells.fields t
    releaseAction := fun t => t == "Box<Segments<u64>>"
    elem := fun t => if t == "Segments<u64>" then some "u64" else cells.elem t
    subscript := fun _ => { reads := false, injective := true, slot := fun _ _ i => i }
    handle := fun _ => false
    segmented := fun t => t == "Segments<u64>"
    segmentExtent := fun _ => extent moving }

/-- Both tables keep each segment within the run, even when the middle
boundary changes between writes. -/
private theorem extentBound (moving : Bool) (t : T) (_ : (table moving).segmented t = true)
    (v : Owned) (i a b : Nat) (_ : windowShaped (table moving) t v = true)
    (h : (table moving).segmentExtent t v i = some (a, b)) :
    ∃ n, storedTotal v = some n ∧ a ≤ b ∧ b ≤ n := by
  change extent moving v i = some (a, b) at h
  by_cases hn : storedTotal v = some 2
  · have hc : boundary moving v ≤ 1 := by unfold boundary; split <;> decide
    refine ⟨2, hn, ?_⟩
    cases i with
    | zero => simp [extent, hn] at h; omega
    | succ j => cases j <;> simp [extent, hn] at h <;> omega
  · simp [extent, hn] at h

/-- The fixture lowering has no segment step. Supply the call's reference
read, the read of the run's boundaries [REF-4] and the range passed,
identical under both tables. -/
def program : Lowered :=
  let run := boxed (segmentRunOf 2 [0, 1, 2] [u 0, u 0])
  let arg := via "cur" [.segment "Segments<u64>" 0]
  let store := fun n => Ev.assign (via "p" [.index "Range<u64>" 0]) (.leaf (lit (u n)))
  let writer : Body T := {
    params := [("p", "Range<u64>", .ref)], row := [rowWrites "p"]
    nodes := [nd [store 1, .scopeExit []] [1], nd [store 2, .scopeExit []] [2],
              nd [.scopeExit [["p"]]] [3], nd [retUnit] []] }
  let call : Row Pt → Row Pt := fun
    | .read r _ => .read r fun
      | .ref q _ =>
        let args := bindingsOf (some writer) [.range q [q.below [Layout.slots, 0]]]
        .read (q.below [Layout.bounds]) fun _ => .finish (.call (1, 0) args [] (0, 5))
      | _ => .outside "the cursor holds no place"
    | _ => .outside "the call did not read its cursor"
  { prog := [{
      locals := [("runs", "Runs", .own), ("more", "bool", .own), ("cur", "Segments<u64>", .ref)],
      nodes := [
        nd [.init "runs" (.leaf (lit (strct [run, run])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "cur" (at_ "runs" [.field 0, .field 0])] [3],
        nd [.branch (B "more")] [4, 7],
        nd [.call 1 [.ref arg] [arg] none false] [5],
        nd [.formRef "cur" (at_ "runs" [.field 1, .field 0])] [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["runs", "more", "cur"]]] [8],
        nd [retStatus 0] []] }, writer],
    patch := [((0, 4), call)] }

def findings (moving : Bool) : Option (List Finding) := do
  let tc := table moving
  guard (program.facts.isEmpty && judgedPremisesHold program tc &&
    (dischargedPremises program tc).all Prod.snd && coveredAt program 0 4 "cur" tc)
  let report := checkRun program (cells := tc)
  guard (traceChecks program report && report.releasedOnce)
  return report.findings

/-- Use the site at the push, following its callee through the release of
the first displaced value. Both steps must write the same external slot. -/
def witnesses (moving : Bool) : Option (Bool × Bool) := do
  let (before, vals) ← arrival program (0, 4)
  let (_, caller) ← rootFrame before
  let body ← program.prog[caller.point.1]?
  let site ← body.nodes[caller.point.2]?
  let first ← pick program {} before
  let (_, callee) ← rootFrame first
  guard (callee.point == (1, 0))
  let slot := (Place.binding caller.act "runs").below [0, 0, Layout.slots, 0]
  let witness : Machine Pt → Option Bool := fun m => do
    let (st, f) ← rootFrame m
    let [_, g] := st.frames | none
    guard (f.act == callee.act && g.act == caller.act && g.point == (0, 5))
    let .ok _ evs _ := execRow st.reach (program.rowAt f.point f.act) m.store [] | none
    guard (externalWrites f evs == [slot])
    return nodeCovers (table moving) m vals f g slot true site
  let w ← witness first
  let (second, _) ← arrivalFrom program (1, 1) 400 0 first vals
  return (w, ← witness second)

#eval expectEq "fixed segment, run and frames" (findings false) (some [])
#eval expectEq "moving segment, run and frames" (findings true) (some [])
#eval expectEq "fixed segment, both writes" (witnesses false) (some (true, true))

/-- The same two writes, each searched among the places the written paths
of the call recorded along the run select (`callCovered`). -/
def callWitnesses (moving : Bool) : Option (Bool × Bool) := do
  let [first] ← callCovered program (1, 0) (table moving) | none
  let [second] ← callCovered program (1, 1) (table moving) | none
  return (first, second)

/-- The call resolves to one cover. Would excluding a segment anywhere
in its suffix still admit the control? -/
def bounds (moving : Bool) : Option (Bool × Bool) := do
  let (m, _) ← arrival program (0, 4)
  let (_, f) ← rootFrame m
  let tc := table moving
  let (_, a, node) ← nodeAt? tc program.prog program.pr 0 4
  let [.call _ [.ref p] _ _ false] := node.evs | none
  let [.cover anchor name suffix crossed] := resolve a p | none
  let l := Loc.cover anchor name suffix crossed
  let kept := l.boundedAt tc Sym.own m.store f.act
  return (kept, kept && !suffix.any fun | .segment .. => true | _ => false)

#eval expectEq "segment bound on anchor, then excluding a segment in the suffix"
  ([false, true].map bounds) [some (true, false), some (true, false)]

private theorem totalFromSecond (heap : Bool) (tag : Nat) (ps : Parts) :
    storedTotal (.agg heap tag ps) =
      match ps.get? 0, ps.get? 1 with
      | some (some _), some (some (.int _ _ n)) => some n.toNat
      | _, _ => none := by
  cases ps with
  | full x r =>
    cases r with
    | full y _ => cases y <;> rfl
    | _ => rfl
  | _ => rfl

private theorem totalKept {v v' : Owned} {j : Nat} {s : Path} {w : Option Owned}
    (h : v.setAt (Layout.slots :: j :: s) w = some v') : storedTotal v = storedTotal v' := by
  cases v with
  | agg heap tag ps =>
    simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    obtain ⟨ps', hs, rfl⟩ := WinFacts.map_some h
    rw [totalFromSecond, totalFromSecond, WinFacts.get?_set?_ne _ _ _ _ 0 hs (by decide),
      WinFacts.get?_set?_ne _ _ _ _ 1 hs (by decide)]
  | keyed entries =>
    simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    obtain ⟨_, rfl, _⟩ := Sparse.set_spec h
    rfl
  | _ => simp [Owned.setAt] at h

private theorem fixedLawful : LawfulCells (table false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ h
    exact h
  · intro _ _ _ _
    exact ⟨fun _ h => h, fun _ _ _ _ h => h⟩
  · intro _ _
    rfl
  · intro _ _
    rfl
  · intro t ht
    refine ⟨rfl, extentBound false t ht, ?_, ?_⟩
    · intro v v' j s w h i
      change extent false v i = extent false v' i
      simp [extent, boundary, totalKept h]
    · intro v i j a b a' b' lt hi hj
      change extent false v i = some (a, b) at hi
      change extent false v j = some (a', b') at hj
      by_cases hn : storedTotal v = some 2
      · cases j with
        | zero => omega
        | succ j =>
          cases j with
          | zero =>
            have : i = 0 := by omega
            simp [extent, hn, this] at hi hj
            omega
          | succ => simp [extent, hn] at hj
      · simp [extent, hn] at hi
  · intro _ _
    exact ⟨rfl, rfl⟩
  · rfl
  · intro t ht
    refine ⟨rfl, ?_⟩
    by_cases h : t = "Segments<u64>"
    · subst h
      exact absurd ht (by decide)
    · simp [table, h]

/- The first write moves the boundary, leaving the second write outside
the segment the caller selects. -/
private theorem movingNotLawful : ¬ LawfulCells (table true) := by
  intro h
  have store : (segmentRunOf 2 [0, 1, 2] [u 0, u 0]).setAt [Layout.slots, 0] (some (u 1)) =
      some (segmentRunOf 2 [0, 1, 2] [u 1, u 0]) := by
    simp [segmentRunOf, Layout.slots, Parts.ofList, Owned.setAt, Parts.get?, Parts.set?]
  have bad := h.segmentExtent_setAt "Segments<u64>" (by decide) store 0
  change extent true (segmentRunOf 2 [0, 1, 2] [u 0, u 0]) 0 =
    extent true (segmentRunOf 2 [0, 1, 2] [u 1, u 0]) 0 at bad
  simp [extent, storedTotal, boundary, segmentRunOf, Layout.slots, Parts.ofList, Owned.at?, Parts.get?,
    u] at bad

#eval expectEq "unstable cell loses coverage only after changing the first element"
  (witnesses true) (some (true, false))

/- Selected in the store the calling row left, the first segment holds the
first slot for both writes, whichever table moves its boundary [EFF-5]. -/
#eval expectEq "both writes under the call's selection, fixed and moving segment"
  ([false, true].map callWitnesses) [some (true, true), some (true, true)]

/-! ### Two segment indices through the same cursor [REF-4, EFF-5]

Keep the slot map injective and both extents stable. Only the second
segment changes, from [1, 2) to [0, 1). -/

def repeatedExtent : TypeCells T :=
  { table false with segmentExtent := fun _ v i => extent false v (if i == 1 then 0 else i) }

def twoSegments (second : Nat) : Lowered :=
  let b := program.prog.getD 0 {}
  let arg := fun i => via "cur" [.segment "Segments<u64>" i]
  let site := nd [.call 1 [.ref (arg 0), .ref (arg 1)] [arg 0] none false] [5]
  let cb : Body T := {
    params := [("p", "Range<u64>", .ref), ("q", "Range<u64>", .ref)]
    row := [rowWrites "p", rowReads "q"]
    nodes := [nd [retUnit] []] }
  let call : Row Pt → Row Pt := fun
    | .read r _ => .read r fun
      | .ref x => .read (x.below [Layout.bounds]) fun _ => .read r fun
        | .ref y =>
          let args := bindingsOf (some cb)
            [.range x [x.below [Layout.slots, 0]], .range y [y.below [Layout.slots, second]]]
          .read (y.below [Layout.bounds]) fun _ => .finish (.call (1, 0) args [] (0, 5))
        | _ => .outside "the second argument did not read a reference"
      | _ => .outside "the first argument did not read a reference"
    | _ => .outside "the call did not read its cursor"
  { prog := [{ b with nodes := b.nodes.set 4 site }, cb]
    facts := [(0, .ne 0 1)]
    patch := [((0, 4), call)] }

def segmentEntries (tc : TypeCells T) (second : Nat) : Option (Bool × Bool) := do
  let l := twoSegments second
  guard (judgedPremisesHold l tc && (dischargedPremises l tc).all Prod.snd &&
    coveredAt l 0 4 "cur" tc && selectionAgrees tc l (0, 4) && selectionRealizes tc l 4)
  let (before, vals) ← arrival l (0, 4)
  let (_, caller) ← rootFrame before
  guard ((Query.ne 0 1).holds tc (valOf vals caller.act) before.store caller.act)
  let after ← pick l {} before
  let (_, f) ← rootFrame after
  let cb ← l.prog[1]?
  let base := (Place.binding caller.act "runs").below [0, 0]
  let passed := fun x i =>
    match after.store.root? (.binding f.act (entryName x)) with
    | some (.range b es) => b == base && es == [base.below [Layout.slots, i]]
    | _ => false
  guard (f.point == (1, 0) && passed "p" 0 && passed "q" second)
  return (rowsApartHeld after.store cb f.act, selectionAgrees tc l (1, 0))

#eval expectEq "fixed segments, separate entries and agreement"
  (segmentEntries (table false) 1) (some (true, true))
#eval expectEq "repeated extent, shared entry slot and disagreement"
  (segmentEntries repeatedExtent 0) (some (false, false))

/-- The two separate requirements on a single extent still hold. -/
example (t : T) (ht : repeatedExtent.segmented t = true) :
    (∀ (v : Owned) (i a b : Nat), windowShaped repeatedExtent t v = true →
      repeatedExtent.segmentExtent t v i = some (a, b) → ∃ n, storedTotal v = some n ∧ a ≤ b ∧ b ≤ n) ∧
    (∀ (v v' : Owned) (j : Nat) (s : Path) (w : Option Owned),
      v.setAt (Layout.slots :: j :: s) w = some v' →
      ∀ i, repeatedExtent.segmentExtent t v i = repeatedExtent.segmentExtent t v' i) := by
  obtain ⟨_, bound, stable, _⟩ := fixedLawful.2.2.2.2.1 t ht
  constructor
  · intro v i a b shape hit
    exact bound v (if i == 1 then 0 else i) a b shape hit
  · intro v v' j s w edit i
    exact stable v v' j s w edit (if i == 1 then 0 else i)

/-- Segment 1 repeats segment 0's extent, so the later segment starts
before the earlier one ends [OP-13]. -/
example : ¬ LawfulCells repeatedExtent := by
  intro h
  have bad : 1 ≤ 0 := h.segmentExtent_ordered "Segments<u64>" (by decide) (full [u 0, u 0])
    0 1 0 1 0 1 (by decide) (by decide) (by decide)
  omega

end SegmentCall

/-- Probe only the outer caller's waiting diagnostic. Treating Pair as
primitive changes the protection of a whole local destination and may
also affect unrelated shape checks. -/
def waitingCellsAtDepth : Option (List Bool) := do
  let L := delegatePair.low
  let (m, vals) ← arrival L (2, 0)
  let (st, _) ← rootFrame m
  let [f, g, outer] := st.frames | none
  let x := Place.binding outer.act "x"
  let y := Place.binding outer.act "y"
  let word : TypeCells T := { cells with primitive := fun t => t == "Pair" || cells.primitive t }
  let fails := fun (tc : TypeCells T) (d : List Place) =>
    let fs := [f, { g with dests := d }, outer]
    (stackChecksWith tc L vals m fs fs [] [] none).contains
      ("FrameAgrees", "function 0 node 3: what the frame above writes")
  return [fails cells [], fails cells [x], fails word [x],
    fails word [x.below [0]], fails cells [y]]

#eval expectEq "saved destination under supplied cells at depth" waitingCellsAtDepth
  (some [false, true, false, true, false])

/-- Bind r to x.0, then to y.0. Replacing x leaves the latter reference valid. -/
def rebindBeforeWrite : Lowered :=
  { prog := [{
      locals := [("x", "Pair", .own), ("y", "Pair", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.init "y" (.agg false 0 [lit (u 3), lit (u 4)])] [2],
        nd [.formRef "r" (at_ "x" [.field 0])] [3],
        nd [.formRef "r" (at_ "y" [.field 0])] [4],
        nd [.call 1 [.ref (B "x")] [B "x"] none false] [5],
        nd [.scopeExit [["x", "y", "r"]]] [6],
        nd [retStatus 0] []] },
    { params := [("p", "Pair", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.assign (via "p") (.agg false 0 [lit (u 5), lit (u 6)]), .scopeExit []] [1],
        nd [retUnit] []] }] }

/-- Replace only the rebinding's write with a claim at the same binding. -/
def waitingClaimRebind : Lowered :=
  { rebindBeforeWrite with patch := [((0, 3), fun row =>
      match row with
      | .write p h next => .claim p (fun _ => some h) (fun _ => next)
      | _ => row)] }

#guard runPremises rebindBeforeWrite && cleanRun rebindBeforeWrite
#eval expectEq "write beside rebound reference" (waitingAt rebindBeforeWrite (1, 0))
  (some (true, [true], []))
#guard premisesHold waitingClaimRebind
#eval expectEq "claim in place of a binding" (firstUnrealized waitingClaimRebind)
  (some "function 0 node 3")
#eval expectEq "write after a claim" (waitingAt waitingClaimRebind (1, 0))
  (some (true, [true], ["function 0 node 5"]))

/- At the write, the trace still describes x.0. The store holds y.0. -/
#guard (match stepAt waitingClaimRebind (1, 0) with
  | some (m, _, .ok store evs _) =>
    let r := Root.binding ([], 0) "r"
    let q := fun x => (Place.binding ([], 0) x).below [0]
    ((lastBind m.trace r).map (·.2.1)) == some [q "x"] &&
      heldTargets m.store r == [q "y"] && refValid m.trace r && !refValid (m.afterRow [] store evs).trace r
  | _ => false)

/-- Pass all five slots of the paged storage as a run. The transfer writes
slot 4 in an exchange with itself, then passes only slots 0 to 3 to the
next iteration. Vary the second write, keeping every argument fixed. -/
def transferAfterWrite (v : Owned) : Lowered :=
  let allSlots := at_ "a" [.range "Paged<u64>" 0 5]
  let firstFour := via "p" [.range "Run<u64>" 0 4]
  let slot := via "p" [.index "Run<u64>" 4]
  let act : ActId := ([], 1)
  let q := (Place.binding ([], 0) "a").below [Layout.slots, 4]
  let p := Place.binding act "p"
  let moves : Row Pt :=
    .consume (Place.binding act (tempName "arg" 0)) fun more =>
      .write (Place.binding act "more") more <|
      .consume (Place.binding act (tempName "arg" 1)) fun h =>
        .write p h (.write (Place.binding act (entryName "p")) h (.finish (.goto (1, 0))))
  { prog := [{
      locals := [("a", "Paged<u64>", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 0, u 1, u 2, u 3, u 4])))] [1],
        nd [.call 1 [.own (lit (bool true)), .ref allSlots] [allSlots] none false] [2],
        nd [.scopeExit [["a"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("p", "Run<u64>", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.branch (B "more")] [1, 3],
        nd [.call 1 [.own (lit (bool false)), .ref firstFour] [firstFour] none true, .scopeExit [["more"]]] [2],
        nd [.swap slot slot, .transfer 1 2] [],
        nd [.scopeExit [["more", "p"]]] [4],
        nd [retUnit] []] }],
    facts := [(0, .le 0 5), (0, .leLen 5 (B "a")), (1, .le 0 4), (1, .leLen 4 (rp "p"))],
    patch := [((1, 2), fun _ => .read p fun _ => .read p fun _ =>
      .read q fun _ => .read q fun old => .write q old (.write q (.owned v) moves))] }

def transferGood := transferAfterWrite (u 4)
def transferMisfit := transferAfterWrite (strct [])

/- Both calls form their ranges at node 1 of their respective functions.
Check the bounds there. Only the composite transfer is unformed, even
when its preceding write puts back the right word. A step whose exchange
writes another value than the word it read does not realize the node
(`writesMatchSources`, #1637). -/
#guard [transferGood, transferMisfit].all fun L =>
  accepted cells L.pr L.prog && programArgsApart cells L.pr L.prog && (premisesMissed L).isEmpty &&
    factsHoldAt L (· == 1) && !programFormed cells L.pr L.prog && unformedNodes L == [(1, 2)] &&
    traceChecks L (checkRun L)
#guard runChecks transferGood
#guard firstUnrealized transferMisfit == some "function 1 node 2: what it writes"
#guard cleanRun transferGood
#guard (match stepAt transferMisfit (1, 2) with
  | some (m, f, .ok store _ _) =>
    let a := Place.binding ([], 0) "a"
    let firstFour := (List.range 4).map fun i => a.below [Layout.slots, i]
    holdsFitExcept cells m.store "Paged<u64>" a [] && !holdsFitExcept cells store "Paged<u64>" a [] &&
      heldTargets store (.binding f.act (entryName "p")) == firstFour && rangesWellFormed store &&
      firstFour.all (fun q => holdsFitExcept cells store "u64" q [])
  | _ => false)
#eval expectEq "typed slot before transfer" (waitingAt transferGood (1, 2))
  (some (true, [true, true], []))
#eval expectEq "untyped slot before transfer" (waitingAt transferMisfit (1, 2))
  (some (true, [true, true], ["function 0 node 2"]))

/-! ## A call between argument capture and handoff [FN-10]

The second reference parameter has no effect entry. Both references are
passed unchanged. The ordinary call writes the window twice, restoring
the first slot before the caller next runs. A call in the self-tail call's
node after it is not formed (`tailCallEnds`); a call in a node of its own
after the preparation leaves the prepared references when it suspends
(`stepLeaves`). -/

inductive WriterPoint where
  | afterTransfer
  | sameNode
  | nextNode

def waitingArgument (whereCalled : WriterPoint) (replacement : Owned) (reader : Bool := false) : Lowered :=
  let prepare : Ev T := .call 1 [.own (lit (bool false)), .ref (via "p"), .ref (via "r")]
    [via "p"] none true
  let writer : Ev T := .call 2 [.ref (via "p")] (if reader then [] else [via "p"]) none false
  let leave : Ev T := .scopeExit [["more", "p", "r"]]
  let transfer := nd [.transfer 1 3] []
  let body := match whereCalled with
    | .afterTransfer =>
      [nd [.branch (B "more")] [1, 3], nd [prepare, leave] [2], transfer, nd [writer] [4]]
    | .sameNode =>
      [nd [.branch (B "more")] [1, 4], nd [prepare, writer] [2], nd [leave] [3], transfer]
    | .nextNode =>
      [nd [.branch (B "more")] [1, 5], nd [prepare] [2], nd [writer] [3], nd [leave] [4], transfer]
  let initial := full [u 7]
  { prog := [{
      locals := [("w", "Slots<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit initial))] [1],
        nd [.call 1 [.own (lit (bool true)), .ref (B "w"), .ref (at_ "w" [.index "Slots<u64>" 0])]
          [B "w"] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("p", "Slots<u64>", .ref), ("r", "u64", .ref)],
      row := [rowWrites "p"],
      nodes := body ++ [nd [leave] [body.length + 1], nd [retUnit] []] },
    { params := [("q", "Slots<u64>", .ref)], row := [if reader then rowReads "q" else rowWrites "q"],
      nodes := if reader then [nd [.read (via "q")] [1], nd [retUnit] []] else [
        nd [.assign (via "q") (.leaf (lit replacement)), .scopeExit []] [1],
        nd [.assign (via "q") (.leaf (lit initial)), .scopeExit []] [2],
        nd [retUnit] []] }] }

/-- The middle frame's captured argument before and after a write.
The slot's type is independent of whether it currently holds a value. -/
def argumentAtWrite (L : Lowered) (j : Nat) : Option (List Bool × List Bool) := do
  let (m, _, .ok store _ _) ← stepAt L (2, j) | none
  let (st, _) ← rootFrame m
  let [_, g, outer] := st.frames | none
  let b ← L.prog[1]?
  let slot := (Place.binding outer.act "w").below [Layout.slots, 0]
  let types := stackRootTy L.prog { node := fun p => some p } st.frames
  let inspect := fun (s : Store) =>
    [heldTargets s (.binding g.act (tempName "arg" 2)) == [slot],
     holdsFitExcept cells s "u64" slot [], temporariesFit cells s b g.act [],
     typedAt cells s (types s) "u64" slot, entriesTyped cells s (types s) b g.act]
  return (inspect m.store, inspect store)

def handedOff := waitingArgument .afterTransfer (empty 1)
def keptSlot := waitingArgument .sameNode (full [u 9])
def lostSame := waitingArgument .sameNode (empty 1)
def lostNext := waitingArgument .nextNode (empty 1)
def interveningRead := waitingArgument .sameNode (empty 1) true

#guard runPremises handedOff && cleanRun handedOff

/-- Inspect the first adjacent pair before the callee acts, independently
of whether the graph and the row that pushed it met their premises. -/
def waitingFailures (L : Lowered) (fn : Nat) : Option (List String) := do
  let (m, vals) ← arrival L (fn, 0)
  let (st, f) ← rootFrame m
  let _ :: g :: _ := st.frames | none
  let checks := stackChecks L vals m st.frames [g] f.dests [] (some f)
  return checks.map Prod.snd

def interrupted := [lostSame, lostNext, keptSlot, interveningRead]

#guard interrupted.all fun L =>
  let r := checkRun L
  L.facts.isEmpty && (premisesMissed L).isEmpty && traceChecks L r && r.releasedOnce
#guard premisesHold lostNext && [lostSame, keptSlot, interveningRead].all fun L => !judgedPremisesHold L
#eval expectEq "a call after a self-tail call in its node, the nodes not formed"
  ([lostSame, keptSlot, interveningRead].map unformedNodes) (List.replicate 3 [(1, 1)])
#eval expectEq "suspension with captured references" (firstUnrealized lostNext)
  (some "function 1 node 2: what it leaves")
#eval expectEq "waiting with captured references even before a read-only call"
  (interrupted.map fun L => waitingFailures L 2)
  ([2, 3, 2, 2].map fun j => some [s!"function 1 node {j}: what the frame above writes"])

/-- Hold the empty set of callee writes fixed. The entry references
remain in the caller. Only a reference in an argument temporary precludes
waiting, including a range that names its base but has no elements. -/
def waitingArgumentKinds : Option (List Bool) := do
  let (m, _) ← arrival interveningRead (2, 0)
  let (st, f) ← rootFrame m
  let [_, g, outer] := st.frames | none
  let base := Place.binding outer.act "w"
  let without := (m.store.setRoot (.binding g.act (tempName "arg" 1)) none).setRoot
    (.binding g.act (tempName "arg" 2)) none
  let values : List (Option Held) := [none, some (.owned (u 7)), some (.ref base), some (.range base [])]
  return values.map fun h =>
    let store := without.setRoot (.binding g.act (tempName "arg" 2)) h
    waitsHeld cells interveningRead.prog interveningRead.pr store 1 g.point.2 g.act 2 f.act f.dests

#eval expectEq "argument kinds while waiting" waitingArgumentKinds (some [true, true, false, false])
#guard tailCallsTransfer handedOff.prog && [keptSlot, lostSame, lostNext].all fun L => !tailCallsTransfer L.prog
#eval expectNone "cases missing the transfer" (labeled.filterMap fun (n, c) =>
  if tailCallsTransfer c.low.prog then none else some n)
#eval expectEq "write after handoff" (waitingAt handedOff (2, 0)) (some (true, [true], []))
#eval expectEq "write preserving the slot" (waitingAt keptSlot (2, 0))
  (some (false, [true], ["function 1 node 2: what the frame above writes"]))
#eval expectEq "write before handoff, same node" (waitingAt lostSame (2, 0))
  (some (false, [true], ["function 1 node 2", "function 1 node 2: what the frame above writes"]))
#eval expectEq "write before handoff, next node" (waitingAt lostNext (2, 0))
  (some (false, [true], ["function 1 node 3", "function 1 node 3: what the frame above writes"]))
#guard [lostSame, lostNext].all fun L =>
  let fullSlot := [true, true, true, true, true]
  let vacant := [true, false, false, true, true]
  argumentAtWrite L 0 == some (fullSlot, vacant) && argumentAtWrite L 1 == some (vacant, fullSlot) &&
    (waitingAt L (2, 1)).any (fun (before, writes, failures) =>
      !before && writes == [true] &&
        some failures == waitingFailures L 2) &&
    ((checkRun L).of "RowEventsAgree").isEmpty

/-! ## A write above the destination of a copying update [OP-12, EFF-5] -/

/-- The first variant owns a window allocation. The second holds the
word whose value is copied into the update. -/
def eitherAllocated : Owned :=
  let window := match full [.int 8 false 1] with
    | .agg _ tag ps => Owned.agg true tag ps
    | v => v
  strct [window]

def copiedDestination (name : String) (reader : Bool := false) : Lowered :=
  let writeNode := fun v next => nd [.assign (via "p") (.leaf (lit v)), .scopeExit []] [next]
  { prog := [{
      locals := [("x", "Either", .own), ("y", "Either", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit eitherWord)), .init "y" (.leaf (lit eitherWord))] [1],
        nd [.update (at_ "x" [.payload 1 0]) 1 [.ref (B name)] (if reader then [] else [B name])] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] },
    { params := [("old", "u64", .own), ("p", "Either", .ref)], result := some "u64",
      row := [if reader then rowReads "p" else rowWrites "p"],
      nodes := if reader then [
        nd [.read (via "p")] [1],
        nd [.ret (some (.leaf (bare (B "old")))) none] []] else [
        writeNode eitherAllocated 1,
        writeNode eitherWord 2,
        nd [.ret (some (.leaf (bare (B "old")))) none] []] }] }

def destinationAtWrite (L : Lowered) (j : Nat) : Option (List Bool × List Bool) := do
  let (m, f, .ok store _ _) ← stepAt L (1, j) | none
  let (st, _) ← rootFrame m
  let [_, g] := st.frames | none
  let [d] := f.dests | none
  guard (d == (Place.binding g.act "x").below [0])
  let b ← L.prog[g.point.1]?
  let some a ← (analyzeBody cells (L.pr g.point.1) b).pass.ins[g.point.2]? | none
  let inspect := fun (s : Store) =>
    [(s.get? d).any Held.releaseWork, ownersLive s b g.act [d] [] a, ownersLive s b g.act [] [] a,
     fitsIn cells s b g.act [d] a]
  return (inspect m.store, inspect store)

def siblingDestination := copiedDestination "y"
def coveredDestination := copiedDestination "x"
def readDestination := copiedDestination "x" true

#guard runPremises readDestination && cleanRun readDestination
#guard runPremises siblingDestination && cleanRun siblingDestination
#guard judgedPremisesHold coveredDestination && runChecks coveredDestination && (checkRun coveredDestination).releasedOnce &&
  tailCallsTransfer coveredDestination.prog && ((checkRun coveredDestination).of "RowEventsAgree").isEmpty
#eval expectEq "replace the enum above the copied destination" (premisesMissed coveredDestination) ["refArgsApart"]
#eval expectEq "saved update destination at entry" (waitingFailures coveredDestination 1)
  (some ["function 0 node 2: what the frame above writes"])
#eval expectEq "write beside the pending word" (waitingAt siblingDestination (1, 0))
  (some (true, [true], []))
#eval expectEq "write above the pending word" (waitingAt coveredDestination (1, 0))
  (some (false, [true], ["function 0 node 2", "function 0 node 2: what the frame above writes"]))
#eval expectEq "ownership at the pending word" (destinationAtWrite coveredDestination 0)
  (some ([false, true, true, true], [true, false, true, true]))
#eval expectEq "ownership at restoration" (destinationAtWrite coveredDestination 1)
  (some ([true, false, true, true], [false, true, true, true]))

/-! ## A copied destination at a join [REF-1, OP-12] -/

/-- The true branch selects the local word. Only the other branch
names the caller's enum. The update's callee has no reference argument. -/
def joinedDestination : Lowered :=
  { prog := [{
      locals := [("e", "Either", .own)],
      nodes := [
        nd [.init "e" (.leaf (lit eitherAllocated))] [1],
        nd [.call 1 [.ref (B "e")] [B "e"] none false] [2],
        nd [.scopeExit [["e"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Either", .ref)], row := [rowWrites "p"],
      locals := [("x", "Either", .own), ("r", "Either", .ref), ("c", "bool", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit eitherWord)), .init "c" (.leaf (lit (bool true)))] [1],
        nd [.branch (B "c")] [2, 3],
        nd [.formRef "r" (B "x")] [4],
        nd [.formRef "r" (via "p")] [4],
        nd [.update (via "r" [.payload 1 0]) 2 [] []] [5],
        nd [.assign (via "p") (.leaf (lit eitherWord)), .scopeExit [["x", "c", "r", "p"]]] [6],
        nd [retUnit] []] },
    { params := [("old", "u64", .own)], result := some "u64",
      nodes := [nd [.ret (some (.leaf (bare (B "old")))) none] []] }] }

def otherDestination : Lowered :=
  { joinedDestination with patch := [((1, 4), patchRow (fun _ v => v) fun ctl =>
      match ctl with
      | .call e args _ r => .call e args [(Place.binding ([], 0) "e").below [0]] r
      | _ => ctl)] }

/-- Check the actual selection and the copied argument independently
of the control's proposed destination and its release work. -/
def selectedDestination (L : Lowered) : Option (Bool × Bool × Bool) := do
  let (_, f, .ok store _ (.call _ [("old", .owned v)] [d] _)) ← stepAt L (1, 4) | none
  let (c, _, node) ← nodeAt? cells L.prog L.pr 1 4
  let [.update p ..] := node.evs | none
  let .one q ← resolvePlace cells c.body Sym.own store f.act p | none
  guard (!targetConsumed c p && q == (Place.binding f.act "x").below [0])
  let some (.owned old) := store.get? q | none
  return (decide (old = v), d == q, (store.get? d).any Held.releaseWork)

#guard runPremises joinedDestination && cleanRun joinedDestination
#guard premisesHold otherDestination && traceChecks otherDestination (checkRun otherDestination)
#eval expectEq "save the untaken branch's field" (firstUnrealized otherDestination)
  (some "function 1 node 4: what it leaves")
#eval expectEq "copied from local word" (selectedDestination joinedDestination) (some (true, true, false))
#eval expectEq "reserve local word" (waitingAt joinedDestination (1, 4)) (some (true, [], []))

/- Pin both sides of the counterexample. No write entry could exclude
this row. The exact selection must distinguish the two controls before
the caller has to exempt the field that holds the allocation. -/
#eval expectEq "reserve the field of the untaken branch"
  (selectedDestination otherDestination, waitingAt otherDestination (1, 4))
  (some (true, false, true), some (true, [], ["function 0 node 2"]))

/-! ## The direction of the waiting-frame obligations -/

/-- Inspect every cut before a step and just after its row, on the same stack. -/
def orderedAt (L : Lowered) (pt : Pt) : Bool := Id.run do
  let some (m, _, .ok store _ _) := stepAt L pt | return false
  let some (st, _) := rootFrame m | return false
  let rec ordered : List (Frame Pt) → Bool
    | [] => true
    | f :: rest => olderFramesOutside m.store f rest && olderFramesOutside store f rest && ordered rest
  return ordered st.frames

#guard orderedAt narrowRowDelegate.low (2, 0) && orderedAt (rangeCall 0) (1, 0) &&
  orderedAt joinedDestination (1, 4) && orderedAt joinedDestination (2, 0) &&
  orderedAt createBelowCaller (1, 0)

/-- The younger frame can return into its caller. No older reference
or previously saved destination can name the younger frame. -/
def reversedOrder : Option (List Bool) := do
  let (m, _) ← arrival joinedDestination (2, 0)
  let (st, f) ← rootFrame m
  let [_, g, outer] := st.frames | none
  let young := Place.binding f.act "old"
  let localPlace := Place.binding g.act "x"
  guard (f.dests == [localPlace.below [0]])
  let changed := fun name h =>
    olderFramesOutside (m.store.setRoot (.binding g.act name) (some h)) f [g, outer]
  return [olderFramesOutside m.store f [g, outer], olderFramesOutside m.store g [outer],
    changed "r" (.ref young), changed (entryName "p") (.range young []),
    changed (tempName "arg" 0) (.range localPlace [young]),
    olderFramesOutside m.store { f with dests := [young] } [g, outer],
    olderFramesOutside m.store f [g, { outer with dests := [young] }],
    olderFramesOutside m.store f [{ g with act := f.act }, outer]]

#eval expectEq "order of references and saved results" reversedOrder
  (some [true, true, false, false, false, false, false, false])

example (v : WaitingView) (x y d : Place) (h : [x, y].all v.allows = true)
    (sep : [x, y].all (apartFromDest [d]) = true) :
    [y, x.below [0], y].all v.allows = true ∧
    [y, x.below [0], y].all (apartFromDest [d]) = true := by
  have narrow : WritesNarrow [x, y] [y, x.below [0], y] := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with eq | eq | eq <;> subst q
    · exact ⟨y, by simp, ov_covers_refl _⟩
    · exact ⟨x, by simp, ov_covers_below _ _⟩
    · exact ⟨y, by simp, ov_covers_refl _⟩
  exact ⟨narrow.keeps h, narrow.apart sep⟩

example (d : Place) (ws : List Place) (h : ws.all (apartFromDest [d]) = true) :
    ([] : List Place).all (apartFromDest [d]) = true :=
  WritesNarrow.apart (by intro q hq; cases hq) h

/-! ## The same function, resume point and whole primitive destination [OP-12] -/

/- Only a whole primitive own binding in this activation can rely on
`ownersLive` alone. Check each part of that condition independently. -/
#guard (let b : Body String := { locals := [("x", "u64", .own), ("y", "Pair", .own), ("r", "u64", .ref)] }
        let a : ActId := ([], 1)
        let x := Place.binding a "x"
        let protect := protectedDest cells b a
        protect [x] == [] && protect [] == [] &&
          [x.below [0], Place.binding ([], 0) "x", Place.binding a "y", Place.binding a "r"].all
            fun d => protect [d] == [d])

def mixedDestination (ordinary : Bool) (updateArg : String) : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own), ("c", "bool", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 7))), .init "y" (.leaf (lit (u 7))),
            .init "c" (.leaf (lit (bool ordinary)))] [1],
        nd [.branch (B "c")] [2, 3],
        nd [.call 1 [.own (lit (u 7)), .ref (B "x")] [B "x"] (some "x") false] [4],
        nd [.update (B "x") 1 [.ref (B updateArg)] [B updateArg]] [4],
        nd [.scopeExit [["x", "y", "c"]]] [5],
        nd [retStatus 0] []] },
    { params := [("old", "u64", .own), ("p", "u64", .ref)], result := some "u64",
      row := [rowWrites "p"], nodes := [
        nd [.assign (via "p") (.leaf (lit (u 9))), .scopeExit []] [1],
        nd [.ret (some (.leaf (bare (B "old")))) none] []] }] }

/-- Read the actual event before the push, then inspect the same saved
destination at entry and after the write, even for a rejected graph. -/
def mixedReservation (L : Lowered) (written : String) : Option (Bool × Bool × Bool) := do
  let (branch, _) ← arrival L (0, 1)
  let before ← pick L {} branch
  let (_, caller) ← rootFrame before
  let body ← L.prog[caller.point.1]?
  let node ← body.nodes[caller.point.2]?
  let update ← match node.evs.getLast? with
    | some (.call 1 _ _ _ false) => some false
    | some (.update _ 1 _ _) => some true
    | _ => none
  let d := Place.binding caller.act "x"
  let q := Place.binding caller.act written
  let cb ← L.prog[1]?
  let apart : Machine Pt → Option Bool := fun m => do
    let (st, f) ← rootFrame m
    let [_, g] := st.frames | none
    guard (g.act == caller.act && g.point == (0, 4) && f.point.1 == 1 && f.dests == [d])
    let [w] := writeEntryPlaces m.store cb f.act | none
    guard (w == q)
    return apartFromDest [d] w
  let entry ← pick L {} before
  let after ← pick L {} entry
  let .owned old ← entry.store.get? q | none
  let .owned newValue ← after.store.get? q | none
  guard (decide (old = u 7) && decide (newValue = u 9))
  return (update, (← apart entry), (← apart after))

#guard [true, false].all fun ordinary =>
  let L := mixedDestination ordinary "y"
  runPremises L && cleanRun L
#eval expectEq "ordinary return into the written word" (mixedReservation (mixedDestination true "y") "x")
  (some (false, false, false))
#eval expectEq "update beside the written word" (mixedReservation (mixedDestination false "y") "y")
  (some (true, true, true))
#eval expectEq "update of the written word" (mixedReservation (mixedDestination false "x") "x")
  (some (true, false, false))

/-! ## A copying update and two writes through one argument [EFF-5] -/

def pairUpdate (both : Bool) : Lowered :=
  let fields := if both then [1, 0] else [1]
  let write := fun i next => nd [.assign (via "p" [.field i]) (.leaf (lit (u 9))), .scopeExit []] [next]
  { prog := [{
      locals := [("x", "Pair", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [u 1, u 2])))] [1],
        nd [.update (at_ "x" [.field 0]) 1 [.ref (B "x")] (fields.map fun i => at_ "x" [.field i])] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("old", "u64", .own), ("p", "Pair", .ref)], result := some "u64",
      row := fields.map fun i => rowWrites "p" [.field i],
      nodes := [write 1 1] ++ (if both then [write 0 2] else []) ++
        [nd [.ret (some (.leaf (bare (B "old")))) none] []] }] }

#guard runPremises (pairUpdate false) && cleanRun (pairUpdate false)
#guard [pairUpdate true, mixedDestination false "x"].all fun L =>
  judgedPremisesHold L && runChecks L
#eval expectEq "second write to the copied field" (premisesMissed (pairUpdate true)) ["refArgsApart"]
#eval expectEq "update with a shared resume point" (premisesMissed (mixedDestination false "x")) ["refArgsApart"]

/-! ## A consuming update with separation only for the whole argument [EFF-5] -/

/-- At the update the derivation answers that p and q are apart. The callee
writes only q.0. The derivation gives no answer for p against q.0. -/
def consumingCaller : Body T :=
  { params := [("p", "Inner", .ref), ("q", "Pair", .ref)],
    row := [rowWrites "p", rowWrites "q" [.field 0]],
    nodes := [
      nd [.update (via "p") 2 [.ref (via "q")] [via "q" [.field 0]]] [1],
      nd [retUnit] []] }

def fieldWriter : Body T :=
  { params := [("old", "Inner", .own), ("r", "Pair", .ref)], result := some "Inner",
    row := [rowWrites "r" [.field 0]],
    nodes := [
      nd [.assign (via "r" [.field 0]) (.leaf (lit (u 9))), .scopeExit []] [1],
      nd [.ret (some (.leaf (mv (B "old")))) none] []] }

def consumingField : Lowered :=
  { prog := [{
      locals := [("x", "Inner", .own), ("y", "Pair", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [u 1]))), .init "y" (.leaf (lit (strct [u 2, u 3])))] [1],
        nd [.call 1 [.ref (B "x"), .ref (B "y")] [B "x", at_ "y" [.field 0]] none false] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] }, consumingCaller, fieldWriter],
    facts := [(1, .apart (rp "p") (rp "q"))] }

-- The original row names q.0 alone. Its caller never compared p with
-- all of q, so the answer on the shorter path lacks a ground at both
-- nodes. Keep the run and check every other finding as before.
#guard premisesHold consumingField
#eval expectEq "a field entry cannot justify separation of the whole argument"
  (let r := checkRun consumingField
   (r.machine.ended.isSome, r.exit, r.releasedOnce, r.findings))
  (true, some 0, true, [("ApartGround", "function 1 node 0"), ("ApartGround", "function 1 node 1")])

/-- The same consuming update, with a read of the whole argument on
return. Its caller compares writes(p) with reads(q) [EFF-5]. -/
def consumingFieldWithRead : Lowered :=
  let caller := { consumingCaller with
    row := consumingCaller.row ++ [rowReads "q"]
    nodes := consumingCaller.nodes.set 1 (nd [.read (via "q"), retUnit] []) }
  { consumingField with prog := consumingField.prog.set 1 caller }

#guard premisesHold consumingFieldWithRead && cleanRun consumingFieldWithRead

/-- Pin the only available selections at the actual push. -/
def consumingSelections (L : Lowered) : Option (Bool × Bool × Bool) := do
  let (m, f, .ok _ _ (.call _ _ [d] _)) ← stepAt L (1, 0) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 1 0
  let [e@(.update p 2 args _)] := node.evs | none
  let [.ref q] := args | none
  let [(0, .writes, path)] := substRow fieldWriter args 1 | none
  let [l] := resolve a p | none
  let [r] := resolve a q | none
  let [s] := resolve a path | none
  guard (targetConsumed c p && argumentsApart c a e &&
    (Query.apart (rp "p") (rp "q")).holds cells Sym.own m.store f.act)
  let (entry, _) ← arrival L (2, 0)
  let (_, g) ← rootFrame entry
  let [w] := writeEntryPlaces entry.store fieldWriter g.act | none
  let y := Place.binding ([], 0) "y"
  guard (g.dests == [d] && d == Place.binding ([], 0) "x" && w == y.below [0] && y.covers w)
  return (overlapsLoc cells c.proves l r, overlapsLoc cells c.proves l s, d.overlaps w)

#eval expectEq "whole argument, substituted field, concrete write"
  ([consumingField, consumingFieldWithRead].map consumingSelections)
  [some (false, true, false), some (false, true, false)]

example : updateWriteSelection (ctxAt cells (consumingField.pr 1) consumingCaller 0)
    (entryState consumingCaller) (via "p") fieldWriter [.ref (via "q")]
    (Place.binding ([], 0) "x") ((Place.binding ([], 0) "y").below [0]) := by
  refine ⟨0, via "q" [.field 0], .path (rp "p"), by decide, by decide, ?_⟩
  split
  · exact ⟨via "q", .path (rp "q"), Place.binding ([], 0) "y",
      rfl, by decide, by decide, by decide⟩
  · rename_i h
    exact (h (by decide)).elim

/-! ## Realizing a joined update, and a rebinding

Observe the actual step separately from its verdict. All symbols in these
rows are literals, or a loop head's identities, which the step is judged
under as the run values them (`ownAt`). Require the program premises and a
completed execution even for the changed rows. -/

def realizesAtPoint (L : Lowered) (pt : Pt) : Option Bool := do
  let (m, f, res@(.ok ..)) ← stepAt L pt | none
  guard (premisesHold L && traceChecks L (checkRun L))
  let (st, _) ← rootFrame m
  return stepRealizes cells (ownAt L pt) L.prog { node := some } L.pr pt.1 pt.2 m.store f.act (stepStoreBefore L m) st.frames res

def realizesAt (L : Lowered) (j : Nat) : Option Bool := realizesAtPoint L (0, j)

/-- The step check of `realizesAtPoint` without its premises, for a
program whose call typing refuses an argument. -/
def stepRealizesAt (L : Lowered) (pt : Pt) : Option Bool := do
  let (m, f, res@(.ok ..)) ← stepAt L pt | none
  let (st, _) ← rootFrame m
  return stepRealizes cells (ownAt L pt) L.prog { node := some } L.pr pt.1 pt.2 m.store f.act (stepStoreBefore L m) st.frames res

/-- At the join r holds x, though both x and y are possible statically.
The changed row still reads r, then takes y and passes y's value back to
the same function with y as its destination [REF-1, OP-12]. -/
def updateAtJoin : Lowered :=
  { prog := [{
      locals := [("x", "Inner", .own), ("y", "Inner", .own), ("c", "bool", .own), ("r", "Inner", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [u 1]))), .init "y" (.leaf (lit (strct [u 2])))] [1],
        nd [.init "c" (.leaf (lit (bool true)))] [2],
        nd [.branch (B "c")] [3, 4],
        nd [.formRef "r" (B "x")] [5],
        nd [.formRef "r" (B "y")] [5],
        nd [.update (via "r") 1 [] []] [6],
        nd [.scopeExit [["x", "y", "c", "r"]]] [7],
        nd [retStatus 0] []] }, keepInner] }

def takeOtherTarget : Lowered :=
  { updateAtJoin with patch := [((0, 5), fun row =>
      match row with
      | .read p k => .read p fun _ => k (.ref (Place.binding ([], 0) "y"))
      | _ => row)] }

def takesAtJoin (L : Lowered) (name : String) (n : Nat) : Bool := Id.run do
  let some (m, f, .ok store rows (.call (1, 0) [("old", .owned v)] [dest] (0, 6))) :=
    stepAt L (0, 5) | return false
  let some (.ref held _) := m.store.root? (.binding f.act "r") | return false
  let [read, take] := RowEvent.accesses rows | return false
  return held == Place.binding f.act "x" && read.place == Place.binding f.act "r" &&
    take.kind == .consume && take.updateTarget && take.place == dest &&
    dest == Place.binding f.act name && m.store.holds dest && !store.holds dest &&
    decide (v = strct [u n]) && updateArgMatches rows v

/-- Where the call returns, every frame agrees, and the binding written is
live though the reference the update names is not. -/
def resumesAtJoin (L : Lowered) (name : String) : Option (List Finding × Bool × Bool) := do
  let (m, _, _) ← stepAt L (0, 6)
  let (st, _) ← rootFrame m
  let b ← L.prog[0]?
  let a ← ((analyzeBody cells (L.pr 0) b).pass.ins[6]?).bind id
  return (stackChecks L [] m st.frames st.frames [] [] none, a.live.contains name, a.live.contains "r")

#guard takesAtJoin updateAtJoin "x" 1 && runPremises updateAtJoin
#eval expectEq "the resumed frame, the written binding's liveness and the reference's"
  (resumesAtJoin updateAtJoin "x") (some ([], true, false))
#guard takesAtJoin takeOtherTarget "y" 2
#eval expectEq "take and commit at the untaken target" (realizesAt takeOtherTarget 5) (some false)

/-- The same join for a copy update [OP-12]. The first read must be
through r at x. The second argument legitimately reads y. -/
def copyAtJoin : Lowered :=
  let b := joinedCall.prog.getD 0 {}
  let update := nd [.update (via "r") 1 [.own (bare (B "y"))] []] [6]
  { prog := { b with nodes := b.nodes.set 5 update } :: updateCopy.low.prog.drop 1 }

/-- Keep the resolution of r, the destination and the second argument.
Change the first operand's read, the value it passes, or both. -/
def changedCopy (otherRead otherValue : Bool) : Lowered :=
  { copyAtJoin with patch := [((0, 5), fun
      | .read p k => .read p fun h =>
        match k h with
        | .read q rest =>
          .read (if otherRead then Place.binding ([], 0) "y" else q) fun _ =>
            rest (.owned (u (if otherValue then 2 else 1)))
        | row => row
      | row => row)] }

def copiedAtJoin (L : Lowered) (source : String) (n : Nat) (target : String := "x") : Bool := Id.run do
  let some (m, f, .ok _ rows (.call (1, 0) [("a", .owned v), ("b", .owned w)] [dest] (0, 6))) :=
    stepAt L (0, 5) | return false
  let some (.ref held _) := m.store.root? (.binding f.act "r") | return false
  let [r, first, second] := RowEvent.accesses rows | return false
  return held == Place.binding f.act "x" && dest == Place.binding f.act target &&
    r.kind == .read && r.place == Place.binding f.act "r" && second.kind == .read &&
    first.kind == .read && !first.updateTarget && first.place == Place.binding f.act source &&
    second.place == Place.binding f.act "y" && decide (v = u n) && decide (w = u 2)

#guard runPremises copyAtJoin && copiedAtJoin copyAtJoin "x" 1
#guard copiedAtJoin (changedCopy true false) "y" 1
#guard copiedAtJoin (changedCopy false true) "x" 2
#guard copiedAtJoin (changedCopy true true) "y" 2
#eval expectEq "wrong copy read, right value" (realizesAt (changedCopy true false) 5) (some false)
#eval expectEq "right copy read, wrong value" (realizesAt (changedCopy false true) 5) (some false)
#eval expectEq "copy the other target into x" (realizesAt (changedCopy true true) 5) (some false)

/-- Read and pass x as before, changing only where the result lands. -/
def otherCopyDest : Lowered :=
  { copyAtJoin with patch := [((0, 5), patchRow (fun _ h => h) fun
      | .call entry args _ resume => .call entry args [Place.binding ([], 0) "y"] resume
      | ctl => ctl)] }

#guard copiedAtJoin otherCopyDest "x" 1 "y"
#eval expectEq "copy x and commit to y" (realizesAt otherCopyDest 5) (some false)

/-- s changes from y to x before the update. Both operands then read x.
The second read must not satisfy the check for the first [OP-12]. -/
def reboundCopy : Lowered :=
  let b := capturedCall.prog.getD 0 {}
  let update := nd [.formRef "s" (via "r"), .update (via "s") 1 [.own (bare (B "x"))] []] [6]
  { prog := copyAtJoin.prog.set 0 { b with nodes := b.nodes.set 5 update } }

def staleCopyRead : Lowered :=
  { reboundCopy with patch := [((0, 5), fun
      | .read r k => .read r fun h =>
        match k h with
        | .write s v (.read p get) => .write s v (.read p fun ref =>
          match get ref with
          | .read _ rest => .read (Place.binding ([], 0) "y") fun _ => rest (.owned (u 1))
          | row => row)
        | row => row
      | row => row)] }

def readsAfterRebind (L : Lowered) (source : String) : Bool := Id.run do
  let some (m, f, .ok store rows (.call (1, 0) [("a", .owned v), ("b", .owned w)] [dest] (0, 6))) :=
    stepAt L (0, 5) | return false
  let some (.ref old _) := m.store.root? (.binding f.act "s") | return false
  let some (.ref now _) := store.root? (.binding f.act "s") | return false
  let [_, _, s, first, second] := RowEvent.accesses rows | return false
  return old == Place.binding f.act "y" && now == Place.binding f.act "x" && dest == now &&
    s.place == Place.binding f.act "s" && first.place == Place.binding f.act source &&
    second.place == now && decide (v = u 1) && decide (w = u 1)

#guard runPremises reboundCopy && readsAfterRebind reboundCopy "x"
#guard readsAfterRebind staleCopyRead "y"
#eval expectEq "only the later operand reads the rebound target" (realizesAt staleCopyRead 5) (some false)

/-! ### The saved destination of a copying update [OP-12]

The loop can select either field of the pair. On its first iteration
the call reads field zero and returns that word. Only the saved
destination changes in the second run. The cover includes the whole
pair, but replacing it with the word loses the other field. -/

def coveredUpdate : Lowered :=
  { prog := [{
      locals := [("x", "Pair", .own), ("more", "bool", .own), ("cur", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [u 3, u 5])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "cur" (at_ "x" [.field 0])] [3],
        nd [.branch (B "more")] [4, 7],
        nd [.update (via "cur") 1 [] []] [5],
        nd [.formRef "cur" (at_ "x" [.field 1])] [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["x", "more", "cur"]]] [8],
        nd [retStatus 0] []] },
    { params := [("v", "u64", .own)], result := some "u64",
      nodes := [nd [.ret (some (.leaf (bare (B "v")))) none] []] }] }

def redirectedUpdate : Lowered :=
  { coveredUpdate with
    patch := [((0, 4), patchRow (fun _ v => v) fun
      | .call e args [q] r => .call e args [⟨q.root, []⟩] r
      | ctl => ctl)] }

/-- Check the read and the saved destination separately, including
the waiting stack just before the callee returns. -/
def updateReturnAt (L : Lowered) (path : List Nat) : Bool :=
  let x := Place.binding oneAct "x"
  match stepAt L (0, 4), stepAt L (1, 0) with
  | some (_, _, .ok _ evs (.call _ _ [d] _)), some (m, f, .ok _ _ (.ret [v])) =>
    d == x.below path && f.dests == [d] && natOf (.owned v) == 3 &&
      ((RowEvent.accesses evs).any fun a => a.kind == .read && a.place == x.below [0]) &&
      (match rootFrame m with
       | some (st, _) => (stackChecks L [] m st.frames st.frames [] [] none).isEmpty
       | none => false)
  | _, _ => false

#guard premisesHold coveredUpdate && coveredAt coveredUpdate 0 4 "cur"
#guard updateReturnAt coveredUpdate [0]
#guard realizedThroughout (checkRun coveredUpdate)
#eval expectEq "covered field update's rows, stack and trace" (checkUpdate coveredUpdate) []
#guard premisesHold redirectedUpdate && coveredAt redirectedUpdate 0 4 "cur"
#guard updateReturnAt redirectedUpdate []
#guard match stepAt redirectedUpdate (0, 5) with
  | some (m, f, _) =>
    (m.store.root? (.binding f.act "x")).any fun v => natOf v == 3
  | _ => false
#eval expectEq "redirected update's first frame disagreement"
  ((checkRun redirectedUpdate).of "FrameAgrees").head? (some "function 0 node 5")
#eval expectEq "redirect the covered field's update to its parent"
  (firstUnrealized redirectedUpdate) (some "function 0 node 4: what it leaves")

/-! ### A descriptor word beside a call's argument (#1148)

A caller's argument `w[0]` is selected through the ring's `head` and `cap`
words, which lie beside the selected slot. The probes ask which premise
keeps a callee from writing such a word while the argument is in use. A
`writes` entry on a word is judged apart from the slot. A take, the one
event that writes a word, needs an entry the judgment does not separate. -/
namespace DescriptorBeside

def fullRing : Owned := storage 2 2 0 [some (u 1), some (u 2)]
def slotArg : RPlace T := at_ "w" [.index "Ring<u64>" 0]

/-- The caller forms `r = &w[0]`, then calls function 1 with `args`,
recording `writes` as the call's written paths. -/
def callWith (args : List (Arg T)) (writes : List (RPlace T)) (callee : Body T) : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "w" (.leaf (lit fullRing))] [1],
        nd [.formRef "r" slotArg] [2],
        nd [.call 1 args writes none false] [3],
        nd [.scopeExit [["w", "r"]]] [4],
        nd [retStatus 0] []] }, callee] }

def wordOf (m : Nat) : RPlace T := at_ "w" [.measure m]

/-- The callee writes its second parameter only, under a row whose entry
for the first is `first`. -/
def writesSecond (first : RowEntry) : Body T :=
  { params := [("p", "Ring<u64>", .ref), ("q", "u64", .ref)],
    row := [first, rowWrites "q"],
    nodes := [
      nd [.assign (via "q") (.leaf (lit (u 9))), .scopeExit []] [1],
      nd [retUnit] []] }

/-- The callee takes the last element of its first parameter. -/
def takesLast (row : List RowEntry) : Body T :=
  { params := [("p", "Ring<u64>", .ref), ("q", "u64", .ref)], locals := [("x", "u64", .own)], row,
    nodes := [
      nd [.pop (via "p") "x"] [1],
      nd [.scopeExit [["x"]]] [2],
      nd [retUnit] []] }

/-- The words a take reads, and its length write, each named by a measure. -/
def wordRows : List RowEntry :=
  [rowReads "p" [.measure Layout.len], rowReads "p" [.measure Layout.cap], rowReads "p" [.measure Layout.head],
   rowWrites "p" [.measure Layout.len], rowWrites "q"]

def probe (L : Lowered) : Bool × List String × Bool × Bool :=
  let r := checkRun L
  (judgedPremisesHold L, premisesMissed L, realizedThroughout r, (r.of "FrameAgrees").isEmpty)

#eval expectEq "a field entry beside the slot argument is not judged apart"
  ((premisesMissed (callWith [.ref (B "w"), .ref slotArg] [at_ "w" [.field Layout.head], slotArg]
    (writesSecond (rowWrites "p" [.field Layout.head])))).contains "refArgsApart") true
#eval expectEq "a measure entry beside the slot argument, never written"
  (probe (callWith [.ref (B "w"), .ref slotArg] [wordOf Layout.head, slotArg]
    (writesSecond (rowWrites "p" [.measure Layout.head])))) (true, [], true, true)
#eval expectEq "a take whose row names the words alone"
  (premisesMissed (callWith [.ref (B "w"), .ref slotArg] [wordOf Layout.len, slotArg] (takesLast wordRows)))
  ["rowsCover"]
#eval expectEq "a take under the window's entry beside the slot argument"
  (premisesMissed (callWith [.ref (B "w"), .ref slotArg] [B "w", slotArg]
    (takesLast [rowWrites "p", rowWrites "q"]))) ["refArgsApart"]

end DescriptorBeside

/-! ## Release at termination (STOR-3, EXEC-2)

The composition needs just the facts of the frame invariant and the premises
the statement names, of a program that starts strands and shares objects as of
any other. Where the entry's caller lent no storage, every handle ends if no
object leads back to itself through the states left, and in every sequential
program (`OwnProgram.sequential`). Where it lent some, a handle left is of an
object that storage leads to. -/

example (hWF : ReachableWellFormed) (hRow : RowEventsAgree) (hEdge : EdgeKeepsAgreement)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) (m : Machine P)
    (hm : R.premises m) (hr : RowsKeepHandles R) (he : ExitsWalkTheirType R) (hs : StartsWalkTheirType R)
    (hg : programReleasesOwners R.tc R.pr R.prog = true) :
    HandlesEndedOrKept (Code.entryStart (P := P) R.code) m :=
  (releasedExactlyOnce_of_obligations hWF hRow hEdge R hRun m hm hr he hs hg).2.1

example (hWF : ReachableWellFormed) (hRow : RowEventsAgree) (hEdge : EdgeKeepsAgreement)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) (m : Machine P)
    (hm : R.premises m) (hr : RowsKeepHandles R) (he : ExitsWalkTheirType R) (hs : StartsWalkTheirType R)
    (hg : programReleasesOwners R.tc R.pr R.prog = true)
    (lent : (Code.entryStart (P := P) R.code).caller = [])
    (acyclic : ∀ o, ¬ Relation.TransGen (HeldByState m.store) o o) : AllHandlesEnded m :=
  (releasedExactlyOnce_of_obligations hWF hRow hEdge R hRun m hm hr he hs hg).2.1.allEnded
    (EntryStart.callerHandles_nil lent _) acyclic

example (hWF : ReachableWellFormed) (hRow : RowEventsAgree) (hEdge : EdgeKeepsAgreement)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) (hseq : R.prog.sequential = true)
    (start : Code.entryStart (P := P) R.code = {}) (m : Machine P)
    (hm : R.premises m) (hr : RowsKeepHandles R) (he : ExitsWalkTheirType R) (hs : StartsWalkTheirType R)
    (hg : programReleasesOwners R.tc R.pr R.prog = true) : AllHandlesEnded m :=
  allHandlesEnded_of_sequential hWF hRow hEdge R hRun hseq (by rw [start]; simp) (by rw [start]) m hm hr he hs hg

/-- info: 'Kernel.releasedExactlyOnce_of_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms releasedExactlyOnce_of_obligations

/-! ## Realizing calls and successive reference bindings -/

/-- Keep the argument read and go straight to the resume point. The call
row of the construct table requires entering the callee first. -/
def bypassCall (L : Lowered) (j : Nat) (next : Pt → Control Pt) : Lowered :=
  { L with patch := [((0, j), patchRow (fun _ h => h) fun
      | .call _ _ _ resume => next resume
      | ctl => ctl)] }

def skippedCall := bypassCall joinedCall 5 .goto

#guard (match stepAt skippedCall (0, 5) with
  | some (_, f, .ok _ [.access a _] (.goto (0, 6))) =>
    a.kind == .read && a.place == Place.binding f.act "r" && (stepAt skippedCall (1, 0)).isNone
  | _ => false)
#eval expectEq "go to the resume point without calling" (realizesAt skippedCall 5) (some false)
#eval expectEq "leave an empty scope without calling"
  (realizesAt (bypassCall joinedCall 5 (.scopeExit [] [])) 5) (some false)
#eval expectEq "skip an update whose first argument is copied"
  (realizesAt (bypassCall updateCopy.low 1 .goto) 1) (some false)

/-- Both rows finish with r naming y. Only the first binding differs [REF-1]. -/
def bindTwice : Lowered :=
  let b := joinedCall.prog.getD 0 {}
  { prog := [{ b with locals := b.locals.filter (·.1 != "c"), nodes := [
      b.nodes.getD 0 {},
      nd [.formRef "r" (B "x"), .formRef "r" (B "y")] [2],
      nd [.scopeExit [["x", "y", "r"]]] [3],
      nd [retStatus 0] []] }] }

def bindLastTwice : Lowered :=
  { bindTwice with patch := [((0, 1), patchRow (fun _ _ => .ref (Place.binding ([], 0) "y")) id)] }

/-- A value write produces the same access but no binding record. The
second write still establishes the correct final target. -/
def missingFirstBind : Lowered :=
  { bindTwice with patch := [((0, 1), fun
      | .write p _ next => .write p (.owned (u 1)) next
      | row => row)] }

def recordedPair (L : Lowered) (first : String) (j : Nat := 1) (name : String := "r")
    (source : Option String := none) : Bool := Id.run do
  let some (_, f, .ok store rows _) := stepAt L (0, j) | return false
  let writes ← match source with
    | none => pure rows
    | some x => do
      let .access a _ :: rest := rows | return false
      if a.kind != .read || a.place != Place.binding f.act x then return false
      pure rest
  let [.access .., .refBind r [p] ⟨none, []⟩, .access .., .refBind s [q] ⟨none, []⟩] := writes | return false
  let some (.ref last _) := store.root? r | return false
  return r == Root.binding f.act name && r == s && p == Place.binding f.act first &&
    q == Place.binding f.act "y" && last == q

#guard recordedPair bindTwice "x" && recordedPair bindLastTwice "y"
#eval expectEq "record each target in order" (realizesAt bindTwice 1) (some true)
#eval expectEq "record the final target twice" (realizesAt bindLastTwice 1) (some false)
#eval expectEq "omit the overwritten binding" (realizesAt missingFirstBind 1) (some false)

/-- All three leave the right value in r. Compare each record against
the static targets just after its own formation. -/
def bindingChecks (j : Nat) (L : Lowered) : Option (Bool × Bool) := do
  let (m, f, .ok store rows _) ← stepAt L (0, j) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 j
  let captures := nodeCaptures c Sym.own f.act (stepStoreBefore L m) a node.evs
  return (refBindsMatch c Sym.own m.store store f.act a node.evs rows captures,
    boundRefsHeld c.tc Sym.own m.store f.act store captures)

#eval expectEq "binding records and final store"
  ([bindTwice, bindLastTwice, missingFirstBind].map (bindingChecks 1))
  [some (true, true), some (false, true), some (false, true)]

private def bindingPrefixes (L : Lowered) : Option (List (Option (Option (List Place)))) := do
  let pt := (0, 1)
  let (m, f, .ok _ _ _) ← stepAt L pt | none
  let (st, _) ← rootFrame m
  [0, 1, 2].mapM fun n => do
    let .ok _ prior _ := execRow st.reach (Row.beforeAccess pt n (L.rowAt pt f.act)) m.store [] | none
    return ((boundSoFar f.act prior).lookup "r").map (Option.map Sel.places)

#eval do
  let x := [Place.binding oneAct "x"]
  let y := [Place.binding oneAct "y"]
  expectEq "ordinary rebind at its two access cuts"
    (bindingPrefixes bindTwice == some [none, some (some x), some (some y)]) true
  expectEq "writing the final binding twice changes the middle lookup"
    (bindingPrefixes bindLastTwice == some [none, some (some y), some (some y)]) true
  expectEq "omitting the first record leaves the middle lookup absent"
    (bindingPrefixes missingFirstBind == some [none, none, some (some y)]) true

-- The selection through p has one read before two binding writes.
private def payloadBindings : Lowered :=
  { prog := [{
      locals := [("e", "E", .own), ("p", "E", .ref), ("left", "u64", .ref), ("right", "u64", .ref)],
      nodes := [
        nd [.init "e" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.formRef "p" (B "e")] [2],
        nd [.selectRef (via "p") 0 [("left", 0), ("right", 1)]] [3],
        nd [.scopeExit [["e", "p", "left", "right"]]] [4],
        nd [retStatus 0] []] }],
    patch := [((0, 2), fun _ =>
      .read (Place.binding oneAct "p") fun
        | .ref q _ => writesRow oneAct [("left", .ref (q.below [0])), ("right", .ref (q.below [1]))]
            (.finish (.goto (0, 3)))
        | _ => .outside "expected a reference to the scrutinee")] }

private def payloadBindingCuts : Option Bool := do
  let pt := (0, 2)
  let (m, f, .ok _ rows _) ← stepAt payloadBindings pt | none
  let (c, a, node) ← nodeAt? cells payloadBindings.prog payloadBindings.pr 0 2
  let [.access read _, .access first _, .refBind left [p] ⟨none, []⟩, .access second _, .refBind right [q] ⟨none, []⟩] := rows
    | none
  let [leftCapture, rightCapture] := nodeCaptures c Sym.own f.act (stepStoreBefore payloadBindings m) a node.evs
    | none
  let some (leftStore, leftSel, _) := leftCapture.formed | none
  let some (rightStore, rightSel, _) := rightCapture.formed | none
  let middle ← stepStoreBefore payloadBindings m 2
  let e := Place.binding f.act "e"
  return read.place == Place.binding f.act "p" &&
    first.place == Place.binding f.act "left" && second.place == Place.binding f.act "right" &&
    left == Root.binding f.act "left" && right == Root.binding f.act "right" &&
    p == e.below [0] && q == e.below [1] && (Held.ref p).selects leftSel && (Held.ref q).selects rightSel &&
    (leftStore.root? left).isNone && (rightStore.root? left).isNone &&
    (middle.root? left).any (fun h => h.selects (.one p))

#eval expectEq "payload binders share their incoming snapshot"
  (payloadBindingCuts, realizesAt payloadBindings 2) (some true, some true)

/-- At the join both x and y are static targets of the first binding.
Only x is the selection captured through r before s is rebound [REF-1]. -/
def bindAtJoin : Lowered :=
  let b := joinedCall.prog.getD 0 {}
  let binds := nd [.formRef "s" (via "r"), .formRef "s" (B "y")] [6]
  let leave := nd [.scopeExit [["x", "y", "c", "r", "s"]]] [7]
  { prog := [{ b with
      locals := b.locals ++ [("s", "u64", .ref)]
      nodes := (b.nodes.set 5 binds).set 6 leave }] }

def bindOtherAtJoin : Lowered :=
  { bindAtJoin with patch := [((0, 5), patchRow (fun _ _ => .ref (Place.binding ([], 0) "y")) id)] }

def firstBindingChoices (L : Lowered) : Bool := Id.run do
  let some (m, f, .ok _ _ _) := stepAt L (0, 5) | return false
  let some (.ref held _) := m.store.root? (.binding f.act "r") | return false
  let some (c, a, node) := nodeAt? cells L.prog L.pr 0 5 | return false
  let some ls := boundTargets c "s" a (node.evs.take 1) | return false
  return held == Place.binding f.act "x" && ["x", "y"].all fun name =>
    ls.any fun l => locHolds cells Sym.own m.store f.act l [Place.binding f.act name] none

#guard firstBindingChoices bindAtJoin && recordedPair bindAtJoin "x" 5 "s" (some "r")
#guard firstBindingChoices bindOtherAtJoin && recordedPair bindOtherAtJoin "y" 5 "s" (some "r")
#eval expectEq "first capture through the joined reference" (realizesAt bindAtJoin 5) (some true)
#eval expectEq "overwritten capture from the untaken arm" (realizesAt bindOtherAtJoin 5) (some false)
#eval expectEq "joined binding records and final store" ([bindAtJoin, bindOtherAtJoin].map (bindingChecks 5))
  [some (true, true), some (false, true)]

/-- The first page has one element on entry and two at formation through
the rebound r. Both lengths are below the fixture's page size [REF-4]. -/
def pageAfterRebind : Lowered :=
  { prog := [{
      locals := [("x", "Paged<u64>", .own), ("y", "Paged<u64>", .own),
        ("r", "Paged<u64>", .ref), ("s", "Range<u64>", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1]))), .init "y" (.leaf (lit (full [u 2, u 3])))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.formRef "r" (B "y"), .formRef "s" (via "r" [.page "Paged<u64>" 0])] [3],
        nd [.scopeExit [["x", "y", "r", "s"]]] [4],
        nd [retStatus 0] []] }] }

/-- Compare the page stored by the machine with the extent given by the
length expression in RangeLenIsDifference, at page zero. -/
def pageLengths : Option (Nat × Nat) := do
  let (m, f, .ok store rows _) ← stepAt pageAfterRebind (0, 2) | none
  let some (.range q es _) := store.root? (.binding f.act "s") | none
  guard (q == Place.binding f.act "y" && (RowEvent.accesses rows).any fun a =>
    a.kind == .read && a.place == q.below [Layout.len])
  let (c, input, node) ← nodeAt? cells pageAfterRebind.prog pageAfterRebind.pr 0 2
  let before := stepStoreBefore pageAfterRebind m
  let rebound ← before 1
  let some (.ref selected _) := rebound.root? (.binding f.act "r") | none
  guard (selected == q && wordAt rebound selected Layout.len == some 2)
  let (base, n) ← Kernel.pageBaseLen c Sym.own f.act before input node.evs (via "r")
  guard (base == q)
  return (es.length, min (cells.pageSize "Paged<u64>") n)

#guard runPremises pageAfterRebind
#eval expectEq "page extent at formation" pageLengths (some (2, 2))

/-- The pop shortens y before s captures page zero [REF-4]. An optional
re-slice overwrites s while preserving its first element. A take writes y's
length, and the model has no fact about y after it: the capture is judged in
the row after the take (`split`), where the row's entry facts describe y. In
the take's own row the bound is asked of the state before the capture, which
the entry facts no longer describe, and the judgment refuses it [OP-4, REF-4]. -/
def pageAfterPop (reslice : Bool) (split : Bool := false) : Lowered :=
  let page := at_ "y" [.page "Paged<u64>" 0]
  let take : Ev T := .pop (B "y") "x"
  let capture : List (Ev T) := .formRef "s" page ::
    (if reslice then [.formRange "s" (via "s") 0 1] else [])
  let exit : Ev T := .scopeExit [["y", "x", "s"]]
  { prog := [{
      locals := [("y", "Paged<u64>", .own), ("x", "u64", .own), ("s", "Range<u64>", .ref)],
      nodes :=
        if split then
          [nd [.init "y" (.leaf (lit (full [u 1, u 2])))] [1], nd [take] [2], nd capture [3],
            nd [exit] [4], nd [retStatus 0] []]
        else
          [nd [.init "y" (.leaf (lit (full [u 1, u 2])))] [1], nd (take :: capture) [2],
            nd [exit] [3], nd [retStatus 0] []] }],
    facts := if reslice then [(0, .le 0 1), (0, .leLen 1 page)] else [] }

/-- Change only the first range write. The subsequent slice still takes
one element from the reference actually written. -/
def keepRemovedSlot : Row Pt → Row Pt
  | .read p k => .read p fun v => keepRemovedSlot (k v)
  | .consume p k mark => .consume p (fun v => keepRemovedSlot (k v)) mark
  | .write p (.range q es _) next => .write p (.range q (es ++ [q.below [Layout.slots, 1]])) next
  | .write p v next => .write p v (keepRemovedSlot next)
  | row => row

/-- The capture's row is node 1, or node 2 where the take has its own row. -/
def captureNode (split : Bool) : Nat := if split then 2 else 1

def stalePageAfterPop (split : Bool := false) : Lowered :=
  { pageAfterPop true split with patch := [((0, captureNode split), keepRemovedSlot)] }

/-- The capture's row: y's length before and after it, the page's slot, and the
records it writes. -/
def popCaptures (L : Lowered) (split : Bool := false) : Option (List (List Place)) := do
  let j := captureNode split
  let (m, f, .ok store rows _) ← stepAt L (0, j) | none
  let y := Place.binding f.act "y"
  let s := Root.binding f.act "s"
  let some (.range q es _) := store.root? s | none
  guard (q == y && es == [y.below [Layout.slots, 0]] &&
    wordAt m.store y Layout.len == some (if split then 1 else 2) && wordAt store y Layout.len == some 1 &&
    !store.holds (y.below [Layout.slots, 1]) && factsHoldAt L (· == j))
  return rows.filterMap fun
    | .refBind r ts ⟨some b, []⟩ => if r == s && b == y then some ts else none
    | _ => none

#guard (
  let y := Place.binding ([], 0) "y"
  let a := y.below [Layout.slots, 0]
  let b := y.below [Layout.slots, 1]
  popCaptures (pageAfterPop false) == some [[a]] &&
    popCaptures (pageAfterPop true) == some [[a], [a]] &&
    popCaptures (stalePageAfterPop) == some [[a, b], [a]] &&
    popCaptures (pageAfterPop false true) true == some [[a]] &&
    popCaptures (pageAfterPop true true) true == some [[a], [a]] &&
    popCaptures (stalePageAfterPop true) true == some [[a, b], [a]])

#eval expectEq "capture the shortened page" (realizesAt (pageAfterPop false true) 2) (some true)
#eval expectEq "slice the shortened page" (realizesAt (pageAfterPop true true) 2) (some true)
#eval expectEq "overwrite a page containing the removed slot" (realizesAt (stalePageAfterPop true) 2) (some false)
#eval expectEq "page records and final store after pop"
  ([pageAfterPop false true, pageAfterPop true true, stalePageAfterPop true].map (bindingChecks 2))
  [some (true, true), some (true, true), some (false, true)]

/-- A ring of capacity three that holds two elements from head two, so the
element at offset zero is in the last slot and the one at offset one in the
first. One row forms `r = &w[0]` and `r2 = &r^`, writes the element through
`r2` and then takes the last element. -/
def wrappedRing : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("y", "u64", .own), ("r", "u64", .ref), ("r2", "u64", .ref)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 3 2 [some (u 1), none, some (u 3)])))] [1],
        nd [.formRef "r" (at_ "w" [.index "Ring<u64>" 0]), .formRef "r2" (via "r"),
          .assign (via "r2") (.leaf (lit (u 9))), .pop (B "w") "y"] [2],
        nd [.scopeExit [["w", "y", "r", "r2"]]] [3],
        nd [retStatus 0] []] }] }

/- At each event boundary of these runs each valid reference selects filled
slots (`RowBoundarySelected`): a subscript of a ring and a reference that
inherits its slot, before an end take in the same row; a range sliced again
through a loop's cover; and a page and its slice after an end take.
`SegmentCall.findings` checks a run of segments, and `slotBeforeTake` a
subscript below a cover across an end take. -/
#eval expectEq "selected slots at event boundaries: ring, sliced range, page"
  ([wrappedRing, OwnCounter.resliced, pageAfterPop true true].map fun L =>
    let r := checkRun L
    (OwnCounter.premisesHold L, r.exit, r.rowStatements))
  (List.replicate 3 (true, some 0, []))

/- The same captures in the take's own row are refused at the capture: the
bound the entry facts give describes y before the take. -/
#eval expectEq "a page captured in the row of the take that shortens its base"
  ([pageAfterPop false, pageAfterPop true, stalePageAfterPop].map fun L =>
    (judgedPremisesHold L, (rejectionsOf L).take 1))
  [(false, ["OP-4 at node 1"]), (false, ["OP-4 at node 1"]), (false, ["OP-4 at node 1"])]

def poppedPageLen : Option Nat := do
  let L := pageAfterPop false
  let (m, f, .ok ..) ← stepAt L (0, 1) | none
  let (c, input, node) ← nodeAt? cells L.prog L.pr 0 1
  let (base, n) ← Kernel.pageBaseLen c Sym.own f.act (stepStoreBefore L m) input node.evs (B "y")
  guard (base == Place.binding f.act "y")
  return n

#eval expectEq "page descriptor after pop" poppedPageLen (some 1)

/-- The callee receives the single slot left by the removal, through
the page formed after the take's row [OP-10, REF-1, REF-4]. -/
def passShortPage (split : Bool := false) : Lowered :=
  let k := captureNode split
  let b := (pageAfterPop false split).prog.getD 0 {}
  let es := (b.nodes.getD k {}).evs
  let call := nd (es ++ [.call 1 [.ref (via "s")] [] none false]) [k + 1]
  { prog := [{ b with nodes := b.nodes.set k call },
      { params := [("p", "Range<u64>", .ref)], nodes := [nd [retUnit] []] }] }

#guard popCaptures (passShortPage) == some [[(Place.binding ([], 0) "y").below [Layout.slots, 0]]]
#guard popCaptures (passShortPage true) true == some [[(Place.binding ([], 0) "y").below [Layout.slots, 0]]]
#guard bindingChecks 2 (passShortPage true) == some (true, true)
#guard exactArgument (passShortPage true) (0, 2) 0 == some (false, true)
#eval expectEq "pass the page formed after pop" (realizesAt (passShortPage true) 2) (some true)
#eval expectEq "pass the page formed in the take's row"
  (judgedPremisesHold passShortPage, (rejectionsOf passShortPage).take 1) (false, ["OP-4 at node 1"])

/-- Equal lengths let a read of the other descriptor give the same page.
Check the access itself as well as the captured range [EXEC-5, REF-4]. -/
def joinedPage : Lowered :=
  { prog := [{
      locals := [("x", "Paged<u64>", .own), ("y", "Paged<u64>", .own),
        ("c", "bool", .own), ("r", "Paged<u64>", .ref), ("s", "Range<u64>", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1]))), .init "y" (.leaf (lit (full [u 2])))] [1],
        nd [.init "c" (.leaf (lit (bool true)))] [2],
        nd [.branch (B "c")] [3, 4],
        nd [.formRef "r" (B "x")] [5],
        nd [.formRef "r" (B "y")] [5],
        nd [.formRef "s" (via "r" [.page "Paged<u64>" 0])] [6],
        nd [.scopeExit [["x", "y", "c", "r", "s"]]] [7],
        nd [retStatus 0] []] }] }

def otherPageLen : Lowered :=
  { joinedPage with patch := [((0, 5), fun
      | .read p k => .read p fun h =>
        match k h with
        | .read _ rest => .read ((Place.binding ([], 0) "y").below [Layout.len]) rest
        | row => row
      | row => row)] }

def pageReadFrom (L : Lowered) (name : String) : Bool := Id.run do
  let some (m, f, .ok store rows _) := stepAt L (0, 5) | return false
  let some (.ref q _) := m.store.root? (.binding f.act "r") | return false
  let some (.range base es _) := store.root? (.binding f.act "s") | return false
  let [r, a, w] := RowEvent.accesses rows | return false
  let src := Place.binding f.act name
  return q == Place.binding f.act "x" && base == q && es == [q.below [Layout.slots, 0]] &&
    r.kind == .read && r.place == Place.binding f.act "r" &&
    wordAt m.store q Layout.len == some 1 && wordAt m.store src Layout.len == some 1 &&
    a.kind == .read && a.place == src.below [Layout.len] &&
    w.kind == .write && w.place == Place.binding f.act "s"

#guard pageReadFrom joinedPage "x" && pageReadFrom otherPageLen "y"
#guard runPremises joinedPage
#eval expectEq "read the selected page descriptor" (realizesAt otherPageLen 5) (some false)

/-- Redirect just the access at the given position to the other owner's
length. The two pages have the same extent [EXEC-5, REF-4]. -/
def readOtherLength : Nat → Row Pt → Row Pt
  | 0, .read _ k => .read ((Place.binding ([], 0) "y").below [Layout.len]) k
  | n + 1, .read p k => .read p fun h => readOtherLength n (k h)
  | n + 1, .write p h next => .write p h (readOtherLength n next)
  | _, row => row

/-- Check the read independently of the exact argument. The binding
of r selects x, and the argument holds x's single slot in both rows. -/
def pageArgumentFrom (L : Lowered) (pt : Pt) (arg pos : Nat) (src : String) : Bool := Id.run do
  let some (m, f, .ok _ rows _) := stepAt L pt | return false
  let some (.ref q _) := m.store.root? (.binding f.act "r") | return false
  let some a := (RowEvent.accesses rows)[pos]? | return false
  let owner := Place.binding ([], 0) src
  return q == Place.binding ([], 0) "x" && wordAt m.store q Layout.len == some 1 &&
    wordAt m.store owner Layout.len == some 1 && a.kind == .read &&
    a.place == owner.below [Layout.len] && exactArgument L pt arg == some (true, true)

/-- Bind s before evaluating the call's numeric operand and its reference
argument. The update takes the same operands [REF-4, OP-12]. -/
def callWithPageArg (update : Bool) (part : RPlace T) : Lowered :=
  let b := joinedPage.prog.getD 0 {}
  let page := via "r" [.page "Paged<u64>" 0]
  let call : Ev T := if update then .update (B "n") 1 [.ref part] []
    else .call 1 [.own (bare (B "n")), .ref part] [] none false
  let nodes := b.nodes.take 5 ++ [
    nd [.init "n" (.leaf (lit (u 3))), .formRef "s" page, call] [6],
    nd [.scopeExit [["x", "y", "c", "r", "n", "s"]]] [7], nd [retStatus 0] []]
  { prog := [{ b with locals := b.locals ++ [("n", "u64", .own)], nodes },
      { params := [("old", "u64", .own), ("part", "Range<u64>", .ref)],
        result := if update then some "u64" else none,
        nodes := [nd [if update then .ret (some (.leaf (bare (B "old")))) none else retUnit] []] }] }

/-- Forming the page again must read x.len again, after the numeric
operand, even though the binding of s already read it. -/
def directPageArg (update : Bool) := callWithPageArg update (via "r" [.page "Paged<u64>" 0])

def wrongDirectPageArg (update : Bool) : Lowered :=
  { directPageArg update with patch := [((0, 5), readOtherLength 6)] }

#guard [false, true].all fun update =>
  let arg := if update then 0 else 1
  runPremises (directPageArg update) &&
    pageArgumentFrom (directPageArg update) (0, 5) arg 6 "x" &&
    pageArgumentFrom (wrongDirectPageArg update) (0, 5) arg 6 "y"
#eval expectEq "page formed in an ordinary call" (realizesAt (wrongDirectPageArg false) 5) (some false)
#eval expectEq "page formed after the update operand" (realizesAt (wrongDirectPageArg true) 5) (some false)

/-- The self-tail call passes both window parameters on, then evaluates
its last argument at the join [FN-10]. -/
def tailPageWith (part : RPlace T) : Lowered :=
  { prog := [{
      locals := [("x", "Paged<u64>", .own), ("y", "Paged<u64>", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1]))), .init "y" (.leaf (lit (full [u 2])))] [1],
        nd [.call 1 [.own (lit (bool true)), .ref (B "x"), .ref (B "y"),
          .ref (at_ "y" [.page "Paged<u64>" 0])] [] none false] [2],
        nd [.scopeExit [["x", "y"]]] [3], nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("p", "Paged<u64>", .ref),
        ("q", "Paged<u64>", .ref), ("s", "Range<u64>", .ref)],
      locals := [("r", "Paged<u64>", .ref)], row := [rowReads "p", rowReads "q"],
      nodes := [
        nd [.branch (B "more")] [1, 6],
        nd [.branch (B "more")] [2, 3],
        nd [.formRef "r" (via "p")] [4],
        nd [.formRef "r" (via "q")] [4],
        nd [.call 1 [.own (lit (bool false)), .ref (via "p"), .ref (via "q"), .ref part] [] none true,
          .scopeExit [["more", "p", "q", "s", "r"]]] [5],
        nd [.transfer 1 4] [], nd [retUnit] []] }] }

def tailPageArg := tailPageWith (via "r" [.page "Paged<u64>" 0])

def wrongTailPageArg : Lowered :=
  { tailPageArg with patch := [((1, 4), readOtherLength 3)] }

#guard runPremises tailPageArg && pageArgumentFrom tailPageArg (1, 4) 3 3 "x"
#guard pageArgumentFrom wrongTailPageArg (1, 4) 3 3 "y"
#eval expectEq "page formed for a self-tail temporary" (realizesAtPoint wrongTailPageArg (1, 4)) (some false)

/-- Passing s itself only reads the reference. A second referent step
after resolution has no reference to select [TYPE-7, REF-1]. The
fixture lowering leaves that step's selection unchanged. -/
def passesCapturedPage (L : Lowered) : Bool := Id.run do
  let some (_, f, .ok _ rows _) := stepAt L (1, 4) | return false
  let reads := (RowEvent.accesses rows).filter (·.kind == .read)
  return reads.map (·.place) == ["p", "q", "s"].map (Place.binding f.act) &&
    exactArgument L (1, 4) 3 == some (true, true)

#guard passesCapturedPage (tailPageWith (via "s")) && runPremises (tailPageWith (via "s"))
#guard passesCapturedPage (tailPageWith (via "s" [.deref]))
/-- Call typing refuses the second referent step (`argumentReferentTyped`,
#930), so the program misses exactly `callsTyped`; the step check refuses it
as well. -/
def extraReferent (L : Lowered) (pt : Pt) : Bool × Option Bool :=
  (missesOnly L ["callsTyped"], stepRealizesAt L pt)

#eval expectEq "unresolved referent in a self-tail temporary"
  (extraReferent (tailPageWith (via "s" [.deref])) (1, 4)) (true, some false)

/-- The page passed to s captures the new length of p. Its temporary
and the subsequent transfer must both keep the one remaining slot
[OP-10, REF-4, FN-10]. The take of p's last element writes p's length, so the
call that passes the page is judged in the row after it (`split`); in the
take's own row the bound is asked of the state before the argument, which the
entry facts no longer describe, and the judgment refuses it [OP-4]. -/
def tailPageAfterPop (split : Bool := false) : Lowered :=
  let take : Ev T := .pop (via "p") "last"
  let pass : Ev T := .call 1 [.own (lit (bool false)), .ref (via "p"),
    .ref (via "p" [.page "Paged<u64>" 0])] [via "p"] none true
  let exit : Ev T := .scopeExit [["more", "p", "s", "last"]]
  { prog := [{
      locals := [("x", "Paged<u64>", .own), ("y", "Paged<u64>", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1, u 2]))), .init "y" (.leaf (lit (full [u 3])))] [1],
        nd [.call 1 [.own (lit (bool true)), .ref (B "x"),
          .ref (at_ "y" [.page "Paged<u64>" 0])] [B "x"] none false] [2],
        nd [.scopeExit [["x", "y"]]] [3], nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("p", "Paged<u64>", .ref), ("s", "Range<u64>", .ref)],
      locals := [("last", "u64", .own)], row := [rowWrites "p"],
      nodes :=
        if split then
          [nd [.branch (B "more")] [1, 4], nd [take] [2], nd [pass, exit] [3],
            nd [.transfer 1 3] [], nd [retUnit] []]
        else
          [nd [.branch (B "more")] [1, 3], nd [take, pass, exit] [2],
            nd [.transfer 1 3] [], nd [retUnit] []] }] }

/-- The call at node `call` of the callee passes the page of the shortened p:
its argument temporary holds just slot zero, whose length was `before` when the
step began, and the transfer after it copies that page to s. The page the
argument names selects the temporary's slot before the step only where the take
already shortened p. -/
def shortenedTemporary (L : Lowered) (call before : Nat) : Bool := Id.run do
  let some (m, f, .ok store _ _) := stepAt L (1, call) | return false
  let some (.range base slots _) := store.root? (.binding f.act (tempName "arg" 2)) | return false
  let some (_, _, .ok passed _ _) := stepAt L (1, call + 1) | return false
  let some (.range q es _) := passed.root? (.binding f.act "s") | return false
  return base == Place.binding ([], 0) "x" && wordAt m.store base Layout.len == some before &&
    wordAt store base Layout.len == some 1 && slots == [base.below [Layout.slots, 0]] &&
    q == base && es == slots && exactArgument L (1, call) 2 == some (before == 1, true)

#guard shortenedTemporary (tailPageAfterPop true) 2 1 && premisesHold (tailPageAfterPop true)
#guard realizesAtPoint (tailPageAfterPop true) (1, 3) == some true
#eval expectEq "self-tail page bounds after pop" (realizesAtPoint (tailPageAfterPop true) (1, 2)) (some true)
#eval expectEq "a self-tail page formed in the row of the take"
  (shortenedTemporary tailPageAfterPop 1 2, judgedPremisesHold tailPageAfterPop,
    (rejectionsOf tailPageAfterPop).take 1)
  (true, false, ["OP-4 at node 1"])

/-- Passing s uses the page already captured. A second referent step is
invalid even when the callee has no row and the selection agrees [TYPE-7]. -/
def capturedPageArg (update extra : Bool) : Lowered :=
  callWithPageArg update (via "s" (if extra then [.deref] else []))

#guard [false, true].all fun update =>
  let i := if update then 0 else 1
  runPremises (capturedPageArg update false) &&
    [false, true].all fun extra =>
      exactArgument (capturedPageArg update extra) (0, 5) i == some (false, true)
#eval expectEq "extra referent in ordinary page argument"
  (extraReferent (capturedPageArg false true) (0, 5)) (true, some false)
#eval expectEq "extra referent in update page argument"
  (extraReferent (capturedPageArg true true) (0, 5)) (true, some false)

/-- At a loop join the written step lies in the cover's suffix. The
anchor alone cannot distinguish these two arguments [REF-1, TYPE-7]. -/
def capturedRangeArg (extra : Bool) : Lowered :=
  let L := rangeCall 2
  let b := L.prog.getD 0 {}
  let p := via "cur" (if extra then [.deref] else [])
  let call := nd [.call 1 [.ref p] [] none false] [5]
  { L with prog := L.prog.set 0 { b with nodes := b.nodes.set 4 call } }

#guard [false, true].all fun extra =>
  let L := capturedRangeArg extra
  coveredAt L 0 4 "cur" && exactArgument L (0, 4) 0 == some (true, true)
#guard realizesAt (capturedRangeArg false) 4 == some true
#eval expectEq "extra referent below the cover of a range argument"
  (extraReferent (capturedRangeArg true) (0, 4)) (true, some false)

/-! ## Holders their own call invalidates [REF-2]

A call's substituted write invalidates every reference it may be a proper
prefix of, the passed argument's own holder included (`callStep`). The row
statements take a holder valid at an event boundary of the row
(`RowAccess.SurvivesTo`), and `RowBoundarySelected` gives it its selection
there. The runs below are clean; the walk of the row statements over every
event boundary (`rowFindings`) reports each altered machine's fault, which
lies at a boundary before the row's end or in the clause on reached entry
targets strictly inside a passed place. -/

/-- `f(&a, &b)`, whose row writes both parameters. `f` joins `g` between
`&q1^` and `&q2^` and passes `&g^` to `k`, whose row writes its parameter
and which assigns it whole. The fixtures' derivation proves no two reference
parameters apart, so the write of either target may be a proper prefix of the
other (`depthsUnknown`), and `g` is invalid after the call. With
`readFirst`, `f` reads `g^` in the call's node before the call. -/
def joinedOwnCall (readFirst : Bool) : Lowered :=
  let reads : List (Ev T) := if readFirst then [.read (via "g")] else []
  { prog := [{
      locals := [("a", "Pair", .own), ("b", "Pair", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (strct [u 1, u 2]))), .init "b" (.leaf (lit (strct [u 3, u 4])))] [1],
        nd [.call 1 [.ref (B "a"), .ref (B "b")] [B "a", B "b"] none false] [2],
        nd [.scopeExit [["a", "b"]]] [3],
        nd [retStatus 0] []] },
    { params := [("q1", "Pair", .ref), ("q2", "Pair", .ref)], row := [rowWrites "q1", rowWrites "q2"],
      locals := [("c", "bool", .own), ("g", "Pair", .ref)],
      nodes := [
        nd [.init "c" (.leaf (lit (bool true)))] [1],
        nd [.branch (B "c")] [2, 3],
        nd [.formRef "g" (via "q1")] [4],
        nd [.formRef "g" (via "q2")] [4],
        nd (reads ++ [.call 2 [.ref (via "g")] [via "g"] none false]) [5],
        nd [.scopeExit [["c", "g"]]] [6],
        nd [retUnit] []] },
    { params := [("p", "Pair", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.assign (via "p") (.leaf (lit (strct [u 5, u 6]))), .scopeExit []] [1],
        nd [retUnit] []] }] }

/-- Whether the reference variable `x` is valid in the analysis's state on
entry to the node at `pt`, and invalid in its state after the node. -/
def endsAt (L : Lowered) (pt : Pt) (x : String) : Option (Bool × Bool) := do
  let b ← L.prog[pt.1]?
  let pass := (analyzeBody cells (L.pr pt.1) b).pass
  let input ← (pass.ins[pt.2]?).bind id
  let out ← (pass.outs[pt.2]?).bind id
  let h ← input.holders.find? (·.name == x)
  let h' ← out.holders.find? (·.name == x)
  return (h.invalid.isNone, h'.invalid.isSome)

#guard [false, true].all fun readFirst => runPremises (joinedOwnCall readFirst) && cleanRun (joinedOwnCall readFirst)
#eval expectEq "the joined holder its own call invalidates" (endsAt (joinedOwnCall false) (1, 4) "g")
  (some (true, true))
#eval expectEq "the callee's entry after the joined holder's call" (waitingAt (joinedOwnCall false) (2, 0))
  (some (true, [true], []))

/-- The row statements at the call's node of `joinedOwnCall true`, with an
access test that keeps no selection, and with `keepsAccess`. -/
def ownCallKeepsNothing : Option (List String × List Finding) := do
  let L := joinedOwnCall true
  let (m, f, _) ← stepAt L (1, 4)
  let (st, _) ← rootFrame m
  let keptNone := rowFindings cells L [] m st f (some fun _ _ _ _ => false)
  return ((keptNone.map fun (k, w) => s!"{k} {w}").mergeSort fun a b => decide (a ≤ b),
    rowFindings cells L [] m st f)

/- The holders `g`, `q1` and `q2` are valid at the boundary after the read
of `g^` and invalid after the call, so only that interior boundary judges
the read; an access test that keeps nothing fails there, and
`keepsAccess` keeps all three. -/
#eval expectEq "the read before a holder's own call, by a test that keeps nothing and by keepsAccess"
  ownCallKeepsNothing
  (some (["RowInvalidationSound function 1 node 4: g", "RowInvalidationSound function 1 node 4: q1",
    "RowInvalidationSound function 1 node 4: q2"], []))

/-- `e = &w[0]`, then `k(&w)`, whose row writes its parameter: the write of
`w` is a proper prefix of `e`'s place, so `e` is invalid after the call. -/
def slotThenWholeCall : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("e", "u64", .ref)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 1 2 0 [some (u 1), none])))] [1],
        nd [.formRef "e" (at_ "w" [.index "Slots<u64>" 0])] [2],
        nd [.call 1 [.ref (B "w")] [B "w"] none false] [3],
        nd [.scopeExit [["w", "e"]]] [4],
        nd [retStatus 0] []] },
    { params := [("p", "Slots<u64>", .ref)], row := [rowWrites "p"],
      nodes := [nd [retUnit] []] }] }

/-- The findings of `RowBoundarySelected` at the call's node of
`slotThenWholeCall`, in the machine at that step with `w`'s length set to 0,
so that the slot `e` selects lies outside its window. -/
def slotOutsideBeforeCall : Option (List Finding) := do
  let L := slotThenWholeCall
  let (m, f, _) ← stepAt L (0, 2)
  let (st, _) ← rootFrame m
  let s ← m.store.put ((Place.binding f.act "w").below [Layout.len]) (some (.owned (u 0)))
  return (rowFindings cells L [] { m with store := s } st f).filter (·.1 == "RowBoundarySelected")

#guard runPremises slotThenWholeCall && cleanRun slotThenWholeCall
#eval expectEq "the slot reference its node's call invalidates" (endsAt slotThenWholeCall (0, 2) "e")
  (some (true, true))
#eval expectEq "a selected slot outside its window before the call that invalidates its holder"
  slotOutsideBeforeCall (some [("RowBoundarySelected", "function 0 node 2: e")])

/-- `y.s[0] = f(y.s[0], &y, &y.s[0])`, a copy update [OP-12]. `f`'s row reads
only `x^`, so `p`, outside the row, holds `y`, which strictly contains the
reached target of `x`. `f` reads `x^` and passes `&p^` to `k`, whose row is
empty and which never uses its parameter. -/
def innerEntryTarget : Lowered :=
  let slot := at_ "y" [.field 0, .index "Slots<u64>" 0]
  { prog := [{
      locals := [("y", "Shelf", .own)],
      nodes := [
        nd [.init "y" (.leaf (lit (strct [storage 1 2 0 [some (u 5), none]])))] [1],
        nd [.update slot 1 [.ref (B "y"), .ref slot] []] [2],
        nd [.scopeExit [["y"]]] [3],
        nd [retStatus 0] []] },
    { params := [("old", "u64", .own), ("p", "Shelf", .ref), ("x", "u64", .ref)], result := some "u64",
      row := [rowReads "x"],
      nodes := [
        nd [.read (via "x"), .call 2 [.ref (via "p")] [] none false] [1],
        nd [.ret (some (.leaf (bare (B "old")))) none] []] },
    { params := [("q", "Shelf", .ref)],
      nodes := [nd [retUnit] []] }] }

#guard runPremises innerEntryTarget && cleanRun innerEntryTarget
#eval expectEq "the callee's entry past a reached target inside a passed place" (waitingAt innerEntryTarget (2, 0))
  (some (true, [], []))

/-- The findings of the row statements at `f`'s call node of
`innerEntryTarget`, in the machine at that step with the length of `y.s`
set to 0: `p`'s selection holds but at the reached target of `x`, which
lies strictly inside it and now outside its window. -/
def innerOutsideWindow : Option (List Finding) := do
  let L := innerEntryTarget
  let (m, f, _) ← stepAt L (1, 0)
  let (st, _) ← rootFrame m
  let s ← m.store.put ((Place.binding ([], 0) "y").below [0, Layout.len]) (some (.owned (u 0)))
  return rowFindings cells L [] { m with store := s } st f

#eval expectEq "a reached entry target outside its window strictly inside a passed place" innerOutsideWindow
  (some [("RowBoundarySelected", "function 1 node 0: p")])

/-- `each(&v[1], &v)`. `each`'s row writes both parameters, so the caller's
call is not kept apart. It takes the last element of `w`, which consumes the
slot `p`'s entry target names, so the length write leaves that target outside
its window before `each` writes `p^`. The machine cannot write the vacant
slot, and the walk reads only a row that runs to its end, so the take ends
its own row and `each` assigns `p^` in the next. -/
def popBeforeWrite : Lowered :=
  let slot := at_ "v" [.index "Slots<u64>" 1]
  { prog := [{
      locals := [("v", "Slots<u64>", .own)],
      nodes := [
        nd [.init "v" (.leaf (lit (full [u 5, u 6])))] [1],
        nd [.call 1 [.ref slot, .ref (B "v")] [slot, B "v"] none false] [2],
        nd [.scopeExit [["v"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref), ("w", "Slots<u64>", .ref)], locals := [("x", "u64", .own)],
      row := [rowWrites "p", rowWrites "w"],
      nodes := [
        nd [.pop (via "w") "x"] [1],
        nd [.assign (via "p") (.leaf (lit (u 9)))] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retUnit] []] }] }

/-- The findings of `RowBoundarySelected` at the take's node of
`popBeforeWrite`, whose end is the boundary after the take: those of the
entry-window check, and the others. The other is `w`'s, whose place `v`
strictly contains `p`'s entry target, the inner clause's case. -/
def popBeforeWriteFindings : Option (Nat × List Finding) := do
  let L := popBeforeWrite
  let (m, f, _) ← stepAt L (1, 0)
  let (st, _) ← rootFrame m
  let found := (rowFindings cells L [] m st f).filter (·.1 == "RowBoundarySelected")
  let window := fun (x : Finding) => x.2.startsWith "function 1 node 0: entry target"
  return ((found.filter window).length, found.filter fun x => !window x)

#eval expectEq "a take before the write of its parameter's slot, missing premises"
  (premisesMissed popBeforeWrite) ["refArgsApart"]
#eval expectEq "a reached entry target the row's take leaves outside its window" popBeforeWriteFindings
  (some (1, [("RowBoundarySelected", "function 1 node 0: w")]))

/-- `each(&w[0..1])`, whose row writes its range parameter and which updates
`xs^[0]` in place through function 2, which returns the box unchanged
[OP-12]. The destination is the caller's slot zero, an entry target of
`each` outside its activation, which the caller's window holds. -/
def entryUpdateSlot : Lowered :=
  let r := at_ "w" [.range "Slots<Box<u64>>" 0 1]
  { prog := [{
      locals := [("w", "Slots<Box<u64>>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [boxed (u 4)])))] [1],
        nd [.call 1 [.ref r] [r] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("xs", "Range<Box<u64>>", .ref)], row := [rowWrites "xs"],
      nodes := [
        nd [.update (via "xs" [.index "Range<Box<u64>>" 0]) 2 [] []] [1],
        nd [retUnit] []] },
    { params := [("v", "Box<u64>", .own)], result := some "Box<u64>",
      nodes := [nd [.ret (some (.leaf (mv (B "v")))) none] []] }],
    facts := [(0, .le 0 1), (0, .leLen 1 (B "w")), (1, .ltLen 0 ⟨.refParam "xs", []⟩)] }

/-- The caller's frame agreement at the entry of `each`'s node that ends in
the update, before the take, where the caller's slot zero still holds its
box: in the machine's store, and in a copy with the caller's window length
set to 0. The copy is a constructed state, with no claim that a run
reaches it. -/
def entryUpdateWindow : Option (Bool × Bool) := do
  let L := entryUpdateSlot
  let (m, _, _) ← stepAt L (1, 0)
  let [_, g] := (← m.strands.head?).frames | none
  let (c, a, _) ← nodeAt? cells L.prog L.pr g.point.1 g.point.2
  let w := Place.binding g.act "w"
  guard (m.store.get? (w.below (Layout.slotPath 0))).isSome
  let shorter ← m.store.put (w.below [Layout.len]) (some (.owned (u 0)))
  let agrees := fun (st : Store) =>
    frameAgrees cells (valOf [] g.act) st m.trace (frameTypes L [g] st) c.body g.act [] [] a
  return (agrees m.store, agrees shorter)

#guard premisesHold entryUpdateSlot
#guard realizedThroughout (checkRun entryUpdateSlot)
#eval expectEq "an update of a reached entry target in the caller's window, the run"
  (let r := checkRun entryUpdateSlot
   (r.exit, r.findings))
  (some 0, [])
#eval expectEq "the caller's agreement with its window, and with the window emptied" entryUpdateWindow
  (some (true, false))

/-! ## A copy update's destination and a passed place [OP-12, REF-2]

A copy update reads its destination and leaves it in place while its callee
runs, so a reference argument of the callee may select a place that contains
the destination, or the destination itself. The callee's entry agrees: the
destination keeps its value, and no place strictly inside it is a reached
entry target the update takes.

The model's program form lets a copy update's destination be only primitive
(`resultsLandDead`), so no reference argument selects a place strictly inside
it: `copyInsidePair` is the program form's refusal of a `Pair` destination
with a field passed, and `copyInside` passes the primitive destination
itself. -/

/-- `f(&r, &r.s, &r.s.n)` with `f(p: &R, x: &S, y: &u64) writes(y) reads(x.c)`,
here `R` is `Deep`, `S` its field `Outer`, `n` the second field of `Outer`
and `c` its first. `f` makes the copy update `set y^ = h(y^, &p^)`, whose
second argument holds the whole of `r`, around the destination; `h` never
uses it and returns its first operand. -/
def copyNested : Lowered :=
  let n := at_ "r" [.field 0, .field 1]
  { prog := [{
      locals := [("r", "Deep", .own)],
      nodes := [
        nd [.init "r" (.leaf (lit (strct [strct [strct [u 1], u 2], u 3])))] [1],
        nd [.call 1 [.ref (B "r"), .ref (at_ "r" [.field 0]), .ref n] [n] none false] [2],
        nd [.scopeExit [["r"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Deep", .ref), ("x", "Outer", .ref), ("y", "u64", .ref)],
      row := [rowWrites "y", rowReads "x" [.field 0]],
      nodes := [
        nd [.update (via "y") 2 [.ref (via "p")] []] [1],
        nd [retUnit] []] },
    { params := [("old", "u64", .own), ("q", "Deep", .ref)], result := some "u64",
      nodes := [nd [.ret (some (.leaf (bare (B "old")))) none] []] }] }

/-- `f(&w)` with `f(y: &u64) writes(y)` making the copy update
`set y^ = h(y^, &y^)`: `h`'s second argument selects the destination itself,
and `h` reads it before returning its first operand. -/
def copyInside : Lowered :=
  { prog := [{
      locals := [("w", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (u 1)))] [1],
        nd [.call 1 [.ref (B "w")] [B "w"] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("y", "u64", .ref)], row := [rowWrites "y"],
      nodes := [
        nd [.update (via "y") 2 [.ref (via "y")] []] [1],
        nd [retUnit] []] },
    { params := [("old", "u64", .own), ("q", "u64", .ref)], result := some "u64",
      row := [rowReads "q"],
      nodes := [
        nd [.read (via "q")] [1],
        nd [.ret (some (.leaf (bare (B "old")))) none] []] }] }

/-- `set y^ = h(y^, &y^.a)` with `y: &Pair`: a copy update of a `Pair`, with
`h` passed a field inside the destination. -/
def copyInsidePair : Lowered :=
  { prog := [{
      locals := [("w", "Pair", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (strct [u 1, u 2])))] [1],
        nd [.call 1 [.ref (B "w")] [B "w"] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("y", "Pair", .ref)], row := [rowWrites "y"],
      nodes := [
        nd [.update (via "y") 2 [.ref (via "y" [.field 0])] []] [1],
        nd [retUnit] []] },
    { params := [("old", "Pair", .own), ("q", "u64", .ref)], result := some "Pair",
      row := [rowReads "q"],
      nodes := [
        nd [.read (via "q")] [1],
        nd [.ret (some (.leaf (bare (B "old")))) none] []] }] }

#eval expectEq "copyNested, copyInside: rejections, missing premises, realization, exit and findings"
  ([copyNested, copyInside].map fun L =>
    let r := checkRun L
    (rejectionsOf L, premisesMissed L, realizedThroughout r, r.exit, r.findings.map (·.1)))
  (List.replicate 2 ([], [], true, some 0, []))
#guard runPremises copyNested && cleanRun copyNested
#guard runPremises copyInside && cleanRun copyInside
#eval expectEq "h's entry past a copy update's destination, around and at a passed place"
  ([copyNested, copyInside].map fun L => (waitingAt L (2, 0)).map fun (b, _, a) => (b, a))
  [some (true, []), some (true, [])]
#eval expectEq "copyInsidePair: the judgment, the nodes' form and the results' landing"
  (Kernel.accepted cells copyInsidePair.pr copyInsidePair.prog, unformedNodes copyInsidePair,
    resultsLandDead cells copyInsidePair.pr copyInsidePair.prog,
    programFormed cells copyInsidePair.pr copyInsidePair.prog)
  (true, [], false, false)

/-! ## A return to an update of a place nested in an older frame [OP-12, FN-3]

`main` holds `z` and calls `c(&z.0)`, `c(w)` calls `g(&w^.k)`, and `g(y)`
updates `y^` by `h`. The place saved for `h`'s result is the field of `z`, and
three frames wait while `h` runs: it is in a binding of the oldest, and under
what the other two were passed. Each must agree but at the place before the
return, and wholly after it. -/

/-- The four functions, for field `k` of type `t` and the callee `h`. -/
def nestedUpdate (k : Nat) (t : String) (h : Body T) : Lowered :=
  { prog := [{
      locals := [("z", "Deep", .own)],
      nodes := [
        nd [.init "z" (.leaf (lit (strct [strct [strct [u 1], u 2], u 3])))] [1],
        nd [.call 1 [.ref (at_ "z" [.field 0])] [at_ "z" [.field 0, .field k]] none false] [2],
        nd [.scopeExit [["z"]]] [3],
        nd [retStatus 0] []] },
    { params := [("w", "Outer", .ref)], row := [rowWrites "w" [.field k]],
      nodes := [
        nd [.call 2 [.ref (via "w" [.field k])] [via "w" [.field k]] none false] [1],
        nd [retUnit] []] },
    { params := [("y", t, .ref)], row := [rowWrites "y"],
      nodes := [
        nd [.update (via "y") 3 [] []] [1],
        nd [retUnit] []] },
    h] }

/-- `set y^ = h(y^)` on the `u64` `z.0.1`, which `h` replaces by 7. -/
def returnNested : Lowered :=
  nestedUpdate 1 "u64"
    { params := [("old", "u64", .own)], result := some "u64",
      nodes := [nd [.ret (some (.leaf (lit (u 7)))) none] []] }

/-- `set y^ = h(move y^)` on the `Inner` `z.0.0`, which is empty while `h` runs. -/
def returnNestedTaken : Lowered := nestedUpdate 0 "Inner" keepInner

/-- At `h`'s return: the frames on the stack, whether `h` saved the one place
`path` of `z`, whether that place holds a value, and what the stack's checks
find. Where `g` resumes: whether the place holds what `h` returned, and what
the checks find. -/
def nestedReturn (L : Lowered) (path : List Nat) :
    Option ((Nat × Bool × Bool × List Finding) × Bool × List Finding) := do
  let dest := (Place.binding oneAct "z").below path
  let (m, f, .ok _ _ (.ret [v])) ← stepAt L (3, 0) | none
  let (n, _, _) ← stepAt L (2, 1)
  let (st, _) ← rootFrame m
  let (st', _) ← rootFrame n
  let written := match n.store.get? dest with
    | some (.owned w) => decide (w = v)
    | _ => false
  return ((st.frames.length, f.dests == [dest], m.store.holds dest,
      stackChecks L [] m st.frames st.frames [] [] none),
    written, stackChecks L [] n st'.frames st'.frames [] [] none)

#guard runPremises returnNested && cleanRun returnNested
#guard runPremises returnNestedTaken && cleanRun returnNestedTaken
#eval expectEq "a copied nested place at h's return and after it" (nestedReturn returnNested [0, 1])
  (some ((4, true, true, []), true, []))
#eval expectEq "a taken nested place at h's return and after it" (nestedReturn returnNestedTaken [0, 0])
  (some ((4, true, false, []), true, []))

/-- The saved place moved to its parent `z.0`, which is strictly above the
entry target of `g` and is what `c` was passed. `g`'s row does not cover it,
so the actions of `g`'s step do not match its node. -/
def returnAbove : Lowered :=
  { returnNested with
    patch := [((2, 0), patchRow (fun _ v => v) fun
      | .call e args [q] r => .call e args [⟨q.root, q.path.dropLast⟩] r
      | ctl => ctl)] }

#eval expectEq "the frame whose entry target the moved write removes"
  ((nestedReturn returnAbove [0]).map fun r => r.2.2.contains ("FrameAgrees", "function 2 node 1")) (some true)
#eval expectEq "the moved place is outside the row of g"
  (firstUnrealized returnAbove) (some "function 2 node 0")

end OwnTesting
