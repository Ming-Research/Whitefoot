import Fixtures.Concurrency

/-!
# Probes of chapter 12 written apart from the machine's own fixtures

Each instance is checked against a sentence of `spec/next/kernel-spec.md`
named beside it, or against the statement of `Whitefoot/Concurrency.lean`
that states that sentence: a `#guard` that fails shows a program on which the
machine, or the statement as written, disagrees with the specification.
-/

namespace Probe.ConcurrencyProbes

open Kernel Probe Probe.Concurrency

/-- The sum of two codes: an operation with an accumulation identity, `0`,
associative and commutative on codes. -/
def addCodes : Owned → Owned → Owned
  | .int b s p, .int _ _ q => .int b s (p + q)
  | acc, _ => acc

/-- A code as an exit status, 0 for anything else. -/
def codeStatus : Held → Held
  | .owned (.int _ _ c) => status c
  | _ => status 0

/-- Exit with the code a place holds. -/
def exitWith (p : Place) : Row Pt :=
  .read p fun x => .finish (.ret (some (codeStatus x)))

/-- Write `op old d` to `p`, from the value `old` read from it. -/
def writeCombined (op : Owned → Owned → Owned) (p : Place) (d : Owned) (next : Control Pt) :
    Held → Row Pt
  | .owned w => .write p (.owned (op w d)) (.finish next)
  | _ => .outside "not a cell"

/-- Accumulate `x` into the cell the reference `c` names, by `op`, in one
row that reads the cell and writes it. -/
def accumulateBy (op : Owned → Owned → Owned) (a : ActId) (next : Pt) : Row Pt :=
  .read (v a "x") fun x => .read (v a "c") fun c =>
    match x, c with
    | .owned d, .ref p => .read p (writeCombined op p d (.goto next))
    | _, _ => .outside "not a reference"

/-- Whether every final of the choice that overlaps nothing is a final of the
choice `env` makes, with the same store, end and history: the first half of
`PermissionKeepsInOrder` decided over one instance's interleavings. -/
def inOrderFinalsMatched (c : Script) (env : Env) : Bool :=
  let a := finals c env.inOrder
  let b := finals c env
  !a.isEmpty && !b.isEmpty && a.all fun f => b.contains f

/-- The observables of each final [EXEC-7]: the way it ends and its history. -/
def observablesOf (c : Script) (env : Env) : List (Option String × List String) :=
  ((finals c env).map fun s => (s.ended, s.history)).eraseDups

/-! ## A host call in a row that accumulates

Lead block of "Overlap permission" and [PAR-1]: taking a permission changes
no observable, and the observable behavior is the external history of host
execution events and the way the execution ends [EXEC-7]. -/

/-- Each member accumulates its `x` into `C` and, in the same row, makes a
host call that does not wait, its outcome written to its own part of `A`. -/
def hostAccumulate : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 2))),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (v a "C")), ("r", .ref (at' a "A" 0)), ("x", .owned (u8 3))]),
       ((1, 0), [("c", .ref (v a "C")), ("r", .ref (at' a "A" 1)), ("x", .owned (u8 4))])]
      [{ cell := v a "C", family := .op (u8 0) addCodes }] (0, 3)),
    fun a => exitWith (v a "C") ],
  [ fun a => .read (v a "x") fun x => .read (v a "c") fun c => .read (v a "r") fun r =>
      match x, c, r with
      | .owned d, .ref cp, .ref rp => .read cp (writeCombined addCodes cp d (.hostNow rp (1, 1)))
      | _, _, _ => .outside "not a reference",
    fun _ => .finish (.ret none) ]
]⟩

/-- The views of `hostAccumulate`'s members. -/
def hostAccumulateViews : List (Member Path') :=
  [ { accesses := [{ use := .cellRead 0 true, place := some ["C"] },
                   { use := .opWrite 0 "add" true true, place := some ["C"] }, wr ["A", "0"]] },
    { accesses := [{ use := .cellRead 0 true, place := some ["C"] },
                   { use := .opWrite 0 "add" true true, place := some ["C"] }, wr ["A", "1"]] } ]

/-- The host effects in member order, overlapping nothing and taking the site. -/
def hostsInOrder : Env := { inputs := { hostOrder := [[0], [1]] } }
def hostsTaken : Env := { hostsInOrder with overlap := fun _ _ => true }

#guard (pathJudges (identities := ["add"])).runPermits hostAccumulateViews
-- Both choices end alike and leave one store.
#guard (finals hostAccumulate hostsInOrder).map (fun s => (s.ended, s.store)) ==
  (finals hostAccumulate hostsTaken).map (fun s => (s.ended, s.store))
#guard exitOf (run hostAccumulate hostsTaken) == some 7
-- The histories must be the same too.
#guard observablesOf hostAccumulate hostsInOrder == observablesOf hostAccumulate hostsTaken

/-! ## A member whose step is not defined

[PAR-2]: when one member does not reach its continuation, the overlapped
execution has the in-order observables before that point and none after it;
[EXEC-7] makes the observables the history and the way the execution ends.
-/

/-- The first member reads a binding its activation does not have, so its
first step is not defined; the second writes its own part of `A`. -/
def stuckMember : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((2, 0), []), ((1, 0), [("r", .ref (at' a "A" 1)), ("x", .owned (u8 2))])] [] (0, 2)),
    exitTens ],
  [ fun a => .read (v a "x") fun x => writeThrough a x (1, 1),
    fun _ => .finish (.ret none) ],
  [ fun a => .read (v a "missing") fun _ => .finish (.goto (2, 1)),
    fun _ => .finish (.ret none) ]
]⟩

#guard (pathJudges).runPermits [{ accesses := [] }, { accesses := [wr ["A", "1"]] }]
-- The observables agree: neither choice ends, and neither has a host event.
#guard observablesOf stuckMember {} == observablesOf stuckMember takeAll
#guard observablesOf stuckMember {} == [(none, [])]
-- The decision of the first half of `PermissionKeepsInOrder` holds where every
-- member completes.
#guard inOrderFinalsMatched localWrite takeAll
-- `PermissionKeepsInOrder` (a) as stated: every final that overlaps nothing is
-- matched by a final of the permitted choice with the same store.
#guard inOrderFinalsMatched stuckMember takeAll

/-! ## The receiver of a close

[EXEC-2]: an immutable root, the value of a frozen object among them, admits
reads only, and the state of a shared object admits writes only within an
atomic statement on it; [SHARE-1]: nothing a frozen value holds changes;
[SHARE-2]: a statement whose handle is read-only writes nothing of its
state. -/

/-- The last handle of a shared object holding 7 is closed with a frozen
object's part as the place that receives the state. -/
def closeIntoFrozen : Script := ⟨[[
  fun a => .finish (.create .frozen (pair 0 0) (v a "f") (0, 1)),
  fun a => .finish (.create .shared (u8 7) (v a "s") (0, 2)),
  fun a => .read (v a "f") (handleOf fun fo => .finish (.close (v a "s") ⟨.frozen fo, [0]⟩ (0, 3))),
  fun a => .read (v a "f") (handleOf fun fo => exitWith ⟨.frozen fo, [0]⟩)
]]⟩

-- `FrozenNeverChanges`: the frozen value is the one it was created with.
#guard ((machineOf (run closeIntoFrozen)).store.root? (.frozen ([], 0))).map renderHeld ==
  some (renderOwned (pair 0 0))
#guard exitOf (run closeIntoFrozen) != some 7

/-- In a statement on a read-only handle, the last handle of another object
holding 7 is closed with a part of the statement's state as the place that
receives that object's state. -/
def closeInReadOnly : Script := ⟨[[
  fun a => .finish (.create .shared (pair 0 0) (v a "s") (0, 1)),
  fun a => .finish (.create .shared (u8 7) (v a "t") (0, 2)),
  fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o { readOnly := true } (0, 3))),
  fun a => .read (v a "s") (handleOf fun o => .finish (.close (v a "t") ⟨.state o, [0]⟩ (0, 4))),
  fun _ => .finish (.atomicEnd (0, 5)),
  fun _ => .finish (.ret (some (status 0)))
]]⟩

-- `ReadOnlyNeverWrites`: the state is the one it was created with.
#guard ((machineOf (run closeInReadOnly)).store.root? (.state ([], 0))).map renderHeld ==
  some (renderOwned (pair 0 0))

/-! ## A site whose code lists fewer cells than its view accumulates

[WAIT-2]: an overlapped member accesses, for each cell it accumulates, a copy
of its own; [PAR-1]: under a permission no two accesses race. -/

/-- Two members accumulate into `C`, as their views say, at a site whose code
lists no cell. -/
def forgottenCell : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 3))]),
       ((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 4))])] [] (0, 2)),
    fun a => exitWith (v a "C") ],
  [ fun a => accumulateBy addCodes a (1, 1),
    fun _ => .finish (.ret none) ]
]⟩

/-- Each member's view: it reads `C` only as its accumulation's old value and
accumulates by `add`. -/
def accumulatorView : Member Path' :=
  { accesses := [{ use := .cellRead 0 true, place := some ["C"] },
                 { use := .opWrite 0 "add" true true, place := some ["C"] }] }

#guard (pathJudges (identities := ["add"])).runPermits [accumulatorView, accumulatorView]
#guard exitOf (run forgottenCell takeAll) == some 7
-- `PermissionSeparates`, `ChapterTwelveRaceFree`: no race when taken.
#guard raceFree forgottenCell takeAll

/-! ## Origins through a call and the count of sites -/

/-- Each member calls a function that takes an input value into the member's
part of `A`; the callee's activation executes for the member [WAIT-2], so the
input is keyed by the member's origin under both choices. -/
def callInMember : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 0))]), ((1, 0), [("r", .ref (at' a "A" 1))])] [] (0, 2)),
    exitTens ],
  [ fun a => .read (v a "r") fun r => .finish (.call (2, 0) [("r", r)] none (1, 1)),
    fun _ => .finish (.ret none) ],
  [ fun a => inputThrough a (2, 1),
    fun _ => .finish (.ret none) ]
]⟩

#guard sameUnderBoth callInMember { takeAll with inputs := { inputValue := byOrigin } }
  { inputs := { inputValue := byOrigin } }
#guard exitOf (run callInMember { inputs := { inputValue := byOrigin } }) == some 12

/-- Four zero codes. -/
def fourZeros : Owned :=
  Owned.agg false 0 (.full (u8 0) (.full (u8 0) (.full (u8 0) (.full (u8 0) .nil))))

/-- The root reaches two sites in turn, each of two members that take an
input value into their own part of `A`. -/
def twoSites : Script := ⟨[
  [ fun a => .write (v a "A") (.owned fourZeros) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 0))]), ((1, 0), [("r", .ref (at' a "A" 1))])] [] (0, 2)),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 2))]), ((1, 0), [("r", .ref (at' a "A" 3))])] [] (0, 3)),
    fun a => .read (at' a "A" 0) fun w => .read (at' a "A" 1) fun x =>
      .read (at' a "A" 2) fun y => .read (at' a "A" 3) fun z =>
      .finish (.ret (some (match w, x, y, z with
        | .owned (.int _ _ p), .owned (.int _ _ q), .owned (.int _ _ r), .owned (.int _ _ s) =>
          status (p * 1000 + q * 100 + r * 10 + s)
        | _, _, _, _ => status 0))) ],
  [ fun a => inputThrough a (1, 1),
    fun _ => .finish (.ret none) ]
]⟩

/-- The choice that takes only the root's second site. -/
def secondSiteOnly : Env := { overlap := fun o n => o.isEmpty && n == 1, inputs := { inputValue := byOrigin } }

#guard sameUnderBoth twoSites secondSiteOnly { inputs := { inputValue := byOrigin } }
#guard exitOf (run twoSites secondSiteOnly) == some 1234
-- The first site, not taken, still counts: the second is site 1, and only its
-- members are recorded as taken.
#guard (machineOf (run twoSites secondSiteOnly)).members.map (fun (o, k) => (o, k.site, k.taken)) ==
  [([0], 0, false), ([1], 0, false), ([2], 1, true), ([3], 1, true)]

end Probe.ConcurrencyProbes
