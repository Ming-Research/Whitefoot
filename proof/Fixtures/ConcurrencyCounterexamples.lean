import Fixtures.ConcurrencyPremises

/-!
# Instances that part L12's statements as first written did not hold of

Each instance below met the premises a statement of `Whitefoot/Concurrency.lean`
took as part L12 first wrote it, and not its conclusion. Its first `#guard`s
show that on the machine. Its last ones show what the corrected statement
gives of it: a corrected premise's form (`ConcurrencyPremises.lean`) is false
on it, or the corrected conclusion holds. Each `#guard` fails the build when
the machine gives another outcome.
`research/investigations/spec-redesign/LEAN-L12-PROOF.md` names the statement
each instance bears on and the correction. The forms defined here
(`afterSteps`, `afterIncompleteB`) read any code whose points have an
equality.
-/

namespace Probe.ConcurrencyCounterexamples

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises

variable {C P : Type} [Code C P] [BEq P]

/-- The machine after the steps of `sched` from the start, each a step of the
strand it names that the inputs allow; `none` when one is not allowed. -/
def afterSteps (c : C) (env : Env) (sched : List StrandId) : Option (Machine P) :=
  sched.foldl (fun m s => m.bind fun x => stepBy c env x s) (some (Machine.start c))

/-- `Covered` as part L12 first wrote it, decided over the events of one
machine: each access an origin of a member made is under a place an access of
the member's view stands for, a write under one that writes, with no
exception for the member's own storage and none for a place another member
owns. `stands k q p` says whether the place `q` of the view of member `k`
stands for a place that covers `p`. The premise was taken of the executions
that overlap nothing. -/
def coveredB (views : List (Member Path')) (stands : Nat → Path' → Place → Bool) (m : Machine Pt) :
    Bool :=
  m.trace.toList.all fun e =>
    match e.kind with
    | .access a =>
      m.members.all fun (y, k) =>
        !y.isPrefixOf e.origin ||
          ((views.getD k.index { accesses := [] }).accesses.any fun u =>
            (!a.writes || u.use.writes) &&
              (match u.place with
               | none => true
               | some q => stands k.index q a.place))
    | _ => true

/-- Whether origin `x` executes for a member of a taken site an earlier member
of which has not completed (`AfterIncomplete`). -/
def afterIncompleteB (m : Machine P) (x : StrandId) : Bool :=
  m.members.any fun (y, k) =>
    y.isPrefixOf x && k.taken &&
      m.members.any fun (y', k') =>
        k'.taken && k'.origin == k.origin && k'.site == k.site && decide (k'.index < k.index) &&
          (m.strand? y').map (·.completed) == some false

/-- Whether `target` is reached from `l` by at most `fuel` exchanges of
adjacent entries for which `ok` holds (`Swaps`). -/
def swapsB (ok : StrandId → StrandId → Bool) : Nat → List StrandId → List StrandId → Bool
  | 0, l, target => l == target
  | fuel + 1, l, target =>
    l == target ||
      (List.range (l.length - 1)).any fun i =>
        match l[i]?, l[i + 1]? with
        | some a, some b => ok a b && swapsB ok fuel (l.take i ++ b :: a :: l.drop (i + 2)) target
        | _, _ => false

/-! ## A member no execution in order reaches (`PermissionSeparates`) -/

/-- The first member writes `A[1]` and then never returns; the second writes
`A[1]` too. In order the second never executes. -/
def coverGap : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((2, 0), [("r", .ref (at' a "A" 1)), ("x", .owned (u8 1))]),
       ((1, 0), [("r", .ref (at' a "A" 1)), ("x", .owned (u8 2))])] [] (0, 2)),
    exitTens ],
  [ fun a => .read (v a "x") fun x => writeThrough a x (1, 1),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "x") fun x => writeThrough a x (2, 1),
    fun _ => .finish (.goto (2, 1)) ]
]⟩

/-- Views that say nothing of the second member. -/
def coverGapViews : List (Member Path') :=
  [ { accesses := [{ use := .read, place := some ["own", "x"], own := true },
                   { use := .read, place := some ["own", "r"], own := true }, wr ["A", "1"]] },
    { accesses := [] } ]

def coverGapStands (k : Nat) (q : Path') (p : Place) : Bool :=
  if q == ["A", "1"] then (at' ([], 0) "A" 1).covers p
  else q.head? == some "own" && (Place.binding ([k], 0) (q.getD 1 "")).covers p

-- The views permit the site, and they cover every access of an execution
-- that overlaps nothing: only the first member ever executes there.
#guard (pathJudges).runPermits coverGapViews
#guard coveredB coverGapViews coverGapStands (machineOf (run coverGap {} 30))
#guard (machineOf (run coverGap {} 30)).trace.toList.all fun e => e.origin != [1]

/-- The taken choice after one step of each member. -/
def coverGapTaken : Option (Machine Pt) := afterSteps coverGap takeAll [[], [], [0], [1]]

-- Taken, both members write `A[1]`: a race, between accesses of different
-- members of one taken site (`PermissionSeparates`, `ChapterTwelveRaceFree`).
#guard coverGapTaken.isSome
#guard (coverGapTaken.map fun m => races m.trace) == some true
#guard (coverGapTaken.map fun m =>
    (List.range m.trace.size).any fun i => (List.range m.trace.size).any fun j =>
      conflict m.trace i j &&
        (match m.trace[i]?, m.trace[j]? with
         | some e, some e' => apartB m e.origin e'.origin
         | _, _ => false)) == some true
-- Corrected: the cover is of the execution at hand, whose second member
-- writes `A[1]` with no access of its view to cover it.
#guard (coverGapTaken.map (coveredInB (oneSite coverGapViews))) == some false

/-! ## Storage a view calls a member's own (`FootAccess.own`) -/

/-- The first member writes the second member's parameter, which the second
reads. -/
def ownGap : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [("x", .owned (u8 2))])] [] (0, 1)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .write (Place.binding ([1], 0) "x") (.owned (u8 7)) (.finish (.goto (1, 1))),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "x") fun _ => .finish (.goto (2, 1)),
    fun _ => .finish (.ret []) ]
]⟩

/-- Views that cover both accesses; the second member's is its own storage. -/
def ownGapViews : List (Member Path') :=
  [ { accesses := [{ use := .write, place := some ["second", "x"] }] },
    { accesses := [{ use := .read, place := some ["second", "x"], own := true }] } ]

def ownGapStands (_ : Nat) (q : Path') (p : Place) : Bool :=
  q == ["second", "x"] && (Place.binding ([1], 0) "x").covers p

/-- The sites of `ownGap`: its view's place stands for the second member's
parameter. -/
def ownGapSites : Sites :=
  { view := fun _ _ => .run ownGapViews,
    place := fun _ _ _ q => if q == ["second", "x"] then some (Place.binding ([1], 0) "x") else none }

-- The judgment permits the pair because one access is the member's own, the
-- views cover every access in order, and the taken choice races.
#guard (pathJudges).runPermits ownGapViews
#guard (explore ownGap {} 80 (Machine.start ownGap)).map
    (fun ms => ms.all (coveredB ownGapViews ownGapStands)) == some true
#guard (finals ownGap {}).map (·.ended) == [some (renderHeld (status 0))]
#guard !raceFree ownGap takeAll
-- Corrected: a place a view's place stands for is no member's own storage, so
-- the first member's write is covered by no access of its view.
#guard (explore ownGap takeAll 80 (Machine.start ownGap)).map
    (fun ms => !ms.isEmpty && ms.all fun m => !coveredInB ownGapSites m) == some true

/-! ## A row that names another strand's binding (`StartedStrandIsolated`) -/

/-- The root starts a context with a value and then writes the context's
parameter by its name; no start passes a reference and no site is reached. -/
def foreignBinding : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [("x", .owned (u8 1))] none (0, 1)),
    fun _ => .write (Place.binding ([0], 0) "x") (.owned (u8 2)) (.finish (.goto (0, 2))),
    fun _ => .finish (.join (0, 3)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "x") fun _ => .finish (.goto (1, 1)),
    fun _ => .finish (.ret []) ]
]⟩

-- The root's strand accesses a binding of the started context's activation,
-- and the execution has a race (`ChapterTwelveRaceFree`).
#guard exitOf (run foreignBinding) == some 0
#guard (traceOf (run foreignBinding)).toList.any fun e =>
  e.strand == [] &&
    (match e.kind with
     | .access a => a.place.root == Root.binding ([0], 0) "x"
     | _ => false)
#guard races (traceOf (run foreignBinding))
-- Corrected: the root's row names a binding of another activation that no
-- reference of its own selects, which `RowsStayLocalIn` leaves out.
#guard (machinesOf foreignBinding {}).any fun m => !rowsStayLocalAt foreignBinding {} m

/-! ## A mark whose release does work (`PermissionKeepsInOrder` (a)) -/

/-- A mark that owns an allocation. -/
def heapMark : Owned := Owned.agg true 0 .nil

/-- The first member marks the cell `M` with a value whose release does
work. -/
def markRelease : Script := ⟨[
  [ fun a => .write (v a "M") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap [((1, 0), [("m", .ref (v a "M"))]), ((2, 0), [])]
      [{ cell := v a "M", family := .mark heapMark }] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "m") fun r =>
      match r with
      | .ref p _ => .write p (.owned heapMark) (.finish (.goto (1, 1)))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

def markReleaseViews : List (Member Path') :=
  [ { accesses := [{ use := .markWrite 0 "heap" true, place := some ["M"] }] }, { accesses := [] } ]

-- In order the execution ends with every member returned. As first modeled,
-- the first member's copy held the mark at its return, which was then not
-- defined, so no execution of the taken choice ended. Corrected: the copy
-- records the member's mark for the join [WAIT-2] and is no value it leaves
-- behind (`Store.held`), so the taken choice ends alike.
#guard (pathJudges).runPermits markReleaseViews
#guard ((SiteView.run markReleaseViews).acc (pathJudges) 0) == some (AccBy.mark "heap")
#guard (finals markRelease {}).map (·.ended) == [some (renderHeld (status 0))]
#guard (finals markRelease takeAll).map (·.ended) == [some (renderHeld (status 0))]
#guard inOrderFinalsMatched markRelease takeAll

/-! ## A copy of an operation's cell whose release does work -/

/-- An allocation that owns one code. -/
def heapCode (n : Int) : Owned := Owned.agg true 0 (.full (u8 n) .nil)

/-- The sum of the codes of two allocations, the first kept otherwise. -/
def addHeap : Owned → Owned → Owned
  | .agg true 0 (.full (.int b s p) .nil), .agg true 0 (.full (.int _ _ q) .nil) =>
    .agg true 0 (.full (.int b s (p + q)) .nil)
  | acc, _ => acc

/-- Accumulate the value `x` moves in into the cell the reference `c` names,
by `op`. -/
def accumulateMoved (op : Owned → Owned → Owned) (a : ActId) (next : Pt) : Row Pt :=
  .consume (v a "x") fun x => .read (v a "c") fun c =>
    match x, c with
    | .owned d, .ref p _ => .read p (writeCombined op p d (.goto next))
    | _, _ => .outside "not a reference"

/-- Two members accumulate allocations of 3 and 4 into `C`; the identity, an
allocation of 0, does release work, so each taken member's copy holds such a
value at its return. -/
def heapAccumulate : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (heapCode 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (v a "C")), ("x", .owned (heapCode 3))]),
       ((1, 0), [("c", .ref (v a "C")), ("x", .owned (heapCode 4))])]
      [{ cell := v a "C", family := .op (heapCode 0) addHeap }] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => accumulateMoved addHeap a (1, 1),
    fun _ => .finish (.ret []) ]
]⟩

-- With the copies excluded from what a member leaves behind, the copies of an
-- operation's cell, whose identity does release work, reach the join and
-- give the in-order value: the fault is the one `markRelease` showed, and the
-- same correction removes it.
#guard (pathJudges (identities := ["add"])).runPermits [accumulatorView, accumulatorView]
#guard (finals heapAccumulate takeAll).map (·.ended) == [some (renderHeld (status 0))]
#guard inOrderFinalsMatched heapAccumulate takeAll

/-! ## A listed cell that holds no value (`PermissionKeepsInOrder` (a)) -/

/-- Two members write their own parts of `A`; the site lists `C`, which holds
no value, as a cell of `addCodes`, and no member touches it. -/
def emptyCell : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 0)), ("x", .owned (u8 1))]),
       ((1, 0), [("r", .ref (at' a "A" 1)), ("x", .owned (u8 2))])]
      [{ cell := v a "C", family := .op (u8 0) addCodes }] (0, 2)),
    exitTens ],
  [ fun a => .read (v a "x") fun x => writeThrough a x (1, 1),
    fun _ => .finish (.ret []) ]
]⟩

/-- Views that accumulate `C` and write each member's own part of `A`. -/
def emptyCellViews : List (Member Path') :=
  [{ accesses := accumulatorView.accesses ++ [wr ["A", "0"]] },
   { accesses := accumulatorView.accesses ++ [wr ["A", "1"]] }]

-- The judgment permits the site and the code lists the cell its views
-- accumulate. In order the execution ends with 12; taken, the join combines
-- the copies into a cell that holds no value, which is not defined.
#guard (pathJudges (identities := ["add"])).runPermits emptyCellViews
#guard (machinesOf emptyCell takeAll).all
  (sitesFaithfulAt (pathJudges (identities := ["add"])) (oneSite emptyCellViews) emptyCell)
#guard (finals emptyCell {}).map (·.ended) == [some (renderHeld (status 12))]
#guard (finals emptyCell takeAll).map (·.ended) == [none]
#guard !inOrderFinalsMatched emptyCell takeAll
-- Corrected: `CellsLawfulIn` asks a value of the cell's type where the site is
-- reached.
#guard (machinesOf emptyCell {}).any fun m => !cellsHoldAt emptyCell m

/-! ## A context's effect between two members' (`MemberReordering`) -/

/-- A context and two members each make a host call that does not wait. -/
def hostBetween : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1))),
    fun _ => .finish (.start (2, 0) [] none (0, 2)),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 0))]), ((1, 0), [("r", .ref (at' a "A" 1))])] [] (0, 3)),
    fun _ => .finish (.join (0, 4)),
    exitTens ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .finish (.host "write" [] false p [] (1, 1))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ],
  [ fun a => .finish (.host "write" [] false (v a "y") [] (2, 1)),
    fun _ => .finish (.ret []) ]
]⟩

def hostBetweenViews : List (Member Path') :=
  [ { accesses := [{ use := .read, place := some ["own", "r"], own := true }, wr ["A", "0"]] },
    { accesses := [{ use := .read, place := some ["own", "r"], own := true }, wr ["A", "1"]] } ]

def hostBetweenStands (k : Nat) (q : Path') (p : Place) : Bool :=
  if q.head? == some "A" then (at' ([], 0) "A" k).covers p
  else q == ["own", "r"] && (Place.binding ([k + 1], 0) "r").covers p

/-- The second member's host effect, then the context's, then the first
member's, with the site taken. -/
def betweenTaken : Env :=
  { inputs := { hostOutcome := outcomes, hostOrder := [[2], [0], [1]] }, overlap := fun _ _ => true }

/-- The two members' places exchanged, the context's kept. -/
def betweenInOrder : Env := { inputs := { hostOutcome := outcomes, hostOrder := [[1], [0], [2]] } }

-- The taken choice ends. As first written, `MemberReordering` exchanged only
-- adjacent entries of two members, and no two adjacent entries of the order
-- are of different members, so it admitted that order alone, under which no
-- execution that overlaps nothing ends. The order with the members' places
-- exchanged ends alike, and the views cover its accesses.
#guard (pathJudges).runPermits hostBetweenViews
#guard (finals hostBetween betweenTaken).map (·.ended) == [some (renderHeld (status 23))]
#guard (explore hostBetween betweenTaken 80 (Machine.start hostBetween)).map
    (fun ms => ms.all fun m => !apartB m [2] [0] && !apartB m [0] [1]) == some true
#guard (finals hostBetween betweenTaken.inOrder).map (·.ended) == [none]
#guard (finals hostBetween betweenInOrder).map (·.ended) == [some (renderHeld (status 23))]
#guard (explore hostBetween betweenInOrder 80 (Machine.start hostBetween)).map
    (fun ms => ms.all (coveredB hostBetweenViews hostBetweenStands)) == some true
-- Corrected: an entry of a taken member and an adjacent entry outside it
-- exchange, so the order with the members' places exchanged is a reordering
-- of the taken one, and the in-order history comes from the taken history by
-- such exchanges, with the same store.
#guard (match explore hostBetween betweenTaken 80 (Machine.start hostBetween),
    explore hostBetween betweenInOrder 80 (Machine.start hostBetween) with
  | some ms, some ns =>
    !ms.isEmpty && !ns.isEmpty && ms.all fun m => ns.all fun n =>
      swapsB (exchangeableB m) 4 betweenTaken.inputs.hostOrder betweenInOrder.inputs.hostOrder &&
        admits m (history n.trace) (history m.trace) && (seen m).store == (seen n).store
  | _, _ => false)

/-! ## A later member's write of a held state (`NonCompletingIteration`) -/

/-- A site in the block of an atomic statement: the first member's host call
is never in turn, and the second writes its part of the state. -/
def laterMemberState : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (pair 0 0) (v a "s") (0, 1)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (0, 2))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.overlap
      [((2, 0), [("r", .ref ⟨.state o, [0]⟩)]),
       ((1, 0), [("r", .ref ⟨.state o, [1]⟩), ("x", .owned (u8 2))])] [] (0, 3))),
    fun _ => .finish (.atomicEnd (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "x") fun x => writeThrough a x (1, 1),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .finish (.host "write" [] false p [] (2, 1))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- An order of host effects whose first place names an origin that makes
none. -/
def neverInTurn : Env := { inputs := { hostOrder := [[9]] } }

/-- The state of the one shared object, written out. -/
def stateOf (m : Machine Pt) : Option String :=
  (m.store.root? (.state ([], 0))).map renderHeld

-- Neither choice ends. Taken, the one final holds the second member's write
-- in the state; the one final that overlaps nothing does not, and
-- `MemberReordering` admits no other order.
#guard (pathJudges).runPermits [{ accesses := [wr ["S", "0"]] }, { accesses := [wr ["S", "1"]] }]
#guard (explore laterMemberState { neverInTurn with overlap := fun _ _ => true } 80
    (Machine.start laterMemberState)).map (fun ms => ms.map stateOf) ==
  some [some (renderHeld (.owned (pair 0 2)))]
#guard (explore laterMemberState neverInTurn 80 (Machine.start laterMemberState)).map
    (fun ms => ms.map stateOf) == some [some (renderHeld (.owned (pair 0 0)))]
-- Corrected: the states compared are those of objects no strand holds, and the
-- root still holds the object whose state differs.
#guard (explore laterMemberState { neverInTurn with overlap := fun _ _ => true } 80
    (Machine.start laterMemberState)).map
    (fun ms => !ms.isEmpty && ms.all fun m => m.strands.any fun st => st.holding.contains ([], 0)) ==
  some true

/-! ## A claim while another statement holds the object (`GuardChangesOnlyByWrites`) -/

/-- The root's guarded statement reads a one-word cell and tests the state;
context `[0]` claims the cell and context `[1]` holds the object for a
while. -/
def guardClaimed : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w2") (0, 3))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s2") (0, 4))),
    fun a => .consume (v a "w2") fun h => .finish (.start (1, 0) [("w", h)] none (0, 5)),
    fun a => .consume (v a "s2") fun h => .finish (.start (2, 0) [("s", h)] none (0, 6)),
    fun a => .read (v a "s") (handleOf fun o => .read (v a "w") (handleOf fun wo =>
      .finish (.atomicBegin o { (nonzero o) with words := [⟨.word wo, []⟩] } (0, 7)))),
    fun _ => .finish (.atomicEnd (0, 8)),
    fun _ => .finish (.join (0, 9)),
    fun _ => .finish (.ret [(statusOwned 1)]) ],
  [ fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (2, 1))),
    fun _ => .finish (.atomicEnd (2, 2)),
    fun a => .finish (.scopeExit [] [(v a "s", Owned.handles)] (2, 3)),
    fun _ => .finish (.ret []) ]
]⟩

/-- Whether strand `s` waits at an atomic statement. -/
def waitsAtomic (c : Script) (env : Env) (m : Machine Pt) (s : StrandId) : Bool :=
  match stepStrand c env m s with
  | .stop (.waits (.atomic _)) => true
  | _ => false

/-- Whether every word strand `s`'s guard read has the claims it had when
read. -/
def claimsUnchangedB (m : Machine Pt) (s : StrandId) : Bool :=
  match m.strand? s with
  | some st =>
    match st.mode with
    | .atomic _ h seen _ =>
      (h.words.zip seen).all fun (p, (_, n)) =>
        match p.root with
        | .word w => (m.obj? w).map (·.claims) == some n
        | _ => true
    | _ => true
  | none => true

/-- The root begins its statement and reads the word; context `[1]`'s
statement takes effect; context `[0]` claims the word. -/
def claimedWhileHeld : List StrandId := List.replicate 8 [] ++ [[1], [1], [0]]

-- The root waits, its test false, while `[1]` holds the object. The step of
-- `[1]` that completes its statement makes no access, and after it the root
-- does not wait: the claim made while it waited has it read the word again.
#guard (afterSteps guardClaimed {} claimedWhileHeld).map (fun m => waitsAtomic guardClaimed {} m []) ==
  some true
#guard (afterSteps guardClaimed {} claimedWhileHeld).map (fun m =>
    match stepBy guardClaimed {} m [1] with
    | some m' =>
      (stepEvents m m').all (fun e =>
        match e.kind with
        | .access _ => false
        | _ => true) &&
        m'.ended.isNone && !waitsAtomic guardClaimed {} m' [] && (stepBy guardClaimed {} m' []).isSome
    | none => false) == some true
-- Corrected: the statement is of a strand that waits at a false guard with
-- every word's claims unchanged since it was read, and the word was claimed.
#guard (afterSteps guardClaimed {} claimedWhileHeld).map (fun m => claimsUnchangedB m []) == some false

/-! ## A claim of another part of a word (`GuardChangesOnlyByWrites`) -/

/-- The root's guarded statement reads the second part of a word that holds
a pair and tests the state; context `[0]` claims the first part. -/
def guardPart : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (pair 0 0) (v a "w") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w2") (0, 3))),
    fun a => .consume (v a "w2") fun h => .finish (.start (1, 0) [("w", h)] none (0, 4)),
    fun a => .read (v a "s") (handleOf fun o => .read (v a "w") (handleOf fun wo =>
      .finish (.atomicBegin o { (nonzero o) with words := [⟨.word wo, [1]⟩] } (0, 5)))),
    fun _ => .finish (.atomicEnd (0, 6)),
    fun _ => .finish (.join (0, 7)),
    fun _ => .finish (.ret [(statusOwned 1)]) ],
  [ fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, [0]⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ]
]⟩

/-- The root begins its statement and reads the word's second part. -/
def partWaits : List StrandId := List.replicate 6 []

/-- The one word the root's guard read, and the state its test reads. -/
def partRead (m : Machine Pt) : List Place :=
  match m.strand? [] with
  | some st =>
    match st.mode with
    | .atomic o h _ _ => ⟨.state o, []⟩ :: h.words
    | _ => []
  | none => []

-- The root waits at its false guard, the word's claims as when read, and every
-- step so far named only its frame's places.
#guard (afterSteps guardPart {} partWaits).map (fun m =>
    waitsAtomic guardPart {} m [] && claimsUnchangedB m [] && (partRead m).length == 2) == some true
#guard (List.range 7).all fun n =>
  (afterSteps guardPart {} (partWaits.take n)).map (rowsStayLocalAt guardPart {}) == some true
-- The claim's write overlaps neither place, and after it the root does not
-- wait: a word's claims are counted whatever part of it a claim names.
#guard (afterSteps guardPart {} partWaits).map (fun m =>
    match stepBy guardPart {} m [0] with
    | some m' =>
      (stepEvents m m').any (fun e =>
        match e.kind with
        | .access a => a.writes && a.claim
        | _ => false) &&
      (stepEvents m m').all (fun e =>
        match e.kind with
        | .access a => !a.writes || (partRead m).all fun p => !a.place.overlaps p
        | _ => true) &&
      -- The premise on the word's cell, which the claim breaks.
      (stepEvents m m').any (fun e =>
        match e.kind with
        | .access a => a.writes && (partRead m).any fun p => a.place.root == p.root
        | _ => false) &&
      m'.ended.isNone && !waitsAtomic guardPart {} m' [] && (stepBy guardPart {} m' []).isSome
    | none => false) == some true

/-! ## A guard that reads another strand's binding (`GuardChangesOnlyByWrites`) -/

/-- The root's guard reads a binding of the callee activation of context
`[0]`, which the callee wrote. -/
def guardForeign : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 1)),
    fun _ => .finish (.start (1, 0) [] none (0, 2)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o
      { test := fun _ => .read (Place.binding ([0], 1) "g") fun x =>
          .result (match x with
            | .owned (.int _ _ n) => n != 0
            | _ => false) } (0, 3))),
    fun _ => .finish (.atomicEnd (0, 4)),
    fun _ => .finish (.join (0, 5)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .finish (.call (2, 0) [] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun a => .write (v a "g") (.owned (u8 0)) (.finish (.goto (2, 1))),
    fun _ => .finish (.ret []) ]
]⟩

/-- The root creates, starts, and begins its statement after `[0]`'s callee
wrote `g`. -/
def foreignWaits : List StrandId := [[], [], [0], [0], []]

-- The root waits at its false guard, no word read. The callee's return writes
-- nothing, and after it the root's test is not defined, so the root does not
-- wait.
#guard (afterSteps guardForeign {} foreignWaits).map (fun m => waitsAtomic guardForeign {} m []) ==
  some true
#guard (afterSteps guardForeign {} foreignWaits).map (fun m =>
    match stepBy guardForeign {} m [0] with
    | some m' =>
      (stepEvents m m').all (fun e =>
        match e.kind with
        | .access a => !a.writes
        | _ => true) &&
        m'.ended.isNone && !waitsAtomic guardForeign {} m' []
    | none => false) == some true
-- Corrected: the guard's test reads a binding of another strand's activation,
-- which `RowsStayLocalIn` leaves out.
#guard (afterSteps guardForeign {} foreignWaits).map (fun m => rowsStayLocalAt guardForeign {} m) ==
  some false

/-! ## The end of life of a read-only statement's object (`ReadOnlyNeverWrites`) -/

/-- In a statement on a read-only handle, the strand writes the handle it
read to a second binding and releases both bindings, which no share
counted. -/
def readOnlyRelease : Script := ⟨[[
  fun a => .finish (.create .shared Owned.handles (pair 0 0) (v a "s") (0, 1)),
  fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o { readOnly := true } (0, 2))),
  fun a => .read (v a "s") fun h =>
    .write (v a "d") h
      (.finish (.scopeExit [] [(v a "s", Owned.handles), (v a "d", Owned.handles)] (0, 3))),
  fun _ => .finish (.atomicEnd (0, 4)),
  fun _ => .finish (.ret [(statusOwned 0)])
]]⟩

/-- The machine after the creation, the statement's beginning and point, the
row that copies the handle, the two releases and the object's end of life. -/
def beforeStateRelease : Option (Machine Pt) := afterSteps readOnlyRelease {} (List.replicate 7 [])

-- The strand still holds the object for reads only, and its next step, the
-- release the end of life owes, consumes the object's state.
#guard beforeStateRelease.map (fun m =>
    (m.strand? []).map fun st => st.reach.readOnly && st.reach.holding == [([], 0)]) == some (some true)
#guard beforeStateRelease.map (fun m =>
    match stepBy readOnlyRelease {} m [] with
    | some m' =>
      (stepEvents m m').any fun e =>
        e.kind == .access { kind := .consume, place := ⟨.state ([], 0), []⟩ }
    | none => false) == some true
-- Corrected: the statement is of steps after which the object lives, and its
-- life has ended; the row's copy of the handle is one no share counted.
#guard beforeStateRelease.map (fun m =>
    match stepBy readOnlyRelease {} m [] with
    | some m' => (m'.obj? ([], 0)).map (·.live) == some false
    | none => false) == some true
#guard (machinesOf readOnlyRelease {}).any fun m => !handlesCountedAt m

/-- The machine at which `s1`'s first statement executes on `first`, before
its block's write. -/
def beforeTargetWrite : Option (Machine Pt) := afterSteps s1 {} (List.replicate 5 [])

-- The strand holds the object through a handle that is not read-only, and its
-- next step writes the state of the object, which lives on. The statement
-- holds of the target only where the handle is read-only: without that
-- condition it is false here.
#guard beforeTargetWrite.map (fun m =>
    (m.strand? []).map fun st => (st.reach.holding, st.reach.readOnly)) == some (some ([([], 0)], false))
#guard beforeTargetWrite.map (fun m =>
    match stepBy s1 {} m [] with
    | some m' =>
      (m'.obj? ([], 0)).map (·.live) == some true &&
        (stepEvents m m').any fun e =>
          e.kind == .access { kind := .write, place := ⟨.state ([], 0), []⟩ }
    | none => false) == some true

/-! ## Two sites with a member that does not complete (`NonCompletingIteration`) -/

/-- The root and a context it starts each reach a site whose first member's
first step is not defined and whose second makes a host call that does not
wait. -/
def twoStuckSites : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1))),
    fun _ => .finish (.start (3, 0) [] none (0, 2)),
    fun a => .finish (.overlap [((2, 0), []), ((1, 0), [("r", .ref (at' a "A" 0))])] [] (0, 3)),
    fun _ => .finish (.join (0, 4)),
    exitTens ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .finish (.host "write" [] false p [] (1, 1))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "missing") fun _ => .finish (.goto (2, 1)),
    fun _ => .finish (.ret []) ],
  [ fun a => .write (v a "B") (.owned (pair 0 0)) (.finish (.goto (3, 1))),
    fun a => .finish (.overlap [((2, 0), []), ((1, 0), [("r", .ref (at' a "B" 0))])] [] (3, 2)),
    fun _ => .finish (.ret []) ]
]⟩

/-- Whether origin `x` executes for a member of the site of member `k` that
comes after it: the `late` of `NonCompletingIteration` as first written. -/
def laterMemberB (m : Machine Pt) (x : StrandId) (k : MemberKey) : Bool :=
  m.members.any fun (y, k') =>
    y.isPrefixOf x && k'.origin == k.origin && k'.site == k.site && decide (k.index < k'.index)

/-- The first member of the root's site, taken. -/
def rootFirst : MemberKey := { origin := [], site := 0, index := 0, taken := true }

-- Taken, every final has a host effect of the second member of each site
-- while the first member of the root's site has not completed. The effect of
-- origin `[0, 1]` is of no later member of the root's site, and no execution
-- that overlaps nothing has a host effect, so no `late` the statement as
-- first written allowed held it.
#guard (explore twoStuckSites takeAll 80 (Machine.start twoStuckSites)).map (fun ms =>
    ms.all fun m =>
      m.members.contains ([1], rootFirst) && (m.strand? [1]).map (·.completed) == some false &&
        (history m.trace).any (fun e => e.origin == [2]) &&
        (history m.trace).any (fun e => e.origin == [0, 1]) &&
        !laterMemberB m [0, 1] rootFirst) == some true
#guard (explore twoStuckSites {} 80 (Machine.start twoStuckSites)).map
    (fun ms => ms.all fun m => (history m.trace).isEmpty) == some true
-- Corrected: `late` holds host effects of every origin after a member that has
-- not completed, and each host effect of every final is one.
#guard (explore twoStuckSites takeAll 80 (Machine.start twoStuckSites)).map (fun ms =>
    !ms.isEmpty && ms.all fun m => (history m.trace).all fun e => afterIncompleteB m e.origin) == some true

/-! ## A member that ends the execution (`NonCompletingIteration`) -/

/-- The first member's first step is not defined; the second ends the
execution. -/
def memberEnds : Script := ⟨[
  [ fun _ => .finish (.overlap [((2, 0), []), ((1, 0), [])] [] (0, 1)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .finish (.endExecution "exit_now" [] (status 7)) ],
  [ fun a => .read (v a "missing") fun _ => .finish (.goto (2, 1)),
    fun _ => .finish (.ret []) ]
]⟩

-- The views permit the site. In order the execution never ends; taken, the
-- second member's end of the execution is a waiting host call, which the
-- machine gives a member no meaning for (`whyMemberHost`), so it is stuck
-- while the first has not completed.
#guard (pathJudges).runPermits [{ accesses := [] }, { accesses := [] }]
#guard (finals memberEnds {}).map (·.ended) == [none]
#guard (finals memberEnds takeAll).map (·.ended) == [none]
#guard (machinesOf memberEnds takeAll).any fun m =>
  match stepStrand memberEnds takeAll m [1] with
  | .stop (.stuck why) => why == whyMemberHost
  | _ => false
-- Corrected: the end of the execution is a waiting step [HOST-2], so
-- `SitesFaithfulIn` asks the second member's view to be one that may wait,
-- which these views are not, and the judgment refuses a view that may wait.
#guard (Control.endExecution "exit_now" [] (status 7) : Control Pt).waits
#guard (machinesOf memberEnds takeAll).any fun m =>
  !sitesFaithfulAt pathJudges (oneSite [{ accesses := [] }, { accesses := [] }]) memberEnds m
#guard !(pathJudges).runPermits [{ accesses := [] }, { accesses := [], mayWait := true }]

/-! ## A later member ends an object's last handle (`NonCompletingIteration`) -/

/-- The second member receives the one handle of a shared object and releases
it; the first member's first step is not defined. -/
def lateRelease : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "s") (0, 1)),
    fun a => .consume (v a "s") fun h =>
      .finish (.overlap [((2, 0), []), ((1, 0), [("h", h)])] [] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "missing") fun _ => .finish (.goto (2, 1)),
    fun _ => .finish (.ret []) ]
]⟩

-- In order the object keeps its state, the second member never executing.
-- Taken, the second member ends the object's life and its state is released,
-- though no strand holds the object and no member created it.
#guard (pathJudges).runPermits [{ accesses := [] }, { accesses := [wr ["S"]] }]
#guard (explore lateRelease {} 80 (Machine.start lateRelease)).map (fun ms => ms.map stateOf) ==
  some [some (renderHeld (.owned (u8 7)))]
#guard (explore lateRelease takeAll 80 (Machine.start lateRelease)).map (fun ms =>
    !ms.isEmpty && ms.all fun m =>
      stateOf m != some (renderHeld (.owned (u8 7))) &&
        m.strands.all (fun st => st.reach.holding.isEmpty) &&
        (m.strand? [0]).map (·.completed) == some false) == some true
-- Corrected: an object one of whose handles a late origin ended is not
-- compared (`UntouchedLate`), and the second member ended this one's.
#guard (explore lateRelease takeAll 80 (Machine.start lateRelease)).map (fun ms =>
    !ms.isEmpty && ms.all fun m =>
      m.trace.toList.any fun e => e.kind == .handleEnd ([], 0) && afterIncompleteB m e.origin) ==
  some true

/-! ## An order shorter than the effects taken (`PermissionKeepsInOrder` (b)) -/

/-- The site of `twoHosts` taken, under an order of host effects that names
the second member's alone. -/
def shortOrder : Env :=
  { inputs := { hostOutcome := outcomes, hostOrder := [[1]] }, overlap := fun _ _ => true }

-- Taken, the second member's host effect is in turn and then the first's,
-- the order having no entry left: every final has ended with every member
-- complete, after more host effects than the order names. An exchange of
-- entries leaves a one-entry order as it is, and under it no execution that
-- overlaps nothing ends or shows a host event: the first member executes
-- first and its host effect is not in turn.
#guard (explore twoHosts shortOrder 80 (Machine.start twoHosts)).map (fun ms =>
    !ms.isEmpty && ms.all fun m =>
      m.ended.isSome && decide (shortOrder.inputs.hostOrder.length < m.hostDone) &&
        m.strands.all (fun st => !st.member || st.completed)) == some true
#guard (explore twoHosts shortOrder.inOrder 80 (Machine.start twoHosts)).map (fun ms =>
    !ms.isEmpty && ms.all fun m => m.ended.isNone && (history m.trace).isEmpty) == some true
-- Corrected: the statements take that the inputs' orders name every ordered
-- effect taken [EXEC-7], which no final does here.
#guard (explore twoHosts shortOrder 80 (Machine.start twoHosts)).map (fun ms =>
    !ms.isEmpty && ms.all fun m => !Probe.Determinism.covers shortOrder m) == some true

/-! ## A site inside a member no execution in order reaches (`SitesFaithfulIn`) -/

/-- The root's site lists `C` and gives its second member a reference to it;
the first member's first step is not defined. The second member reaches a
site of two members that accumulate into `C` through `addCodes`, and that
site lists no cell. -/
def sitesGap : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap [((2, 0), []), ((1, 0), [("c", .ref (v a "C"))])]
      [{ cell := v a "C", family := .op (u8 0) addCodes }] (0, 2)),
    fun a => exitWith (v a "C") ],
  [ fun a => .read (v a "c") fun c => .finish (.overlap
      [((3, 0), [("c", c), ("x", .owned (u8 3))]), ((3, 0), [("c", c), ("x", .owned (u8 4))])] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "missing") fun _ => .finish (.goto (2, 1)),
    fun _ => .finish (.ret []) ],
  [ fun a => accumulateBy addCodes a (3, 1),
    fun _ => .finish (.ret []) ]
]⟩

/-- The root's site: the first member makes no access and the second
accumulates `C`; the second member's site: both accumulate `C`. -/
def sitesGapSites : Sites :=
  { view := fun o n =>
      if o.isEmpty && n == 0 then .run [{ accesses := [] }, accumulatorView]
      else if o == [1] && n == 0 then .run [accumulatorView, accumulatorView]
      else .run [],
    place := fun _ _ _ q => rootPlace q }

-- The judgment permits both sites. In order the inner site is never reached,
-- so the premise as first written, over executions that overlap nothing,
-- held; taken, it is reached, lists no cell its view accumulates, and its
-- members race on the second member's copy of `C`.
#guard (pathJudges (identities := ["add"])).runPermits [{ accesses := [] }, accumulatorView]
#guard (pathJudges (identities := ["add"])).runPermits [accumulatorView, accumulatorView]
#guard (machinesOf sitesGap {}).all (sitesFaithfulAt (pathJudges (identities := ["add"])) sitesGapSites sitesGap)
#guard !raceFree sitesGap takeAll
-- Corrected: the premise is of every site the execution at hand passes,
-- whatever the choice there.
#guard (machinesOf sitesGap takeAll).any fun m =>
  !sitesFaithfulAt (pathJudges (identities := ["add"])) sitesGapSites sitesGap m

/-! ## A start that passes a handle no share counted (`ChapterTwelveRaceFree`) -/

/-- The root passes a copy of its handle of a frozen object to a context it
starts, then releases its own; the context reads the frozen value. -/
def uncountedStart : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "f") (0, 1)),
    fun a => .read (v a "f") fun h => .finish (.start (1, 0) [("h", h)] none (0, 2)),
    fun a => .finish (.scopeExit [] [(v a "f", Owned.handles)] (0, 3)),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "h") (handleOf fun o => .read ⟨.frozen o, []⟩ fun _ => .finish (.goto (1, 1))),
    fun _ => .finish (.ret []) ]
]⟩

-- Each binding access stays in its own frame, even when the copied
-- handle outlives the one that was counted.
#guard (machinesOf uncountedStart {} 12).all fun m =>
  m.trace.toList.all fun e => match e.kind with
    | .access a => match a.place.root with
      | .binding act _ => act == (e.strand, 0)
      | _ => true
    | _ => true

-- The value can still be read after the count reaches zero, until the
-- object release. Exactly these reads fail the added handle condition.
def readsAfterLastEnd (m : Machine Pt) : Bool :=
  (m.obj? firstObject).any (·.handles == 0) &&
    (stepBy uncountedStart {} m [0]).any fun n =>
      (stepEvents m n).any fun e =>
        e.kind == .access { kind := .read, place := ⟨.frozen firstObject, []⟩ }

#guard (machinesOf uncountedStart {} 12).any readsAfterLastEnd
#guard (machinesOf uncountedStart {} 12).all fun m =>
  rowsStayLocalAt uncountedStart {} m == !readsAfterLastEnd m

-- Read while the counted handle is still live. Every prefix passes the
-- source checks, but no handle end orders that read before the release.
def readBeforeEnd : List StrandId := [[], [], [0], [], [], [], []]
#guard (List.range (readBeforeEnd.length + 1)).all fun i =>
  (afterSteps uncountedStart {} (readBeforeEnd.take i)).any (rowsStayLocalAt uncountedStart {})
#guard (afterSteps uncountedStart {} readBeforeEnd).any fun m => races m.trace
#guard (machinesOf uncountedStart {} 12).any fun m => races m.trace
-- Corrected: the count of handles is a premise, and after the start the store
-- holds two handles of an object that has one.
#guard (afterSteps uncountedStart {} [[], []]).any fun m =>
  handlesHeld m firstObject == 2 && (m.obj? firstObject).any (·.handles == 1) && !handlesCountedAt m
#guard (machinesOf uncountedStart {} 12).any fun m => !handlesCountedAt m

/-! ## A step outside the site between two members' (`PermissionKeepsInOrder` (b)) -/

/-- The root starts a context that writes the root's `X` by its name, then
reaches a site whose members each read `X` and write what they read to their
own part of `A`. -/
def outsiderBetween : Script := ⟨[
  [ fun a => .write (v a "X") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 2))),
    fun _ => .finish (.start (2, 0) [] none (0, 3)),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 0)), ("x", .ref (v a "X"))]),
       ((1, 0), [("r", .ref (at' a "A" 1)), ("x", .ref (v a "X"))])] [] (0, 4)),
    fun _ => .finish (.join (0, 5)),
    exitTens ],
  [ fun a => .read (v a "x") fun x =>
      match x with
      | .ref p _ => .read p fun y => writeThrough a y (1, 1)
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ],
  [ fun _ => .write (v ([], 0) "X") (.owned (u8 5)) (.finish (.goto (2, 1))),
    fun _ => .finish (.ret []) ]
]⟩

-- The judgment permits the members, which only read `X`. Taken, the second
-- member reads `X` before the context writes it and the first after, so an
-- execution ends with 50; executed in order the first member reads first, and
-- no execution that overlaps nothing ends with 50.
#guard (pathJudges).runPermits
  [{ accesses := [rd ["X"], wr ["A", "0"]] }, { accesses := [rd ["X"], wr ["A", "1"]] }]
#guard (finals outsiderBetween takeAll).any (·.ended == some (renderHeld (status 50)))
#guard !(finals outsiderBetween {}).any (·.ended == some (renderHeld (status 50)))
-- Corrected: the statements take the premises `ChapterTwelveRaceFree` takes,
-- and the context's row names a binding of the root's activation that no
-- reference of its own selects.
#guard (machinesOf outsiderBetween takeAll).any fun m => !rowsStayLocalAt outsiderBetween takeAll m

/-! ## A later member's step that is not defined (`TakenMemberStepsDefined`) -/

/-- The first member never returns; the second member's first step is not
defined. -/
def lateStuck : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [])] [] (0, 1)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .finish (.goto (1, 0)) ],
  [ fun a => .read (v a "missing") fun _ => .finish (.goto (2, 1)),
    fun _ => .finish (.ret []) ]
]⟩

-- The views permit the site. In order the second member never executes, and
-- no machine within twelve steps has a stuck strand; taken, its step is not
-- defined while the first member runs on. No premise of the statements of
-- part L12 excludes it: a step that is not defined makes no event.
#guard (pathJudges).runPermits
  [{ accesses := [] }, { accesses := [{ use := .read, place := some ["own", "missing"], own := true }] }]
#guard (passed lateStuck {} 12 (Machine.start lateStuck)).all fun m => !Probe.Determinism.anyStuck lateStuck {} m
#guard (passed lateStuck takeAll 4 (Machine.start lateStuck)).any fun m => Probe.Determinism.anyStuck lateStuck takeAll m

/-- The first member overlaps two members of its own, then takes a step that
is not defined; the second member returns. Taken, the first member reaches
that step only after its own site's join. -/
def nestedLateStuck : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [])] [] (0, 1)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun _ => .finish (.overlap [((2, 0), []), ((2, 0), [])] [] (1, 1)),
    fun a => .read (v a "missing") fun _ => .finish (.goto (1, 2)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

/-! ## The rows of the fixtures are not lawful over every value (`AccRow.Lawful`) -/

-- `addCodes` adds two integer codes and keeps its first operand otherwise,
-- so it is not commutative over all of `Owned`, as `AccRow.Lawful` asked when
-- first written. Corrected, the laws are asked at the cell's type, at which
-- `addCodes` has them (`addCodesLawful`).
#guard renderOwned (addCodes Owned.unit (u8 1)) != renderOwned (addCodes (u8 1) Owned.unit)

/-! ## An execution the host terminates (`PermissionKeepsInOrder` (b), `HostEffectsFollowSharedState`, `NonCompletingIteration`) -/

/-- `localWrite`'s site taken, and the host's termination before any host
effect, the orders naming its place and its end. -/
def terminatedLocal : Env :=
  { inputs := { termination := some (0, status 9), hostOrder := [[]], firstEnd := [[]] },
    overlap := fun _ _ => true }

-- Taken, both members complete and the host terminates before the root's
-- join, which would drop their activations: a final whose orders name every
-- effect it took, with no race. Executed in order each member's activation
-- goes at its return, so no final that overlaps nothing under these orders,
-- which no exchange of entries changes, holds that store: (b) as first written
-- does not hold of it.
#guard premisesHold pathJudges (oneSite ownParts) localWrite terminatedLocal
#guard (explore localWrite terminatedLocal 80 (Machine.start localWrite)).map (fun ms =>
    ms.any fun m =>
      (seen m).ended == some (renderHeld (status 9)) && m.strands.all (fun st => !st.member || st.completed) &&
        Probe.Determinism.covers terminatedLocal m && !races m.trace &&
        match explore localWrite terminatedLocal.inOrder 80 (Machine.start localWrite) with
        | some ns => !ns.isEmpty && ns.all fun n => (seen n).store != (seen m).store
        | none => false) == some true

/-- `twoHosts`'s site taken, the second member's host effect first, and the
host's termination after one host effect, the orders naming its end. -/
def terminatedHosts : Env :=
  { inputs := { hostOutcome := outcomes, hostOrder := [[1], [0]], firstEnd := [[]],
                termination := some (1, status 9) },
    overlap := fun _ _ => true }

-- Taken, the second member's host effect is in turn and the termination
-- takes the next place, the first member's: every final has ended with the
-- first member not complete, its orders naming every effect it took, and a
-- history with the second member's host event and none of the first's.
#guard premisesHold pathJudges (oneSite ownParts) twoHosts terminatedHosts
#guard (explore twoHosts terminatedHosts 80 (Machine.start twoHosts)).map (fun ms =>
    !ms.isEmpty && ms.all fun m =>
      (seen m).ended == some (renderHeld (status 9)) && (m.strand? [0]).map (·.completed) == some false &&
        Probe.Determinism.covers terminatedHosts m && !races m.trace &&
        (history m.trace).any (·.origin == [1]) && !(history m.trace).any (·.origin == [0])) == some true
-- Executed in order under either order an exchange gives, the first member
-- executes first: its host effect is not in turn and nothing ends, or it takes
-- the first place and the termination the next. So every execution that
-- overlaps nothing and holds the termination's event, which ends it, holds the
-- first member's host event; a history merged with late host events keeps it,
-- and none comes to the taken one's: `NonCompletingIteration` and
-- `HostEffectsFollowSharedState` as first written do not hold of it.
#guard [[[1], [0]], [[0], [1]]].all fun (order : List StrandId) =>
  (explore twoHosts (Env.inOrder { terminatedHosts with inputs := { terminatedHosts.inputs with hostOrder := order } })
      80 (Machine.start twoHosts)).map (fun ns =>
    !ns.isEmpty && ns.all fun n =>
      !n.trace.toList.any (fun e => e.kind matches .hostTermination _) ||
        (history n.trace).any (·.origin == [0])) == some true
-- Corrected: the statements, and the pieces through `TakenFaithful`, speak of
-- an execution the host has not terminated (`HostTerminated`), and the trace
-- of every final above holds the termination's event. Of a terminated one
-- `TerminatedFollowsInOrder` speaks; `Fixtures/HostTermination.lean` checks
-- both cases against it.
#guard (explore localWrite terminatedLocal 80 (Machine.start localWrite)).map (fun ms =>
    !ms.isEmpty && ms.all fun m => m.trace.toList.any fun e => e.kind matches .hostTermination _) == some true
#guard (explore twoHosts terminatedHosts 80 (Machine.start twoHosts)).map (fun ms =>
    !ms.isEmpty && ms.all fun m => m.trace.toList.any fun e => e.kind matches .hostTermination _) == some true

/-! ## A child that creates a shared object (`ChildSources.held`) -/

/-- Steps of strand `s` from `m`, alone, until it completes or `fuel` steps
are used. -/
def runStrand (c : C) (env : Env) (s : StrandId) : Nat → Machine P → Machine P
  | 0, m => m
  | n + 1, m =>
    match m.strand? s with
    | some st =>
      if st.completed then m
      else
        match stepBy c env m s with
        | some m' => runStrand c env s n m'
        | none => m
    | none => m

/-- The accesses of `m`'s trace after `start`'s that are not an object's
cleanup: a child's accesses after the launch (`ChildAccess`). -/
def childAccessesB (start m : Machine P) : List Access :=
  (List.range m.trace.size).filterMap fun i =>
    if start.trace.size ≤ i && !m.objectReleaseAt i then
      match m.trace[i]? with
      | some e => match e.kind with
        | .access a => some a
        | _ => none
      | none => none
    else none

/-- `ChildSources.held` as part L12 first wrote it, decided at one access:
the state an access names is held by the starter's statement. -/
def oldHeldB (holding : List ObjId) (a : Access) : Bool :=
  match a.place.root with
  | .state o => holding.contains o
  | _ => true

/-- `ChildSources.held` corrected: or the object was born under the child `z`
and the actual launch `start` has no such object. -/
def correctedHeldB (start : Machine P) (z : StrandId) (holding : List ObjId) (a : Access) : Bool :=
  match a.place.root with
  | .state o => holding.contains o || (z.isPrefixOf o.1 && (start.obj? o).isNone)
  | _ => true

/-- Whether an access names the state of an object. -/
def namesStateB (a : Access) : Bool :=
  match a.place.root with
  | .state _ => true
  | _ => false

/-- The first member creates a shared object, releases its only handle and
returns. -/
def memberCreates : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [])] [] (0, 1)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (1, 1)),
    fun a => .finish (.scopeExit [] [(v a "s", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

/-- The launch of the site, taken. -/
def memberLaunch : Option (Machine Pt) := afterSteps memberCreates takeAll [[]]

/-- The first member's isolated return from the launch. -/
def memberReturn : Option (Machine Pt) :=
  memberLaunch.map fun m => runStrand memberCreates takeAll.solo [0] 20 m

-- The first member completes alone from the launch, and the starter holds no
-- object there.
#guard (memberReturn.bind (·.strand? [0])).map (·.completed) == some true
#guard (memberLaunch.bind (·.strand? [])).map (·.reach.holding) == some []
-- It makes, after the launch and not as an object's cleanup, an access at
-- the state of an object the starter's statement does not hold: `held` as
-- first written is false of it.
#guard (do
    let s ← memberLaunch
    let m ← memberReturn
    let st ← s.strand? []
    some ((childAccessesB s m).any fun a => namesStateB a && !oldHeldB st.reach.holding a)) == some true
-- Corrected: the object was born under the child and the launch has none such,
-- and every access of its return names such an object or one held.
#guard (do
    let s ← memberLaunch
    let m ← memberReturn
    let st ← s.strand? []
    some ((childAccessesB s m).all (correctedHeldB s [0] st.reach.holding))) == some true

/-! ## A member that branches on its cell and never returns (`SerialMatchesInOrder` (b)) -/

/-- A site that lists `C`, which holds 5, as a cell of `addCodes`; its first
member's rows are `body` and its second returns at once. The execution exits
with `C`. -/
def besideCell (body : List (ActId → Row Pt)) : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 5)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap [((1, 0), [("c", .ref (v a "C"))]), ((2, 0), [])]
      [{ cell := v a "C", family := .op (u8 0) addCodes }] (0, 2)),
    fun a => exitWith (v a "C") ],
  body,
  [ fun _ => .finish (.ret []) ]
]⟩

/-- The first member reads the cell, makes the host call `zero` where it reads
0 and `other` where it does not, and then reads a binding that does not
exist. -/
def divergentCell : Script := besideCell
  [ fun a => .read (v a "c") fun c =>
      match c with
      | .ref p _ => .read p fun x =>
        .finish (.host (if renderHeld x == renderHeld (.owned (u8 0)) then "zero" else "other") []
          false (v a "y") [] (1, 1))
      | _ => .outside "not a reference",
    fun a => .read (v a "missing") fun _ => .finish (.ret []) ]

def addJudges : Judges Path' := pathJudges (identities := ["add"])

/-- The first member's host effect, then the end of the execution, each site
taken. -/
def firstHost : Env :=
  { inputs := { hostOrder := [[0], []], firstEnd := [[]] }, overlap := fun _ _ => true }

/-- The histories, as they show, of every machine an execution passes
through. -/
def historiesOf (c : Script) (env : Env) : List (List (StrandId × EvKind)) :=
  (machinesOf c env).map fun m => (history m.trace).map Event.proj

/-- What `Cell.reductionAccesses` asks of the join's accesses at the site the
root reaches after `n` steps: whether each is defined there. -/
def targetsDefinedB (c : Script) (n : Nat) (cl : Cell) : Option Bool := do
  let m ← afterSteps c takeAll (List.replicate n [])
  let st ← m.strand? []
  some ((cl.reductionAccesses st.reach).all fun a =>
    a.defined m.store (if a.writes then st.writes else st.reach.holding))

/-- The history of the first member's run alone from the launch after `n`
steps of the root, its copy of cell 0 holding `x`. -/
def aloneFrom (c : Script) (n : Nat) (x : Owned) : Option (List (StrandId × EvKind)) :=
  (afterSteps c takeAll (List.replicate n [])).map fun m =>
    let start := { m with store := m.store.setRoot (copyPlace ([0], 0) 0).root (some (.owned x)) }
    (history (runStrand c takeAll.solo [0] 20 start).trace).map Event.proj

-- The judgment permits the site, and the premises the pieces take of the
-- execution hold of every final the host's effects cover, with no race.
#guard addJudges.runPermits [accumulatorView, accumulatorView]
#guard premisesHold addJudges (oneSite [accumulatorView, accumulatorView]) divergentCell firstHost
#guard (explore divergentCell firstHost 80 (Machine.start divergentCell)).map (fun ms =>
    !ms.isEmpty && ms.all fun m => Probe.Determinism.covers firstHost m && !races m.trace) == some true
-- No member that reads the cell returns, so `CellsAccumulate`, which speaks of
-- members that return, asks nothing of this code.
#guard (explore divergentCell firstHost.inOrder 80 (Machine.start divergentCell)).map
  (fun ms => !ms.isEmpty && ms.all fun m => !membersReturnedB m) == some true
-- Taken, the member reads its copy, which starts at the identity, and calls
-- `zero`; in order it reads 5 and calls `other`. No machine an execution in
-- order passes through has the taken history, and none of the taken effects is
-- late: piece 1 (b), `HostEffectsFollowSharedState` and
-- `NonCompletingIteration` do not hold of it.
#guard (finals divergentCell firstHost).all fun s => s.history.length == 1
#guard (explore divergentCell firstHost 80 (Machine.start divergentCell)).map (fun ms => ms.all fun m =>
    !(historiesOf divergentCell firstHost.inOrder).contains ((history m.trace).map Event.proj) &&
      (history m.trace).all fun e => !afterIncompleteB m e.origin) == some true
-- `MemberSite.Contributions`, which compares the runs alone from two starts of
-- the copy at every prefix, is false of it.
#guard (aloneFrom divergentCell 2 (u8 0)).isSome
#guard aloneFrom divergentCell 2 (u8 0) != aloneFrom divergentCell 2 (u8 5)

/-! ## A member that names its copy (`SerialMatchesInOrder`) -/

/-- The first member reads the binding its copy of the cell has, and makes a
host call. -/
def copyRead : Script := besideCell
  [ fun a => .read (v a (copyPrefix ++ "0")) fun _ =>
      .finish (.host "write" [] false (v a "y") [] (1, 1)),
    fun _ => .finish (.ret []) ]

-- Taken, every member completes and the execution ends with the host effect;
-- in order the binding does not exist, the member's first step is not defined,
-- and no execution has the effect: piece 1 (b) and `PermissionKeepsInOrder`
-- (b) do not hold of it.
#guard premisesHold addJudges (oneSite [accumulatorView, accumulatorView]) copyRead firstHost
#guard (explore copyRead firstHost 80 (Machine.start copyRead)).map (fun ms =>
    !ms.isEmpty && ms.all fun m => m.ended.isSome && (history m.trace).any (·.origin == [0]) &&
      Probe.Determinism.covers firstHost m && !races m.trace) == some true
#guard (finals copyRead firstHost.inOrder).map (·.ended) == [none]
#guard (historiesOf copyRead firstHost.inOrder).all (·.isEmpty)
-- `CopyNamesApart` is false of it.
#guard (machinesOf copyRead firstHost).any fun m => !copyNamesAt copyRead m

/-- The first member writes 5 to the binding its copy of the cell has. -/
def copyWrite : Script := besideCell
  [ fun a => .write (v a (copyPrefix ++ "0")) (.owned (u8 5)) (.finish (.goto (1, 1))),
    fun _ => .finish (.ret []) ]

-- In order the write is of a binding of the member's own and the cell keeps
-- its value, as a contribution of 0 leaves it; taken, the join adds 5. Every
-- member returns in both: neither direction of piece 1 holds of it.
#guard premisesHold addJudges (oneSite [accumulatorView, accumulatorView]) copyWrite {}
#guard premisesHold addJudges (oneSite [accumulatorView, accumulatorView]) copyWrite takeAll
#guard (explore copyWrite {} 80 (Machine.start copyWrite)).map
  (fun ms => !ms.isEmpty && ms.all membersReturnedB) == some true
#guard (finals copyWrite {}).map (·.ended) == [some (renderHeld (status 5))]
#guard (finals copyWrite takeAll).map (·.ended) == [some (renderHeld (status 10))]
#guard (machinesOf copyWrite takeAll).any fun m => !copyNamesAt copyWrite m

/-! ## A site that lists a member's copy by its name (`PermissionSeparates`,
`ChapterTwelveRaceFree`) -/

/-- The root's site lists `C`. Its first member reaches a site of two members
that lists, as its cell, the binding that member's own copy of `C` has, and
each of those two accumulates into `C`. -/
def copyListed : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap [((1, 0), [("c", .ref (v a "C"))]), ((3, 0), [])]
      [{ cell := v a "C", family := .op (u8 0) addCodes }] (0, 2)),
    fun a => exitWith (v a "C") ],
  [ fun a => .read (v a "c") fun c => .finish (.overlap
      [((2, 0), [("c", c), ("x", .owned (u8 1))]), ((2, 0), [("c", c), ("x", .owned (u8 2))])]
      [{ cell := v a (copyPrefix ++ "0"), family := .op (u8 0) addCodes }] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun a => accumulateBy addCodes a (2, 1),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

/-- Both sites' views accumulate the place `C`, which stands for the cell each
site lists. -/
def copyListedSites : Sites :=
  { view := fun o n =>
      if (o.isEmpty || o == [0]) && n == 0 then .run [accumulatorView, accumulatorView] else .run [],
    place := fun o _ _ q =>
      if q != ["C"] then none
      else if o.isEmpty then some (v ([], 0) "C") else some (v ([0], 0) (copyPrefix ++ "0")) }

/-- What the judgment separates is apart at both sites: each has one place. -/
theorem copyListedSeparation :
    SeparationSound addJudges copyListedSites.view copyListedSites.denotes := by
  have only : ∀ {o n k q x}, copyListedSites.denotes o n k q x → q = ["C"] := by
    intro o n k q x h
    change (if q != ["C"] then none else _) = some x at h
    split at h
    · cases h
    · rename_i eq
      simpa using eq
  intro o n k k' p q x y _ hp hq proved
  rw [only hp, only hq] at proved
  rcases proved with sep | ⟨_, l, _, _, cert, _, _⟩
  · have e : addJudges.separate ["C"] ["C"] = .unproved := by decide +kernel
    rw [e] at sep
    cases sep
  · change (if _ then _ else _) = SiteView.certified l at cert
    split at cert <;> cases cert

-- The judgment permits both sites, and every other premise the statement
-- took holds of the taken choice, `RowsStayLocalIn` too.
#guard addJudges.runPermits [accumulatorView, accumulatorView]
#guard premisesHold addJudges copyListedSites copyListed takeAll
-- `C` leads each inner member to the outer member's copy, which the inner
-- site lists, and not to a copy of its own: two members of one taken site
-- write one place, a race.
#guard (explore copyListed takeAll 80 (Machine.start copyListed)).map (fun ms =>
    !ms.isEmpty && ms.all fun m =>
      (List.range m.trace.size).any fun i => (List.range m.trace.size).any fun j =>
        conflict m.trace i j && !m.objectReleaseAt i && !m.objectReleaseAt j &&
          (match m.trace[i]?, m.trace[j]? with
           | some e, some e' => apartB m e.origin e'.origin
           | _, _ => false)) == some true
#guard !raceFree copyListed takeAll
-- Corrected: `CopiesUnnamedIn` is false of it.
#guard !copiesUnnamed copyListed takeAll

/-! ## A listed cell the starter may not write (`SerialMatchesInOrder` (a)) -/

/-- The place of the frozen value `frozenTarget` lists. -/
def frozenCell : Cell := { cell := ⟨.frozen ([], 0), []⟩, family := .op (u8 0) addCodes }

/-- A site that lists a frozen value as a cell, which no member touches. -/
def frozenTarget : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "f") (0, 1)),
    fun _ => .finish (.overlap [((1, 0), []), ((1, 0), [])] [frozenCell] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .finish (.ret []) ]
]⟩

/-- The views' place `C` stands for the frozen value. -/
def frozenSites : Sites :=
  { oneSite [accumulatorView, accumulatorView] with
    place := fun _ _ _ q => if q == ["C"] then some frozenCell.cell else rootPlace q }

-- In order the execution ends with every member returned; taken, the join
-- writes the frozen value, which is not defined, and nothing ends: piece 1 (a)
-- and `PermissionKeepsInOrder` (a) do not hold of it.
#guard premisesHold addJudges frozenSites frozenTarget {}
#guard (explore frozenTarget {} 80 (Machine.start frozenTarget)).map
  (fun ms => !ms.isEmpty && ms.all membersReturnedB) == some true
#guard (finals frozenTarget {}).map (·.ended) == [some (renderHeld (status 0))]
#guard (finals frozenTarget takeAll).map (·.ended) == [none]
-- `MemberSite.Targets`, which asks that the starter may make the join's
-- accesses, is false of it, and true of the cell `besideCell` lists.
#guard targetsDefinedB frozenTarget 1 frozenCell == some false
#guard targetsDefinedB copyWrite 1 { cell := v ([], 0) "C", family := .op (u8 0) addCodes } == some true

/-! ## A site the order of shared effects selects (`ChoiceFaithful`) -/

/-- The root reads a shared state in an atomic statement while the context it
started sets that state from 0 to 1 in another, and after the join comes to a
site of two members if it read 0 and to a site of three if not. -/
def orderedSite : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "a") (0, 1)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => .consume (v a "b") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.atomicBegin o {} (0, 4))),
    fun a => .read (v a "a") (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
      .write (v a "seen") x (.finish (.atomicEnd (0, 5)))),
    fun _ => .finish (.join (0, 6)),
    fun a => .read (v a "seen") fun x => .finish (.goto (0, match x with
      | .owned (.int _ _ 0) => 7
      | _ => 8)),
    fun _ => .finish (.overlap [((2, 0), []), ((2, 0), [])] [] (0, 9)),
    fun _ => .finish (.overlap [((2, 0), []), ((2, 0), []), ((2, 0), [])] [] (0, 9)),
    fun a => .finish (.scopeExit [] [(v a "a", Owned.handles)] (0, 10)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "h") (handleOf fun o => .finish (.atomicBegin o {} (1, 1))),
    fun a => .read (v a "h") (handleOf fun o =>
      .write ⟨.state o, []⟩ (.owned (u8 1)) (.finish (.atomicEnd (1, 2)))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

/-- Every site taken, the shared effects in the order `o`. -/
def orderedBy (o : List StrandId) : Env := { takeAll with inputs := { sharedOrder := o } }

/-- One site of `n` members that access nothing. -/
def idleSite (n : Nat) : Sites := oneSite (List.replicate n { accesses := [] })

/-- The two orders are of one choice: each environment is within the other. -/
example (o o' : List StrandId) : (orderedBy o).Within (orderedBy o') :=
  ⟨fun _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Whether there is a final under the order `o`, and `n` members at each. -/
def membersUnder (o : List StrandId) (n : Nat) : Bool :=
  (explore orderedSite (orderedBy o) 80 (Machine.start orderedSite)).map
    (fun ms => !ms.isEmpty && ms.all fun m => m.ended.isSome && m.members.length == n) == some true

/-- Whether the views of `n` members meet the premises of a site at every
machine under the order `o`. -/
def viewsFit (o : List StrandId) (n : Nat) : Bool :=
  (machinesOf orderedSite (orderedBy o)).all
    (sitesAtChoice (orderedBy o) pathJudges (idleSite n) orderedSite)

-- The root's first site has two members where its statement comes first and
-- three where the other's does.
#guard membersUnder [[], [0]] 2
#guard membersUnder [[0], []] 3
-- Each execution meets the premises with the views of the site it reaches,
-- and neither with those of the other's. So `ChoiceFaithful` takes the views
-- of the machine reached: with one view of the key for every order, no view
-- of a run would meet it here.
#guard premisesHold pathJudges (idleSite 2) orderedSite (orderedBy [[], [0]])
#guard premisesHold pathJudges (idleSite 3) orderedSite (orderedBy [[0], []])
#guard !viewsFit [[0], []] 2
#guard !viewsFit [[], [0]] 3

end Probe.ConcurrencyCounterexamples
