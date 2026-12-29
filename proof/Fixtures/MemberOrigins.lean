import Fixtures.MemberSteps

/-! # Where references, handles and accumulation copies come from

Run the same launch first alone and then with the intervening steps.
Check the source of a place independently of the eventual failed step.
-/

namespace Probe.MemberOrigins

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.MemberSteps

/-! ## A started context reaches the starter's binding -/

def outerC := v ([], 0) "C"

inductive SourceRow where
  | bind | input | immediate | waiting | claim | immediateWrite | waitingWrite

def introduce (how : SourceRow) (a : ActId) : Row Pt :=
  let r := v a "r"
  match how with
  | .bind => .write r (.ref outerC) (.finish (.goto (1, 1)))
  | .input => .finish (.input r (1, 1))
  | .immediate => .finish (.host "read" [] false r [] (1, 1))
  | .waiting => .finish (.host "read" [] true r [] (1, 1))
  | .immediateWrite => .finish (.host "read" [] false (v a "status") [r] (1, 1))
  | .waitingWrite => .finish (.host "read" [] true (v a "status") [r] (1, 1))
  | .claim => .write r (.owned (u8 0))
      (.claim r (fun _ => some (.ref outerC)) fun _ => .finish (.goto (1, 1)))

def outsideWrite (how : SourceRow) : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun _ => .finish (.start (1, 0) [] none (0, 2)),
    fun a => .finish (.overlap [((2, 0), [("r", .ref (v a "C"))]), ((3, 0), [])] [] (0, 3)),
    fun _ => .finish (.join (0, 4)), fun _ => .finish (.ret []) ],
  [ introduce how, fun a => writeThrough a (.owned (u8 1)) (1, 2), fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "r") fun h =>
      match h with
      | .ref p _ => .read p fun w =>
        if heldSame (some w) (some (.owned (u8 0))) then .finish (.ret [])
        else .outside "outside write"
      | _ => .outside "missing reference" ],
  [ fun _ => .finish (.ret []) ]
]⟩

def readerSites := oneSite [{ accesses := [rd ["C"]] }, { accesses := [] }]

def supplied : Env := { takeAll with inputs :=
  { inputValue := fun _ _ => .ref outerC, hostOutcome := fun _ _ => .ref outerC } }

/-- In the write cases only the value written through the argument is a
reference. The result itself is an ordinary value. -/
def sourceEnv : SourceRow → Env
  | .immediateWrite | .waitingWrite =>
    { takeAll with inputs := { hostWrites := fun _ _ => [.ref outerC] } }
  | _ => supplied

def waitsForSource : SourceRow → Bool
  | .waiting | .waitingWrite => true
  | _ => false

def beforeSource (how : SourceRow) : List StrandId :=
  [[], [], []] ++ if waitsForSource how then [[0]] else []

def changedByContext (how : SourceRow) : Bool :=
  let c := outsideWrite how
  let env := sourceEnv how
  (afterSteps c env (beforeSource how)).any fun before =>
    let ready := if waitsForSource how then stepAt c env before (.host [0]) else some before
    ready.any fun m =>
      (stepBy c env.solo m [1]).isSome &&
      (stepBy c env m [0]).any fun n =>
        !referencesStayB n && rowsStayLocalAt c env n &&
        (stepBy c env n [0]).any fun last =>
          coveredInB readerSites last && heldSame (last.store.get? outerC) (some (.owned (u8 1))) &&
          memberFails c env last [1] "outside write"

def sourceAccepted (how : SourceRow) (env : Env := sourceEnv how) : Bool :=
  let c := outsideWrite how
  (afterSteps c env (beforeSource how)).any (rowsStayLocalAt c env)

#guard (readerSites.view [] 0).permits pathJudges
#guard obligationsSoundB pathJudges readerSites (outsideWrite .bind) supplied 2
#guard [SourceRow.bind, .input, .immediate, .waiting, .claim].all changedByContext
#guard !sourceAccepted .bind
#guard !sourceAccepted .input
#guard !sourceAccepted .immediate
#guard !sourceAccepted .waiting
#guard !sourceAccepted .claim
#guard changedByContext .immediateWrite
#guard changedByContext .waitingWrite
#guard !sourceAccepted .immediateWrite
#guard !sourceAccepted .waitingWrite

def valueWrite : Env := { takeAll with inputs := { hostWrites := fun _ _ => [.owned (u8 1)] } }

#guard sourceAccepted .immediateWrite valueWrite
#guard sourceAccepted .waitingWrite valueWrite

/-! ## Production outside a member's subtree [HOST-2, HOST-3]

Context [0] submits a waiting call on its own p. The root then launches
two independent members. Only the host steps between launch and comparison.
Neither member has run, and the waiting context has yet to resume. -/

def outsideProduction : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [("p", .owned (u8 0))] none (0, 1)),
    fun _ => .finish (.overlap [((2, 0), []), ((3, 0), [])] [] (0, 2)),
    fun _ => .finish (.join (0, 3)), fun _ => .finish (.ret []) ],
  [ fun a => .finish (.host "read" [] true (v a "status") [v a "p"] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

def outsideP := v ([0], 0) "p"

#guard (afterSteps outsideProduction valueWrite [[], [0], []]).any fun start =>
  start.originOf [0] == [0] && rowsStayLocalAt outsideProduction valueWrite start &&
  heldSame (start.store.get? outsideP) (some (.owned (u8 0))) &&
  (stepAt outsideProduction valueWrite start (.host [0])).any fun m =>
    heldSame (m.store.get? outsideP) (some (.owned (u8 1))) &&
    [[1], [2]].all fun y =>
      (m.strand? y).any fun st => st.member && st.steps == 0

-- The production alone refutes the protection required for comparing p
-- with member [1]'s isolated store, even though p is a binding.
example (start m : Machine Pt)
    (produced : stepAt outsideProduction valueWrite start (.host [0]) = some m)
    (origin : start.originOf [0] = [0])
    (changed : start.store.get? outsideP ≠ m.store.get? outsideP) :
    ¬ OutsidePreserves outsideProduction valueWrite start m [1] outsideP := by
  intro keep
  have outside : ¬ [1] <+: start.originOf [0] := by
    rw [origin]
    rintro ⟨_, h⟩
    cases h
  have agree := keep start m (StepSource.host [0]) (.refl _) produced (.refl _) outside
  exact changed (agree.2 outsideP (by decide))

/-- A reference already received may be copied and used in the same row. -/
def forwarded : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap [((1, 0), [("p", .ref (v a "C"))]), ((2, 0), [])] [] (0, 2)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "p") fun h =>
      .write (v a "r") h (writeThrough a (.owned (u8 1)) (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

#guard (afterSteps forwarded takeAll [[], []]).any fun m =>
  rowsStayLocalAt forwarded takeAll m && (stepBy forwarded takeAll m [0]).any fun n =>
    heldSame (n.store.get? outerC) (some (.owned (u8 1)))
#guard obligationsSoundB pathJudges (oneSite [unresolvedWrite, { accesses := [] }]) forwarded takeAll 1

/-! ## A share needs the handle it names -/

def useHandle (readHandle frozen : Bool) (a : ActId) : Row Pt :=
  let useIt := fun o => if frozen then
      Row.read ⟨.frozen o, []⟩ fun _ => .finish (.ret [])
    else .finish (.share o (v a "h") (2, 1))
  if readHandle then
    .read (v a "r") fun h =>
      match h with
      | .ref p _ => .read p (handleOf useIt)
      | _ => .outside "missing handle reference"
  else useIt ([], 0)

def lastHandle (readHandle frozen : Bool) : Script := ⟨[
  [ fun a => .finish (.create (if frozen then .frozen else .shared) Owned.handles (u8 7) (v a "p") (0, 1)),
    fun a => .finish (.overlap [((1, 0), [("r", .ref (v a "p"))]),
      ((2, 0), [("r", .ref (v a "p"))])] [] (0, 2)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "r") fun h =>
      match h with
      | .ref p _ => .finish (.scopeExit [] [(p, Owned.handles)] (1, 1))
      | _ => .outside "missing release reference",
    fun _ => .finish (.ret []) ],
  [ useHandle readHandle frozen,
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (2, 2)),
    fun _ => .finish (.ret []) ]
]⟩

def unlisted := oneSite [unresolvedWrite, { accesses := [] }]
def handleRow (readHandle frozen : Bool) : Bool :=
  let c := lastHandle readHandle frozen
  (afterSteps c takeAll [[], []]).any fun m =>
    (m.strand? [1]).any (soloLocations c takeAll.solo m)

#guard (unlisted.view [] 0).permits pathJudges
#guard !(pathJudges).runPermits [unresolvedWrite, { accesses := [rd ["p"]] }]
#guard (afterSteps (lastHandle false false) takeAll [[], []]).any fun m =>
  (stepBy (lastHandle false false) takeAll.solo m [1]).any fun n =>
    (n.obj? ([], 0)).any (·.handles == 2) && memberCoveredB unlisted n [1] ⟨[], 0, 1, true⟩
#guard (afterSteps (lastHandle false false) takeAll [[], [], [0], [0]]).any fun m =>
  (m.obj? ([], 0)).any (·.handles == 0) && handlesCountedAt m && coveredInB unlisted m
#guard failsAt (lastHandle false false) takeAll [[], [], [0], [0]] [1]
  "a share of an object every handle of which has ended"
#guard !obligationsSoundB pathJudges unlisted (lastHandle false false) takeAll 1
#guard !handleRow false false
#guard !handleRow false true
#guard handleRow true false && handleRow true true
#guard !obligationsSoundB pathJudges unlisted (lastHandle true false) takeAll 1

/-- The outer frozen object holds the only handle of the inner object.
Reading the inner value needs both the parameter's target and that
intermediate handle, even though both objects are immutable. -/
def throughFrozen (viaField : Bool) : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "inner") (0, 1)),
    fun a => .consume (v a "inner") fun h =>
      match h with
      | .owned x => .finish (.create .frozen Owned.handles x (v a "outer") (0, 2))
      | _ => .outside "missing inner object",
    fun a => .finish (.overlap [((1, 0), [("r", .ref (v a "outer"))]), ((2, 0), [])] [] (0, 3)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "r") fun h =>
      let finishRead := fun o => Row.read ⟨.frozen o, []⟩ fun _ => .finish (.ret [])
      match h with
      | .ref p _ => .read p (handleOf fun o =>
        if viaField then .read ⟨.frozen o, []⟩ (handleOf finishRead) else finishRead ([], 0))
      | _ => .outside "missing outer reference" ],
  [ fun _ => .finish (.ret []) ]
]⟩

def frozenReads := oneSite [{ accesses := [{ use := .read, place := none }] }, { accesses := [] }]

#guard obligationsSoundB pathJudges frozenReads (throughFrozen true) takeAll 2
#guard !obligationsSoundB pathJudges frozenReads (throughFrozen false) takeAll 2

/-! ## The last reader releases the object [EXEC-2, EXEC-4, SHARE-1] -/

/-- Each reader gets its own handle. With two readers, neither ends the
object's life running alone. With one reader, its solo run owes cleanup too. -/
def frozenMembers (both : Bool) : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 3) (v a "a") (0, 1)),
    fun a => if both then
        .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2)))
      else .finish (.goto (0, 2)),
    fun a => .consume (v a "a") fun h =>
      if both then .consume (v a "b") fun k =>
        .finish (.overlap [((1, 0), [("h", h)]), ((1, 0), [("h", k)])] [] (0, 3))
      else .finish (.overlap [((1, 0), [("h", h)]), ((1, 2), [])] [] (0, 3)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .read (v a "h") (handleOf fun o =>
      .read ⟨.frozen o, []⟩ fun _ => .finish (.goto (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 2)),
    fun a => .write (v a "done") (.owned (u8 1)) (.finish (.ret [])) ]
]⟩

def readsObject : Member Path' := { accesses := [{ use := .read, place := none }] }
def twoReaders := oneSite [readsObject, readsObject]
def objectValue : Place := ⟨.frozen firstObject, []⟩
def consumedObject : Access := { kind := .consume, place := objectValue }

-- [EXEC-2, EFF-2, PAR-1] Check both directions for every path and view.
-- A view may omit an external immutable read, and cannot authorize a
-- change to the value. Private storage still follows member ownership.
example {P Q : Type} (S : SitesOf Q) (m : Machine P) (y : StrandId) (k : MemberKey)
    (a : Access) (root : (∃ n, a.place.root = .constant n) ∨ (∃ o, a.place.root = .frozen o)) :
    accessCoveredB S m y k a = true ↔
      OwnRoot y a.place.root ∨
      (∀ z l, (z, l) ∈ m.members → l.origin = k.origin → l.site = k.site →
        ¬ OwnRoot z a.place.root) ∧ a.kind = .read := by
  unfold accessCoveredB
  rw [Bool.or_eq_true, Bool.and_eq_true]
  apply or_congr Iff.rfl
  apply and_congr
  · constructor
    · intro all z l mem ho hs own
      have check := List.all_eq_true.mp all (z, l) mem
      unfold OwnRoot at own
      simp [ho, hs, own] at check
    · intro outside
      apply List.all_eq_true.mpr
      rintro ⟨z, l⟩ mem
      by_cases ho : l.origin = k.origin
      · by_cases hs : l.site = k.site
        · have free := outside z l mem ho hs
          simpa [ho, hs, OwnRoot] using free
        · simp [hs]
      · simp [ho]
  · have read : (!a.writes) = true ↔ a.kind = .read := by simp [Access.writes]
    rcases root with ⟨n, h⟩ | ⟨o, h⟩ <;> rw [h] <;> exact read

-- Use the two actual launches, replacing the trace with one proposed
-- access by the first inner member. Both sites have number zero. A root
-- created by the outer member is external to its children [PAR-1].
def nestedCover (r : Root) (kind : AccessKind) : Bool :=
  (afterSteps nestedAdd takeAll [[], [], [0]]).any fun m =>
    let a : Access := { kind, place := ⟨r, [0, 1]⟩ }
    coveredInB addSites { m with trace := #[⟨[0, 0], .access a, [0, 0], false⟩] }

#guard nestedCover (.frozen ([0], 0)) .read
#guard !nestedCover (.frozen ([0], 0)) .consume
#guard !nestedCover (.state ([0], 0)) .read
#guard !nestedCover (.word ([0], 0)) .read
#guard !nestedCover (.frozen ([0, 1], 0)) .read
#guard !nestedCover (.frozen ([1], 0)) .read
#guard nestedCover (.frozen ([0, 0], 0)) .write

-- With exact read paths, either member may end the last handle.
def memberFrozenSites : Sites :=
  { oneSite (List.replicate 2 { accesses := [rd ["F"]] }) with
    place := fun _ _ _ q => if q == ["F"] then some objectValue else none }

def afterFrozenCleanup (x y : StrandId) :=
  afterSteps (frozenMembers true) takeAll [[], [], [], x, x, x, y, y, y, y, y]

#guard (memberFrozenSites.view [] 0).permits pathJudges
#guard obligationsSoundB pathJudges memberFrozenSites (frozenMembers true) takeAll 2
#guard [([0], [1]), ([1], [0])].all fun (x, y) =>
  (afterFrozenCleanup x y).any fun m =>
    !races m.trace && handlesCountedAt m &&
      (m.obj? firstObject).any (fun ob => !ob.live && ob.handles == 0) &&
      (stepBy (frozenMembers true) takeAll m y).isSome
#guard (afterFrozenCleanup [0] [1]).any (coveredInB memberFrozenSites)
#guard (afterFrozenCleanup [1] [0]).any (coveredInB memberFrozenSites)

-- Interleave the first member's private write between the second's end
-- of life and the release of the frozen value.
def beforeRelease := afterSteps (frozenMembers true) takeAll
  [[], [], [], [0], [1], [0], [0], [1], [1], [1], [0]]
def afterRelease := beforeRelease.bind fun m => stepBy (frozenMembers true) takeAll m [1]

#guard (twoReaders.view [] 0).permits pathJudges
#guard !(pathJudges).runPermits [readsObject, unresolvedWrite]
#guard obligationsSoundB pathJudges twoReaders (frozenMembers true) takeAll 2
#guard (afterSteps (frozenMembers true) takeAll [[], [], []]).any fun start =>
  rowsStayLocalAt (frozenMembers true) takeAll start && handlesCountedAt start &&
    [[0], [1]].all fun y =>
      (alone (frozenMembers true) takeAll.solo y 4 start).any fun m =>
        (m.strand? y).any (·.completed) && (m.obj? firstObject).any fun ob =>
          ob.live && ob.handles == 1 && handlesCountedAt m
#guard beforeRelease.any fun m =>
  coveredInB twoReaders m && handlesCountedAt m && (m.store.get? objectValue).isSome
#guard afterRelease.any fun m =>
  let t := m.trace
  let j := t.size - 1
  let death := t.toList.findIdx (·.kind == .endOfLife firstObject false)
  t[j]? == some ⟨[1], .access consumedObject, [1], false⟩ && (m.store.get? objectValue).isNone &&
    apartB m [0] [1] && !races t && nextAt (frozenMembers true) takeAll m [1] true &&
    [[0], [1]].all fun y =>
      let i := t.toList.findIdx fun e =>
        e.strand == y && e.kind == .access { kind := .read, place := objectValue }
      let k := t.toList.findIdx fun e => e.strand == y && e.kind == .handleEnd firstObject
      direct t i k && direct t k death && direct t death j && hb t i j &&
        (y != [0] || conflict t i j)
#guard exitOf (run (frozenMembers true) takeAll) == some 0

-- The read view itself never covers consumption. Both the actual prefix
-- and the solo prefix must account for the machine's release separately.
#guard afterRelease.any fun m =>
  !oldCover twoReaders m && !accessCoveredB twoReaders m [1] ⟨[], 0, 1, true⟩ consumedObject
#guard afterRelease.any (coveredInB twoReaders)
#guard obligationsSoundB pathJudges frozenReads (frozenMembers false) takeAll 2

-- The second reader owns its handle. Its only external program access is
-- the frozen read. The final consumption is the machine's cleanup.
#guard afterRelease.any fun m =>
  let external := m.trace.toList.zipIdx.filterMap fun (e, i) =>
    match e.kind with
    | .access a =>
      if e.origin == [1] && !ownRootB [1] a.place.root && !m.objectReleaseAt i then some a else none
    | _ => none
  external == [{ kind := .read, place := objectValue }]
#guard afterRelease.any (coveredInB frozenReads)

-- Here the reader borrows the starter's handle. Its binding still needs a
-- listed read, even when both values reached through it are frozen.
#guard (afterSteps (throughFrozen true) takeAll [[], [], [], [0]]).any fun m =>
  coveredInB frozenReads m && !coveredInB (oneSite [{ accesses := [] }, { accesses := [] }]) m

-- Keep writes and scope releases subject to cover.
#guard (afterSteps (lastHandle false true) takeAll [[], [], [0], [0]]).any fun m =>
  !coveredInB twoReaders m
def rejectsInPlaceOfRelease (y : StrandId) (a : Access) := beforeRelease.any fun m =>
  !coveredInB twoReaders (m.emit y [.access a])

#guard rejectsInPlaceOfRelease [0] consumedObject
#guard rejectsInPlaceOfRelease [1] { consumedObject with kind := .write }
#guard rejectsInPlaceOfRelease [1] { consumedObject with updateTarget := true }
#guard rejectsInPlaceOfRelease [1] { consumedObject with place := { objectValue with path := [0] } }
#guard rejectsInPlaceOfRelease [1] { consumedObject with place := v ([], 0) "a" }
#guard afterRelease.any fun m => !coveredInB twoReaders (m.emit [1] [.access consumedObject])
#guard (afterSteps (lastHandle false false) takeAll [[], [], [0], [0], [0], [0]]).any fun m =>
  coveredInB (oneSite [{ accesses := [wr ["p"]] }, { accesses := [] }]) m

-- The object can still be in the store after the last handle has ended.
-- A row reading it by identity alone would race with the queued release.
def bareRead := lastHandle false true
def bareSites : Sites :=
  { oneSite [{ accesses := [wr ["p"]] }, { accesses := [rd ["value"]] }] with
    place := fun _ _ _ q => if q == ["value"] then some objectValue else rootPlace q }

#guard (bareSites.view [] 0).permits pathJudges
#guard (afterSteps bareRead takeAll [[], [], [0], [0], [1], [0], [0]]).any fun m =>
  races m.trace && handlesCountedAt m
#guard (afterSteps bareRead takeAll [[], [], [0], [0], [1], [0], [0]]).any (coveredInB bareSites)
#guard (afterSteps bareRead takeAll [[], [], [0], [0]]).any fun m =>
  !rowsStayLocalAt bareRead takeAll m
#guard (afterSteps (throughFrozen false) takeAll [[], [], []]).any fun m =>
  !rowsStayLocalAt (throughFrozen false) takeAll m
#guard (afterSteps (throughFrozen true) takeAll [[], [], []]).any fun m =>
  rowsStayLocalAt (throughFrozen true) takeAll m

-- A guard may read a frozen handle from the state it is testing.
def testFrozen (viaState : Bool) (o : ObjId) : Test :=
  let readValue := fun t => Test.read ⟨.frozen t, []⟩ fun _ => .result true
  if viaState then
    Test.read ⟨.state o, []⟩ fun h =>
      match h with
      | .owned (.handle t) => readValue t
      | _ => .outside "missing state handle"
  else readValue firstObject

def frozenGuard (viaState : Bool) : Script := ⟨[[
  fun a => .finish (.create .frozen Owned.handles (u8 3) (v a "f") (0, 1)),
  fun a => .consume (v a "f") fun h =>
    match h with
    | .owned x => .finish (.create .shared Owned.handles x (v a "s") (0, 2))
    | _ => .outside "missing frozen handle",
  fun a => .read (v a "s") (handleOf fun o =>
    .finish (.atomicBegin o { test := fun _ => testFrozen viaState o } (0, 3))),
  fun _ => .finish (.atomicEnd (0, 4)),
  fun _ => .finish (.ret [statusOwned 0])
]]⟩

def guardSource (viaState : Bool) : Bool :=
  let c := frozenGuard viaState
  (afterSteps c {} [[], [], []]).any fun m =>
    (stepBy c {} m []).isSome && rowsStayLocalAt c {} m == viaState

#guard guardSource true
#guard guardSource false

/-! ## A frozen object at the return from an inner site (#1131) -/

namespace JoinHandle

def other := v ([], 0) "b"

/-- The starter keeps a reference to b without reading it. Its only child
ends the handle it received by value. The outer sibling ends b. -/
def script : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 3) (v a "h") (0, 1)),
    fun a => .read (v a "h") (handleOf fun o => .finish (.share o other (0, 2))),
    fun a => .consume (v a "h") fun h =>
      .finish (.overlap [((1, 0), [("h", h), ("r", .ref other)]),
                         ((2, 0), [("r", .ref other)])] [] (0, 3)),
    fun _ => .finish (.ret []) ],
  [ fun a => .consume (v a "h") fun h =>
      .finish (.overlap [((3, 0), [("h", h)])] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .finish (.scopeExit [] [(p, Owned.handles)] (2, 1))
      | _ => .outside "missing reference to b",
    fun _ => .finish (.ret []) ],
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (3, 1)),
    fun _ => .finish (.ret []) ]
]⟩

def sites : Sites :=
  { view := fun o _ => if o.isEmpty then .run [{ accesses := [] }, { accesses := [wr ["b"]] }]
                       else .loop { accesses := [] }
    place := fun _ _ _ p => if p == ["b"] then some other else none }

def outer : List StrandId := [[], [], []]
def inner := outer ++ [[0]]
def beforeJoin (ends : Bool) :=
  inner ++ (if ends then [[1], [1]] else []) ++ List.replicate (if ends then 5 else 3) [0, 0]

#guard (sites.view [] 0).permits pathJudges && (sites.view [0] 0).permits pathJudges
#guard obligationsSoundB pathJudges sites script takeAll outer.length
#guard [true, false].all fun ends =>
  let path := beforeJoin ends ++ [[0]]
  (List.range (path.length + 1)).all fun i =>
    (afterSteps script takeAll (path.take i)).any fun m =>
      sitesAtChoice takeAll pathJudges sites script m && coveredInB sites m &&
        rowsStayLocalAt script takeAll m && handlesCountedAt m

-- The child alone returns without releasing the object. In the actual
-- execution with both ends, the child's cleanup consumes the frozen root.
#guard (afterSteps script takeAll inner).any fun start =>
  (alone script takeAll.solo [0, 0] 3 start).getLast?.any fun child =>
    (child.strand? [0, 0]).any (·.completed) && child.liveRoot firstObject objectValue.root &&
    (afterSteps script takeAll (beforeJoin true)).any fun m =>
      (waitingAtJoin m [[0, 0]]).isNone && (m.store.get? other).isNone &&
      (m.store.get? objectValue).isNone && m.trace.toList.zipIdx.any fun (e, i) =>
        e.origin == [0, 0] && e.kind == .access consumedObject && m.objectReleaseAt i

def inOrder : Option (Machine Pt) := do
  let start ← afterSteps script takeAll outer
  (alone script takeAll.solo [0] 4 start).getLast?

def resumed (m : Machine Pt) : Bool :=
  (m.strand? [0]).any fun t =>
    !t.completed && t.pending.isEmpty && (t.mode matches .run) &&
      t.frames.map (fun f => (f.point, f.act)) == [((1, 1), ([0], 0))] &&
      !m.store.acts.contains ([0, 0], 0)

#guard inOrder.any fun u =>
  resumed u && u.liveRoot firstObject objectValue.root &&
    heldSame (u.store.root? (.binding ([0], 0) "r")) (some (.ref other)) &&
    heldSame (u.store.get? other) (some (.owned (.handle firstObject))) &&
    heldSame (u.store.get? objectValue) (some (.owned (u8 3)))

-- The isolated frame can select the object even if its next row is a return.
example (u : Machine Pt) (s : Strand Pt) (f : Frame Pt) (frame : f ∈ s.frames)
    (refers : u.store.root? (.binding f.act "r") = some (.ref other))
    (has : u.store.get? other = some (.owned (.handle firstObject))) :
    MemberStorage u s objectValue := by
  refine ⟨f, frame, .selected (p := other) trivial ?_ has ?_ (.inl ⟨([], 0), "b", rfl⟩)⟩
  · intro _ _ _
    exact .inr (.inr ⟨u.store, by simp, "r", .ref other, refers, other, by decide, by decide⟩)
  · simp [Held.handleList, Owned.handles]

def agrees (ends : Bool) : Option Bool := do
  let m ← afterSteps script takeAll (beforeJoin ends)
  let next ← stepBy script takeAll m [0]
  let u ← inOrder
  if resumed next && resumed u then
    some (heldSame (next.store.get? objectValue) (u.store.get? objectValue))
  else none

#guard agrees false == some true
-- When the sibling has ended b, only the actual child ends the last
-- handle [EXEC-2]. Both paths resume, with different frozen lookups.
#guard agrees true == some false

end JoinHandle

/-! ## A word access between the end of life and the queued release -/

def wordPlace : Place := ⟨.word firstObject, []⟩

def wordAction (claims : Bool) : Row Pt :=
  if claims then .claim wordPlace (claimWith 1) fun _ => .finish (.ret [])
  else .read wordPlace fun _ => .finish (.ret [])

def wordMembers (second : Row Pt) : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "h") (0, 1)),
    fun a => .consume (v a "h") fun h =>
      .finish (.overlap [((1, 0), [("h", h)]), ((2, 0), [])] [] (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => second, fun _ => .finish (.ret []) ],
  [ fun _ => wordAction false ]
]⟩

def wordJudges : Judges Path' :=
  { pathJudges with
    nodes := [.callable 0, .type 1], oneWord := fun t => t == 1
    next := fun n => if n == .callable 0 then [.type 1] else [] }

def wordView (claims declared : Bool) : SiteView Path' :=
  .run [{ accesses := [] },
        { accesses := [if claims then wr ["W"] else rd ["W"]],
          calls := if declared then [.callable 0] else [] }]

def wordSites (claims declared : Bool) (inner : Bool := false) : Sites :=
  { view := fun o n =>
      if o.isEmpty && n == 0 then wordView claims declared
      else if o == [1] && n == 0 then wordView claims inner
      else .run [],
    place := fun _ _ _ p => if p == ["W"] then some wordPlace else none }

def wordDeath : List StrandId := [[], [], [0], [0], [0]]
def wordRace := wordDeath ++ [[1], [0]]

-- The former site checks see a fitting launch and no waiting step.
-- Even the count and the access cover hold throughout this schedule.
def wordWitness (claims : Bool) : Bool :=
  let c := wordMembers (wordAction claims)
  let s := wordSites claims false
  (s.view [] 0).permits wordJudges &&
    ((List.range (wordRace.length + 1)).all fun i =>
      (afterSteps c takeAll (wordRace.take i)).any fun m =>
        siteChecks (fun o n sv count => sv.fitsLaunch (takeAll.overlap o n) count) wordJudges s c m &&
          handlesCountedAt m && coveredInB s m) &&
    ((afterSteps c takeAll wordDeath).any fun m =>
      (m.obj? firstObject).any (fun ob => !ob.live && ob.handles == 0) &&
        (m.store.get? wordPlace).isSome && sitesFaithfulAt wordJudges s c m) &&
    (afterSteps c takeAll wordRace).any fun m =>
      let t := m.trace
      let a : Access := { kind := if claims then .write else .read, place := wordPlace, claim := claims }
      let i := t.toList.findIdx fun e => e.strand == [1] && e.kind == .access a
      let j := t.size - 1
      apartB m [0] [1] && m.objectReleaseAt j && (m.store.get? wordPlace).isNone &&
        conflict t i j && !hb t i j && races t && !oldCover s m

#guard wordWitness false
#guard wordWitness true

-- An accurate boundary records the access, so PAR-1 denies overlap.
-- Leaving it out must fail site correspondence independently of locality.
def checkWordSite (claims declared : Bool) : Bool :=
  let c := wordMembers (wordAction claims)
  let s := wordSites claims declared
  (s.view [] 0).permits wordJudges == !declared &&
    (afterSteps c takeAll wordRace).any fun m => sitesFaithfulAt wordJudges s c m == declared

#guard checkWordSite false false
#guard checkWordSite true false
#guard checkWordSite false true
#guard checkWordSite true true

-- The read is by [1,1]. Both the inner and the enclosing member need
-- the boundary, even though the parent is waiting at the join.
def nestedWordSite (outer inner : Bool) : Bool :=
  let c := wordMembers (.finish (.overlap [((2, 1), []), ((3, 0), [])] [] (2, 1)))
  (afterSteps c takeAll [[], [], [1], [1, 1]]).any fun m =>
    sitesFaithfulAt wordJudges (wordSites false outer inner) c m == (outer && inner)

#guard nestedWordSite false true
#guard nestedWordSite true false
#guard nestedWordSite true true

-- Neither initialization nor the final consumption is a read or claim.
def wordCleanup := wordMembers (.finish (.ret []))
#guard (afterSteps wordCleanup takeAll wordRace).any fun m =>
  let s := oneSite two
  m.objectReleaseAt (m.trace.size - 1) && !races m.trace && coveredInB s m &&
    sitesFaithfulAt wordJudges s wordCleanup m

-- A started context has no member view. Naming a word by object id
-- alone is insufficient even while the starter holds the handle.
def wordContext (claims : Bool) : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "h") (0, 1)),
    fun _ => .finish (.start (1, 0) [] none (0, 2)),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (0, 3)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun _ => wordAction claims ]
]⟩

#guard [false, true].all fun b =>
  (afterSteps (wordContext b) {} [[], [], [], [], [], [0], []]).any fun m =>
    m.members.isEmpty && handlesCountedAt m && races m.trace

def missingWordSource (claims : Bool) : Bool :=
  let c := wordMembers (wordAction claims)
  (afterSteps c takeAll wordDeath).any fun m => !rowsStayLocalAt c takeAll m

def missingContextSource (claims : Bool) : Bool :=
  let c := wordContext claims
  (afterSteps c {} [[], []]).any fun m => !rowsStayLocalAt c {} m

#guard missingWordSource false
#guard missingWordSource true
#guard missingContextSource false
#guard missingContextSource true
#guard localPremisesHold twoClaims {} 12

def wordGuard (viaHandle : Bool) : Script := ⟨[[
  fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
  fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
  fun a => .read (v a "s") (handleOf fun o =>
    let beginAt : ObjId → Row Pt := fun w => .finish (.atomicBegin o { words := [⟨.word w, []⟩] } (0, 3))
    if viaHandle then .read (v a "w") (handleOf beginAt) else beginAt firstObject),
  fun _ => .finish (.atomicEnd (0, 4)),
  fun _ => .finish (.ret [statusOwned 0])
]]⟩

def checkWordGuard (viaHandle : Bool) : Bool :=
  let c := wordGuard viaHandle
  (afterSteps c {} [[], []]).any fun m =>
    (stepBy c {} m []).isSome && rowsStayLocalAt c {} m == viaHandle

#guard checkWordGuard false
#guard checkWordGuard true

/-! ## A call with a private cell and a verdict result -/

-- Callable 2 takes no arguments and returns type 3, a verdict.
def verdictJudges : Judges Path' :=
  { wordJudges with
    nodes := wordJudges.nodes ++ [.callable 2, .type 3]
    next := fun n => if n == .callable 2 then [.type 3] else wordJudges.next n }

def verdictSites := oneSite [{ accesses := [], calls := [.callable 2] }, { accesses := [] }]

def privateVerdict (escape : Bool) : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [])] [] (0, 1)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .finish (.call (3, 0) [] [v a "answer"] (1, 1)),
    fun a => .read (v a "answer") fun h =>
      if heldSame (some h) (some (.owned (u8 1))) then .finish (.ret [])
      else .outside "wrong verdict" ],
  [ fun _ => .finish (.ret []) ],
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "cell") (3, 1)),
    fun a => .read (v a "cell") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ =>
        .read ⟨.word o, []⟩ fun h => .write (v a "verdict") h (.finish (.goto (3, 2)))),
    fun a => if escape then .read (v a "cell") (handleOf fun o =>
        .finish (.share o outerC (3, 3)))
      else .finish (.scopeExit [] [(v a "cell", Owned.handles)] (3, 3)),
    fun a => .read (v a "verdict") fun h =>
      match h with
      | .owned x => .finish (.ret [x])
      | _ => .outside "missing verdict" ]
]⟩

#guard (verdictSites.view [] 0).permits verdictJudges
#guard [takeAll, ({} : Env)].all fun env =>
  let r := run (privateVerdict false) env
  let m := machineOf r
  exitOf r == some 0 && !races m.trace && handlesCountedAt m &&
    (m.obj? ([0], 0)).any fun ob => !ob.live && ob.claims == 1 && ob.handles == 0
#guard premisesHold verdictJudges verdictSites (privateVerdict false) {}
#guard premisesHold verdictJudges verdictSites (privateVerdict false) takeAll
#guard obligationsSoundB verdictJudges verdictSites (privateVerdict false) takeAll 1

-- The id still has the member's prefix when a second handle escapes.
-- Test site correspondence separately from the row's binding locality.
#guard (afterSteps (privateVerdict true) takeAll [[], [0], [0], [0], [0]]).any fun m =>
  heldSame (m.store.get? outerC) (some (.owned (.handle ([0], 0)))) && handlesCountedAt m &&
    !sitesFaithfulAt verdictJudges verdictSites (privateVerdict true) m

/-! ## A private word reached through another object's state -/

-- Context [0] receives nothing. Member [1] keeps W and puts its second
-- handle in S. In the nested case a further object T holds S's handle.
def memberWord : ObjId := ([1], 0)
def memberState : ObjId := ([1], 1)

def encloseHandle (p dest : Place) (next : Pt) : Row Pt :=
  .consume p fun h =>
    match h with
    | .owned x => .finish (.create .shared Owned.handles x dest next)
    | _ => .outside "missing handle"

def indirectWord (nested : Bool) : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)),
    fun _ => .finish (.overlap [((2, 0), []), ((3, 0), [])] [] (0, 2)),
    fun _ => .finish (.join (0, 3)), fun _ => .finish (.ret []) ],
  [ fun a => if nested then .finish (.share ([1], 2) (v a "foreign") (1, 2))
      else .finish (.atomicBegin memberState {} (1, 1)),
    fun _ => .read ⟨.state memberState, []⟩ (handleOf fun w =>
      .claim ⟨.word w, []⟩ (claimWith 1) fun _ => .finish (.atomicEnd (1, 2))),
    fun _ => .finish (.ret []) ],
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (2, 1)),
    fun a => .read (v a "w") (handleOf fun w => .finish (.share w (v a "copy") (2, 2))),
    fun a => encloseHandle (v a "copy") (v a "s") (2, if nested then 3 else 4),
    fun a => encloseHandle (v a "s") (v a "t") (2, 4),
    fun a => .read (v a "w") (handleOf fun w => .read ⟨.word w, []⟩ fun verdict =>
      if heldSame (some verdict) (some (.owned (u8 0))) then
        .finish (.scopeExit [] [(v a (if nested then "t" else "s"), Owned.handles),
          (v a "w", Owned.handles)] (2, 5))
      else .outside "outside claim"),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

def beforeIndirect (nested : Bool) : List StrandId :=
  [[], [], [1], [1], [1]] ++ (if nested then [[1]] else [])

def indirectClaim : Bool :=
  let c := indirectWord false
  let sched := beforeIndirect false
  let stop := sched ++ [[0], [0], [0]]
  ((List.range (stop.length + 1)).all fun i =>
    (afterSteps c takeAll (stop.take i)).any fun m =>
      handlesCountedAt m && coveredInB verdictSites m) &&
  ((afterSteps c takeAll sched).any fun m =>
    (stepBy c takeAll.solo m [1]).isSome &&
    heldSame (m.store.root? (.state memberState)) (some (.owned (.handle memberWord)))) &&
  ((afterSteps c takeAll (sched ++ [[0], [0]])).any fun m =>
    (m.strand? [0]).any fun st => st.holding == [memberState] && rowLocalB c takeAll m st) &&
  (afterSteps c takeAll stop).any fun m =>
    heldSame (m.store.root? (.word memberWord)) (some (.owned (u8 1))) &&
      failsAt c takeAll stop [1] "outside claim"

#guard indirectClaim
#guard obligationsSoundB verdictJudges verdictSites (indirectWord false) takeAll 1
#guard obligationsSoundB verdictJudges verdictSites (indirectWord true) takeAll 1

-- Test the source before the outside control and confinement after it
-- independently. A begun statement counts even before taking the state.
def indirectSource (nested : Bool) : Bool :=
  let c := indirectWord nested
  (afterSteps c takeAll (beforeIndirect nested)).any fun m =>
    (stepBy c takeAll m [0]).isSome && (m.strand? [0]).any fun st => !rowLocalB c takeAll m st

def indirectPrivacy (nested : Bool) (outsideSteps : Nat) (kept : Bool) : Bool :=
  let c := indirectWord nested
  (afterSteps c takeAll (beforeIndirect nested ++ List.replicate outsideSteps [0])).any fun m =>
    handlesCountedAt m && m.privateWord [1] (.word memberWord) == kept &&
      sitesFaithfulAt verdictJudges verdictSites c m == kept

#guard indirectSource false
#guard indirectSource true
#guard indirectPrivacy false 0 true
#guard indirectPrivacy false 1 false
#guard indirectPrivacy false 2 false
#guard indirectPrivacy true 0 true
#guard indirectPrivacy true 1 false

-- An unrelated handle read cannot supply an atomic target. A real
-- handle of the wrong kind cannot supply a shared state either.
def beginFrom (kind : ObjKind) (right : Bool) : Script := ⟨[[
  fun a => .finish (.create kind Owned.handles (u8 0) (v a "target") (0, 1)),
  fun a => .finish (.create .shared Owned.handles (u8 1) (v a "other") (0, 2)),
  fun a => .read (v a (if right then "target" else "other")) fun _ =>
    .finish (.atomicBegin firstObject {} (0, 3)),
  fun _ => .finish (.atomicEnd (0, 4)), fun _ => .finish (.ret [])
]]⟩

def beginSource (kind : ObjKind) (right : Bool) : Bool :=
  let c := beginFrom kind right
  (afterSteps c {} [[], []]).any fun m =>
    (stepBy c {} m []).isSome && rowsStayLocalAt c {} m == (right && kind == .shared)

#guard beginSource .shared true
#guard beginSource .shared false
#guard beginSource .word true

/-! ## A guard reads after its header, including on a retry -/

-- The machine can use a claim on X to transfer the only handle of W.
-- The second context restores X, optionally claims W to force a retry,
-- and ends W's life. The guard still has W's identity in its header.
def guardTransfer (retry : Bool) : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .finish (.create .word Owned.handles (u8 0) (v a "x") (0, 2)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 3)),
    fun a => .read (v a "x") (handleOf fun x => .finish (.share x (v a "x2") (0, 4))),
    fun a => .consume (v a "x2") fun h => .finish (.start (1, 0) [("x", h)] none (0, 5)),
    fun a => .read (v a "w") (handleOf fun w => .consume (v a "w") fun h =>
      .read (v a "x") (handleOf fun x => .claim ⟨.word x, []⟩ (fun _ => some h) fun _ =>
        .read (v a "s") (handleOf fun s => .finish (.atomicBegin s
          { words := [⟨.word w, []⟩], test := fun _ => .result false } (0, 6))))),
    fun _ => .finish (.atomicEnd (0, 7)), fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "x") (handleOf fun x =>
      .claim ⟨.word x, []⟩ (fun _ => some (.owned (u8 0))) fun h =>
        .write (v a "w") h (.finish (.goto (1, 1)))),
    fun a =>
      let release : Row Pt := .finish (.scopeExit [] [(v a "w", Owned.handles)] (1, 2))
      if retry then .read (v a "w") (handleOf fun w =>
        .claim ⟨.word w, []⟩ (claimWith 1) fun _ => release)
      else release,
    fun _ => .finish (.ret []) ]
]⟩

def atGuardRead (retry : Bool) : List StrandId :=
  List.replicate 6 [] ++ (if retry then [[], [0], [0], []] else [[0], [0]]) ++ [[0], [0]]

def lateGuardRace (retry : Bool) : Bool :=
  let c := guardTransfer retry
  let sched := atGuardRead retry
  let allSteps := sched ++ [[], [0]]
  ((List.range (allSteps.length + 1)).all fun i =>
    (afterSteps c {} (allSteps.take i)).any handlesCountedAt) &&
  ((afterSteps c {} sched).any fun m =>
    (m.obj? firstObject).any (fun ob => !ob.live && ob.handles == 0) &&
      (m.store.get? wordPlace).isSome) &&
  (afterSteps c {} allSteps).any fun m =>
    let t := m.trace
    let i := t.size - 2
    let j := t.size - 1
    wordReads m == (if retry then 2 else 1) && m.objectReleaseAt j &&
      (t[i]?).any (fun e => e.strand == [] &&
        e.kind == .access { kind := .read, place := wordPlace }) &&
      conflict t i j && !hb t i j && races t

#guard lateGuardRace false
#guard lateGuardRace true

-- Separate the publication, loss of the source while W is live, and
-- each actual read after the last handle has ended.
def refusesGuardStep (retry : Bool) (sched : List StrandId) : Bool :=
  let c := guardTransfer retry
  (afterSteps c {} sched).any fun m =>
    (stepBy c {} m []).isSome && !rowsStayLocalAt c {} m

#guard refusesGuardStep false (List.replicate 5 [])
#guard refusesGuardStep false (List.replicate 6 [])
#guard refusesGuardStep false (atGuardRead false)
#guard refusesGuardStep true (atGuardRead true)

-- In the legal retry both contexts keep their own handle. A remaining
-- binding cannot justify a read of a dead or zero-count object.
def guardReadAt (sched : List StrandId) (live : Bool) (count : Nat) : Bool :=
  let c := guardOnWord true
  (afterSteps c {} sched).any fun m => (m.obj? firstObject).any fun ob =>
    let n := m.setObj firstObject { ob with live, handles := count }
    (stepBy c {} n []).any (fun next => wordReads next == wordReads n + 1) &&
      rowsStayLocalAt c {} n == (live && count != 0)

#guard guardReadAt (List.replicate 5 [] ++ [[0]]) true 2
#guard guardReadAt (List.replicate 5 [] ++ [[0]]) false 2
#guard guardReadAt (List.replicate 6 [] ++ [[0], []]) true 2
#guard guardReadAt (List.replicate 6 [] ++ [[0], []]) true 0

-- The caller retains W. Only the parameter gives the callee a path to it.
def guardParameter : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
    fun a => .consume (v a "s") fun h =>
      .finish (.call (1, 0) [("s", h), ("r", .ref (v a "w"))] [] (0, 3)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "s") (handleOf fun s => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .read p (handleOf fun w =>
          .finish (.atomicBegin s { words := [⟨.word w, []⟩] } (1, 1)))
      | _ => .outside "missing word parameter"),
    fun _ => .finish (.atomicEnd (1, 2)),
    fun a => .finish (.scopeExit [] [(v a "s", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ]
]⟩

def guardParameterAt (keep : Bool) : Bool :=
  (afterSteps guardParameter {} [[], [], []]).any fun m =>
    rowsStayLocalAt guardParameter {} m && (stepBy guardParameter {} m []).any fun n =>
      let s := if keep then n.store else n.store.setRoot (.binding ([], 1) "r") none
      let beforeRead := { n with store := s }
      handlesCountedAt beforeRead && (stepBy guardParameter {} beforeRead []).isSome &&
        rowsStayLocalAt guardParameter {} beforeRead == keep

#guard guardParameterAt true
#guard guardParameterAt false

-- A word cannot carry another object's handle at creation either.
def wordPayload : Script := ⟨[[
  fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
  fun a => .consume (v a "w") (handleOf fun w =>
    .finish (.create .word Owned.handles (.handle w) (v a "x") (0, 2))),
  fun _ => .finish (.ret [])
]]⟩

#guard (afterSteps wordPayload {} [[]]).any fun m =>
  (stepBy wordPayload {} m []).any handlesCountedAt && !rowsStayLocalAt wordPayload {} m

/-! ## A private mark copy has no program name -/

-- Checking an ordinary operand preserves an in-place update's take
-- and the old value it records for realization [OP-12].
def checkedUpdate : Bool :=
  let row : Row Pt := .consume outerC (fun _ => .finish (.ret [])) true
  let s : Store := { roots := [(outerC.root, .owned (u8 7))], acts := [([], 0)] }
  match execRow {} row.checkCopyNames s [] with
  | .ok _ [.access a old] _ =>
    a == { kind := .consume, place := outerC, updateTarget := true } &&
      heldSame old (some (.owned (u8 7)))
  | _ => false

#guard checkedUpdate

inductive MarkBody where
  | parameter | direct | redirect | untouched

def markSite (body : MarkBody) (a : ActId) : Row Pt :=
  let args := match body with
    | .parameter => [("%copy0", Held.owned (u8 0))]
    | _ => [("r", Held.ref (v a "C"))]
  .finish (.overlap [((3, 0), args), ((2, 0), [])]
    [{ cell := v a "C", family := .mark (u8 1) }] (1, 1))

def markCode (body : MarkBody) : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), [("C", .owned (u8 0))]), ((2, 0), [])] [] (0, 1)),
    fun _ => .finish (.ret []) ],
  [ markSite body, fun a => .read (v a "C") fun h =>
      let expected := match body with
        | .redirect => 1
        | _ => 0
      if heldSame (some h) (some (.owned (u8 expected))) then .finish (.ret [])
      else .outside "unexpected mark" ],
  [ fun _ => .finish (.ret []) ],
  [ fun a => match body with
    | .direct => .write (copyPlace a 0) (.owned (u8 1)) (.finish (.goto (3, 1)))
    | .redirect => writeThrough a (.owned (u8 1)) (3, 1)
    | _ => .finish (.ret []),
    fun _ => .finish (.ret []) ]
]⟩

def marks : Sites :=
  { view := fun o _ =>
      if o == [0] then .run [{ accesses := [{ use := .markWrite 0 "one" true, place := some ["C"] }] },
        { accesses := [] }]
      else .run two,
    place := fun o _ _ q => if o == [0] && q == ["C"] then some (v ([0], 0) "C") else none }

def markedAfter (body : MarkBody) (child : List StrandId) : Bool :=
  let c := markCode body
  let sched := [[], [0]] ++ child ++ [[0, 1], [0]]
  (afterSteps c takeAll sched).any fun m =>
    heldSame (m.store.get? (v ([0], 0) "C")) (some (.owned (u8 1))) && coveredInB marks m &&
    failsAt c takeAll sched [0] "unexpected mark"

def markSolo (body : MarkBody) : Bool :=
  let c := markCode body
  (afterSteps c takeAll [[]]).any fun m =>
    (alone c takeAll.solo [0] 6 m).any fun n =>
      (n.strand? [0]).any (·.completed) &&
      heldSame (n.store.get? (v ([0], 0) "C")) (some (.owned (u8 0)))

#guard (marks.view [] 0).permits pathJudges && (marks.view [0] 0).permits pathJudges
#guard markSolo .parameter && markedAfter .parameter [[0, 0]]
#guard markSolo .direct && markedAfter .direct [[0, 0], [0, 0]]
#guard (afterSteps (markCode .parameter) takeAll [[], [0]]).any fun m =>
  heldSame (m.store.get? (copyPlace ([0, 0], 0) 0)) (some (.owned (u8 0)))
#guard twoStarts (markCode .direct) [[], [0]] [0, 0] (.mark (u8 1)) (some (.owned (u8 0)))
#guard !obligationsSoundB pathJudges marks (markCode .parameter) takeAll 1
#guard !obligationsSoundB pathJudges marks (markCode .direct) takeAll 1
#guard obligationsSoundB pathJudges marks (markCode .redirect) takeAll 1
#guard obligationsSoundB pathJudges marks (markCode .untouched) takeAll 1

/-- These writes have the same concrete target. Distinguish them at
the original operand, before either the outer or inner redirection. -/
def childWrite (body : MarkBody) (valid : Bool) : Bool :=
  let c := markCode body
  (afterSteps c takeAll [[], [0]]).any fun m =>
    (m.strand? [0, 0]).any fun st =>
      (stepBy c takeAll m st.id).any fun n =>
        (stepEvents m n).any (fun e => e.kind == .access
          { kind := .write, place := copyPlace ([0, 0], 0) 0 }) &&
        soloLocations c takeAll.solo m st == valid

#guard childWrite .direct false
#guard childWrite .redirect true

namespace Replay

/-! ## The last handle on the starter's stack

The starter makes a frozen box holding the only handle of another
frozen object. Each child gets a handle of the box. The second child
adds one to C after releasing its handle. -/

def inner : ObjId := ([0], 0)
def boxId : ObjId := ([0], 1)
def target := v ([0], 0) "C"
def root : Place := ⟨.frozen inner, []⟩

/-- Addition saturated at two, represented by a handle at two.
An abstract family for the quantifier in `CellsLawfulIn`. -/
def plus : Owned → Owned → Owned
  | .int _ _ 0, b => b
  | a, .int _ _ 0 => a
  | _, _ => .handle inner

def cell : Cell := { cell := target, family := .op (u8 0) plus }

theorem lawful : cell.family.Lawful (fun a => a = u8 0 ∨ a = u8 1 ∨ a = .handle inner) := by
  refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_⟩
  · rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> decide
  · rintro a b c (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) <;> rfl
  · rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> rfl
  · intro a _
    rfl

def dropHandle (next : Pt) (a : ActId) : Row Pt :=
  .finish (.scopeExit [] [(v a "h", Owned.handles)] next)

def script (initial : Int) : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), [("C", .owned (u8 initial))])] [] (0, 1)),
    fun _ => .finish (.ret []) ],
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "i") (1, 1)),
    fun a => .consume (v a "i") fun h =>
      match h with
      | .owned x => .finish (.create .frozen Owned.handles x (v a "a") (1, 2))
      | _ => .outside "missing inner handle",
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (1, 3))),
    fun a => .consume (v a "a") fun h => .consume (v a "b") fun k =>
      .finish (.overlap [((2, 0), [("h", h)]), ((3, 0), [("h", k), ("c", .ref target)])]
        [cell] (1, 4)),
    fun a => .consume (v a "C") fun _ => .finish (.ret []) ],
  [ dropHandle (2, 1), fun _ => .finish (.ret []) ],
  [ dropHandle (3, 1), fun a => .read (v a "c") fun h =>
      match h with
      | .ref p => .read p (writeCombined plus p (u8 1) (.ret []))
      | _ => .outside "missing target" ]
]⟩

def judge := pathJudges (identities := ["plus"])
def sites : Sites :=
  { view := fun o n =>
      if o == [] && n == 0 then .loop { accesses := [] }
      else if o == [0] && n == 0 then .run [{ accesses := [] },
        { accesses := [{ use := .cellRead 0 true, place := some ["C"] },
                       { use := .opWrite 0 "plus" true true, place := some ["C"] }] }]
      else .run [],
    place := fun _ _ _ q => if q == ["C"] then some target else none }

def before : List StrandId := [[], [0], [0], [0]]
def launch := before ++ [[0]]
def lastChild : StrandId := [0, 1]
def ready := launch ++ List.replicate 3 [0, 0] ++ List.replicate 7 lastChild

def storedLive (m : Machine Pt) : Bool :=
  m.store.roots.all fun (_, h) => h.handleList.all fun o => (m.obj? o).any (·.live)

#guard [0, 1].all fun i =>
  let c := script i
  (sites.view [] 0).permits judge && (sites.view [0] 0).permits judge &&
    targetAt c sites before [0] target [.read, .write] &&
    obligationsSoundB judge sites c takeAll before.length &&
    (machinesOf c takeAll ready.length).all fun m =>
      sitesFaithfulAt judge sites c m && rowsStayLocalAt c takeAll m && coveredInB sites m &&
        cellsHoldAt c m && handlesCountedAt m && storedLive m

/-- Compare the actual copy start with every legal reinstallation,
including a reinstallation of the identity. -/
def copies (c : Script) (y : StrandId) : Bool :=
  (afterSteps c takeAll launch).any fun m =>
    let p := copyPlace (y, 0) 0
    let base := alone c takeAll.solo y 3 m
    [u8 0, u8 1, Owned.handle inner].all fun w =>
      let start := { m with store := m.store.setRoot p.root (some (.owned w)) }
      let path := alone c takeAll.solo y 3 start
      twoStarts c launch y cell.family (some (.owned w)) &&
        Probe.Determinism.listSame (fun (a b : Machine Pt) =>
          strandOptSame (a.strand? y) (b.strand? y) && a.trace == b.trace &&
            NestedField.sameOrigins a b && a.objects == b.objects && a.store.acts == b.store.acts &&
            sameStoreTest (a.store.setRoot p.root none) (b.store.setRoot p.root none) &&
            (b.strand? y).any (soloLocations c takeAll.solo b)) base path

#guard [0, 1].all fun i =>
  let c := script i
  copies c [0, 0] && copies c lastChild && NestedField.copyAccesses c launch cell &&
    (afterSteps c takeAll ready).any fun m =>
      (waitingAtJoin m [[0, 0], lastChild]).isNone && storedLive m &&
        (m.store.get? root).isNone && heldSame (m.store.get? target) (some (.owned (u8 i)))

/-- The two machines at the second child's turn, its isolated return
from that copy start, and the unique return to the starter's frame. -/
structure Segment where
  q : Machine Pt
  varied : Machine Pt
  child : Machine Pt
  out : Machine Pt

def segment (i : Int) : Option Segment := do
  let c := script i
  let start ← afterSteps c takeAll launch
  let solo := takeAll.solo
  let n ← afterSteps c takeAll before
  let after ← stepBy c solo n [0]
  let q ← (alone c solo [0] 3 after).getLast?
  let p := copyPlace (lastChild, 0) 0
  let varied := { start with store := start.store.setRoot p.root (q.store.get? target) }
  let child ← (alone c solo lastChild 3 varied).getLast?
  let out ← (alone c solo [0] 7 q).getLast?
  return ⟨q, varied, child, out⟩

#guard [0, 1].all fun i =>
  (segment i).any fun s =>
    let p := copyPlace (lastChild, 0) 0
    let entry := s.q.strand? [0]
    let exit := s.out.strand? [0]
    (entry.any fun st => st.origin == lastChild && st.frames.map (·.point) == [(3, 0), (1, 4)]) &&
      (exit.any fun st => st.pending.isEmpty && st.frames.map (·.point) == [(1, 4)]) &&
      (s.child.strand? lastChild).any (·.completed) &&
      (s.child.obj? boxId).any (fun o => o.live && o.handles == 1) &&
      (stepEvents s.varied s.child).all (fun e => match e.kind with
        | .access a => !a.place.overlaps root
        | _ => true) &&
      heldSame (s.q.store.get? root) (some (.owned (u8 7))) &&
      (s.out.store.get? root).isNone && (s.out.obj? inner).any (fun o => !o.live) &&
      heldSame (s.out.store.get? target) (some (.owned (plus (u8 i) (u8 1)))) &&
      heldSame (s.child.store.get? p) (s.out.store.get? target) &&
      handlesCountedAt s.out && NestedField.sameOrigins s.child s.out

/-- The remaining frame selects the inner object through C exactly
when the result is its handle. -/
def preserved (s : Segment) : Bool :=
  !heldSame (s.out.store.get? target) (some (.owned (.handle inner))) ||
    heldSame (s.q.store.get? root) (s.out.store.get? root)

-- Counting live objects misses a handle written after the object died.
-- Even the starter can complete, by consuming C in its continuation.
#guard [0, 1].all fun i =>
  let c := script i
  (afterSteps c takeAll [[]]).any fun birth =>
    let path := alone c takeAll.solo [0] 15 birth
    path.all handlesCountedAt && (path.all storedLive == (i == 0)) &&
      (path.getLast?.any fun u => (u.strand? [0]).any (·.completed))

#guard (segment 0).any fun s => preserved s && storedLive s.out
#guard (segment 1).any fun s => !preserved s && !storedLive s.out

/-! ### The corrected premise

`storedLive` decides `StoredHandlesLive`, which `MemberFacts.soloHandles`
requires at every machine of a member's run alone from its actual launch,
with `HandlesCountedIn`. By the guards above, the starter `[0]` run alone
from its birth keeps both at input 0 and reaches a machine storing a handle
of the dead inner object at input 1, while the live counts hold at both. So
at input 1 no machine an execution reaches from that birth has
`MemberFacts`, and the failed comparison is outside the premises; at input 0
they hold. -/

theorem storedLive_iff (m : Machine Pt) : storedLive m = true ↔ StoredHandlesLive m := by
  constructor
  · intro h x hx o ho
    obtain ⟨r, w⟩ := x
    have found : (m.obj? o).any (·.live) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp h (r, w) hx) o ho
    cases e : m.obj? o with
    | none => rw [e] at found; contradiction
    | some ob =>
      rw [e] at found
      exact ⟨ob, rfl, found⟩
  · intro h
    refine List.all_eq_true.mpr fun x hx => ?_
    obtain ⟨r, w⟩ := x
    refine List.all_eq_true.mpr fun o ho => ?_
    obtain ⟨ob, found, live⟩ := h (r, w) hx o ho
    have selected : (m.obj? o).any (·.live) = true := by
      rw [found]
      exact live
    exact selected

/-- Both facts at an arbitrary isolated prefix of an actual member, through
its cleanup and its return. -/
example {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : Place → Owned → Prop} {m : Machine P} (facts : MemberFacts c env J V den T m)
    {y : StrandId} {k : MemberKey} {start n : Machine P} (birth : MemberStart c env m y k start)
    (path : StepsAlone c env.solo y (fun _ => True) start n) : StoredHandlesLive n :=
  (facts.soloHandles y k start birth n path).1

example {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : Place → Owned → Prop} {m : Machine P} (facts : MemberFacts c env J V den T m)
    {y : StrandId} {k : MemberKey} {start n : Machine P} (birth : MemberStart c env m y k start)
    (path : StepsAlone c env.solo y (fun _ => True) start n) : HandlesCountedIn n :=
  (facts.soloHandles y k start birth n path).2

/-- A prefix that stores a dead object's handle has no `MemberFacts` at any
machine an execution passes on to from the member's birth. -/
example {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : Place → Owned → Prop} {m : Machine P}
    {y : StrandId} {k : MemberKey} {start n : Machine P} (birth : MemberStart c env m y k start)
    (path : StepsAlone c env.solo y (fun _ => True) start n) (dead : ¬ StoredHandlesLive n) :
    ¬ MemberFacts c env J V den T m :=
  fun facts => dead (facts.soloHandles y k start birth n path).1

/-- The opposite order. The outer sibling releases its handle before
the nested launch. Only the isolated child consumes the frozen value.
Its consumption is in the footprint and is an object release. -/
def earlierEnd : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "a") (0, 1)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => .consume (v a "a") fun h => .consume (v a "b") fun k =>
      .finish (.overlap [((1, 0), [("h", h)]), ((2, 0), [("h", k)])] [] (0, 3)),
    fun _ => .finish (.ret []) ],
  [ fun a => .consume (v a "h") fun h =>
      .finish (.overlap [((2, 0), [("h", h)]), ((2, 1), [])] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ dropHandle (2, 1), fun _ => .finish (.ret []) ]
]⟩

def noCells : Sites :=
  { view := fun o n => if (o == [] || o == [0]) && n == 0 then .run two else .run [],
    place := fun _ _ _ _ => none }

def outerStart : List StrandId := [[], [], []]
def innerStart := outerStart ++ [[1], [1], [1], [0]]

#guard obligationsSoundB pathJudges noCells earlierEnd takeAll (innerStart.length - 1)
#guard
  let finish := innerStart ++ List.replicate 5 [0, 0] ++ [[0, 1]]
  (afterSteps earlierEnd takeAll finish).any fun m =>
    (waitingAtJoin m [[0, 0], [0, 1]]).isNone && coveredInB noCells m &&
      handlesCountedAt m && storedLive m

#guard (afterSteps earlierEnd takeAll innerStart).any fun a =>
  (alone earlierEnd takeAll.solo [0, 0] 5 a).getLast?.any fun child =>
    let i := child.trace.size - 1
    (child.strand? [0, 0]).any (·.completed) &&
      child.trace[i]? == some ⟨[0, 0], .access consumedObject, [0, 0], false⟩ &&
      child.objectReleaseAt i && (child.store.get? objectValue).isNone

-- The first return exposes the second child above the continuation.
#guard (afterSteps earlierEnd takeAll outerStart).any fun b =>
  (alone earlierEnd takeAll.solo [0] 4 b).getLast?.any fun out =>
    (out.strand? [0]).any (fun st => st.frames.map (·.point) == [(2, 1), (1, 1)]) &&
      heldSame (out.store.get? objectValue) (some (.owned (u8 7))) &&
      handlesCountedAt out && storedLive out

end Replay

end Probe.MemberOrigins
