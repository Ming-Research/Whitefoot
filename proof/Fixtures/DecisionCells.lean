import Whitefoot.RootNames
import Fixtures.OwnershipStopsTesting
import Whitefoot.ViewsStatements
import Whitefoot.WaitingForm

/-!
# Programs that read and claim a decision cell's word (#2120)

A supplied function that reads or claims a one-word cell is a body of its own
with one node: the event `Ev.decide`, which reads the handle its parameter
names and then the word of the cell [SHARE-3], and a return of what the word
holds after. The lowering runs the row the construct table gives those
functions (`Prelude.decision`).

`claimsTwice` creates a cell, claims it, claims it again and loses, reads it
through a further handle and releases both handles. `claimsInStatement` puts
the cell in an object's state, claims it in an atomic statement through a
helper whose row is `reads(cell)`, and reads the verdict through a further
handle. Each realizes its program under every environment, from the kernel's
walk of its code, and every machine it reaches meets the premises of the
statements about runs. The checks below cover the ownership bodies and their
executions. These hand-written bodies have no source syntax, certified loops
or chapter 9 view to compare with them.

The rest are programs one clause refuses, each checked at that clause.
-/

namespace OwnDecisions

open Kernel OwnFixture OwnStopsTesting

/-- The verdicts [PRE-1]. -/
def openState : Owned := .agg false 0 .nil
def written : Owned := .agg false 1 .nil
def killed : Owned := .agg false 2 .nil

-- They are the values the supplied functions give and compare.
#guard ["Open", "Written", "Killed"].map (Prelude.variantValue · []) == [some openState, some written, some killed]

/-- A function that claims the word of the cell its parameter names for the
value `wish`, or reads it, with an event that is a claim or not as `claims`
says. -/
def deciding (claims : Bool) (wish : Option Owned) : Body T :=
  { params := [("cell", "DecisionCell", .ref)], row := [rowReads "cell"], results := ["DecisionState"],
    nodes := [nd [.decide (via "cell") claims,
      .ret [(.op "DecisionState" (wish.toList.map lit))] none] []] }

/-- `decision_cell_read`, and a claim for `wish`: `claim_written` and
`claim_killed` [PRE-1]. -/
def reading : Body T := deciding false none
def claiming (wish : Owned) : Body T := deciding true (some wish)

/-! ## Accepted -/

/-- Create a cell, claim it for `Written`, claim it for `Killed` and lose, and
read it through a further handle. The status is 0 where all three saw
`Written`. -/
def twiceMain : Body T :=
  { results := ["Status"],
    locals := [("c", "DecisionCell", .own), ("d", "DecisionCell", .own), ("first", "DecisionState", .own),
      ("second", "DecisionState", .own), ("seen", "DecisionState", .own)],
    nodes := [
      nd [.share "c" (.leaf (lit openState)) "DecisionState"] [1],
      nd [.handle "d" (B "c")] [2],
      nd [.call 1 [.ref (B "c")] [] ["first"] false] [3],
      nd [.call 2 [.ref (B "c")] [] ["second"] false] [4],
      nd [.call 3 [.ref (B "d")] [] ["seen"] false] [5],
      nd [.test (B "first") 1] [6, 10],
      nd [.test (B "second") 1] [7, 10],
      nd [.test (B "seen") 1] [8, 10],
      nd [.scopeExit [["c", "d", "first", "second", "seen"]]] [9],
      nd [retStatus 0] [],
      nd [.scopeExit [["c", "d", "first", "second", "seen"]]] [11],
      nd [retStatus 1] []] }

/-- The program with `first` as its first claim. -/
def twice (first : Body T) : OwnProgram T := [twiceMain, first, claiming killed, reading]

def claimsTwice : Lowered :=
  { prog := twice (claiming written),
    ins := [(0, lit% (analyzeBody cells (noFacts 0) twiceMain).pass.ins),
      (1, lit% (analyzeBody cells (noFacts 1) (claiming written)).pass.ins),
      (2, lit% (analyzeBody cells (noFacts 2) (claiming killed)).pass.ins),
      (3, lit% (analyzeBody cells (noFacts 3) reading).pass.ins)] }

/-- An object holds the cell and a byte. Its statement claims the cell in the
state through `accepting`, and reads it through the further handle `obs`. -/
def statementMain : Body T :=
  { results := ["Status"],
    locals := [("cell", "DecisionCell", .own), ("obs", "DecisionCell", .own), ("shared", "Shared<Verdict>", .own),
      ("state", "Verdict", .ref), ("won", "DecisionState", .own), ("seen", "DecisionState", .own)],
    nodes := [
      nd [.share "cell" (.leaf (lit openState)) "DecisionState"] [1],
      nd [.handle "obs" (B "cell")] [2],
      nd [.share "shared" (.agg false 0 [mv (B "cell"), lit (.int 8 false 7)]) "Verdict"] [3],
      nd [.atomicBegin "state" (B "shared") {}] [4],
      nd [.call 1 [.ref (via "state" [.field 0])] [] ["won"] false] [5],
      nd [.call 3 [.ref (B "obs")] [] ["seen"] false] [6],
      nd [.atomicEnd "state"] [7],
      nd [.scopeExit [["state"]]] [8],
      nd [.test (B "won") 1] [9, 11],
      nd [.test (B "seen") 1] [10, 11],
      nd [.scopeExit [["cell", "obs", "shared", "won", "seen"]]] [12],
      nd [.scopeExit [["cell", "obs", "shared", "won", "seen"]]] [13],
      nd [retStatus 0] [],
      nd [retStatus 1] []] }

/-- A helper with the row `reads(cell)` that claims the cell. -/
def accepting : Body T :=
  { params := [("cell", "DecisionCell", .ref)], row := [rowReads "cell"], locals := [("won", "DecisionState", .own)],
    results := ["DecisionState"],
    nodes := [
      nd [.call 2 [.ref (via "cell")] [] ["won"] false] [1],
      nd [.ret [(.leaf (bare (B "won")))] none] []] }

def claimsInStatement : Lowered :=
  { prog := [statementMain, accepting, claiming written, reading],
    ins := [(0, lit% (analyzeBody cells (noFacts 0) statementMain).pass.ins),
      (1, lit% (analyzeBody cells (noFacts 1) accepting).pass.ins),
      (2, lit% (analyzeBody cells (noFacts 2) (claiming written)).pass.ins),
      (3, lit% (analyzeBody cells (noFacts 3) reading).pass.ins)] }

/-- The supplied operations do not wait. Only the second program's entry
begins an atomic statement. Its helper must be callable inside it. -/
theorem twice_waits : WaitsFormed (fun _ => false) claimsTwice.prog := by decide +kernel

theorem statement_waits : WaitsFormed (fun fn => fn == 0) claimsInStatement.prog := by decide +kernel

#guard !callsOutsideStatements (fun fn => fn == 0 || fn == 1) claimsInStatement.prog

/-- A range can occur only at a root (`Store.get?`). Check its count even
at the terminal machine. At a running frame check the state left by the row
and the moves on the edges to which `EdgeInputs` applies. -/
private def extraAt (L : Lowered) (m : Machine Pt) : Bool :=
  let counted := m.store.roots.all fun
    | (_, .range _ es _) => decide (es.length < 2 ^ 64)
    | _ => true
  counted && (m.ended.isSome || m.strands.all fun st =>
    guardStateFit cells L.prog { node := some } m st && deliveredStateFit cells L.prog { node := some } m st &&
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ =>
      let row := Code.rowAt L f.point f.act
      let site := nodeAt? cells L.prog L.pr f.point.1 f.point.2
      let res := execRow st.reach row m.store []
      rowStateFit site m.store f.act res &&
        match site, res with
        | some (c, _, node), .ok _ evs _ =>
          let edge := node.evs.all fun
            | .scopeExit _ => true
            | e => !e.endsStep
          !edge || edgeMovesFit cells c.body f.act st.reach row f.point m.store node.evs (RowEvent.accesses evs)
        | _, _ => false
    | _, _, _ => true)

/-- Extend the ownership stop checks with the body-only checks from
`ViewPremises` and the remaining machine checks. Require the same bounded
run that `missed` checks to include the terminal machine. -/
private def failedChecks (L : Lowered) : List String :=
  let ms := machines L 60 (Machine.start L)
  let checks : List (String × Bool) :=
    [("terminal machine", ms.getLast?.any fun m => m.ended.isSome),
     ("otherEventsTyped", otherEventsTyped cells L.prog),
     ("writtenStructural", writtenStructural cells L.pr L.prog),
     ("constantsUnwritten", constantsUnwritten cells L.pr L.prog),
     ("no exchanges", (programOp11 cells L.pr (fun _ _ _ => false) L.prog).isEmpty),
     ("range counts, state contents and edge moves", ms.all (extraAt L))]
  missed L ++ checks.filterMap fun (name, ok) => if ok then none else some name

/-- Each run's status, stop, findings and failed ownership checks. -/
def ran (L : Lowered) : Option Nat × Option String × List Finding × List String :=
  let r := checkRun L
  (r.exit, (OwnStops.stop L).map (·.1), r.findings, failedChecks L)

#eval expectEq "a cell claimed twice, and one claimed in a statement" ([claimsTwice, claimsInStatement].map ran)
  (List.replicate 2 (some 0, none, [], []))

/-- What the kernel checks of a program that asks the derivation nothing. -/
structure Walked (L : Lowered) : Prop where
  params : L.prog[0]?.all (·.params.isEmpty) = true
  rows : rowsOnRefParams L.prog = true
  static : staticPremises cells L.pr L.prog = true
  rebound : noReboundHolders cells L.pr L.prog = true
  agree : L.insAgree = true
  consts : constantsHeld cells L.prog (Machine.start L : Machine Pt).store = true
  walked : walk L ({} : Env).unordered (realizedTest L) (createdAlong L) typedEnd 80 (createdStart L)
    (Machine.start L) = true

theorem Walked.realizes {L : Lowered} (h : Walked L) (plain : L.patch = []) (quiet : ∀ fn j q, L.pr fn j q = false)
    (env : Env) : RealizesProgram L env cells L.pr L.prog { node := fun p => some p } (fun _ _ => Sym.own) := by
  refine realizes_of_walk h.static rfl (.empty rfl (fun _ => rfl) h.params h.rows)
    (lowering_creationsWalkTheirType L plain) cells_lawful h.rebound
    (insOf_eq L h.agree) h.walked (realizedTest_parts L) ?_ env
  intro m _ _ _ _ _ _ fn j _ p q yes
  rw [quiet] at yes
  cases yes

/-- Every machine an execution reaches meets the premises of the statements
about runs, the word of each cell with a handle among them. -/
theorem Walked.premises {L : Lowered} (h : Walked L) (plain : L.patch = [])
    (quiet : ∀ fn j q, L.pr fn j q = false) (env : Env) (m : Machine Pt)
    (reach : Reaches L env (Machine.start L) m) :
    RunPremises L env cells L.pr L.prog { node := fun p => some p } (fun _ _ => Sym.own) m :=
  runPremises_of_walk (h.realizes plain quiet) (insOf_eq L h.agree) h.walked (realizedTest_parts L)
    (realizedTest_live L) typedEnd_ok typedEnd_raceFree quiet h.consts (realizedTest_frozen L) (realizedTest_words L) env m reach

theorem claimsTwice_walked : Walked claimsTwice where
  params := by decide +kernel
  rows := by decide +kernel
  static := by decide +kernel
  rebound := by decide +kernel
  agree := by decide +kernel
  consts := by decide +kernel
  walked := by decide +kernel

theorem claimsInStatement_walked : Walked claimsInStatement where
  params := by decide +kernel
  rows := by decide +kernel
  static := by decide +kernel
  rebound := by decide +kernel
  agree := by decide +kernel
  consts := by decide +kernel
  walked := by decide +kernel

/-- The program that claims a cell twice realizes its program. -/
theorem claimsTwice_realizes (env : Env) :
    RealizesProgram claimsTwice env cells claimsTwice.pr claimsTwice.prog { node := fun p => some p } (fun _ _ => Sym.own) :=
  claimsTwice_walked.realizes rfl (fun _ _ _ => rfl) env

/-- The program that claims a cell in an atomic statement realizes its program. -/
theorem claimsInStatement_realizes (env : Env) :
    RealizesProgram claimsInStatement env cells claimsInStatement.pr claimsInStatement.prog { node := fun p => some p }
      (fun _ _ => Sym.own) :=
  claimsInStatement_walked.realizes rfl (fun _ _ _ => rfl) env

example (env : Env) (m : Machine Pt) (reach : Reaches claimsTwice env (Machine.start claimsTwice) m) :
    WordsThere cells claimsTwice.prog { node := fun p => some p } m :=
  ((claimsTwice_walked.premises rfl (fun _ _ _ => rfl) env m reach).2.2.2.2.2.2 m reach (.refl _)).words

/-- info: 'OwnDecisions.claimsTwice_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms claimsTwice_realizes

/-- info: 'OwnDecisions.claimsInStatement_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms claimsInStatement_realizes

/-! ## Refused -/

/-- Of each access of the row at the first step at `pt`, whether it is its
node's (`accessMatches`) and whether it is at the written place, or the word,
of its node's (`accessHeld`). -/
def accessesAt (L : Lowered) (pt : Pt) : Option (List (Bool × Bool)) := do
  let (m, f, .ok _ rows ctl) ← OwnCounter.stepAt L pt | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr pt.1 pt.2
  let val := valOf [] f.act
  let before := rowStoreBefore L m st f
  let pairs := (RowEvent.accesses rows).zip (nodeAccesses (keyWidths val) c a node.evs)
  return (List.range pairs.length).filterMap fun n =>
    match pairs[n]?, before n with
    | some (x, sa), some now =>
      some (accessMatches cells val m.store now f.act ctl.pendingDest x sa,
        accessHeld c val m.store now (stackRootTy L.prog { node := some } st.frames now) f.act (rows.take n) x sa)
    | _, _ => none

-- A claim described as a read and a read described as a claim: the word access
-- is at the described cell's word and is not the described access.
#eval expectEq "a claim, a claim described as a read, a read, a read described as a claim"
  ([claiming written, deciding false (some written), reading, deciding true none].map fun b =>
    accessesAt { prog := twice b } (1, 0))
  [some [(true, true), (true, true), (true, true)], some [(true, true), (true, true), (false, true)],
   some [(true, true), (true, true), (true, true)], some [(true, true), (true, true), (false, true)]]

-- Hold the word, write kind and static claim fixed. Only the machine's
-- claim mark changes.
#eval expectEq "a claim and an ordinary write to the same word"
  ([true, false].map fun claim =>
    accessMatches cells Sym.own {} {} ([], 0) []
      { kind := .write, place := ⟨.word ([], 0), []⟩, claim }
      ⟨.write, [], false, none, some (.word (via "cell") true)⟩)
  [true, false]

/-- A body that reads the handle twice and names no word. Its row's third
access is a read or a claim of the cell's word, or the second read of the
parameter. -/
def readsHandle : Body T :=
  { deciding false none with nodes := [nd [.read (via "cell"), .read (via "cell"),
      .ret [(.leaf (lit openState))] none] []] }

def reachesWord (word : Option Bool) : Lowered :=
  { prog := twice readsHandle,
    patch := match word with
      | none => []
      | some claims => [((1, 0), fun
        | .read p _ => .read p fun h =>
          match h with
          | .ref q _ => .read q fun x =>
            match x with
            | .owned (.handle o) =>
              let last : Held → Row Pt := fun _ => .read q fun _ => .finish (.ret [openState])
              if claims then .claim ⟨.word o, []⟩ (fun _ => some (.owned written)) last else .read ⟨.word o, []⟩ last
            | _ => .outside "no handle"
          | _ => .outside "no reference"
        | row => row)] }

-- No location of a node without the event names a word.
#eval expectEq "a read of a parameter, and a read and a claim of a word no location names"
  ([none, some false, some true].map fun w => ((accessesAt (reachesWord w) (1, 0)).map fun l => l.map (·.1)))
  [some [true, true, true, true], some [true, true, false, true], some [true, true, false, true]]

-- The attempt itself is refused there.
#eval expectEq "a claim attempted at a node with no decision"
  ([reachesWord none, reachesWord (some true), claimsTwice].map fun L =>
    (OwnStops.unattempted L 60 (Machine.start L) []).eraseDups) [[], [(1, 0)], []]

/-- After a branch `r` may name either of two cells' handles; it names `a`.
The row claims the word of the cell whose handle it read, or of `b`'s. -/
def eitherCell (other : Bool) : Lowered :=
  { prog := [
      { results := ["Status"],
        locals := [("a", "DecisionCell", .own), ("b", "DecisionCell", .own), ("flag", "bool", .own),
          ("r", "DecisionCell", .ref)],
        nodes := [
          nd [.share "a" (.leaf (lit openState)) "DecisionState"] [1],
          nd [.share "b" (.leaf (lit openState)) "DecisionState"] [2],
          nd [.init "flag" (.leaf (lit (bool true)))] [3],
          nd [.branch (B "flag")] [4, 5],
          nd [.formRef "r" (B "a")] [6],
          nd [.formRef "r" (B "b")] [6],
          nd [.decide (via "r") true] [7],
          nd [.scopeExit [["a", "b", "flag", "r"]]] [8],
          nd [retStatus 0] []] }],
    patch := [((0, 6), fun _ => .read (Place.binding ([], 0) "r") fun h =>
      match h with
      | .ref q _ => .read q fun x =>
        match x with
        | .owned (.handle o) =>
          .claim ⟨.word (if other then ([], 1) else o), []⟩ (fun _ => some (.owned written)) fun _ =>
            .finish (.goto (0, 7))
        | _ => .outside "no handle"
      | _ => .outside "no reference")] }

private def renamedWord (other : Bool) : Option Bool := do
  let L := eitherCell other
  let (m, f, .ok _ rows _) ← OwnCounter.stepAt L (0, 6) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 6
  let v := valOf [] f.act
  let sa ← (nodeAccesses (keyWidths v) c a node.evs)[2]?
  let word ← (RowEvent.accesses rows)[2]?
  let base : ActId := ([7], 0)
  let g := swapOwner base (fun _ => f.act)
  let t := m.store.renamed g
  let types := stackRootTy L.prog { node := some } st.frames m.store
  return accessHeld c v t t (types ∘ g) base ((rows.take 2).map (RowEvent.renamed g)) (word.renamed g) sa

#eval expectEq "renamed handle still identifies the same object"
  [renamedWord false, renamedWord true] [some true, some false]

-- The access matches the event in either case, and only the one at the word of
-- the handle the row read is the event's.
#eval expectEq "a claim of the cell whose handle was read, and of the other cell"
  ([false, true].map fun other => accessesAt (eitherCell other) (0, 6))
  [some [(true, true), (true, true), (true, true)], some [(true, true), (true, true), (true, false)]]
#eval expectEq "the same, realized and the status"
  ([false, true].map fun other =>
    let r := checkRun (eitherCell other)
    (r.of "realizes", r.exit))
  [([], some 0), (["function 0 node 6"], some 0)]

/-- The type of the event's handle: only a cell's handle type has a word. -/
def decidesOn (t : T) : List Bool :=
  let b : Body T := { reading with params := [("cell", t, .ref)] }
  [false, true].map fun claim => evTyped cells [b] 0 b (.decide (via "cell") claim)

#eval expectEq "a decision on a cell's handle, a frozen object's, a shared object's and a word"
  (["DecisionCell", "Frozen<DecisionState>", "Shared<DecisionState>", "u64"].map decidesOn)
  [[true, true], [false, false], [false, false], [false, false]]

-- The views' agreement compares the handle by name, as it does the one a
-- further handle shares (`accessesAt`).
#eval expectEq "the places a read, a claim and a further handle read by name"
  ([.decide (via "cell") false, .decide (via "cell") true, .handle "d" (via "cell")].map fun (e : Ev T) =>
    e.readPlaces == [via "cell"])
  [true, true, true]

/-- Whether the claim of `claimsTwice` for the value `wish`, the first or the
one after it, leaves a value of the word's type (`writesHeld`). -/
def claimLeaves (wish : Owned) (second : Bool) : Option Bool := do
  let L : Lowered :=
    { prog := if second then [twiceMain, claiming written, claiming wish, reading] else twice (claiming wish) }
  let fn := if second then 2 else 1
  let (m, f, .ok _ rows _) ← OwnCounter.stepAt L (fn, 0) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr fn 0
  let e ← node.evs.head?
  let val := valOf [] f.act
  let before := rowStoreBefore L m st f
  let accs := RowEvent.accesses rows
  return writesHeld cells before accs 0 (evAccesses (keyWidths val) c a 0 e)
    (evWrites (keyWidths val) c a before accs 0 0 e)

-- A claim that loses leaves what the word held, so its own value is not there.
#eval expectEq "a claim of a verdict, of a number and of a fourth variant, and one of a number that loses"
  [claimLeaves written false, claimLeaves (u 1) false, claimLeaves (.agg false 3 .nil) false, claimLeaves (u 1) true]
  [some true, some false, some false, some true]

-- The row must cover the read of the handle.
#eval expectEq "a function that claims, with its row and with none"
  ([claiming written, { claiming written with row := [] }].map fun b => rowsCover cells (noFacts ·) (twice b))
  [true, false]

/-! ## Two word accesses in one row -/

/-- Claim Killed through a, then read or try to claim through b. The handles
may share one cell [SHARE-1]. For a read, the machine may incorrectly reuse
a's object. For a claim, the proposed value may have the wrong type. -/
private def paired (aliasCell reuseFirst : Bool) (wish : Option Owned) (events : List (Ev T)) : Lowered :=
  { prog := [
    { results := ["Status"], locals := [("a", "DecisionCell", .own), ("b", "DecisionCell", .own)],
      nodes := [
        nd [.share "a" (.leaf (lit openState)) "DecisionState"] [1],
        nd [if aliasCell then .handle "b" (B "a") else .share "b" (.leaf (lit openState)) "DecisionState"] [2],
        nd events [3],
        nd [.scopeExit [["a", "b"]]] [4],
        nd [retStatus 0] []] }],
    patch := [((0, 2), fun _ => .read (Place.binding ([], 0) "a") fun
      | .owned (.handle a) =>
        .claim ⟨.word a, []⟩ (fun _ => some (.owned killed)) fun _ =>
          .read (Place.binding ([], 0) "b") fun
            | .owned (.handle b) =>
              let done : Held → Row Pt := fun _ => .finish (.goto (0, 3))
              match wish with
              | none => .read ⟨.word (if reuseFirst then a else b), []⟩ done
              | some v => .claim ⟨.word b, []⟩
                  (fun old => if old == .owned openState then some (.owned v) else none) done
            | _ => .outside "missing b"
      | _ => .outside "missing a")] }

/-- Require a completed row and check its attempts separately from its result. -/
private def pairChecks (L : Lowered) : Option (Bool × Bool) := do
  let (m, f, .ok store rows ctl) ← OwnCounter.stepAt L (0, 2) | none
  let (st, _) ← rootFrame m
  return (OwnStuck.attemptsAt L m, stepRealizes cells Sym.own L.prog { node := some } L.pr 0 2
    m.store f.act (rowStoreBefore L m st f) st.frames (.ok store rows ctl))

-- Four ordinary reads cannot describe these four accesses [EXEC-2].
#eval expectEq "two handle reads per cell cannot describe a claim and a read"
  (pairChecks (paired false false none [.read (B "a"), .read (B "a"), .read (B "b"), .read (B "b")]))
  (some (false, false))

-- The second access must use b's cell, which may be a's [SHARE-3].
#eval expectEq "read b, reuse a with distinct cells, reuse a with shared handles"
  ([(false, false), (false, true), (true, true)].map fun (same, reuse) =>
    pairChecks (paired same reuse none [.decide (B "a") true, .decide (B "b") false]))
  [some (true, true), some (false, false), some (true, true)]

-- A losing claim leaves Killed. Only a fresh cell would take the invalid
-- value, so judging the second attempt in the row's entry store fails here.
#eval expectEq "second claim wins, writes a number, or loses to Killed"
  ([(false, written), (false, u 1), (true, u 1)].map fun (same, v) =>
    pairChecks (paired same false (some v) [.decide (B "a") true, .decide (B "b") true]))
  [some (true, true), some (false, false), some (true, true)]

end OwnDecisions
