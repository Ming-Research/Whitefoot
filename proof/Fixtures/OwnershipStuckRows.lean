import Fixtures.OwnershipAtomicRealizes
import Fixtures.OwnershipCounterexamples
import Whitefoot.StopStatements

/-!
# A stuck row realizes any node (#1878)

`stepRealizesAt` accepts every row that is not defined, whatever the row
attempted. So `RealizesProgram`, `ProvesHolds` and the constants' premise do
not exclude a stop for a reason of chapter 7: `loneReturn`'s one node returns
a status and reads nothing, and code whose row there reads a binding that was
never created (`readsMissing`), or gives chapter 7's reason itself
(`returnsReference`), meets each of them and is stuck at its first step.

`OwnershipStepsProgress` takes the premises of `Attempts.lean` beside them.
The second part shows that each refuses the codes that need it, these two
among them, and that `RowsAttemptTheirNode` accepts a stuck row that attempts
its node's next access.
-/

namespace OwnStuck

open Kernel OwnFixture

/-- One function whose one node returns a status, with the given row there. -/
def loneReturn (row : Row Pt) : Lowered :=
  { prog := [{ nodes := [nd [retStatus 0] []] }], patch := [((0, 0), fun _ => row)] }

/-- The row reads a binding no node declares. -/
def readsMissing : Lowered :=
  loneReturn (.read (Place.binding ([], 0) "missing") fun _ => .finish (.goto (0, 0)))

/-- The row gives the reason of a returned reference. -/
def returnsReference : Lowered := loneReturn (.outside whyReturnRef)

/-- Every frame's row is stuck. -/
def rowsStuck (L : Lowered) (m : Machine Pt) : Bool :=
  m.strands.all fun st =>
    match st.frames with
    | f :: _ =>
      match execRow st.reach (Code.rowAt L f.point f.act) m.store [] with
      | .stuck _ => true
      | .ok .. => false
    | [] => true

def stuckTest (L : Lowered) (m : Machine Pt) : Bool := realizedTest L m && rowsStuck L m

/-- What the kernel checks of a code: its program's decidable premises, and
that the machine it starts with is the only one, where every row is stuck
and realizes its node. -/
structure Checked (L : Lowered) : Prop where
  static : staticPremises cells L.pr L.prog = true
  params : L.prog[0]?.all (·.params.isEmpty) = true
  rows : rowsOnRefParams L.prog = true
  rebound : noReboundHolders cells L.pr L.prog = true
  agree : L.insAgree = true
  answers : ∀ fn j q, L.pr fn j q = false
  consts : constantsHeld cells L.prog (Machine.start L : Machine Pt).store = true
  walked : walk L ({} : Env).unordered (stuckTest L) (fun _ _ => ()) raceFreeEnd 2 () (Machine.start L) = true

theorem Checked.no_row {L : Lowered} (h : Checked L) {env : Env} {m : Machine Pt} {s : StrandId}
    {st : Strand Pt} {f : Frame Pt} (run : RunningFrame L env m s st f) {store : Store}
    {evs : List RowEvent} {ctl : Control Pt} :
    execRow st.reach (Code.rowAt L f.point f.act) m.store [] ≠ .ok store evs ctl := by
  intro ok
  obtain ⟨reach, live, found, _, _, rest, frames⟩ := run
  have tests : ∀ x, stuckTest L x = true → envFree L x = true := fun x hx =>
    (realizedTest_parts L x (Bool.and_eq_true_iff.mp hx).1).1
  have here := walk_live_node h.walked tests (reaches_unordered reach) live
  have stuck := (Bool.and_eq_true_iff.mp here).2
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have one := List.all_eq_true.mp stuck st mem
  simp only [frames, ok] at one
  cases one

theorem Checked.realizes {L : Lowered} (h : Checked L) (env : Env) :
    RealizesProgram L env cells L.pr L.prog { node := fun p => some p } (fun _ _ => Sym.own) := by
  refine realizes_of_walk (types := fun _ => L.prog.creationTypes) (node := stuckTest L) h.static rfl
    (.empty rfl (fun _ => rfl) h.params h.rows) ?_ cells_lawful ?_ h.rebound (insOf_eq L h.agree) h.walked ?_ ?_ ?_ env
  · intro env m s st f store evs k w v d n run ok
    exact absurd ok (h.no_row run)
  · rintro env m o t (⟨_, _, _, _, typed⟩ | ⟨before, next, s, st, f, store, es, k, w, v, d, n, fn, j, b, node, x, src, run, ok, _⟩)
    · exact absurd typed (by simp)
    · exact absurd ok (h.no_row run)
  · intro x hx
    exact realizedTest_parts L x (Bool.and_eq_true_iff.mp hx).1
  · intro x hx
    exact realizedTest_live L x (Bool.and_eq_true_iff.mp hx).1
  · intro m _ _ _ _ _ _ fn j _ p q yes
    rw [h.answers] at yes
    cases yes

/-- The reason a strand's step is stuck for, if it is. -/
def stuckWhy : StrandStep Pt → Option String
  | .stop (.stuck why) => some why
  | _ => none

theorem stuck_of_why {r : StrandStep Pt} {why : String} (h : stuckWhy r = some why) :
    r = .stop (.stuck why) := by
  unfold stuckWhy at h
  split at h
  · cases h
    rfl
  · cases h

/-- The premises on the code's realization that `OwnershipStepsProgress`
takes beside those of `Attempts.lean` and that the execution has no race, and
a stop chapter 7 is to exclude. -/
theorem Checked.stops_false {L : Lowered} (h : Checked L) {why : String}
    (stuck : stuckWhy (stepStrand L ({} : Env) (Machine.start L) []) = some why)
    (owner : stuckOwner why = some .ownership) :
    RealizesProgram L ({} : Env) cells L.pr L.prog { node := fun p => some p } (fun _ _ => Sym.own) ∧
      ProvesHolds L ({} : Env) cells L.pr { node := fun p => some p } (fun _ _ => Sym.own) ∧
      constantsHeld cells L.prog (Machine.start L : Machine Pt).store = true ∧
      ¬ StopsExcluded L ({} : Env) .ownership := by
  refine ⟨h.realizes _, ?_, h.consts, fun excluded => ?_⟩
  · intro _ _ _ _ fn j _ _ _ _ q yes
    rw [h.answers] at yes
    cases yes
  · exact excluded _ _ why (.refl _) (stuck_of_why stuck) owner

theorem readsMissing_checked : Checked readsMissing where
  static := by decide +kernel
  params := by decide +kernel
  rows := by decide +kernel
  rebound := by decide +kernel
  agree := by decide +kernel
  answers := fun _ _ _ => rfl
  consts := by decide +kernel
  walked := by decide +kernel

theorem returnsReference_checked : Checked returnsReference where
  static := by decide +kernel
  params := by decide +kernel
  rows := by decide +kernel
  rebound := by decide +kernel
  agree := by decide +kernel
  answers := fun _ _ _ => rfl
  consts := by decide +kernel
  walked := by decide +kernel

/-- A read of a binding that was never created. -/
theorem readsMissing_stops :
    RealizesProgram readsMissing ({} : Env) cells readsMissing.pr readsMissing.prog { node := fun p => some p }
        (fun _ _ => Sym.own) ∧
      ProvesHolds readsMissing ({} : Env) cells readsMissing.pr { node := fun p => some p } (fun _ _ => Sym.own) ∧
      constantsHeld cells readsMissing.prog (Machine.start readsMissing : Machine Pt).store = true ∧
      ¬ StopsExcluded readsMissing ({} : Env) .ownership :=
  readsMissing_checked.stops_false
    (why := "a read of a place that does not exist, holds no value or does not admit it")
    (by decide +kernel) (by decide +kernel)

/-- A row that gives chapter 7's reason itself. -/
theorem returnsReference_stops :
    RealizesProgram returnsReference ({} : Env) cells returnsReference.pr returnsReference.prog
        { node := fun p => some p } (fun _ _ => Sym.own) ∧
      ProvesHolds returnsReference ({} : Env) cells returnsReference.pr { node := fun p => some p } (fun _ _ => Sym.own) ∧
      constantsHeld cells returnsReference.prog (Machine.start returnsReference : Machine Pt).store = true ∧
      ¬ StopsExcluded returnsReference ({} : Env) .ownership :=
  returnsReference_checked.stops_false (why := whyReturnRef) (by decide +kernel) (by decide +kernel)

/-! ## What the premises on attempts refuse and accept -/

/-- Whether each running frame's row attempts its node's accesses at `m`
(`RowsAttemptTheirNode`), under the values `val` gives an activation's
captured symbols, or their own numbers. -/
def attemptsAt (L : Lowered) (m : Machine Pt) (val : ActId → Sym → Nat := fun _ => Sym.own) : Bool :=
  m.strands.all fun st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ =>
      match nodeAt? cells L.prog L.pr f.point.1 f.point.2 with
      | some (c, a, node) =>
        (Code.rowAt L f.point f.act).attemptsAll st.reach
          (attemptRealizes c L.prog { node := fun p => some p } st.reach st.frames (val f.act) m.store f.act
            (rowStoreBefore L m st f) a node) m.store []
      | none => false
    | _, _, _ => true

/-- Whether the header of each guard evaluated at `m` is read-only as its
handle is and reads its statement's places
(`HeadersMatchTheirStatements`), under the numbers of the symbols. -/
def guardsAt (L : Lowered) (m : Machine Pt) : Bool :=
  m.strands.all fun st =>
    match st.pending, st.mode, st.frames with
    | [], .atomic o h seen _, f :: _ =>
      match nodeAt? cells L.prog L.pr f.point.1 f.point.2 with
      | some (c, a, node) =>
        h.words[seen.length]?.isSome ||
          h.readOnly == readOnlyStatement c node && (h.test (seen.map (·.1))).attemptsAll [o]
            (guardRealizes c L.prog { node := fun p => some p } st.frames Sym.own m.store f.act a node) m.store []
      | none => false
    | _, _, _ => true

/-- The machine after `n` steps of the root strand. -/
def after (L : Lowered) : Nat → Option (Machine Pt)
  | 0 => some (Machine.start L)
  | n + 1 => (after L n).bind fun m => stepBy L ({} : Env) m []

/-- The first machine of the root strand's run whose next step is stuck,
with the reason. -/
def stopFrom (L : Lowered) : Nat → Machine Pt → Option (Machine Pt × String)
  | 0, _ => none
  | n + 1, m =>
    match stepStrand L ({} : Env) m [] with
    | .stop (.stuck why) => some (m, why)
    | _ => (stepBy L ({} : Env) m []).bind (stopFrom L n)

def stopOf (L : Lowered) : Option (Machine Pt × String) := stopFrom L 60 (Machine.start L)

/-- The reason a code's run from the start stops with, whether every row
before it and there attempts its node's accesses, and whether every guard
does. -/
def verdict (L : Lowered) : Option String × Bool × Bool :=
  let ms := (List.range 60).filterMap (after L)
  ((stopOf L).map (·.2), ms.all (attemptsAt L ·), ms.all (guardsAt L))

def noRead : String := "a read of a place that does not exist, holds no value or does not admit it"
def noConsumption : String :=
  "a consumption of a place that does not exist, holds no value or does not admit it"

/-- A body that writes a field of a pair, with a change of that row. -/
def writesField (change : Row Pt → Row Pt) : Lowered :=
  { prog := [{
      locals := [("p", "Pair", .own)],
      nodes := [
        nd [.init "p" (.agg false 0 [lit (u 1), lit (u 1)])] [1],
        nd [.assign (at_ "p" [.field 0]) (.leaf (lit (u 2))), .scopeExit []] [2],
        nd [.scopeExit [["p"]]] [3],
        nd [retStatus 0] []] }],
    patch := [((0, 1), change)] }

/-- The row writes a reference where its node assigns a value. -/
def storesReference : Lowered :=
  writesField (patchRow (fun p v => if p.path.isEmpty then v else .ref ⟨p.root, []⟩) id)

/-- The row writes an owned value where its node forms a reference, and is
stuck at the use of that reference in the same node. -/
def storesOwned (change : Row Pt → Row Pt) : Lowered :=
  { prog := [{
      locals := [("a", "u64", .own), ("p", "u64", .ref), ("seen", "u64", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (u 1)))] [1],
        nd [.formRef "p" (B "a"), .init "seen" (.leaf (bare (via "p")))] [2],
        nd [.scopeExit [["a", "p", "seen"]]] [3],
        nd [retStatus 0] []] }],
    patch := [((0, 1), change)] }

/-- An owned value in place of each reference a row writes. -/
def ownedForReference : Row Pt → Row Pt :=
  patchRow (fun _ v => if v.targets.isSome then .owned (u 1) else v) id

/-- The row claims the field, and gives it a reference. -/
def claimsField : Lowered :=
  writesField fun
    | .read p k => .read p fun h =>
      match k h with
      | .write tmp old (.write q _ next) => .write tmp old (.claim q (fun _ => some (.ref ⟨q.root, []⟩)) (fun _ => next))
      | row => row
    | row => row

/-- The row claims a binding its node initializes, which holds nothing. -/
def claimsFresh : Lowered :=
  { writesField id with patch := [((0, 0), fun
      | .write p _ next => .claim p (fun _ => none) (fun _ => next)
      | row => row)] }

/-- A node reads a binding nothing initialized, at its first access or after
one of its writes: chapter 7 rejects the program, and the row attempts what
its node does. -/
def readsDead (written : Bool) : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own)],
      nodes := [
        nd ((if written then [.init "x" (.leaf (lit (u 1)))] else []) ++ [.read (B "y")]) [1],
        nd [retStatus 0] []] }] }

/-- A function whose branch goes on at a transfer, with no self-tail call
before it. -/
def jumpsToTransfer : Lowered :=
  { prog := [
      { nodes := [
          nd [.call 1 [.own (lit (bool true))] [] none false] [1],
          nd [retStatus 0] []] },
      { params := [("more", "bool", .own)],
        nodes := [
          nd [.branch (B "more")] [1, 3],
          nd [.scopeExit [["more"]]] [2],
          nd [.transfer 1 1] [],
          nd [.scopeExit [["more"]]] [4],
          nd [retUnit] []] }] }

/-- An atomic statement whose guard reads its state through its binding,
lowered with a guard that reads binding `x` first, then what it selects. -/
def guardReading (x : String) : Lowered :=
  { prog := [{
      locals := [("h", "Shared", .own), ("v", "u64", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (u 1))) "u64"] [1],
        nd [.atomicBegin "v" (B "h") [via "v"]] [2],
        nd [.atomicEnd "v"] [3],
        nd [.scopeExit [["v"], ["h"]]] [4],
        nd [retStatus 0] []] }],
    patch := [((0, 1), patchRow (fun _ v => v) fun
      | .atomicBegin o _ next => .atomicBegin o
          { test := fun _ => .read (Place.binding ([], 0) x) fun h =>
              match h with
              | .ref q _ => .read q fun v => .result (natOf v == 1)
              | _ => .result false } next
      | ctl => ctl)] }

/-- An atomic statement whose guard reads slot `i` of its state, with `i`
initialized before it or not. Chapter 7's analysis reads no place of a guard,
so it accepts both. The test reads what the guard's place selects, in order. -/
def guardSubscript (live : Bool) : Lowered :=
  { prog := [{
      locals := [("h", "Shared<Slots<u64>>", .own), ("v", "Slots<u64>", .ref), ("i", "u64", .own),
        ("w", "u64", .own)],
      syms := [(1, "i")],
      nodes := [
        nd [.init (if live then "i" else "w") (.leaf (lit (u 1)))] [1],
        nd [.share "h" (.leaf (lit (full [u 1, u 2]))) "Slots<u64>"] [2],
        nd [.atomicBegin "v" (B "h") [via "v" [.index "Slots<u64>" 1]]] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h", "i", "w"]]] [6],
        nd [retStatus 0] []] }],
    patch := [((0, 2), fun _ =>
      .read (Place.binding ([], 0) "h") fun
        | .owned (.handle o) =>
          .write (Place.binding ([], 0) "v") (.ref ⟨.state o, []⟩)
            (.finish (.atomicBegin o
              { test := fun _ => .read (Place.binding ([], 0) "v") fun
                  | .ref q _ => .read (Place.binding ([], 0) "i") fun i =>
                      .read (q.below [Layout.slots, natOf i]) fun v => .result (natOf v == 2)
                  | _ => .result false } (0, 3)))
        | _ => .outside "a handle's place that holds no handle")] }

-- Each code but the two that read a dead binding meets the premises on the
-- program alone, and its completed steps realize their nodes.
#eval expectEq "accepted codes" ([storesReference, claimsField, claimsFresh, jumpsToTransfer, guardReading "missing",
      storesOwned ownedForReference, guardSubscript false].map
    fun L => (accepted cells L.pr L.prog, programFormed cells L.pr L.prog, programArgsApart cells L.pr L.prog,
      premisesMissed L, OwnCounter.firstUnrealized L))
  (List.replicate 7 (true, true, true, [], none))

-- `RowsAttemptTheirNode` refuses a read of a binding the node does not name,
-- a reason the row gives itself, a write of a reference where the node
-- assigns a value, and a claim; and accepts the unchanged code.
#eval expectEq "rows refused" ([readsMissing, returnsReference, storesReference, claimsField, claimsFresh].map verdict)
  [(some noRead, false, true), (some whyReturnRef, false, true), (some whyWriteUndefined, false, true),
    (some "a claim of a place that names no part", false, true),
    (some "a claim of a place that does not exist, holds no value or does not admit it", false, true)]
#eval expectEq "an owned value for a reference refused"
  ([storesOwned ownedForReference, storesOwned id].map verdict)
  [(some "a reference variable that holds no reference", false, true), (none, true, true)]
#eval expectEq "rows accepted" (verdict (writesField id)) (none, true, true)

-- It accepts a stuck row that attempts its node's next access, at the first
-- access and after a write.
#eval expectEq "stuck rows accepted" ([false, true].map fun w => verdict (readsDead w))
  (List.replicate 2 (some noRead, true, true))

-- `transfersFollowTailCalls` refuses a transfer reached from a branch, whose
-- code is stuck at the argument no call left.
#eval expectEq "transfer after a branch" (transfersFollowTailCalls jumpsToTransfer.prog,
    (stopOf jumpsToTransfer).map fun (m, why) => ((rootFrame m).map fun (_, f) => f.point, why))
  (false, some (some (1, 2), noConsumption))
#eval expectEq "transfer after a tail call" (transfersFollowTailCalls selfTransfer.low.prog) true

-- `HeadersMatchTheirStatements` refuses a guard that reads another place than its
-- statement's and accepts one that reads its statement's.
#eval expectEq "guards" ([guardReading "missing", guardReading "h", guardReading "v"].map verdict)
  [(some "a guard reads a place that does not exist, holds no value or does not admit it", true, false),
    (none, true, false), (none, true, true)]

-- A guard's subscript whose binding is dead: the guard attempts its
-- statement's reads and is stuck at that binding. `programPlacesNamed` refuses
-- the program, and accepts it where the binding is initialized.
#eval expectEq "a guard's subscript" ([false, true].map fun live =>
    let L := guardSubscript live
    (programPlacesNamed cells L.pr L.prog, verdict L))
  [(false, some "a guard reads a place that does not exist, holds no value or does not admit it", true, true),
    (true, none, true, true)]

end OwnStuck
