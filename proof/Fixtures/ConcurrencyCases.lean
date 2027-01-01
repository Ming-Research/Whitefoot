import Fixtures.Concurrency

/-!
# Conformance cases of chapter 12, transcribed

Each record is a manifest case of `tests/conformance/` written out by hand as
the views the judgments of `Permission.lean` and `Sharing.lean` read, and, for
a run case, as a script of the machine. The transcription follows the case's
source; where a view needs a fact of a part not built yet, such as the
derivation's verdict on a pair of places or a type's cells, the record states
the fact the case's documentation gives. `lake exe runs` (`Runs.lean`)
computes each record's verdict and checks it, and the record's kind and rule,
against the manifest.
-/

namespace Probe.Cases

open Kernel Probe Probe.Concurrency

/-- What a record's case is, as the manifest states it. -/
inductive Kind where
  | accept
  | reject
  | run
  deriving DecidableEq, Repr

/-- One view a judgment reads. -/
inductive View where
  | start (c : StartingCall)
  | share (T : TypeTable) (c : ShareCase)
  | atomic (a : AtomicStmt)
  | repeatable (b : RepeatableBody)
  | certificate (J : Judges Path') (l : CertifiedLoop Path')

/-- A transcribed case: its manifest id and kind, the rule the model rejects
it with, for a reject, the views of its constructs that the judgments read,
and, for a run, its script with the exit it reaches. -/
structure Case where
  id : String
  kind : Kind
  rule : String := ""
  views : List View
  program : Option (Script × Env) := none

/-- A view's rejection, if the judgment gives one. -/
def View.judge : View → Option PermissionRejection
  | .start c => startingCall c
  | .share T c => shareTypes T c
  | .atomic a => atomicRejection a
  | .repeatable b => repeatableBody b
  | .certificate J l => J.certificate l

/-- What the model gives for a record: the first rejection of its views, or
else, with a script, how its run ends, or else acceptance. -/
inductive Verdict where
  | reject (r : PermissionRejection)
  | exit (code : Option Int)
  | accept

/-- The model's verdict on a record. -/
def Case.verdict (c : Case) : Verdict :=
  match c.views.findSome? View.judge with
  | some r => .reject r
  | none =>
    match c.program with
    | some (code, env) => .exit (exitOf (run code env))
    | none => .accept

/-! ## Types -/

/-- A table of named types: each type is its place in `types`, its owned parts
listed by place, the type itself first. -/
def table (types : List (TypeFacts × List Nat)) : TypeTable :=
  { facts := fun t => ((types[t]?).map (·.1)).getD { name := s!"type {t}" },
    parts := fun t => ((types[t]?).map (·.2)).getD [t] }

/-- `u8`. -/
def u8T : TypeFacts := { name := "u8" }

/-! ## Starting calls (WAIT-3) -/

/-- `let weight = spawn weigh(weight: 7_u8);`, whose callee is pure and does
not wait. -/
def calleeDoesNotWait : Case :=
  { id := "wait3-neg-callee-does-not-wait", kind := .reject, rule := "WAIT-3",
    views := [.start { location := "spawn weigh", place := .bindingRhs, calleeWaits := false }] }

/-- `let (low, high) = spawn halves(total: move total);`. -/
def destructuringLet : Case :=
  { id := "wait3-neg-destructuring-let", kind := .reject, rule := "WAIT-3",
    views := [.start { location := "spawn halves", place := .other "a destructuring binding statement",
                       calleeWaits := true }] }

/-- `requires spawn id(value: value) == value;`. -/
def spawnInClause : Case :=
  { id := "wait3-neg-spawn-in-clause", kind := .reject, rule := "WAIT-3",
    views := [.start { location := "spawn id", place := .other "an operand in a requires clause",
                       calleeWaits := false }] }

/-- `spawn close_it(factory: &handles, directory: move cwd);`. -/
def referenceParameter : Case :=
  { id := "wait3-neg-reference-parameter", kind := .reject, rule := "WAIT-3",
    views := [.start { location := "spawn close_it", place := .statement, calleeWaits := true,
                       referenceParams := ["factory"] }] }

/-- `spawn keep(directory: move cwd);`, whose result is a directory handle. -/
def discardedWithoutDrop : Case :=
  { id := "wait3-neg-discarded-result-without-drop", kind := .reject, rule := "WAIT-3",
    views := [.start { location := "spawn keep", place := .statement, calleeWaits := true,
                       resultDrops := false }] }

/-- `spawn close_it(factory: move factory, directory: move cwd);` ending with
status 0. -/
def spawnStatement : Case :=
  { id := "wait3-pos-spawn-statement", kind := .run,
    views := [.start { location := "spawn close_it", place := .statement, calleeWaits := true }],
    program := some (⟨[
      [ fun _ => .finish (.start (1, 0) [("factory", .owned .unit), ("directory", .owned .unit)] none (0, 1)),
        fun _ => .finish (.join (0, 2)),
        fun _ => .finish (.ret [(statusOwned 0)]) ],
      [ fun _ => .finish (.ret [.unit]) ]
    ]⟩, {}) }

/-- `let weight = spawn weigh(…, weight: 7_u8);` and `let total = weight
+wrap other;`, the join at the statement that names `weight`, `other` being
5. -/
def spawnLet : Case :=
  { id := "wait3-pos-spawn-let", kind := .run,
    views := [.start { location := "spawn weigh", place := .bindingRhs, calleeWaits := true }],
    program := some (⟨[
      [ fun a => .finish (.start (1, 0) [("weight", .owned (u8 7))] (some (v a "weight")) (0, 1)),
        fun a => .write (v a "other") (.owned (u8 5)) (.finish (.goto (0, 2))),
        fun a => .finish (.joinOne (v a "weight") (0, 3)),
        fun a => .read (v a "weight") fun x => .read (v a "other") fun y =>
          match x, y with
          | .owned (.int _ _ p), .owned (.int _ _ q) => .finish (.ret [(statusOwned ((p + q) % 256))])
          | _, _ => .outside "not a u8" ],
      [ fun a => .read (v a "weight") fun x =>
        match x with
        | .owned w => .finish (.ret [w])
        | _ => .outside "not a value" ]
    ]⟩, {}) }

/-- The spawn of `mark`, which sets the shared flag to 1 and returns 5, joined
at the `if` that names its binding; the starter then reads the flag and adds
the result. -/
def joinBeforeUse : Case :=
  { id := "wait3-pos-join-before-the-using-statement", kind := .run,
    views := [.start { location := "spawn mark", place := .bindingRhs, calleeWaits := true }],
    program := some (⟨[
      [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "flag") (0, 1)),
        fun a => .read (v a "flag") (handleOf fun o => .finish (.share o (v a "handle") (0, 2))),
        fun a => .consume (v a "handle") fun h =>
          .finish (.start (1, 0) [("flag", h)] (some (v a "weight")) (0, 3)),
        fun a => .finish (.joinOne (v a "weight") (0, 4)),
        fun a => .read (v a "flag") (handleOf fun o => .finish (.atomicBegin o {} (0, 5))),
        fun a => .read (v a "flag") (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
          .write (v a "seen") x (.finish (.atomicEnd (0, 6)))),
        fun a => .read (v a "seen") fun x => .read (v a "weight") fun y =>
          match x, y with
          | .owned (.int _ _ p), .owned (.int _ _ q) => .finish (.ret [(statusOwned ((p + q) % 256))])
          | _, _ => .outside "not a u8" ],
      [ fun a => .read (v a "flag") (handleOf fun o => .finish (.atomicBegin o {} (1, 1))),
        fun a => .read (v a "flag") (handleOf fun o =>
          .write ⟨.state o, []⟩ (.owned (u8 1)) (.finish (.atomicEnd (1, 2)))),
        fun a => .finish (.scopeExit [] [(v a "flag", Owned.handles)] (1, 3)),
        fun _ => .finish (.ret [(u8 5)]) ]
    ]⟩, {}) }

/-! ## Shared and frozen types (SHARE-1) -/

/-- `Frozen<DecisionCell>`: a decision cell's shared-access cell is filled,
one-word cell. -/
def frozenDecisionCell : Case :=
  { id := "decision-cell-neg-frozen", kind := .reject, rule := "SHARE-1",
    views := [.share (table [({ name := "DecisionCell", sharedAccess := true }, [0])])
      (.typeArg "frozen_new::<DecisionCell>" .frozen [0])] }

/-- `Frozen<MutablePart>`, whose field `state` is a `Shared<u8>`. -/
def frozenSharedPart : Case :=
  { id := "share1-neg-frozen-shared-part", kind := .reject, rule := "SHARE-1",
    views := [.share (table [({ name := "MutablePart" }, [0, 1]),
                             ({ name := "Shared<u8>", sharedAccess := true, handleTo := some 2 }, [1, 2]),
                             (u8T, [2])])
      (.typeArg "Frozen<MutablePart>" .frozen [0])] }

/-- `mk::<Shared<u8>>`, the concrete instance of `fn mk<T: drop>(v: T) ->
result: Frozen<T>`; the symbolic instance `T` passes. -/
def frozenGenericPart : Case :=
  { id := "share1-neg-frozen-generic-function-part", kind := .reject, rule := "SHARE-1",
    views := [.share (table [({ name := "T" }, [0]),
                             ({ name := "Shared<u8>", sharedAccess := true, handleTo := some 2 }, [1, 2]),
                             (u8T, [2])])
      (.typeArg "Frozen<T>" .frozen [0, 1])] }

/-- `let taken = move observed.inner;` of a `Frozen<Box<u8>>`. -/
def frozenMoveInner : Case :=
  { id := "share1-neg-frozen-move-inner", kind := .reject, rule := "SHARE-1",
    views := [.share (table []) (.frozenPlace "move observed.inner" .consume)] }

/-- `nodrop struct Left { right: Option<Shared<Right>>; }` and `struct Right {
left: Option<Shared<Left>>; }`: the linear state `Left` owns, through the
state behind its handle to `Right`, a handle to a `Left`. -/
def linearOwnHandle : Case :=
  { id := "share1-neg-linear-state-holds-its-own-handle", kind := .reject, rule := "SHARE-1",
    views := [.share (table [({ name := "Left", linear := true }, [0, 1, 2, 3, 4]),
                             ({ name := "Shared<Right>", handleTo := some 2 }, [1, 2, 3, 4, 0]),
                             ({ name := "Right", linear := true }, [2, 3, 4, 0, 1]),
                             ({ name := "Shared<Left>", handleTo := some 0 }, [3, 0, 1, 2]),
                             ({ name := "Option<Shared<Left>>", linear := true }, [4, 3, 0, 1, 2])])
      (.typeArg "Shared<Left>" .state [0])] }

/-- `struct Chain<U> { item: U; next: Option<Shared<Chain<U>>>; }` at the
symbolic instance of `keep<U>`, `U` having no bound and so linear. -/
def symbolicOwnHandle : Case :=
  { id := "share1-neg-symbolic-state-holds-its-own-handle", kind := .reject, rule := "SHARE-1",
    views := [.share (table [({ name := "Chain<U>", linear := true }, [0, 1, 2]),
                             ({ name := "U", linear := true }, [1]),
                             ({ name := "Shared<Chain<U>>", handleTo := some 0 }, [2, 0, 1])])
      (.typeArg "Shared<Chain<U>>" .state [0])] }

/-- `shared_new::<Option<WriteFile>>`, a linear state that reaches no handle
to its own type, its handle ending in `shared_close`. -/
def linearStateCloses : Case :=
  { id := "share1-pos-linear-state-parks-a-write-file", kind := .accept,
    views := [.share (table [({ name := "Option<WriteFile>", linear := true }, [0, 1]),
                             ({ name := "WriteFile", linear := true }, [1])])
      (.typeArg "shared_new::<Option<WriteFile>>" .state [0])] }

/-- `frozen_new::<u8>(value: 7_u8)`, read through `inner` with no atomic
statement for the exit status. -/
def frozenRead : Case :=
  { id := "share1-pos-frozen-no-heap-handle", kind := .run,
    views := [.share (table [(u8T, [0])]) (.typeArg "frozen_new::<u8>" .frozen [0]),
              .share (table []) (.frozenPlace "root.inner" .read)],
    program := some (⟨[
      [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "root") (0, 1)),
        fun a => .read (v a "root") (handleOf fun o => .read ⟨.frozen o, []⟩ fun x =>
          match x with
          | .owned (.int _ _ c) => .finish (.ret [(statusOwned c)])
          | _ => .outside "not a u8") ]
    ]⟩, {}) }

/-! ## Atomic statements (SHARE-2) -/

/-- `atomic value = &plain {` on a `u8` local. -/
def targetNotShared : Case :=
  { id := "share-neg-target-not-shared", kind := .reject, rule := "SHARE-2",
    views := [.atomic { location := "atomic value = &plain", handles := [{ kind := .other "plain, a u8" }] }] }

/-- `atomic verdict = &cell {` on a `DecisionCell`. -/
def decisionCellTarget : Case :=
  { id := "decision-cell-neg-atomic-target", kind := .reject, rule := "SHARE-2",
    views := [.atomic { location := "atomic verdict = &cell", handles := [{ kind := .other "cell, a DecisionCell" }] }] }

/-- `pause(cell: move other);`, a waiting call, in the block. -/
def waitingCallInBlock : Case :=
  { id := "share-neg-waiting-call-in-block", kind := .reject, rule := "SHARE-2",
    views := [.atomic { location := "atomic value = &cell", handles := [{ kind := .shared }],
                                   waitingCalls := ["pause"] }] }

/-- `return std::time::sleep_until(…);`, a waiting host call, in the block of
`atomic current = &sequence^ {`, which names no `current` either. -/
def waitingHostCallInBlock : Case :=
  { id := "share2-neg-waiting-host-call-in-atomic", kind := .reject, rule := "SHARE-2",
    views := [.atomic { location := "atomic current = &sequence^", handles := [{ kind := .shared, namesBinding := false }],
                                   waitingCalls := ["std::time::sleep_until"] }] }

/-- `atomic inner = &second {` in the block of `atomic outer = &first {`. -/
def nestedStatement : Case :=
  { id := "share-neg-nested", kind := .reject, rule := "SHARE-2",
    views := [.atomic { location := "atomic outer = &first", handles := [{ kind := .shared }], nested := true }] }

/-- `atomic state = &counter^ {` in `helper`, which does not declare `waits`
and which `outer` calls inside its own atomic statement on the same object. -/
def atomicInPlainFunction : Case :=
  { id := "wait1-neg-atomic-statement-in-plain-function", kind := .reject, rule := "WAIT-1",
    views := [.atomic { location := "atomic state = &counter^", functionWaits := false,
                                   handles := [{ kind := .shared }] }] }

/-- `when claim(value: value)`, whose row writes `value`. -/
def guardWrites : Case :=
  { id := "share-neg-guard-writes", kind := .reject, rule := "SHARE-2",
    views := [.atomic { location := "atomic value = &cell", handles := [{ kind := .shared }],
                                   guardWrites := ["value^"] }] }

/-- `when passed(boxed: &boxed, deadline: deadline)`, reading the clock of a
`Box<WallClock>` and so not repeatable. -/
def guardReadsClock : Case :=
  { id := "share-neg-guard-reads-clock-in-a-box", kind := .reject, rule := "SHARE-2",
    views := [.atomic { location := "atomic g = &state", handles := [{ kind := .shared }],
                                   guardUnrepeatable := ["passed"] }] }

/-- `when is_written(cell: &cell)`, reading a `DecisionCell` and so not
repeatable. -/
def guardReadsCell : Case :=
  { id := "decision-cell-neg-guard-read", kind := .reject, rule := "SHARE-2",
    views := [.atomic { location := "atomic byte = &target", handles := [{ kind := .shared }],
                                   guardUnrepeatable := ["is_written"] }] }

/-- `return map_scan::<u8>(...)` in a function that declares `repeatable`. -/
def repeatableScans : Case :=
  { id := "rep1-neg-scans-a-map", kind := .reject, rule := "REP-1",
    views := [.repeatable { location := "finished", calls := ["map_scan"] }] }

/-- An assignment of a map's entry in a repeatable function. -/
def repeatableWritesEntry : Case :=
  { id := "rep1-neg-assigns-a-map-entry", kind := .reject, rule := "REP-1",
    views := [.repeatable { location := "the entry", entryWrites := ["the map's entry"] }] }

/-- A `Box` parameter left live at the return of a repeatable function. -/
def repeatableReleases : Case :=
  { id := "rep1-neg-an-edge-releases-a-box", kind := .reject, rule := "REP-1",
    views := [.repeatable { location := "the return", releases := ["Box<u64>"] }] }

/-- A `Box`'s content moved out in a repeatable function. -/
def repeatableMovesOut : Case :=
  { id := "rep1-neg-moves-out-of-a-box", kind := .reject, rule := "REP-1",
    views := [.repeatable { location := "the move", boxMoves := ["boxed"] }] }

/-- A loop with no exit in a repeatable function, which does none of these. -/
def repeatableRunsOn : Case :=
  { id := "rep1-pos-may-run-without-end", kind := .accept, views := [.repeatable { location := "the loop" }] }

/-- `set observed^.ready = True();` through a `SharedRead<State>`. -/
def readOnlyFieldWrite : Case :=
  { id := "shared-read-neg-field-write", kind := .reject, rule := "SHARE-2",
    views := [.atomic { location := "atomic observed = &view",
                                   handles := [{ kind := .sharedRead, readOnlyWrites := ["observed^.ready"] }] }] }

/-- `let taken = move observed^;` through a `SharedRead<State>`. -/
def readOnlyConsume : Case :=
  { id := "shared-read-neg-consume", kind := .reject, rule := "SHARE-2",
    views := [.atomic { location := "atomic observed = &view",
                                   handles := [{ kind := .sharedRead, readOnlyWrites := ["observed^"] }] }] }

/-- `atomic a = &first, b = &second {`: two handles. -/
def twoTargets : Case :=
  { id := "share-neg-target-unused", kind := .reject, rule := "SHARE-2",
    views := [.atomic { location := "atomic a = &first, b = &second",
                                   handles := [{ kind := .shared }, { kind := .shared }] }] }

/-- `atomic work = &ready, state = &stop when state^.fired`: one
object beside a cancellation state, whose cell is `yes`. -/
def besideCancellation : Case :=
  { id := "share2-pos-cancellation-guard-gives-a-fact", kind := .accept,
    views := [.atomic { location := "atomic work = &ready, state = &stop",
                                   handles := [{ kind := .shared }, { kind := .sharedRead, settles := true }] }] }

/-- `set state^.fired = True();` through a target on a cancellation state. -/
def cancellationWritten : Case :=
  { id := "share2-neg-cancellation-flag-written", kind := .reject, rule := "SHARE-2",
    views := [.atomic { location := "atomic work = &ready, state = &stop",
                                   handles := [{ kind := .shared },
                                     { kind := .sharedRead, settles := true, readOnlyWrites := ["state^.fired"] }] }] }

/-- `when reached(progress: g, schedule: &schedule)`, repeatable, which
reads the state and `schedule.limit`, not the clock beside it. -/
def guardBesideClock : Case :=
  { id := "share-pos-guard-reads-beside-a-clock", kind := .accept,
    views := [.atomic { location := "atomic g = &state", handles := [{ kind := .shared }] }] }

/-- The starter waits in `atomic value = &cell when value^ != 0_u8` until the
spawned `produce` has stored 9. -/
def guardedConsumer : Case :=
  { id := "share-pos-guard", kind := .run,
    views := [.start { location := "spawn produce", place := .statement, calleeWaits := true },
              .atomic { location := "atomic value = &cell when value^ != 0_u8", handles := [{ kind := .shared }] }],
    program := some (consumer, {}) }

/-! ## Separation certificates (PAR-3) -/

/-- A counted loop over `k` with an empty `apart(i, j) { }`, whose body reads
`order^[k]` into `e` and writes `out^[e]`. -/
def factLoop : CertifiedLoop Path' :=
  { iteration := { accesses := [rd ["order", "k"], wr ["out", "e"]] }, steps := [],
    location := "apart(i, j)" }

/-- The requirement only bounds `pos` from above, so the derivation does not
prove that two iterations write two slots. -/
def factDoesNotSeparate : Case :=
  { id := "range5-neg-fact-does-not-separate", kind := .reject, rule := "PAR-3",
    views := [.certificate (pathJudges) factLoop] }

/-- The same loop also calls `bump(part: out)`, whose row writes the whole
run; the requirement `pos^[order^[k]] == k` separates the slots. -/
def unplacedCall : Case :=
  { id := "range5-neg-unplaced-call", kind := .reject, rule := "PAR-3",
    views := [.certificate (pathJudges [(["out", "e"], ["out", "e"])])
      { iteration := { accesses := [rd ["order", "k"], wr ["out", "e"], wr ["out"]] }, steps := [],
        location := "apart(i, j)" }] }

/-- An empty certificate over a body that writes `out^[k]` and calls a pure
`ignore`, which accesses nothing. -/
def unaccessedArgument : Case :=
  { id := "range5-pos-unaccessed-reference-argument", kind := .accept,
    views := [.certificate (pathJudges [(["out", "k"], ["out", "k"])])
      { iteration := { accesses := [wr ["out", "k"]] }, steps := [], location := "apart(i, j)" }] }

/-- Every transcribed case. -/
def all : List Case :=
  [ calleeDoesNotWait, destructuringLet, spawnInClause, referenceParameter, discardedWithoutDrop,
    spawnStatement, spawnLet, joinBeforeUse,
    frozenDecisionCell, frozenSharedPart, frozenGenericPart, frozenMoveInner, linearOwnHandle,
    symbolicOwnHandle, linearStateCloses, frozenRead,
    targetNotShared, decisionCellTarget, waitingCallInBlock, waitingHostCallInBlock, nestedStatement,
    atomicInPlainFunction,
    guardWrites,
    guardReadsClock, guardReadsCell, repeatableScans, repeatableWritesEntry, repeatableReleases,
    repeatableMovesOut, repeatableRunsOn, readOnlyFieldWrite, readOnlyConsume, twoTargets, besideCancellation,
    cancellationWritten, guardBesideClock,
    guardedConsumer,
    factDoesNotSeparate, unplacedCall, unaccessedArgument ]

end Probe.Cases
