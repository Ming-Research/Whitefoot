import Fixtures.OwnershipStrands
import Fixtures.OwnershipCounterexamples

/-!
# Steps that call the host, take an input or end the execution (#1876)

Chapter 7's realization admits a host call, waiting or not, at a call and at
an in-place update, an input, and an end of the execution by a host call
(`controlMatches`). A host function is a body with a signature and no node,
so the judgment reads a call of one as it reads any call.

The first part runs programs that take each of these steps, unpatched: every
step realizes its node, every frame agrees with the analysis at every machine,
a strand that waits on the host included, and the run ends. Expected results
are the draft's: the host's outcome goes to the call's binding or to the
update's target [HOST-2, OP-12], the host writes the places the row's `writes`
entries name [EFF-1, HOST-2], an input goes to its binding [EXEC-7], and an
end by a host call runs no release [EXEC-5].

The second part changes one thing in a step, a declaration or what the host
gives, and lists the checks that refuse it (`firstRefusal`). The third has the
values with a handle, which only the premise of the statements that count
handles refuses (`HostValuesHoldNoHandle`). The last shows that the machine
does stop where a value of the host's has no place to go, so that
`HostStopsExcluded` speaks of a stop that exists.
-/

namespace OwnHost

open Kernel OwnFixture OwnCounter

/-- The host gives 3 as every outcome and 5 as every input, and writes 9 at
the first place a call lets it write. -/
def nine : Env :=
  { inputs := { hostOutcome := fun _ _ => .owned (u 3), hostWrites := fun _ _ => [.owned (u 9)],
                inputValue := fun _ _ => .owned (u 5) } }

/-- The same with another outcome. -/
def giving (v : Owned) : Env := { inputs := { nine.inputs with hostOutcome := fun _ _ => .owned v } }

/-- `fn read(target: &u64) -> u64 writes(target)`, a host function. -/
def reads (waits : Bool) : Body T :=
  { params := [("target", "u64", .ref)], row := [rowWrites "target"], result := some "u64",
    host := some ⟨"read", waits⟩ }

/-- `fn instant_after(at: u64, n: u64) -> u64`, a host function. -/
def after (waits : Bool) : Body T :=
  { params := [("at", "u64", .own), ("n", "u64", .own)], result := some "u64", host := some ⟨"after", waits⟩ }

/-- `fn exit_now(code: u8) -> unit`, which waits, a host function. -/
def exits (waits : Bool := true) : Body T :=
  { params := [("code", "u8", .own)], result := some "unit", host := some ⟨"exit_now", waits⟩ }

/-! ## Accepted programs -/

/-- `let got = read(&out);`, where `got` and `other` hold values before it. -/
def calls (waits : Bool) : Lowered := { prog := [
  { result := some "Status",
    locals := [("out", "u64", .own), ("got", "u64", .own), ("other", "u64", .own)],
    nodes := [
      nd [.init "out" (.leaf (lit (u 0)))] [1],
      nd [.init "got" (.leaf (lit (u 0)))] [2],
      nd [.init "other" (.leaf (lit (u 0)))] [3],
      nd [.call 1 [.ref (B "out")] [B "out"] (some "got") false] [4],
      nd [.scopeExit [["out", "got", "other"]]] [5],
      nd [retStatus 0] []] },
  reads waits] }

/-- A started context runs while the root context waits on the host: its first
step calls the host too, and the interpreter takes the steps with an effect in
the order of the contexts, so the root context is waiting by then. -/
def callsBeside : Lowered := { prog := [
  { result := some "Status",
    locals := [("out", "u64", .own), ("got", "u64", .own)],
    nodes := [
      nd [.init "out" (.leaf (lit (u 0)))] [1],
      nd [.start 2 [lit (u 1)] none] [2],
      nd [.call 1 [.ref (B "out")] [B "out"] (some "got") false] [3],
      nd [.scopeExit [["out", "got"]]] [4],
      nd [.join] [5],
      nd [retStatus 0] []] },
  reads true,
  { params := [("n", "u64", .own)], locals := [("a", "u64", .own), ("b", "u64", .own)], result := some "u64",
    nodes := [
      nd [.call 3 [.own (lit (u 1)), .own (lit (u 2))] [] (some "a") false] [1],
      nd [.init "b" (.leaf (bare (B "a")))] [2],
      nd [.scopeExit [["a", "b"]]] [3],
      nd [.ret (some (.leaf (bare (B "n")))) none] []] },
  after false] }

/-- A host call in the body of a loop, which runs twice. -/
def callsInLoop (waits : Bool) : Lowered := { prog := [
  { result := some "Status",
    locals := [("out", "u64", .own), ("i", "u64", .own), ("more", "bool", .own), ("again", "bool", .own),
      ("got", "u64", .own)],
    nodes := [
      nd [.init "out" (.leaf (lit (u 0)))] [1],
      nd [.init "i" (.leaf (lit (u 0)))] [2],
      nd [.init "more" (.leaf (lit (bool true)))] [3],
      nd [.init "again" (.leaf (lit (bool true)))] [4],
      nd [.branch (B "more")] [5, 7] none (some "i"),
      nd [.call 1 [.ref (B "out")] [B "out"] (some "got") false] [6],
      nd [.assign (B "more") (.leaf (bare (B "again"))), .assign (B "again") (.leaf (lit (bool false))),
        .scopeExit [["got"]]] [] (some 4),
      nd [.scopeExit [["out", "i", "more", "again"]]] [8],
      nd [retStatus 0] []] },
  reads waits] }

/-- `set t = after(t, 1);` -/
def updates (waits : Bool) : Lowered := { prog := [
  { result := some "Status",
    locals := [("t", "u64", .own), ("other", "u64", .own)],
    nodes := [
      nd [.init "t" (.leaf (lit (u 7)))] [1],
      nd [.init "other" (.leaf (lit (u 0)))] [2],
      nd [.update (B "t") 1 [.own (lit (u 1))] []] [3],
      nd [.scopeExit [["t", "other"]]] [4],
      nd [retStatus 0] []] },
  after waits] }

/-- The same through a reference parameter, whose referent the caller
owns. -/
def updatesThrough (waits : Bool) : Lowered := { prog := [
  { result := some "Status",
    locals := [("t", "u64", .own)],
    nodes := [
      nd [.init "t" (.leaf (lit (u 7)))] [1],
      nd [.call 1 [.ref (B "t")] [B "t"] none false] [2],
      nd [.scopeExit [["t"]]] [3],
      nd [retStatus 0] []] },
  { params := [("p", "u64", .ref)], row := [rowWrites "p"], result := some "unit",
    nodes := [nd [.update (via "p") 2 [.own (lit (u 1))] []] [1], nd [retUnit] []] },
  after waits] }

/-- An update by a host function that also writes another place. -/
def updatesBeside (waits : Bool) : Lowered := { prog := [
  { result := some "Status",
    locals := [("t", "u64", .own), ("out", "u64", .own)],
    nodes := [
      nd [.init "t" (.leaf (lit (u 7)))] [1],
      nd [.init "out" (.leaf (lit (u 0)))] [2],
      nd [.update (B "t") 1 [.ref (B "out")] [B "out"]] [3],
      nd [.scopeExit [["t", "out"]]] [4],
      nd [retStatus 0] []] },
  { params := [("at", "u64", .own), ("target", "u64", .ref)], row := [rowWrites "target"], result := some "u64",
    host := some ⟨"after", waits⟩ }] }

/-- A host call whose outcome owns an allocation, which the scope exit
frees. -/
def callsForBox (waits : Bool) : Lowered := { prog := [
  { result := some "Status",
    locals := [("got", "Box<u64>", .own)],
    nodes := [
      nd [.call 1 [] [] (some "got") false] [1],
      nd [.scopeExit [["got"]]] [2],
      nd [retStatus 0] []] },
  { result := some "Box<u64>", host := some ⟨"make", waits⟩ }] }

/-- An input, then a read of its binding, of type `t`, which holds a value
before the input where `held` gives one. -/
def takesInput (t : T := "u64") (held : Option Owned := none) : Lowered := { prog := [
  { result := some "Status",
    locals := [("w", "u64", .own), ("x", t, .own)],
    nodes := [
      (match held with
       | some v => nd [.init "x" (.leaf (lit v))] [1]
       | none => nd [.init "w" (.leaf (lit (u 0)))] [1]),
      nd [.input "x" t] [2],
      nd [.scopeExit [if held.isSome then ["x"] else ["w", "x"]]] [3],
      nd [retStatus 0] []] }] }

/-- An input to a binding that holds a value of its primitive type, so that
the input's place is all a changed one gets wrong. -/
def takesHeld : Lowered := takesInput "u64" (some (u 1))

/-- An input whose value the next statement reads. -/
def usesInput : Lowered := { prog := [
  { result := some "Status",
    locals := [("x", "u64", .own), ("y", "u64", .own)],
    nodes := [
      nd [.input "x" "u64"] [1],
      nd [.init "y" (.leaf (bare (B "x")))] [2],
      nd [.scopeExit [["x", "y"]]] [3],
      nd [retStatus 0] []] }] }

/-- A host call ends the execution with status 4 while a binding holds a
handle. -/
def ends (waits : Bool := true) : Lowered := { prog := [
  { result := some "Status",
    locals := [("h", "Shared", .own)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 1))) "u64"] [1],
      nd [.call 1 [.own (lit (.int 8 false 4))] [] none false] [2],
      nd [.scopeExit [["h"]]] [3],
      nd [retStatus 0] []] },
  exits waits] }

/-- `let done = exit_now(4);`, whose binding the next statement reads. -/
def endsBound : Lowered := { prog := [
  { result := some "Status",
    locals := [("done", "unit", .own), ("again", "unit", .own)],
    nodes := [
      nd [.call 1 [.own (lit (.int 8 false 4))] [] (some "done") false] [1],
      nd [.init "again" (.leaf (bare (B "done")))] [2],
      nd [.scopeExit [["done", "again"]]] [3],
      nd [retStatus 0] []] },
  exits] }

/-- What a run lacks: a premise the program misses, a finding, its end with
the status given, or `ReleasedExactlyOnce`'s conclusions. -/
def lacks (L : Lowered) (env : Env) (code : Nat) : List String :=
  let r := checkRun L 200 cells env
  (if judgedPremisesHold L then [] else ["the judgment"]) ++ premisesMissed L ++
    (if programReleasesOwners cells L.pr L.prog then [] else ["programReleasesOwners"]) ++
    (r.findings.take 4).map (fun (k, w) => s!"{k} at {w}") ++
    (if r.exit == some code then [] else [s!"exit {r.exit}"]) ++ (if r.releasedOnce then [] else ["releasedOnce"])

def accepts : List (String × Lowered × Env × Nat) :=
  [true, false].flatMap (fun waits =>
    [(s!"a call, waits {waits}", calls waits, nine, 0),
     (s!"a call in a loop, waits {waits}", callsInLoop waits, nine, 0),
     (s!"an update, waits {waits}", updates waits, nine, 0),
     (s!"an update through a parameter, waits {waits}", updatesThrough waits, nine, 0),
     (s!"an update beside a write, waits {waits}", updatesBeside waits, nine, 0),
     (s!"a call for a box, waits {waits}", callsForBox waits, giving (boxed (u 3)), 0)]) ++
  [("a call beside a started context", callsBeside, nine, 0), ("an input", takesInput, nine, 0),
   ("an input read", usesInput, nine, 0), ("an end", ends, nine, 4),
   ("an end that binds its result", endsBound, nine, 4)]

#eval expectNone "programs with host steps" <| accepts.filterMap fun (n, L, env, code) =>
  match lacks L env code with
  | [] => none
  | ls => some s!"{n}: {ls}"

/-- What the root activation's bindings hold where the run is first at a
point. -/
def heldAt (L : Lowered) (pt : Pt) (xs : List String) : List (Option Nat) :=
  let m := (checkRunUntil L (· == pt) 200 nine).machine
  xs.map fun x => (m.store.root? (.binding ([], 0) x)).map natOf

-- The outcome, the host's write and the input are where the draft puts them.
#eval expectEq "a call's outcome and write" ([true, false].map fun w => heldAt (calls w) (0, 4) ["out", "got", "other"])
  [[some 9, some 3, some 0], [some 9, some 3, some 0]]
#eval expectEq "an update's outcome" ([true, false].map fun w => heldAt (updates w) (0, 3) ["t", "other"])
  [[some 3, some 0], [some 3, some 0]]
#eval expectEq "an update's outcome below a parameter"
  ([true, false].map fun w => heldAt (updatesThrough w) (0, 2) ["t"])
  [[some 3], [some 3]]
#eval expectEq "an update's outcome and write" ([true, false].map fun w => heldAt (updatesBeside w) (0, 3) ["t", "out"])
  [[some 3, some 9], [some 3, some 9]]
#eval expectEq "an input's value" (heldAt usesInput (0, 2) ["x", "y"]) [some 5, some 5]

/-- The strands that take a step while the root context waits for an
outcome the host has not produced. -/
def stepsWhileWaiting (L : Lowered) (env : Env) : Nat → Machine Pt → List StrandId
  | 0, _ => []
  | n + 1, m =>
    let waits := (m.strand? []).any fun st => st.mode matches .host _ _ _ _ none
    let now := if waits then
        (m.strands.filter fun st => (stepBy L env m st.id).isSome).map (·.id)
      else []
    now ++ ((pick L env m).map (stepsWhileWaiting L env n)).getD []

-- The started context does step while the root context waits.
#guard (stepsWhileWaiting callsBeside nine 60 (Machine.start callsBeside)).contains [0]

-- The end leaves its handle, and the statement on handles leaves such an end
-- out.
#guard
  let t := (checkRun ends 200 cells nine).machine.trace
  (handlesGiven t ([], 0), handlesEnded t ([], 0), endsByHost t) == (1, 0, true)

/-! ## The checks that refuse a step -/

/-- The checks of a step that fail: its node's accesses, its control
(`controlMatches`), what a call passes and lets the host write
(`callArgsMatch`), what the row leaves, the values the environment gives
(`HostValuesFit`), and the premise on handles (`HostValuesHoldNoHandle`),
which is no part of the relation. -/
def refusals (L : Lowered) (env : Env) (vals : Vals) (m : Machine Pt) (st : Strand Pt) (f : Frame Pt) :
    List String :=
  let val := valOf vals f.act
  let before := rowStoreBefore L m st f
  let (fn, j) := f.point
  let res := execRow st.reach (L.rowAt f.point f.act) m.store []
  match nodeAt? cells L.prog L.pr fn j, res with
  | none, _ => ["no node"]
  | _, .stuck why => [why]
  | some (c, st0, node), .ok store evs ctl =>
    let accs := RowEvent.accesses evs
    let root := stackRootTy L.prog (fun p : Pt => some p) st.frames
    let checks : List (String × Bool) :=
      [("accesses", accessesHeld c val m.store before root f.act evs (nodeAccesses (keyWidths val) c st0 node.evs) &&
          accessesMatch c.tc val m.store before f.act ctl.pendingDest accs (nodeAccesses (keyWidths val) c st0 node.evs)),
       ("control", controlMatches c fn L.prog (fun p : Pt => some p) val st0 node.evs store f.act ctl),
       ("arguments", callArgsMatch c L.prog val store f.act st0 node.evs evs ctl),
       ("results", openStateFit c m.store store f.act node ctl &&
          fitsAfter c store f.act st0 node.evs ctl.pendingDest &&
          pendingFit c store st0 node.evs ctl.pendingDest && writesMatchSources (keyWidths val) c before accs st0 node.evs ctl),
       ("values", controlValuesFit env c val L.prog node store m f ctl),
       ("handles", (ctl.hostHandles env f.origin (m.counts f.origin) store).isEmpty)]
    let failing := checks.filterMap fun (n, ok) => if ok then none else some n
    let realized := stepRealizes cells val L.prog (fun p : Pt => some p) L.pr fn j m.store f.act before st.frames res
    if realized || failing.any (["accesses", "control", "arguments", "results"].contains ·) then failing
    else "another check" :: failing

/-- The checks that fail at the first machine of a run where one does. -/
def refusedFrom (L : Lowered) (env : Env) : Nat → Vals → Machine Pt → List String
  | 0, _, _ => []
  | n + 1, vals, m =>
    if m.ended.isSome then [] else
    let now := stepVals L m vals
    let failing := m.strands.flatMap fun st =>
      match st.mode, st.pending, st.frames with
      | .run, [], f :: _ => if st.completed then [] else refusals L env now m st f
      | _, _, _ => []
    if failing.isEmpty then ((pick L env m).map (refusedFrom L env n now)).getD [] else failing

/-- `refusedFrom` the start. -/
def firstRefusal (L : Lowered) (env : Env) : List String := refusedFrom L env 60 [] (Machine.start L)

/-- A place of the root activation. -/
def at0 (x : String) : Place := Place.binding ([], 0) x

/-- A place that nothing holds. -/
def nowhere : Place := ⟨.binding ([], 0) "out", [7]⟩

/-- The host call of `calls` at its node, changed. -/
def callWith (waits : Bool) (g : Control Pt → Control Pt) : Lowered := patched (calls waits) (0, 3) g

def renamed : Control Pt → Control Pt
  | .host _ as w d ws n => .host "write" as w d ws n
  | .endExecution _ as s d => .endExecution "abort" as s d
  | c => c

def waitsOtherwise : Control Pt → Control Pt
  | .host fn as w d ws n => .host fn as (!w) d ws n
  | c => c

def writesTo (f : List Place → List Place) : Control Pt → Control Pt
  | .host fn as w d ws n => .host fn as w d (f ws) n
  | c => c

def resultTo (q : Place) : Control Pt → Control Pt
  | .host fn as w _ ws n => .host fn as w q ws n
  | .input _ n => .input q n
  | .endExecution fn as s _ => .endExecution fn as s (some q)
  | c => c

/-- An end that names no place for its result. -/
def resultless : Control Pt → Control Pt
  | .endExecution fn as s _ => .endExecution fn as s
  | c => c

/-- The host call as an ordinary call that enters the host function. -/
def entered : Control Pt → Control Pt
  | .host _ _ _ d _ n =>
    .call (1, 0) (bindingsOf (some (reads true)) [.ref (at0 "out")]) [d] n
  | c => c

/-- An ordinary call as a host call of the same arguments. -/
def called : Control Pt → Control Pt
  | .call _ _ [d] n => .host "read" [] true d [at0 "out"] n
  | c => c

/-- `calls` with a body in place of the host function. -/
def ordinary : Lowered :=
  { prog := (calls true).prog.take 1 ++
      [{ reads true with host := none, nodes := [nd [.ret (some (.leaf (lit (u 3)))) none] []] }] }

/-- Each wrong step with the environment it runs under and the checks that
refuse it. A step's place for the result is read by `controlMatches`, and an
update's by the match of its arguments too, which compares it with the place
the update took its value from [OP-12]. -/
def wrong : List (String × Lowered × Env × List String) :=
  [("another name", callWith true renamed, nine, ["control"]),
   ("a waiting function that does not wait", callWith true waitsOtherwise, nine, ["control"]),
   ("a function that does not wait and waits", callWith false waitsOtherwise, nine, ["control"]),
   ("a call's result to another binding", callWith true (resultTo (at0 "other")), nine, ["control"]),
   ("an update's result to another binding", patched (updates true) (0, 2) (resultTo (at0 "other")), nine,
     ["control", "arguments"]),
   ("a write left out", callWith true (writesTo fun _ => []), nine, ["arguments"]),
   ("a write the row does not name", callWith true (writesTo (· ++ [at0 "other"])), nine, ["arguments"]),
   ("a write to another place", callWith true (writesTo fun _ => [at0 "other"]), nine, ["arguments"]),
   ("an ordinary call of a host function", callWith true entered, nine, ["arguments"]),
   ("a host call of an ordinary function", patched ordinary (0, 3) called, nine, ["control"]),
   ("an end by a function that does not wait", ends false, nine, ["control"]),
   ("an end by another function", patched ends (0, 1) renamed, nine, ["control"]),
   ("an end whose result goes to another binding", patched endsBound (0, 0) (resultTo (at0 "again")), nine,
     ["control", "results"]),
   ("an end that leaves its binding out", patched endsBound (0, 0) resultless, nine, ["control", "results"]),
   ("an end that names a binding the call does not", patched ends (0, 1) (resultTo (at0 "h")), nine, ["control"]),
   ("an outcome of another type", calls true, giving (boxed (u 3)), ["values"]),
   ("an outcome of another type, at once", calls false, giving (boxed (u 3)), ["values"]),
   ("a write of another type", calls true,
     { inputs := { nine.inputs with hostWrites := fun _ _ => [.owned (boxed (u 9))] } }, ["values"]),
   ("an input of another type", takesInput, { inputs := { inputValue := fun _ _ => .owned (boxed (u 5)) } },
     ["values"]),
   ("an input to another binding", patched takesHeld (0, 1) (resultTo (at0 "w")), nine, ["control"])]

#eval expectNone "wrong host steps" <| wrong.filterMap fun (n, L, env, checks) =>
  let found := firstRefusal L env
  if premisesHold L && found == checks then none
  else some s!"{n}: premises {premisesHold L}, refused by {found}, expected {checks}"

-- The contrast: no check refuses a step of an accepted program.
#eval expectNone "accepted programs refused" <| accepts.filterMap fun (n, L, env, _) =>
  match firstRefusal L env with
  | [] => none
  | checks => some s!"{n}: {checks}"

/-! ## Declarations the program's form refuses -/

/-- The parts of a program's form, by name (`programFormed`). -/
def formMissed (L : Lowered) : List String :=
  [("nodes", programNodesFormed cells L.pr L.prog), ("edges", L.prog.all (·.edgesFormed)),
   ("scopes", scopesClosed cells L.pr L.prog), ("results", resultsLandDead cells L.pr L.prog),
   ("rows", rowsOnRefParams L.prog), ("atomics", L.prog.all (·.atomicsFormed)),
   ("hosts", hostsFormed L.prog)].filterMap fun (n, ok) => if ok then none else some n

/-- A start of `after`, which takes values alone and does not wait, so the
draft refuses it [WAIT-3], as `hostsFormed` does. -/
def startsHost (host : Bool) : Lowered := { prog := [
  { result := some "Status",
    nodes := [nd [.start 1 [lit (u 1), lit (u 2)] none] [1], nd [.join] [2], nd [retStatus 0] []] },
  if host then after false else
    { after false with host := none, nodes := [nd [.ret (some (.leaf (bare (B "n")))) none] []] }] }

/-- `calls` with the host function's declaration changed. -/
def declaring (g : Body T → Body T) : Lowered := { prog := (calls true).prog.take 1 ++ [g (reads true)] }

#eval expectEq "the forms refused"
  [formMissed (takesInput "Box<u64>" (some (boxed (u 1)))), formMissed (takesInput "Box<u64>"),
   formMissed (startsHost true), formMissed (startsHost false),
   formMissed (declaring fun b => { b with nodes := [nd [.ret (some (.leaf (lit (u 3)))) none] []] }),
   formMissed (declaring id)]
  [["results"], [], ["hosts"], [], ["hosts"], []]

/-! ## Values with a handle -/

/-- A host call whose outcome is a handle, beside a binding that holds a
handle of the same object. -/
def takesHandle : Lowered := { prog := [
  { result := some "Status",
    locals := [("h", "Shared", .own), ("got", "Shared", .own)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 1))) "u64"] [1],
      nd [.call 1 [] [] (some "got") false] [2],
      nd [.scopeExit [["h", "got"]]] [3],
      nd [retStatus 0] []] },
  { result := some "Shared", host := some ⟨"watch", true⟩ }] }

/-- A host call that keeps the handle it is passed. -/
def givesHandle : Lowered := { prog := [
  { result := some "Status",
    locals := [("h", "Shared", .own), ("got", "u64", .own)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 1))) "u64"] [1],
      nd [.call 1 [.own (mv (B "h"))] [] (some "got") false] [2],
      nd [.scopeExit [["h", "got"]]] [3],
      nd [retStatus 0] []] },
  { params := [("h", "Shared", .own)], result := some "u64", host := some ⟨"close", true⟩ }] }

/-- `takesHandle` with a cancellation watch, a struct that holds the handle, as
the outcome. -/
def takesWatch : Lowered := { prog := [
  { result := some "Status",
    locals := [("h", "Shared<CancelState>", .own), ("got", "CancelWatch", .own)],
    nodes := [
      nd [.share "h" (.agg false 0 [lit (bool false)]) "CancelState"] [1],
      nd [.call 1 [] [] (some "got") false] [2],
      nd [.scopeExit [["h", "got"]]] [3],
      nd [retStatus 0] []] },
  { result := some "CancelWatch", host := some ⟨"watch", true⟩ }] }

/-- Why the strands of a run's last machine take no further step: the reason
one is stuck for, or that its host call has no outcome. -/
def atRest (L : Lowered) (env : Env) : List String :=
  let m := (checkRun L 200 cells env).machine
  m.strands.filterMap fun st =>
    match stepStrand L env m st.id with
    | .stop (.stuck why) => some why
    | _ => if st.mode matches .host _ _ _ _ none then some "no outcome" else none

-- Each meets every premise of the relation and fails only the premise on
-- handles.
#eval expectEq "values with a handle"
  ([(takesHandle, giving (.handle ([], 0))), (takesWatch, giving (.agg false 0 (Parts.ofList [some (.handle ([], 0))]))),
    (givesHandle, nine)].map fun (L, env) => (premisesHold L, firstRefusal L env))
  [(true, ["handles"]), (true, ["handles"]), (true, ["handles"])]

-- Without that premise the count is wrong: the handle the host made has no
-- end left to it, and the one it kept is never ended though the entry returns.
#eval expectEq "the handle the host made" (atRest takesHandle (giving (.handle ([], 0))))
  ["the end of a handle of an object that has none"]
#eval expectEq "the handle the host kept"
  (let r := checkRun givesHandle 200 cells nine
   (r.exit, handlesGiven r.machine.trace ([], 0), handlesEnded r.machine.trace ([], 0), r.releasedOnce))
  (some 0, 1, 0, false)

/-! ## A value of the host's with no place to go -/

/-- Codes whose host value goes to a place that does not exist, with why the
run rests there and the checks that refuse the step. -/
def misplaced : List (String × Lowered × List String × List String) :=
  [("an input", patched takesHeld (0, 1) (resultTo nowhere), [whyWriteUndefined], ["control"]),
   ("a write of a call that does not wait", callWith false (writesTo fun _ => [nowhere]), [whyWriteUndefined],
     ["arguments"]),
   ("the outcome of a call that does not wait", callWith false (resultTo nowhere), [whyWriteUndefined], ["control"]),
   ("the outcome of a waiting call", callWith true (resultTo nowhere), [whyWriteUndefined], ["control"]),
   ("a write of a waiting call", callWith true (writesTo fun _ => [nowhere]), ["no outcome"], ["arguments"])]

#eval expectNone "misplaced values" <| misplaced.filterMap fun (n, L, rests, checks) =>
  let found := (atRest L nine, firstRefusal L nine)
  if found == (rests, checks) then none else some s!"{n}: {found}, expected {(rests, checks)}"

-- At the places the lowering names, each of these runs goes on.
#guard [takesInput, calls false, calls true].all fun L => (atRest L nine).isEmpty

end OwnHost
