import Fixtures.OwnershipHostTesting
import Fixtures.OwnershipStopsTesting

/-!
# Host steps at the shapes of appendix B's functions (#1876)

Tests of chapter 7's realization beside `OwnershipHostTesting.lean`, from the
draft alone. [HOST-3] has a host function called by the ordinary call rules
through its declared boundary, so a program whose host function is replaced by
an ordinary one of the same signature is the reference: where the relation
admits the second it admits the first. The signatures are the kinds appendix B
declares: a slice the host writes (`read_next`), several written parameters
and owned ones between them (`read_next`), an exit through a capability
(`exit_now`), and a call that does not wait within an atomic statement
[SHARE-2]. The updates are those [OP-12] admits: a target that is consumed, an
element, and the state of an object.
-/

namespace OwnHostCorners

open Kernel OwnFixture OwnCounter OwnHost

def byte (n : Nat) : Owned := .int 8 false n

/-- A value of a fieldless opaque struct, as each host handle is. -/
def opaqueValue : Owned := .agg false 0 .nil

def none64 : Owned := .agg false 0 .nil
def some64 (n : Nat) : Owned := .agg false 1 (.full (u n) .nil)

/-- The host gives `out` as every outcome and input and writes `ws`. -/
def gives (out : Owned) (ws : List Owned := []) : Env :=
  { inputs := { hostOutcome := fun _ _ => .owned out, hostWrites := fun _ _ => ws.map .owned,
                inputValue := fun _ _ => .owned out } }

/-! ## Slices and several parameters -/

/-- `fn fill(into: &[u8]) -> u64 writes(into)` -/
def fill (waits : Bool) : Body T :=
  { params := [("into", "Range<u8>", .ref)], row := [rowWrites "into"], result := some "u64",
    host := some ⟨"fill", waits⟩ }

/-- `let got = fill(&values[lo..hi]);` over four zero bytes. -/
def fills (lo hi : Nat) (waits : Bool) : Lowered :=
  let r := at_ "values" [.range "Array<u8>" lo hi]
  { prog := [
      { result := some "Status",
        locals := [("values", "Array<u8>", .own), ("got", "u64", .own)],
        nodes := [
          nd [.init "values" (.leaf (lit (full (List.replicate 4 (byte 0)))))] [1],
          nd [.call 1 [.ref r] [r] (some "got") false] [2],
          nd [.scopeExit [["values", "got"]]] [3],
          nd [retStatus 0] []] },
      fill waits],
    facts := [(0, .le lo hi), (0, .leLen hi (B "values"))] }

/-- The same through a reference variable that holds the slice. -/
def fillsView (waits : Bool) : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("values", "Array<u8>", .own), ("part", "Range<u8>", .ref), ("got", "u64", .own)],
        nodes := [
          nd [.init "values" (.leaf (lit (full (List.replicate 4 (byte 0)))))] [1],
          nd [.formRange "part" (B "values") 1 3] [2],
          nd [.call 1 [.ref (via "part")] [via "part"] (some "got") false] [3],
          nd [.scopeExit [["values", "part", "got"]]] [4],
          nd [retStatus 0] []] },
      fill waits],
    facts := [(0, .le 1 3), (0, .leLen 3 (B "values"))] }

/-- The same by a function that passes on its own slice parameter, whose
caller waits below it. -/
def fillsThrough (waits : Bool) : Lowered :=
  let r := at_ "values" [.range "Array<u8>" 1 3]
  { prog := [
      { result := some "Status",
        locals := [("values", "Array<u8>", .own), ("got", "u64", .own)],
        nodes := [
          nd [.init "values" (.leaf (lit (full (List.replicate 4 (byte 0)))))] [1],
          nd [.call 1 [.ref r] [r] (some "got") false] [2],
          nd [.scopeExit [["values", "got"]]] [3],
          nd [retStatus 0] []] },
      { params := [("bytes", "Range<u8>", .ref)], locals := [("n", "u64", .own)], result := some "u64",
        row := [rowWrites "bytes"],
        nodes := [
          nd [.call 2 [.ref (via "bytes")] [via "bytes"] (some "n") false] [1],
          nd [.ret (some (.leaf (bare (B "n")))) none] []] },
      fill waits],
    facts := [(0, .le 1 3), (0, .leLen 3 (B "values"))] }

/-- `let got = both(&pair.0, &pair.1);`, which writes both fields. -/
def writesFields (waits : Bool) : Lowered := { prog := [
  { result := some "Status",
    locals := [("pair", "Pair", .own), ("got", "u64", .own)],
    nodes := [
      nd [.init "pair" (.leaf (lit (strct [u 0, u 0])))] [1],
      nd [.call 1 [.ref (at_ "pair" [.field 0]), .ref (at_ "pair" [.field 1])]
        [at_ "pair" [.field 0], at_ "pair" [.field 1]] (some "got") false] [2],
      nd [.scopeExit [["pair", "got"]]] [3],
      nd [retStatus 0] []] },
  { params := [("p", "u64", .ref), ("q", "u64", .ref)], row := [rowWrites "p", rowWrites "q"], result := some "u64",
    host := some ⟨"both", waits⟩ }] }

/-- `read_next(factory: &HandleFactory, input: &InputStream,
destination: &[u8], start: u64, deadline: Option<..>, cancel: &CancelWatch)
-> Result<..> reads(cancel), writes(factory), writes(input),
writes(destination)`: owned arguments stand between references. The watch is a
struct that holds a handle, and the host is passed a path to it. -/
def readsNext (waits : Bool) : Lowered :=
  let r := at_ "values" [.range "Array<u8>" 0 2]
  { prog := [
      { result := some "Status",
        locals := [("factory", "HandleFactory", .own), ("input", "InputStream", .own),
          ("state", "Shared<CancelState>", .own), ("view", "SharedRead<CancelState>", .own),
          ("cancel", "CancelWatch", .own), ("values", "Array<u8>", .own), ("got", "Opt<u64>", .own)],
        nodes := [
          nd [.init "factory" (.leaf (lit opaqueValue)), .init "input" (.leaf (lit opaqueValue)),
            .init "values" (.leaf (lit (full (List.replicate 2 (byte 0)))))] [1],
          nd [.share "state" (.agg false 0 [lit (bool false)]) "CancelState"] [2],
          nd [.handle "view" (B "state")] [3],
          nd [.init "cancel" (.agg false 0 [mv (B "view")])] [4],
          nd [.call 1 [.ref (B "factory"), .ref (B "input"), .ref r, .own (lit (u 0)), .own (lit none64),
            .ref (B "cancel")] [B "factory", B "input", r] (some "got") false] [5],
          nd [.scopeExit [["factory", "input", "state", "cancel", "values", "got"]]] [6],
          nd [retStatus 0] []] },
      { params := [("factory", "HandleFactory", .ref), ("input", "InputStream", .ref),
          ("destination", "Range<u8>", .ref), ("start", "u64", .own), ("deadline", "Opt<u64>", .own),
          ("cancel", "CancelWatch", .ref)],
        row := [rowReads "cancel", rowWrites "factory", rowWrites "input", rowWrites "destination"],
        result := some "Opt<u64>", host := some ⟨"read_next", waits⟩ }],
    facts := [(0, .le 0 2), (0, .leLen 2 (B "values"))] }

/-! ## In-place updates -/

/-- `fn swap_box(old: Box<u64>) -> Box<u64>` -/
def swapsBox (waits : Bool) : Body T :=
  { params := [("old", "Box<u64>", .own)], result := some "Box<u64>", host := some ⟨"swap_box", waits⟩ }

/-- `set t = swap_box(move t);`, which consumes its target. -/
def updatesBox (waits : Bool) : Lowered := { prog := [
  { result := some "Status",
    locals := [("t", "Box<u64>", .own)],
    nodes := [
      nd [.init "t" (.leaf (lit (boxed (u 7))))] [1],
      nd [.update (B "t") 1 [] []] [2],
      nd [.scopeExit [["t"]]] [3],
      nd [retStatus 0] []] },
  swapsBox waits] }

/-- The same through a reference parameter: the hole lies in the caller's
binding while the host call waits. -/
def updatesBoxThrough (waits : Bool) : Lowered := { prog := [
  { result := some "Status",
    locals := [("t", "Box<u64>", .own)],
    nodes := [
      nd [.init "t" (.leaf (lit (boxed (u 7))))] [1],
      nd [.call 1 [.ref (B "t")] [B "t"] none false] [2],
      nd [.scopeExit [["t"]]] [3],
      nd [retStatus 0] []] },
  { params := [("p", "Box<u64>", .ref)], row := [rowWrites "p"], result := some "unit",
    nodes := [nd [.update (via "p") 2 [] []] [1], nd [retUnit] []] },
  swapsBox waits] }

/-- `set w[0] = swap_box(move w[0]);` -/
def updatesSlotBox (waits : Bool) : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("w", "Slots<Box<u64>>", .own)],
        nodes := [
          nd [.init "w" (.leaf (lit (full [boxed (u 4), boxed (u 6)])))] [1],
          nd [.update (at_ "w" [.index "Slots<Box<u64>>" 0]) 1 [] []] [2],
          nd [.scopeExit [["w"]]] [3],
          nd [retStatus 0] []] },
      swapsBox waits],
    facts := [(0, .ltLen 0 (B "w"))] }

/-- `set a[1] = after(a[1], 1);` -/
def updatesElement (waits : Bool) : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("a", "Array<u64>", .own)],
        nodes := [
          nd [.init "a" (.leaf (lit (full [u 4, u 6])))] [1],
          nd [.update (at_ "a" [.index "Array<u64>" 1]) 1 [.own (lit (u 1))] []] [2],
          nd [.scopeExit [["a"]]] [3],
          nd [retStatus 0] []] },
      after waits],
    facts := [(0, .ltLen 1 (B "a"))] }

/-! ## Within an atomic statement -/

/-- `atomic v = h { let x = read(v); }`, where `read` does not wait. -/
def callsInAtomic : Lowered := { prog := [
  { result := some "Status",
    locals := [("h", "Shared", .own), ("v", "u64", .ref), ("x", "u64", .own)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 1))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") []] [2],
      nd [.call 1 [.ref (via "v")] [via "v"] (some "x") false] [3],
      nd [.scopeExit [["x"]]] [4],
      nd [.atomicEnd "v"] [5],
      nd [.scopeExit [["v"]]] [6],
      nd [.scopeExit [["h"]]] [7],
      nd [retStatus 0] []] },
  reads false] }

/-- `atomic v = h { set v^ = after(v^, 1); }` -/
def updatesInAtomic : Lowered :=
  OwnStopsTesting.inStatement false [.update (via "v") 1 [.own (lit (u 1))] []] [after false]

/-- The same of a state the update consumes. -/
def consumesInAtomic : Lowered := { prog := [
  { result := some "Status",
    locals := [("h", "Shared<Slots<u64>>", .own), ("v", "Slots<u64>", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (full [u 1]))) "Slots<u64>"] [1],
      nd [.atomicBegin "v" (B "h") []] [2],
      nd [.update (via "v") 1 [] []] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"]]] [5],
      nd [.scopeExit [["h"]]] [6],
      nd [retStatus 0] []] },
  { params := [("old", "Slots<u64>", .own)], result := some "Slots<u64>", host := some ⟨"refill", false⟩ }] }

/-! ## Loops and contexts -/

/-- A loop whose body ends with `e`, so that the frame goes on, or waits, at
the loop's head; `r` is `&b` from the first round on. -/
def loops (e : Ev T) (functions : OwnProgram T) : Lowered := { prog :=
  { result := some "Status",
    locals := [("a", "u64", .own), ("b", "u64", .own), ("got", "u64", .own), ("more", "bool", .own),
      ("again", "bool", .own), ("r", "u64", .ref)],
    nodes := [
      nd [.init "a" (.leaf (lit (u 1))), .init "b" (.leaf (lit (u 2))), .init "got" (.leaf (lit (u 0))),
        .init "more" (.leaf (lit (bool true))), .init "again" (.leaf (lit (bool true))), .formRef "r" (B "a")] [1],
      nd [.branch (B "more")] [2, 5],
      nd [.assign (B "more") (.leaf (bare (B "again"))), .assign (B "again") (.leaf (lit (bool false))),
        .scopeExit []] [3],
      nd [.formRef "r" (B "b")] [4],
      nd [e] [] (some 1),
      nd [.scopeExit [["a", "b", "got", "more", "again", "r"]]] [6],
      nd [retStatus 0] []] } :: functions }

def callsAtBackedge (waits : Bool) : Lowered :=
  loops (.call 1 [.ref (via "r")] [via "r"] (some "got") false) [reads waits]

def inputsAtBackedge : Lowered := loops (.input "got" "u64") []

/-- Two contexts that both call a waiting host function. -/
def bothCall : Lowered := { prog := [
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
  { params := [("n", "u64", .own)], locals := [("got", "u64", .own)], result := some "u64",
    nodes := [
      nd [.call 1 [.ref (B "n")] [B "n"] (some "got") false] [1],
      nd [.scopeExit [["got"]]] [2],
      nd [.ret (some (.leaf (bare (B "n")))) none] []] }] }

/-! ## Ends -/

/-- `fn exit_now(exit: &ProcessExit, code: u8) -> unit writes(exit) waits` -/
def exitsBy : Body T :=
  { params := [("exit", "ProcessExit", .ref), ("code", "u8", .own)], row := [rowWrites "exit"], result := some "unit",
    host := some ⟨"exit_now", true⟩ }

/-- `exit_now(exit: &by, code: 4);` -/
def endsBy : Lowered := { prog := [
  { result := some "Status",
    locals := [("by", "ProcessExit", .own)],
    nodes := [
      nd [.init "by" (.leaf (lit opaqueValue))] [1],
      nd [.call 1 [.ref (B "by"), .own (lit (byte 4))] [B "by"] none false] [2],
      nd [.scopeExit [["by"]]] [3],
      nd [retStatus 0] []] },
  exitsBy] }

/-- The same in a callee, while its caller waits for it with a box. -/
def endsInCallee : Lowered := { prog := [
  { result := some "Status",
    locals := [("by", "ProcessExit", .own), ("t", "Box<u64>", .own)],
    nodes := [
      nd [.init "by" (.leaf (lit opaqueValue)), .init "t" (.leaf (lit (boxed (u 1))))] [1],
      nd [.call 1 [.ref (B "by")] [B "by"] none false] [2],
      nd [.scopeExit [["by", "t"]]] [3],
      nd [retStatus 0] []] },
  { params := [("by", "ProcessExit", .ref)], row := [rowWrites "by"], result := some "unit",
    nodes := [
      nd [.call 2 [.ref (via "by"), .own (lit (byte 4))] [via "by"] none false] [1],
      nd [retUnit] []] },
  exitsBy] }

/-- The same in a started context, while the root context, which holds a
handle, waits to join it [EXEC-8]. -/
def endsInContext : Lowered := { prog := [
  { result := some "Status",
    locals := [("h", "Shared", .own), ("by", "ProcessExit", .own)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 1))) "u64"] [1],
      nd [.init "by" (.leaf (lit opaqueValue))] [2],
      nd [.start 1 [mv (B "by")] none] [3],
      nd [.join] [4],
      nd [.scopeExit [["h", "by"]]] [5],
      nd [retStatus 0] []] },
  { params := [("by", "ProcessExit", .own)], result := some "unit",
    nodes := [
      nd [.call 2 [.ref (B "by"), .own (lit (byte 4))] [B "by"] none false] [1],
      nd [.scopeExit [["by"]]] [2],
      nd [retUnit] []] },
  exitsBy] }

/-! ## Each is admitted as its ordinary form is -/

def shapes : List (String × Lowered × Env × Nat) :=
  [true, false].flatMap (fun w =>
    [(s!"a slice, waits {w}", fills 1 3 w, gives (u 2) [byte 9, byte 8], 0),
     (s!"a slice in part, waits {w}", fills 1 3 w, gives (u 1) [byte 9], 0),
     (s!"an empty slice, waits {w}", fills 2 2 w, gives (u 0) [], 0),
     (s!"a slice variable, waits {w}", fillsView w, gives (u 2) [byte 9, byte 8], 0),
     (s!"a slice parameter, waits {w}", fillsThrough w, gives (u 2) [byte 9, byte 8], 0),
     (s!"two fields, waits {w}", writesFields w, gives (u 3) [u 9, u 8], 0),
     (s!"read_next, Some, waits {w}", readsNext w, gives (some64 2) [opaqueValue, opaqueValue, byte 9, byte 8], 0),
     (s!"read_next, None, waits {w}", readsNext w, gives none64 [opaqueValue, opaqueValue], 0),
     (s!"a consumed target, waits {w}", updatesBox w, gives (boxed (u 3)), 0),
     (s!"a consumed target below a parameter, waits {w}", updatesBoxThrough w, gives (boxed (u 3)), 0),
     (s!"a consumed slot, waits {w}", updatesSlotBox w, gives (boxed (u 3)), 0),
     (s!"an element, waits {w}", updatesElement w, gives (u 3), 0),
     (s!"a call at a backedge, waits {w}", callsAtBackedge w, gives (u 3) [u 9], 0)]) ++
  [("a call in an atomic statement", callsInAtomic, gives (u 3) [u 9], 0),
   ("an update in an atomic statement", updatesInAtomic, gives (u 3), 0),
   ("a consumed state", consumesInAtomic, gives (full [u 3, u 4]), 0),
   ("two calls that wait", bothCall, gives (u 3) [u 9], 0),
   ("an input at a backedge", inputsAtBackedge, gives (u 5), 0),
   ("an input of a box", takesInput "Box<u64>", gives (boxed (u 5)), 0),
   ("an input of an enum", takesInput "Opt<u64>", gives (some64 5), 0),
   ("an end through a capability", endsBy, gives .unit, 4),
   ("an end in a callee", endsInCallee, gives .unit, 4),
   ("an end in a context", endsInContext, gives .unit, 4)]

/-- The program with each host function replaced by an ordinary one of the
same signature, which releases its owned parameters and returns `out`. -/
def asOrdinary (L : Lowered) (out : Owned) : Lowered :=
  { L with prog := L.prog.map fun b =>
      if b.host.isNone then b else
        let owned := b.params.filterMap fun (x, _, mode) => if mode == .own then some x else none
        let last := nd [.ret (some (.leaf (lit out))) none] []
        { b with host := none, nodes := if owned.isEmpty then [last] else [nd [.scopeExit [owned]] [1], last] } }

/-- The outcome of an environment's first call. -/
def outcomeOf (env : Env) : Owned :=
  match env.inputs.hostOutcome [] 0 with
  | .owned v => v
  | _ => .unit

-- The reference: the shapes with ordinary functions meet every check.
#eval expectNone "shapes with ordinary functions" <| shapes.filterMap fun (n, L, env, _) =>
  match lacks (asOrdinary L (outcomeOf env)) env 0 with
  | [] => none
  | ls => some s!"{n}: {ls}"

#eval expectNone "shapes with host functions" <| shapes.filterMap fun (n, L, env, code) =>
  match lacks L env code with
  | [] => none
  | ls => some s!"{n}: {ls}"

-- An end by a host call is told from the entry's return in every run
-- (`EndsByHost`), so the clause on handles leaves out no other end.
#eval expectNone "ends told apart" <| (accepts ++ shapes).filterMap fun (n, L, env, code) =>
  if endsByHost (checkRun L 200 cells env).machine.trace == (code == 4) then none else some n

/-- The number at each place where a run is first at a point. -/
def numbersAt (L : Lowered) (env : Env) (pt : Pt) (ps : List Place) : List Nat :=
  let m := (checkRunUntil L (· == pt) 200 env).machine
  ps.map fun p => ((m.store.get? p).map natOf).getD 1000

def slots (x : String) (n : Nat) : List Place := (List.range n).map fun i => (at0 x).below [Layout.slots, i]

-- What the host gives lands where the row and the target say [HOST-2, OP-12],
-- and nowhere else.
#eval expectEq "values landed" ([true, false].map fun w =>
    [numbersAt (fills 1 3 w) (gives (u 2) [byte 9, byte 8]) (0, 2) (slots "values" 4),
     numbersAt (fills 1 3 w) (gives (u 1) [byte 9]) (0, 2) (slots "values" 4),
     numbersAt (fillsThrough w) (gives (u 2) [byte 9, byte 8]) (0, 2) (slots "values" 4),
     numbersAt (writesFields w) (gives (u 3) [u 9, u 8]) (0, 2) [(at0 "pair").below [0], (at0 "pair").below [1]],
     numbersAt (updatesElement w) (gives (u 3)) (0, 2) (slots "a" 2),
     numbersAt (updatesSlotBox w) (gives (boxed (u 3))) (0, 2) ((slots "w" 2).map (·.below [0])),
     numbersAt (updatesBoxThrough w) (gives (boxed (u 3))) (0, 2) [(at0 "t").below [0]],
     numbersAt (callsAtBackedge w) (gives (u 3) [u 9]) (0, 5) [at0 "a", at0 "b", at0 "got"]])
  (List.replicate 2 [[0, 9, 8, 0], [0, 9, 0, 0], [0, 9, 8, 0], [9, 8], [4, 3], [3, 6], [3], [1, 9, 3]])

/-- Whether two strands of some machine of a run wait for the host at once. -/
def twoWait (L : Lowered) (env : Env) : Nat → Machine Pt → Bool
  | 0, _ => false
  | n + 1, m =>
    decide (1 < (m.strands.filter fun st => st.mode matches .host _ _ _ _ none).length) ||
      ((pick L env m).map (twoWait L env n)).getD false

#guard twoWait bothCall (gives (u 3) [u 9]) 60 (Machine.start bothCall)

/-! ## Wrong steps -/

def nextTo (p : Pt) : Control Pt → Control Pt
  | .host fn as w d ws _ => .host fn as w d ws p
  | .input d _ => .input d p
  | c => c

def passing (f : List Owned → List Owned) : Control Pt → Control Pt
  | .host fn as w d ws n => .host fn (f as) w d ws n
  | .endExecution fn as s d => .endExecution fn (f as) s d
  | c => c

/-- A host that gives a reference, for each kind of value. -/
def refers : Env := { inputs := { nine.inputs with hostOutcome := fun _ _ => .ref (at0 "other") } }
def refersInWrite : Env := { inputs := { nine.inputs with hostWrites := fun _ _ => [.ref (at0 "other")] } }
def refersInInput : Env := { inputs := { inputValue := fun _ _ => .ref (at0 "w") } }

def two : Env := gives (u 2) [byte 9, byte 8]

/-- Each wrong step, its environment and the checks that refuse it. -/
def wrongShapes : List (String × Lowered × Env × List String) :=
  [("a slice's writes in another order", patched (fills 1 3 true) (0, 1) (writesTo List.reverse), two, ["arguments"]),
   ("a slice's last element left out", patched (fills 1 3 true) (0, 1) (writesTo (·.take 1)), two, ["arguments"]),
   ("an element beside the slice", patched (fills 1 3 true) (0, 1) (writesTo (· ++ (slots "values" 1))), two,
     ["arguments"]),
   ("an element twice", patched (fills 1 3 false) (0, 1) (writesTo fun ws => ws.take 1 ++ ws.take 1), two,
     ["arguments"]),
   ("a write below an empty slice", patched (fills 2 2 true) (0, 1) (writesTo fun _ => slots "values" 1), two,
     ["arguments"]),
   ("two fields in another order", patched (writesFields true) (0, 1) (writesTo List.reverse), nine, ["arguments"]),
   ("a call that goes on elsewhere", patched (calls true) (0, 3) (nextTo (0, 5)), nine, ["control"]),
   ("a call at once that goes on elsewhere", patched (calls false) (0, 3) (nextTo (0, 5)), nine, ["control"]),
   ("an input that goes on elsewhere", patched takesHeld (0, 1) (nextTo (0, 3)), nine, ["control"]),
   ("an update without its other argument", patched (updates true) (0, 2) (passing (·.take 1)), nine, ["arguments"]),
   ("an update with one more argument", patched (updates true) (0, 2) (passing (· ++ [u 1])), nine, ["arguments"]),
   ("an update of a value not its target's", patched (updates true) (0, 2) (passing fun as => u 8 :: as.drop 1), nine,
     ["arguments"]),
   ("an argument of another type", patched (updates false) (0, 2) (passing fun as => as.take 1 ++ [boxed (u 1)]), nine,
     ["arguments"]),
   ("an end without its argument", patched endsBy (0, 1) (passing fun _ => []), nine, ["arguments"]),
   ("an outcome that is a reference", calls true, refers, ["values"]),
   ("a write of a reference", calls false, refersInWrite, ["values"]),
   ("an input that is a reference", takesInput, refersInInput, ["values"]),
   ("a second element of another type", fills 1 3 true, gives (u 2) [byte 9, boxed (u 8)], ["values"]),
   ("an outcome of no variant", readsNext true, gives (.agg false 2 (.full (u 1) .nil)), ["values"]),
   ("an outcome without its payload", readsNext true, gives (.agg false 1 .nil), ["values"]),
   ("an outcome allocated as a box is", readsNext true, gives (.agg true 1 (.full (u 1) .nil)), ["values"]),
   ("a state written with another type", callsInAtomic, gives (u 3) [boxed (u 9)], ["values"]),
   ("a state updated to another type", updatesInAtomic, gives (boxed (u 9)), ["values"])]

#eval expectNone "wrong host steps at appendix B's shapes" <| wrongShapes.filterMap fun (n, L, env, checks) =>
  let found := firstRefusal L env
  if premisesHold L && found == checks then none
  else some s!"{n}: premises {premisesHold L}, refused by {found}, expected {checks}"

/-! ## A read-only state

[SHARE-2] admits no write through a read-only handle. Each premise that
`HostStopsExcluded` takes for it is needed: the relation refuses no step here
and the run is stuck at the host's write. -/

/-- The update of `updatesInAtomic` under a header or a handle that is
read-only. -/
def readOnlyUpdate (handle : T) : Lowered :=
  OwnStopsTesting.inStatement true [.update (via "v") 1 [.own (lit (u 1))] []] [after false] handle

#eval expectEq "a host's update of a read-only state"
  (["Shared", "SharedRead"].map fun h =>
    let L := readOnlyUpdate h
    (atRest L nine, firstRefusal L nine, readOnlyStatesKept cells L.pr L.prog))
  [([whyWriteUndefined], [], true), ([whyWriteUndefined], [], false)]

end OwnHostCorners
