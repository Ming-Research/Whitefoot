import Whitefoot.Attempts
import Whitefoot.Arrivals
import Whitefoot.Prelude.LinkedPoints
import Whitefoot.Calls
import Whitefoot.GuardRetry
import Fixtures.CallForms

/-!
# Combinations of the call forms

`CallForms.lean` runs each form of a library call, a host call, a self-tail
transfer and a call in a result list by itself. The programs here combine
them with the forms around them: a transfer in a started context, after a
bound start and out of a nested block; a result list after a start and with
two parts moved; library calls in an atomic block, on edges that leave one and
in a loop; and results that hold a handle, discarded. Each expected value is worked out from the
specification's rules named beside it. The compiler gives the same status for each
program that names no `std::probe` or `std::fs` function.
-/

namespace CallFormsTesting

open Kernel Kernel.Prelude FirstCaseCorners Fixture CallForms

private def u8 : Ty := .int 8 false
private def sharedU8 : Ty := Ty.prelude "Shared" [u8]
private def news (n : Nat) : List Pick := List.replicate n ("shared_new", [u8], [])

/-- What is wrong with a run whose one host call is `exit_status` of the
status it ends with, and whose machine at the end `also` holds of. -/
private def ends (text : String) (picks : List Pick) (status : Int) (handles : List (String × String) := [])
    (also : Machine (CallPoint SourcePt) → Bool := fun _ => true) : List String :=
  checkEnd text picks status handles ++
    let env := answering [(([], 0), statusV status)]
    match (link text picks handles env).map fun l => Kernel.run l.code env 4000 with
    | some (.ended _ m) => problem (also m) "the machine at the end"
    | _ => []

/-- Whether `n` objects were made and each has reached its end of life. -/
private def allEnded (n : Nat) (m : Machine (CallPoint SourcePt)) : Bool :=
  m.objects.length == n && m.objects.all fun o => !o.2.live

/-! ## Self-tail transfers -/

/-- A transfer in a started context [FN-10, WAIT-3]: the context's last
return is of an activation a transfer began, and its result still reaches the
binding, or is released where the start is a whole statement. -/
private def startedTransfer : String := "fn go(n: u64, a: u8, b: u8) -> r: u8 pure waits {
  if n == 0_u64 {
    let t = a *wrap 10_u8;
    return t +wrap b;
  }
  let next = n - 1_u64;
  return musttail go(n: next, a: b, b: a);
}

fn main() -> status: std::process::ExitStatus pure waits {
  spawn go(n: 2_u64, a: 5_u8, b: 6_u8);
  let r = spawn go(n: 3_u64, a: 1_u8, b: 2_u8);
  return std::process::exit_status(code: r);
}
"

#eval expectNone "a transfer in a started context" (ends startedTransfer [] 21)

/-- A transfer after two bound starts, one named by its argument and one by
nothing: both are joined before the statement that leaves the block
[WAIT-3]. 1 and three times 3 give 10. -/
private def boundStart : String := "fn add(x: u8, y: u8) -> r: u8 pure waits {
  return x +wrap y;
}

fn total(n: u64, sum: u8) -> r: u8 pure waits {
  if n == 0_u64 {
    return sum;
  }
  let next = n - 1_u64;
  let idle = spawn add(x: 1_u8, y: 1_u8);
  let more = spawn add(x: sum, y: 3_u8);
  return musttail total(n: next, sum: more);
}

fn main() -> status: std::process::ExitStatus pure waits {
  let r = total(n: 3_u64, sum: 1_u8);
  return std::process::exit_status(code: r);
}
"

#eval expectNone "a transfer after bound starts" (ends boundStart [] 10)

/-- A transfer out of a nested block, after a whole-statement start, with a
handle live in each of the two scopes. -/
private def nestedTransfer : String := "fn tick(x: u8) -> r: unit pure waits {
  return unit;
}

fn hold(n: u64) -> r: u8 pure waits {
  if n == 0_u64 {
    return 3_u8;
  }
  spawn tick(x: 1_u8);
  let outer = shared_new::<u8>(value: 1_u8);
  let next = n - 1_u64;
  if n == 1_u64 {
    let inner = shared_new::<u8>(value: 2_u8);
    return musttail hold(n: next);
  }
  return musttail hold(n: next);
}

fn main() -> status: std::process::ExitStatus pure waits {
  let r = hold(n: 2_u64);
  return std::process::exit_status(code: r);
}
"

/-- The joins and the ends of handles of a run, in order. -/
private def joinsAndEnds (m : Machine (CallPoint SourcePt)) : List (String × Nat) :=
  m.trace.toList.filterMap fun e =>
    match e.kind with
    | .join s => some ("join", s.getLast?.getD 0)
    | .handleEnd o => some ("end", o.2)
    | _ => none

-- FN-10: each transfer joins what its activation started, then releases what
-- is in scope, the innermost scope first [STOR-3].
#eval expectNone "a transfer out of a nested block" (ends nestedTransfer (news 2) 3
  [("hold", binderName "outer" [2]), ("hold", binderName "inner" [4, 0, 0])]
  fun m => allEnded 3 m && joinsAndEnds m == [("join", 0), ("end", 0), ("join", 1), ("end", 2), ("end", 1)])

/-! ## Result lists that hold a call -/

/-- A list returned by a function that started a call as a whole statement:
the join comes after the list's values are held [WAIT-3, GRAM-13]. -/
def listAfterStart : String := "fn tick(x: u8) -> r: unit pure waits {
  return unit;
}

fn low(x: u8) -> r: u8 pure {
  return x;
}

fn pair(b: u8) -> (first: u8, second: u8) pure waits {
  spawn tick(x: 1_u8);
  return low(x: 2_u8), b;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let (a, c) = pair(b: 5_u8);
  let t = a *wrap 10_u8;
  let s = t +wrap c;
  return std::process::exit_status(code: s);
}
"

#eval expectNone "a result list after a start" (ends listAfterStart [] 25)

/-- Two expressions that each move a part, one into a call and one as a
result, after a call that reads the second owner [WIN-3, GRAM-13]. -/
def twoParts : String := "nocopy struct Ticket {
  value: u8;
}

struct Halves {
  kept: Ticket;
  seen: u8;
}

fn look(r: &u8) -> v: u8 reads(r) {
  return r^;
}

fn eat(t: Ticket) -> v: u8 pure {
  let Ticket(value: w) = move t;
  return w;
}

fn parts() -> (a: u8, b: u8, c: Ticket) pure {
  let p = Ticket(value: 1_u8);
  let q = Ticket(value: 2_u8);
  let x = Halves(kept: move p, seen: 4_u8);
  let y = Halves(kept: move q, seen: 6_u8);
  return look(r: &y.seen), eat(t: move x.kept), move y.kept;
}

fn main() -> status: std::process::ExitStatus pure {
  let (d, e, f) = parts();
  let g = eat(t: move f);
  let n = d *wrap 6_u8;
  set n = n +wrap e;
  set n = n *wrap 6_u8;
  set n = n +wrap g;
  return std::process::exit_status(code: n);
}
"

-- (6 * 6 + 1) * 6 + 2.
#eval expectNone "a result list that moves two parts" (ends twoParts [] 224)

/-! ## Library and host calls in blocks -/

/-- The same nested call selects the guard and the branch under the hold.
The status distinguishes taking the branch from merely entering the block. -/
private def nestedGuard (condition : String) : String := "fn nonzero(x: u8) -> result: Bool pure repeatable {
  return x != 0_u8;
}

fn ready(p: &u8) -> result: Bool reads(p) repeatable {
  let x = p^;
  return nonzero(x: x);
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u8>(value: 5_u8);
  let code = 0_u8;
  atomic value = &cell when " ++ condition ++ " {
    if ready(p: value) {
      set code = value^;
    }
  }
  return std::process::exit_status(code: code);
}
"

#eval expectNone "nested calls in if alone"
  (ends (nestedGuard "value^ != 0_u8") (news 1) 5 [("main", binderName "cell" [0])] (allEnded 1))
#eval expectNone "nested calls in when and if"
  (ends (nestedGuard "ready(p: value)") (news 1) 5 [("main", binderName "cell" [0])] (allEnded 1))

/-- The starter reaches its false guard before the writer gets a turn.
The same supplied definition receives the new value on retry [SHARE-3].
The second call in the block is an ordinary invocation after effect. -/
private def retryProgram (condition : String) : String := "fn ready(p: &u8) -> result: Bool reads(p) repeatable {
  let x = p^;
  let xs = array_filled::<u8, 1>(value: x);
  if xs[0_u64] == 0_u8 {
    return False();
  }
  return True();
}

fn put(cell: Shared<u8>) -> result: unit pure waits {
  atomic value = &cell {
    set value^ = 1_u8;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u8>(value: 0_u8);
  let handle = shared_share::<u8>(shared: &cell);
  spawn put(cell: move handle);
  let code = 0_u8;
  atomic value = &cell when " ++ condition ++ " {
    if ready(p: value) {
      set code = value^;
    }
  }
  return std::process::exit_status(code: code);
}
"

private def retryText := retryProgram "ready(p: value)"

/-- The moments of an execution that evaluates a false guard again. -/
private def moments (l : Linked) (env : Env) (record : Bool := true) : List (Running (CallPoint SourcePt)) :=
  retried l.code env 4000 { machine := Machine.start l.code record }

private def retryPicks : List Pick :=
  [("array_filled", [u8], [.lit 1]), ("shared_new", [u8], []), ("shared_share", [u8], [])]

private def retryHandles : List (String × String) := [("put", "cell"), ("main", binderName "cell" [0])]

#eval expectNone "a linked call in the block after an inline guard wakes"
  (ends (retryProgram "value^ != 0_u8") retryPicks 1 retryHandles (allEnded 1))

#eval expectNone "a linked call before and after wakeup"
  (let env := answering [(([], 0), statusV 1)]
   match (link retryText retryPicks retryHandles env).bind fun l => (moments l env).getLast? with
   | some w => problem (w.machine.ended == some [.owned (statusV 1)] && allEnded 1 w.machine && !races w.machine.trace)
      "the machine at the end"
   | none => ["it does not link"])

private def filledEntries (text : String) (record : Bool) : Option (List (ActId × Held)) := do
  let env := answering [(([], 0), statusV 1)]
  let l ← link text retryPicks retryHandles env
  let ms := (moments l env record).map (·.machine)
  let last ← ms.getLast?
  guard (last.ended == some [.owned (statusV 1)] && last.record == record && allEnded 1 last)
  return ms.filterMap fun m => do
    let f ← (← m.strand? []).frames.head?
    let .enter 0 := f.point | none
    let v ← m.store.get? (Place.binding f.act "value")
    return (f.act, v)

#guard [false, true].all fun record =>
  match filledEntries (retryProgram "value^ != 0_u8") record with
  | some [(_, v)] => v == .owned (codeV 1)
  | _ => false

#guard [false, true].all fun record =>
  match filledEntries retryText record with
  | some [(a, x), (b, y), (c, z)] =>
    a == b && b != c && x == .owned (codeV 0) && y == .owned (codeV 1) && z == y
  | _ => false

/-- At each supplied entry, compare the records just before it with the one it
makes, over the steps the execution has then. The caller stays suspended. An
entry after a false guard has the number of the one that was taken back, and
finds no record of it. -/
private def recordedArguments (record : Bool) : Option (List Held) := do
  let env := answering [(([], 0), statusV 1)]
  let l ← link retryText retryPicks retryHandles env
  let entries := (moments l env record).filterMap fun w => do
    let f :: caller :: _ := (← (LinkedPoints.machineOf w.machine).strand? []).frames | none
    guard (f.point == LinkedPoints.pointOf (.enter 0))
    return (w, f, caller)
  entries.mapM fun (w, f, caller) => do
    let ms := ((w.past.map (·.2)).reverse ++ [w.machine]).map LinkedPoints.machineOf
    let states := arrivalRecords { terminal := fun _ => none } (fun _ => []) (fun _ => []) ms
    let after ← states.getLast?
    let prior ← states[states.length - 2]?
    let key := recordKey [] f
    guard ((ArrivalState.get prior key).isNone)
    let callerKey := recordKey [] caller
    let beforeCall ← ArrivalState.get prior callerKey
    let suspended ← ArrivalState.get after callerKey
    guard (beforeCall.last == suspended.last && beforeCall.took == suspended.took &&
      beforeCall.opened == suspended.opened)
    let r ← ArrivalState.get after key
    guard (r.last == f.point && r.took.isEmpty && r.opened.isEmpty)
    r.entry.get? (Place.binding f.act "value")

#guard [false, true].all fun record =>
  recordedArguments record == some ([0, 1, 1].map fun n => Held.owned (codeV n))

private def recursiveGuard (marker : String) : String := "fn check(n: u64, p: &u8) -> result: Bool reads(p) repeatable {
  if n == 0_u64 {
    return p^ == 5_u8;
  }
  let next = n - 1_u64;
  return " ++ marker ++ "check(n: next, p: p);
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u8>(value: 5_u8);
  let code = 0_u8;
  atomic value = &cell when check(n: 2_u64, p: value) {
    set code = value^;
  }
  return std::process::exit_status(code: code);
}
"

#eval expectNone "a reference through recursive guard calls"
  (ends (recursiveGuard "") (news 1) 5 [("main", binderName "cell" [0])] (allEnded 1))
#eval expectNone "a reference through guard tail transfers"
  (ends (recursiveGuard "musttail ") (news 1) 5 [("main", binderName "cell" [0])] (allEnded 1))

/-- Library calls in an atomic block, the last of its statements a discarded
one, so that the statement completes after the release of its result
[SHARE-2, SHARE-3]. -/
def inAtomic : String := "fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u8>(value: 5_u8);
  atomic value = &cell {
    let b = box_new::<u8>(value: value^);
    set value^ = b.inner +wrap 3_u8;
    box_new::<u8>(value: 9_u8);
  }
  let n = match shared_close::<u8>(shared: move cell) {
    Some(value: v) => {
      give v;
    }
    None() => {
      give 0_u8;
    }
  }
  return std::process::exit_status(code: n);
}
"

#eval expectNone "library calls in an atomic block" (ends inAtomic
  [("shared_new", [u8], []), ("box_new", [u8], []), ("box_new", [u8], []), ("shared_close", [u8], [])] 8
  (also := allEnded 1))

/-- Statements that leave an atomic block with a call's result: a delivery of
a library call, and a return whose result list holds calls, one of them after
a value the block then changes. Each completes the statement on the way
[SHARE-2, SHARE-3, GIVE-1], so the atomic statement after it can begin. -/
def leavingWithCalls : String := "fn low(x: u8) -> r: u8 pure {
  return x;
}

fn both(cell: Shared<u8>) -> (boxed: Box<u8>, before: u8, after: u8) pure waits {
  atomic value = &cell {
    let seen = value^;
    set value^ = 7_u8;
    return box_new::<u8>(value: seen), low(x: seen), value^;
  }
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u8>(value: 5_u8);
  let other = shared_share::<u8>(shared: &cell);
  let (boxed, before, after) = both(cell: move other);
  let c = before == 5_u8;
  let first = if c {
    atomic value = &cell {
      give box_new::<u8>(value: value^);
    }
  } else {
    give box_new::<u8>(value: 0_u8);
  }
  let n = 0_u8;
  atomic value = &cell {
    set n = value^;
  }
  set n = n *wrap 2_u8;
  set n = n +wrap first.inner;
  set n = n *wrap 3_u8;
  set n = n +wrap boxed.inner;
  set n = n +wrap before;
  set n = n +wrap after;
  return std::process::exit_status(code: n);
}
"

-- (7 * 2 + 7) * 3 + 5 + 5 + 7.
#eval expectNone "calls whose results leave an atomic block" (ends leavingWithCalls
  [("box_new", [u8], []), ("shared_new", [u8], []), ("shared_share", [u8], []),
    ("box_new", [u8], []), ("box_new", [u8], [])] 80 [("both", "cell"), ("main", binderName "cell" [0])] (also := allEnded 1))

/-- A loop whose body discards a box and then a handle, so that one hidden
slot is written and released again in each iteration [STOR-3]. -/
def inLoop : String := "fn main() -> status: std::process::ExitStatus pure {
  let sum = 0_u8;
  for (i in 0_u64..3_u64) {
    box_new::<u8>(value: 1_u8);
    let b = box_new::<u8>(value: sum);
    set sum = b.inner +wrap 2_u8;
    shared_new::<u8>(value: 1_u8);
  }
  return std::process::exit_status(code: sum);
}
"

#eval expectNone "discarded results in a loop" (ends inLoop
  [("box_new", [u8], []), ("box_new", [u8], []), ("shared_new", [u8], [])] 6 (also := allEnded 3))

/-! ## Discarded results that hold a handle -/

/-- The last close of an object whose state is a handle of another: its
discarded result ends that handle and so the other object [EXEC-2, STOR-3];
where the call is started, the started context releases it [WAIT-3]. -/
def nestedClose (marker : String) : String := "fn main() -> status: std::process::ExitStatus pure waits {
  let a = shared_new::<u8>(value: 7_u8);
  let b = shared_new::<Shared<u8>>(value: move a);
  " ++ marker ++ "shared_close::<Shared<u8>>(shared: move b);
  return std::process::exit_status(code: 4_u8);
}
"

def nestedPicks : List Pick :=
  [("shared_new", [u8], []), ("shared_new", [sharedU8], []), ("shared_close", [sharedU8], [])]

#eval expectNone "a discarded close of a handle's object" (ends (nestedClose "") nestedPicks 4 (also := allEnded 2))
#eval expectNone "a started, discarded close" (ends (nestedClose "spawn ") nestedPicks 4 (also := allEnded 2))

/-- A discarded library call whose argument moves a part out of a struct: the
owner ends before the call [WIN-3] and the handle in it. -/
def partArgument : String := "struct Holder {
  cell: Shared<u8>;
  seen: u8;
}

fn main() -> status: std::process::ExitStatus pure {
  let c = shared_new::<u8>(value: 7_u8);
  let h = Holder(cell: move c, seen: 4_u8);
  let s = h.seen;
  release::<Shared<u8>>(value: move h.cell);
  return std::process::exit_status(code: s);
}
"

#eval expectNone "a discarded call that takes a part" (ends partArgument
  [("shared_new", [u8], []), ("release", [sharedU8], [])] 4 (also := allEnded 1))

/-- A call statement of a function the program writes, whose result owns a cell
or a handle: the result has a slot of its own, which the statement's end
releases [GRAM-13, STOR-3]. -/
def writtenResult (type made : String) : String := "fn make() -> made: " ++ type ++ " pure {
  return " ++ made ++ ";
}

fn main() -> status: std::process::ExitStatus pure {
  make();
  return std::process::exit_status(code: 4_u8);
}
"

/-- The walk of each result a call statement drops. -/
private def releasingResults (prm : RowParams) : RowParams :=
  { prm with discarded := fun _ g => some (g.resultTypes.map fun _ => Owned.handles) }

private def writtenBox := writtenResult "Box<u64>" "box_new::<u64>(value: 7_u64)"
private def writtenHandle := writtenResult "Shared<u8>" "shared_new::<u8>(value: 7_u8)"

local instance : DecidableEq Ty := Ty.decEq

/-- Compare the two rows with the caller's call and scope-exit nodes. The
callee only contributes its signature to this check [STOR-3]. -/
private def received (text : String) (picks : List Pick) (ty : Ty) : Option Bool := do
  let l ← link text picks (typed := releasingResults)
  let act : ActId := ([], 0)
  let pt : SourcePt := { fn := "main", pos := [0] }
  let row := fun q => sourceRowOf l.prm l.src posInfo q act
  let .finish (.call entry [] dests resume) := row pt | none
  let .finish (.scopeExit names rel next) := row resume | none
  let name := hiddenName "result0" [0]
  let body := fun (ds : List String) => ([
    { locals := [(name, ty, .own)], nodes := [
        { evs := [.call 1 [] [] ds false], succ := [1] },
        { evs := [.scopeExit [names]] }] },
    { results := [ty] }] : OwnProgram Ty)
  let tc := L3.actualCells (Inventory.of []) L3.segmentsLengths
  let caller ← (body names)[0]?
  let leave ← caller.nodes[1]?
  let pr := fun (_ : Nat) (_ : Query Ty) => false
  let some st ← (analyzeBody tc pr caller).pass.ins[1]? | none
  let (owed, ended) := nodeReleases (ctxAt tc pr caller 1) st leave.evs
  return owed == [(bindingLoc name, ty)] && ended == names &&
    entry.fn == "make" && resume == { pt with phase := 3 } && next == { pt with pos := [1] } &&
    names == [name] && dests == names.map (Place.binding act) && rel.map Prod.fst == dests &&
    resultsReceived tc (body names) && !resultsReceived tc (body [])

#guard received writtenBox [("box_new", [.int 64 false], [])] (Ty.prelude "Box" [.int 64 false]) == some true
#guard received writtenHandle (news 1) sharedU8 == some true

#eval expectNone "a call statement drops a written function's box" <|
  checkEnd writtenBox [("box_new", [.int 64 false], [])] 4 (typed := releasingResults)
#eval expectNone "a call statement drops a written function's handle" <|
  let env := answering [(([], 0), statusV 4)]
  match (link writtenHandle (news 1) [] env (typed := releasingResults)).map fun l => Kernel.run l.code env 4000 with
  | some (.ended h m) => problem (resultStatus h == some 4 && allEnded 1 m) "the object outlives the statement"
  | _ => ["the run does not end"]
-- Parameters that give no release leave the result no place, and the callee's return stops.
#guard (stops writtenBox [("box_new", [.int 64 false], [])]).contains whyResultReleaseWork
#guard (stops writtenHandle (news 1)).contains whyResultReleaseWork

/-! ## Host calls whose outcome the statement tests

The programs below name functions no compiler links, or a boundary the
fixture gives them. -/

def okV (n : Int) : Owned := .agg false okTag (Parts.ofList [some (codeV n)])
def errV (n : Int) : Owned := .agg false errTag (Parts.ofList [some (codeV n)])

/-- Forwarding of a waiting host call's outcome [ERR-3]: success goes on with
the payload, failure returns the outcome unchanged. -/
def forwarded : String := "fn shut(f: &u8, d: u8) -> r: Result<u8, u8> writes(f) waits {
  let u = propagate std::fs::close_directory(factory: f, directory: d);
  let more = u +wrap 1_u8;
  return Ok(value: more);
}

fn code_of(r: Result<u8, u8>) -> v: u8 pure {
  match r {
    Ok(value: a) => {
      return a;
    }
    Err(error: b) => {
      return b *wrap 10_u8;
    }
  }
}

fn main() -> status: std::process::ExitStatus pure waits {
  let f = 0_u8;
  let first = shut(f: &f, d: 1_u8);
  let second = shut(f: &f, d: 2_u8);
  let a = code_of(r: first);
  let b = code_of(r: second);
  let s = a +wrap b;
  return std::process::exit_status(code: s);
}
"

#eval
  let env := answering [(([], 0), okV 4), (([], 1), errV 6), (([], 2), statusV 65)]
  expectNone "a forwarded host outcome" (check ((link forwarded [] [] env).map (·.code)) env 65
    [("std::fs::close_directory", [codeV 1]), ("std::fs::close_directory", [codeV 2]),
     ("std::process::exit_status", [codeV 65])])

/-- A host call as a condition, as an update of the state an atomic statement
opens, and as an update of a field that is moved [OP-12]. -/
private def tested : String := "nocopy struct Ticket {
  value: u8;
}

struct Halves {
  kept: Ticket;
  seen: u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let n = 0_u8;
  if std::probe::step(value: 1_u8, by: 2_u8) {
    set n = 10_u8;
  } else {
    set n = 20_u8;
  }
  let cell = shared_new::<u8>(value: 5_u8);
  atomic value = &cell {
    set value^ = std::probe::step(value: value^, by: 3_u8);
    set n = n +wrap value^;
  }
  let t = Ticket(value: 1_u8);
  let pair = Halves(kept: move t, seen: 2_u8);
  set pair.kept = std::probe::renew(ticket: move pair.kept, by: 4_u8);
  set n = n +wrap pair.kept.value;
  set n = n +wrap pair.seen;
  return std::process::exit_status(code: n);
}
"

-- 20 for the false condition, 8 from the state, 30 from the moved field's
-- update and 2 from the field beside it.
#eval
  let env := answering [(([], 0), .agg false 0 .nil), (([], 1), codeV 8), (([], 2), ticketV 30), (([], 3), statusV 60)]
  expectNone "host calls tested and as updates" (check ((link tested (news 1) [("main", binderName "cell" [2])] env).map (·.code))
    env 60 [("std::probe::step", [codeV 1, codeV 2]), ("std::probe::step", [codeV 5, codeV 3]),
      ("std::probe::renew", [ticketV 1, codeV 4]), ("std::process::exit_status", [codeV 60])])

/-! ## Passing of range references [TYPE-8, HOST-3] -/

private def kindsText : String := "fn kinds(n: u64, one: &u8, some: &[u8], run: &Run<u8>, box: &Box<Slots<u8>>) -> r: unit pure {
  return unit;
}
"

#guard ((sourceOf kindsText).bind (·.fn? "kinds")).map (·.modes) ==
  some [("n", .owned), ("one", .ref), ("some", .rangeRef), ("run", .rangeRef), ("box", .ref)]

private def bytes : Place := Place.binding ([], 0) "bytes"
private def factory : Place := Place.binding ([], 0) "factory"

/-- The control a host call with a written range and a written reference ends
in: `destination` is written before `factory` by its row. -/
private def readRow (hs : List Held) : Option (Bool × List Owned × List Place) :=
  let t : CallTarget :=
    { name := "std::fs::read", params := [("factory", .ref), ("source", .ref), ("destination", .rangeRef), ("start", .owned)], waits := true, copy := false,
      kind := .host "std::fs::read" ["destination", "factory"] false }
  match enterTarget (fun q _ => q) t hs bytes (some (sp "main" [1])) with
  | .finish (.host _ args waits _ writes _) => some (waits, args, writes)
  | _ => none

private def elems : List Place := [bytes.below [1], bytes.below [2]]

-- The call writes every element of the range and no place of the reference it
-- only reads, in the order of its row's write entries.
#guard readRow [.ref factory, .ref (bytes.below [9]), .range bytes.run elems, .owned (codeV 3)] ==
  some (true, [codeV 3], elems ++ [factory])
-- The two reference kinds are distinct.
#guard readRow [.ref factory, .ref (bytes.below [9]), .ref bytes, .owned (codeV 3)] == none
#guard readRow [.ref factory, .range bytes.run elems, .range bytes.run elems, .owned (codeV 3)] == none
#guard readRow [.ref factory, .ref (bytes.below [9]), .range bytes.run elems] == none

/-! ## The other readers of a callee -/

private def rules (text : String) (picks : List Pick := []) : Option (List String) :=
  (link text picks).map fun l => (sourceRejections l.prm l.src viewTyping).map (·.rule)

/-- The starting call has a waiting callee and a legal position [WAIT-3].
Its enclosing function must wait [WAIT-1], which REP-1 excludes. -/
private def startsIn (kind : String) : Option (Bool × List String) := do
  let l ← link ("fn pause() -> result: u8 pure waits {
  return 1_u8;
}
fn caller() -> result: u8 pure " ++ kind ++ " {
  let n = spawn pause();
  return n;
}
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
")
  let [start] := startingCallsOf l.prm l.src viewTyping | none
  guard (startingCall start).isNone
  let caller ← l.src.fn? "caller"
  let pause ← l.src.fn? "pause"
  let boundary := fun (f : SourceFn) =>
    (⟨[], f.resultTypes, [], f.waits, [], [], false, f.repeatable⟩ : Boundary String Unit)
  let refusal := wait1Check (boundary caller) (boundary pause) { callee := pause.name, args := [] }
  return (refusal.isSome, (sourceRejections l.prm l.src viewTyping).map (·.rule))

#guard startsIn "waits" == some (false, [])
#guard startsIn "repeatable" == some (true, ["REP-1"])

private def exitWith (line : String) : String := "fn main() -> status: std::process::ExitStatus pure waits {
  let e = 0_u8;
  let s = std::process::exit_status(code: 1_u8);
  " ++ line ++ "
  return std::process::exit_status(code: 0_u8);
}
"

-- A waiting host function takes a reference, which no start passes [WAIT-3].
#guard rules (exitWith "std::process::exit_now(exit: &e, status: move s);") == some []
#guard rules (exitWith "spawn std::process::exit_now(exit: &e, status: move s);") == some ["WAIT-3"]
#guard rules (exitWith "let r = spawn std::process::exit_now(exit: &e, status: move s);") == some ["WAIT-3"]

/-- A call of a host function that does not wait, whose parameters are all
values, started by `mark`. -/
private def between (mark : String) : String := "fn between(earlier: std::time::Instant, span: u64) -> r: std::time::Instant pure waits {
  let n = " ++ mark ++ "std::time::instant_after(instant: earlier, nanoseconds: span);
  return n;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"

-- A start needs a waiting callee, so no start names such a function: the one
-- condition of [WAIT-3] this one fails.
#guard rules (between "") == some []
#guard rules (between "spawn ") == some ["WAIT-3"]
#guard ((link (between "spawn ")).map fun l => (sourceRejections l.prm l.src viewTyping).map (·.payload)) ==
  some ["its callee does not wait; call it without starting a strand"]

/-- The calls of functions with no source body the acceptance says no edge
stands for. -/
private def missing (text : String) (picks : List Pick) : Option (List String) :=
  (link text picks).map fun l =>
    let none_ : SrcCode secondCaseStateSetting := { table := [], nexts := [], order := [], arrivals := [] }
    (missingCalls l.prm (secondCaseStateParams l.src) l.src none_).map (·.2)

-- In an atomic block, in a loop, as a scrutinee, discarded and started, each
-- such call is reported, so none is accepted unchecked.
#guard missing inAtomic [("shared_new", [u8], []), ("box_new", [u8], []), ("box_new", [u8], []),
  ("shared_close", [u8], [])] == some
  ["shared_new#0", "box_new#1", "box_new#2", "shared_close#3", "std::process::exit_status"]
#guard missing inLoop [("box_new", [u8], []), ("box_new", [u8], []), ("shared_new", [u8], [])] ==
  some ["box_new#0", "box_new#1", "shared_new#2", "std::process::exit_status"]
#guard missing (nestedClose "spawn ") nestedPicks ==
  some ["shared_new#0", "shared_new#1", "shared_close#2", "std::process::exit_status"]

end CallFormsTesting
