import Fixtures.LeavingAtomic

/-!
# A shared object's handle that no binding takes (#1843)

`shared_new` and `shared_share` give a handle [SHARE-1]. As a whole statement
either one's handle is released at the statement's end [STOR-3]: a share's
object lives on while another handle of it does, and a new object ends there.
In a result list the handle goes to the caller, and the list's expressions are
evaluated in written order [EXEC-2]. Each run ends with the status its text
gives, and the symbolic code covers its machines under the first case's
typing. That typing has no type for a result list, so a call that gives one has
no edge there, and those programs are compared in the function that returns the
list. The end of that function's activation has no point there either, since the
value it returns has no type (`endsUntyped`); `ReturnedOperations.lean` gives
the end of such a list a type and reads its value.
-/

namespace UnboundHandlesTesting

open Kernel FirstCaseCorners LeavingAtomic

private def mainOf (body : List String) (before : List String := []) : String :=
  textOf (before ++ ["fn main() -> status: std::process::ExitStatus pure waits {",
    "  let cell = shared_new::<u8>(value: 3_u8);"] ++ body ++ ["}"])

/-- The rest of `main`: it reads the state of `cell` and ends with it. -/
private def readCell : List String :=
  ["  let seen = 0_u8;", "  atomic value = &cell {", "    set seen = value^;", "  }",
   "  return std::process::exit_status(code: seen);"]

private def traceOf (ms : List (Machine SourcePt)) : List Event := (ms.getLast?.map (·.trace.toList)).getD []

private def handleEnded : Event → Option ObjId
  | { kind := .handleEnd o, .. } => some o
  | _ => none

private def isEndOfLife (o : ObjId) : Event → Bool
  | { kind := .endOfLife o' _, .. } => o == o'
  | _ => false

/-- What fails of the release of the handle the statement at `[at_]` of `main`
makes: its hidden slot leaves scope and one handle ends between the statement's
phase 15 and the next statement; the handle's object lives on there where
`lives` says so and has ended its life elsewhere; and no object is left at the
end of the run. -/
private def releaseProblems (at_ : Nat) (lives : Bool) (ms : List (Machine SourcePt)) : List String :=
  let left := (ms.getLast?.map (·.objects.filter (·.2.live))).getD []
  problem left.isEmpty s!"{left.length} objects live at the end of the run" ++
    match ms.dropWhile (fun m => !rootAt (sp "main" [at_] 15) m) with
    | [] => ["the run passes no release of the statement's handle"]
    | before :: rest =>
      match rest.dropWhile fun m => !rootAt (sp "main" [at_ + 1]) m with
      | [] => ["no statement follows"]
      | next :: _ =>
        let events := next.trace.toList.drop before.trace.size
        let slot : Root := .binding ([], 0) (hiddenName "result" [at_])
        problem (events.any fun e => match e.kind with | .scopeEnd roots => roots == [slot] | _ => false)
          "the slot that holds the handle does not leave scope with its release" ++
        match events.filterMap handleEnded with
        | [o] => problem (next.trace.toList.any (isEndOfLife o) != lives) "the object does not live as long as its handles"
        | os => [s!"{os.length} handles end at the statement's end"]

/-- Whether an activation ends at a point of a function whose result the typing
has no type for. -/
private def endsUntyped (c : Coded) (p : SourcePt) : Bool :=
  ((stateParamsOf c.prm c.src).declared p.fn).isNone &&
    (p.phase == 4 || (p.phase == 17 && ((c.src.fn? p.fn).bind fun f =>
      (stmtAt f.body p.pos).bind fun s => leavesVia c.prm f s.stmt p []).isNone))

/-- The run of a program with its comparison, at the points of `within`. -/
private def runProblems (what text : String) (handles : List (String × String)) (status : Int)
    (within : List String) (more : List (Machine SourcePt) → List String) : List String :=
  match codedOf text handles with
  | none => [s!"{what}: the text derives no tree"]
  | some c =>
    let o := Kernel.run c.code {} 4000
    let ms := picked c.code {} 4000 (Machine.start c.code)
    let short := (stopsShort c c.sym).filter fun p => within.contains p.fn && !endsUntyped c p
    let found := (covers c c.sym ms).filter fun p => within.any fun f => p.startsWith s!"{f} at "
    (problem (endsWith (some o) status) (shown (some o)) ++ found.take 2 ++
      problem short.isEmpty s!"no edge at {reprStr short}" ++ more ms).map (s!"{what}: " ++ ·)

private def cellOf (more : List (String × String) := []) : List (String × String) :=
  ("main", binderName "cell" [0]) :: more

/-! ## Whole statements -/

private def shareStatement : String := mainOf (["  shared_share::<u8>(shared: &cell);"] ++ readCell)

private def newStatement : String := mainOf (["  shared_new::<u8>(value: 4_u8);"] ++ readCell)

#eval expectNone "a handle a statement makes" <|
  runProblems "a share a binding takes" (mainOf (["  let more = shared_share::<u8>(shared: &cell);"] ++ readCell))
      (cellOf [("main", binderName "more" [1])]) 3 ["main"] (fun _ => []) ++
    runProblems "a share" shareStatement cellOf 3 ["main"] (releaseProblems 1 true) ++
    runProblems "a creation" newStatement cellOf 3 ["main"] (releaseProblems 1 false)

/-- The run with the statement's release left out: its strand goes from phase
15 to phase 1. -/
private def unreleased (c : SourceCodeK) (at_ : Nat) : List (Machine SourcePt) :=
  let ms := picked c {} 4000 (Machine.start c)
  let before := ms.takeWhile fun m => !rootAt (sp "main" [at_] 15) m
  match ms.drop before.length with
  | [] => ms
  | m :: _ =>
    let skipped := { m with strands := m.strands.map fun st =>
      if st.id == [] then
        { st with frames := st.frames.zipIdx.map fun (fr, i) =>
          if i == 0 then { fr with point := { fr.point with phase := 1 } } else fr }
      else st }
    before ++ m :: picked c {} 4000 skipped

#eval expectNone "a handle left unreleased is reported" <|
  [(shareStatement, true), (newStatement, false)].flatMap fun (text, lives) =>
    match codedOf text cellOf with
    | none => ["the text derives no tree"]
    | some c =>
      let ps := releaseProblems 1 lives (unreleased c.code 1)
      problem (ps.contains "1 objects live at the end of the run" &&
        ps.contains "0 handles end at the statement's end") s!"found {ps}"

/-! ## Result lists -/

private def pairOf (binds : String) (list : List String) (params := "cell: &Shared<u8>") : List String :=
  [s!"fn pair({params}) -> ({binds}) pure waits \{"] ++ list ++ ["}", ""]

private def isShare : Event → Bool
  | { kind := .share _, .. } => true
  | _ => false

private def isCreate : Event → Bool
  | { kind := .create _, .. } => true
  | _ => false

/-- The creation and the share `pair` makes, in the order the trace has them,
after the creation `main` begins with. -/
private def made (ms : List (Machine SourcePt)) : List Bool :=
  (((traceOf ms).filter fun e => isShare e || isCreate e).drop 1).map isShare

private def byReference (what binds list bound : String) (handles : List String)
    (more : List (Machine SourcePt) → List String := fun _ => []) : List String :=
  runProblems what (mainOf (before := pairOf binds [s!"  return {list};"]) ([s!"  let ({bound}) = pair(cell: &cell);"] ++ readCell))
    (cellOf (handles.map fun x => ("main", binderName x [1]))) 3 ["pair"] more

private def share : String := "shared_share::<u8>(shared: cell)"

private def create : String := "shared_new::<u8>(value: 4_u8)"

#eval expectNone "a handle in a result list" <|
  byReference "a share first" "handle: Shared<u8>, count: u8" s!"{share}, 1_u8" "more, count" ["more"] ++
    byReference "a share last" "count: u8, handle: Shared<u8>" s!"1_u8, {share}" "count, more" ["more"] ++
    byReference "a share, then a creation" "handle: Shared<u8>, made: Shared<u8>" s!"{share}, {create}" "more, fresh"
      ["more", "fresh"] (fun ms => problem (made ms == [true, false]) s!"made {made ms}") ++
    byReference "a creation, then a share" "made: Shared<u8>, handle: Shared<u8>" s!"{create}, {share}" "fresh, more"
      ["more", "fresh"] (fun ms => problem (made ms == [false, true]) s!"made {made ms}")

/-- A list that holds a call of a source function and an operation that makes a
handle: `main` ends with what the call gave, and the handle ends with its
binding. The symbolic code has no edge for a call in a list, so `pair` is
reported there and not compared. -/
private def besideCall (what binds list bound : String) : List String :=
  let text := mainOf (before := ["fn next(x: u8) -> r: u8 pure {", "  return x +wrap 1_u8;", "}", ""] ++
      pairOf binds [s!"  return {list};"])
    [s!"  let ({bound}) = pair(cell: &cell);", "  return std::process::exit_status(code: count);"]
  match codedOf text (cellOf [("main", binderName "more" [1])]) with
  | none => [s!"{what}: the text derives no tree"]
  | some c =>
    let o := Kernel.run c.code {} 4000
    let ms := picked c.code {} 4000 (Machine.start c.code)
    let ended := ((traceOf ms).filterMap handleEnded).length
    (problem (endsWith (some o) 7) (shown (some o)) ++
      problem (ended == 2 && made ms == [true]) s!"{ended} handles ended, made {made ms}" ++
      problem (((ms.getLast?.map (·.objects.filter (·.2.live))).getD []).isEmpty) "an object is live at the end of the run" ++
      problem ((stopsShort c c.sym).any (·.fn == "pair")) "no point of the list is reported").map (s!"{what}: " ++ ·)

#eval expectNone "a handle beside a call in a result list" <|
  besideCall "a share, then a call" "handle: Shared<u8>, count: u8" s!"{share}, next(x: 6_u8)" "more, count" ++
    besideCall "a call, then a share" "count: u8, handle: Shared<u8>" s!"next(x: 6_u8), {share}" "count, more"

/-- `main` gives `pair` a handle of its own, which `pair` releases. -/
private def byValue (what : String) (before body : List String) (handles : List (String × String) := []) : List String :=
  runProblems what
    (mainOf (before := before ++ pairOf "handle: Shared<u8>, count: u8" body (params := "cell: Shared<u8>"))
      (["  let given = shared_share::<u8>(shared: &cell);", "  let (more, count) = pair(cell: move given);"] ++ readCell))
    (cellOf ([("pair", "cell"), ("main", binderName "more" [2])] ++ handles)) 3 ["pair"] (fun _ => [])

#eval expectNone "a handle in the list of a return that does more on its way" <|
  byValue "inside an atomic block" [] ["  atomic value = &cell {", "    return shared_share::<u8>(shared: &cell), 1_u8;", "  }",
      "  return shared_share::<u8>(shared: &cell), 2_u8;"] ++
    byValue "after a start" ["fn idle() -> result: unit pure waits {", "  return unit;", "}", ""]
      ["  spawn idle();", "  return shared_share::<u8>(shared: &cell), 1_u8;"]

/-! ## Corners of the same forms

A handle a statement makes ends at the statement's end, before the edge that
follows leaves a scope or goes to a loop's header [STOR-3]. -/

/-- How many handles end and how many shares are made along a run. -/
private def counts (ms : List (Machine SourcePt)) : Nat × Nat :=
  (((traceOf ms).filterMap handleEnded).length, ((traceOf ms).filter isShare).length)

/-- Whether `ended` handles beside the one of `readCell`'s atomic statement,
which holds its object by a handle of its own until it completes [SHARE-2],
end along a run, `shared` shares are made, and no object is left. -/
private def counted (ended shared : Nat) (ms : List (Machine SourcePt)) : List String :=
  problem (counts ms == (ended + 1, shared)) s!"handles ended and shares made: {counts ms}" ++
    problem (((ms.getLast?.map (·.objects.filter (·.2.live))).getD []).isEmpty) "an object is live at the end of the run"

private def shareCell : String := "shared_share::<u8>(shared: &cell);"

#eval expectNone "a handle a statement makes, last in its block" <|
  runProblems "in a counted loop" (mainOf (["  for (i in 0_u64..2_u64) {", "    let step = 5_u8;", "    " ++ shareCell, "  }"] ++ readCell))
      cellOf 3 ["main"] (counted 3 2) ++
    runProblems "in a branch" (mainOf (["  if 1_u8 == 1_u8 {", "    let step = 5_u8;", "    " ++ shareCell, "  }"] ++ readCell))
      cellOf 3 ["main"] (counted 2 1) ++
    runProblems "a creation in a loop" (mainOf (["  loop {", "    shared_new::<u8>(value: 4_u8);", "    break;", "  }"] ++ readCell))
      cellOf 3 ["main"] (counted 2 0) ++
    runProblems "in an atomic block" (mainOf ["  let seen = 0_u8;", "  atomic value = &cell {", "    set seen = value^;", "    " ++ shareCell, "  }",
      "  return std::process::exit_status(code: seen);"]) cellOf 3 ["main"] (counted 2 1)

#eval expectNone "corners of a handle in a result list" <|
  byReference "three handles" "handle: Shared<u8>, made: Shared<u8>, last: Shared<u8>" s!"{share}, {create}, {share}" "more, fresh, other"
      ["more", "fresh", "other"] (fun ms => problem (made ms == [true, false, true]) s!"made {made ms}") ++
    byReference "a share, then an operation" "handle: Shared<u8>, count: u8" s!"{share}, 1_u8 +wrap 2_u8" "more, count" ["more"] ++
    runProblems "a share, then the handle it is taken of"
      (mainOf (before := pairOf "handle: Shared<u8>, given: Shared<u8>" ["  return shared_share::<u8>(shared: &cell), move cell;"] (params := "cell: Shared<u8>"))
        (["  let given = shared_share::<u8>(shared: &cell);", "  let (more, back) = pair(cell: move given);"] ++ readCell))
      (cellOf [("main", binderName "more" [2]), ("main", binderName "back" [2])]) 3 ["pair"] (counted 3 2) ++
    byValue "in a loop, under a conditional" [] ["  loop {", "    let step = 1_u8;", "    if step == 1_u8 {",
      "      return shared_share::<u8>(shared: &cell), step;", "    }", "  }"]

end UnboundHandlesTesting
