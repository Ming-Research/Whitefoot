import Fixtures.DeclaredPlaces
import Whitefoot.StateTypes

/-!
# More runs of constructions, moved parts, updates and matches through references (#1730)

Programs beside those of `DeclaredPlaces.lean`, each where two of these forms
meet, or where one of them meets a statement form no program there has. What a
run should hold is read off the specification: a consumed part ends its whole owner
[WIN-3], an in-place update keeps it [OP-12], a match through a reference binds
references to the payloads [OWN-13], and a loop's header lists every place a
step before a next-header input may write [STATE-5].
-/

namespace DeclaredPlaces

open Kernel Fixture

/-- A program, and what bindings of `main` hold in its run, each by its name
and its statement. -/
private structure Trial where
  what : String
  text : String
  holds : List (String × SPos × Int) := []

private def Trial.failures (t : Trial) : List String :=
  problems t.what t.text ++ unfinished t.what t.text ++
    t.holds.filterMap fun (x, pos, n) =>
      if endHolds t.text x pos n then none else some s!"{t.what}: {x} never holds {n}"

private def expect (what : String) (holds : Bool) : List String :=
  if holds then [] else [s!"{what}: not so"]

/-! ## Programs that move a part [WIN-3] -/

private def tokenDecls := payDecl ++ "fn burn(old: Token) -> result: unit pure {\n  return unit;\n}\n\n" ++
  "fn raise(old: Token) -> made: Token pure {\n  let n = old.number +wrap 1_u64;\n" ++
  "  let next = Token(number: n, mark: 6_u64);\n  return move next;\n}\n\n" ++
  "fn joined(old: Token, other: Token) -> made: Token pure {\n  let n = old.number +wrap other.number;\n" ++
  "  let next = Token(number: n, mark: 6_u64);\n  return move next;\n}\n\n" ++
  "fn rich(token: Token) -> made: Bool pure {\n  return token.number == 6_u64;\n}\n\n" ++
  "fn refill(token: Token) -> made: Purse pure {\n  return Purse(count: 2_u64, token: move token);\n}\n\n"

private def withPurse (body : List String) := program tokenDecls ("  let s = make_purse(first: 6_u64);" :: body)

private def ticketCall := program (folderDecl ++ "fn reissue(old: Ticket) -> made: Ticket pure {\n  return move old;\n}\n\n")
  ["  let o = make_folder(first: 6_u64);", "  let k = 0_u64;", "  match reissue(old: move o.ticket) {", "    Blank() => {",
   "      set k = 1_u64;", "    }", "    Issued(serial: n, seat: w) => {", "      set k = n;", "    }", "  }", "  let e = k;"]

private def rebuiltByCall := withPurse ["  set s = refill(token: move s.token);", "  let c = s.count;", "  let n = s.token.number;"]

private def setByCall := withPurse ["  let k = 0_u64;", "  set k = pay(count: 1_u64, token: move s.token);", "  let e = k;"]

/-- A part of one owner moved into a field of another, which stays. -/
private def fieldToField := withPurse ["  let q = make_purse(first: 7_u64);", "  set q.token = move s.token;",
  "  let n = q.token.number;", "  let c = q.count;"]

private def twoOwners := withPurse ["  let q = make_purse(first: 7_u64);",
  "  let t = joined(old: move s.token, other: move q.token);", "  let n = t.number;"]

/-- An in-place update whose other argument is a part of another owner: the
target's owner stays and the other one ends [OP-12, WIN-3]. -/
private def updateTakingPart := withPurse ["  let q = make_purse(first: 7_u64);",
  "  set s.token = joined(old: move s.token, other: move q.token);", "  let n = s.token.number;", "  let c = s.count;"]

private def elseIfMoved := withPurse ["  let k = 0_u64;", "  if k == 1_u64 {", "    burn(old: move s.token);",
  "  } else if rich(token: move s.token) {", "    set k = 2_u64;", "  }", "  let e = k;"]

/-- An owner of the outer block ended and made again in each iteration. -/
private def loopRemade := withPurse ["  for (i in 0_u64..2_u64) {", "    burn(old: move s.token);", "    set s = make_purse(first: i);",
  "  }", "  let n = s.token.number;"]

private def movedThenBreak := withPurse ["  loop {", "    burn(old: move s.token);", "    break;", "  }", "  let e = 1_u64;"]

/-- `win3-pos-payload-move-then-reinitialized`, a declared `nocopy` struct in
place of the case's boxes. -/
private def slotRemade := program (purseDecl ++ "nocopy enum Slot {\n  Empty();\n  Held(first: Token, second: Token);\n}\n\n" ++
    "fn make_slot(low: u64) -> made: Slot pure {\n  let a = Token(number: low, mark: 0_u64);\n" ++
    "  let b = Token(number: 8_u64, mark: 0_u64);\n  return Held(first: move a, second: move b);\n}\n\n")
  ["  let slot = make_slot(low: 7_u64);", "  for (round in 0_u64..3_u64) {", "    match &slot {", "      Empty() => {",
   "        return std::process::exit_status(code: 1_u8);", "      }", "      Held(..) => {",
   "        let raised = slot.Held.second.number +wrap 1_u64;", "        let second = Token(number: raised, mark: 0_u64);",
   "        set slot = Held(first: move slot.Held.second, second: move second);", "      }", "    }", "  }",
   "  let l = slot.Held.first.number;", "  let r = slot.Held.second.number;"]

private def payloadBesidePayload := program (payDecl ++ "nocopy enum Pouch {\n  Empty();\n  Full(pass: Token, rank: u64);\n}\n\n" ++
    "fn fill(first: u64) -> made: Pouch pure {\n  let some = Token(number: first, mark: 2_u64);\n" ++
    "  return Full(pass: move some, rank: 3_u64);\n}\n\n")
  ["  let u = fill(first: 6_u64);", "  let x = pay(count: u.Full.rank, token: move u.Full.pass);", "  let y = x;"]

private def returnedCall := program (tokenDecls ++ "fn token_of(first: u64) -> made: Token pure {\n" ++
    "  let s = make_purse(first: first);\n  return raise(old: move s.token);\n}\n\n")
  ["  let t = token_of(first: 6_u64);", "  let n = t.number;"]

private def movedParameter := program (purseDecl ++ "fn unpack(purse: Purse) -> made: u64 pure {\n" ++
    "  let t = move purse.token;\n  return t.number;\n}\n\n")
  ["  let s = make_purse(first: 6_u64);", "  let x = unpack(purse: move s);", "  let y = x;"]

/-! The value forms, a result list and `propagate`. -/

private def given (k : String) := withPurse [s!"  let k = {k};", "  let t = if k == 0_u64 {", "    give move s.token;", "  } else {",
  "    give raise(old: move s.token);", "  }", "  let n = t.number;"]

private def valueIf := withPurse ["  let x = if rich(token: move s.token) {", "    give 1_u64;", "  } else {", "    give 2_u64;", "  }",
  "  let y = x;"]

private def valueMatch := program folderDecl ["  let o = make_folder(first: 6_u64);", "  let x = match move o.ticket {",
  "    Blank() => {", "      give 1_u64;", "    }", "    Issued(serial: n, seat: w) => {", "      give n;", "    }", "  }", "  let y = x;"]

private def resultList := program (purseDecl ++ "fn split(purse: Purse) -> (count: u64, token: Token) pure {\n" ++
    "  return purse.count, move purse.token;\n}\n\n" ++ "fn halves(token: Token) -> (a: u64, b: u64) pure {\n" ++
    "  return token.number, token.mark;\n}\n\n")
  ["  let s = make_purse(first: 6_u64);", "  let (c, t) = split(purse: move s);", "  let x = c;", "  let n = t.number;",
   "  let q = make_purse(first: 7_u64);", "  let (a, b) = halves(token: move q.token);", "  let y = a;", "  let z = b;"]

private def propagated := program (purseDecl ++ sumDecl ++ "fn checked(token: Token) -> made: Sum pure {\n" ++
    "  let n = token.number;\n  return Ok(value: n);\n}\n\n" ++ "fn attempt(first: u64) -> made: Sum pure {\n" ++
    "  let s = make_purse(first: first);\n  let v = propagate checked(token: move s.token);\n  return Ok(value: v);\n}\n\n")
  ["  let r = attempt(first: 6_u64);", "  let x = r.Ok.value;"]

private def moves : List Trial := [
  { what := "part moved to a scrutinee's call", text := ticketCall, holds := [("e", [3], 6)] },
  { what := "owner made again by a call", text := rebuiltByCall, holds := [("c", [2], 2), ("n", [3], 6)] },
  { what := "part moved to an assignment's call", text := setByCall, holds := [("e", [3], 7)] },
  { what := "part moved to a field", text := fieldToField, holds := [("n", [3], 6), ("c", [4], 8)] },
  { what := "parts of two owners", text := twoOwners, holds := [("n", [3], 13)] },
  { what := "update taking another owner's part", text := updateTakingPart, holds := [("n", [3], 13), ("c", [4], 8)] },
  { what := "part moved to a chained condition", text := elseIfMoved, holds := [("e", [3], 2)] },
  { what := "owner made again in a loop", text := loopRemade, holds := [("n", [2], 1)] },
  { what := "part moved before a break", text := movedThenBreak, holds := [("e", [2], 1)] },
  { what := "variant made again from its payload", text := slotRemade, holds := [("l", [2], 10), ("r", [3], 11)] },
  { what := "payload moved beside its sibling", text := payloadBesidePayload, holds := [("y", [2], 9)] },
  { what := "part moved to a returned call", text := returnedCall, holds := [("n", [1], 7)] },
  { what := "part moved out of a parameter", text := movedParameter, holds := [("y", [2], 6)] },
  { what := "part delivered", text := given "0_u64", holds := [("n", [3], 6)] },
  { what := "part delivered through a call", text := given "1_u64", holds := [("n", [3], 7)] },
  { what := "part moved to a value conditional", text := valueIf, holds := [("y", [2], 1)] },
  { what := "part moved to a value match", text := valueMatch, holds := [("y", [2], 6)] },
  { what := "part moved in result lists", text := resultList,
    holds := [("x", [2], 8), ("n", [3], 6), ("y", [6], 7), ("z", [7], 4)] },
  { what := "part moved to a propagation", text := propagated, holds := [("x", [1], 6)] },
  { what := "part moved to a starting call", text := movedToStart, holds := [("n", [2], 6)] }]

/-- Each owner a part moves out of ends right after its last part is taken,
before the value is used; an update's owner never does. -/
private def ends : List String :=
  expect "both owners end before the callee takes the parts"
    (let c := (consumed twoOwners ["s", "q", "old", "other"]).take 4
     c.take 2 == [("s", 1), ("q", 1)] && c.contains ("s", 0) && c.contains ("q", 0)) ++
  expect "the update's owner stays and the other ends"
    (let c := consumed updateTakingPart ["s", "q"]
     c.filter (·.1 == "s") == [("s", 1)] && c.filter (·.1 == "q") == [("q", 1), ("q", 0)]) ++
  ([("delivery", given "0_u64", "s"), ("delivered call", given "1_u64", "s"), ("value conditional", valueIf, "s"),
    ("value match", valueMatch, "o"), ("returned list", resultList, "purse"), ("bound list", resultList, "q"),
    ("propagation", propagated, "s"), ("start", movedToStart, "s")].flatMap fun (what, text, x) =>
      expect s!"the owner ends with its part at a {what}" (consumed text [x] == [(x, 1), (x, 0)])) ++
  -- STATE-5: the consumption and the assignment write the whole owner.
  expect "the header lists the owner made again" (headerWrites loopRemade [1] == some [(binderName "s" [0], [])]) ++
  expect "the header lists the variant made again" (headerWrites slotRemade [1] == some [(binderName "slot" [0], [])])

/-! ## Updates of copy values and constructions -/

private def updateCopyThrough := program (pairDecl ++ "fn add(a: u64, b: u64) -> made: u64 pure {\n  return a +wrap b;\n}\n\n")
  ["  let p = make_pair(first: 5_u64);", "  let r = &p;", "  set r^.left = add(a: r^.left, b: r^.right);", "  let x = p.left;",
   "  let y = p.right;"]

private def constructedField := program (pairDecl ++ "struct Frame {\n  pair: Pair;\n  tag: u64;\n}\n\n")
  ["  let p = make_pair(first: 5_u64);", "  let f = Frame(pair: p, tag: 1_u64);", "  set f.pair = Pair(left: 7_u64, right: 8_u64);",
   "  let x = f.pair.right;", "  set f.pair.right = 4_u64;", "  let y = f.pair.right;", "  let z = f.pair.left;", "  let e = z;"]

/-- A construction keeps the value its field was given. -/
private def constructedKept := program pairDecl ["  let k = 1_u64;", "  let p = Pair(left: k, right: 2_u64);", "  set k = 5_u64;",
  "  let x = p.left;", "  if x == 1_u64 {", "    set p = Pair(left: 3_u64, right: 4_u64);", "  }", "  let z = p.left;", "  let e = z;"]

/-- A field named `len` beside an array: the field is borrowed and read through
the reference, and the array's length is a measure [MSR-1, OP-15]. -/
private def lengthField := program ("struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n  len: u64;\n}\n\n" ++
    "fn make_row(first: u64) -> made: Row pure {\n  let zeros = array_filled::<u64, 3>(value: first);\n" ++
    "  return Row(used: 2_u64, cells: zeros, len: 7_u64);\n}\n\n")
  ["  let v = make_row(first: 6_u64);", "  let n = &v.len;", "  let x = n^;", "  let r = &v;", "  let q = &r^.len;", "  let y = q^;",
   "  let z = v.cells.len;", "  let e = v.len;", "  let g = e;"]

-- A step is the measure of an array's length and the field of a struct's.
#guard (treeOf lengthField).any fun tree =>
  let src := readSource tree
  let lengths := (src.fns.flatMap fun f => (typedExprs f).map (·.2)).filterMap fun e =>
    (e.kids.head?.bind (·.kids.head?)).bind fun p => (namedLast? p).bind fun (_, s) =>
      if s.tokens.any (·.text == "len") then some ((params.measure src s).isSome, (params.step src s).isSome) else none
  lengths.contains (true, false) && lengths.contains (false, true) && lengths.all fun (m, f) => m != f

private def values : List Trial := [
  { what := "field named as a measure, borrowed", text := lengthField,
    holds := [("x", [2], 7), ("y", [5], 7), ("z", [6], 3), ("e", [7], 7)] },
  { what := "copy field updated through a reference", text := updateCopyThrough, holds := [("x", [3], 8), ("y", [4], 3)] },
  { what := "construction in a field", text := constructedField, holds := [("x", [3], 8), ("y", [5], 4), ("z", [6], 7)] },
  { what := "construction kept", text := constructedKept, holds := [("x", [3], 1), ("z", [5], 3)] }]

private def derived : List String :=
  expect "a field of a constructed field" (derivedValues constructedField [4] "x" [3, 5, 7, 8] == [8]) ++
  expect "a field written after its construction" (derivedValues constructedField [6] "y" [3, 4, 7, 8] == [4]) ++
  expect "a sibling of a field written after its construction"
    ((derivedValues constructedField [7] "z" [3, 4, 5, 8]).isEmpty) ++
  expect "a constructed field after its operand changed" (derivedValues constructedKept [4] "x" [1, 2, 5] == [1]) ++
  expect "a constructed field after a join" (!(derivedValues constructedKept [6] "z" [1, 2, 4]).contains 1)

/-! ## Matches through a reference [OWN-13] -/

private def bumpDecl := "fn bump(slot: &u64) -> result: unit writes(slot) {\n  set slot^ = 9_u64;\n  return unit;\n}\n\n"

/-- The arm `Taken` of a match on `scrutinee` runs `arm`. -/
private def takenArm (scrutinee : String) (arm : List String) : List String :=
  [s!"  match {scrutinee} \{", "    Missing() => {", "    }", "    Taken(amount: a, spare: b) => {"] ++ arm ++ ["    }", "  }"]

private def matchParameter := program (choiceDecl ++ "fn spare_of(slot: &Choice) -> made: u64 reads(slot) {\n  match slot^ {\n" ++
    "    Missing() => {\n      return 1_u64;\n    }\n    Taken(amount: a, spare: b) => {\n      return b^;\n    }\n  }\n}\n\n")
  ["  let m = choose(count: 6_u64);", "  let x = spare_of(slot: &m);", "  let y = x;"]

private def matchParameterField := program (choiceDecl ++ pairDecl ++ deepDecl ++
    "fn amount_of(slot: &Deep) -> made: u64 reads(slot) {\n  match slot^.Nested.inner {\n" ++
    "    Missing() => {\n      return 1_u64;\n    }\n    Taken(amount: a, spare: b) => {\n      return a^;\n    }\n  }\n}\n\n")
  ["  let d = deepen(count: 6_u64);", "  let x = amount_of(slot: &d);", "  let y = x;"]

/-- A binder that is a reference, matched through in its turn. -/
private def matchBinder := program (choiceDecl ++ pairDecl ++ deepDecl) (["  let d = deepen(count: 6_u64);", "  let r = &d;",
  "  let k = 0_u64;", "  let j = 0_u64;", "  match r^ {", "    Flat() => {", "    }", "    Nested(inner: c, pair: q) => {",
  "      set j = q^.right;"] ++ (takenArm "c^" ["      set k = a^;"]).map ("    " ++ ·) ++ ["    }", "  }", "  let e = k;", "  let g = j;"])

private def matchRebound := program choiceDecl (["  let m = choose(count: 6_u64);", "  let n = choose(count: 5_u64);", "  let r = &m;",
  "  set r = &n;", "  let k = 0_u64;"] ++ takenArm "r^" ["      set k = a^;"] ++ ["  let e = k;"])

/-- A binder reads what its payload holds when it is read, as it is a
reference and no copy. -/
private def matchThenWrite := program choiceDecl (["  let m = choose(count: 6_u64);", "  let r = &m;", "  let k = 0_u64;"] ++
  takenArm "r^" ["      set m.Taken.amount = 9_u64;", "      set k = a^;"] ++ ["  let e = k;"])

private def matchInteger := program "" ["  let k = 1_u64;", "  let r = &k;", "  let e = 0_u64;", "  match r^ {", "    0_u64 => {",
  "      set e = 5_u64;", "    }", "    1_u64 => {", "      set e = 6_u64;", "    }", "    else => {", "      set e = 7_u64;", "    }", "  }",
  "  let z = e;"]

private def binderToCall := program (choiceDecl ++ bumpDecl) (["  let m = choose(count: 6_u64);", "  let r = &m;"] ++
  takenArm "r^" ["      bump(slot: a);"] ++ ["  let e = m.Taken.amount;"])

/-- A callee writes a payload through a match's binder in a loop. -/
private def binderToCallInLoop := program (choiceDecl ++ bumpDecl) (["  let m = Taken(amount: 1_u64, spare: 2_u64);", "  let r = &m;",
  "  for (i in 0_u64..2_u64) {"] ++ (takenArm "r^" ["      bump(slot: a);"]).map ("  " ++ ·) ++
  ["  }", "  let e = m.Taken.amount;", "  let g = e;"])

private def matches_ : List Trial := [
  { what := "match through a parameter", text := matchParameter, holds := [("y", [2], 2)] },
  { what := "match below a parameter", text := matchParameterField, holds := [("y", [2], 6)] },
  { what := "match through a binder", text := matchBinder, holds := [("e", [5], 6), ("g", [6], 3)] },
  { what := "match through a rebound reference", text := matchRebound, holds := [("e", [6], 5)] },
  { what := "payload written after the match", text := matchThenWrite, holds := [("e", [4], 9)] },
  { what := "integer matched through a reference", text := matchInteger, holds := [("z", [4], 6)] },
  { what := "binder passed to a call", text := binderToCall, holds := [("e", [3], 9)] },
  { what := "binder passed to a call in a loop", text := binderToCallInLoop, holds := [("e", [3], 9)] }]

/-- The header lists the payload the callee writes [STATE-5, CALL-6], so that
what the payload held before the loop is not read after it. -/
private def headers : List String :=
  expect "the header lists a payload written through a binder"
    ((headerWrites binderToCallInLoop [2]).any (·.contains (binderName "m" [0], [".Taken.amount"]))) ++
  expect "a payload's value before the loop is not derived after it"
    (!(derivedValues binderToCallInLoop [4] "e" [1, 9]).contains 1)

/-! ## Other references a loop writes through [STATE-5, REF-1]

Each program holds 1 at a place before its loop, which writes it through a
reference, and reads it into `e` after the loop. -/

private structure WritingLoop where
  what : String
  text : String
  loop : SPos
  writes : List (String × List String)
  /-- The statement that binds `e`; the next one follows it. -/
  read : Nat
  held : Int := 9

private def WritingLoop.failures (l : WritingLoop) : List String :=
  let listed := (headerWrites l.text l.loop).getD []
  expect s!"{l.what}: the header lists what the loop writes, and it lists {listed}"
    (listed.length == l.writes.length && l.writes.all listed.contains) ++
  expect s!"{l.what}: the state after the loop does not keep the old value" (derivedValues l.text [l.read + 1] "e" [1]).isEmpty ++
  expect s!"{l.what}: the run holds {l.held}" (endHolds l.text "e" [l.read] l.held)

private def taken := "  let m = Taken(amount: 1_u64, spare: 2_u64);"

private def shoreDecl := "enum Shore {\n  Near(gap: u64, dist: u64);\n  Far(span: u64);\n}\n\n"

private def twice (body : List String) : List String := ["  for (i in 0_u64..2_u64) {"] ++ body.map ("  " ++ ·) ++ ["  }"]

private def writingLoops : List WritingLoop := [
  { what := "loop in the arm", loop := [2, 1, 0], read := 3, writes := [(binderName "m" [0], [".Taken.amount"])],
    text := program choiceDecl ([taken, "  let r = &m;"] ++ takenArm "r^" ((twice ["  set a^ = 9_u64;"]).map ("    " ++ ·)) ++
      ["  let e = m.Taken.amount;", "  let g = e;"]) },
  { what := "binder of a reference the match forms", loop := [1], read := 2, writes := [(binderName "m" [0], [".Taken.amount"])],
    text := program choiceDecl ([taken] ++ twice (takenArm "&m" ["      set a^ = 9_u64;"]) ++
      ["  let e = m.Taken.amount;", "  let g = e;"]) },
  { what := "binder of a match through a binder", loop := [4], read := 5,
    writes := [(binderName "d" [2], [".Nested.inner", ".Taken.amount"])],
    text := program (choiceDecl ++ pairDecl ++ deepDecl) ([taken, "  let p = Pair(left: 5_u64, right: 6_u64);",
      "  let d = Nested(inner: m, pair: p);", "  let r = &d;"] ++
      twice (["  match r^ {", "    Flat() => {", "    }", "    Nested(inner: c, pair: q) => {"] ++
        (takenArm "c^" ["      set a^ = 9_u64;"]).map ("    " ++ ·) ++ ["    }", "  }"]) ++
      ["  let e = d.Nested.inner.Taken.amount;", "  let g = e;"]) },
  { what := "one name in two arms", loop := [2], read := 3,
    writes := [(binderName "s" [0], [".Near.dist"]), (binderName "s" [0], [".Far.span"])],
    text := program shoreDecl (["  let s = Near(gap: 2_u64, dist: 1_u64);", "  let r = &s;"] ++
      twice ["  match r^ {", "    Near(gap: g, dist: v) => {", "      set v^ = 9_u64;", "    }", "    Far(span: v) => {",
        "      set v^ = 8_u64;", "    }", "  }"] ++ ["  let e = s.Near.dist;", "  let g = e;"]) },
  { what := "element", loop := [2], read := 3, writes := [(binderName "v" [0], ["[*]"])],
    text := program "" (["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let h = &v[1_u64];"] ++ twice ["  set h^ = 9_u64;"] ++
      ["  let e = v[1_u64];", "  let g = e;"]) },
  { what := "update through a binder", loop := [2], read := 3, held := 3, writes := [(binderName "m" [0], [".Taken.amount"])],
    text := program (choiceDecl ++ "fn raised(old: u64) -> made: u64 pure {\n  return old +wrap 1_u64;\n}\n\n")
      ([taken, "  let r = &m;"] ++ twice (takenArm "r^" ["      set a^ = raised(old: a^);"]) ++
        ["  let e = m.Taken.amount;", "  let g = e;"]) },
  { what := "reference set again in the loop", loop := [3], read := 4,
    writes := [(binderName "r" [2], []), (binderName "n" [1], []), (binderName "c" [0], [])],
    text := program "" (["  let c = 0_u64;", "  let n = 1_u64;", "  let r = &c;"] ++ twice ["  set r^ = 9_u64;", "  set r = &n;"] ++
      ["  let e = n;", "  let g = e;"]) }] ++
  [[2], [2, 0, 0]].map fun loop =>
    { what := s!"loop in a loop, at {loop}", loop, read := 3, writes := [(binderName "p" [0], [".left"])],
      text := program pairDecl (["  let p = Pair(left: 1_u64, right: 2_u64);", "  let h = &p.left;"] ++
        twice (twice ["  set h^ = 9_u64;"]) ++ ["  let e = p.left;", "  let g = e;"]) }

/-- A loop of a callee writes a part of its parameter's referent. -/
private def parameterLoop := program (pairDecl ++ "fn settle(slot: &Pair) -> result: unit writes(slot) {\n" ++
  "  let q = &slot^.left;\n  for (i in 0_u64..2_u64) {\n    set q^ = 9_u64;\n  }\n  return unit;\n}\n\n") []

/-! A reference to a run of elements names the run's own: its element 0 is
the root's element at the run's start, not the root's element 0 [REF-4]. -/

/-- What the edge of `let x = part^[0_u64];` reads, where `part` is `borrow`:
by root and path length, read off the statement's own edges. -/
private def readBelow (borrow : String) : Option (List (String × Nat)) := do
  let tree ← treeOf (program "" ["  let v = array_filled::<u64, 3>(value: 1_u64);", s!"  let part = {borrow};",
    "  let x = part^[0_u64];", "  let y = x;"])
  let src := readSource tree
  let d := typeDeclsOf tree
  let f ← src.fn? "main"
  let [e] := symEdgesOf params (sourceParams src (fnInfos tree src d) d) src f { fn := "main", pos := [2] } | none
  return e.acts.filterMap fun
    | .read _ r p => some (r, p.length)
    | _ => none

private def otherReferences : List String :=
  writingLoops.flatMap WritingLoop.failures ++
  expect "the header lists a part of a parameter's referent"
    ((treeOf parameterLoop).any fun tree =>
      match SymCode.into (symOf tree) { fn := "settle", pos := [1], tag := "header" } with
      | .header _ _ h => (h.writes.filter fun w => h.counted.map (·.root) != some w.1).map (fun (r, p) => (r, placeText p)) == [(referentName "slot", [".left"])]
      | _ => false) ++
  expect "a call through a binder outside a loop replaces the payload's value"
    (derivedValues (program (choiceDecl ++ bumpDecl) ([taken, "  let r = &m;"] ++ takenArm "r^" ["      bump(slot: a);"] ++
      ["  let e = m.Taken.amount;", "  let g = e;"])) [4] "e" [1]).isEmpty ++
  expect "an element of a whole array read through a reference is the array's"
    ((readBelow "&v").any (·.contains (binderName "v" [0], 1))) ++
  expect s!"an element of a run is not read at the same offset of its root, and the edge reads {readBelow "&v[1_u64..3_u64]"}"
    ((readBelow "&v[1_u64..3_u64]").any fun rs => !rs.isEmpty && !rs.contains (binderName "v" [0], 1))

#eval show IO Unit from do
  let bad := (moves ++ values ++ matches_).flatMap Trial.failures ++ ends ++ derived ++ headers ++ otherReferences
  unless bad.isEmpty do throw (IO.userError ("more declared places: " ++ " | ".intercalate bad))

/-! ## An input a join leaves out [STATE-4]

The basis finds the inner arm's state contradictory, so the join after it is
made without it. The arm moves one binding of the block outside, as every other
way to the end does [LIV-1], and moves a part of another and makes that owner
again. A moved binding stays a root of the state, so that input has each root
the join has, as `Into.formedIn` asks (`State.hasRootsOf`). -/

private def movedInLeftOut := withPurse ["  let t = Token(number: 5_u64, mark: 1_u64);", "  let k = s.count;", "  let n = 0_u64;",
  "  if k <= 3_u64 {", "    if k > 5_u64 {", "      burn(old: move s.token);", "      set s = make_purse(first: 1_u64);",
  "      burn(old: move t);", "      set n = 1_u64;", "    } else {", "      burn(old: move t);", "    }", "    set n = 2_u64;",
  "  } else {", "    burn(old: move t);", "  }", "  let e = n;"]

/-- The joins of a program that leave an input out: whether each has a root of
the binding `x` of the statement at `pos`. -/
private def leavingOut (text x : String) (pos : SPos) : List Bool :=
  (treeOf text).toList.flatMap fun tree =>
    let c := symOf tree
    let states := Kernel.statesOf c srcDerives
    c.table.filterMap fun (q, i) => match i with
      | .join _ _ inputs =>
        let ends := inputs.filterMap fun (p, acts) => (states.lookup p).map (·.applyAll acts)
        if ends.any (basisContradictory _) then
          some ((states.lookup q).any fun st => (st.rootVer (binderName x pos)).isSome)
        else none
      | _ => none

#eval show IO Unit from do
  let bad := Trial.failures { what := "moved in an arm left out", text := movedInLeftOut, holds := [("e", [5], 0)] }
  unless bad.isEmpty do throw (IO.userError ("moves in an input left out: " ++ " | ".intercalate bad))
#guard leavingOut movedInLeftOut "t" [1] == [true]
#guard leavingOut movedInLeftOut "s" [0] == [true]

end DeclaredPlaces

namespace DeclaredPlaces
open Kernel Fixture

private def arrayLength := program "" [
  "  let v = array_filled::<u64, 3>(value: 6_u64);",
  "  let n = &v.len;", "  let x = n^;", "  let y = x;"]

private def wordTrial : RowParams :=
  { params with
    step := fun src s =>
      match (params.measure src s) with
      | some (.word [i]) => some i
      | _ => params.step src s }

private def atLength (prm : RowParams) : Bool :=
  (treeOf arrayLength).any fun tree => (machines { source := readSource tree, params := prm }).any fun m =>
    match m.store.get? (Place.binding ([], 0) (binderName "n" [1])) with
    | some (.ref p []) => p == (Place.binding ([], 0) (binderName "v" [0])).below [Layout.len]
    | _ => false

#eval ("address, value, facts before", atLength params, endHolds arrayLength "x" [2] 3, derivedValues arrayLength [3] "x" [2, 3, 6])
#eval ("address, value from word", atLength wordTrial, endHolds arrayLength "x" [2] 3 wordTrial, endHolds arrayLength "x" [2] 6 wordTrial)

/-- Try a tagged container target in the state before the borrow. -/
private def taggedTrial : Option (Bool × Bool × Bool × List Int) := do
  let tree ← treeOf arrayLength
  let st ← (Kernel.statesOf (symOf tree) srcDerives).lookup { fn := "main", pos := [1] }
  let root := binderName "v" [0]
  let ver ← st.rootVer root
  let t : RefTarget := { cond := [], root, ver, path := [], entriesLength := true }
  let ty := (sourceStateSettingOf (typeDeclsOf tree)).int 64 false
  let ordinary := (st.refReadAt ty "n" [] "n" t).isSome
  let st := st.perform (.measureAt "direct" root [] "len")
  let st := st.perform (.measureAt "alias" t.root t.path "len")
  let st := st.declare "x" "x" "alias" "x version"
  let derived := ([2, 3, 6] : List Int).filter fun n =>
    [Cmp.ge, .le].all fun op => srcDerives st (.holds .localInvariant 0 (.rel (.cmp op (.name "x") (.lit 64 false n))) none)
  return (t.writable, ordinary, st.canon "direct" == st.canon "alias", derived)

#eval ("writable, ordinary read, same measure, derivable", taggedTrial)

private def headerTrial : Bool × Bool × Bool :=
  let root := binderName "v" [0]
  let t : RefTarget := { cond := [], root, ver := "v0", path := [], entriesLength := true }
  let base : HeaderLoc := { root, steps := [] }
  let word : HeaderLoc := { root, steps := [.place (.field "len")] }
  (base.describes t, word.describes t, word.describes { t with path := [.field "len"] })

#eval ("entry flag alone seen as base, as length, as ordinary field", headerTrial)
end DeclaredPlaces
