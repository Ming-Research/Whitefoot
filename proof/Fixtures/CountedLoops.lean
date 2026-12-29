import Fixtures.LoopStretches

/-!
# Counted loops whose body refers to the counter

`HeaderInfo.countsIn` reads the state of a next input of a counted loop: the counter's
version is the update's sum over the value the header gave it, and the fact that this
value is below the upper endpoint's is still there. The body may form a reference to
the counter and read through it, itself or in a call [OWN-11], and what it may not do
is write it. Each program here runs, each of its loops passes that check, and each two
visits of a header one iteration apart keep what `IterationKeeps` asks. The compiler
accepts each. In the controls the body writes the counter, by its name or through a
reference, which the compiler refuses, and the check fails.

The programs with a function's loop have the loop write part of a formal's referent,
which is then compared as the state observes it.
-/

namespace CountedLoops

open Kernel Fixture DeclaredPlaces StatementInstances SelectedReferences LoopStretches ArrivalMoments

/-- The loops of a program with a counter, each with its next inputs that pass and that
do not. -/
def counts (prm : RowParams) (text : String) : Option (List (SPos × Bool)) :=
  (treeOf text).map fun tree =>
    let σ := tracedOf (typeDeclsOf tree)
    let c : SrcCode σ := Kernel.srcCode prm (tracedParams tree) (readSource tree)
    (headerInputs c (stateAt c ObligationProblem.derives)).filterMap fun (q, _, h, entering, input) =>
      if h.counted.isSome then some (q.pos, h.countsIn entering input) else none

def allCount (prm : RowParams) (text : String) : Bool :=
  (counts prm text).any fun cs => !cs.isEmpty && cs.all (·.2)

/-- A reference to the counter, read through. -/
def counterRead : String := program ""
  ["  let k = 1_u64;", "  let m = 5_u64;", "  for (i in 0_u64..3_u64) {", "    let r = &i;",
   "    set k = r^;", "  }", "  let e = k;", "  let g = m;"]

#guard allCount DeclaredPlaces.params counterRead
#eval expectRun "counterRead" (fun bs => keptAt [2] 3 bs)
  (visitsAlong DeclaredPlaces.params counterRead)

/-- The update's sum made in the body first, with its operands in the other order. -/
def counterAhead : String := program ""
  ["  let k = 1_u64;", "  let m = 5_u64;", "  for (i in 0_u64..3_u64) {", "    let ahead = 1_u64 + i;",
   "    set k = ahead;", "  }", "  let e = k;", "  let g = m;"]

#guard allCount DeclaredPlaces.params counterAhead
#eval expectRun "counterAhead" (fun bs => keptAt [2] 3 bs)
  (visitsAlong DeclaredPlaces.params counterAhead)

/-- A reference to the counter, passed to a function that reads it. -/
def counterPassed : String := program ("fn peek(value: &u64) -> seen: u64 reads(value) {\n  return value^;\n}\n\n")
  ["  let k = 1_u64;", "  let m = 5_u64;", "  for (i in 0_u64..3_u64) {", "    set k = peek(value: &i);",
   "  }", "  let e = k;", "  let g = m;"]

#guard allCount DeclaredPlaces.params counterPassed
#eval expectRun "counterPassed" (fun bs => keptAt [2] 3 bs)
  (visitsAlong DeclaredPlaces.params counterPassed)

/-- A reference to the outer counter, read in an inner loop. -/
def counterInner : String := program ""
  ["  let k = 1_u64;", "  let m = 5_u64;", "  for (i in 0_u64..2_u64) {", "    let r = &i;",
   "    for (j in 0_u64..2_u64) {", "      set k = r^;", "    }", "  }", "  let e = k;", "  let g = m;"]

#guard allCount DeclaredPlaces.params counterInner
#eval expectRun "counterInner" (fun bs => keptAt [2] 2 bs && keptAt [2, 0, 1] 4 bs)
  (visitsAlong DeclaredPlaces.params counterInner)

/-- A reference to the counter that lives across an atomic statement. -/
def counterAcross : String := waiting ""
  ["  let k = 1_u64;", "  let m = 5_u64;", "  let cell = shared_new::<u64>(value: 3_u64);",
   "  for (i in 0_u64..3_u64) {", "    let r = &i;", "    atomic value = &cell {", "      set value^ = r^;",
   "    }", "    set k = r^;", "  }", "  let e = k;", "  let g = m;"]

#guard allCount atomicParams counterAcross
#eval expectRun "counterAcross" (fun bs => keptAt [3] 3 bs)
  (visitsAlong atomicParams counterAcross)

/-- A reference to the counter in one arm and to another binding in the other. -/
def counterArm : String := program ""
  ["  let k = 1_u64;", "  let m = 5_u64;", "  for (i in 0_u64..3_u64) {", "    let r = &m;",
   "    if i == 1_u64 {", "      set r = &i;", "    } else {", "      set r = &m;", "    }",
   "    set k = r^;", "  }", "  let e = k;", "  let g = m;"]

#guard allCount DeclaredPlaces.params counterArm
#eval expectRun "counterArm" (fun bs => keptAt [2] 3 bs)
  (visitsAlong DeclaredPlaces.params counterArm)

/-- An inner loop that writes through a reference it binds again, beside one to the outer
counter. -/
def writtenInside : String := program ""
  ["  let k = 1_u64;", "  let m = 5_u64;", "  let n = 6_u64;", "  for (i in 0_u64..2_u64) {",
   "    let r = &i;", "    let w = &k;", "    for (j in 0_u64..2_u64) {", "      set w^ = r^;",
   "      set w = &n;", "    }", "  }", "  let e = k;", "  let g = m;"]

#guard allCount DeclaredPlaces.params writtenInside
#eval expectRun "writtenInside" (fun bs => keptAt [3] 2 bs && keptAt [3, 0, 2] 4 bs)
  (visitsAlong DeclaredPlaces.params writtenInside)

/-- An inner loop that writes through a reference its own body binds, to one of two
bindings. The states say which, so the inner header does not list the outer counter. -/
def joinedInside : String := program ""
  ["  let k = 1_u64;", "  let m = 5_u64;", "  let n = 6_u64;", "  for (i in 0_u64..2_u64) {",
   "    for (j in 0_u64..2_u64) {", "      let w = &k;", "      if j == 1_u64 {", "        set w = &n;",
   "      } else {", "        set w = &k;", "      }", "      set w^ = i;", "    }", "  }",
   "  let e = k;", "  let g = m;"]

#guard allCount DeclaredPlaces.params joinedInside
#eval expectRun "joinedInside" (fun bs => keptAt [3] 2 bs && keptAt [3, 0, 0] 4 bs)
  (visitsAlong DeclaredPlaces.params joinedInside)

/-- The two arms of joinedInside assign w to k and n. For each omission,
check for gaps at the inner header and again after the body and increment. -/
def missesNone : Option (List (List String × List String × Bool × Bool)) := do
  let tree ← treeOf joinedInside
  let σ := tracedOf (typeDeclsOf tree)
  let c : SrcCode σ := Kernel.srcCode DeclaredPlaces.params (tracedParams tree) (readSource tree)
  let q : SPt := { fn := "main", pos := [3, 0, 0], tag := "header" }
  let .header e acts h := SymCode.into c q | none
  let targets := [binderName "k" [0], binderName "n" [2]]
  guard (targets.all fun r => (h.placesOf r).any ChangedPlace.whole)
  let some [(p, back)] := c.nexts.lookup q | none
  targets.mapM fun r => do
    let less := { h with writes := h.writes.filter (·.1 != r) }
    let code := { c with table := c.table.map fun (pt, into) =>
      (pt, if pt == q then .header e acts less else into) }
    let states := statesOf code ObligationProblem.derives
    let entering := (← states.lookup e).applyAll acts
    let start ← states.lookup q
    let input := (← states.lookup p).applyAll back
    return (less.unlisted entering start, less.unlisted entering input,
      less.countsIn entering input, less.keptByNexts entering [input])

#eval show IO Unit from do
  let gaps := missesNone
  unless gaps == some [([], [binderName "k" [0]], true, false), ([], [binderName "n" [2]], true, false)] do
    throw (IO.userError s!"joinedInside omissions (header, back edge, counts, kept): {repr gaps}")

/-- A part taken out through a reference and put back. -/
def renewed : String := program ("nocopy struct Token {\n  number: u64;\n  mark: u64;\n}\n\n" ++
  "nocopy struct Purse {\n  count: u64;\n  token: Token;\n}\n\n" ++
  "fn make_purse(first: u64) -> made: Purse pure {\n" ++
  "  let made_token = Token(number: first, mark: 4_u64);\n" ++
  "  return Purse(count: 8_u64, token: move made_token);\n}\n\n" ++
  "fn renew(old: Token) -> made: Token pure {\n" ++
  "  let next = Token(number: 5_u64, mark: 6_u64);\n  return move next;\n}\n\n")
  ["  let s = make_purse(first: 6_u64);", "  let r = &s;", "  let m = 5_u64;",
   "  for (i in 0_u64..2_u64) {", "    set r^.token = renew(old: move r^.token);", "  }",
   "  let n = s.token.number;", "  let g = m;"]

#guard allCount DeclaredPlaces.params renewed
#eval expectRun "renewed" (fun bs => keptAt [3] 2 bs)
  (visitsAlong DeclaredPlaces.params renewed)

/-! ## A loop of a function, which writes part of a formal's referent -/

def filled : String := program ("struct Pair {\n  left: u64;\n  right: u64;\n}\n\n" ++
  "fn fill(pair: &Pair, seen: &u64) -> made: u64 reads(pair.right), reads(seen), writes(pair.left) {\n" ++
  "  let m = 5_u64;\n  for (i in 0_u64..2_u64) {\n    set pair^.left = seen^;\n  }\n" ++
  "  let g = m;\n  return pair^.right;\n}\n\n")
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let v = 7_u64;", "  let a = fill(pair: &s, seen: &v);",
   "  let e = a;"]

#guard allCount DeclaredPlaces.params filled
#eval expectRun "filled" (keptAt [1] 2) (visitsAlong DeclaredPlaces.params filled "fill")

def renewedInside : String := program ("nocopy struct Token {\n  number: u64;\n  mark: u64;\n}\n\n" ++
  "nocopy struct Purse {\n  count: u64;\n  token: Token;\n}\n\n" ++
  "fn make_purse(first: u64) -> made: Purse pure {\n" ++
  "  let made_token = Token(number: first, mark: 4_u64);\n" ++
  "  return Purse(count: 8_u64, token: move made_token);\n}\n\n" ++
  "fn renew(old: Token) -> made: Token pure {\n" ++
  "  let next = Token(number: 5_u64, mark: 6_u64);\n  return move next;\n}\n\n" ++
  "fn refresh(purse: &Purse) -> made: u64 reads(purse.count), writes(purse.token) {\n" ++
  "  let m = 5_u64;\n  for (i in 0_u64..2_u64) {\n" ++
  "    set purse^.token = renew(old: move purse^.token);\n  }\n  let g = m;\n" ++
  "  return purse^.count;\n}\n\n")
  ["  let s = make_purse(first: 6_u64);", "  let a = refresh(purse: &s);", "  let e = a;",
   "  let n = s.token.number;"]

#guard allCount DeclaredPlaces.params renewedInside
#eval expectRun "renewedInside" (keptAt [1] 2) (visitsAlong DeclaredPlaces.params renewedInside "refresh")

/-! ## A body that writes the counter -/

def counterSet : String := program ""
  ["  for (i in 0_u64..2_u64) {", "    set i = 1_u64;", "  }", "  let e = 1_u64;"]

#guard counts DeclaredPlaces.params counterSet == some [([0], false)]

def counterWritten : String := program ""
  ["  for (i in 0_u64..2_u64) {", "    let r = &i;", "    set r^ = 1_u64;", "  }", "  let e = 1_u64;"]

#guard counts DeclaredPlaces.params counterWritten == some [([0], false)]

end CountedLoops
