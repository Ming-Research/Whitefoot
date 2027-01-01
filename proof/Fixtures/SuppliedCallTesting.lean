import Fixtures.SuppliedCallConditions

/-!
# States over library and host calls combined with other forms (#2023)

`SuppliedCallStates.lean` has each statement form once, outside atomic blocks
and with borrows of whole bindings. Here the calls stand in atomic blocks and
on the edges that leave one, move parts, sit in loops, and take references that
come from a parameter, a variable or a field. The oracle is the machine: at
each point of a run the state must agree with the store. What a state may and
may not derive is worked out from the draft's rules named beside each check.
-/

namespace SuppliedCallTesting

open Kernel Kernel.Prelude Fixture CallForms CallFormsTesting SuppliedCallStates SuppliedCallConditions

private def u8 : Ty := .int 8 false
private def owned (xs : List String) (t : Ty) : List (String × MT) := xs.map (·, .owned t)
private def refs (xs : List String) (t : Ty) : List (String × MT) := xs.map (·, .ref (.one t))
private def text (before body : List String) (waits : String := "") : String :=
  FirstCaseCorners.textOf (before ++ mainOf body waits)

/-! ## Atomic blocks, parts and joins -/

private def ticketOwn : List (String × Decl) :=
  [("Ticket", { record [("value", u8)] with modifier := .nocopy }), ("Halves", record [("kept", ownTy "Ticket"), ("seen", u8)]),
   ("parts results", record [("a", u8), ("b", u8), ("c", ownTy "Ticket")])]

private def combined : List Prog := [
  { what := "library calls in an atomic block", text := inAtomic, env := ends 0 8
    picks := [("shared_new", [u8], []), ("box_new", [u8], []), ("box_new", [u8], []), ("shared_close", [u8], [])]
    tys := owned ["cell"] (shared u8) ++ refs ["value"] u8 ++ owned ["b"] (boxed u8) ++ owned ["n", "v"] u8 },
  { what := "calls whose results leave an atomic block", text := leavingWithCalls, env := ends 0 80
    picks := [("box_new", [u8], []), ("shared_new", [u8], []), ("shared_share", [u8], []), ("box_new", [u8], []), ("box_new", [u8], [])]
    handles := [("both", "cell"), ("main", binderName "cell" [0])]
    own := [("both results", record [("boxed", boxed u8), ("before", u8), ("after", u8)])]
    tys := owned ["cell", "other"] (shared u8) ++ refs ["value"] u8 ++ owned ["first", "boxed"] (boxed u8) ++
      owned ["c"] Ty.bool ++ owned ["x", "seen", "before", "after", "n"] u8 },
  { what := "a result list that moves two parts", text := twoParts, env := ends 0 224, own := ticketOwn
    tys := owned ["p", "q", "t", "f"] (ownTy "Ticket") ++ owned ["x", "y"] (ownTy "Halves") ++ refs ["r"] u8 ++
      owned ["w", "d", "e", "g", "n"] u8 },
  { what := "a discarded library call that takes a part", text := partArgument, env := ends 0 4
    picks := [("shared_new", [u8], []), ("release", [shared u8], [])]
    own := [("Holder", record [("cell", shared u8), ("seen", u8)])]
    tys := owned ["c"] (shared u8) ++ owned ["h"] (ownTy "Holder") ++ owned ["s"] u8 },
  -- OP-12, SHARE-2: the host's result replaces the state the block holds.
  { what := "a host call that updates an atomic state", env := answering [(([], 0), codeV 8), (([], 1), statusV 8)]
    text := text [] ["  let cell = shared_new::<u8>(value: 5_u8);", "  let n = 0_u8;", "  atomic value = &cell {",
      "    set value^ = std::probe::step(value: value^, by: 3_u8);", "    set n = value^;", "  }", exits "n"] " waits"
    picks := [("shared_new", [u8], [])], handles := [("main", binderName "cell" [0])]
    tys := owned ["cell"] (shared u8) ++ refs ["value"] u8 ++ owned ["n"] u8 },
  -- WAIT-3: both starts are joined at the first statement that names either.
  { what := "two started closes", env := ends 0 47
    text := text [] ["  let g = shared_new::<u8>(value: 4_u8);", "  let h = shared_new::<u8>(value: 7_u8);",
      "  let p = spawn shared_close::<u8>(shared: move g);", "  let q = spawn shared_close::<u8>(shared: move h);",
      "  let n = 0_u8;", "  match q {", "    Some(value: v) => {", "      set n = v;", "    }", "    None() => {", "    }", "  }",
      "  match p {", "    Some(value: w) => {", "      let t = w *wrap 10_u8;", "      set n = n +wrap t;", "    }",
      "    None() => {", "    }", "  }", exits "n"] " waits"
    picks := [("shared_new", [u8], []), ("shared_new", [u8], []), ("shared_close", [u8], []), ("shared_close", [u8], [])]
    tys := owned ["g", "h"] (shared u8) ++ owned ["p", "q"] (optional u8) ++ owned ["n", "v", "w", "t"] u8 },
  { what := "a match on a host outcome", env := ends 0 6 [errV 6] [.owned (codeV 50)]
    text := text [] ["  let x = 1_u8;", "  let n = 0_u8;", "  match std::probe::attempt(into: &x, n: 3_u8) {",
      "    Ok(value: a) => {", "      set n = 9_u8;", "    }", "    Err(error: b) => {", "      set n = b;", "    }", "  }",
      exits "n"] " waits"
    tys := owned ["x", "n", "a", "b"] u8 },
  { what := "two calls of one host function in a list", env := answering [(([], 0), codeV 3), (([], 1), codeV 5), (([], 2), statusV 35)]
    text := text ["fn pair(b: u8) -> (first: u8, second: u8) pure {",
        "  return std::probe::step(value: b, by: 1_u8), std::probe::step(value: 4_u8, by: b);", "}", ""]
      ["  let (a, c) = pair(b: 2_u8);", "  let t = a *wrap 10_u8;", "  let s = t +wrap c;", exits "s"]
    own := [("pair results", record [("first", u8), ("second", u8)])], tys := owned ["b", "a", "c", "t", "s"] u8 }]

#eval report "calls combined with other forms" combined

/-! ## Windows -/

private def slotsNew : Pick := ("slots_new", [u8], [.lit 1])
private def place : Pick := ("place_back", [slots1, u8], [])
private def take : Pick := ("take_back", [slots1, u8], [])

private def windowed (what : String) (picks : List Pick) (body : List String) (before : List String := []) (code : Int := 7) : Prog :=
  { what, env := ends 0 code, picks, text := text before (["  let w = slots_new::<u8, 1>();"] ++ body ++ [exits s!"{code}_u8"])
    tys := owned ["w"] slots1 ++ owned ["x", "y", "v"] u8 ++ refs ["r"] slots1, through := [("push", ["r"])] }

private def placeOf (r v : String) : String := s!"  place_back(window: {r}, value: {v});"

/-- A value placed and taken twice: the second place needs the room the take
leaves, and the taken element is the placed one [OP-17], which the run compares. -/
def cycle : Prog := windowed "a value placed and taken" [slotsNew, place, take, place, take]
  [placeOf "&w" "7_u8", "  let x = take_back(window: &w);", placeOf "&w" "9_u8", "  let y = take_back(window: &w);"]

/-- A reference variable names the window. -/
def byVariable : Prog := windowed "a window by a reference variable" [slotsNew, place, take]
  ["  let r = &w;", placeOf "r" "7_u8", "  let x = take_back(window: r);"]

private def push (owes : List String) : List String :=
  ["fn push(r: &Slots<u8, 1>, v: u8) -> done: unit writes(r)" ++
      (if owes.isEmpty then " {" else " contract {")] ++ owes ++ (if owes.isEmpty then [] else ["} {"]) ++
    [placeOf "r" "v", "  return unit;", "}", ""]

/-- A function of the source places through its parameter, whose room is its
requirement [REL-3]. The instances are named in the order of the text. -/
private def byParameter (owes : List String) : Prog := windowed "a window by a parameter" [place, slotsNew]
  ["  push(r: &w, v: 7_u8);"] (push owes)

#eval report "windows" [cycle, byVariable, byParameter ["  requires r^.len < r^.cap;"]]

def twoSlots : Prog :=
  let slot := Ty.prelude "Slots" [u8] [.lit 2]
  { what := "the last of two filled slots", env := ends 0 9
    picks := [("slots_new", [u8], [.lit 2]), ("place_back", [slot, u8], []),
      ("place_back", [slot, u8], []), ("take_back", [slot, u8], [])]
    text := text [] ["  let w = slots_new::<u8, 2>();", placeOf "&w" "7_u8", placeOf "&w" "9_u8",
      "  let x = take_back(window: &w);", exits "x"]
    tys := owned ["w"] slot ++ owned ["x"] u8 }

/-- A window's elements come back in the reverse of the order they went in [OP-17]. With
`again`, a placement in the slot the first take left comes between, and is taken first. -/
def allTaken (again : Bool) : Prog :=
  let slot := Ty.prelude "Slots" [u8] [.lit 2]
  let put : Pick := ("place_back", [slot, u8], [])
  let take : Pick := ("take_back", [slot, u8], [])
  { what := if again then "a slot filled again above another" else "both of two filled slots", env := ends 0 7
    picks := [("slots_new", [u8], [.lit 2]), put, put, take] ++ (if again then [put, take] else []) ++ [take]
    text := text [] (["  let w = slots_new::<u8, 2>();", placeOf "&w" "7_u8", placeOf "&w" "9_u8",
      "  let x = take_back(window: &w);"] ++
      (if again then [placeOf "&w" "3_u8", "  let z = take_back(window: &w);"] else []) ++
      ["  let y = take_back(window: &w);", exits "y"])
    tys := owned ["w"] slot ++ owned ["x", "y", "z"] u8 }

#eval report "filled slots" [twoSlots, allTaken false, allTaken true]

/-- The program with a claim about its last result written before its return. -/
def claiming (p : Prog) (claim : String) : Prog :=
  let what := s!"{p.what}, claiming {claim}"
  { p with what, text := p.text.replace "  return std::process" s!"  invariant same: {claim};\n  return std::process" }

def takenOnce : Prog := windowed "a value placed and taken once" [slotsNew, place, take]
  [placeOf "&w" "7_u8", "  let x = take_back(window: &w);"]

/-- Rows at both ends of one window of the capacity `cap`, then the value of `result`
returned. A ring also takes rows at its front, which shift every element [OP-17]. -/
private def atEnds (what : String) (ring : Bool) (cap : Nat) (rows body : List String) (result : String)
    (code : Int) : Prog :=
  let shape := Ty.prelude (if ring then "Ring" else "Slots") [u8] [.lit cap]
  let make := if ring then "ring_new" else "slots_new"
  { what, env := ends 0 code, picks := (make, [u8], [.lit cap]) :: rows.map ((·, [shape, u8], []))
    text := text [] ([s!"  let w = {make}::<u8, {cap}>();"] ++ body ++ [exits result])
    tys := owned ["w"] shape ++ owned ["x", "y"] u8
    -- A ring's offset reaches its slot through the head [TYPE-12].
    typed := fun prm => if ring then { prm with subscript := fun _ _ => some (Kernel.siteSubscript "Ring") } else prm }

private def frontOf (v : String) : String := s!"  place_front(window: &w, value: {v});"
private def taking (x : String) (row : String := "take_back") : String := s!"  let {x} = {row}(window: &w);"
private def setFirst : String := "  set w[0_u64] = 9_u8;"

def frontOnly : Prog := atEnds "a value placed at the front and taken at the back" true 1
  ["place_front", "take_back"] [frontOf "7_u8", taking "x"] "x" 7

def backThenFront : Prog := atEnds "a value placed at the front before another" true 2
  ["place_back", "place_front", "take_back", "take_back"]
  [placeOf "&w" "7_u8", frontOf "9_u8", taking "x", taking "y"] "y" 9

def frontThenBack : Prog := atEnds "a value placed at the back after one at the front" true 2
  ["place_front", "place_back", "take_back", "take_back"]
  [frontOf "7_u8", placeOf "&w" "9_u8", taking "x", taking "y"] "y" 7

def twoFronts : Prog := atEnds "two values placed at the front" true 2
  ["place_front", "place_front", "take_back", "take_back"]
  [frontOf "7_u8", frontOf "9_u8", taking "x", taking "y"] "y" 9

def takenInFront : Prog := atEnds "an element taken in front of another" true 2
  ["place_back", "place_front", "take_front", "take_back"]
  [placeOf "&w" "7_u8", frontOf "9_u8", taking "y" "take_front", taking "x"] "x" 7

def overwritten : Prog := atEnds "an element written over before it is taken" false 1
  ["place_back", "take_back"] [placeOf "&w" "7_u8", setFirst, taking "x"] "x" 9

def belowTaken : Prog := atEnds "an element written over below another" false 2
  ["place_back", "place_back", "take_back", "take_back"]
  [placeOf "&w" "7_u8", placeOf "&w" "5_u8", setFirst, taking "x", taking "y"] "y" 9

def frontWritten : Prog := atEnds "an element placed at the front and written over" true 2
  ["place_back", "place_front", "take_back", "take_back"]
  [placeOf "&w" "7_u8", frontOf "5_u8", setFirst, taking "x", taking "y"] "y" 9

#eval report "windows with rows at both ends and writes at an offset" [frontOnly, backThenFront,
  frontThenBack, twoFronts, takenInFront, overwritten, belowTaken, frontWritten]

/-- Claims a source makes of what it took. A wrong one has the refusal of its invariant,
named by the point before it. -/
def claims : List (Prog × String × Option String) := [
  (takenOnce, "x == 7_u8", none), (takenOnce, "x == 9_u8", some "main at [2], phase 0, edge 0 invariant 0: refused"),
  (byVariable, "x == 7_u8", none), (byVariable, "x == 9_u8", some "main at [3], phase 0, edge 0 invariant 0: refused"),
  (cycle, "y == 9_u8", none), (cycle, "y == 7_u8", some "main at [4], phase 0, edge 0 invariant 0: refused"),
  (twoSlots, "x == 9_u8", none), (twoSlots, "x == 7_u8", some "main at [3], phase 0, edge 0 invariant 0: refused"),
  (allTaken false, "y == 7_u8", none),
  (allTaken false, "y == 9_u8", some "main at [4], phase 0, edge 0 invariant 0: refused"),
  (allTaken true, "z == 3_u8", none), (allTaken true, "y == 7_u8", none),
  (allTaken true, "y == 3_u8", some "main at [6], phase 0, edge 0 invariant 0: refused"),
  (frontOnly, "x == 7_u8", none), (frontOnly, "x == 9_u8", some "main at [2], phase 0, edge 0 invariant 0: refused"),
  (backThenFront, "x == 7_u8", none), (backThenFront, "y == 9_u8", none),
  (backThenFront, "x == 9_u8", some "main at [4], phase 0, edge 0 invariant 0: refused"),
  (backThenFront, "y == 7_u8", some "main at [4], phase 0, edge 0 invariant 0: refused"),
  (frontThenBack, "x == 9_u8", none), (frontThenBack, "y == 7_u8", none),
  (frontThenBack, "x == 7_u8", some "main at [4], phase 0, edge 0 invariant 0: refused"),
  (frontThenBack, "y == 9_u8", some "main at [4], phase 0, edge 0 invariant 0: refused"),
  (twoFronts, "x == 7_u8", none), (twoFronts, "y == 9_u8", none),
  (twoFronts, "y == 7_u8", some "main at [4], phase 0, edge 0 invariant 0: refused"),
  (takenInFront, "x == 7_u8", none),
  (takenInFront, "x == 9_u8", some "main at [4], phase 0, edge 0 invariant 0: refused"),
  (overwritten, "x == 9_u8", none), (overwritten, "x == 7_u8", some "main at [3], phase 0, edge 0 invariant 0: refused"),
  (belowTaken, "x == 5_u8", none), (belowTaken, "y == 9_u8", none),
  (belowTaken, "x == 9_u8", some "main at [5], phase 0, edge 0 invariant 0: refused"),
  (belowTaken, "y == 7_u8", some "main at [5], phase 0, edge 0 invariant 0: refused"),
  (frontWritten, "x == 7_u8", none), (frontWritten, "y == 9_u8", none),
  (frontWritten, "y == 5_u8", some "main at [5], phase 0, edge 0 invariant 0: refused")]

#eval report "claims of a taken value" (claims.filterMap fun (p, claim, wrong) =>
  if wrong.isNone then some (claiming p claim) else none)

#eval FirstCaseCorners.expectNone "wrong claims of a taken value" <| claims.flatMap fun (p, claim, wrong) =>
  match wrong with
  | some point => refusedFor (claiming p claim) point
  | none => []

/-- Supply physical slots independently of View.slots so the oracle
does not use the rotation being checked. -/
private def physical (n c h : Nat) (slots : List (Option Owned)) : Owned :=
  .agg false 0 (.full (u64V n) (.full (u64V c) (.full (u64V h)
    (.full (.agg false 0 (Parts.ofList slots)) .nil))))

private def seven : Owned := .int 8 false 7
private def nine : Owned := .int 8 false 9

#guard (WindowLayout.machine false).view (physical 0 0 0 []) = some ⟨[], 0, 0⟩
#guard (WindowLayout.machine true).view (physical 2 3 2 [some nine, none, some seven]) =
  some ⟨[seven, nine], 3, 2⟩
-- Same descriptors and count, but the hole is inside the logical window.
#guard ((WindowLayout.machine true).view (physical 2 3 2 [none, some nine, some seven])).isNone
-- All logical elements are present, with an extra occupied physical slot.
#guard ((WindowLayout.machine true).view (physical 2 3 2 [some nine, some nine, some seven])).isNone

-- The actual setting must admit both row shapes, but a mismatched
-- element or a reference in place of the window cannot establish them.
#guard cycle.setting.endAdmits false (.owned slots1) none
#guard cycle.setting.endAdmits false (.owned slots1) (some (.owned u8))
#guard !cycle.setting.endAdmits false (.owned slots1) (some (.owned (.int 64 false)))
#guard !cycle.setting.endAdmits false (.ref (.one slots1)) none
-- Only a ring has rows at its front.
#guard !cycle.setting.endAdmits true (.owned slots1) none
#guard !cycle.setting.endAdmits true (.owned slots1) (some (.owned u8))
#guard cycle.setting.endAdmits true (.owned (Ty.prelude "Ring" [u8] [.lit 1])) none
#guard cycle.setting.endAdmits true (.owned (Ty.prelude "Ring" [u8] [.lit 1])) (some (.owned u8))

private def backDescription (put : Bool) : BackExit :=
    { target := { target := { cond := [], root := "w", ver := "old", path := [] }
                  src := { root := "w", ref := "reference", projection := none }, before := "old" }
      postVersion := "new", entryName := "before", exitName := "after", result := "result"
      placed := if put then some "placed" else none }

private def lengthMatch (put : Bool) (m : ReadMap) : Bool :=
  let d := backDescription put
  let written := d.writtenLength "window"
  (written.checkedValues cycle.setting m).any fun mapped =>
    d.matchesLength "window" m written mapped

private def ordinaryMap : ReadMap :=
  { entryDeref := fun _ => some "before", deref := fun _ => some "after" }

#guard lengthMatch true ordinaryMap
#guard lengthMatch false ordinaryMap
#guard !lengthMatch true { ordinaryMap with length := fun _ => some "shared" }
#guard !lengthMatch false { ordinaryMap with entryDeref := fun _ => some "after" }
#guard !lengthMatch false { ordinaryMap with inputs := [⟨"after", "window", false⟩] }

private def guardedTake : Fact :=
  (backDescription false).fact "return" [{ join := "choice", input := 0 }]

-- An identical clause identifier and length equation cannot make the
-- output check for another version available on this input.
#guard guardedTake.same guardedTake
#guard !guardedTake.same (BackExit.fact { (backDescription false) with postVersion := "other" }
  guardedTake.id guardedTake.cond)
#guard !guardedTake.same { guardedTake with backExit := none, exitClause := by intro _ h; cases h }

-- The row link needs one window between the rows: the values that name it read one
-- version at one path. An arm-only equation cannot give STATE-3 identity outside its guard.
private def placedExit : BackExit :=
  { (backDescription true) with exitName := "middle", result := "unit" }

private def takenExit : BackExit :=
  let d := backDescription false
  { d with entryName := "middle", target := { d.target with before := "new" } }

-- The operand order is the declaration order. Filtering an absent
-- value or picking the first of several reference targets is unsound.
private def appendOperands (args : List TableOperand) : Bool :=
  (BackExit.operandsOf ⟨"push", "place_back", args⟩).isSome

#guard appendOperands [.ref [placedExit.target], .value "placed"]
#guard !appendOperands [.value "placed", .ref [placedExit.target]]
#guard !appendOperands [.ref [placedExit.target]]
#guard !appendOperands [.ref [placedExit.target, takenExit.target], .value "placed"]

-- A value that reads the version the placement left, and one that reads the version
-- before it.
private def between : List (SNode cycle.setting) :=
  [⟨"middle", .val (.read "new" []), .owned slots1⟩, ⟨"elsewhere", .val (.read "old" []), .owned slots1⟩]

private def linkedSource (put take : BackExit) (left : Cond := []) (right : Cond := []) : Option String :=
  let st : Kernel.State cycle.setting :=
    { nodes := between, facts := [take.fact "take" right, put.fact "place" left] }
  st.backSource "result"

#guard linkedSource placedExit takenExit == some "placed"
#guard (linkedSource placedExit { takenExit with entryName := "other" }).isNone
#guard (linkedSource { placedExit with exitName := "elsewhere" } takenExit).isNone
#guard (linkedSource placedExit { takenExit with front := true }).isNone
#guard (linkedSource placedExit takenExit guardedTake.cond []).isNone
#guard (linkedSource placedExit takenExit [] guardedTake.cond).isNone

-- Exercise the definition itself independently of the derivation.
-- Only the version of the named placed operand can supply the result.
private def linkedDefinition (guarded : Bool) (ty : Ty) : Bool :=
  let result : SNode cycle.setting :=
    ⟨"result", .val (.handed ⟨"take_back", "take_back", [.ref [takenExit.target]]⟩), .owned u8⟩
  let take := takenExit.fact "take" (if guarded then guardedTake.cond else [])
  let env : ObligationProblem.Env cycle.setting :=
    { st := { nodes := [result, ⟨"placed", .val (.lit seven), .owned ty⟩] ++ between
              facts := [take, placedExit.fact "place" []] }
      typed := [], vers := [.node "result", .node "placed"] }
  match ObligationProblem.verTr env result, env.ver (.node "placed") with
  | .ok [(_, .write _ [] (.read v []))], .ok placed => v == placed
  | _, _ => false

#guard linkedDefinition false u8
#guard !linkedDefinition true u8
#guard !linkedDefinition false (.int 64 false)

-- A read below the handed value keeps the entire suffix, including
-- the variant which owns the field.
private def handedPayload : String × SPath :=
  let ty := Ty.prelude "Option" [u8] []
  let st : Kernel.State cycle.setting :=
    { nodes := [⟨"result", .val (.handed ⟨"take_back", "take_back", [.ref [takenExit.target]]⟩), .owned ty⟩,
                ⟨"placed", .val .own, .owned ty⟩] ++ between
      facts := [takenExit.fact "take" [], placedExit.fact "place" []] }
  st.readSource st.nodes.length "result" [.payload "Some" "value"]

#guard handedPayload == ("placed", [.payload "Some" "value"])

-- The same window version, with offsets equated by a fact only.
-- DER-1 can use that fact, but STATE-3 must not assume it.
private def offsetEquality (stated : Bool) : Option (Bool × Bool × Bool) := do
  let eq := fun i j => Stated.rel (.cmp .eq (.name i) (.name j))
  let st : Kernel.State cycle.setting :=
    { nodes := [⟨"left", .val (.read "w" [.index "i"]), .owned u8⟩,
                ⟨"right", .val (.read "w" [.index "j"]), .owned u8⟩,
                ⟨"w", .ver .base, .owned (Ty.prelude "Slots" [u8] [.lit 2])⟩,
                ⟨"i", .val .own, .owned (.int 64 false)⟩,
                ⟨"j", .val .own, .owned (.int 64 false)⟩]
      facts := if stated then [ObligationProblem.premise (eq "i" "j")] else [] }
  let problem ← ObligationProblem.problemOf st ["i", "j"] [] false (eq "j" "i")
  return (ObligationProblem.proves problem, st.oneValue st.nodes.length "left" "right",
    st.oneValue st.nodes.length "right" "left")

#guard offsetEquality true == some (true, false, false)
#guard offsetEquality false == some (false, false, false)

-- Neither a duplicate return nor a later ordinary fact may change the
-- interpretation of the id already recorded.
private def firstExit (protectedFirst : Bool) : List (Option BackExit) :=
  let plain := { guardedTake with backExit := none, exitClause := by intro _ h; cases h }
  let st : Kernel.State cycle.setting := {}
  let facts := if protectedFirst then [guardedTake, plain] else [plain, guardedTake]
  (facts.foldl Kernel.State.publishFact st).facts.map (·.backExit)

#guard firstExit false == [none]
#guard firstExit true == [some (backDescription false)]

private def arm (i : Nat) : SValuation :=
  ⟨fun _ => none, fun _ => none, fun _ => some i, fun _ => none⟩

-- Missing capture. Even a frame satisfying the equation cannot hide
-- this error on the selected arm. The other arm has no such obligation.
example (σ : StateSetting) (fr : RelFrame σ.toRelSetting) :
    (factProblems σ {} (arm 0) [] fr guardedTake).isEmpty = false ∧
    factProblems σ {} (arm 1) [] fr guardedTake = [] := by
  exact ⟨rfl, rfl⟩

/-- The two ordinary measures in the back-row contracts. Keep the
descriptor words fixed when substituting a different byte. -/
private def backMeasures (put : Bool) (byte : Owned) (captured := true) :
    Option Int × Option Int × Option Int :=
  let empty := physical 0 1 0 [none]
  let full := physical 1 1 0 [some seven]
  let before := if put then empty else full
  let after := if put then physical 1 1 0 [some byte] else empty
  let result := if put then Owned.unit else byte
  let memo : List (String × Option Held) :=
    [("before", some (.owned before)), ("after", some (.owned after)),
     ("reference", if captured then some (.ref ⟨.binding ([], 0) "w", []⟩ []) else none),
     ("placed", some (.owned seven)), ("result", some (.owned result))]
  let types : String → Option MT := fun name =>
    match name with
    | "before" | "after" => some (.owned slots1)
    | "reference" => some (.ref (.one slots1))
    | "placed" => some (.owned u8)
    | "result" => some (.owned (if put then .unit else u8))
    | _ => none
  let measure := fun x => do
    let ty ← types x
    let w ← contentValue memo x
    cycle.setting.measure ty "len" w
  let d := backDescription put
  (measure "before", measure "after", d.read cycle.setting (contentIn memo) types)

#guard backMeasures true seven == (some 0, some 1, some 1)
#guard backMeasures false seven == (some 1, some 0, some 0)
#guard backMeasures true nine == (some 0, some 1, none)
#guard backMeasures false nine == (some 1, some 0, none)
#guard backMeasures false seven false == (some 1, some 0, none)

/-- A missing capture alone prevents reading the operand. The independent
valuation fallback is a property of nodeContent, not a machine arrival. -/
private theorem uncaptured (σ : StateSetting) (target : TableTarget) (ty : σ.Ty)
    (v : SValuation) (memo : List (String × Option Held)) (types : String → Option σ.Ty)
    (missing : contentIn memo target.src.ref = none) :
    let call : TableCall := ⟨"take_back", "take_back", [.ref [target]]⟩
    nodeContent σ v memo types ⟨"taken", .val (.handed call), ty⟩ = v.own "taken" := by
  intro call
  have absent : target.place v memo = none := by
    simp [TableTarget.place, missing]
  have operand : target.operand σ v memo types = none := by
    unfold TableTarget.operand
    rw [absent]
  have noRow : call.gives σ v memo types = none := by
    have noRef : TableOperand.operand σ v memo types (.ref [target]) = none := by
      simp [TableOperand.operand, List.findSome?, operand]
    unfold TableCall.gives
    simp [call, List.mapM_cons, noRef]
  simp only [nodeContent, noRow] <;> rfl

example (σ : StateSetting) (target : TableTarget) (ty : σ.Ty) (result : Owned) :
    let call : TableCall := ⟨"take_back", "take_back", [.ref [target]]⟩
    let v : SValuation := ⟨fun _ => none, fun _ => some (.owned result), fun _ => none, fun _ => none⟩
    nodeContent σ v [] (fun _ => none) ⟨"taken", .val (.handed call), ty⟩ = some (.owned result) := by
  intro call v
  exact uncaptured σ target ty v [] (fun _ => none) rfl

example (σ : StateSetting) (ty : σ.Ty) (types : String → Option σ.Ty) (v : SValuation) :
    let target : TableTarget :=
      { target := { cond := [], root := "w", ver := "before", path := [] }
        src := { root := "w", ref := "capture", projection := none }, before := "before" }
    let call : TableCall := ⟨"take_back", "take_back", [.ref [target]]⟩
    let memo := [("before", some (Held.owned (physical 1 1 0 [some seven]))), ("value", some (.owned seven))]
    target.target.selected v memo = true ∧
      nodeContent σ v memo types ⟨"taken", .val (.handed call), ty⟩ = v.own "taken" := by
  intro target call memo
  exact ⟨rfl, uncaptured σ target ty v memo types (by simp [memo, target, contentIn, List.lookup])⟩

/-- A captured range has one length. Reusing its map entry for a
changing window would identify the two sides of a PRE-1 length update. -/
example (m : ReadMap) (x n : String) (saved : m.length x = some n) :
    Term.toValues m [] (.measure (.deref (.entry (.name x))) "len") = .name n ∧
    Term.toValues m [] (.measure (.deref (.name x)) "len") = .name n := by
  simp [Term.toValues, saved]

/-- Inspect the actual written postconditions before consulting oneValue.
The two calls must share the intermediate window, not merely its length. -/
private def publishedPair (p : Prog) (pos : SPos) (result : String) :
    Option (Kernel.State p.setting × BackExit × Int) := do
  let l ← p.linked
  let st ← (Kernel.statesOf (p.sym l) p.derives).lookup { fn := "main", pos }
  let root ← st.names.lookup result
  let ver ← st.rootVer root
  let some ⟨_, .ver (.value x), _⟩ := st.node? ver | none
  let exits := st.facts.filterMap (·.backExit)
  let [take] := exits.filter fun d => d.result == st.canon x && d.placed.isNone | none
  let [put] := exits.filter fun d =>
    d.postVersion == take.target.before && d.exitName == take.entryName && d.placed.isSome | none
  guard (put.entryName != put.exitName && take.entryName != take.exitName)
  let src ← st.backSourceAt take.result (.owned u8)
  guard (put.placed == some src)
  return (st, take, ← st.litIndex src)

#guard (publishedPair cycle [3] "x").map (·.2.2) == some 7
#guard (publishedPair cycle [5] "y").map (·.2.2) == some 9
#guard (publishedPair twoSlots [4] "x").map (·.2.2) == some 9
#guard (publishedPair byVariable [4] "x").map (·.2.2) == some 7

open ObligationProblem in
/-- Keep the source definitions in st fixed. Erase only the check on
the clauses fed to the translator and compare both DER-2 quantities. -/
private def sameInventory (p : Prog) (pos : SPos) (result : String) : Option Bool := do
  let (st, take, _) ← publishedPair p pos result
  let goal := take.lengthClause
  let inventory (fs : List Fact) : Option (List ObligationProblem.Key × List VerKey ×
      List (List Der.Lit × Der.Lit) × Nat × Nat × Nat) := do
    let e := envOf st [] [] fs [] true goal
    guard e.sound
    let (g, more) ← (goalTr e true goal).toOption
    let problem := e.problem fs [] goal g more
    let completed := Der.elaborate problem .negated
    return (e.keys, e.vers, problem.facts, problem.vers.length, completed.atomCount, completed.mostInstances)
  let (ks, vs, fs, n, a, i) ← inventory st.facts
  let (ks', vs', fs', n', a', i') ← inventory (st.facts.map ordinaryClause)
  return ks.length == ks'.length && (ks.zip ks').all (fun k => k.1.same k.2) &&
    vs == vs' && decide (fs = fs') && n == n' && a == a' && i == i'

#guard sameInventory cycle [3] "x" == some true
#guard sameInventory twoSlots [4] "x" == some true

/-- Compare the actual result with a placement operand, independently of
the obligations the derivation can prove about their values [STATE-3]. -/
private def samePlaced (p : Prog) (pos : SPos) (result : String) (z : Int) : Option (Bool × Bool) := do
  let l ← p.linked
  let st ← (Kernel.statesOf (p.sym l) p.derives).lookup { fn := "main", pos }
  let root ← st.names.lookup result
  let ver ← st.rootVer root
  let some ⟨_, .ver (.value x), _⟩ := st.node? ver | none
  let [y] := (st.nodes.flatMap fun n => match n.kind with
    | .ver (.stored _ call _ _) => call.values.filter fun v => st.litIndex v == some z
    | _ => []).eraseDups | none
  guard (st.has (st.canon x))
  return (st.oneValue st.nodes.length x y, st.oneValue st.nodes.length y x)

#guard samePlaced cycle [3] "x" 7 == some (true, true)
#guard samePlaced cycle [5] "x" 7 == some (true, true)
#guard samePlaced cycle [5] "x" 9 == some (false, false)
#guard samePlaced cycle [5] "y" 9 == some (true, true)
#guard samePlaced cycle [5] "y" 7 == some (false, false)
#guard samePlaced twoSlots [4] "x" 9 == some (true, true)
#guard samePlaced twoSlots [4] "x" 7 == some (false, false)
#guard samePlaced (allTaken false) [5] "y" 7 == some (true, true)
#guard samePlaced (allTaken false) [5] "y" 9 == some (false, false)
#guard samePlaced (allTaken true) [7] "z" 3 == some (true, true)
#guard samePlaced (allTaken true) [7] "y" 7 == some (true, true)
#guard samePlaced (allTaken true) [7] "y" 3 == some (false, false)
#guard samePlaced frontOnly [3] "x" 7 == some (true, true)
#guard samePlaced backThenFront [5] "x" 7 == some (true, true)
#guard samePlaced backThenFront [5] "y" 9 == some (true, true)
#guard samePlaced backThenFront [5] "y" 7 == some (false, false)
#guard samePlaced frontThenBack [5] "x" 9 == some (true, true)
#guard samePlaced frontThenBack [5] "y" 7 == some (true, true)
#guard samePlaced frontThenBack [5] "x" 7 == some (false, false)
#guard samePlaced twoFronts [5] "y" 9 == some (true, true)
#guard samePlaced twoFronts [5] "y" 7 == some (false, false)
#guard samePlaced takenInFront [5] "x" 7 == some (true, true)
#guard samePlaced overwritten [4] "x" 7 == some (false, false)
#guard samePlaced belowTaken [6] "x" 5 == some (true, true)
#guard samePlaced belowTaken [6] "y" 7 == some (false, false)
#guard derivesAt cycle [3] "x" 7
#guard derivesAt cycle [5] "x" 7
#guard !derivesAt cycle [5] "x" 9
#guard derivesAt cycle [5] "y" 9
#guard !derivesAt cycle [5] "y" 7
#guard derivesAt byVariable [4] "x" 7
#guard derivesAt twoSlots [4] "x" 9
#guard !derivesAt twoSlots [4] "x" 7

def outOfRoom : List Prog := [
  windowed "an empty window" [slotsNew, take] ["  let x = take_back(window: &w);"],
  windowed "a second take" [slotsNew, place, take, take]
    [placeOf "&w" "7_u8", "  let x = take_back(window: &w);", "  let y = take_back(window: &w);"],
  windowed "a full window by a variable" [slotsNew, place, place]
    ["  let r = &w;", placeOf "r" "7_u8", placeOf "&w" "8_u8"]]

#eval FirstCaseCorners.expectNone "windows without room or elements" <|
  refusedFor (byParameter []) "a requirement at" ++
    outOfRoom.flatMap (refusedFor · "a requirement at") ++
    -- STATE-5: the header forgets the length the body's call writes.
    refusedFor (windowed "a place in a loop" [slotsNew, place]
      ["  for (i in 0_u64..2_u64) {", "  " ++ placeOf "&w" "7_u8", "  }"]) "a requirement at"

/-! ## What a host call's write changes -/

private def stirring (what : String) (body : List String) (writes : List Held := [.owned (codeV 50)]) : Prog :=
  { what, env := answering ([(([], 0), codeV 4), (([], 1), codeV 4), (([], 2), statusV 9)]) writes
    text := text ["struct Pair {", "  low: u8;", "  high: u8;", "}", ""] (body ++ [exits "9_u8"])
    own := [("Pair", record [("low", u8), ("high", u8)])]
    tys := owned ["x", "y", "a", "b", "t", "u"] u8 ++ owned ["p"] (ownTy "Pair") ++ refs ["r"] u8 }

private def looped : Prog := stirring "a host call in a loop" ["  let x = 1_u8;", "  let y = 2_u8;", "  for (i in 0_u64..2_u64) {",
  "    let a = std::probe::stir(left: &x, into: &y);", "  }", "  let t = x;", "  let u = y;"]

/-- One call more, so that each program here makes three host calls. -/
private def again : String := "  let b = std::probe::step(value: 1_u8, by: 1_u8);"

private def intoField : Prog := stirring "a host call that writes a field" ["  let x = 1_u8;", "  let p = Pair(low: 3_u8, high: 4_u8);",
  "  let a = std::probe::stir(left: &x, into: &p.high);", "  let t = p.low;", "  let u = p.high;", again]

private def intoVariable : Prog := stirring "a host call that writes by a reference variable" ["  let x = 1_u8;", "  let y = 2_u8;",
  "  let r = &y;", "  let a = std::probe::stir(left: &x, into: r);", "  let t = x;", "  let u = y;", again]

#eval report "host writes" [looped, intoField, intoVariable]

-- A write kills the facts of the place it names and of no other [STATE-3,
-- CALL-6]; a loop's header does so for what its body writes [STATE-5].
#eval FirstCaseCorners.expectNone "facts over host writes" <|
  [(looped, 5, 1), (intoField, 5, 3), (intoVariable, 6, 1)].flatMap fun (p, after, kept) =>
    FirstCaseCorners.problem (derivesAt p [after] "t" kept) s!"{p.what}: the value it only reads is lost" ++
      FirstCaseCorners.problem (![2, 4].any fun n => derivesAt p [after] "u" n) s!"{p.what}: the value it wrote over is derived"

/-! ## The order of a result list -/

private def listed (what list : String) : Prog :=
  { stirring what [] with
    env := answering [(([], 0), codeV 4), (([], 1), statusV 9)] [.owned (codeV 50)]
    text := text ["fn pair(x: u8) -> (first: u8, second: u8) pure {", "  let y = 2_u8;", s!"  return {list};", "}", ""]
      ["  let (a, b) = pair(x: 1_u8);", exits "9_u8"]
    own := [("pair results", record [("first", u8), ("second", u8)])] }

private def call : String := "std::probe::stir(left: &x, into: &y)"
private def callFirst : Prog := listed "a call, then what it wrote" s!"{call}, y"
private def callLast : Prog := listed "a value, then a call that writes it" s!"y, {call}"

/-- Whether the state once the list's values are held derives that the value
made at `phase` is `n`. -/
private def heldIs (p : Prog) (phase : Nat) (n : Int) : Option Bool := do
  let l ← p.linked
  let st ← (Kernel.statesOf (p.sym l) p.derives).lookup { fn := "pair", pos := [1], phase := 17 }
  let (view, term) := st.bindOperand "probe" "probe version" s!"{([1] : SPos)}.{phase} value"
  return [Cmp.ge, .le].all fun op => p.derives view (.holds .localInvariant 0 (.rel (.cmp op term (.lit 8 false n))) none)

#eval report "a list's order" [callFirst, callLast]
-- GRAM-13: the expressions run in order, so a value read before the call is the
-- old one and a value read after it is what the call wrote.
#eval FirstCaseCorners.expectNone "a value beside a call that writes it" <|
  FirstCaseCorners.problem (heldIs callLast 0 2 == some true) s!"read before the call: {heldIs callLast 0 2}" ++
    FirstCaseCorners.problem (heldIs callFirst 22 2 == some false) s!"read after the call: {heldIs callFirst 22 2}"

end SuppliedCallTesting
