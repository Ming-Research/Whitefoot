import Fixtures.ReferentVersions

/-!
# What is claimed of a parameter in each combination of its uses (#2199)

`ReferentVersions.lean` (`Whitefoot/`) claims content and type for the version of `q^`
where `f` never assigns the parameter `q` and `q` is valid, and where an act to come goes
through a reference to a target below `q^`. One program is run here for each combination
of four choices: what `q` was passed is kept or ends, `f` never assigns `q` or does, the
use names `q` or a copy made before, and the use is in a loop or after a call.

A write of `p^` ends what `q` was passed where `q` refers into it. The program then uses
neither `q` nor a copy made before, since the ownership judgment is to refuse that
[REF-2]. `controls` writes that use in and shows that the reference had ended. This file
does not run the ownership judgment.
-/

namespace ReferentCombinations

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences ReferentVersions

/-- One program: the four choices, and what varies beside them. -/
structure Choice where
  ended : Bool
  assigned : Bool
  copied : Bool
  called : Bool
  /-- The value that replaces the payload is of another type, or there is none. -/
  small : Bool := true
  /-- What `q` is assigned ends as well. -/
  lost : Bool := false
  /-- The copy is held by a binding that referred to another value first, so that the
  code goes through the reference it holds. -/
  rebound : Bool := false
  /-- The use is written also where what it refers to has ended. -/
  forced : Bool := false
  /-- Include a write with no incoming state to resolve its target. -/
  broad : Bool := false

def Choice.text (c : Choice) : String :=
  String.intercalate ", " ([if c.ended then "ended" else "kept", if c.assigned then "assigned" else "never assigned",
    if c.copied then "copy" else "direct", if c.called then "after a call" else "in a loop"] ++
    (if c.ended then [if c.small then "another type" else "nothing left"] else []) ++
    (if c.lost then ["the new one ended"] else []) ++ (if c.rebound then ["held by an assigned binding"] else []) ++
    (if c.broad then ["unknown write"] else []) ++ if c.forced then ["used"] else [])

/-- Whether the use is of what `q` was passed. -/
def Choice.old (c : Choice) : Bool := c.copied || !c.assigned

/-- Whether the program has the use. -/
def Choice.uses (c : Choice) : Bool := c.forced || !(c.ended && c.old)

private def decls := pairDecl ++ "struct Outer {\n  inner: Pair;\n  tag: u64;\n}\n\n" ++
  "enum Holder {\n  Missing();\n  Small(part: u8);\n  Taken(amount: Pair, spare: u64);\n}\n\n" ++
  "fn hold(count: u64) -> made: Holder pure {\n  if count == 0_u64 {\n    return Missing();\n  }\n" ++
  "  let v = Pair(left: count, right: 3_u64);\n  return Taken(amount: v, spare: 2_u64);\n}\n\n"

/-- The statements before the use, or before the loop it is in. -/
def Choice.before (c : Choice) : List String :=
  let new := if c.small then "Small(part: 3_u8)" else "Missing()"
  (if !c.copied then [] else if c.rebound then ["let k = Pair(left: 7_u64, right: 8_u64);", "let a = &k;", "set a = &q^;"]
    else ["let a = &q^;"]) ++
  (if c.called then ["let c = replace(slot: p);"] else [s!"set p^ = {new};"]) ++
  (if c.assigned then ["let z = Pair(left: 5_u64, right: 6_u64);", "let o = Outer(inner: z, tag: 1_u64);",
      "set q = &o.inner;"] else []) ++
  (if c.lost then ["set o = Outer(inner: z, tag: 2_u64);"] else []) ++
  if c.called then [] else ["let x = 1_u64;", "let y = 2_u64;", "let r = &x;", "set r = &y;"]

/-- A program with `fn f(p: &Holder, q: &Pair)` of this body, `q` being passed a part of
what `p` is, or a value of its own. -/
def programOf (row : String) (body : List String) (new passed : String) : String :=
  program (decls ++ s!"fn replace(slot: &Holder) -> made: u64 writes(slot) \{\n  set slot^ = {new};\n  return 4_u64;\n}\n\n" ++
      s!"fn f(p: &Holder, q: &Pair) -> made: u64 {row} \{\n" ++ "".intercalate (body.map ("  " ++ · ++ "\n")) ++ "}\n\n")
    ["  let w = Pair(left: 1_u64, right: 2_u64);", "  let s = hold(count: 6_u64);", "  match s {",
     "    Missing() => {", "      let g = 1_u64;", "    }", "    Small(part: c) => {", "      let g = 1_u64;", "    }",
     "    Taken(amount: a, spare: b) => {", s!"      let e = f(p: &s, q: {passed});", "    }", "  }"]

def Choice.program (c : Choice) : String :=
  let use := if c.uses then [s!"let b = {if c.copied then "a" else "q"}^.right;"] else []
  programOf (if c.uses && c.old && !c.ended then "reads(q.right), writes(p)" else "writes(p)")
    (c.before ++ (if c.called then use else
      ["for (i in 0_u64..2_u64) {", "  set r^ = i;"] ++ use.map ("  " ++ ·) ++
        (if c.broad then ["  continue;", "  set r^ = i;"] else []) ++ ["}"]) ++ ["return 1_u64;"])
    (if c.small then "Small(part: 3_u8)" else "Missing()") (if c.ended then "&s.Taken.amount" else "&w")

/-- The referents whose parameter keeps the reference it was passed, `UsedIn` decided over
the function's positions and the bindings in scope there. -/
def fixedRoots (text : String) : List String :=
  match (treeOf text).bind fun tree => (readSource tree).fn? "f" with
  | none => []
  | some fn => ((fnPositions fn).flatMap fun pos => (scopeAt fn pos).filterMap fun x => referentAt fn pos x.2).eraseDups

/-- Whether each claim holds at a cut: content of its type for a parameter never assigned
that is valid, and for the version below which an act goes through a reference. An act that
names a referent does so of a parameter never assigned that is valid. -/
def claimsHold (fixed : List String) (s : ReferentVersions.Seen) : Bool :=
  ["p^", "q^"].all (fun r => !(fixed.contains r && s.holding.contains r) || !s.unheld.contains r) &&
    s.named.all (fun r => fixed.contains r && s.holding.contains r) && s.aimed.all (·.2.2)

private def reads (x : String) (s : ReferentVersions.Seen) : Bool := s.through.any fun h => (h.takeWhile (· != '@')).toString == x

/-- What the table says of a program, with what is seen of it. Each part has its name. -/
def expected (c : Choice) (fixed : List String) (ss : List (String × List ReferentVersions.Seen)) : List (String × Bool) :=
  let cuts := ss.flatMap (·.2)
  let gone := cuts.filter (·.unheld.contains "q^")
  -- The write of `p^` before a loop goes to `p^`.
  let elsewhere := cuts.all fun s => !s.named.contains "q^" && !s.aimed.any (·.1 == "q^")
  [("every claim holds", cuts.all (claimsHold fixed)),
    ("q is fixed where never assigned", fixed.contains "p^" && fixed.contains "q^" == !c.assigned)] ++
  if c.ended then
    [("q ends", c.assigned || cuts.any fun s => !s.holding.contains "q^"),
      -- Only a header with an unresolved write replaces the version of q here.
      ("only the broad header loses the version", gone.isEmpty == !c.broad),
      ("what the version holds", gone.all fun s => s.mistyped.contains "q^" == c.small),
      ("nothing is claimed of a lost version", gone.all fun s => !s.named.contains "q^" && !s.aimed.any (·.1 == "q^") &&
        !(fixed.contains "q^" && s.holding.contains "q^"))] ++
    if c.assigned && !c.copied then
      [("the new reference is used", ss.any (·.2.any (reads "q"))), ("no act goes to q^", elsewhere),
        ("q is valid again", (if c.broad then gone else cuts).any (·.holding.contains "q^"))]
    else []
  else
    [("no version is lost", gone.isEmpty)] ++
    if !c.old then
      [("the new reference is used", ss.any (·.2.any (reads "q"))), ("no act goes to q^", elsewhere)]
    else if c.assigned || c.rebound then
      [("the copy goes to q^", ss.any fun e => e.2.any (reads "a") && e.2.any (·.aimed == [("q^", !c.lost, true)]))]
    else [("the use names q^", ss.any fun e => e.2.any (·.below.contains "q^"))]

/-- What differs from the table. -/
def differs (what text : String) (want : List String → List (String × List ReferentVersions.Seen) → List (String × Bool)) : List String :=
  problems what text ++ unfinished what text ++
    match ReferentVersions.seen "f" text with
    | .error e => [s!"{what}: {e}"]
    | .ok ss =>
      let fixed := fixedRoots text
      let bad := (want fixed ss).filterMap fun x => if x.2 then none else some x.1
      if bad.isEmpty then [] else
        let cuts := (ss.flatMap (·.2)).map fun s => (s.named, s.holding, s.unheld, s.mistyped, s.aimed, s.through)
        [s!"{what}: {bad}, fixed {fixed}, named, valid, without content, of another type, aimed at, through:\n{repr cuts.eraseDups}"]

/-- The combinations. Where what `q` was passed has ended, each is run with a value of
another type in its place and with none. -/
def table : List Choice :=
  [false, true].flatMap fun called =>
    [{ ended := false, assigned := false, copied := false, called },
      { ended := false, assigned := false, copied := true, called },
      { ended := false, assigned := false, copied := true, called, rebound := true },
      { ended := false, assigned := true, copied := false, called },
      { ended := false, assigned := true, copied := true, called },
      { ended := false, assigned := true, copied := true, called, lost := true }] ++
    [false, true].flatMap fun small => [false, true].flatMap fun assigned => [false, true].map fun copied =>
      { ended := true, assigned, copied, called, small }

-- Each of the sixteen is there.
#guard (table.map fun c => (c.ended, c.assigned, c.copied, c.called)).eraseDups.length == 16

/-- Each pass copies `q` and then assigns it, so the second copies the new reference. -/
def copiesInBody : String :=
  programOf "reads(q.right), writes(p)" ["set p^ = Missing();", "let z = Pair(left: 5_u64, right: 6_u64);",
    "let o = Outer(inner: z, tag: 1_u64);", "for (i in 0_u64..2_u64) {", "  let a = &q^;", "  set q = &o.inner;",
    "  let b = a^.right;", "}", "return 1_u64;"] "Missing()" "&w"

#eval show IO Unit from do
  let variants := table ++ ((table.filter fun c => c.ended && !c.called).map fun c => { c with broad := true })
  let bad := (variants.flatMap fun c => differs c.text c.program (expected c)) ++
    differs "copied and assigned in each pass" copiesInBody fun fixed ss =>
      let cuts := ss.flatMap (·.2)
      [("every claim holds", cuts.all (claimsHold fixed)), ("q is assigned", !fixed.contains "q^"),
        ("the copy goes to q^", ss.any fun e => e.2.any (reads "a") && e.2.any (·.aimed == [("q^", true, true)])),
        ("and to the new one", ss.any fun e => e.2.any (reads "a") && e.2.all (·.aimed.isEmpty))]
  unless bad.isEmpty do throw (IO.userError ("combinations:\n" ++ "\n".intercalate bad))

/-! ## The uses left out -/

/-- Whether the reference the use reads is valid where the run comes to the use, from
the trace of the machine there: nothing where it does not come to it. -/
def validAtUse (c : Choice) : Option Bool := do
  let tree ← treeOf c.program
  let code : SourceCode := { source := readSource tree, params := DeclaredPlaces.params }
  let first := c.before.length
  let pos := if c.called then [first] else [first, 0, 1]
  let (m, f) ← (machines code).findSome? fun m => (atPoint m).bind fun f =>
    if f.point.fn == "f" && f.point.pos == pos then some (m, f) else none
  let holder ← ((scopeAt (← code.source.fn? "f") pos).lookup (if c.copied then "a" else "q"))
  return Kernel.refValid m.trace (.binding f.act holder)

/-- With the use written in, the reference it reads has ended there. The same use is of a
valid reference where what `q` was passed is kept. -/
def controls : List (String × Option Bool) :=
  [false, true].flatMap fun called => [(false, false), (false, true), (true, true)].flatMap fun (assigned, viaCopy) =>
    [true, false].map fun ended =>
      let c : Choice := { ended, assigned, copied := viaCopy, called, forced := true }
      (c.text, (validAtUse c).map (· == !ended))

#eval show IO Unit from do
  let bad := controls.filter (·.2 != some true)
  unless bad.isEmpty do throw (IO.userError s!"uses after the end: {repr bad}")

end ReferentCombinations
