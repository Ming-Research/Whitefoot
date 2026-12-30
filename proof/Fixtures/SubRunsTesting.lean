import Fixtures.SavedPlaces
import Fixtures.SelectedRuns

/-!
# Runs taken of runs, and parameters that share storage, in accepted programs (#2195)

`Act.formedIn` refuses a run formed at a root's path from another run whose target depends
on a join or a loop's choice, and `ActTaken` asks that the version of a parameter's referent
have the elements and the tags of the store above a place formed. An accepted program must
meet both. The programs here are ones REF-1, REF-4 and EFF-5 accept: a range step's
base may be any place that refers to a run, whichever way led to the reference, and two
reference parameters may be given one object where the places their rows and contracts name
are apart.

Of each program it is decided that

- every edge is formed and followed. The state judgments refuse only the two
  variant tests described below for `payloadRun`;
- its run ends with status 0, each state on the way covers the store, and each act of each
  edge of the run is taken;
- each reference that a loop's header saved is at a place the header names, and there is one
  exactly where the program has a loop;
- the program does what it is there for: it takes a run of a run (`divides`), or forms a
  reference below a parameter whose version is not what the store has (`behind`).
-/

namespace SubRunsTesting

open Kernel Fixture DeclaredPlaces SavedPlaces RunSlots SelectedReferences

/-- Whether an edge takes a run of a run, at a root's path or through the parent's value. -/
def divides (text : String) : Bool :=
  (treeOf text).any fun tree => ((symOf tree).transfers srcDerives).any fun (_, _, acts) => acts.any fun
    | .formRange _ _ _ _ _ (.interval _ _ _ (some _)) _ | .slice .. => true
    | _ => false

/-- Whether the run forms a reference at a place of a parameter's referent while the version
of the referent is not what the store has. -/
def behind (text : String) : Except String Bool := do
  let edges ← (← followRun DeclaredPlaces.params text).edges
  return edges.any fun e => (e.passed.zip e.acts).any fun ((_, now, a, v), act) =>
    let differs := fun (root : String) => (now.formal? root).isSome &&
      !decide ((now.rootVer root).bind (contentValue (evalAll _ v now)) = ownedOf (rootContent now a root))
    match act with
    | .form _ root .. | .formRange _ _ root .. => differs root
    | _ => false

/-- A subrun through `part` or `tail` expands to a path through `b.side.Held.cells`.
The match proves the tag of the original scrutinee. After the write through
`tail` and again after the join, the payload judgment asks for the tag on a
new version of `b` when binding `x` and `last` respectively. -/
def payloadRun :=
  program crateDecl (lines (crate "5_u64" ++ ["let q = &b;"] ++ inPayload "q^.side"
  (["let part = &p^[0_u64..3_u64];", "let x = &part^[0_u64..1_u64];"] ++ twice "i"
  (["let tail = &part^[i..3_u64];", "set tail^[0_u64].left = 9_u64;", "set x = &tail^[0_u64..1_u64];"]) ++
  ["if 0_u64 < x^.len {", "  let rest = &x^[0_u64..1_u64];", "  set rest^[0_u64].right = 5_u64;", "}",
  "let last = &part^[1_u64..2_u64];", "set last^[0_u64].right = 4_u64;"]) ++ crateReads))

private def judgments (what text : String) : List String :=
  if text != payloadRun then refused (what, text, 0, 0) else
  match treeOf text with
  | none => [s!"{what}: no tree"]
  | some tree =>
    let code := symOf tree
    let failures := StateJudgmentsProbe.refusalsOf (declaredParams tree none) (readSource tree) code srcDerives
    let sites := (payloadRejections code srcDerives).filterMap fun r => match r.fault with
      | .obligation (.entails [] (.rel (.isV (.name "the base") false "Held"))) => some r.point
      | _ => none
    if failures == { payload := 2 } && sites == [⟨"main", [5, 1, 2, 0, 2], 0, ""⟩, ⟨"main", [5, 1, 4], 0, ""⟩]
    then [] else [s!"{what}: {repr failures}, Held tests at {repr sites}"]

/-- What an accepted program does not meet. -/
def unmet (what text : String) : List String :=
  let loops := (text.splitOn "for (").length > 1
  DeclaredPlaces.problems what text ++ unfinished what text ++ judgments what text ++
    ((SelectedRuns.wrong text).map (s!"{what}: " ++ ·)) ++
    match placesAlong text with
    | .error e => [s!"{what}: {e}"]
    | .ok ps =>
      (if ps.isEmpty == loops then [s!"{what}: {ps.length} places of saved references"] else []) ++
        (ps.filter fun p => !p.placed || !p.covered).map fun p => s!"{what}: {repr p}"

def markPair := "fn mark(part: &[Pair]) -> made: u64 writes(part) contract {\n  requires 1_u64 <= part^.len;\n} {\n" ++
  "  set part^[0_u64].left = 9_u64;\n  return 3_u64;\n}\n\n"

/-! ## Runs of runs [REF-1, REF-4]

The parent is a payload's run, or is bound once while a loop or a branch binds another
reference, or is itself bound again, copied, or taken of a reference that is. -/

def divided : List (String × String) := [
  ("a run of a payload's run", payloadRun),
  ("a run bound once beside one two loops bind again",
     program "" (lines ([four] ++ ["let part = &v[0_u64..4_u64];", "let x = &v[0_u64..1_u64];"] ++ twice "i"
     (["let s = &part^[i..3_u64];", "set s^[0_u64] = 9_u64;", "set x = &s^[0_u64..1_u64];"]) ++ twice "j"
     (["let t = &part^[j..4_u64];", "set x = &t^[1_u64..2_u64];"]) ++ ["let u = &part^[1_u64..2_u64];",
     "set u^[0_u64] = 3_u64;"] ++ reads))),
  ("a run bound in one loop and divided in an inner one that ends early",
     program "" (lines ([four] ++ ["let r = &v[0_u64..1_u64];"] ++ twice "i" (["let part = &v[i..4_u64];"] ++ twice
     "j" (["if j == 1_u64 {", "  break;", "}", "let s = &part^[j..2_u64];", "set s^[0_u64] = j;",
     "set r = &s^[0_u64..1_u64];"]) ++ ["let t = &part^[0_u64..1_u64];", "set t^[0_u64] = 7_u64;"]) ++ reads))),
  ("two bindings of one name, one bound again",
     program "" (lines ([four] ++ ["let k = 1_u64;", "if k == 1_u64 {", "  let part = &v[0_u64..2_u64];",
     "  let s = &part^[0_u64..1_u64];", "  set s^[0_u64] = 9_u64;", "} else {", "  let part = &v[0_u64..2_u64];",
     "  set part = &v[1_u64..3_u64];", "  let s = &part^[0_u64..1_u64];", "  set s^[0_u64] = 8_u64;", "}"] ++ reads))),
  ("a copy of a range parameter",
     working "" "part: &[u64]" "writes(part) contract {\n  requires 3_u64 <= part^.len;\n}" (["let q = part;",
     "let x = &q^[0_u64..1_u64];"] ++ twice "i" (["let s = &q^[i..3_u64];", "let t = &s^[0_u64..1_u64];",
     "set t^[0_u64] = 9_u64;", "set x = t;"]) ++ ["let u = &part^[1_u64..3_u64];", "let w = &u^[0_u64..1_u64];",
     "set w^[0_u64] = 5_u64;"]) ([four] ++ ["work(part: &v[1_u64..4_u64]);"] ++ reads)),
  ("a range parameter bound again on one way",
     working "" "part: &[u64]" "writes(part) contract {\n  requires 3_u64 <= part^.len;\n}"
     (["if 3_u64 < part^.len {", "  set part = &part^[1_u64..3_u64];", "}", "if 0_u64 < part^.len {",
     "  let s = &part^[0_u64..1_u64];", "  set s^[0_u64] = 9_u64;", "}"]) ([four] ++
     ["work(part: &v[0_u64..4_u64]);"] ++ reads)),
  ("runs of an array a loop changes",
     program "" (lines ([four] ++ ["let w = array_filled::<u64, 4>(value: 2_u64);", "let a = &v;",
     "let x = &v[0_u64..2_u64];"] ++ twice "i" (["let part = &a^[i..4_u64];", "let s = &part^[0_u64..2_u64];",
     "set s^[1_u64] = 9_u64;", "set x = &s^[0_u64..1_u64];", "set a = &w;"]) ++ ["let u = &a^[0_u64..3_u64];",
     "let t = &u^[1_u64..3_u64];", "set t^[0_u64] = 4_u64;"] ++ reads))),
  ("a copy taken before its source is bound again",
     program "" (lines ([four] ++ ["let q = &v[0_u64..3_u64];", "let part = q;", "set q = &v[3_u64..4_u64];",
     "let s = &part^[1_u64..3_u64];", "set s^[0_u64] = 9_u64;", "let t = &q^[0_u64..1_u64];",
     "set t^[0_u64] = 8_u64;"] ++ reads))),
  ("runs of the rows of a grid",
     program "" (lines ([four] ++ ["let grid = array_filled::<Array<u64, 4>, 2>(value: v);",
     "let x = &grid[0_u64][0_u64..1_u64];"] ++ twice "i" (["let row = &grid[i];", "let part = &row^[0_u64..3_u64];",
     "let s = &part^[i..2_u64];", "set s^[0_u64] = 9_u64;", "set x = &s^[0_u64..1_u64];"]) ++ reads))),
  ("a run divided in one arm and after the match",
     program crateDecl (lines (crate "5_u64" ++ ["let q = &b;", "let part = &b.first[0_u64..3_u64];",
     "let x = &part^[0_u64..1_u64];"] ++ inPayload "q^.side" (["let s = &part^[0_u64..2_u64];",
     "set x = &p^[1_u64..2_u64];", "set s^[1_u64].left = 9_u64;"]) ++ ["let t = &part^[1_u64..3_u64];",
     "let u = &t^[0_u64..1_u64];", "set u^[0_u64].left = 4_u64;", "if 0_u64 < x^.len {",
     "  let z = &x^[0_u64..1_u64];", "  set z^[0_u64].right = 5_u64;", "}"] ++ crateReads)))]

/-! ## Two parameters at one object [EFF-5]

The body writes through `x` and then forms references below `r`, whose version keeps the
contents before the write. The caller passes one object for both, and the rows name places
that are apart. -/

def shared : List (String × String) := [
  ("one record replaced whole",
     working crateDecl "x: &Crate, r: &Crate" "writes(x)" (["let d = Pair(left: 7_u64, right: 8_u64);",
     "let m = array_filled::<Pair, 3>(value: d);", "let n = fill(count: 0_u64);",
     "let made = Crate(first: m, side: n);", "set x^ = made;", "let s = &r^.first[0_u64..3_u64];",
     "let t = &s^[1_u64..3_u64];", "let y = &t^[0_u64].left;"] ++ twice "i" (["let z = &s^[i];",
     "set y = &z^.right;"])) (crate "5_u64" ++ ["work(x: &b, r: &b);"] ++ crateReads)),
  ("the enum beside the run replaced",
     working crateDecl "x: &Crate, r: &Crate" "writes(x.side), writes(r.first)" (["let s = &r^.first[0_u64..3_u64];",
     "let y = &s^[0_u64];", "set x^.side = fill(count: 4_u64);", "set y^.left = 9_u64;"] ++ twice "i"
     (["set x^.side = fill(count: i);", "let t = &s^[i..3_u64];", "set t^[0_u64].right = i;", "set y = &t^[0_u64];"])
     ++ ["set y^.left = 6_u64;"]) (crate "5_u64" ++ ["work(x: &b, r: &b);"] ++ crateReads)),
  ("a call writes the run after the enum is replaced",
     working (crateDecl ++ markPair) "x: &Side, r: &Crate" "writes(x), writes(r.first)"
     (["let s = &r^.first[0_u64..3_u64];", "let y = &s^[0_u64].left;", "set x^ = fill(count: 0_u64);"] ++ twice "i"
     (["let t = &s^[i..3_u64];", "let k = mark(part: t);", "set x^ = fill(count: k);", "set y = &t^[0_u64].left;",
     "set y^ = k;"])) (crate "5_u64" ++ ["work(x: &b.side, r: &b);"] ++ crateReads)),
  ("one element replaced",
     working pairDecl "x: &Pair, r: &Array<Pair, 4>" "writes(x)" (["let d = Pair(left: 9_u64, right: 9_u64);",
     "set x^ = d;", "let s = &r^[0_u64..4_u64];", "let t = &s^[1_u64..3_u64];", "let y = &t^[0_u64].left;"] ++ twice
     "i" (["let z = &s^[i];", "set y = &z^.right;"])) (pairs ++ ["work(x: &v[1_u64], r: &v);"] ++ pairReads))]

#eval expect (divided.flatMap fun (what, text) =>
  unmet what text ++ if divides text then [] else [s!"{what}: no run is taken of a run"])

#eval expect (shared.flatMap fun (what, text) => unmet what text ++ match behind text with
  | .error e => [s!"{what}: {e}"]
  | .ok found => if found then [] else [s!"{what}: no version is behind the store"])

end SubRunsTesting
