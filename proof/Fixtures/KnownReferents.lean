import Fixtures.TypedWalks
import Whitefoot.DescribeProof.KnownReferents.Proved

/-!
# The references whose referent the source fixes

`KnownThere` (`Whitefoot/KnownReferents.lean`) decided after every prefix of the acts of
every edge of whole programs: the two of `FirstCase.lean` and `SecondCase.lean`, and ones
whose functions take a reference to a value or to a run, copy it, borrow a binding, use
the reference in a loop, or assign another reference to a parameter.

`ReferencesRead` (`Whitefoot/StateReading.lean`) says how a body may use such a binding.
Programs that move or borrow one, one that borrows the whole of a run, and an edge that
releases a reference fail it, and the state then says otherwise of a binding.
-/

namespace KnownReferents

open Kernel Fixture DeclaredPlaces

section Comparing

variable {σ : StateSetting}

/-- Of the bindings of a function with a version in a state: those whose referent the
source fixes at the position, and those among them that the state says otherwise of. -/
def told (f : SourceFn) (pos : SPos) (st : State σ) : List (String × String) × List (String × String) :=
  let known := (bindingRoots f).filterMap fun r => do
    let ver ← st.rootVer r
    let root ← referentAt f pos r
    return ((r, root), st.refersWhole ver root && st.passedKept root)
  (known.map (·.1), (known.filter fun x => !x.2).map (·.1))

/-- For each function that has any: its references with a known referent, and the ones
that have another. -/
def compared (src : Source) (c : SrcCode σ) (derives : State σ → Obligation → Bool) :
    List (String × List (String × String) × List (String × String)) :=
  let all := c.transfers derives
  (src.fns.map fun f =>
    let found := (all.filter (·.1.fn == f.name)).flatMap fun (p, st, acts) =>
      match st with
      | none => []
      | some st => (List.range (acts.length + 1)).map fun n => told f p.pos (st.applyAll (acts.take n))
    (f.name, (found.flatMap (·.1)).eraseDups, (found.flatMap (·.2)).eraseDups)).filter fun x => !x.2.1.isEmpty

end Comparing

def ofText (text : String) : List (String × List (String × String) × List (String × String)) :=
  ((treeOf text).map fun tree => compared (readSource tree) (symOf tree) srcDerives).getD []

private def two := ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let n = 2_u64;"]

/-- Two parameters, one a run, their copies, and a loop that writes through both. -/
def parameters : String := program ("fn fill(slot: &u64, part: &[u64]) -> made: u64 writes(slot), writes(part) {\n" ++
    "  let s = slot;\n  let q = part;\n  let t = &slot^;\n  for (i in 0_u64..2_u64) {\n    set q^[i] = 7_u64;\n" ++
    "    set t^ = i;\n    let u = s;\n    set u^ = 3_u64;\n  }\n  let e = s^;\n  return e;\n}\n\n")
  (two ++ ["  let e = fill(slot: &n, part: &v[0_u64..3_u64]);", "  let g = e;"])

/-- References to a binding, one bound in a loop and one in an arm, and one that is
assigned, whose referent is known nowhere. -/
def borrowed : String := program choiceDecl (two ++ ["  let r = &n;", "  let o = &v;", "  let w = &n;",
  "  let m = choose(count: 6_u64);", "  loop {", "    let k = r;", "    set k^ = 4_u64;", "    if n == 4_u64 {",
  "      break;", "    }", "  }", "  match m {", "    Missing() => {", "    }", "    Taken(amount: a, spare: b) => {",
  "      let h = &a;", "      set r^ = h^;", "    }", "  }", "  set w = r;", "  let e = w^;", "  set o^[1_u64] = e;"])

/-- A parameter that is assigned another reference. -/
def assigned : String := program ("fn other(slot: &u64, last: &u64) -> made: u64 reads(slot), reads(last) {\n" ++
    "  let kept = last;\n  let k = 5_u64;\n  set slot = &k;\n  let e = slot^;\n  let g = kept^;\n  return g;\n}\n\n")
  (two ++ ["  let k = 6_u64;", "  let e = other(slot: &n, last: &k);", "  let g = e;"])

/-- The names the source gives the references of a function that the comparison found a
known referent of, with the names of the referents. -/
def named (rs : List (String × String)) : List (String × String) :=
  let bare := fun (r : String) => (r.takeWhile (· != '@')).toString ++ (if r.endsWith "^" && r.contains '@' then "^" else "")
  (rs.map fun (r, root) => (bare r, bare root)).mergeSort fun a b => a.1 ≤ b.1

/-! ## What a body does with such a binding -/

private def two' := ["  let n = 2_u64;", "  let k = 6_u64;"]

/-- The two arms introduce distinct bindings named h. The value-form let
has no fixed referent, even if both arms give the same reference. The
payload binders below a match through a reference name parts of a root.
Moving a referent does not move the binding referring to it. -/
private def paths : List (String × String × List (String × String)) := [
  ("arms join on one place", program choiceDecl (two' ++ ["  let m = choose(count: 6_u64);",
    "  let r = &n;", "  match m {", "    Missing() => {",
    "      let h = r;", "      set h^ = 1_u64;", "    }", "    Taken(amount: a, spare: b) => {", "      let h = &n;",
    "      set h^ = b;", "    }", "  }", "  let e = r^;"]), [("h", "n"), ("h", "n"), ("r", "n")]),
  ("arms give one place", program "" (two' ++ ["  let c = n == 2_u64;", "  let r = if c {", "    give &n;", "  } else {",
    "    give &n;", "  }", "  let s = r;", "  let e = s^;"]), []),
  ("copied in a loop", program "" (two' ++ ["  let r = &n;", "  let w = &n;", "  loop {", "    let c = r;", "    set w = c;",
    "    set w^ = 3_u64;", "    if n == 3_u64 {", "      break;", "    }", "  }", "  let e = r^;"]), [("c", "n"), ("r", "n")]),
  ("rebound in a loop to a place of the loop", program "" (two' ++ ["  let r = &n;", "  let w = &n;", "  loop {",
    "    let inner = 1_u64;", "    let t = &inner;", "    set w = t;", "    set w^ = 3_u64;", "    set w = &k;",
    "    if t^ == 3_u64 {", "      break;", "    }", "  }", "  let e = r^;"]), [("r", "n"), ("t", "inner")]),
  ("payload through a reference in a loop", program choiceDecl (two' ++ ["  let m = choose(count: 6_u64);",
    "  let r = &m;", "  let w = &m;", "  loop {",
    "    let c = r;", "    match c^ {", "      Missing() => {", "        break;", "      }",
    "      Taken(amount: a, spare: b) => {", "        set a^ = 1_u64;", "        set w = r;",
    "        set c^ = choose(count: 0_u64);", "      }", "    }", "  }"]), [("c", "m"), ("r", "m")]),
  ("leaves and is taken", program purseDecl (two' ++ ["  let q = make_purse(first: 6_u64);", "  let r = &q;", "  let e = r^.count;",
    "  let Purse(count: g, token: held) = move q;", "  let Token(number: x, mark: y) = move held;", "  let last = k;"]), [("r", "q")]),
  ("exchanged in a loop", program "" (two' ++ ["  let r = &n;", "  let q = &k;", "  loop {", "    swap(first: r, second: q);",
    "    if n == 6_u64 {", "      break;", "    }", "  }", "  let e = r^;"]), [("q", "k"), ("r", "n")])]

private def take := "fn take(slot: &u64) -> made: u64 reads(slot) {\n  let e = slot^;\n  return e;\n}\n\n"

private def pass (how : String) :=
  s!"fn pass(slot: &u64) -> made: u64 reads(slot) \{\n  let e = take(slot: {how});\n  let g = e;\n  return g;\n}\n\n"

/-- A copy bound, passed on and assigned to another reference, reads, a write and an
exchange through references, a copied value that is borrowed and one that is taken
apart. -/
def copied : String := program (take ++ pass "slot" ++ pairDecl) (two' ++ ["  let r = &n;", "  let s = r;",
  "  let e = take(slot: r);", "  let g = pass(slot: s);", "  let w = &k;", "  set w = r;", "  let h = &k;",
  "  set r^ = 4_u64;", "  swap(first: r, second: h);", "  let a = r^;", "  let b = a;", "  let c = take(slot: &b);",
  "  let p = make_pair(first: a);", "  let d = p;", "  let i = d.left;"])

/-- The function whose reference parameter has the name another function's own value
has. -/
def sameName : String := program
  ("fn keep(n: &u64) -> made: u64 reads(n) {\n  let e = n^;\n  return e;\n}\n\n" ++
   "fn finish(n: u64) -> made: u64 pure {\n  let e = n;\n  return e;\n}\n\n")
  (two' ++ ["  let e = keep(n: &n);", "  let g = finish(n: e);"])

private def releaseValue : RowParams :=
  { DeclaredPlaces.params with release := fun pt act gone =>
      if pt.fn == "finish" then (releasing ["n"]).release pt act gone else [] }

private def movedOn (decls how : String) : String := program (take ++ decls) (two' ++ ["  let r = &n;", s!"  let e = {how};", "  let g = e;"])

/-- A function that borrows the whole of the run its parameter is of. -/
private def wholeRun (body : List String) : String := program
  ("fn fill(part: &[u64]) -> made: u64 reads(part) {\n" ++ "\n".intercalate body ++ "\n  let e = part^.len;\n  return e;\n}\n\n")
  (two ++ ["  let e = fill(part: &v[0_u64..3_u64]);", "  let g = e;"])

/-- Whether each function of a source only copies what the source fixes the referent of,
by name. -/
def uses (text : String) : List (String × Bool) :=
  ((treeOf text).map fun tree => (readSource tree).fns.map fun f => (f.name, referencesCopied f)).getD []

/-- The references with a fixed referent among the bindings an edge out of a function
releases, whatever the edge ends. -/
def released (prm : RowParams) (text : String) : List (String × List String) :=
  ((treeOf text).map fun tree => (readSource tree).fns.map fun f =>
    (f.name, ((releasedRoots prm { fn := f.name, pos := [], phase := 0 } (bindingRoots f)).filter (knownReference f)).map
      fun r => (r.takeWhile (· != '@')).toString)).getD []

/-- The state's answer, where the code of the program is formed and no call is refused. -/
def otherwise (text : String) (prm : RowParams := DeclaredPlaces.params) : Option (List (String × List (String × String))) :=
  (treeOf text).bind fun tree =>
    let src := readSource tree
    let c := symOf tree none prm
    if !(codeProblems prm src c srcDerives).isEmpty || !(callRejections c srcDerives).isEmpty ||
        !(unformedCalls c (statesOf c srcDerives)).isEmpty || !(missingCalls prm (declaredParams tree none) src c).isEmpty
    then none
    else some (((compared src c srcDerives).filter fun x => !x.2.2.isEmpty).map fun x =>
      (x.1, x.2.2.map fun (r, root) => ((r.takeWhile (· != '@')).toString, (root.takeWhile (· != '@')).toString)))

private def expect (what : String) (got : List (String × List (String × String) × List (String × String)))
    (want : List (String × List (String × String))) : List String :=
  if got.map (fun x => (x.1, named x.2.1)) == want && got.all (·.2.2.isEmpty) then []
  else [s!"{what}: {repr got}"]

#eval show IO Unit from do
  let pathsChecked := paths.flatMap fun (what, text, pairs) =>
    let got := uses text
    let accepted := !got.isEmpty && got.all (·.2)
    unfinished what text ++ expect what (ofText text) (if pairs.isEmpty then [] else [("main", pairs)]) ++
      (if accepted then [] else [s!"{what}: how the references are used: {repr got}"])
  let bad := pathsChecked ++ unfinished "parameters" parameters ++ unfinished "borrowed" borrowed ++ unfinished "assigned" assigned ++
    expect "parameters" (ofText parameters)
      [("fill", [("part", "part^"), ("q", "part^"), ("s", "slot^"), ("slot", "slot^"), ("t", "slot^"), ("u", "slot^")])] ++
    expect "borrowed" (ofText borrowed) [("main", [("h", "a"), ("k", "n"), ("o", "v"), ("r", "n")])] ++
    expect "assigned" (ofText assigned) [("other", [("kept", "last^"), ("last", "last^")])]
  unless bad.isEmpty do throw (IO.userError ("referents the source fixes:\n" ++ "\n".intercalate bad))

#eval show IO Unit from do
  let first := compared firstCaseSource firstCaseSym firstCaseDerives
  let second := compared secondCaseSource secondCaseSym secondCaseDerives
  unless !first.isEmpty && !second.isEmpty && (first ++ second).all (·.2.2.isEmpty) do
    throw (IO.userError s!"referents the source fixes, in the whole programs:\n{repr first}\n{repr second}")

#eval show IO Unit from do
  let only := fun (what : String) (got want : List (String × Bool)) =>
    if got == want then [] else [s!"{what}: {repr got}"]
  let moved := movedOn "" "take(slot: move r)"
  let passed := program (take ++ pass "move slot") (two' ++ ["  let e = pass(slot: &n);"])
  let kept := program "" (two' ++ ["  let r = &n;", "  let e = r^;"])
  let states : List (String × Option (List (String × List (String × String))) × List (String × List (String × String))) :=
    [("moved", otherwise moved, [("main", [("r", "n")])]), ("passed", otherwise passed, [("pass", [("slot", "slot^")])]),
     ("released", otherwise kept (releasing ["r"]), [("main", [("r", "n")])]), ("kept", otherwise kept, []),
     ("run", otherwise (wholeRun ["  let t = &part^;"]), [("fill", [("t", "part^")])]),
     ("copied run", otherwise (wholeRun ["  let q = part;", "  let t = &q^;"]), [("fill", [("t", "part^")])])]
  let bad := unfinished "copied" copied ++ unfinished "sameName" sameName ++
    expect "copied" (ofText copied)
      [("take", [("slot", "slot^")]), ("pass", [("slot", "slot^")]),
       ("main", [("h", "k"), ("r", "n"), ("s", "n")])] ++
    only "copied" (uses copied) [("take", true), ("pass", true), ("make_pair", true), ("main", true)] ++
    only "sameName" (uses sameName) [("keep", true), ("finish", true), ("main", true)] ++
    only "moved" (uses moved) [("take", true), ("main", false)] ++
    only "passed" (uses passed) [("take", true), ("pass", false), ("main", true)] ++
    only "borrowed" (uses (movedOn "" "&r")) [("take", true), ("main", false)] ++
    only "run" (uses (wholeRun ["  let t = &part^;"])) [("fill", false), ("main", true)] ++
    only "copied run" (uses (wholeRun ["  let q = part;", "  let t = &q^;"])) [("fill", false), ("main", true)] ++
    only "part of a run" (uses (wholeRun ["  let t = &part^[0_u64..1_u64];", "  let u = &part^[0_u64];"]))
      [("fill", true), ("main", true)] ++
    only "indexed" (uses (movedOn "" "r[0_u64]")) [("take", true), ("main", false)] ++
    (if released (releasing ["r"]) kept == [("main", ["r"])] then [] else ["a release of `r` is not found"]) ++
    (if releasedRoots releaseValue { fn := "finish", pos := [], phase := 0 } ["n"] == ["n"] &&
        released releaseValue sameName == [("keep", []), ("finish", []), ("main", [])] &&
        otherwise sameName releaseValue == some [] then [] else ["a release crossed functions"]) ++
    (if released (releasing ["n"]) sameName == [("keep", ["n"]), ("finish", []), ("main", [])] then [] else
      [s!"releases of `n`: {repr (released (releasing ["n"]) sameName)}"]) ++
    (states.filter fun x => x.2.1 != some x.2.2).map fun x => s!"{x.1}: the state says {repr x.2.1}"
  unless bad.isEmpty do throw (IO.userError ("uses of references:\n" ++ "\n".intercalate bad))

/-! ## The headers of loops

A loop's header takes no new value for a binding whose referent the source fixes, whatever
type the reading gives its name there. -/

/-- A reading with no type for a bare name read at a loop's own position. -/
private def untypedParams (tree : Tree) : SourceStateParams (sourceStateSettingOf (typeDeclsOf tree)) :=
  let sp := declaredParams tree none
  let atLoop := fun (f : SourceFn) (pos : SPos) =>
    (stmtAt f.body pos).any fun s => s.stmt.prod == "loop_stmt" || s.stmt.prod == "for_stmt"
  { sp with
    exprTy := fun f pos e => if atLoop f pos && e.tokens.length == 1 then none else sp.exprTy f pos e }

/-- REF-1 and STATE-5: only the inner loop reassigns w. Both loops may
change the parameter's storage and the local copy of its value. Neither
can change the fixed aliases, including the alias of an indexed place. -/
private def nestedWrites := program
  ("fn edit(slot: &u64) -> made: u64 writes(slot) {\n" ++
   "  let saved = slot;\n  let n = saved^;\n  let k = n;\n" ++
   "  let v = array_filled::<u64, 2>(value: 1_u64);\n  let w = saved;\n" ++
   "  for (i in 0_u64..2_u64) {\n    let p = &v[i];\n    let q = p;\n" ++
   "    for (j in 0_u64..2_u64) {\n      set w^ = j;\n      set q^ = j;\n" ++
   "      if j == 0_u64 {\n        set w = &k;\n      } else {\n        set w = saved;\n      }\n" ++
   "    }\n  }\n  return k;\n}\n\n")
  ["  let x = 1_u64;", "  let y = edit(slot: &x);"]

#eval show IO Unit from do
  let some tree := treeOf nestedWrites | throw (IO.userError "nested writes did not parse")
  let src := readSource tree
  let sp := untypedParams tree
  let headers := src.fns.flatMap fun f =>
    (buildFn DeclaredPlaces.params sp src f).headers.map fun (point, h) =>
      let bare := fun r : String => (r.takeWhile (· != '@')).toString
      (point.pos, h.scope.map bare, h.anywhere.map (fun x : String × ChangedPlace => bare x.1), h.holders.map bare)
  -- The outer counter is in scope at the inner header only.
  let atHeader := fun (pos : SPos) (hasCounter : Bool) =>
    headers.any fun (q, scope, possible, _) =>
      q == pos && [scope, possible].all fun rs =>
        rs.contains "i" == hasCounter && ["slot^", "k", "v", "w"].all (fun r => rs.contains r)
  unless headers.length == 2 && atHeader [5] false && atHeader [5, 0, 2] true do
    throw (IO.userError s!"wrong roots at nested loop headers: {repr headers}")
  unless headers.all (fun (_, scope, possible, holders) =>
      ["slot", "saved", "p", "q"].all fun r => !(scope ++ possible ++ holders).contains r) do
    throw (IO.userError s!"nested writes include fixed aliases: {repr headers}")

/-- REF-1 and STATE-5: the loop writes through `w`, which it rebinds. The row writes
`dest` alone, and `source` is only read. -/
private def writesOne := program
  ("fn edit(dest: &u64, source: &u64) -> made: u64 reads(source), writes(dest) {\n" ++
   "  let w = dest;\n  let n = 0_u64;\n" ++
   "  for (i in 0_u64..2_u64) {\n    set w^ = i;\n    set w = &n;\n  }\n  return source^;\n}\n\n")
  ["  let x = 1_u64;", "  let z = 2_u64;", "  let y = edit(dest: &x, source: &z);"]

/- The list of such a loop before its places are resolved: every place is unknown, as
where nothing resolves one, so the list has all that the scope admits. This is the list
the source alone gives, and no accepted run. Where the scope has the referent of a
parameter the row does not write, `source^` is in it. -/
#eval show IO Unit from do
  let some tree := treeOf writesOne | throw (IO.userError "the write of one parameter did not parse")
  let src := readSource tree
  let listed : List (List String × List String) := src.fns.flatMap fun f =>
    (buildFn DeclaredPlaces.params (declaredParams tree none) src f).headers.map fun (_, h) =>
      (h.anywhere.map (fun x : String × ChangedPlace => x.1),
        ((h.header fun _ _ _ => none).writes.map (fun x : String × ChangedPlace => x.1)).eraseDups)
  unless listed.length == 1 && listed.all (fun (possible, writes) =>
      ["dest^", "source^"].all (fun r => possible.contains r) && writes.contains "dest^" && !writes.contains "source^") do
    throw (IO.userError s!"the unresolved list of the loop: {repr listed}")

/-- Inspect candidates before the scope filter can mask a wrong one.
Each program has one loop and keeps ordinary writable roots in scope. -/
private def candidates {σ : StateSetting} (sp : SourceStateParams σ) (src : Source) : List (List String) :=
  src.fns.flatMap fun f =>
    (buildFn DeclaredPlaces.params sp src f).headers.map fun (_, h) =>
      h.anywhere.map fun (r, _) => (r.takeWhile (· != '@')).toString

/-- Keep the overlay roots, a loop's counter apart, and the holder summaries separate. -/
def changed {σ : StateSetting} (c : SrcCode σ) : List (List String × List String) :=
  let bare := fun r : String => (r.takeWhile (· != '@')).toString
  c.table.filterMap fun (_, i) => match i with
    | .header _ _ h => some ((h.overlayRoots.filter fun r => h.counted.map (·.root) != some r).map bare, h.summaries.map (bare ·.1))
    | _ => none

private def runs := ["  let v = array_filled::<u64, 4>(value: 1_u64);", "  let z = array_filled::<u64, 4>(value: 2_u64);"]

/-- Loops that write through a reference and assign it another one, a run in the first
and a place in the second, beside `r`, which nothing assigns. -/
def rebound : List (String × List String) := [
  (program "" (two' ++ runs ++ ["  let r = &n;", "  let p = &v[0_u64..2_u64];", "  let w = &v[0_u64..2_u64];",
    "  for (i in 0_u64..2_u64) {",
    "    set w^[i] = 3_u64;", "    set w = &z[1_u64..3_u64];", "  }", "  let e = r^;"]), ["v", "z"]),
  (program "" (two' ++ ["  let r = &n;", "  let w = &n;", "  loop {", "    set w^ = 3_u64;", "    if k == 3_u64 {",
    "      break;", "    }", "    set w = &k;", "  }", "  let e = r^;"]), ["n", "k"])]

#eval show IO Unit from do
  let bad := rebound.flatMap fun (text, roots) => match treeOf text with
    | none => ["no tree"]
    | some tree =>
      let typed := changed (symOf tree)
      let sp := untypedParams tree
      let src := readSource tree
      let bare := changed (Kernel.srcCode DeclaredPlaces.params sp src)
      let possible := candidates sp src
      (if possible.length == 1 && possible.all (fun rs =>
          roots.all (fun r => rs.contains r) && !rs.contains "r" && !rs.contains "p") then []
       else [s!"with no type for a name, the possible roots are {repr possible}"]) ++
      (if typed == [(roots, ["w"])] then [] else [s!"the headers change {repr typed}"]) ++
        (if bare.length == 1 && bare.all (fun (rs, ws) =>
            (rs ++ ws).contains "w" && !(rs ++ ws).contains "r" && !(rs ++ ws).contains "p") then []
         else [s!"with no type for a name, the headers change {repr bare}"])
  unless bad.isEmpty do throw (IO.userError ("the headers of loops:\n" ++ "\n".intercalate bad))

/-! ## A state that says otherwise -/

/-- A version with two targets, as after a join of two references, refers to neither
root alone. -/
def joined : State StateCounter.cx :=
  { nodes := [{ name := "r1", kind := .val (.ref [{ cond := [], root := "a", ver := "a0", path := [] },
      { cond := [], root := "b", ver := "b0", path := [] }]), ty := RelProbe.T.ref RelProbe.u64 },
      { name := "r2", kind := .val (.ref [{ cond := [], root := "a", ver := "a0", path := [] }]),
        ty := RelProbe.T.ref RelProbe.u64 }] }

#guard !joined.refersWhole "r1" "a" && !joined.refersWhole "r1" "b"
#guard joined.refersWhole "r2" "a" && !joined.refersWhole "r2" "b"

end KnownReferents

#print axioms Kernel.DescribeProof.KnownReferents.source_walks
#print axioms Kernel.referentsKnown
