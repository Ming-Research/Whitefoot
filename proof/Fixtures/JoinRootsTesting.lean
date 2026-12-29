import Fixtures.DeclaredPlaces
import Fixtures.EmptyBlocks

/-!
# Roots at joins and headers of source programs (#2026)

`Into.formedIn` asks that every input of a join has the roots the join's state
has and no other, an input the basis leaves out among them [STATE-4], and that the state on
entering a counted loop has its binder's root. A program refused by either is
one no theorem speaks of, and no proof would show it. The cases exercise
the specification's rules. Every way to a join agrees on what is live [LIV-1], a body
that consumes an outer binding makes it again [OWN-11], a counted binder is made
before the header [GRAM-13], and a block's own bindings end with it.

Each program's code covers a run, and the run reaches the value written
beside it, worked out by hand. One marked `out` has a join with an input left
out. `report` checks symbolic formation and flow at every point. These checks
do not decide source name resolution or ownership. Where two ways
merge before meeting the third, we also test the roots directly.
-/

namespace JoinRootsTesting

open Kernel Fixture DeclaredPlaces

/-- A program, the value `e` has at its end, and whether a join of it leaves an
input out. -/
structure Trial where
  what : String
  body : List String
  e : Int
  out : Bool := true

/-- The declarations each program has. -/
def decls : String := burnDecl ++
  "enum Choice {\n  Missing();\n  Taken(amount: u64, spare: u64);\n}\n\n" ++
  "fn choose(count: u64) -> made: Choice pure {\n  if count == 0_u64 {\n    return Choice::Missing();\n  }\n" ++
  "  return Choice::Taken(amount: count, spare: 2_u64);\n}\n\n" ++
  "fn raise(old: Token) -> made: Token pure {\n  let n = old.number +wrap 1_u64;\n" ++
  "  return Token(number: n, mark: 6_u64);\n}\n\n" ++
  "fn renew(old: Token) -> made: Token pure waits {\n  return move old;\n}\n\n" ++
  "enum Only {\n  One(v: u64);\n}\n\n"

/-- The body with what each starts from: a purse with 8 and a token with 6, `k`
with 8, which the state does not know, and `n` with 0. -/
def Trial.lines (t : Trial) : List String :=
  ["  let s = make_purse(first: 6_u64);", "  let k = s.count;", "  let n = 0_u64;"] ++ t.body

/-- The program. A `main` that starts a call waits [WAIT-3]. -/
def Trial.text (t : Trial) : String :=
  let text := program decls t.lines
  if t.body.any fun l => (l.splitOn "spawn").length > 1 then
    text.replace "ExitStatus pure {" "ExitStatus pure waits {"
  else text

/-- The position of the last statement: a line at `main`'s own depth begins one
unless it closes a block or a header. -/
def Trial.last (t : Trial) : SPos :=
  [(t.lines.filter fun l => l.startsWith "  " && !l.startsWith "   " && !l.startsWith "  }" &&
    !l.startsWith "  )").length - 1]

/-- The joins of a code that leave an input out, each with the numbers of the
inputs left out. -/
def leavingOut {σ : StateSetting} (c : SrcCode σ) (derives : State σ → Obligation → Bool) :
    List (SPt × List Nat) :=
  let states := Kernel.statesOf c derives
  c.table.filterMap fun (q, i) => match i with
    | .join _ _ inputs =>
      let out := inputs.zipIdx.filterMap fun ((p, acts), k) =>
        if ((states.lookup p).map (·.applyAll acts)).any (basisContradictory _) then some k else none
      if out.isEmpty then none else some (q, out)
    | _ => none

def Trial.runFailures (t : Trial) : List String :=
  match treeOf t.text with
  | none => [s!"{t.what}: the source does not parse"]
  | some tree => problems t.what t.text ++
      (if endHolds t.text "e" t.last t.e then [] else [s!"{t.what}: e never holds {t.e}"]) ++
      if (leavingOut (symOf tree) srcDerives).isEmpty == t.out then [s!"{t.what}: inputs left out: {!t.out}"] else []

def report (ts : List Trial) : IO Unit := do
  let bad := ts.flatMap fun t => t.runFailures ++ unfinished t.what t.text
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-! ## What an arm left out does before the join -/

/-- The inner first arm contradicts the outer test. If both inner arms
consume `s`, the outer false edge must consume it too [OWN-17, LIV-1]. -/
def inside (what : String) (dead live : List String) (e : Int) (pre post : List String := []) (last : String := "n")
    (consumeElse : Bool := false) : Trial where
  what
  body := pre ++ ["  if k >= 3_u64 {", "    if k < 2_u64 {"] ++ dead.map ("      " ++ ·) ++ ["    } else {"] ++
    live.map ("      " ++ ·) ++ ["    }"] ++
    (if consumeElse then ["  } else {", "    burn(old: move s.token);"] else []) ++
    ["  }"] ++ post ++ [s!"  let e = {last};"]
  e

def arms : List Trial := [
  inside "a counted loop in the arm left out" ["for (i in 0_u64..k) {", "  set n = i;", "}"] ["set n = 1_u64;"] 1,
  inside "a counted loop in the arm that stays" ["set n = 1_u64;"] ["for (i in 0_u64..3_u64) {", "  set n = i;", "}"] 2,
  inside "counted loops one in another in the arm left out"
    ["for (i in 0_u64..k) {", "  for (j in i..k) {", "    set n = j;", "  }", "}"] ["set n = 1_u64;"] 1,
  inside "an owner updated in the arm left out" ["set s.token = raise(old: move s.token);"] ["set n = 1_u64;"] 6
    (last := "s.token.number"),
  inside "an owner made again in the arm that stays" ["set n = 1_u64;"]
    ["burn(old: move s.token);", "set s = make_purse(first: 9_u64);"] 9 (last := "s.token.number"),
  inside "an owner taken apart in one arm and moved from in the other"
    ["let Purse(count: c, token: t) = move s;", "burn(old: move t);", "set n = c;"]
    ["burn(old: move s.token);", "set n = 1_u64;"] 1 (consumeElse := true),
  inside "the same, the other way round" ["burn(old: move s.token);", "set n = 1_u64;"]
    ["let Purse(count: c, token: t) = move s;", "burn(old: move t);", "set n = c;"] 8 (consumeElse := true),
  inside "a reference bound again in the arm left out" ["set r = &q;"] ["set n = 1_u64;"] 1
    (pre := ["  let q = 9_u64;", "  let r = &n;"]) (last := "r^"),
  inside "a reference bound again in the arm that stays" ["set n = 1_u64;"] ["set r = &q;"] 9
    (pre := ["  let q = 9_u64;", "  let r = &n;"]) (last := "r^"),
  inside "payloads of a call's result in the arm left out"
    ["match choose(count: k) {", "  Missing() => {", "    set n = 3_u64;", "  }", "  Taken(amount: a, spare: b) => {",
      "    let h = a;", "    set n = h;", "  }", "}"] ["set n = 1_u64;"] 1,
  inside "a join of arms none of which stays"
    ["let h = n;", "if h == 0_u64 {", "  let u = 1_u64;", "  set n = u;", "} else {", "  set n = 2_u64;", "}",
      "set n = h;"]
    ["let h = 4_u64;", "set n = h;"] 4,
  inside "a value delivered in the arm left out"
    ["let x = match choose(count: k) {", "  Missing() => {", "    give 1_u64;", "  }",
      "  Taken(amount: a, spare: b) => {",
      "    let h = b;", "    give h;", "  }", "}", "set n = x;"] ["set n = 1_u64;"] 1]

#eval report arms

/-! ## Ways that leave blocks and loops -/

/-- A break or continue reaches the join directly. The other ways either
reach it separately or meet before the last statement of the loop body. -/
def exits (separate : Bool) : List Trial :=
  let otherArm := fun (steps : List String) => if separate then ["    } else {"] ++ steps else []
  [
  { what := "a break in the arm left out", e := 5
    body := ["  loop {", "    let o = 5_u64;", "    if k >= 3_u64 {", "      if k < 2_u64 {", "        let u = 1_u64;",
      "        set n = u;", "        break;", "      }"] ++ otherArm ["      break;"] ++
      ["    }", "    set n = o;", "    break;", "  }", "  let e = n;"] },
  { what := "a continue in the arm left out", e := 1
    body := ["  for (i in 0_u64..2_u64) {", "    let w = i;", "    if k >= 3_u64 {", "      if k < 2_u64 {",
      "        let u = w;", "        set n = u;", "        continue;", "      }"] ++ otherArm ["      continue;"] ++
      ["    }", "    set n = w;", "  }", "  let e = n;"] },
  { what := "an owner ended and made again on each way round", e := 1
    body := ["  for (i in 0_u64..2_u64) {", "    burn(old: move s.token);", "    if k >= 3_u64 {",
      "      if k < 2_u64 {", "        set s = make_purse(first: 9_u64);", "        continue;", "      }"] ++
      otherArm ["      set s = make_purse(first: i);", "      continue;"] ++
      ["    }", "    set s = make_purse(first: i);", "  }", "  let e = s.token.number;"] }]

#eval report (exits true)

/-- At a second join an input can have a fact under a condition added by
the first join and another the same fact unconditionally. The name check
in `joinFormed` then stops before `hasRootsOf`. Compare every incoming
state with the computed join even in that case. -/
def rootsAtJoins {σ : StateSetting} (c : SrcCode σ) (derives : State σ → Obligation → Bool) : Bool :=
  let states := Kernel.statesOf c derives
  c.table.all fun (q, i) => match i with
    | .join _ _ inputs => (states.lookup q).any fun joined =>
      inputs.all fun (p, acts) => (states.lookup p).any fun st => (st.applyAll acts).hasRootsOf joined
    | _ => true

#eval show IO Unit from do
  let bad := (exits false).flatMap fun t =>
    t.runFailures ++
      if (treeOf t.text).any (fun tree => rootsAtJoins (symOf tree) srcDerives) then []
      else [s!"{t.what}: missing input or root"]
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

def ways : List Trial := [
  { what := "no else", e := 0
    body := ["  if k >= 3_u64 {", "    let h = 2_u64;", "    if k < 2_u64 {", "      let u = h;",
      "      set n = u;", "    }",
      "  }", "  let e = n;"] },
  { what := "a value selected, one arm left out", e := 5
    body := ["  if k >= 3_u64 {", "    let x = if k < 2_u64 {", "      let u = 4_u64;", "      give u;", "    } else {",
      "      let w = 5_u64;", "      give w;", "    }", "    set n = x;", "  }", "  let e = n;"] },
  { what := "a break of an outer counted loop in the arm left out", e := 1
    body := ["  for @outer (i in 0_u64..2_u64) {", "    let a = i;", "    for (j in 0_u64..2_u64) {",
      "      let t = j;",
      "      if k >= 3_u64 {", "        if k < 2_u64 {", "          let u = t;", "          break @outer;", "        }",
      "      }", "      set n = a;", "    }", "  }", "  let e = n;"] },
  { what := "a started call before the arms and joined after them", e := 6
    body := ["  let t = spawn renew(old: move s.token);", "  if k >= 3_u64 {", "    if k < 2_u64 {",
      "      set n = 1_u64;",
      "    } else {", "      set n = 2_u64;", "    }", "  }", "  let e = t.number;"] },
  { what := "a started call in the arm left out", e := 2
    body := ["  if k >= 3_u64 {", "    if k < 2_u64 {", "      let t = spawn renew(old: move s.token);",
      "      let h = t.number;", "      set n = h;", "    } else {", "      burn(old: move s.token);",
        "      set n = 2_u64;",
      "    }", "  } else {", "    burn(old: move s.token);", "  }", "  let e = n;"] }]

#eval report ways

/-! ## Counted loops and matches where no input is left out -/

def loops : List Trial := [
  { what := "no iteration", out := false, e := 0
    body := ["  for (i in 0_u64..0_u64) {", "    set n = 5_u64;", "  }", "  let e = n;"] },
  { what := "a body that runs no statement", out := false, e := 0
    body := ["  for (i in 0_u64..2_u64) {", "  }", "  let e = n;"] },
  { what := "a body that never goes round", out := false, e := 0
    body := ["  for (i in 0_u64..2_u64) {", "    set n = i;", "    break;", "  }", "  let e = n;"] },
  { what := "endpoints in a field and the binder outside", out := false, e := 7
    body := ["  for (i in 5_u64..s.count) {", "    for (j in i..s.count) {", "      for (l in j..s.count) {",
      "        set n = l;", "      }", "    }", "  }", "  let e = n;"] },
  { what := "one name for the binders of loops after one another", out := false, e := 3
    body := ["  for (i in 0_u64..2_u64) {", "    set n = i;", "  }", "  for (i in 2_u64..4_u64) {",
      "    set n = i;", "  }",
      "  let e = n;"] },
  { what := "a counted loop in a loop that goes round", out := false, e := 1
    body := ["  loop {", "    for (i in 0_u64..2_u64) {", "      set n = i;", "    }", "    if n == 1_u64 {",
      "      break;",
      "    }", "  }", "  let e = n;"] },
  { what := "a reference to the binder", out := false, e := 1
    body := ["  for (i in 0_u64..2_u64) {", "    let r = &i;", "    set n = r^;", "  }", "  let e = n;"] },
  { what := "the endpoint written in the body", out := false, e := 7
    body := ["  for (i in 0_u64..k) {", "    set k = 1_u64;", "    set n = i;", "  }", "  let e = n;"] },
  { what := "a match with one arm", out := false, e := 4
    body := ["  let o = Only::One(v: 4_u64);", "  match o {", "    One(v: x) => {", "      set n = x;", "    }", "  }",
      "  let e = n;"] },
  { what := "a match with one arm that binds nothing", out := false, e := 0
    body := ["  let o = Only::One(v: 4_u64);", "  match o {", "    One(..) => {", "    }", "  }", "  let e = n;"] }]

#eval report loops

/-- A whole write through a joined reference just before a header [STATE-3, STATE-4,
STATE-5]. The loop changes the branch condition. Read both roots afterwards
so a write to both, or to the other root, gives a different answer. -/
private def joinedWrite (test : String) (answer : Int) : Trial where
  what := "joined write before a loop with " ++ test
  out := false
  e := answer
  body := ["  let q = 2_u64;", "  let r = &n;", "  if " ++ test ++ " {", "    set r = &q;", "  }",
    "  set r^ = 5_u64;", "  for (i in 0_u64..1_u64) {", "    set k = i;", "  }", "  let e = n +wrap q;"]

-- k starts at 8. Writing q gives 0 + 5 and writing n gives 5 + 2.
#eval report [joinedWrite "k >= 3_u64" 5, joinedWrite "k < 3_u64" 7]

-- Both endpoints may equal the old length [REF-4]. Rebinding the parent
-- keeps the earlier copy's two elements [REF-1, REF-2].
#eval report [
  { what := "a range rebound to its empty suffix before a loop", out := false, e := 2
    body := ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let r = &v[1_u64..3_u64];",
    "  let old = r;", "  set r = &r^[2_u64..2_u64];", "  for (i in 0_u64..1_u64) {",
    "    set n = old^.len;", "  }", "  let m = r^.len;", "  let e = n -wrap m;"] }]

/-! ## Ways that differ in their own bindings, with no input left out

The inputs of a join agree on its roots though the ways to it had bindings of their own,
or ended an outer one and made it again. A write of a whole binding through a reference
before a loop gives the binding a version the header takes. -/

def differing : List Trial := [
  { what := "a binding one arm declares", out := false, e := 4
    body := ["  if k >= 3_u64 {", "    let u = 4_u64;", "    set n = u;", "  } else {", "    set n = 1_u64;", "  }",
      "  let e = n;"] },
  { what := "the same, with the other arm run", out := false, e := 1
    body := ["  if k < 3_u64 {", "    let u = 4_u64;", "    set n = u;", "  } else {", "    set n = 1_u64;", "  }",
      "  let e = n;"] },
  { what := "an outer binding one arm ends and makes again", out := false, e := 9
    body := ["  if k >= 3_u64 {", "    burn(old: move s.token);", "    set s = make_purse(first: 9_u64);", "  }",
      "  let e = s.token.number;"] },
  { what := "an outer binding each arm ends", out := false, e := 2
    body := ["  if k >= 3_u64 {", "    let h = 2_u64;", "    burn(old: move s.token);", "    set n = h;", "  } else {",
      "    burn(old: move s.token);", "  }", "  let e = n;"] },
  { what := "breaks that leave different bindings", out := false, e := 1
    body := ["  loop {", "    let o = 5_u64;", "    if k >= 3_u64 {", "      let u = 1_u64;", "      set n = u;",
      "      break;", "    }", "    let w = o;", "    set n = w;", "    break;", "  }", "  let e = n;"] },
  { what := "a continue that leaves other bindings than the end of the body", out := false, e := 1
    body := ["  for (i in 0_u64..2_u64) {", "    let o = i;", "    if o == 0_u64 {", "      let u = 7_u64;",
      "      set n = u;", "      continue;", "    }", "    let w = o;", "    set n = w;", "  }", "  let e = n;"] },
  { what := "a whole binding written through a reference before a loop", out := false, e := 5
    body := ["  let r = &n;", "  set r^ = 5_u64;", "  for (i in 0_u64..2_u64) {", "    set k = i;", "  }",
      "  let e = n;"] },
  { what := "the same, with the binding written in the loop", out := false, e := 1
    body := ["  let r = &n;", "  set r^ = 5_u64;", "  for (i in 0_u64..2_u64) {", "    set n = i;", "  }",
      "  let e = r^;"] }]

#eval report differing

/-! ## In an atomic block

The state an atomic statement opens is a root of its own, which each way to a
join in the block has. -/

#eval show IO Unit from do
  let bad := EmptyBlocks.wrongAtomic "an arm left out in an atomic block" ["    let c = value^;", "    if c <= 3_u64 {",
      "      let h = c;", "      if 5_u64 <= c {", "        let u = h;", "        set value^ = u;", "      } else {",
      "        set value^ = 2_u64;", "      }", "    }"] ++
    EmptyBlocks.wrongAtomic "a counted loop in an atomic block" ["    for (i in 0_u64..2_u64) {",
      "      set value^ = i;",
      "    }"]
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-! ## Controls

The same codes with one act changed: an arm left out that also ends an outer
binding, and a counted loop entered without its binder. Each is refused at the
point the condition is asked at, and nowhere before the change. -/

/-- The points where formation fails, and whether all join inputs have the
roots of the joined state, checked independently of formation. -/
def unformed (t : Trial) (change : ∀ {σ : StateSetting}, List (SPt × List Nat) → SPt → Into σ SPt → Into σ SPt) :
    Option (List (SPos × Nat) × Bool) :=
  (treeOf t.text).map fun tree =>
    let c := symOf tree
    let out := leavingOut c srcDerives
    let c := { c with table := c.table.map fun (x : SPt × Into (sourceStateSettingOf (typeDeclsOf tree)) SPt) =>
      (x.1, change out x.1 x.2) }
    let states := Kernel.statesOf c srcDerives
    let bad := c.order.filter fun p => !SymCode.formedAt c srcDerives (fun q => states.lookup q) p
    (bad.map (fun (p : SPt) => (p.pos, p.phase)), rootsAtJoins c srcDerives)

/-- The code as it is. -/
def asIs {σ : StateSetting} (_ : List (SPt × List Nat)) (_ : SPt) (i : Into σ SPt) : Into σ SPt := i

def lostInArm : Trial := inside "a binding ended in the arm left out" ["set n = 3_u64;"] ["set n = 1_u64;"] 1

/-- A join whose inputs left out have not the root of `k`. -/
def endingK {σ : StateSetting} (out : List (SPt × List Nat)) (q : SPt) : Into σ SPt → Into σ SPt
  | .join j f ins => .join j f (ins.zipIdx.map fun ((p, acts), k) =>
      (p, if (out.lookup q).any (·.contains k) then acts ++ [.leave (binderName "k" [1])] else acts))
  | i => i

/-- A join whose other inputs have not the root of `k`: the join has it not
either, and an input left out has one more. -/
def endingKBeside {σ : StateSetting} (out : List (SPt × List Nat)) (q : SPt) : Into σ SPt → Into σ SPt
  | .join j f ins => .join j f (ins.zipIdx.map fun ((p, acts), k) =>
      (p, if (out.lookup q).any (!·.contains k) then acts ++ [.leave (binderName "k" [1])] else acts))
  | i => i

/-- A header entered without the root of its binder. -/
def unbound {σ : StateSetting} (_ : List (SPt × List Nat)) (_ : SPt) : Into σ SPt → Into σ SPt
  | .header e acts h => .header e (acts.filter fun
      | .declare _ root _ _ => !h.counted.any (·.root == root)
      | _ => true) h
  | i => i

def countedOnce : Trial where
  what := "a counted loop"
  body := ["  for (i in 0_u64..2_u64) {", "    set n = i;", "  }", "  let e = n;"]
  e := 1

#eval show IO Unit from do
  let same := [lostInArm, countedOnce].map fun t => unformed t asIs
  let ended := unformed lostInArm endingK
  let beside := unformed lostInArm endingKBeside
  let without := unformed countedOnce unbound
  unless same == [some ([], true), some ([], true)] && ended == some ([([4], 0)], false) &&
      beside.any (fun pair => pair.1.contains ([4], 0) && pair.2) &&
      without.any (fun pair => pair.1.contains ([3], 0)) do
    throw (IO.userError s!"unchanged {repr same}, ended {repr ended}, beside {repr beside}, without its binder {repr without}")

end JoinRootsTesting
