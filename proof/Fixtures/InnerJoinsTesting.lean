import Fixtures.InheritedCopies
import Whitefoot.Render

/-! # Nested sites that combine one binding, by mixes of a few parts

An outer iteration is made of a part before, an inner part with one or two more
layers, and a part after. Each part has its lines and, written beside them as a
function on the values of `s` and `t`, what one iteration does to them in source
order. That function is the reference for the values: [PAR-1] gives every place
the value it holds when the members execute in order. Races are those of [EXEC-4].

Every program runs with all of its derived sites overlapped, and with the sites of
one depth in order. No execution may race or end otherwise. For each
member that runs overlapped, each write of `s` and each read that a join makes of
a copy of `s` stands at an entry of that member's listing where the member, alone,
arrives [PAR-1, WAIT-2]. Where every part only adds to `s`, the outer loop and a
site inside it must both be derived [PAR-4]: refusing all nesting would pass the
rest. -/

namespace InnerJoinsTesting

open Kernel DerivedSites MemberProbe MemberProbe.CopyCases

/-- The values of `s` and `t`. -/
abbrev Values := Nat × Nat

structure Part where
  name : String
  lines : List String := []
  /-- What outer iteration `i` does. -/
  act : Nat → Values → Values := fun _ v => v
  /-- Every access of `s` is one of a sum. -/
  adds : Bool := false

def indent (ls : List String) : List String := ls.map ("  " ++ ·)
def when_ (c : String) (ls : List String) : List String := [s!"if {c} \{"] ++ indent ls ++ ["}"]
def loop_ (x : String) (ls : List String) (bound : String := "2_u64") : List String :=
  [s!"for ({x} in 0_u64..{bound}) \{"] ++ indent ls ++ ["}"]
def at_ (k : Nat) : String := s!"i == {k}_u64"
def plus (n : Nat) : List String := [s!"set s = s +wrap {n}_u64;"]
def setTo (n : Nat) : List String := [s!"set s = {n}_u64;"]

def onS (k : Nat) (f : Nat → Nat) : Nat → Values → Values := fun i (s, t) => (if i == k then f s else s, t)
def copied (k : Nat) : Nat → Values → Values := fun i (s, t) => (s, if i == k then s else t)

def before : List Part := [
  { name := "nothing", adds := true },
  { name := "a write in 0", lines := when_ (at_ 0) (setTo 7), act := onS 0 fun _ => 7 },
  { name := "a read in 0", lines := when_ (at_ 0) ["set t = s;"], act := copied 0 },
  { name := "a sum in 1", lines := when_ (at_ 1) (plus 5), act := onS 1 (· + 5), adds := true },
  { name := "a product in 0", lines := when_ (at_ 0) ["set s = s *wrap 3_u64;"], act := onS 0 (· * 3) },
  { name := "a call that writes in 1", lines := when_ (at_ 1) ["put(s: &s, v: 7_u64);"], act := onS 1 fun _ => 7 }]

def inside : List Part := [
  { name := "a sum in 0", lines := loop_ "j" (when_ (at_ 0) (plus 1)), act := onS 0 (· + 2), adds := true },
  { name := "a sum in 1", lines := loop_ "j" (when_ (at_ 1) (plus 1)), act := onS 1 (· + 2), adds := true },
  { name := "a mark in 0", lines := loop_ "j" (when_ (at_ 0) (setTo 7)), act := onS 0 fun _ => 7 },
  { name := "a sum by a call in 0", lines := loop_ "j" (when_ (at_ 0) ["add(p: &s, v: 1_u64);"]),
    act := onS 0 (· + 2), adds := true },
  { name := "a run of two sums in 0", lines := when_ (at_ 0) (plus 1) ++ when_ (at_ 0) (plus 2),
    act := onS 0 (· + 3), adds := true },
  { name := "a loop that is empty in 0", lines := loop_ "j" (plus 1) "i", act := onS 1 (· + 1), adds := true },
  { name := "two loops around a sum in 0", lines := loop_ "j" (loop_ "k" (when_ (at_ 0) (plus 1))),
    act := onS 0 (· + 4), adds := true },
  { name := "an innermost loop that one middle iteration reaches",
    lines := loop_ "j" (when_ "j == 1_u64" (loop_ "k" (plus 1))), act := fun _ (s, t) => (s + 2, t), adds := true },
  { name := "a sum beside an innermost loop that adds in 0",
    lines := loop_ "j" (plus 1 ++ loop_ "k" (when_ (at_ 0) (plus 1))),
    act := fun i (s, t) => (s + (if i == 0 then 6 else 2), t), adds := true },
  { name := "a write beside an innermost loop, both in 0",
    lines := loop_ "j" (when_ (at_ 0) (setTo 7) ++ loop_ "k" (when_ (at_ 0) (plus 1))), act := onS 0 fun _ => 9 },
  { name := "a loop launched twice that adds in 0",
    lines := ["let n = 0_u64;", "loop {"] ++ indent (when_ "n == 2_u64" ["break;"] ++ ["set n = n +wrap 1_u64;"] ++
      loop_ "j" (when_ (at_ 0) (plus 1))) ++ ["}"], act := onS 0 (· + 4), adds := true }]

def after : List Part := [
  { name := "nothing", adds := true },
  { name := "a write in 1", lines := when_ (at_ 1) (setTo 9), act := onS 1 fun _ => 9 },
  { name := "a read in 1", lines := when_ (at_ 1) ["set t = s;"], act := copied 1 },
  { name := "a loop that adds in 1", lines := loop_ "q" (when_ (at_ 1) (plus 4)), act := onS 1 (· + 8), adds := true }]

structure Mix where
  program : Program
  lines : List String
  adds : Bool

def mix (a b c : Part) : Mix :=
  let parts := [a, b, c]
  let body := parts.flatMap (·.lines)
  let used := fun (call : String) (fn : List String) => if body.any fun l => (l.splitOn call).length > 1 then fn ++ [""] else []
  let lines := used "add(" MemberProbe.InheritedCopies.addFn ++ used "put(" putFn ++ ["fn main() -> result: u64 pure {", "  let s = 1_u64;", "  let t = 0_u64;"] ++
    times 2 (indent (indent body)) ++ ["  return s;", "}"]
  let (s, t) := [0, 1].foldl (fun (v : Values) i => parts.foldl (fun v p => p.act i v) v) (1, 0)
  { lines, adds := parts.all (·.adds)
    program := { name := s!"{a.name}, {b.name}, {c.name}", source := programOf lines,
                 watch := [("s", [0], u64V s), ("t", [1], u64V t)] } }

/-- The steps of one execution, to where no strand has one. -/
def run (c : Started SiteCode) (env : Env) (pick : Nat → Nat → Nat) : Nat → Machine SourcePt → Option (List Turn)
  | 0, _ => none
  | n + 1, m => do
    let choices := strandSteps c env m
    let some (y, u) := choices[pick n choices.length]? | return []
    return ⟨m, u, y⟩ :: (← run c env pick n u)

/-- Whether a member, alone, comes to stand at a statement. -/
def comes (c : Started SiteCode) (env : Env) (y : StrandId) (q : SitePlace) : Nat → Machine SourcePt → Bool
  | 0, _ => false
  | n + 1, m => standsAt y q.fn q.here m || (stepBy c env.solo m y).any (comes c env y q n)

/-- The accesses of the binding `root` that an overlapped member around them has no
entry for: each write, and each read of a copy by a join. -/
def uncovered (c : Started SiteCode) (env : Env) (root : String) (steps : List Turn) : List String :=
  steps.flatMap fun t => (stepAccesses t.pre t.post).flatMap fun (s, a) =>
    let joining := match (t.pre.strand? s).map (·.mode) with
      | some (.joining ..) => true
      | _ => false
    let original := (t.pre.standsFor a.place).root
    match original with
    | .binding _ name =>
      if name != root || !(a.writes || joining) then [] else
      t.pre.members.filterMap fun (y, k) =>
        if !k.taken || !y.isPrefixOf s || ownRootB y original then none else
        match starts steps y k with
        | none => some s!"no launch of {y}"
        | some (launch, g) =>
          let listed := ((c.code.launchView g.point).member k.index).accesses
          if listed.any fun u => !u.own && (!a.writes || u.use.writes) && u.place.any fun q =>
              q.place.root == .binding name && comes c env y q 2000 launch.post then none
          else some s!"{if a.writes then "write" else "read"} by {s} in member {y}, joining {joining}"
    | _ => []

/-- All sites overlapped under two schedules, then those of one depth in order. -/
def choices : List (Env × (Nat → Nat → Nat)) :=
  [fun _ _ => 0, fun _ k => k - 1].map (taking.unordered, ·) ++ [0, 1].map fun d => (({ overlap := fun origin _ => origin.length != d } : Env).unordered, fun _ k => k - 1)

/-- What is wrong of a program, and how deep its overlapped members lie. -/
def faults (p : Program) (root : String := binderName "s" [0]) : List String × Nat := Id.run do
  let c : Started SiteCode := ⟨p.code, {}, EntryStart.formed_empty⟩
  let ps := p.watching
  let start := Machine.start c
  let mut bad := []
  let mut depth := 0
  for ((env, pick), n) in choices.zipIdx do
    let some steps := run c env pick 3000 start | return (bad ++ [s!"{p.name}, choice {n}: out of steps"], depth)
    let some t := steps.getLast? | return (bad ++ [s!"{p.name}, choice {n}: no step"], depth)
    let seen := steps.foldl (fun old t => last ps old t.post) (last ps ps.none start)
    unless t.post.ended.isSome && seen.values == p.watch.map (fun (_, _, v) => some v) do
      bad := bad ++ [s!"{p.name}, choice {n}: ends with {shown seen}{standing t.post}"]
    if racesE t.post.trace.toList then bad := bad ++ [s!"{p.name}, choice {n}: a race"]
    let missing := (uncovered c env root steps).eraseDups
    unless missing.isEmpty do bad := bad ++ [s!"{p.name}, choice {n}: no entry for {missing}"]
    depth := t.post.members.foldl (fun d (_, k) => if k.taken then max d (k.origin.length + 1) else d) depth
  return (bad, depth)

def isSource (lines : List String) : Bool :=
  match judgeRecord .source (linesBytes lines) with
  | .derived tree _ => canonical tree (linesBytes lines)
  | _ => false

def Mix.faults (m : Mix) : List String × Nat :=
  let (bad, depth) := InnerJoinsTesting.faults m.program
  let sites := m.program.code.sites.map fun s => (s.first, s.count, s.form)
  (bad ++ (if isSource m.lines then [] else [s!"{m.program.name}: no canonical source"]) ++
    (if !m.adds || (sites.contains ([2], 1, .loop) && (sites.any fun (p, _, _) => 1 < p.length) && 2 ≤ depth) then []
      else [s!"{m.program.name}: a layer of a sum refused, sites {reprStr sites}"]), depth)

/-- Two outer iterations, with a write of 7 and an inner sum by `add`, both in iteration 0. -/
def nest (write add : List String) : List String := times 2 (indent (indent (when_ (at_ 0) write ++ loop_ "j" (when_ (at_ 0) add))))

def nestFn : List String :=
  ["fn nest(c: u64) -> result: u64 pure {", "  let s = c;"] ++ nest (setTo 7) (plus 1) ++ ["  return s;", "}"]

/-- A write of the binding through a reference, and a nest in each of two calls. -/
def reached : List Mix :=
  let program := fun name (lines : List String) (watch : List Watched) => ({ lines, adds := false, program := { name, source := programOf lines, watch } } : Mix)
  let main := ["fn main() -> result: u64 pure {", "  let s = 1_u64;"]
  [program "a write through a reference" (main ++ ["  let r = &s;"] ++ nest ["set r^ = 7_u64;"] (plus 1) ++ ["  return s;", "}"]) [("s", [0], u64V 9)],
   program "two calls that each nest" (nestFn ++ ["", "fn main() -> result: u64 pure {", "  let x = 0_u64;", "  let y = 0_u64;",
     "  set x = nest(c: 1_u64);", "  set y = nest(c: 2_u64);", "  return x;", "}"]) [("x", [0], u64V 9), ("y", [1], u64V 9)]]

/-- Each program by its parts of `before`, `inside` and `after`. -/
def mixes : List Mix :=
  let chosen := [("nothing", "two loops around a sum in 0", "a write in 1"),
    ("a read in 0", "a loop launched twice that adds in 0", "a read in 1"),
    ("nothing", "a sum by a call in 0", "a write in 1"),
    ("a call that writes in 1", "a sum in 1", "nothing"),
    ("a product in 0", "a sum in 0", "nothing"),
    ("a write in 0", "a write beside an innermost loop, both in 0", "nothing"),
    ("a read in 0", "a mark in 0", "nothing"),
    ("nothing", "a loop that is empty in 0", "nothing"),
    ("nothing", "a sum beside an innermost loop that adds in 0", "nothing"),
    ("a sum in 1", "an innermost loop that one middle iteration reaches", "a loop that adds in 1"),
    ("a sum in 1", "a run of two sums in 0", "nothing")]
  let named := fun (ps : List Part) n => ps.filter (·.name == n)
  chosen.flatMap fun (a, b, c) => (named before a).flatMap fun a => (named inside b).flatMap fun b => (named after c).map fun c => mix a b c

#guard mixes.length == 11

#eval show IO Unit from do
  let bad := (mixes ++ reached).flatMap fun m => m.faults.1
  unless bad.isEmpty do throw <| IO.userError ("\n".intercalate bad)

end InnerJoinsTesting
