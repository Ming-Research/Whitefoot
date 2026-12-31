import Fixtures.ReadBodyLaunches

/-!
# Overlap sites whose members use references declared outside them (#2408)

The references of [PAR-1]: an implementation may overlap the statements of a
run or not, and the program means the same. So whether a source is accepted
does not depend on the launches its body is read with, and each launch hands
every member the outer references the run names, in the order it first names
them, as they are at that launch [REF-1, REF-2].

Each program below is a source shape by which a reference comes to a run: from
another reference, over a range, at an element, from a parameter, from an arm of
a match, delivered by a value conditional, joined after a branch, and around
loops. The sites are written by hand, so nothing here rests on their derivation.
-/

namespace Kernel.ReadBodies.Fixtures.Prepared

open Kernel
open Kernel.Modules.Fixtures.Forms (headText)
open OwnFixture (expectEq expectNone)

local instance preparedTyDecEq : DecidableEq Ty := Ty.decEq

def look : String := "fn look(slot: &u64) -> result: unit reads(slot) { let v = slot^; return unit; } "

def tally : String := "fn tally(part: &[u64]) -> result: unit reads(part) { let n = part^.len; return unit; } "

/-- A source with a run of two statements. `names` are the outer references it
names, in order, each with the position that declares it, none for a
parameter, which keeps its own name, and `launches` the
targets each launch finds in them, launch by launch. A target is the name of a
binding of `main` with its position. A run of `calls` alone has its launch
judged as well as its preparation. -/
structure Shape where
  what : String
  text : String
  fn : String := "main"
  first : SPos
  names : List (String × SPos)
  launches : List (List (String × SPos))
  calls : Bool := true

def Shape.site (s : Shape) : SourceSite := { fn := s.fn, first := s.first, count := 2 }

/-- The bindings `x` and `y` that most shapes refer to. -/
def two : String := "let x = 0_u64; let y = 0_u64; "

def shapes : List Shape := [
  { what := "two references, the one declared later named first", text := withMain store
      (two ++ "let r = &x; let q = &y; store(slot: q, value: 3_u64); store(slot: r, value: 5_u64);"),
    first := [4], names := [("q", [3]), ("r", [2])], launches := [[("y", [1]), ("x", [0])]] },
  { what := "one reference named by both members", text := withMain look
      (two ++ "let r = &x; look(slot: r); look(slot: r);"),
    first := [3], names := [("r", [2])], launches := [[("x", [0])]] },
  { what := "a reference only the second member names", text := withMain look
      (two ++ "let r = &x; look(slot: &y); look(slot: r);"),
    first := [3], names := [("r", [2])], launches := [[("x", [0])]] },
  { what := "an alias of a reference", text := withMain look
      (two ++ "let r = &x; let q = r; look(slot: q); look(slot: r);"),
    first := [4], names := [("q", [3]), ("r", [2])], launches := [[("x", [0]), ("x", [0])]] },
  { what := "a range", text := withMain (store ++ " " ++ tally)
      ("let a = array_filled::<u64, 4>(value: 0_u64); let y = 0_u64; let s = &a[1_u64..3_u64]; " ++
        "tally(part: s); store(slot: &y, value: 5_u64);"),
    first := [3], names := [("s", [2])], launches := [[("a", [0])]] },
  { what := "an element", text := withMain (store ++ " " ++ look)
      ("let a = array_filled::<u64, 4>(value: 0_u64); let y = 0_u64; let r = &a[2_u64]; " ++
        "store(slot: r, value: 3_u64); look(slot: &y);"),
    first := [3], names := [("r", [2])], launches := [[("a", [0])]] },
  { what := "a reference one branch rebinds", text := withMain look
      (two ++ "let c = 1_u64; let r = &x; if c == 1_u64 { set r = &y; } look(slot: r); look(slot: &x);"),
    first := [5], names := [("r", [3])], launches := [[("y", [1])]] },
  { what := "a reference a value conditional delivers", text := withMain look
      (two ++ "let c = 1_u64; let r = if c == 0_u64 { give &x; } else { give &y; } look(slot: r); look(slot: &x);"),
    first := [4], names := [("r", [3])], launches := [[("y", [1])]] },
  { what := "a reference parameter the second member uses", text := withMain
      (store ++ " fn f(r: &u64) -> result: unit writes(r) { let k = 0_u64; store(slot: &k, value: 3_u64); " ++
        "store(slot: r, value: 5_u64); return unit; }") "let x = 0_u64; f(r: &x);",
    fn := "f", first := [1], names := [("r", [])], launches := [[("x", [0])]] },
  { what := "a range parameter", text := withMain
      (store ++ " " ++ tally ++ "fn f(s: &[u64]) -> result: unit reads(s) { let k = 0_u64; tally(part: s); " ++
        "store(slot: &k, value: 5_u64); return unit; }")
      "let a = array_filled::<u64, 4>(value: 0_u64); f(s: &a[0_u64..2_u64]);",
    fn := "f", first := [1], names := [("s", [])], launches := [[("a", [0])]] },
  { what := "a payload an arm of a match through a reference binds", text := withMain
      (look ++ "fn f(s: &Result<u64, u64>) -> result: unit reads(s) { match s^ { Ok(value: p) => " ++
        "{ look(slot: p); look(slot: p); } Err(..) => { } } return unit; }")
      "let d = Ok<u64, u64>(value: 1_u64); f(s: &d);",
    fn := "f", first := [0, 0, 0], names := [("p", [0, 0])], launches := [[("d", [0])]] },
  -- The outer loop's body has no way to its own end: only the inner `continue`
  -- and `break` leave the run.
  { what := "references of two loops, the end of the outer body never reached", text := withMain store
      (two ++ "let r = &x; loop @outer { let q = &y; loop { store(slot: r, value: 3_u64); " ++
        "store(slot: q, value: 5_u64); if x == 3_u64 { break @outer; } continue; } }"),
    first := [3, 0, 1, 0, 0], names := [("r", [2]), ("q", [3, 0, 0])], launches := [[("x", [0]), ("y", [1])]] },
  { what := "a reference the loop rebinds after its run", text := withMain look
      (two ++ "let r = &x; let n = 0_u64; loop { look(slot: r); look(slot: &n); set r = &y; " ++
        "if n == 1_u64 { break; } set n = 1_u64; }"),
    first := [4, 0, 0], names := [("r", [2])], launches := [[("x", [0])], [("y", [1])]] },
  { what := "a run at the end of an inner loop's body, whose outer loop repeats", text := withMain look
      (two ++ "let r = &x; let n = 0_u64; loop { let q = &y; loop { if n != 0_u64 { break; } set n = 1_u64; " ++
        "look(slot: q); look(slot: r); } if n == 2_u64 { break; } set n = 2_u64; continue; }"),
    first := [4, 0, 1, 0, 2], names := [("q", [4, 0, 0]), ("r", [2])],
    launches := [[("y", [1]), ("x", [0])]] },
  -- `r` ended with the block of `t`. The run binds it again before it reads it.
  { what := "a reference that has ended", text := withMain look
      (two ++ "let c = 1_u64; let r = &x; if c == 1_u64 { let t = 7_u64; set r = &t; } " ++
        "if c == 1_u64 { set r = &y; look(slot: r); } look(slot: &x);"),
    first := [5], names := [("r", [3])], launches := [[("t", [4, 0, 0])]], calls := false }]

/-- The bodies of a source read without a launch, and with the launches of `sites`. -/
def bodiesOf (text : String) (sites : List SourceSite) :
    Except String (Inputs Ty × ReadBodies Ty × ReadBodies Ty) :=
  match inputsFrom (headText ++ text) with
  | none => .error "no program"
  | some inp =>
    match readBodies inp, readLaunched inp sites with
    | .ok plain, .ok r => .ok (inp, plain, r)
    | .error us, _ => .error s!"unread: {showUnread us}"
    | _, .error us => .error s!"unread with its launches: {showUnread us}"

/-- What chapter 7 says of the bodies: the rules that reject them, and whether
they meet every static premise. -/
def verdict (inp : Inputs Ty) (r : ReadBodies Ty) : List String × Bool :=
  (((checkOwnership inp.tc inRange r.prog).map (·.rule)).eraseDups, staticPremises inp.tc inRange r.prog)

/-- Whether a launch changes the verdict of a source, or the verdict is not the
rules `expected`. -/
def verdictFaults (text : String) (sites : List SourceSite) (expected : List String) : List String :=
  match bodiesOf text sites with
  | .error why => [why]
  | .ok (inp, plain, r) =>
    let (a, b) := (verdict inp plain, verdict inp r)
    (if a == (expected, expected.isEmpty) then [] else [s!"without a launch: {a}"]) ++
      if b == a then [] else [s!"with its launch: {b}, without: {a}"]

#eval expectNone "a launch that changes what chapter 7 says of a source" <| shapes.flatMap fun s =>
  (verdictFaults s.text [s.site] []).map fun why => s!"{s.what}: {why}\n"

/-- A use of the ended reference in the run is what [REF-2] rejects, and the
copy before the launch is no rejection of its own. -/
def endedUse : String := withMain look
  (two ++ "let c = 1_u64; let r = &x; if c == 1_u64 { let t = 7_u64; set r = &t; } look(slot: r); look(slot: &x);")

#eval expectNone "a run that uses a reference that may have ended"
  (verdictFaults endedUse [{ fn := "main", first := [5], count := 2 }] ["REF-2"])

/-- A run within each iteration of a counted loop that is a site too. -/
def nestedRun : String := withMain look
  (two ++ "let r = &x; let q = &y; for (i in 0_u64 .. 2_u64) { look(slot: r); look(slot: q); }")

#eval expectNone "a run in a member that uses references bound outside both"
  (verdictFaults nestedRun [{ fn := "main", first := [4], form := .loop },
    { fn := "main", first := [4, 0, 0], count := 2 }] [])

/-- The rows of a shape's one execution in order, at each point that reads the
outer references of its run and at each launch: whether each realizes its node,
and what the launches hand their members. -/
def rowFaults (s : Shape) : List String :=
  match bodiesOf s.text [s.site] with
  | .error why => [why]
  | .ok (inp, plain, r) => Id.run do
    let c : SiteCode := ⟨{ source := inp.src, params := plain.params inp.tc inp.prm }, [s.site]⟩
    let nodes : NodeMap SourcePt Ty := { node := c.nodeOf r, memberEnd := c.memberEndNode r }
    let names := s.names.map fun (x, p) => if p.isEmpty then x else binderName x p
    let ms := schedule c {} (fun _ _ => 0) 400 (Machine.start c)
    let mut held : List ((ActId × Sym) × Nat) := []
    let mut faults : List String := []
    let mut found : List (List Root) := []
    let mut launched := 0
    for m in ms do
      if m.ended.isSome then continue
      let some st := m.strand? [] | continue
      let f :: rest := st.frames | continue
      if !st.pending.isEmpty || f.point.callAct?.isSome || f.point.inside.isSome then continue
      held := captured inp plain c.base.params m st f ++ held
      unless f.point.fn == s.fn && (c.siteAt f.point).isSome do continue
      let some (fn, j) := nodes f.point | return ["a point of the site with no node"]
      let res := execRow st.reach (Code.rowAt c f.point f.act) m.store []
      let ok := frameRealizes inp.tc (fun x => (held.lookup (f.act, x)).getD 0) r.prog nodes inRange fn j m.store
        (rowStoreBefore c m st f) f rest (m.counts f.origin).started res
      let holds := fun (refs : List (String × Held)) =>
        refs.map (·.1) == names && refs.all fun (x, v) => sameHeld (m.store.root? (.binding f.act x)) (some v)
      match res with
      | .ok _ _ (.goto q) =>
        found := found ++ [q.refs.flatMap fun (_, v) => ((v.targets.getD []).map (·.root)).eraseDups]
        unless holds q.refs do faults := faults ++ ["the references saved for the launch"]
        unless ok do faults := faults ++ ["the preparation does not realize its node"]
      | .ok _ _ (.overlap members _ _) =>
        launched := launched + 1
        unless members.length == 2 && members.all (fun (_, args) => holds (args.filter fun a => names.contains a.1)) do
          faults := faults ++ ["the references a member receives"]
        if s.calls && !ok then faults := faults ++ ["the launch does not realize its node"]
      | _ => faults := faults ++ ["a row of the site that neither prepares nor launches"]
    let main : ActId := ([], 0)
    let expected := s.launches.map fun l => l.map fun (x, p) => Root.binding main (binderName x p)
    unless found == expected do faults := faults ++ [s!"the targets found: {reprStr found}"]
    unless launched == s.launches.length do faults := faults ++ [s!"{launched} launches"]
    unless (ms.getLast?.bind (·.ended)).isSome do faults := faults ++ ["the run does not end"]
    return faults.eraseDups

#eval expectNone "preparations and launches of a run's outer references" <| shapes.flatMap fun s =>
  (rowFaults s).map fun why => s!"{s.what}: {why}\n"

/-- The comparison finds references in another order and another target. -/
def misstated : List Shape := (shapes.head?.toList).flatMap fun s =>
  [{ s with names := s.names.reverse }, { s with launches := s.launches.map List.reverse }]

#guard misstated.length == 2 && misstated.all fun s => !(rowFaults s).isEmpty

end Kernel.ReadBodies.Fixtures.Prepared
