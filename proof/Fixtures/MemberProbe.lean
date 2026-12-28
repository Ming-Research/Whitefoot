import Fixtures.DerivedSites
import Fixtures.SiteCertificates
import Whitefoot.PremiseForms
import Whitefoot.RaceByEvents
import Whitefoot.WalkTests

/-! # Derived sites on the machine

Each program is run from its whole source, with the sites the judgments derive
for it (`siteCodeOf`), under the choice that takes no site and the one that
takes every site. Each execution ends as the source without sites does, with
the same store, end and external history, and its bindings held the values
listed before their scope ended. The short programs run on every schedule, the
others on three: the first strand that can step, the last one, and the two in
turn. At each machine the rows a member runs name places of its own frame or
that it was given (`rowsStayLocalAt`, `soloRowsAt`), and no two accesses race.

The controls make members that write one place overlap by a site written by
hand, which the judgment refuses, and end otherwise on some schedule.

A member is given the reference variables it names by their values, read before
the launch. That asks nothing of what they refer to (`moved`): a member that
does not use one runs, whatever became of its referent, and one that does stops
where the source stops. -/

namespace MemberProbe

open Kernel DerivedSites

/-- The bindings of a function whose whole value some statement moves. -/
def movedOut (f : SourceFn) : List String :=
  (fnPositions f).flatMap fun p =>
    ((stmtAt f.body p).toList.flatMap fun s => s.stmt.subtrees).filterMap fun
      | .node "atom" [.leaf _, .node "place" [.node "pbase" [.leaf x]]] => (scopeAt f p).lookup x.text
      | _ => none

/-- A source's rows with the parameters of the derived sites, where every edge
releases each binding it leaves but the reference variables and those moved
out: none of a program here holds a handle. -/
def codeOf (source : Source) : SourceCodeK :=
  { source, params := { DerivedSites.params with
      release := fun pt act gone =>
        let kept := match source.fn? pt.fn with
          | some f => gone.filter (isReference f 8) ++ f.refParams.map entryName ++ movedOut f
          | none => []
        let owned := gone.filter fun x => !kept.contains x
        owned.map fun x => (Place.binding act x, secondCaseWalk) } }

def taking : Env := { overlap := fun _ _ => true }

def u64V (n : Int) : Held := .owned (.int 64 false n)
def cells (vs : List Int) : Held := .owned (Owned.fullArray (vs.map fun n => .int 64 false n))

/-- A binding of `main` that stands at a position, and the last value it held. -/
abbrev Watched := String × SPos × Held

def placesOf (ws : List Watched) : List Place := ws.map fun (n, p, _) => Place.binding ([], 0) (binderName n p)

/-- The last values some places held before their scope ended. -/
def last (ps : List Place) (old : List (Option Held)) (m : Machine SourcePt) : List (Option Held) :=
  (ps.zip old).map fun (p, h) => (m.store.get? p).or h

/-- Where an execution under one schedule ended, with the last values of some
places, and whether each machine on the way passed `node`: `pick` chooses among
the next machines by the steps left. -/
def alongChecking {C : Type} [Code C SourcePt] (c : C) (env : Env) (pick : Nat → Nat → Nat) (node : Machine SourcePt → Bool)
    (ps : List Place) : Nat → List (Machine SourcePt → Bool) → Bool → List (Option Held) → Machine SourcePt →
    Option (Bool × List (Option Held) × Machine SourcePt)
  | 0, _, _, _, _ => none
  | n + 1, pending, ok, vs, m =>
    let pending := pending.filter fun seen => !seen m
    let ok := ok && node m
    let ms := nextMachines c env m
    match ms[pick n ms.length]? with
    | some m' => alongChecking c env pick node ps n pending ok (last ps vs m') m'
    | none => some (ok && pending.isEmpty, vs, m)

def along {C : Type} [Code C SourcePt] (c : C) (env : Env) (pick : Nat → Nat → Nat)
    (node : Machine SourcePt → Bool) (ps : List Place) (n : Nat) :=
  alongChecking c env pick node ps n []

def picks : List (Nat → Nat → Nat) := [fun _ _ => 0, fun _ k => k - 1, fun n k => if n % 2 == 0 then 0 else k - 1]

/-- The rows of a machine's strands and members name places that are theirs. -/
def staysLocal {C : Type} [Code C SourcePt] (c : C) (env : Env) (m : Machine SourcePt) : Bool :=
  rowsStayLocalAt c env m && soloRowsAt c env.solo m

/-- A loop expected once in the execution. Independent initializers can
launch a site of their own, so match the members to this launch. -/
structure LoopCheck where
  fn : String
  pos : SPos
  count : Nat
  cells : ActId → List Cell → Bool
  atExit : ActId → Store → Bool := fun _ _ => true

def LoopCheck.matches (l : LoopCheck) (pt : SourcePt) : Bool :=
  pt.fn == l.fn && pt.pos == l.pos && pt.phase == loopLaunchPhase

def LoopCheck.atLaunch {C : Type} [Code C SourcePt] (l : LoopCheck) (c : C) (m : Machine SourcePt) : Bool :=
  m.strands.all fun st => st.frames.head?.all fun f =>
    !l.matches f.point ||
      match Code.rowAt c f.point f.act with
      | .finish (.overlap ms cs _) => ms.length == l.count && l.cells f.act cs
      | _ => false

/-- A completed launch has reached its own continuation. A taken one
has also waited for those children. An empty loop visits the header and
leaves without passing the launch point. -/
def LoopCheck.checkpoints (l : LoopCheck) (taken : Bool) : List (Machine SourcePt → Bool) :=
  let atPhase := fun (phase : Nat) (test : ActId → Store → Bool) (m : Machine SourcePt) =>
    m.strands.any fun st => st.frames.head?.any fun f =>
      f.point.fn == l.fn && f.point.pos == l.pos && f.point.phase == phase && test f.act m.store
  let exitCheck := atPhase (leavePhase 1) l.atExit
  if l.count == 0 then [atPhase 2 (fun _ _ => true), exitCheck]
  else
    let joined := fun (m : Machine SourcePt) => m.strands.any fun st =>
      (st.frames.head?.any fun f => l.matches f.point) &&
        match st.mode with
        | .joining ids _ next => ids.length == l.count && next.fn == l.fn &&
            next.pos == l.pos && next.phase == leavePhase 1
        | _ => false
    [atPhase loopLaunchPhase (fun _ _ => true), exitCheck] ++ (if taken then [joined] else [])

def LoopCheck.recorded (l : LoopCheck) (taken : Bool) (m : Machine SourcePt) : Bool :=
  match (m.launches.filter fun (_, pt) => l.matches pt) with
  | [((o, site), _)] =>
    let keys := m.members.filterMap fun (_, k) => if k.origin == o && k.site == site then some k else none
    keys.map (·.index) == List.range l.count && keys.all (·.taken == taken)
  | [] => l.count == 0
  | _ => false

structure Program where
  name : String
  source : Source
  watch : List Watched
  /-- Whether every schedule is walked. -/
  every : Bool := false
  /-- The sites, where they are not the derived ones. -/
  sites : Option (List SourceSite) := none
  loopCheck : Option LoopCheck := none
  /-- Sites that must be derived and reached on every schedule checked. -/
  among : List Listed := []
  /-- Whether its iterations declare a reference. The rows release none
  (`codeOf`), so the last one stays in the store of the source run without
  sites, and in no activation of a member's: the stores are then compared by
  their other roots. -/
  refers : Bool := false

def Program.code (p : Program) : SiteCode :=
  match p.sites with
  | some sites => ⟨codeOf p.source, sites⟩
  | none => siteCodeOf (codeOf p.source)

def fuel : Nat := 400

/-- How the source without sites ends. -/
def reference (p : Program) : Option (List (Option Held) × Machine SourcePt) :=
  let ps := placesOf p.watch
  let start := Machine.start (codeOf p.source)
  (along (codeOf p.source) ({} : Env).unordered (fun _ _ => 0) (fun _ => true) ps fuel true
    (last ps (ps.map fun _ => none) start) start).map (·.2)

/-- A launch row depends only on the source point and activation. Reuse
that exact row across checks and schedules, including its saved targets. -/
structure Replay where
  base : SiteCode
  launch : Option (SourcePt × ActId × Row SourcePt)

instance : Code Replay SourcePt where
  entry c := Code.entry c.base
  rowAt c pt act :=
    match c.launch with
    | some (p, a, row) => if pt == p && act == a then row else c.base.rowAt pt act
    | none => c.base.rowAt pt act

def firstLaunch (c : SiteCode) : Nat → Machine SourcePt → Option (SourcePt × ActId)
  | 0, _ => none
  | n + 1, m => do
    let st ← m.strand? []
    let f ← st.frames.head?
    if (c.siteAt f.point).isSome then return (f.point, f.act)
    firstLaunch c n (← stepBy c taking.unordered m [])

def replay (base : SiteCode) (key : Option (SourcePt × ActId)) : Replay :=
  ⟨base, key.map fun (p, a) => (p, a, base.rowAt p a)⟩

theorem replay_row (base : SiteCode) (key : Option (SourcePt × ActId)) (pt : SourcePt) (act : ActId) :
    Code.rowAt (replay base key) pt act = base.rowAt pt act := by
  rcases key with _ | ⟨p, a⟩
  · rfl
  · change (if pt == p && act == a then base.rowAt p a else base.rowAt pt act) = _
    split
    · rename_i eq
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      rw [eq.1, eq.2]
    · rfl

/-- A machine without the roots that hold a reference. -/
def withoutRefs (m : Machine SourcePt) : Machine SourcePt :=
  { m with store := { m.store with roots := m.store.roots.filter (·.2.targets.isNone) } }

/-- Each visit to the site must have members in the requested mode. A launch
of a preceding run of declarations has its own key even in the same strand. -/
def launchedAs (c : SiteCode) (m : Machine SourcePt) (takes : Bool) (x : Listed) : Bool :=
  let visits := m.launches.filter fun (_, pt) =>
    (c.siteAt pt).any fun s => (s.first, s.count, s.form) == x
  !visits.isEmpty && visits.all fun (key, _) =>
    let members := m.members.filter fun (_, k) => (k.origin, k.site) == key
    !members.isEmpty && members.all fun (_, k) => k.taken == takes

/-- What is wrong with a program's executions. -/
def wrong (p : Program) : List String :=
  let base := p.code
  let c := replay base (firstLaunch base fuel (Machine.start base))
  let ps := placesOf p.watch
  let expected := p.watch.map fun (_, _, v) => some v
  match reference p with
  | none => [s!"{p.name}: the source does not end"]
  | some (vs, ref) =>
    let start := Machine.start c
    let first := last ps (ps.map fun _ => none) start
    let alike := fun (vs : List (Option Held)) (m : Machine SourcePt) =>
      let shown : Machine SourcePt → Machine SourcePt := if p.refers then withoutRefs else id
      endsAlike (some (shown ref)) (shown m) && vs == expected && !racesE m.trace.toList
    (if base.sites.isEmpty then [s!"{p.name}: no site"] else []) ++
      (p.among.filter fun x => !base.sites.any fun s => (s.first, s.count, s.form) == x).map (fun x =>
        s!"{p.name}: {reprStr x} is no site") ++
      (if ref.ended.isSome && vs == expected then [] else [s!"{p.name}: the source ends otherwise"]) ++
      ([("in order", ({} : Env), false), ("taken", taking, true)].flatMap fun (what, env, takes) =>
        picks.zipIdx.flatMap fun (pick, i) =>
          let check := fun m => staysLocal c env.unordered m && p.loopCheck.all (·.atLaunch c m)
          let pending := p.loopCheck.toList.flatMap (·.checkpoints takes)
          match alongChecking c env.unordered pick check ps fuel pending true first start with
          | none => [s!"{p.name}, {what}, schedule {i}: out of steps"]
          | some (ok, vs, m) =>
            (if ok then [] else [s!"{p.name}, {what}, schedule {i}: wrong row or launch cells"]) ++
              (if p.loopCheck.all (·.recorded takes m) then []
                else [s!"{p.name}, {what}, schedule {i}: wrong loop members"]) ++
              (p.among.filter fun x => !launchedAs base m takes x).map (fun x =>
                s!"{p.name}, {what}, schedule {i}: missing or wrong launch of {reprStr x}") ++
              (if alike vs m && (!takes || p.loopCheck.any (·.count == 0) || !m.members.isEmpty) &&
                  m.members.all (·.2.taken == takes) then []
                else
                  let diff := fun (s t : Store) => s.roots.filter fun x => t.root? x.1 != some x.2
                  let stopped := m.strands.map fun st => (st.id, st.frames.map (·.point))
                  [s!"{p.name}, {what}, schedule {i}: ends otherwise, values {reprStr vs}, " ++
                    s!"store differences {reprStr (diff m.store ref.store)} vs {reprStr (diff ref.store m.store)}, " ++
                    s!"race {racesE m.trace.toList}, stopped at {reprStr stopped}"])) ++
      if !p.every || walk c taking.unordered (staysLocal c taking.unordered) (last ps) alike 60 first start then []
      else [s!"{p.name}: some schedule ends otherwise"]

/-- The caller gives the certified loop three iterations and a bound of four. -/
def fillMain : List String :=
  ["fn main() -> status: std::process::ExitStatus pure {", array "a" 64,
    "  fill(a: &a, words: 4_u64, count: 3_u64);", "  return exit_status(code: 0_u8);", "}"]

def rows : Source :=
  SiteCertificates.fill SiteCertificates.row ("let o = words * i;" :: SiteCertificates.guarded "o")
    ["alias exit_status = std::process::exit_status;"] fillMain

/-- A program whose `main` calls `f` with a reference `r` to its local, which
the line `local_` declares. `row` is the rest of the header of `f` and `body`
its statements; `others` are the other functions. -/
def given (local_ row : String) (body others : List String) : Source :=
  programOf (["alias exit_status = std::process::exit_status;"] ++ others ++
    [s!"fn f(r: {row} \{"] ++ body ++ ["  return unit;", "}",
      "fn main() -> status: std::process::ExitStatus pure {", local_, "  f(r: &a);",
      "  return exit_status(code: 0_u8);", "}"])

/-- Two statements after `r`'s referent is moved away. The first uses `r` only
where `y` is `n`. -/
def moved (n : Nat) : Program :=
  { name := s!"a reference to a moved value, used where y is {n}",
    source := mainOf [array "a" 3, "  let y = 0_u64;", "  let z = 0_u64;", "  let r = &a;", "  let b = move a;",
      s!"  if y == {n}_u64 \{", "    let v = r^[0_u64];", "  }", "  set z = 3_u64;"],
    watch := [("z", [2], u64V 3), ("b", [4], cells [0, 0, 0])],
    sites := some [{ fn := "main", first := [5], count := 2 }] }

def putLoop : Program :=
  { name := "put at the iteration's index", source := putAt "i",
    watch := [("a", [0], cells [0, 1, 2])], among := [([1], 1, .loop)] }

def putPair : Program :=
  { name := "put from the caller's index beside a write", source := putValue 0,
    watch := [("a", [0], cells [9, 7]), ("dst", [2], u64V 7)], among := [([4], 2, .run)] }

/-- At the launch that starts the calls, read the derived element's offset
in each calling member. The declarations before the pair can launch too. -/
def callOffsets (c : SiteCode) (site : Listed) (indices : List Nat) :
    Nat → Machine SourcePt → Option (List Nat)
  | 0, _ => none
  | n + 1, m => do
    if let some (key, pt) := m.launches.head? then
      if (c.siteAt pt).any (fun s => s.fn == "main" && (s.first, s.count, s.form) == site) then
        let view := c.launchView pt
        let values ← indices.mapM fun i => do
          let (y, _) ← m.members.find? fun (_, k) => (k.origin, k.site) == key && k.taken && k.index == i
          let g ← (← m.strand? y).frames.head?
          let rightFrame : Bool := match site.2.2, g.point.caller with
            | .loop, some (.member _) | .run, some (.call _) => true
            | _, _ => false
          guard rightFrame
          let p ← (view.member i).accesses.findSome? fun a =>
            a.place.filter fun p => p.place.root == .binding (binderName "a" [0])
          let [o] := p.offsets | none
          guard o.isRead
          offsetAt y p.fn m o
        return values
    callOffsets c site indices n (← (nextMachines c taking.unordered m).head?)

def putNumbers (p : Program) (indices : List Nat) : Option (List Nat) := do
  let [site] := p.among | none
  let c := p.code
  callOffsets c site indices fuel (Machine.start c)

#guard putNumbers putLoop [0, 1, 2] == some [0, 1, 2]
#guard putNumbers putPair [0] == some [1]

/-- Use the exact sources whose site lists are checked in `DerivedSites`. -/
def arrayRuns : List Program := [
  { name := "the inner invariant bounds the read of c[j]", source := held (noted "j <= q") "j",
    watch := [("a", [0], cells [2, 2, 2]), ("c", [1], cells [0, 0, 0])], among := [lets, ([2], 1, .loop)] },
  { name := "the read of c[q] runs beside the assignment of j", source := held (noted "j <= q") "q",
    watch := [("a", [0], cells [2, 2, 2]), ("c", [1], cells [0, 0, 0])],
    among := [lets, ([2], 1, .loop), ([2, 0, 1, 0, 0], 2, .run)] },
  { name := "a wrapping sum beside the write", source := afterWrap,
    watch := [("a", [0], cells [1, 0])], among := [([1, 0, 0], 2, .run)] },
  { name := "one iteration writes the first element", source := oneWrite,
    watch := [("a", [0], cells [1, 0, 0])], among := [([1], 1, .loop)] },
  { name := "one iteration fills the array from the first element", source := wholeWrite,
    watch := [("a", [0], cells [0, 0, 0])], among := [([1], 1, .loop)] },
  { name := "a read in a later iteration than the write", source := laterRead,
    watch := [("a", [0], cells [1, 1, 1])], among := [([1, 0, 0], 2, .run)] }]

def programs : List Program := arrayRuns ++ [
  putLoop, putPair,
  { name := "an unsigned sum saturates only at the join",
    source := mainOf ("  let s = 250_u8;" :: times 2 ["    set s = s +sat 3_u8;"]),
    watch := [("s", [0], .owned (.int 8 false 255))] },
  { name := "exclusive or with the old Bool on the right",
    source := mainOf ("  let b = 0_u64 == 0_u64;" :: times 3 ["    let bit = i == 1_u64;", "    set b = bxor(bit, b);"]),
    watch := [("b", [0], .owned (.bool false))] },
  { name := "two declarations", source := mainOf ["  let x = 1_u64;", "  let y = 2_u64;"],
    watch := [("x", [0], u64V 1), ("y", [1], u64V 2)], every := true },
  { name := "two assignments",
    source := mainOf ["  let x = 0_u64;", "  let y = x;", "  set x = 1_u64;", "  set y = 2_u64;"],
    watch := [("x", [0], u64V 1), ("y", [1], u64V 2)], every := true },
  { name := "two elements", source := two 0 1, watch := [("a", [0], cells [1, 2, 0])], every := true },
  { name := "two iterations", source := mainOf (array "a" 2 :: times 2 ["    set a[i] = i;"]),
    watch := [("a", [0], cells [0, 1])], every := true },
  { name := "two conditionals",
    source := mainOf ["  let x = 0_u64;", "  let y = x;", "  if x == 0_u64 {", "    let k = 5_u64;", "    set x = k;",
      "  }", "  if y == 0_u64 {", "    let k = 6_u64;", "    set y = k;", "  }"],
    watch := [("x", [0], u64V 5), ("y", [1], u64V 6)] },
  { name := "an element beside the binder's",
    source := mainOf (array "a" 4 :: times 3 ["    let k = i + 1_u64;", "    set a[k] = i;"]),
    watch := [("a", [0], cells [0, 0, 1, 2])] },
  { name := "a multiple of the binder's",
    source := mainOf (array "a" 6 :: times 3 ["    let k = i * 2_u64;", "    set a[k] = i;"]),
    watch := [("a", [0], cells [0, 0, 1, 0, 2, 0])] },
  { name := "two loops, each a site inside a member",
    source := mainOf ([array "a" 3, array "b" 3] ++ times 3 ["    set a[i] = i;"] ++ times 3 ["    set b[i] = i;"]),
    watch := [("a", [0], cells [0, 1, 2]), ("b", [1], cells [0, 1, 2])] },
  { name := "a run that ends a scope",
    source := mainOf ["  let x = 0_u64;", "  let y = x;", "  if 0_u64 == 0_u64 {", "    let k = 5_u64;",
      "    set x = k;", "    set y = k;", "  }"],
    watch := [("x", [0], u64V 5), ("y", [1], u64V 5)] },
  { name := "a loop over an empty range",
    source := mainOf ([array "a" 3, "  for (i in 2_u64..2_u64) {", "    set a[i] = 1_u64;", "  }",
      "  let x = 1_u64;", "  let y = 2_u64;"]),
    watch := [("a", [0], cells [0, 0, 0]), ("x", [2], u64V 1)] },
  { name := "rows of a width the caller gives", source := rows,
    watch := [("a", [0], cells ((List.range 64).map fun k => if k == 4 then 1 else if k == 8 then 2 else 0))] },
  { name := "a named range fact puts the read past all three writes",
    source := SiteCertificates.limit ["use small(q);"] ["alias exit_status = std::process::exit_status;"] fillMain,
    watch := [("a", [0], cells ((List.range 64).map fun k => if k == 1 then 1 else if k == 2 then 2 else 0))],
    among := [([0], 1, .certified)] },
  { name := "only one iteration calls the function that replaces the whole array",
    source := given (array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)"
      (times 3 ["    if i == 1_u64 {", "      let x = r^[0_u64];", "      let y = x +wrap 4_u64;",
        "      replace(dst: r, v: y);", "    }"])
      ["fn replace(dst: &Array<u64, 3>, v: u64) -> result: unit writes(dst) {",
        "  set dst^ = array_filled::<u64, 3>(value: v);", "  return unit;", "}"],
    watch := [("a", [0], cells [4, 4, 4])], among := [([0], 1, .loop)] },
  { name := "two elements through a reference",
    source := given (array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)"
      ["  set r^[0_u64] = 1_u64;", "  set r^[1_u64] = 2_u64;"] [],
    watch := [("a", [0], cells [1, 2, 0])], every := true },
  { name := "a loop through a reference beside another, each a site inside a member",
    source := given (array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)"
      ([array "b" 3] ++ times 3 ["    set r^[i] = i;"] ++ times 3 ["    set b[i] = i;"]) [],
    watch := [("a", [0], cells [0, 1, 2])] },
  { name := "a loop that copies from one parameter to another",
    source := programOf (["alias exit_status = std::process::exit_status;",
      "fn pour(a: &Array<u64, 3>, b: &Array<u64, 3>) -> result: unit reads(b), writes(a) {"] ++
      times 3 ["    let x = b^[i];", "    set a^[i] = x;"] ++
      ["  return unit;", "}", "fn main() -> status: std::process::ExitStatus pure {", array "a" 3,
        "  let b = array_filled::<u64, 3>(value: 5_u64);", "  pour(a: &a, b: &b);",
        "  return exit_status(code: 0_u8);", "}"]),
    watch := [("a", [0], cells [5, 5, 5])] },
  { name := "a loop over a parameter that is a part of an array",
    source := programOf (["alias exit_status = std::process::exit_status;",
      "fn pour(r: &[u64]) -> result: unit writes(r) contract {", "  requires 3_u64 <= r^.len;", "} {"] ++
      times 3 ["    set r^[i] = i;"] ++ ["  return unit;", "}",
        "fn main() -> status: std::process::ExitStatus pure {", array "a" 6, "  pour(r: &a[2_u64..5_u64]);",
        "  return exit_status(code: 0_u8);", "}"]),
    watch := [("a", [0], cells [0, 0, 0, 1, 2, 0])], among := [([0], 1, .loop)] },
  { name := "the original prefix and rebound suffix of a slice at a nonzero offset",
    source := programOf ["alias exit_status = std::process::exit_status;",
      "fn paint(r: &[u64]) -> result: unit writes(r) contract {", "  requires 4_u64 <= r^.len;", "} {",
      "  let q = &r^[0_u64..2_u64];", "  set r = &r^[2_u64..4_u64];",
      "  set q^[1_u64] = 3_u64;", "  set r^[0_u64] = 4_u64;", "  return unit;", "}",
      "fn main() -> status: std::process::ExitStatus pure {", array "a" 6, "  paint(r: &a[1_u64..5_u64]);",
      "  return exit_status(code: 0_u8);", "}"],
    watch := [("a", [0], cells [0, 0, 3, 4, 0, 0])], among := [([2], 2, .run)] },
  { name := "two calls that read through a reference",
    source := given "  let a = 7_u64;" "&u64) -> result: unit reads(r)"
      ["  let b = 0_u64;", "  let c = 0_u64;", "  put(s: &b, v: r^);", "  put(s: &c, v: r^);"]
      ["fn put(s: &u64, v: u64) -> result: unit writes(s) {", "  set s^ = v;", "  return unit;", "}"],
    watch := [("a", [0], u64V 7)] },
  { name := "iterations that add to one binding", source := summing [] [add], watch := [("s", [0], u64V 16)] },
  { name := "a Bool marked True", source := markFound, watch := [("found", [0], .owned (.bool true))] },
  { name := "and write their own element", source := summing [array "a" 4] [add, "    set a[i] = i;"],
    watch := [("s", [1], u64V 16), ("a", [0], cells [0, 1, 2, 3])] },
  { name := "the old value as the right operand", source := summing [] ["    set s = i +wrap s;"],
    watch := [("s", [0], u64V 16)] },
  { name := "a row written as a call",
    source := summing [] ["    let k = i +wrap 4_u64;", "    set s = imin(s, k);"], watch := [("s", [0], u64V 4)] },
  { name := "one mark", source := summing [] ["    if i == 2_u64 {", "      set s = 7_u64;", "    }"],
    watch := [("s", [0], u64V 7)] },
  { name := "a mark no member makes", source := summing [] ["    if i == 9_u64 {", "      set s = 7_u64;", "    }"],
    watch := [("s", [0], u64V 10)] },
  { name := "two bindings, by two rows",
    source := summing ["  let t = 1_u64;"] [add, "    set t = t *wrap 3_u64;"],
    watch := [("s", [1], u64V 16), ("t", [0], u64V 81)] },
  { name := "adjacent statements that add to one binding",
    source := mainOf ["  let s = 1_u64;", "  set s = s +wrap 2_u64;", "  set s = 3_u64 +wrap s;"],
    watch := [("s", [0], u64V 6)], every := true },
  { name := "iterations of a loop inside an iteration", source := nested, watch := [("s", [0], u64V 16)] },
  { name := "a callee's own binding of the same name",
    source := mainWith twice ("  let s = 10_u64;" :: times 4 ["    let v = twice(k: i);", "    set s = s +wrap v;"]),
    watch := [("s", [0], u64V 22)] },
  { name := "a sum of what a reference parameter leads to", source := totalling, watch := [("t", [1], u64V 21)] },
  { name := "a site beside a binding its member reads",
    source := beside [addOne, "    set y = s;"] ["  set z = 2_u64;"],
    watch := [("s", [1], u64V 2), ("y", [2], u64V 2), ("z", [3], u64V 2)] },
  { name := "beside one its member writes otherwise",
    source := beside [addOne, "    set s = z;"] ["  let k = 2_u64;"], watch := [("s", [1], u64V 5)] },
  { name := "beside one its member reads through an outer reference",
    source := beside [addOne, "    set y = r^;"] ["  if z == 5_u64 {", "    let k = 1_u64;", "  }"],
    watch := [("s", [1], u64V 2), ("y", [2], u64V 2)] },
  { name := "a loop through an outer reference that is no parameter", source := through "r^[i]",
    watch := [("a", [0], cells [0, 1, 2])] },
  { name := "the element a reference was formed for, the offset's binding assigned since",
    source := elementAt ["  set k = 2_u64;", "  set r^ = 1_u64;", "  set a[2_u64] = 2_u64;"],
    watch := [("a", [0], cells [0, 1, 2]), ("k", [1], u64V 2)] },
  { name := "a loop over a part of a run", source := six (partOfRun ++ times 2 ["    set q^[i] = 7_u64;"]),
    watch := [("a", [0], cells [0, 0, 0, 7, 7, 0])] },
  { name := "a loop over two ranges starting at zero", source := nestedAtZero "i",
    watch := [("a", [0], cells [0, 1, 0, 0])], among := [([3], 1, .loop)] },
  { name := "two elements of one run formed twice",
    source := six ["  let k = 1_u64;", "  let r = &a[k..4_u64];", "  let q = &a[k..4_u64];", "  set r^[0_u64] = 1_u64;",
      "  set q^[1_u64] = 2_u64;"],
    watch := [("a", [0], cells [0, 1, 2, 0, 0, 0])] },
  { name := "a declaration by a conditional", source := conditional "y",
    watch := [("y", [1], u64V 1), ("z", [2], u64V 4)], among := [([2], 2, .run)] },
  { name := "a loop through a reference that an assignment has rebound",
    source := mainOf ([array "a" 3, array "b" 3, "  let r = &a;", "  set r = &b;"] ++ times 3 ["    set r^[i] = i;"]),
    watch := [("a", [0], cells [0, 0, 0]), ("b", [1], cells [0, 1, 2])], among := [([4], 1, .loop)] },
  { name := "a loop through a reference that a branch has rebound",
    source := mainOf ([array "a" 3, array "b" 3, "  let c = 0_u64;", "  let r = &a;", "  if c == 0_u64 {", "    set r = &b;",
      "  }"] ++ times 3 ["    set r^[i] = i;"]),
    watch := [("a", [0], cells [0, 0, 0]), ("b", [1], cells [0, 1, 2])], among := [([5], 1, .loop)] },
  { name := "a copy of a reference rebound since beside the element that one leads to",
    source := six ["  let k = 1_u64;", "  let r = &a[k];", "  let q = r;", "  set r = &a[0_u64];", "  set q^ = 1_u64;",
      "  set a[0_u64] = 2_u64;"],
    watch := [("a", [0], cells [2, 1, 0, 0, 0, 0])], among := [([5], 2, .run)] },
  { name := "a loop through a reference that each round rebinds alike",
    source := turning ["  let r = &a[0_u64..3_u64];"] (over "r" "set r^[i] = i;" ++ ["    set r = &a[3_u64..6_u64];"]),
    watch := [("a", [0], cells [0, 1, 2, 0, 1, 2])], among := [([3, 0, 0, 0, 0], 1, .loop)] },
  { name := "a loop through a reference that each round rebinds to another shape",
    source := unlike (over "r" "set r^[i] = i;" ++ ["    set r = &p^[1_u64..5_u64];"]),
    watch := [("a", [0], cells [0, 0, 1, 2, 0, 0])], among := [([4, 0, 0, 0, 0], 1, .loop)] },
  { name := "loops through a copy of a reference, made before the loop and by each iteration",
    source := six (["  let r = &a;", "  let c = r;"] ++ times 2 ["    set c^[i] = 5_u64;"] ++
      times 2 ["    let q = r;", "    let k = i + 2_u64;", "    set q^[k] = 6_u64;"]),
    watch := [("a", [0], cells [5, 5, 6, 6, 0, 0])], among := [([3], 1, .loop), ([4], 1, .loop)],
    refers := true },
  { name := "loops whose iterations each form a run, from outer values and from one they compute alike",
    source := six (["  let lo = 1_u64;", "  let hi = 6_u64;"] ++
      times 2 ["    let q = &a[lo..hi];", "    set q^[i] = 3_u64;"] ++
      times 2 ["    let m = lo + 1_u64;", "    let q = &a[m..hi];", "    set q^[i] = 4_u64;"]),
    watch := [("a", [0], cells [0, 3, 4, 4, 0, 0])], among := [([3], 1, .loop), ([4], 1, .loop)],
    refers := true },
  -- The five statements write an element of a part of the run `r`, one of `r`
  -- before it, one of another run, one through a reference to the whole array
  -- and one by the array's name.
  { name := "a loop over a run, then elements of runs beside others of their array",
    source := mainOf ([array "a" 7, "  let r = &a[0_u64..3_u64];"] ++ times 2 ["    set r^[i] = 5_u64;"] ++
      ["  let p = &r^[1_u64..3_u64];", "  let q = &a[3_u64..5_u64];", "  let w = &a;",
        "  set p^[0_u64] = 1_u64;", "  set r^[0_u64] = 2_u64;", "  set q^[0_u64] = 3_u64;", "  set w^[5_u64] = 6_u64;",
        "  set a[6_u64] = 4_u64;"]),
    watch := [("a", [0], cells [2, 1, 0, 3, 0, 6, 4])], among := [([2], 1, .loop), ([6], 5, .run)] },
  { name := "one element and a whole binding, each written where one iteration goes",
    source := mainOf ([array "a" 2, "  let s = 7_u64;"] ++ times 3 ["    if i == 1_u64 {", "      set a[0_u64] = 5_u64;",
      "    }", "    if i == 2_u64 {", "      set s = i;", "    }"]),
    watch := [("a", [0], cells [5, 0]), ("s", [1], u64V 2)], among := [([2], 1, .loop)] },
  { name := "a whole array written where one iteration goes, beside a read of one element there",
    source := mainOf (array "a" 2 :: times 3 ["    if i == 1_u64 {", "      let x = a[0_u64];", "      let y = x +wrap 4_u64;",
      "      set a = array_filled::<u64, 2>(value: y);", "    }"]),
    watch := [("a", [0], cells [4, 4])], among := [([1], 1, .loop)] },
  { name := "both branches give each iteration its own offset",
    source := mainOf (array "a" 3 :: times 3 ["    let k = 0_u64;", "    if i < 1_u64 {", "      set k = i;",
      "    } else {", "      let m = i + 0_u64;", "      set k = m;", "    }", "    if k < 3_u64 {",
      "      set a[k] = 7_u64;", "    }"]),
    watch := [("a", [0], cells [7, 7, 7])], among := [([1], 1, .loop)] },
  { name := "iterations that each prove the invariant of a loop inside them",
    source := mainOf (array "a" 8 :: times 2 ["    let base = i * 4_u64;", "    let m = 0_u64;", "    for (",
      "      j in 0_u64..3_u64,", "      invariant low: m <= j", "    ) {", "      set m = j;", "    }",
      "    let k = base + m;", "    set a[k] = 9_u64;"]),
    watch := [("a", [0], cells [0, 0, 9, 0, 0, 0, 9, 0])], among := [([1], 1, .loop)] },
  { name := "two statements that write one element, apart by the conditions of their branches",
    source := mainOf ([array "a" 2, "  let x = 5_u64;", "  if x < 4_u64 {", "    set a[0_u64] = 1_u64;", "  }",
      "  if 4_u64 <= x {", "    set a[0_u64] = 2_u64;", "  }"]),
    watch := [("a", [0], cells [2, 0])], among := [([2], 2, .run)] },
  moved 1]

/-- Whether a program stops before its end, in order and with its site taken,
in a member. -/
def stops (p : Program) : Bool :=
  [({} : Env), taking].all fun env => picks.all fun pick =>
    match along p.code env.unordered pick (fun _ => true) [] fuel true [] (Machine.start p.code) with
    | some (_, _, m) => m.ended.isNone && !m.members.isEmpty && (reference p).any (·.2.ended.isNone)
    | none => false

/-- Whether some schedule of a program with a site written by hand ends with
other values than the source: its members write one place. -/
def differs (p : Program) (site : SourceSite) : Bool :=
  let c : SiteCode := ⟨codeOf p.source, [site]⟩
  let ps := placesOf p.watch
  let start := Machine.start c
  let ends := fun (env : Env) => picks.map fun pick =>
    (along c env.unordered pick (fun _ => true) ps fuel true (last ps (ps.map fun _ => none) start) start).map (·.2.1)
  let expected := some (p.watch.map fun (_, _, v) => some v)
  !sitePermitted DerivedSites.params p.source site && (ends {}).all (· == expected) && (ends taking).any (· != expected) &&
    (ends taking).all (·.isSome)

def controls : List (Program × SourceSite) := [
  ({ name := "two assignments of one binding", source := mainOf ["  let x = 0_u64;", "  set x = 1_u64;", "  set x = 2_u64;"],
     watch := [("x", [0], u64V 2)] }, { fn := "main", first := [1], count := 2 }),
  ({ name := "iterations that write one element", source := mainOf (array "a" 2 :: times 2 ["    set a[0_u64] = i;"]),
     watch := [("a", [0], cells [1, 0])] }, { fn := "main", first := [1], form := .loop }),
  ({ name := "iterations that compute one offset",
     source := mainOf (array "a" 2 :: times 2 ["    let k = i - i;", "    set a[k] = i;"]),
     watch := [("a", [0], cells [1, 0])] }, { fn := "main", first := [1], form := .loop }),
  ({ name := "iterations that write one element through an outer reference", source := through "r^[0_u64]",
     watch := [("a", [0], cells [2, 0, 0])] }, { fn := "main", first := [2], form := .loop }),
  ({ name := "two writes of one element through two runs",
     source := six ["  let r = &a[0_u64..2_u64];", "  let q = &a[1_u64..4_u64];", "  set r^[1_u64] = 1_u64;",
       "  set q^[0_u64] = 2_u64;"],
     watch := [("a", [0], cells [0, 2, 0, 0, 0, 0])] }, { fn := "main", first := [3], count := 2 })]

#eval show IO Unit from do
  let problems := programs.flatMap wrong ++
    (if stops (moved 0) then [] else ["a use of a reference to a moved value does not stop"]) ++
    (controls.filter fun (p, s) => !differs p s).map fun (p, _) => s!"{p.name}: no schedule ends otherwise"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-- [PAR-1, PAR-2, WAIT-2] The upper bound is captured before either
iteration marks it. Each iteration has its own run of two identical marks.
When only the outer site is taken the inner statements write an initially
unmarked copy in order. When only the inner site is taken they join into
the original binding. Check that both levels actually ran as requested. -/
def nestedMarks : Program :=
  { name := "a loop that marks its upper bound twice per iteration",
    source := mainOf ["  let s = 2_u64;", "  for (i in 0_u64..s) {",
      "    set s = 7_u64;", "    set s = 7_u64;", "  }"],
    watch := [("s", [0], u64V 7)] }

#eval show IO Unit from do
  let p := nestedMarks
  let c := p.code
  let ps := placesOf p.watch
  let start := Machine.start c
  let some (expected, ref) := reference p | throw <| IO.userError "no reference execution of the marks"
  unless ref.ended.isSome && expected == p.watch.map (fun (_, _, v) => some v) do
    throw <| IO.userError "the source must end with s equal to 7"
  for (outer, inner) in [(true, false), (false, true), (true, true), (false, false)] do
    let env : Env := { overlap := fun origin _ => if origin.isEmpty then outer else inner }
    let some (ok, vs, m) := along c env.unordered (fun _ k => k - 1) (staysLocal c env.unordered)
        ps fuel true (last ps [none] start) start
      | throw <| IO.userError "nested marks ran out of steps"
    let levels := m.members.map fun (_, k) => (k.origin.length, k.taken)
    unless levels.count (0, outer) == 2 && levels.count (1, inner) == 4 && levels.length == 6 &&
        ok && vs == expected && endsAlike (some ref) m && !racesE m.trace.toList do
      throw <| IO.userError s!"marks, outer {outer}, inner {inner}: members {reprStr levels}, ended {m.ended.isSome}"

end MemberProbe
