import Fixtures.DerivedSites
import Whitefoot.PremiseForms
import Whitefoot.RaceByEvents
import Whitefoot.WalkTests
import Whitefoot.Interface.Relations
import Fixtures.CertificatePrograms
import Whitefoot.SiteLaunches

/-! # Derived and explicit sites on the machine

Each program is run from its whole source, with derived sites or explicit
sites for reference transfers, under the choice that takes no site and the one that
takes every site. Each execution ends as the source without sites does, with
the same store apart from ended member-local references, the same end and
external history, and its bindings held the values
listed before their scope ended, each reference among them as valid as the
source's (`refValid`). The short programs run on every schedule, the
others on three: the first strand that can step, the last one, and the two in
turn. At each machine the rows a member runs name places of its own frame or
that it was given (`rowsStayLocalAt`, `soloRowsAt`), and no two accesses race.

The controls make members that write one place overlap by a site written by
hand, which the judgment refuses, and end otherwise on some schedule. Others
hand back a reference that such a site may not (`losesValidity`): the values
agree there, and only whether the reference is valid tells the site from the
source, in order as well where the member's last step alone makes the
difference.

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

/-- The places watched of `main`, and where its last statement, which returns,
stands. -/
structure Watching where
  places : List Place
  exit : SPos

/-- The last values some places held before their scope ended, each with
whether it is a reference, and valid. -/
abbrev Seen := List (Option (Held × Bool))

/-- Whether `main` has begun to return, which ends its bindings and so each
reference to one: a reference is as valid as it was before. -/
def Watching.over (w : Watching) (m : Machine SourcePt) : Bool :=
  match (m.strand? []).map (·.frames) with
  | some (f :: _) => f.point.fn == "main" && f.point.pos == w.exit && f.point.phase != 0
  | _ => true

def last (w : Watching) (old : Seen) (m : Machine SourcePt) : Seen :=
  (w.places.zip old).map fun (p, h) =>
    ((m.store.get? p).map fun v =>
      (v, if w.over m then h.any (·.2) else v.targets.isSome && refValid m.trace p.root)).or h

def Watching.none (w : Watching) : Seen := w.places.map fun _ => Option.none

def Seen.values (s : Seen) : List (Option Held) := s.map (·.map (·.1))
def Seen.valid (s : Seen) : List (Option Bool) := s.map (·.map (·.2))

/-- Where an execution under one schedule ended, with the last values of some
places, and whether each machine on the way passed `node`: `pick` chooses among
the next machines by the steps left. -/
def along {C : Type} [Code C SourcePt] (c : C) (env : Env) (pick : Nat → Nat → Nat) (node : Machine SourcePt → Bool)
    (ps : Watching) : Nat → Bool → Seen → Machine SourcePt → Option (Bool × Seen × Machine SourcePt)
  | 0, _, _, _ => none
  | n + 1, ok, vs, m =>
    let ok := ok && node m
    let ms := nextMachines c env m
    match ms[pick n ms.length]? with
    | some m' => along c env pick node ps n ok (last ps vs m') m'
    | none => some (ok, vs, m)

def picks : List (Nat → Nat → Nat) := [fun _ _ => 0, fun _ k => k - 1, fun n k => if n % 2 == 0 then 0 else k - 1]

/-- The rows of a machine's strands and members name places that are theirs. -/
def staysLocal {C : Type} [Code C SourcePt] (c : C) (env : Env) (m : Machine SourcePt) : Bool :=
  rowsStayLocalAt c env m && soloRowsAt c env.solo m

structure Program where
  name : String
  source : Source
  watch : List Watched
  /-- Whether every schedule is walked. -/
  every : Bool := false
  /-- The sites, where they are not the derived ones. -/
  sites : Option (List SourceSite) := none
  observeDelivery : Bool := false
  /-- Sites that must be derived and launched in both modes. -/
  among : List Listed := []
  /-- Whether its iterations declare a reference. The rows release none
  (`codeOf`), so the last one stays in the store of the source run without
  sites, and in no activation of a member's: the stores are then compared by
  their other roots. -/
  refers : Bool := false

def Watching.ofSource (source : Source) (watch : List Watched) : Watching where
  places := watch.map fun (n, q, _) => Place.binding ([], 0) (binderName n q)
  exit := [((source.fn? "main").map (·.body.length)).getD 0 - 1]

def Program.watching (p : Program) : Watching := Watching.ofSource p.source p.watch

def Program.code (p : Program) : SiteCode :=
  match p.sites with
  | some sites => ⟨codeOf p.source, sites⟩
  | none => siteCodeOf (codeOf p.source)

def fuel : Nat := 400

/-- How the source without sites ends. -/
def reference (p : Program) : Option (Seen × Machine SourcePt) :=
  let ps := p.watching
  let start := Machine.start (codeOf p.source)
  (along (codeOf p.source) ({} : Env).unordered (fun _ _ => 0) (fun _ => true) ps fuel true
    (last ps ps.none start) start).map (·.2)

/-- For messages: the values of `watch` as an execution left them, a number as
it is and any other by what it names, each with whether it is valid. -/
def shown (vs : Seen) : String :=
  toString (vs.map fun
    | some (.owned (.int _ _ n), _) => s!"{n}"
    | some (h, ok) => s!"{reprStr h} {ok}"
    | none => "nothing")

/-- For messages: whether a machine has ended, and where its strands stand. -/
def standing (m : Machine SourcePt) : String :=
  s!", ended {m.ended.isSome}, stopped at {reprStr (m.strands.map fun st => (st.id, st.frames.map (·.point)))}"

/-- No edge releases a reference variable (`codeOf`). The source store can
therefore retain a reference declared inside a member's block after that
block ends. In the site execution it goes with the member's activation. -/
def innerRoots (c : SiteCode) : List Root :=
  match c.base.source.fn? "main" with
  | none => []
  | some f => (c.sites.filter (·.fn == "main")).flatMap fun s =>
      s.solo.flatMap fun m => (declaredInside m f).map (Root.binding ([], 0))

def withoutRefs (roots : List Root) (m : Machine SourcePt) : Machine SourcePt :=
  { m with store := { m.store with roots := m.store.roots.filter fun (r, h) =>
      h.targets.isNone || !roots.contains r } }

/-- A machine without the roots that hold a reference. -/
def withoutAllRefs (m : Machine SourcePt) : Machine SourcePt :=
  { m with store := { m.store with roots := m.store.roots.filter (·.2.targets.isNone) } }

/-- Each visit to the site must have members in the requested mode. A launch
of a preceding run of declarations has its own key even in the same strand. -/
def launchedAs (c : SiteCode) (m : Machine SourcePt) (env : Env) (x : Listed) : Bool :=
  let visits := m.launches.filter fun (_, pt) =>
    (c.siteAt pt).any fun s => (s.first, s.count, s.form) == x
  !visits.isEmpty && visits.all fun (key, _) =>
    let members := m.members.filter fun (_, k) => (k.origin, k.site) == key
    !members.isEmpty && (x.2.2 != .run || members.map (·.2.index) == List.range x.2.1) &&
      members.all fun (_, k) => k.taken == env.overlap k.origin k.site

/-- At a delivery, watch the declaring member until its frame goes away.
A sibling can run while the frame is still poised to return. -/
inductive Publication where
  | waiting
  | ready
  | done
  | failed
  deriving BEq

def publication (c : SiteCode) (old : Publication) (m : Machine SourcePt) : Publication := Id.run do
  if old == .failed || old == .done then return old
  let r := binderName "r" [2]
  let outer := m.store.get? (Place.binding ([], 0) r)
  let y := Held.ref (Place.binding ([], 0) (binderName "y" [1]))
  let some (key, _) := m.launches.find? (fun (_, pt) => (c.siteAt pt).any (·.first == [2]))
    | return if outer.isNone then old else .failed
  let some (child, _) := m.members.find? (fun (_, k) => (k.origin, k.site) == key && k.index == 0)
    | return .failed
  let act := (child, 0)
  let some f := (m.strands.flatMap (·.frames)).find? (·.act == act)
    | return if old == .ready && outer == some y then .done else .failed
  if outer.isSome then return .failed
  if f.point.phase == memberReturnPhase then
    return if m.store.get? (Place.binding act r) == some y then .ready else .failed
  return if old == .ready then .failed else .waiting

/-- Check the full site list, including sites in an untaken branch.
Each specified skipped site must be present in the code and never launch. -/
def wrongWithSkipped (p : Program) (skipped : List Listed) : List String :=
  let c := p.code
  let ps := p.watching
  let expected := p.watch.map fun (_, _, v) => some v
  match reference p with
  | none => [s!"{p.name}: the source does not end"]
  | some (vs, ref) =>
    let start := Machine.start c
    let first := last ps ps.none start
    let clean : Machine SourcePt → Machine SourcePt := if p.refers then withoutAllRefs else id
    let expectedEnd := clean (withoutRefs (innerRoots c) ref)
    let alike := fun (seen : Seen) (m : Machine SourcePt) =>
      endsAlike (some expectedEnd) (clean m) && seen == vs && !racesE m.trace.toList
    (if c.sites.isEmpty then [s!"{p.name}: no site"] else []) ++
      ((p.among ++ skipped).filter fun x => !c.sites.any fun s => (s.first, s.count, s.form) == x).map (fun x =>
        s!"{p.name}: {reprStr x} is no site") ++
      (if ref.ended.isSome && vs.values == expected then []
        else [s!"{p.name}: the source ends otherwise, with {shown vs}{standing ref}"]) ++
      (let explicit := (p.sites.getD []).map fun s => (s.first, s.count, s.form)
       let required := p.among ++ explicit.filter fun x => !skipped.contains x
       let modes := if (p.sites.getD []).length > 1 then
           [(false, false), (true, true), (true, false), (false, true)]
         else [(false, false), (true, true)]
       modes.flatMap fun (outer, inner) =>
        let env : Env := { overlap := fun origin _ => if origin.isEmpty then outer else inner }
        let what := s!"{p.name}, outer {outer}, inner {inner}"
        let ends := fun seen (m : Machine SourcePt) =>
          let skippedAbsent := m.launches.all fun (_, pt) =>
            !(c.siteAt pt).any fun s => skipped.contains (s.first, s.count, s.form)
          m.ended.isSome && alike seen m && skippedAbsent && required.all (launchedAs c m env) &&
            (!outer || !m.members.isEmpty) && m.members.all fun (_, k) => k.taken == env.overlap k.origin k.site
        let localRows := staysLocal c env.unordered
        let check := fun (acc : Seen × Publication) m =>
          (last ps acc.1 m, if p.observeDelivery then publication c acc.2 m else acc.2)
        let finish := fun (acc : Seen × Publication) m =>
          (!p.observeDelivery || acc.2 == .done) && ends acc.1 m
        (if !p.every || walk c env.unordered localRows check finish 100 (first, .waiting) start then []
          else [s!"{what}: a schedule fails the transfer or result check"]) ++
        picks.zipIdx.flatMap fun (pick, i) =>
          match along c env.unordered pick localRows ps fuel true first start with
          | none => [s!"{what}, schedule {i}: out of steps"]
          | some (ok, seen, m) =>
            if ok && ends seen m then []
            else [s!"{what}, schedule {i}: wrong rows, launches or result, with {shown seen}{standing m}"])

/-- By default every explicitly supplied site must launch. -/
def wrong (p : Program) : List String := wrongWithSkipped p []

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

/-- A reference to a binding of `main`. -/
def refTo (x : String) (p : SPos) : Held := .ref (Place.binding ([], 0) (binderName x p))

/-- `x` is 1 and `y` is 2. -/
def oneTwo : List String := ["  let x = 1_u64;", "  let y = 2_u64;"]

def pairAt (i : Nat) : Option (List SourceSite) := some [{ fn := "main", first := [i], count := 2 }]

def delivered : Program :=
  { name := "a branch delivers a local alias",
    source := mainOf (oneTwo ++ ["  let r = if x == 1_u64 {", "    let t = &y;", "    give t;",
      "  } else {", "    give &x;", "  }", "  let k = 4_u64;", "  let v = r^;"]),
    watch := [("r", [2], refTo "y" [1]), ("v", [4], u64V 2)],
    sites := pairAt 2, every := true, observeDelivery := true }

def classified (src : Source) : Bool :=
  (src.fn? "main").any fun f => isReference f 8 (binderName "r" [2])

#guard classified delivered.source
#guard (delivered.source.fn? "main").any fun f =>
  let r := binderName "r" [2]
  boundRefs f [2] [r, binderName "t" [2, 0, 0]] == [r] && usedRefs f [[4]] == [r]

#guard ((mainOf (oneTwo ++ ["  let r = &x;", "  set r = &y;", "  set r^ = 3_u64;"])).fn? "main").any fun f =>
  let r := binderName "r" [2]
  boundRefs f [3] [r] == [r] && boundRefs f [4] [r] == [] && (sourceBindingAt f [4]).isNone

#guard classified (mainOf (oneTwo ++ ["  let r = if x == 1_u64 {",
  "    let n = if x == 1_u64 {", "      give 3_u64;", "    } else {", "      give 4_u64;", "    }",
  "    give &y;", "  } else {", "    give &x;", "  }"]))
#guard classified (mainOf ["  let x = 1_u64;", "  let t = 2_u64;", "  let r = if x == 1_u64 {",
  "    let t = &x;", "    give t;", "  } else {", "    give &x;", "  }"])

/-- `r` leads to `x`, and to `y` where `x` is `n`. -/
def branched (n : Nat) (v : Int) (to : Held) : Program :=
  { name := s!"a reference rebound where x is {n}",
    source := mainOf (oneTwo ++ ["  let r = &x;", s!"  if x == {n}_u64 \{", "    set r = &y;", "  }", "  let z = 3_u64;",
      "  let v = r^;"]),
    watch := [("r", [2], to), ("z", [4], u64V 3), ("v", [5], u64V v)],
    sites := pairAt 3, every := true }

/-- Two references exchanged in a branch, which is a member with the two
assignments as members of a site inside it. `every` walks each schedule, with no
other site. -/
def exchanged : Program :=
  { name := "two references rebound by members inside a member",
    source := mainOf (oneTwo ++ ["  let r = &x;", "  let q = &y;", "  if x == 1_u64 {", "    set r = &y;",
      "    set q = &x;", "  }", "  let z = 3_u64;", "  let v = r^;", "  let w = q^;"]),
    watch := [("r", [2], refTo "y" [1]), ("q", [3], refTo "x" [0]), ("v", [6], u64V 2), ("w", [7], u64V 1)], every := true,
    sites :=
      some [{ fn := "main", first := [4], count := 2 }, { fn := "main", first := [4, 0, 0], count := 2 }] }

/-- A reference to element `i` of the array `a`, declared at `p`: field 3 of an
array's value holds its elements. -/
def refToElement (p : SPos) (i : Nat) : Held := .ref { Place.binding ([], 0) (binderName "a" p) with path := [3, i] }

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

/-! Sources shared with the in-order state checks. -/

def limitRows : Source :=
  SiteCertificates.limit ["use small(q);"] ["alias exit_status = std::process::exit_status;"] fillMain

def replaceArray : Source :=
  given (array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)"
    (times 3 ["    if i == 1_u64 {", "      let x = r^[0_u64];", "      let y = x +wrap 4_u64;",
      "      replace(dst: r, v: y);", "    }"])
    ["fn replace(dst: &Array<u64, 3>, v: u64) -> result: unit writes(dst) {",
      "  set dst^ = array_filled::<u64, 3>(value: v);", "  return unit;", "}"]

def guardedWrites : Source :=
  mainOf ([array "a" 2, "  let s = 7_u64;"] ++ times 3 ["    if i == 1_u64 {", "      set a[0_u64] = 5_u64;",
    "    }", "    if i == 2_u64 {", "      set s = i;", "    }"])

def guardedFill : Source :=
  mainOf (array "a" 2 :: times 3 ["    if i == 1_u64 {", "      let x = a[0_u64];", "      let y = x +wrap 4_u64;",
    "      set a = array_filled::<u64, 2>(value: y);", "    }"])

def branchIndex : Source :=
  mainOf (array "a" 3 :: times 3 ["    let k = 0_u64;", "    if i < 1_u64 {", "      set k = i;",
    "    } else {", "      let m = i + 0_u64;", "      set k = m;", "    }", "    if k < 3_u64 {",
    "      set a[k] = 7_u64;", "    }"])

def innerBound : Source :=
  mainOf (array "a" 8 :: times 2 ["    let base = i * 4_u64;", "    let m = 0_u64;", "    for (",
    "      j in 0_u64..3_u64,", "      invariant low: m <= j", "    ) {", "      set m = j;", "    }",
    "    let k = base + m;", "    set a[k] = 9_u64;"])

def guardedPair : Source :=
  mainOf ([array "a" 2, "  let x = 5_u64;", "  if x < 4_u64 {", "    set a[0_u64] = 1_u64;", "  }",
    "  if 4_u64 <= x {", "    set a[0_u64] = 2_u64;", "  }"])

private def firstDeclaration : Program :=
  { name := "a reference declared beside a write of what another names",
    source := mainOf (oneTwo ++ ["  let r = &x;", "  set y = 5_u64;", "  let v = r^;"]),
    watch := [("r", [2], refTo "x" [0]), ("y", [1], u64V 5), ("v", [4], u64V 1)], sites := pairAt 2, every := true }

/-- The first binding must come from the declaration. The private
argument for the root of the operand is not that binding. -/
private def declaredAndReturned (act : ActId) (x : String) (events : List EvKind) : Bool := Id.run do
  let root := Root.binding act x
  let outer := Root.binding ([], 0) x
  let relevant := events.filter fun
    | .refBind r _ _ => r == root || r == outer
    | .access a => a.place.root == root || (a.place.root == outer && a.kind == .write)
    | _ => false
  let [.access put, .refBind localRoot [target] support, .access read, .access write,
      .refBind returned [dest] saved] := relevant | return false
  return put.kind == .write && put.place == Place.binding act x && localRoot == root &&
    target == Place.binding ([], 0) (binderName "x" [0]) && support == (Held.ref target).support &&
    read.kind == .read && read.place == put.place && write.kind == .write &&
    write.place == Place.binding ([], 0) x && returned == outer && dest == target && saved == support

private def checkFirstDeclaration : Except String Unit := do
  let p := firstDeclaration
  let c := p.code
  let x := binderName "r" [2]
  let val := refTo "x" [0]
  let mut m := Machine.start c
  let mut seen := p.watching.none
  let mut entry : Option ActId := none
  let mut returned := false
  for _ in [:fuel] do
    let some next := (nextMachines c {} m).head? | break
    if let some st := m.strand? [] then
      if let f :: _ := st.frames then
        if let some w := f.point.inside then
          if w.region == [2] && st.pending.isEmpty then
            let key := Root.binding f.act x
            if entry.isNone then
              unless !w.given.contains x && w.bound.contains x && (m.store.root? key).isNone &&
                  (lastBind m.trace key).isNone do throw "r already bound at entry"
              entry := some f.act
            if f.point.phase == memberReturnPhase then
              unless entry == some f.act && m.store.root? key == some val && refValid m.trace key &&
                  next.store.root? (.binding ([], 0) x) == some val do throw "wrong handback value"
              let events := next.trace.toList.map (·.kind)
              let noBinding := events.filter fun
                | .refBind r _ _ => r != key
                | _ => true
              let noRead := events.filter fun
                | .access a => !(a.kind == .read && a.place.root == key)
                | _ => true
              unless declaredAndReturned f.act x events && !declaredAndReturned f.act x noBinding &&
                  !declaredAndReturned f.act x noRead && !declaredAndReturned f.act ("%arg." ++ x) events do
                throw "wrong declaration or return trace"
              returned := true
    seen := last p.watching seen next
    m := next
  unless returned && m.ended.isSome && seen.values == p.watch.map (fun item => some item.2.2) do
    throw "missing declaration, return or continuation"

#eval show IO Unit from do
  if let .error why := checkFirstDeclaration then throw (IO.userError why)

def programs : List Program := arrayRuns ++ [
  -- The final target is unchanged. Only the write between the inner join
  -- and the outer return shows which copy received the inner binding [REF-1].
  { name := "the enclosing member writes through the inner result before rebinding again",
    source := mainOf ["  let x = 1_u64;", "  let y = 2_u64;", "  let r = &x;", "  if x == 1_u64 {",
      "    set r = &y;", "    let k = 4_u64;", "    set r^ = 7_u64;", "    set r = &x;", "  }",
      "  let z = 3_u64;", "  let v = r^;"],
    watch := [("x", [0], u64V 1), ("y", [1], u64V 7), ("r", [2], .ref (Place.binding ([], 0) (binderName "x" [0]))),
      ("v", [5], u64V 1)], every := true,
    sites := some [{ fn := "main", first := [3], count := 2 }, { fn := "main", first := [3, 0, 0], count := 2 }] },
  delivered,
  { name := "two members copy one reference across an independent declaration",
    source := mainOf (words ++ ["  let r = &x;", "  let q = r;", "  let z = 2_u64;", "  let t = r;"]),
    watch := [("q", [3], .ref (Place.binding ([], 0) (binderName "x" [0]))),
      ("t", [5], .ref (Place.binding ([], 0) (binderName "x" [0])))], sites := some [{ fn := "main", first := [3], count := 3 }] },
  -- Replacement ends r. Forming the same path again restores validity [REF-2],
  -- and the concurrent content write must be visible through it [PAR-1].
  { name := "a reference formed again at the same path after replacement",
    source := mainOf [array "a" 3, "  let r = &a[0_u64];", "  set a = array_filled::<u64, 3>(value: 1_u64);",
      "  set r = &a[0_u64];", "  set a[0_u64] = 7_u64;", "  let v = r^;"],
    watch := [("r", [1], .ref { Place.binding ([], 0) (binderName "a" [0]) with path := [3, 0] }),
      ("v", [5], u64V 7)], sites := pairAt 3, every := true },
  firstDeclaration,
  { name := "a reference rebound",
    source := mainOf (oneTwo ++ ["  let r = &x;", "  set r = &y;", "  let z = 3_u64;", "  let v = r^;"]),
    watch := [("r", [2], refTo "y" [1]), ("v", [5], u64V 2)], sites := pairAt 3, every := true },
  branched 1 2 (refTo "y" [1]),
  branched 0 1 (refTo "x" [0]),
  { name := "a reference to an element beside a write of the element",
    source := mainOf [array "a" 3, "  let r = &a[0_u64];", "  set a[0_u64] = 1_u64;", "  let v = r^;"],
    watch := [("a", [0], cells [1, 0, 0]), ("r", [1], refToElement [0] 0),
      ("v", [3], u64V 1)], sites := pairAt 1, every := true },
  { name := "a reference rebound by a branch's own reference",
    source := mainOf (["  let x = 0_u64;", array "a" 3, "  let r = &x;", "  if x == 0_u64 {", "    let t = &a[1_u64];",
      "    set r = t;", "  }", "  let z = 3_u64;"]),
    watch := [("r", [2], refToElement [1] 1), ("z", [4], u64V 3)],
    sites := pairAt 3, every := true },
  exchanged,
  { name := "the second member rebinds a reference",
    source := mainOf (oneTwo ++ ["  let r = &x;", "  let k = 4_u64;", "  set r = &y;", "  let v = r^;"]),
    watch := [("r", [2], refTo "y" [1]), ("v", [5], u64V 2)], sites := pairAt 3, every := true },
  { name := "a reference to a part of what an outer reference leads to",
    source := mainOf [array "a" 3, "  let x = 4_u64;", "  let r = &a;", "  let q = &x;", "  set q = &r^[1_u64];",
      "  let z = 3_u64;", "  let v = q^;"],
    watch := [("q", [3], refToElement [0] 1), ("z", [5], u64V 3), ("v", [6], u64V 0)], every := true,
    sites := some [{ fn := "main", first := [4], count := 2 }] },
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
    source := limitRows,
    watch := [("a", [0], cells ((List.range 64).map fun k => if k == 1 then 1 else if k == 2 then 2 else 0))],
    among := [([0], 1, .certified)] },
  { name := "only one iteration calls the function that replaces the whole array",
    source := replaceArray,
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
    source := copyParameters,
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
    source := guardedWrites,
    watch := [("a", [0], cells [5, 0]), ("s", [1], u64V 2)], among := [([2], 1, .loop)] },
  { name := "a whole array written where one iteration goes, beside a read of one element there",
    source := guardedFill,
    watch := [("a", [0], cells [4, 4])], among := [([1], 1, .loop)] },
  { name := "both branches give each iteration its own offset",
    source := branchIndex,
    watch := [("a", [0], cells [7, 7, 7])], among := [([1], 1, .loop)] },
  { name := "iterations that each prove the invariant of a loop inside them",
    source := innerBound,
    watch := [("a", [0], cells [0, 0, 9, 0, 0, 0, 9, 0])], among := [([1], 1, .loop)] },
  { name := "two statements that write one element, apart by the conditions of their branches",
    source := guardedPair,
    watch := [("a", [0], cells [2, 0])], among := [([2], 2, .run)] },
  moved 1]

/-- Whether a program stops before its end, in order and with its site taken,
in a member. -/
def stops (p : Program) : Bool :=
  [({} : Env), taking].all fun env => picks.all fun pick =>
    match along p.code env.unordered pick (fun _ => true) ⟨[], []⟩ fuel true [] (Machine.start p.code) with
    | some (_, _, m) => m.ended.isNone && !m.members.isEmpty && (reference p).any (·.2.ended.isNone)
    | none => false

/-- Whether some schedule of a program with a site written by hand ends with
other values than the source: its members write one place. -/
def differs (p : Program) (site : SourceSite) : Bool :=
  let c : SiteCode := ⟨codeOf p.source, [site]⟩
  let ps := p.watching
  let start := Machine.start c
  let ends (env : Env) : Option (List (List Held)) := picks.mapM fun pick => do
    let (_, seen, m) ← along c env.unordered pick (fun _ => true) ps fuel true (last ps ps.none start) start
    guard m.ended.isSome
    seen.values.mapM id
  let expected := p.watch.map fun (_, _, v) => v
  !sitePermitted DerivedSites.params p.source site && (ends {}).any (·.all (· == expected)) &&
    (ends taking).any (·.any (· != expected))

/-- Whether a site written by hand, which the judgment refuses, leaves some
reference valid where the source's is not, or the other way round: under each
schedule tried, in order too, or, where the overlap makes the difference, only
overlapped, with the source's values and no race. -/
def losesValidity (p : Program) (site : SourceSite) (overlapped : Bool) : Bool :=
  let c : SiteCode := ⟨codeOf p.source, [site]⟩
  let ps := p.watching
  let start := Machine.start c
  let ends := fun (env : Env) => picks.filterMap fun pick =>
    (along c env.unordered pick (fun _ => true) ps fuel true (last ps ps.none start) start).map (·.2)
  match reference p with
  | none => false
  | some (vs, ref) =>
    let same := fun (s : Seen × Machine SourcePt) => s.1.valid == vs.valid
    !sitePermitted DerivedSites.params p.source site && ref.ended.isSome && vs.values == p.watch.map (fun x => some x.2.2) &&
      [({} : Env), taking].all (fun env => (ends env).length == picks.length && (ends env).all (·.2.ended.isSome)) &&
      if overlapped then
        (ends {}).all same && (ends taking).any (!same ·) &&
          (ends taking).all fun s => s.1.values == vs.values && !racesE s.2.trace.toList
      else (ends {} ++ ends taking).all (!same ·)

/-- A branch on `x`, which is 0, beside a declaration, after a reference `r` is
declared. -/
def branchBeside (name : String) (first : List String) (n : Nat) (body : List String) (watch : List Watched) :
    Program × SourceSite :=
  ({ name, source := mainOf (["  let x = 0_u64;", array "a" 3] ++ first ++ [s!"  if x == {n}_u64 \{"] ++ body ++
      ["  }", "  let z = 1_u64;"]), watch }, { fn := "main", first := [first.length + 2], count := 2 })

def localTarget : Program × SourceSite :=
  branchBeside "a branch that rebinds a reference to its own binding" ["  let r = &x;"] 0
    ["    let t = 1_u64;", "    set r = &t;"] [("r", [2], refTo "t" [3, 0, 0])]

/-- Force the refused site on every schedule. The source leaves an invalid
reference to `t`, while the starter keeps its old reference to `x` throughout.
Compare that binding separately and require the rest of the result to agree. -/
def localStaysInside : Bool :=
  let (p, site) := localTarget
  let c : SiteCode := ⟨codeOf p.source, [site]⟩
  let r := Place.binding ([], 0) (binderName "r" [2])
  let old := refTo "x" [0]
  let ps := p.watching
  let start := Machine.start c
  match reference p with
  | none => false
  | some (vs, ref) =>
    ref.ended.isSome && vs.valid == [some false] &&
      [({} : Env), taking].all fun env =>
        walk c env.unordered
          (fun m => staysLocal c env.unordered m && (m.store.get? r).all (· == old))
          (last ps) (fun seen m => seen == [some (old, true)] && !racesE m.trace.toList &&
            endsAlike (some (withoutRefs [r.root] ref)) (withoutRefs [r.root] m))
          100 (last ps ps.none start) start

#guard localStaysInside

def replaceArrayStmt : String := "  set a = array_filled::<u64, 3>(value: 1_u64);"

/-- The hand-backs that lose whether a reference is valid, each with whether
only the overlap does. -/
def invalid : List ((Program × SourceSite) × Bool) := [
  (branchBeside "a branch that rebinds a reference and then ends it" ["  let r = &x;"] 0
    ["    set r = &a[0_u64];", "  " ++ replaceArrayStmt]
    [("r", [2], refToElement [1] 0)], false),
  (localTarget, false),
  (branchBeside "a branch not taken, over a reference that ended" ["  let r = &a[0_u64];", replaceArrayStmt] 1
    ["    set r = &x;"] [("r", [2], refToElement [1] 0)], false),
  (({ name := "a reference to an element beside a write of the whole array",
      source := mainOf [array "a" 3, replaceArrayStmt, "  let r = &a[0_u64];"],
      watch := [("a", [0], cells [1, 1, 1]),
        ("r", [2], refToElement [0] 0)] },
    { fn := "main", first := [1], count := 2 }), true)]

def controls : List (Program × SourceSite) := [
  ({ name := "two assignments of one reference",
     source := mainOf (oneTwo ++ ["  let r = &x;", "  set r = &x;", "  set r = &y;", "  let v = r^;"]),
     watch := [("v", [5], u64V 2)] }, { fn := "main", first := [3], count := 2 }),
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
    ((controls.filter fun (p, s) => !differs p s).map fun (p, _) => s!"{p.name}: no schedule ends otherwise") ++
    (invalid.filter fun ((p, s), overlapped) => !losesValidity p s overlapped).map
      fun ((p, _), _) => s!"{p.name}: the site is permitted, or its references are as valid as the source's"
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
  let ps := p.watching
  let start := Machine.start c
  let some (expected, ref) := reference p | throw <| IO.userError "no reference execution of the marks"
  unless ref.ended.isSome && expected.values == p.watch.map (fun (_, _, v) => some v) do
    throw <| IO.userError "the source must end with s equal to 7"
  for (outer, inner) in [(true, false), (false, true), (true, true), (false, false)] do
    let env : Env := { overlap := fun origin _ => if origin.isEmpty then outer else inner }
    let some (ok, vs, m) := along c env.unordered (fun _ k => k - 1) (staysLocal c env.unordered)
        ps fuel true (last ps ps.none start) start
      | throw <| IO.userError "nested marks ran out of steps"
    let levels := m.members.map fun (_, k) => (k.origin.length, k.taken)
    unless levels.count (0, outer) == 2 && levels.count (1, inner) == 4 && levels.length == 6 &&
        ok && vs == expected && endsAlike (some ref) m && !racesE m.trace.toList do
      throw <| IO.userError s!"marks, outer {outer}, inner {inner}: members {reprStr levels}, ended {m.ended.isSome}"

end MemberProbe
