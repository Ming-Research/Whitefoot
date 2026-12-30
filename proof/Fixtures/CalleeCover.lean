import Fixtures.AccumulatedForms
import Whitefoot.CalleeCover

/-! # The statement each access of a called function belongs to, along executions

Programs whose members call functions run in order, with every site taken, and
with each member alone from its launch. At every step, for every activation a
member's call began that stands, the called functions of a called one among them,
each access is of storage of that activation or covered by one told of the
statement it executes (`calleeCoversTest`, which proves `CalleeCovers`), and what
evaluates the operand of an accumulating statement touches no cell
(`calleeOperandCoversTest`).

The control reads the places at another moment. A function that computes the
subscript of the element it writes is not covered where places are read at the
member's launch, when its activation has no storage. -/

namespace CalleeCover

open Kernel DerivedSites MemberProbe

/-! ## Along an execution -/

/-- An activation a member called: the member, the frame and the strand that runs
under it. -/
abbrev Called := StrandId × Frame SourcePt × StrandId

/-- The old test also counted waiting call members as bodies. -/
def oldFrames (m : Machine SourcePt) (y s : StrandId) :=
  (m.memberLine y s).filter fun f => f.act != (y, 0) && f.point.inside.isNone

def called (m : Machine SourcePt) (old := false) : List Called :=
  (m.members.filter fun (y, _) => (m.baseFrame? y).isSome).flatMap fun (y, _) =>
    m.strands.flatMap fun st =>
      (if old then oldFrames m y st.id else m.calledFrames y st.id).map fun f => (y, f, st.id)

/-- The statement begun that each strand executes, for each activation a member
called. -/
abbrev Table := List ((StrandId × ActId) × List (StrandId × Begun))

def Table.now (t : Table) (y : StrandId) (a : ActId) : StrandId → Option Begun := fun s =>
  ((t.lookup (y, a)).getD []).lookup s

def Table.next (t : Table) (y : StrandId) (a : ActId) (m : Machine SourcePt) (s : StrandId) : Option Begun :=
  (m.beginning? y a s).or (t.now y a s)

def Table.after (t : Table) (whenOld : Bool) (m m' : Machine SourcePt) (s : StrandId) : Table :=
  ((called m' whenOld).map fun (y, f, _) => (y, f.act)).eraseDups.map fun (y, a) =>
    let now := stillExecuting (t.now y a) (t.next y a m s) m s
    ((y, a), m'.strands.filterMap fun st => (now st.id).map (st.id, ·))

/-- Read before the row or at launch. Use the former frame selection only as a negative control. -/
inductive When where
  | row
  | launch
  | oldFrames
  deriving BEq

/-- What an execution showed: the accesses not covered, and how many steps under a
called activation touched storage that is not the activation's own. -/
structure Found where
  wrong : List String := []
  uncovered : Nat := 0
  outside : Nat := 0
  indices : List (Option Nat × Option Nat) := []
  localWrite : Bool := false
  bothFrames : Bool := false
  otherRead : Bool := false
  slices : List (SPos × Bool × Bool) := []

instance : Append Found where
  append a b := ⟨a.wrong ++ b.wrong, a.uncovered + b.uncovered, a.outside + b.outside, a.indices ++ b.indices,
    a.localWrite || b.localWrite, a.bothFrames || b.bothFrames, a.otherRead || b.otherRead, a.slices ++ b.slices⟩

/-- The machine each member was launched into. -/
abbrev Launches := List (StrandId × Machine SourcePt)

def Launches.after (l : Launches) (m m' : Machine SourcePt) : Launches :=
  l ++ (m'.members.drop m.members.length).map fun (y, _) => (y, m')

/-- In `changed`, observe the waiting caller's index at the write through
`both`'s first parameter. Coverage alone allows an unresolved call path. -/
def indicesAtWrite (m : Machine SourcePt) (y s : StrandId) (f : Frame SourcePt) (now : Option Begun)
    (accs : List Access) : List (Option Nat × Option Nat) :=
  match now, (m.memberLine y s).find? (fun g => g.point.fn == "both" && g.point.inside.isNone) with
  | some b, some callee =>
    if b.point.fn != "outer" then [] else
    match m.store.get? (.binding callee.act (entryName "p")) with
    | some (.ref target _) =>
      if accs.any (fun a => a.writes && a.place == target) then
        let k := binderName "k" [0]
        let current := match m.store.get? (.binding f.act k) with
          | some (.owned (.int 64 false n)) => some n.toNat
          | _ => none
        [(b.offset y f.act (.value k [1]), current)]
      else []
    | _ => []
  | _, _ => []

/-- In `externalOperand`, evaluate the selected operand alone. Losing the
reading of its target must lose the read of `d`. -/
def readsOther (c : SiteCode) (m : Machine SourcePt) (y s : StrandId) (f : Frame SourcePt) : Bool := Id.run do
  unless f.point.fn == "plus" do return false
  let some b := m.beginning? y f.act s | return false
  let some g := c.base.source.fn? b.point.fn | return false
  let x := MemberCtx.body c.base.params c.base.source g "p"
  let p := b.point.pos
  let some t := x.stmt? p | return false
  let some pi := posInfo g p | return false
  let some st := m.strand? s | return false
  let h :: _ := st.frames | return false
  let [a] := x.operandsAt p t | return false
  let .ok _ evs _ := execRow st.reach (c.operandRow b.point h.act pi a) m.store [] | return false
  let accs := RowEvent.accesses evs
  return accs.any (fun u => !u.writes && m.standsFor u.place == Place.binding ([], 0) (binderName "d" [2])) &&
    calleeOperandTest x (b.stands y f.act) m f.act.holds p accs &&
    !calleeOperandTest x (fun _ _ => []) m f.act.holds p accs

-- A saved selection has its own order and length, even when it is empty.
#eval show IO Unit from do
  let act : ActId := ([1], 1)
  let base := Place.binding ([], 0) "h"
  let first := base.below (Layout.slotPath 1)
  let second := base.below (Layout.slotPath 2)
  let pt : SourcePt := { fn := "paint", pos := [0] }
  let saved := fun (home : RunBase) (es : List Place) =>
    let m := Machine.startAt pt [] {}
    let b : Begun := ⟨pt, { m with store := { roots := [(.binding act (entryName "r"), .range home es)] } }, [1]⟩
    b.stands [1] act false
  let read := saved base.run [first, second]
  let path := fun (ss : List (StepR String)) (os : List SiteOffset) =>
    ({ place := { root := .refParam "r", steps := ss }, offsets := os } : SitePlace)
  let whole := path [] []
  let index := path [.index "Array" 0] []
  let sub := fun hi => path [.range "Array" 0 1] [.lit 1, .lit hi]
  let missingAfterSlice := path [.range "Array" 0 1, .index "Array" 2] [.lit 1, .lit 2]
  let length := path [.measure Layout.len] []
  let has := fun (q : SitePlace) (p : Place) => (read q).any (· == p)
  unless has whole first && has whole second && !has whole base &&
      has index first && has index second && !has index base &&
      has missingAfterSlice second && !has missingAfterSlice first &&
      has (sub 2) second && !has (sub 2) first && !(read (sub 1)).any (fun _ => true) &&
      !(saved base.run [] whole).any (fun _ => true) && !(read length).any (fun _ => true) &&
      !(read { index with offsets := [.lit 2] }).any (fun _ => true) &&
      (saved base.keyedBase [] length).any (· == base.below [Layout.lengths, 0]) do
    throw <| IO.userError "callee range selection or captured length"

-- A cell needs the data as well as the word. A word can only justify a read.
#eval show IO Unit from do
  let act : ActId := ([1], 1)
  let base := Place.binding ([], 0) "ring"
  let pt : SourcePt := { fn := "f", pos := [0] }
  let m := Machine.startAt pt [] {}
  let roots : List (Root × Held) := [(.binding act (entryName "r"), Held.ref base),
    (base.root, Held.owned (.fullArray [u64V 7]))]
  let b : Begun := ⟨pt, { m with store := { roots := roots } }, [1]⟩
  let q : SitePlace := { place := { root := .refParam "r", steps := [.index "Ring" 0] }, offsets := [.lit 0] }
  let u : FootAccess SitePlace := { use := .cellRead 0 true, place := some q }
  let head := base.below [Layout.head]
  let data := base.below (Layout.slotPath 0)
  let test := fun (v : FootAccess SitePlace) (k : AccessKind) (p : Place) =>
    v.coversTest (b.stands [1] act) { kind := k, place := p } p
  let missing := { u with place := some { q with place := { q.place with root := .refParam "missing" } } }
  unless test u .read data && test u .read head && !test u .read (base.below [Layout.len]) &&
      !test missing .read head && !test { u with use := .write } .write head do
    throw <| IO.userError "callee position word and selected cell"

/-- Compare the literal index in the saved range with the next element.
Only the single-index case is needed for this comparison. -/
def atElement (b : Begun) (y : StrandId) (a : ActId) (shift : Nat) (write : Bool) (q : SitePlace) : List Place := Id.run do
  let .refParam r := q.place.root | return b.stands y a write q
  let some (.range ..) := b.machine.store.get? (.binding a (entryName r)) | return b.stands y a write q
  let [.index _ (.at i)] := q.place.steps | return []
  let some (.lit n) := q.offsets[i]? | return []
  let some (.one z) := concretize siteCells (fun _ => n + shift) b.machine.store a q.place | return []
  return [z]

/-- Compare the production reading with both saved elements on the same access.
For the addition, require the very same read in the independent evaluation. -/
def sliceChecks (c : SiteCode) (m : Machine SourcePt) (y s : StrandId) (f : Frame SourcePt)
    (now : Option Begun) (accs : List Access) : List (SPos × Bool × Bool) := Id.run do
  let some b := now | return []
  unless b.point.fn == "paint" do return []
  let some x := c.calleeCtx? b.point.fn | return []
  let some (.range _ [first, second] _) := b.machine.store.get? (.binding f.act (entryName "r")) | return []
  let right := atElement b y f.act 0
  let wrong := atElement b y f.act 1
  let p := b.point.pos
  let operand := fun (a : Access) => Id.run do
    let body := MemberCtx.body c.base.params c.base.source x.f "p"
    let some t := body.stmt? p | return false
    let some pi := posInfo x.f p | return false
    let some st := m.strand? s | return false
    let h :: _ := st.frames | return false
    let [atom] := body.operandsAt p t | return false
    let .ok _ evs _ := execRow st.reach (c.operandRow b.point h.act pi atom) m.store [] | return false
    let reads := RowEvent.accesses evs
    let test := fun stands => calleeOperandTest body stands m f.act.holds p reads
    return reads.contains a && test right && !test wrong && test (b.stands y f.act)
  return (accs.filter (·.place == first)).map fun a =>
    let told := c.tells x b.point
    let covers := fun stands => told.any fun u => u.coversTest stands a first
    (p, a.writes, !races m.trace && first != second && calleeAccessCovered c m y f now a &&
      covers right && !covers wrong && (p != [1] || operand a))

def judge (c : SiteCode) (when_ : When) (l : Launches) (t : Table) (m m' : Machine SourcePt) (s : StrandId) : Found :=
  ((called m (when_ == .oldFrames)).filter fun (_, _, strand) => strand == s).foldl (init := {}) fun found (y, f, _) =>
    let now := (t.next y f.act m s).map fun b =>
      match when_ with
      | .row | .oldFrames => b
      | .launch => { b with machine := (l.lookup y).getD b.machine }
    let accs := memberStepAccesses m m' y
    let bad := accs.filter fun a => !calleeAccessCovered c m y f now a
    let operand := if calleeOperandCoversTest c m y s f then [] else
      [s!"member {y}, activation {f.act}: an operand touches what the statement accumulates or storage told of nothing"]
    let parent := if when_ != .row || f.point.fn != "pair" ||
        !(m.calledFrames y s).any (·.point.fn == "put") then [] else
      accs.filterMap fun a => do
        guard a.writes
        let p := m.standsFor a.place
        let want := if p == Place.binding f.act (binderName "t" [0]) then [1] else [2]
        guard (want == [1] || !f.act.holds p.root)
        -- The call wrapper has no binding for v. Its value offset must
        -- resolve through the saved caller at this call position only.
        let callerValue := fun (b : Begun) =>
          match b.machine.store.get? (Place.binding f.act "v") with
          | some (.owned (.int 64 false v)) =>
            b.offset y f.act (.value "v" want) == some v.toNat &&
              (b.offset y f.act (.value "v" [])).isNone
          | _ => false
        guard (!now.any fun b => callerValue b && b.point.fn == "pair" && b.point.pos == want &&
          b.point.callAct? == some f.act && b.point.phase == 0 && (c.launching? b.point).isNone)
        return s!"expected pair call {want}, got {reprStr (now.map fun b =>
          (b.point.fn, b.point.pos, b.point.phase, b.point.callAct?, (c.launching? b.point).isSome))}"
    found ++ {
      wrong := parent ++ operand ++ bad.map fun a => s!"member {y}, activation {f.act}, call parent {reprStr f.point.callAct?}, race {races m.trace} at {reprStr (now.map fun b =>
        (b.point.fn, b.point.pos, b.point.phase))}: {if a.writes then "write" else "read"} of {reprStr a.place}"
      uncovered := bad.length
      outside := (accs.filter fun a => !f.act.holds (m.standsFor a.place).root).length
      indices := indicesAtWrite m y s f now accs
      localWrite := f.point.fn == "pair" && (m.calledFrames y s).any (·.point.fn == "put") &&
        accs.any fun a => a.writes && m.standsFor a.place == Place.binding f.act (binderName "t" [0])
      bothFrames := f.point.fn == "pair" &&
        accs.any fun a => a.writes && !f.act.holds (m.standsFor a.place).root &&
          calleeAccessCovered c m y f now a &&
          (m.calledFrames y s).any fun h => h.point.fn == "put" && calleeAccessCovered c m y h (t.next y h.act m s) a
      otherRead := readsOther c m y s f
      slices := sliceChecks c m y s f now accs }

/-- Member `y` alone from its launch. -/
def alone (c : SiteCode) (when_ : When) (env : Env) (l : Launches) (y : StrandId) :
    Nat → Table → Machine SourcePt → Found
  | 0, _, _ => { wrong := ["out of steps"] }
  | n + 1, t, m =>
    match stepBy c env.solo m y with
    | some m' => judge c when_ l t m m' y ++ alone c when_ env (l.after m m') y n (t.after (when_ == .oldFrames) m m' y) m'
    | none => {}

/-- Keep every isolated execution separate, even if it had no steps. -/
structure Runs where
  full : Found := {}
  solos : List (StrandId × Option SourcePt × Nat × Found) := []

def follow (c : SiteCode) (when_ : When) (env : Env) (pick : Nat → Nat → Nat) :
    Nat → Launches → Table → Machine SourcePt → Runs
  | 0, _, _, _ => { full := { wrong := ["out of steps"] } }
  | n + 1, l, t, m =>
    let steps := m.strands.filterMap fun st => (stepBy c env m st.id).map (st.id, ·)
    match steps[pick n steps.length]? with
    | none => if m.ended.isSome then {} else { full := { wrong := ["no step before the end"] } }
    | some (s, m') =>
      let t' := t.after (when_ == .oldFrames) m m' s
      let l' := l.after m m'
      let started := (m'.members.drop m.members.length).filter (·.2.taken)
      let solos := started.map fun (y, k) =>
        (y, m'.launches.lookup (k.origin, k.site), k.index, alone c when_ env l' y fuel t' m')
      let rest := follow c when_ env pick n l' t' m'
      { full := judge c when_ l t m m' s ++ rest.full, solos := solos ++ rest.solos }

/-- A program in order, and with its sites taken on two schedules. -/
def run (c : SiteCode) (when_ : When) : List (String × Bool × Runs) :=
  let choices : List (String × Bool × (Nat → Nat → Nat)) :=
    [("in order", false, fun _ _ => 0), ("taken, first strand", true, fun _ _ => 0),
      ("taken, last strand", true, fun _ k => k - 1)]
  choices.map fun (what, takeSite, pick) =>
    let env : Env := if takeSite then taking else {}
    (what, takeSite, follow c when_ env.unordered pick fuel [] [] (Machine.start c))

/-! ## The programs -/

/-- Writes its value to what its reference parameter leads to. -/
def put : List String :=
  ["fn put(s: &u64, v: u64) -> result: unit writes(s) {", "  set s^ = v;", "  return unit;", "}"]

/-- A function `name` over an element and its number, with the statements `body`. -/
def onElement (name : String) (body : List String) : List String :=
  [s!"fn {name}(s: &u64, v: u64) -> result: unit writes(s) \{"] ++ body ++ ["  return unit;", "}"]

/-- Three iterations of `body` over an array of three. -/
def elements (others body : List String) : Source := mainWith others (array "a" 3 :: times 3 body)

/-- `wrap` calls `call` over an array of its own, and two calls of `wrap` stand
beside each other after the two initial bindings. -/
def wrapped (callee : List String) (call : String) : Source :=
  mainWith (callee ++ onElement "wrap" [array "h" 3, call, "  let e = h[2_u64];", "  set s^ = e;"])
    ["  let x = 0_u64;", "  let y = 0_u64;", "  wrap(s: &x, v: 1_u64);", "  wrap(s: &y, v: 0_u64);"]

/-- Writes the element whose number it computes. -/
def computed : Source :=
  wrapped ["fn mark(a: &Array<u64, 3>, v: u64) -> result: unit writes(a) {", "  let k = v;",
    "  set k = k +wrap 1_u64;", "  if k < 3_u64 {", "    set a^[k] = v;", "  }", "  return unit;", "}"]
    "  mark(a: &h, v: v);"

/-- Passes an element and the binding its subscript reads to a function that
writes both. -/
def changing (value : String) : Source :=
  wrapped ["fn both(p: &u64, q: &u64) -> result: unit writes(p), writes(q) {", "  set q^ = 0_u64;",
    s!"  set p^ = {value};", "  return unit;", "}",
    "fn outer(a: &Array<u64, 3>, j: u64) -> result: unit writes(a) contract {", "  requires j < 3_u64;", "} {",
    "  let k = j;", "  both(p: &a^[k], q: &k);", "  return unit;", "}"]
    "  outer(a: &h, j: 2_u64);"

/-- Reading `q^` in the second assignment orders the two writes even with every
permitted site taken. -/
def changed : Source := changing "q^ +wrap 7_u64"

/-- A call of `f` with the iteration's own element. -/
def ownElement (f : String) : List String := ["    let r = &a[i];", s!"    {f}(s: r, v: i);"]

/-- Each call of `pair` launches two calls. One writes its local binding
and one writes through its reference parameter. Both read its value parameter. -/
def nestedCalls : Source :=
  mainWith (put ++ onElement "pair" ["  let t = 0_u64;", "  put(s: &t, v: v);", "  put(s: s, v: v);"])
    ["  let x = 0_u64;", "  let y = 0_u64;", "  pair(s: &x, v: 1_u64);", "  pair(s: &y, v: 2_u64);"]

/-- The other operand is outside the callee, through a second parameter. -/
def externalOperand : Source :=
  mainWith ["fn plus(p: &u64, q: &u64) -> result: unit writes(p), reads(q) {",
    "  let old = p^;", "  let next = q^ +wrap old;", "  set p^ = next;", "  return unit;", "}"]
    ["  let x = 0_u64;", "  let y = 0_u64;", "  let d = 2_u64;",
     "  plus(p: &x, q: &d);", "  plus(p: &y, q: &d);"]

/-- The first element of a slice is the second element of the caller's array.
The call writes it and then uses it as the other operand of an addition. -/
def sliced : Source :=
  wrapped ["fn paint(r: &[u64], p: &u64) -> result: unit writes(r), writes(p) contract {",
    "  requires 1_u64 <= r^.len;", "} {", "  set r^[0_u64] = 7_u64;",
    "  set p^ = p^ +wrap r^[0_u64];", "  return unit;", "}"]
    "  paint(r: &h[1_u64..3_u64], p: s);"

/-- Programs whose members call without accumulating. -/
def shown : List (String × Source) := [
  ("a call that writes an element", elements put (ownElement "put")),
  ("a call through a second function",
    elements (put ++ onElement "pass" ["  put(s: s, v: v);"]) (ownElement "pass")),
  ("a callee with its own loop",
    elements (onElement "count" ["  for (j in 0_u64..2_u64) {", "    set s^ = j;", "  }"]) (ownElement "count")),
  ("two calls beside each other",
    mainWith put ["  let x = 0_u64;", "  let y = 0_u64;", "  put(s: &x, v: 1_u64);", "  put(s: &y, v: 2_u64);"]),
  ("a callee whose result goes to the caller's referent",
    mainWith (twice ++ onElement "store" ["  set s^ = twice(k: v);"])
      ["  let x = 0_u64;", "  let y = 0_u64;", "  store(s: &x, v: 1_u64);", "  store(s: &y, v: 2_u64);"]),
  ("a callee that computes a subscript", computed),
  ("a callee whose writes can overlap", changing "7_u64")]

/-- Identify outer calls by launch, independently of their observations. -/
def Runs.outerCalls (runs : Runs) :=
  runs.solos.filter fun (_, pt, _, _) =>
    pt.any fun p => p.fn == "main" && p.pos == [2]

def checkWrapped (label : String) (taken : Bool) (runs : Runs)
    (check : String → Found → List String) : List String :=
  let calls := runs.outerCalls
  let members := calls.map fun (_, _, i, _) => i
  let expected := if taken then [0, 1] else []
  (if members == expected then [] else [s!"{label}: expected isolated calls {expected}, got {members}"]) ++
    check label runs.full ++ calls.flatMap fun (y, _, _, found) => check s!"{label}, alone {y}" found

/-- Each invocation of pair launches its own two calls. The order of
the invocations depends on the schedule. Within each launch, member 0
writes t and member 1 writes through s. The judge checks the saved
parent position and value offset at each such write. -/
def checkNested (label : String) (taken : Bool) (runs : Runs) : List String :=
  let outer := checkWrapped label taken runs fun name found =>
    (if found.localWrite then [] else [s!"{name}: missing write to the local binding"]) ++
    (if found.bothFrames then [] else [s!"{name}: missing write under both pair and put"])
  outer ++ runs.outerCalls.flatMap fun (parent, _, _, _) =>
    let calls := runs.solos.filter fun (y, pt, _, _) =>
      y.dropLast == parent && pt.any fun p => p.fn == "pair" && p.pos == [1]
    let members := calls.map fun (_, _, i, _) => i
    (if members == [0, 1] then [] else
      [s!"{label}, pair {parent}: expected isolated members [0, 1], got {members}"]) ++
      calls.flatMap fun (y, _, i, found) =>
        if i == 0 && !found.localWrite then [s!"{label}, alone {y}: missing local write at pair [1]"]
        else if i == 1 && !found.bothFrames then
          [s!"{label}, alone {y}: missing external write under pair [2] and put"]
        else []

/-- Remove one inner member or its expected write while leaving every
other observation, including the full and outer runs, intact. -/
def nestedControls (label : String) (runs : Runs) : List String :=
  runs.solos.flatMap fun (y, pt, i, _) =>
    if !(pt.any fun p => p.fn == "pair" && p.pos == [1]) then [] else
    let missing := runs.solos.filter fun (z, _, _, _) => z != y
    let silent := runs.solos.map fun (z, point, j, found) =>
      let changed := if z != y then found else if i == 0 then
          { found with localWrite := false }
        else { found with bothFrames := false }
      (z, point, j, changed)
    let reject := fun (what : String) solos =>
      if (checkNested label true { runs with solos }).isEmpty then
        [s!"{label}, alone {y}: accepted missing {what} for pair member {i}"]
      else []
    reject "member" missing ++ reject "write" silent

def problems (what : String) (source : Source) (checkIndex : Bool := false) (checkParent : Bool := false)
    (checkOperand : Bool := false) : List String :=
  let c := siteCodeOf (codeOf source)
  (if c.sites.isEmpty then [s!"{what}: no site"] else []) ++
    (run c .row).flatMap fun (how, taken, runs) =>
      let label := s!"{what}, {how}"
      let errors := fun (name : String) (found : Found) => found.wrong.eraseDups.map (s!"{name}: " ++ ·)
      errors label runs.full ++
        (runs.solos.flatMap fun (y, _, _, found) => errors s!"{label}, alone {y}" found) ++
        (if runs.full.outside == 0 then [s!"{label}: no access of outside storage under a call"] else []) ++
        (if checkOperand && !runs.full.otherRead then [s!"{label}: missing independent operand read"] else []) ++
        (if checkParent then
          checkNested label taken runs ++ (if taken then nestedControls label runs else [])
        else if checkIndex then checkWrapped label taken runs fun name found =>
          if found.indices.isEmpty || !found.indices.all (· == (some 2, some 0)) then
            [s!"{name}: saved and current indices {reprStr found.indices}"]
          else []
        else [])

/-- Only an uncovered access counts, never an operand error or a stalled run. -/
def missed (what : String) (source : Source) (when_ : When) : List String :=
  (run (siteCodeOf (codeOf source)) when_).flatMap fun (how, taken, runs) =>
    checkWrapped s!"{what}, {how}" taken runs fun name found =>
      if found.uncovered == 0 then [s!"{name}: no uncovered access"] else []

#eval show IO Unit from do
  let found := shown.flatMap (fun (what, source) => problems what source) ++
    problems "shifted slice" sliced ++
    missed "call members counted as function bodies" nestedCalls .oldFrames ++
    problems "two calls inside a called function" nestedCalls (checkParent := true) ++
    problems "another parameter beside a saved value" externalOperand (checkOperand := true) ++
    problems "a callee whose call changes a subscript" changed true ++
    missed "read at the launch" computed .launch
  unless found.isEmpty do throw <| IO.userError ("\n".intercalate found)

#eval show IO Unit from do
  let want := [([0], false, true), ([0], true, true), ([1], false, true)]
  let found := (run (siteCodeOf (codeOf sliced)) .row).flatMap fun (how, taken, runs) =>
    checkWrapped how taken runs fun label f =>
      let expected := if label == how then want ++ want else want
      if f.slices == expected && f.uncovered == 0 && f.wrong.isEmpty then []
      else [s!"{label} slice accesses {reprStr f.slices}, failures {reprStr f.wrong}"]
  unless found.isEmpty do throw <| IO.userError ("\n".intercalate found)

/-- The programs whose members accumulate in a called function. -/
def accumulating : List AccumulatedForms.Accepted :=
  AccumulatedForms.accepted.filter fun a => a.source.fns.length > 1

#eval show IO Unit from do
  let found := accumulating.flatMap fun a => problems a.name a.source
  unless accumulating.length == 9 do throw <| IO.userError s!"expected 9 accumulating calls, got {accumulating.length}"
  unless found.isEmpty do throw <| IO.userError ("\n".intercalate found)

end CalleeCover
