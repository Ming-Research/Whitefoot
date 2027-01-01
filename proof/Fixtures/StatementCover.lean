import Whitefoot.MachineKey
import Whitefoot.Delivery
import Fixtures.MemberProbe.Programs
import Fixtures.PreviousVisit
import Whitefoot.CallProof.MemberTrace
import Whitefoot.SiteLaunches
import Whitefoot.SoloOffsets
import Whitefoot.StatementCover

/-! # The statement each access of a member belongs to, along executions

Accepted programs run in order, with every site taken, and with each member
alone from its launch. At every step, each access made for a member is of its
own storage or told of the statement the member executes
(`statementCoversTest`, which proves `StatementCovers` for the places `stands`
gives), what evaluates the operand of an accumulating statement touches no cell
(`operandCoversTest`), and an access of a cell its site's members accumulate, or of its copy,
is of a statement that accumulates that cell. Some accesses come after the
statement's own row: the release of the value an assignment displaced, and what
a function the statement calls reads and writes.

The control is a sum that its iterations also read, which the judgment refuses.
Its site is written by hand and the sum taken for a cell, and the steps that
touch it otherwise are those of the statement that reads it.

Just after the launch of a sum's members, each place their views tell as the sum
stands for the cell the launch lists, and no other for one that overlaps it
(`misplaced`), and the cell holds a value, as the join asks of it. -/

namespace StatementCover

open Kernel DerivedSites MemberProbe

/-! ## The places of a view -/

/-- The activation that holds a binding a member's view names, which is declared
outside the member. -/
def ownerFor (m : Machine SourcePt) (y : StrandId) (r : String) : Option ActId :=
  (m.baseFrame? y).map fun f =>
    match f.point.caller with
    | some (.call act) => act
    | _ => ((f.point.inside.bind (·.outer.lookup r))).getD f.act

/-- A captured offset comes from the reference ledger. The running frame
supplies a binding that the statement at `pt` evaluates. -/
def offsetValue (L : Ledger) (m : Machine SourcePt) (y s : StrandId) (pt : Option SourcePt) : SiteOffset → Option Nat
  | .lit n => some n
  | o@(.captured _ _ holder) | o@(.header _ holder _ _) =>
    (ownerFor m y holder).bind fun act => launchOffset L act o
  | .value r here => do
    guard (pt.any (·.pos == here))
    let f ← (m.memberLine y s).find? fun f => f.act == (y, 0) || f.point.inside.isSome
    match m.store.get? (memberBinding f r) with
    | some (.owned (.int 64 false n)) => some n.toNat
    | _ => none

/-- The place a view's place stands for at a step of strand `s`: below its root
as far as its offsets have a value there. -/
def stands (L : Ledger) (m : Machine SourcePt) (y s : StrandId) (pt : Option SourcePt) (q : SitePlace) : Option Place := do
  let root ← match q.place.root with
    | .binding r => (ownerFor m y r).map fun act => Place.binding act r
    | .refParam r => (ownerFor m y r).bind fun act =>
        match m.store.get? (Place.binding act (entryName r)) with
        | some (.ref p _) => some p
        | _ => none
    | _ => none
  let paths := q.place.steps.map fun
    | .field i => some [i]
    | .index _ (.at n) => (q.offsets[n]?.bind (offsetValue L m y s pt)).map Layout.slotPath
    | _ => none
  return root.below ((paths.takeWhile (·.isSome)).filterMap id).flatten

/-! ## Statements that touch a cell -/

/-- The steps for member `y` that touch the binding of a cell, or a copy of it,
and are of no statement that accumulates it: each by the position of its
statement. `forced` are further bindings taken for cells. -/
def otherTouches (c : SiteCode) (forced : List String) (m m' : Machine SourcePt) (y : StrandId)
    (pt : Option SourcePt) : List SPos :=
  match c.ctxOf? m y, pt with
  | some x, some q =>
    let x := x.withCells (x.cells ++ forced)
    let accumulates := fun (i : Nat) (r : String) =>
      match c.launching? q with
      | some s => (s.cells c.base.params c.base.source).any (·.root == r)
      | none => (x.stmt? q.pos).any fun n => (x.accumulates q.pos n).any (·.cell == i) ||
          (x.plainAccesses q.pos n).any fun a => match a.use with
            | .callWrite j _ _ => j == i
            | _ => false
    if (memberStepAccesses m m' y).any fun a => x.cells.zipIdx.any fun (r, i) =>
        ((ownerFor m y r).any fun act => (Place.binding act r).overlaps (m.standsFor a.place)) && !accumulates i r
    then [q.pos] else []
  | _, _ => []

/-! ## Along an execution -/

/-- What the steps of an execution showed: what is wrong, the statements that
touch a cell otherwise, and how many accesses of no storage of the member's own
came from a row of its own statements, and from the steps after one; and how
many of any storage from those. -/
structure Found where
  wrong : List String := []
  touches : List SPos := []
  rows : Nat := 0
  later : Nat := 0
  laterAll : Nat := 0

instance : Append Found where
  append a b :=
    ⟨a.wrong ++ b.wrong, a.touches ++ b.touches, a.rows + b.rows, a.later + b.later, a.laterAll + b.laterAll⟩

/-- The statement of each member that each strand executes. -/
abbrev Table := List (StrandId × List (StrandId × SourcePt))

def Table.now (t : Table) (y : StrandId) : ExecutingStatements := fun s => ((t.lookup y).getD []).lookup s

def Table.after (t : Table) (m m' : Machine SourcePt) (s : StrandId) : Table :=
  (m'.members.filter fun (y, _) => (m'.baseFrame? y).isSome).map fun (y, _) =>
    let now := (t.now y).after y m s
    (y, m'.strands.filterMap fun st => (now st.id).map (st.id, ·))

/-- The step of strand `s` from `m` to `m'`, for each member. -/
def judge (L : Ledger) (c : SiteCode) (forced : List String) (t : Table) (m m' : Machine SourcePt) (s : StrandId) : Found :=
  (m.members.filter fun (y, _) => (m.baseFrame? y).isSome).foldl (init := {}) fun found (y, k) =>
    let pt := (t.now y).next y m s
    let accs := memberStepAccesses m m' y
    let outside := (accs.filter fun a => !ownRootB y (m.standsFor a.place).root).length
    let own := (m.ownRow? y s).isSome
    let bad := accs.filter fun a => !accessCoveredTest c (stands L m y s pt) m y s k pt a
    let operand := if operandCoversTest c (stands L m y s pt) m y s then [] else
      [s!"member {y} at {reprStr (pt.map (·.pos))}: an operand touches a cell or storage told of nothing"]
    found ++ {
      wrong := operand ++ bad.map fun a =>
        let what := if a.writes then "write" else "read"
        s!"member {y} at {reprStr (pt.map fun q => (q.pos, q.phase))}: {what} of {reprStr a.place}"
      touches := otherTouches c forced m m' y pt
      rows := if own then outside else 0
      later := if own then 0 else outside
      laterAll := if own then 0 else accs.length }

/-- Member `y` alone from its launch. -/
def alone (c : SiteCode) (forced : List String) (env : Env) (y : StrandId) : Nat → Ledger → Table → Machine SourcePt → Found
  | 0, _, _, _ => { wrong := ["out of steps"] }
  | n + 1, L, t, m =>
    match stepBy c env.solo m y with
    | some m' => judge L c forced t m m' y ++
        alone c forced env y n (L.step c m (.strand y) m') (t.after m m' y) m'
    | none => {}

/-- An execution, and each member it launches overlapped, alone. -/
def follow (c : SiteCode) (forced : List String) (env : Env) (pick : Nat → Nat → Nat) :
    Nat → Ledger → Table → Machine SourcePt → Found
  | 0, _, _, _ => { wrong := ["out of steps"] }
  | n + 1, L, t, m =>
    let steps := m.strands.filterMap fun st => (stepBy c env m st.id).map (st.id, ·)
    match steps[pick n steps.length]? with
    | none => if m.ended.isSome then {} else { wrong := ["no step before the end"] }
    | some (s, m') =>
      let t' := t.after m m' s
      let started := (m'.members.drop m.members.length).filter (·.2.taken)
      let L' := L.step c m (.strand s) m'
      judge L c forced t m m' s ++
        started.foldl (fun found (y, _) => found ++ alone c forced env y fuel L' t' m') {} ++
        follow c forced env pick n L' t' m'

/-- A program in order, and with its sites taken on two schedules. -/
def run (c : SiteCode) (forced : List String) : List (String × Found) :=
  let choices : List (String × Env × (Nat → Nat → Nat)) :=
    [("in order", {}, fun _ _ => 0), ("taken, first strand", MemberProbe.taking, fun _ _ => 0),
      ("taken, last strand", MemberProbe.taking, fun _ k => k - 1)]
  choices.map fun (what, env, pick) =>
      (what, follow c forced env.unordered pick fuel {} [] (Machine.start c))

/-! ## The programs -/

/-- What the steps after a statement's own row must have touched for the program
to show what it is here for: nothing said, any storage, or storage that is not
the member's own. -/
inductive Later where
  | any
  | some
  | outside
  deriving BEq

def shown : List (String × Source × Later) := [
  ("the old value of a sum is released", summing [] [add], .some),
  ("two statements of an iteration, each a member", summing [array "a" 4] [add, "    set a[i] = i;"], .some),
  ("one mark", summing [] ["    if i == 2_u64 {", "      set s = 7_u64;", "    }"], .any),
  ("a call writes its result to its destination",
    mainWith twice ["  let x = twice(k: 3_u64);", "  let y = 1_u64;"], .outside),
  ("a call in each iteration of a sum",
    mainWith twice ("  let s = 10_u64;" :: times 4 ["    let v = twice(k: i);", "    set s = s +wrap v;"]), .some),
  ("calls that write through references",
    given "  let a = 7_u64;" "&u64) -> result: unit reads(r)"
      ["  let b = 0_u64;", "  let c = 0_u64;", "  put(s: &b, v: r^);", "  put(s: &c, v: r^);"]
      ["fn put(s: &u64, v: u64) -> result: unit writes(s) {", "  set s^ = v;", "  return unit;", "}"], .outside),
  ("a loop that is a site inside an iteration", nested, .some),
  ("two loops, each a site inside a member",
    mainOf ([array "a" 3, array "b" 3] ++ times 3 ["    set a[i] = i;"] ++ times 3 ["    set b[i] = i;"]), .any),
  ("an inner scope releases a binding",
    mainOf ["  let x = 0_u64;", "  let y = x;", "  if x == 0_u64 {", "    let k = 5_u64;", "    set x = k;", "  }",
      "  if y == 0_u64 {", "    let k = 6_u64;", "    set y = k;", "  }"], .some),
  ("an offset each iteration computes", mainOf (array "a" 4 :: times 3 ["    let k = i + 1_u64;", "    set a[k] = i;"]),
    .any),
  ("a sum of what a reference parameter leads to", totalling, .some),
  ("elements through a reference parameter",
    given (array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)" (times 3 ["    set r^[i] = i;"]) [], .any),
  ("two initializers, each a member whose branches give its value",
    mainOf ["  let c = 0_u64;", "  let d = 1_u64;", "  let x = if c == 0_u64 {", "    give 1_u64;", "  } else {",
      "    give 2_u64;", "  }", "  let y = if d == 0_u64 {", "    give 3_u64;", "  } else {", "    give 4_u64;", "  }"],
    .any),
  ("a read through an outer reference",
    beside [addOne, "    set y = r^;"] ["  if z == 5_u64 {", "    let k = 1_u64;", "  }"], .some),
  ("a site that lists no cell inside one that does",
    mainOf (["  let z = 5_u64;", array "a" 4, "  let s = 10_u64;"] ++
      times 4 ["    let r = &z;", add, "    set a[i] = r^;"]), .some)]

def problems (what : String) (source : Source) (later : Later) : List String :=
  let c := siteCodeOf (codeOf source)
  (if c.sites.isEmpty then [s!"{what}: no site"] else []) ++
    (run c []).flatMap fun (how, found) =>
      let here := s!"{what}, {how}: "
      found.wrong.eraseDups.map (here ++ ·) ++
        found.touches.eraseDups.map (fun p => s!"{here}a cell is touched at {p}") ++
        (if found.rows == 0 then [here ++ "no access of outside storage"] else []) ++
        match later with
        | .any => []
        | .some => if found.laterAll == 0 then [here ++ "no access after a row"] else []
        | .outside => if found.later == 0 then [here ++ "no access of outside storage after a row"] else []

#eval show IO Unit from do
  let found := shown.flatMap fun (what, source, later) => problems what source later
  unless found.isEmpty do throw <| IO.userError ("\n".intercalate found)

/-! ## What the places stand for after a launch -/

/-- The cells the site a machine has launched lists. -/
def listedCells (m : Machine SourcePt) : List Cell :=
  m.strands.flatMap fun st =>
    match st.mode with
    | .joining _ cells _ => cells
    | _ => []

/-- The first machine on an execution with its sites taken where the site just
launched lists a cell. -/
def launched (c : SiteCode) : Nat → Ledger → Machine SourcePt → Option (Ledger × Machine SourcePt)
  | 0, _, _ => none
  | n + 1, L, m => do
    if !(listedCells m).isEmpty then return (L, m)
    let (s, m') ← (stepSources m).findSome? fun s => (stepAt c MemberProbe.taking.unordered m s).map (s, ·)
    launched c n (L.step c m s m') m'

/-- The members a machine runs. -/
def running (m : Machine SourcePt) : List StrandId :=
  (m.members.map (·.1)).filter fun y => (m.baseFrame? y).isSome

/-- What the views of a machine's members get wrong of the cells `places`: an
access told of cell `i` that stands for another place, and one of storage
outside the member told of no cell that stands for a place overlapping one. Each
is given by its member and whether it is told of a cell. An offset not evaluated
yet stands for every element. -/
def misplaced (L : Ledger) (c : SiteCode) (m : Machine SourcePt) (places : List Place) :
    List (StrandId × Bool × String) :=
  (running m).flatMap fun y =>
    match c.ctxOf? m y with
    | none => [(y, false, "no reading")]
    | some x => (x.view.accesses.filter fun a => !a.own).filterMap fun a =>
      let at_ := a.place.bind (stands L m y y none)
      let right := match a.use.cell?, at_ with
        | some i, some p => places[i]? == some p
        | none, some p => places.all fun q => !p.overlaps q
        | _, none => false
      if right then none else some (y, a.use.cell?.isSome, reprStr a.place)

#eval show IO Unit from do
  let c := siteCodeOf (codeOf (summing [array "a" 4] [add, "    set a[i] = i;"]))
  let some (L, m) := launched c fuel {} (Machine.start c) | throw <| IO.userError "no launch"
  let places := (listedCells m).map (·.cell)
  let sum := Place.binding ([], 0) (binderName "s" [1])
  unless places == [sum] && (running m).length == 4 do
    throw <| IO.userError s!"the launch: {reprStr places}, {running m}"
  unless m.store.get? sum == some (MemberProbe.u64V 10) do throw <| IO.userError "the cell holds no value"
  unless (misplaced L c m places).isEmpty do
    throw <| IO.userError s!"places that stand for others: {misplaced L c m places}"
  -- With the array in the place of the sum, both kinds of access are wrong in every member.
  let other := misplaced L c m [Place.binding ([], 0) (binderName "a" [0])]
  unless (running m).all (fun y => [true, false].all fun cell => other.any fun x => x.1 == y && x.2.1 == cell) do
    throw <| IO.userError s!"the array taken for the cell: {other}"

/-! ## The control -/

/-- The sum that each iteration also writes to its element. -/
def readSum : SiteCode :=
  ⟨codeOf (summing [array "a" 4] [add, "    set a[i] = s;"]), [{ fn := "main", first := [2], form := .loop }]⟩

-- In order, with the sum taken for a cell, the statement that reads it is the
-- one that touches it otherwise; the judgment lists no cell.
#eval show IO Unit from do
  let sum := binderName "s" [1]
  let found := follow readSum [sum] ({} : Env).unordered (fun _ _ => 0) fuel {} [] (Machine.start readSum)
  unless (readSum.sites.flatMap (·.cells readSum.base.params readSum.base.source)).isEmpty do
    throw <| IO.userError "the judgment lists a cell"
  unless found.wrong.isEmpty && found.touches.eraseDups == [[2, 0, 1]] do
    throw <| IO.userError s!"the statements that touch the sum: {found.touches.eraseDups}; {found.wrong}"

/-! ## A launch reading that requires a taken member -/

/-- Even a place without offsets needs a taken member in `SiteValue`.
In an execution always choosing source order, only an unresolved entry
can cover an access by this particular reading. -/
theorem inOrder_requires_unresolved {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {o : StrandId} {n k : Nat} {u : FootAccess SitePlace} {a : Access}
    (cover : u.Covers (denotesAt c env.inOrder (launchDenotes (siteReading c env.inOrder)) m o n) k a) :
    u.place = none := by
  have empty : ∀ b f q v, Reaches c env.inOrder (Machine.start c) b →
      ¬ SiteValue c env.inOrder b f k q v := by
    rintro b f q v reach ⟨_, y, start, _, _, _, begins, _⟩
    obtain ⟨st, _, _, step⟩ := begins.launch
    obtain ⟨key, mem, _, taken⟩ := begins.member
    obtain ⟨ms, p, _, run, last, _⟩ :=
      CallProof.path_through (src := .strand st.id) reach step (.refl start)
    rw [← last] at mem
    obtain ⟨_, _, _, _, _, _, launch⟩ := CallProof.member_launched run mem taken.1
    exact Bool.false_ne_true launch.choice
  rcases cover.2.2 with unresolved | ⟨q, _, _, ⟨h, _, _, v, _, value, _⟩, _⟩ |
      ⟨_, q, _, _, ⟨h, _, _, v, _, value, _⟩, _⟩
  · exact unresolved
  · exact absurd value (empty _ _ q v h.choose_spec.reached)
  · exact absurd value (empty _ _ q v h.choose_spec.reached)

/-- Record just the external writes of the two calls, in order. Compare
the statement's binding with an interpretation giving no place. -/
def orderedWrites (c : Started SiteCode) : Nat → Table → Machine SourcePt →
    Option (List (Nat × Place × Bool × Bool))
  | 0, _, _ => none
  | n + 1, t, m => do
    let some post := stepBy c ({} : Env).inOrder m [] | return ← if m.ended.isSome then some [] else none
    let writes := m.members.flatMap fun (y, k) =>
      let pt := (t.now y).next y m []
      (memberStepAccesses m post y).filterMap fun a => do
        guard (!k.taken && a.kind == .write && !ownRootB y a.place.root)
        let q ← pt
        guard (q.fn == "main" && q.pos == [2 + k.index])
        let check := fun read => accessCoveredTest c.code read m y [] k pt a
        return (k.index, a.place, check (stands {} m y [] pt), check (fun _ => none))
    return writes ++ (← orderedWrites c n (t.after m post []) post)

/-- Follow the same root strand from installation to the first
runnable turn of the second call. Only its private input stays fixed. -/
private def waitingCall (c : Started SiteCode) (second : Frame SourcePt) :
    Nat → Machine SourcePt → Bool
  | 0, _ => false
  | n+1, m => Id.run do
    let top : ActId := ([], 0)
    let x := Place.binding top (binderName "x" [0])
    let y := Place.binding top (binderName "y" [1])
    let slot := Root.binding second.act ("%arg." ++ binderName "y" [1])
    unless (m.strand? second.origin).isNone &&
      m.store.root? slot == some (Held.ref y) &&
      m.store.root? (.binding second.act (entryName "s")) == none do return false
    let some post := stepBy c ({} : Env).inOrder m [] | return false
    let some st := m.strand? [] | return false
    unless st.pending.isEmpty && (st.mode matches .run) && st.frames.head?.any (·.act == second.act) do
      return waitingCall c second n post
    let some callee := (post.strand? []).bind (·.frames.head?) | return false
    return m.store.get? x == some (MemberProbe.u64V 1) && m.store.get? y == some (MemberProbe.u64V 0) &&
      callee.point.fn == "put" && callee.act != second.act &&
      post.store.root? (.binding callee.act (entryName "s")) == some (Held.ref y)

private def orderedInstallation (c : Started SiteCode) : Nat → Machine SourcePt → Bool
  | 0, _ => false
  | n+1, m => Id.run do
    let some post := stepBy c ({} : Env).inOrder m [] | return false
    let some st := post.strand? [] | return false
    let first :: second :: _ := st.frames | return orderedInstallation c n post
    unless first.point.pos == [2] && second.point.pos == [3] &&
      first.point.callAct?.isSome && second.point.callAct?.isSome do
      return orderedInstallation c n post
    let some a := post.members.lookup first.origin | return false
    let some b := post.members.lookup second.origin | return false
    let x := Place.binding ([], 0) (binderName "x" [0])
    return !a.taken && !b.taken && a.index == 0 && b.index == 1 && a.origin == b.origin &&
      a.site == b.site && (m.members.lookup first.origin).isNone &&
      (m.members.lookup second.origin).isNone && first.act != second.act &&
      post.store.root? (.binding first.act ("%arg." ++ binderName "x" [0])) == some (Held.ref x) &&
      post.store.get? x == some (MemberProbe.u64V 0) && waitingCall c second n post

/-- The machines of the execution in order, from `m` on. -/
private def inOrderRun (c : Started SiteCode) : Nat → Machine SourcePt → List (Machine SourcePt)
  | 0, m => [m]
  | n+1, m => m :: ((stepBy c ({} : Env).inOrder m []).map (inOrderRun c n)).getD []

/-- Whether activation `act` runs a row next on the root strand. -/
private def runsNext (m : Machine SourcePt) (act : ActId) : Bool :=
  (m.strand? []).any fun st => st.pending.isEmpty && (st.mode matches .run) && st.frames.head?.any (·.act == act)

/-- What `WrapperLaunch.callLayer` takes from the execution for the member at
`index`, when the root strand steps from `pre` to `post` and `first` is the
machine at which the member first runs: the entry the launch's row gives it, the
input installed there under `name`, no saved parameter then or at the first
turn, and the launching strand, on which the member waits. -/
private def layerInputs (c : Started SiteCode) (pre post first : Machine SourcePt) (index : Nat) (name : String)
    (place : Place) : Bool := Id.run do
  let some st := pre.strand? [] | return false
  let some g := st.frames.head? | return false
  let .ok _ _ (.overlap entries _ _) := execRow st.reach (Code.rowAt c g.point g.act) pre.store [] | return false
  let some (point, args) := entries[index]? | return false
  let member : StrandId := g.origin ++ [(pre.counts g.origin).started + index]
  let act : ActId := (member, 0)
  let slot := Root.binding act ("%arg." ++ name)
  let given := some (Held.ref place)
  let unsaved := fun (store : Store) => store.roots.all fun (root, _) => match root with
    | .binding owner key => owner != act || !key.startsWith "$in"
    | _ => true
  return point.callAct? == some g.act && place == Place.binding g.act name && args.lookup ("%arg." ++ name) == given &&
    (bindArgs {} act args).root? slot == given && post.store.root? slot == given && first.store.root? slot == given &&
    unsaved post.store && unsaved first.store && (post.members.lookup member).any (·.index == index) &&
    (post.strand? member).isNone && runsNext first act

/-- At the write of `y`, the second call's member has its layer from the launch
that installed both. The changes each take away one of the inputs. -/
private def orderedLayer (c : Started SiteCode) : Bool := Id.run do
  let ms := inOrderRun c fuel (Machine.start c)
  let xName := binderName "x" [0]
  let yName := binderName "y" [1]
  let x := Place.binding ([], 0) xName
  let y := Place.binding ([], 0) yName
  let steps := ms.zip (ms.drop 1)
  let installs := fun (pair : Machine SourcePt × Machine SourcePt) =>
    match (pair.2.strand? []).map (·.frames) with
    | some (first :: second :: _) => first.point.pos == [2] && second.point.pos == [3] &&
        (pair.1.members.lookup first.origin).isNone && (pair.1.members.lookup second.origin).isNone
    | _ => false
  let some j := steps.findIdx? installs | return false
  let writes := steps.zipIdx.filter fun (pair, t) => j < t &&
    (stepAccesses pair.1 pair.2).any fun (_, a) => a.kind == .write && a.place == y
  let [(_, t)] := writes | return false
  let some (pre, post) := steps[j]? | return false
  let some frames := (post.strand? []).map (·.frames) | return false
  let some second := frames[1]? | return false
  let some first := ((ms.take (t + 1)).drop (j + 1)).find? (runsNext · second.act) | return false
  let some taken := stepBy c ({ overlap := fun _ _ => true } : Env).unordered pre [] | return false
  let slot := Root.binding second.act ("%arg." ++ yName)
  let without := { first with store := first.store.setRoot slot none }
  let saving := { first with store := first.store.setRoot (.binding second.act (entryName "s")) (some (Held.ref y)) }
  return layerInputs c pre post first 1 yName y &&
    -- The first member runs at once, the second does not.
    layerInputs c pre post post 0 xName x && !layerInputs c pre post post 1 yName y &&
    -- The other member's index or binding.
    !layerInputs c pre post first 0 yName y && !layerInputs c pre post first 1 xName x &&
    -- A strand of its own, with the same input installed.
    taken.store.root? slot == some (Held.ref y) && (taken.strand? second.origin).isSome &&
    !layerInputs c pre taken first 1 yName y &&
    !layerInputs c pre post without 1 yName y && !layerInputs c pre post saving 1 yName y

#eval show IO Unit from do
  let src := mainWith putFn (words ++ ["  put(s: &x, v: 1_u64);", "  put(s: &y, v: 2_u64);"])
  let c : Started SiteCode := ⟨siteCodeOf (codeOf src), {}, EntryStart.formed_empty⟩
  unless orderedInstallation c fuel (Machine.start c) do
    throw <| IO.userError "ordered call installation, waiting input or first runnable turn"
  unless orderedLayer c do throw <| IO.userError "the inputs of the second call's layer"
  let got := orderedWrites c fuel [] (Machine.start c)
  unless got == some [(0, Place.binding ([], 0) (binderName "x" [0]), true, false),
      (1, Place.binding ([], 0) (binderName "y" [1]), true, false)] do
    throw <| IO.userError s!"ordered call writes {reprStr got}"

/-- Take only the outer calls. Inside each called function the first call
runs before the assignment, which waits on the same strand. At its write
the assignment has no saved parameter and neither has the outer member.
Only the function between them has the reference to this very place. -/
private def nestedWrites (c : Started SiteCode) : Nat → Machine SourcePt →
    Option (List (Nat × Place × Bool))
  | 0, _ => none
  | n+1, m => do
    let env : Env := { overlap := fun o _ => o.isEmpty }
    let some (_, post) := (strandSteps c env.unordered m).head? | return []
    let words := [("x", 0), ("y", 1)].map fun (name, i) =>
      Place.binding ([], 0) (binderName name [i])
    let writes := (stepAccesses m post).filterMap fun (s, a) => do
      guard (a.kind == .write && words.contains a.place)
      let st ← m.strand? s
      let f ← st.frames.head?
      let inner ← m.members.lookup f.origin
      let outer ← m.members.lookup inner.origin
      let top : ActId := (inner.origin, 0)
      let callee ← st.frames.find? fun g => g.origin == inner.origin && g.act != top
      let saved := fun act : ActId => m.store.root? (.binding act (entryName "s"))
      return (outer.index, a.place, outer.taken && !inner.taken && inner.index == 1 &&
        f.act == (f.origin, 0) && f.point.inside.isSome && f.point.callAct?.isNone &&
        callee.point.fn == "both" && saved f.act == none && saved top == none &&
        saved callee.act == some (Held.ref a.place))
    return writes ++ (← nestedWrites c n post)

#eval show IO Unit from do
  let both := ["fn both(s: &u64, v: u64) -> result: unit writes(s) {", "  let t = 0_u64;",
    "  put(s: &t, v: v);", "  set s^ = v;", "  return unit;", "}"]
  let src := mainWith (putFn ++ both) (words ++ ["  both(s: &x, v: 1_u64);", "  both(s: &y, v: 2_u64);"])
  let c : Started SiteCode := ⟨siteCodeOf (codeOf src), {}, EntryStart.formed_empty⟩
  let got := nestedWrites c fuel (Machine.start c)
  unless got == some [(0, Place.binding ([], 0) (binderName "x" [0]), true),
      (1, Place.binding ([], 0) (binderName "y" [1]), true)] do
    throw <| IO.userError s!"assignment waiting inside a called function {reprStr got}"

#print axioms inOrder_requires_unresolved

end StatementCover

namespace StatementCover.NestedStall

open Kernel DerivedSites MemberProbe

theorem samePoint (m : Machine SourcePt) (y : StrandId) (fn : String) (pos : SPos) :
    PreviousVisit.standsAt y fn pos m.forget = PreviousVisit.standsAt y fn pos m := by
  simp only [PreviousVisit.standsAt, rowFrame?, Machine.forget_strand?]
  cases m.strand? y <;> rfl

/-- A sufficient invariant for ruling out a valuation. The invariant must
start at every eligible birth, and must exclude the statement at every
finite prefix, including the empty one. -/
theorem noOuterVisit {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} {k : Nat} {q : SitePlace}
    (I : StrandId → Machine SourcePt → Prop)
    (birth : ∀ y start, MemberStarts c env m g k y start → I y start.forget)
    (closed : ∀ y u v, I y u → (stepBy c env.solo u y).map Machine.forget = some v → I y v)
    (miss : ∀ y u, I y u → PreviousVisit.standsAt y q.fn q.here u = false) :
    ∀ initial : StrandId → Machine SourcePt → Ledger, ¬ ∃ y start u seen L, MemberStarts c env m g k y start ∧
      PreviousVisit.OffsetsSeen c env y q.fn q.offsets start (initial y start) u seen L ∧
      PreviousVisit.standsAt y q.fn q.here u = true := by
  rintro initial ⟨y, start, u, seen, L, begins, path, here⟩
  have kept : I y u.forget := by
    clear here
    induction path with
    | start => exact birth y start begins
    | step _ edge ih =>
      apply closed y _ _ ih
      rw [stepBy_forget c env.solo _ y (fun _ _ => rfl)]
      exact congrArg (Option.map Machine.forget) edge
  exact Bool.false_ne_true ((miss y _ kept).symm.trans ((samePoint u y q.fn q.here).trans here))

theorem noValue {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} {k : Nat} {q : SitePlace}
    (I : StrandId → Machine SourcePt → Prop)
    (birth : ∀ y start, MemberStarts c env m g k y start → I y start.forget)
    (closed : ∀ y u v, I y u → (stepBy c env.solo u y).map Machine.forget = some v → I y v)
    (miss : ∀ y u, I y u → PreviousVisit.standsAt y q.fn q.here u = false) :
    ∀ v, ¬ PreviousVisit.Value c env m g k q v := by
  intro v value
  obtain ⟨_, y, start, u, seen, begins, L, path, here, _⟩ := value
  exact noOuterVisit (q := q) I birth closed miss
    (fun _ start => (ledgerAt c env m).step c.code m (.strand g.act.1) start) ⟨y, start, u, seen, L, begins, path, here⟩

#print axioms noOuterVisit

/-- Any external write covered under the taken reading needs either an
unresolved write or a valuation at the launch chosen for this endpoint. -/
theorem necessary {c : Started SiteCode} {env : Env} {m last : Machine SourcePt}
    {y s : StrandId} {k : MemberKey} {pt : Option SourcePt} {a : Access}
    (outside : ¬ OwnRoot y (m.standsFor a.place).root) (write : a.writes = true)
    (cover : StatementAccessCovered c.code (denotesAt c env (launchDenotes (PreviousVisit.reading c env)) last)
      m y s k pt a) :
    ∃ x p, c.code.ctxOf? m y = some x ∧ pt = some p ∧ ∃ u ∈ c.code.tells x p,
      u.own = false ∧ u.use.writes = true ∧
      (u.place = none ∨ ∃ q b g v, u.place = some q ∧
        Launched c env last k.origin k.site b g ∧ PreviousVisit.Value c env b g k.index q v) := by
  have ext := (cover.resolve_left outside).2
  have mutableRoot : (m.standsFor a.place).root.immutableB = false := by
    cases h : (m.standsFor a.place).root.immutableB with
    | false => rfl
    | true => exact (Bool.false_ne_true ((ext.read h).symm.trans write)).elim
  obtain ⟨x, p, ctx, pos, u, mem, _, own, mode, rest⟩ := ext.listed mutableRoot
  refine ⟨x, p, ctx, pos, u, mem, own, mode write, ?_⟩
  have writes : (m.asCell a).writes = true := write
  rcases rest with empty | ⟨q, _, place, ⟨h, _, _, v, _, value, _⟩, _⟩ | ⟨read, _⟩
  · exact .inl empty
  · exact .inr ⟨q, _, _, v, place, h.choose_spec, value⟩
  · exact (Bool.false_ne_true (read.symm.trans writes)).elim

def lines (returns : Bool) : List String :=
  ["fn spin() -> result: unit pure {"] ++ (if returns then ["  return unit;"] else ["  loop {", "  }"]) ++
    ["}", ""] ++ putFn ++ ["", "fn main() -> status: std::process::ExitStatus pure {", array "a" 2] ++
    times 2 ["    spin();", "    put(s: &a[i], v: i);"] ++ ["  return std::process::exit_status(code: 0_u8);", "}"]

def code (returns : Bool) : Started SiteCode :=
  ⟨siteCodeOf (codeOf (programOf (lines returns))), {}, EntryStart.formed_empty⟩

def later : SPos := [1, 0, 1]

/-- At a repeat, require that restoring headers and walks changes
neither projected machine. This control has no atomic or release work. -/
def plainCycle (m : Machine SourcePt) : Bool :=
  m.walks.isEmpty && m.strands.all fun x =>
    x.pending.isEmpty && x.resultRelease.isNone && x.mode.sameB x.mode

def spinRepeat (y : StrandId) (m u : Machine SourcePt) : Bool :=
  (rowFrame? m (.strand y)).any (fun f => f.point.fn == "spin" && f.point.phase == emptyBodyPhase)
    && plainCycle m.forget && plainCycle u.forget && m.forget.sameKeyB u.forget

def soloProbe (c : Started SiteCode) (env : Env) (y : StrandId) : Nat → Machine SourcePt → Option Bool
  | 0, _ => none
  | n + 1, m =>
    if PreviousVisit.standsAt y "main" later m then some true
    else match stepBy c env.solo m y with
      | none => none
      | some u => if spinRepeat y m u then some false else soloProbe c env y n u

/-- Advance just the starter until it creates member 1 at the expected
site. Require the actual launch view to be permitted. -/
def launch (c : Started SiteCode) (s : StrandId) (pos : SPos) :
    Nat → Machine SourcePt → Option (Frame SourcePt × Machine SourcePt × StrandId × MemberKey)
  | 0, _ => none
  | n + 1, m => do
    let u ← stepBy c taking.unordered m s
    let some (y, k) := u.members.find? (fun e => !m.members.contains e && e.2.index == 1)
      | return ← launch c s pos n u
    let f ← rowFrame? m (.strand s)
    guard (k.taken && k.origin == s && f.point.pos == pos && (c.code.launchView f.point).permits c.code.judges)
    return (f, u, y, k)

/-- Take only the later child's steps, stopping on its first array
write. Inspect every candidate of the retained outer statement. -/
def untilWrite (c : Started SiteCode) (env : Env) (ordinary : Bool) (y z : StrandId) (k : MemberKey) :
    Nat → Machine SourcePt → ExecutingStatements → Option Bool
  | 0, _, _ => none
  | n + 1, m, tab => do
    let post ← stepBy c env m z
    let arr := Place.binding ([], 0) (binderName "a" [0])
    let some a := (memberStepAccesses m post y).find? (fun a => a.writes && a.place.root == arr.root)
      | return ← untilWrite c env ordinary y z k n post (tab.after y m z)
    let ctx ← c.code.ctxOf? m y
    let pt ← tab.next y m z
    let candidates := (c.code.tells ctx pt).filter fun u => !u.own && u.use.writes
    let choices := m.members.filter fun e => e.2.origin == y
    guard (choices.length == 2 && choices.all (·.2.taken) && choices.contains (z, k))
    let parent ← m.strand? y
    let .joining ids _ _ := parent.mode | none
    guard (ids.contains z && (!ordinary || !races m.trace))
    guard (a.kind == .write && a.place == arr.below (Layout.slotPath 1) &&
      m.standsFor a.place == a.place && !ownRootB y a.place.root && !a.place.root.immutableB)
    return pt.fn == "main" && pt.pos == later && pt.phase == 0 && !candidates.isEmpty &&
      candidates.all fun u => u.place.any fun q => q.fn == "main" && q.here == later

def probe (returns : Bool) : Except String Unit := do
  let c := code returns
  let base := c.code.base
  unless (sourceRejections base.params base.source secondCaseTyping).isEmpty do
    throw "chapter 12 rejected the source"
  let some outer := c.code.sites.find? (fun s => s.fn == "main" && s.first == [1] && s.form == .loop)
    | throw "no derived outer loop"
  let some inner := c.code.sites.find? (fun s =>
      s.fn == "main" && s.first == [1, 0, 0] && s.count == 2 && s.form == .run)
    | throw "no derived inner run"
  unless inner.outer == outer.solo && outer.inner == inner.solo.map (fun w => inner.outer ++ [w]) do
    throw "the loop does not hold this run"
  unless sitePermitted base.params base.source outer && sitePermitted base.params base.source inner do
    throw "the nested permissions did not hold together"
  let some (g, start, y, key) := launch c [] [1] 32 (Machine.start c)
    | throw "missing permitted outer start"
  let some (_, children, z, child) := launch c y [1, 0, 0] 1 start
    | throw "missing permitted inner start"
  if races start.trace then throw "race before inner launch"
  let entries := ((c.code.launchView g.point).member key.index).accesses.filter fun u => !u.own && u.use.writes
  unless !entries.isEmpty && entries.all (fun u => u.place.any fun q => q.fn == "main" && q.here == later) do
    throw "another candidate in the outer view"
  let tab : ExecutingStatements := fun _ => none
  for ordinary in [true, false] do
    let label := if ordinary then "ordinary" else "child alone"
    let env := if ordinary then taking.unordered else taking.unordered.solo
    let some onlyLater := untilWrite c env ordinary y z child 16 children (tab.after y start y)
      | throw s!"{label} has no expected external write before the join"
    unless onlyLater do throw s!"{label} has a different statement or candidate"
  let some arrived := soloProbe c taking.unordered y 32 start | throw "no arrival or cycle identified"
  unless arrived == returns do throw s!"unexpected outer solo arrival result {arrived}"

#eval show IO Unit from do
  for returns in [true, false] do
    let bytes := linesBytes (lines returns)
    let .derived tree _ := judgeRecord .source bytes | throw <| IO.userError "nested stall did not parse"
    unless canonical tree bytes && (giveFailures tree).isEmpty do
      throw <| IO.userError s!"nested stall record failed, rendering={rendering tree}"
    if let .error why := probe returns then
      throw <| IO.userError s!"nested stall, returns={returns}, sites={reprStr (code returns).code.sites}, {why}"

end StatementCover.NestedStall
