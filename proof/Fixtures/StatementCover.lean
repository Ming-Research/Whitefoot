import Fixtures.MemberProbe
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
        alone c forced env y n (L.step c.base.params c.base.source m (.strand y) m') (t.after m m' y) m'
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
      let L' := L.step c.base.params c.base.source m (.strand s) m'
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
    launched c n (L.step c.base.params c.base.source m s m') m'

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

end StatementCover

namespace OrderedCellProbe
open Kernel DerivedSites MemberProbe

def ordered : Env := ({} : Env).inOrder

def nextSite (c : SiteCode) : Nat → Machine SourcePt → Option (Machine SourcePt × Cell)
  | 0, _ => none
  | n+1, m => do
    let st ← m.strand? []
    guard (st.id == [])
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ (.overlap members [cl] _) =>
        guard (f.origin == [] && members.length == 2 && cl.elements.isNone)
        return (m, cl)
      | _ => nextSite c n (← stepBy c ordered m [])
    | _, _, _ => nextSite c n (← stepBy c ordered m [])

def snapshot (f : Frame SourcePt) := (f.point, f.act, f.dests, f.children, f.origin)

def finishOne (c : SiteCode) (rest : List (Frame SourcePt)) :
    Nat → Machine SourcePt → Option (Machine SourcePt)
  | 0, _ => none
  | n+1, m => do
    let st ← m.strand? []
    if st.frames.length ≤ rest.length then
      guard (st.frames.map snapshot == rest.map snapshot)
      return m
    finishOne c rest n (← stepBy c ordered m [])

def checkPair (first second : String) (markFirst : Bool) : IO Unit := do
  let src := mainOf (["  let s = 10_u64;"] ++ times 2 [first] ++ times 2 [second])
  let c := siteCodeOf (codeOf src)
  let some (m, a) := nextSite c fuel (Machine.start c) | throw <| IO.userError "missing first launch"
  let some m₀ := stepBy c ordered m [] | throw <| IO.userError "first launch stuck"
  let some (later, b) := nextSite c fuel m₀ | throw <| IO.userError "missing second launch"
  let some m₁ := stepBy c ordered later [] | throw <| IO.userError "second launch stuck"
  let some st := m₁.strand? [] | throw <| IO.userError "lost strand"
  let g :: rest := st.frames | throw <| IO.userError "lost frames"
  let p := Place.binding ([], 0) (binderName "s" [0])
  unless a.cell == p && b.cell == p && g.origin == [(m.counts []).started + 2] &&
      g.act == (g.origin, 0) && !(m₁.trace.any fun e => g.origin.isPrefixOf e.origin) &&
      m₁.members.contains (g.origin, ⟨[], (m.counts []).sites + 1, 0, false⟩) &&
      !m₀.members.any (fun pair => pair.1 == g.origin) do
    throw <| IO.userError s!"wrong launch {reprStr m₁.members}"
  let isMark := fun (cl : Cell) => match cl.family with
    | .mark v => Held.owned v == MemberProbe.u64V 7
    | _ => false
  let isAdd := fun (cl : Cell) => match cl.family with
    | .op z op => Held.owned z == MemberProbe.u64V 0 && Held.owned (op (.int 64 false 1) z) == MemberProbe.u64V 1
    | _ => false
  unless (if markFirst then isMark a && isAdd b else isAdd a && isMark b) do
    throw <| IO.userError "wrong families"
  for i in [0, 1] do
    let some store := m₁.store.put p (some (MemberProbe.u64V i)) | throw <| IO.userError "put failed"
    let some out := finishOne c rest fuel { m₁ with store } | throw <| IO.userError "return failed"
    unless out.store.get? p == some (MemberProbe.u64V (if markFirst then i + 1 else 7)) do
      throw <| IO.userError "wrong member result"

#eval show IO Unit from do
  checkPair "    set s = 7_u64;" addOne true
  checkPair addOne "    set s = 7_u64;" false
end OrderedCellProbe

namespace CopyStartProbe
open Kernel

def cl : Cell := {
  cell := .binding ([], 0) "a", family := .mark (.int 64 false 7),
  elements := some { steps := [some 0] } }
def dest := copyPlace ([0], 0) 0
def slot : Place := ⟨dest.root, [0, 0]⟩
def good : Store := ({ acts := [([0], 0)] } : Store).setRoot dest.root cl.initialCopy
def wrong : Held := .owned (.agg false 0 (.full (.keyed (.cell 0 .nil (.nil (.map false)))) .nil))
def bad := good.setRoot dest.root (some wrong)
def b : MemberSite Unit := {
  before := {}, starter := { id := [], frames := [] }, frame := { point := (), act := ([], 0), origin := [] }
  entries := [((), [])], cells := [cl], next := (), store := {}, start := { store := good } }

example (T : Place → Owned → Prop) : b.CopyStarts T [0] bad := by
  refine ⟨.inr ⟨fun _ => some wrong, rfl⟩, ?_⟩
  rintro ⟨i, sub, p, f⟩ ⟨c, at_, _, fam, part⟩
  change [cl][i]? = some c at at_
  cases i with
  | succ i => simp at at_
  | zero =>
    have eq : c = cl := (Option.some.inj at_).symm
    subst c
    change f = cl.family at fam
    subst f
    change ∃ n, (decide (0 = n) && true) = true ∧ p = ⟨cl.cell.root, [0]⟩ ∧ sub = [n, 0] at part
    obtain ⟨n, hn, _, rfl⟩ := part
    have h : 0 = n := by simpa using hn
    subst n
    refine ⟨True.intro, .inl ?_, .inr ?_⟩
    · change bad.get? slot = none
      decide +kernel
    · change bad.placeExists slot = true
      decide +kernel

def mark (s : Store) : Bool :=
  let r : StrandReach := { redirect := [(cl.places, dest)] }
  let target : Place := ⟨cl.cell.root, [0]⟩
  match execRow r (.write target (MemberProbe.u64V 7) (.finish (.goto ()))) s [] with
  | .ok t _ _ => t.get? slot == some (MemberProbe.u64V 7)
  | _ => false

#guard good.placeExists slot && bad.placeExists slot && (good.get? slot).isNone && (bad.get? slot).isNone
#guard (good.put slot (some (MemberProbe.u64V 7))).isSome && (bad.put slot (some (MemberProbe.u64V 7))).isNone
#guard mark good && !mark bad
end CopyStartProbe
