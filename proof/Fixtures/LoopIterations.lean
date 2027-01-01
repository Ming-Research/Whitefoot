import Whitefoot.OperandsFollow
import Fixtures.ReadBodyLaunches

/-!
# From one iteration of a launched loop to the next (#2253)

After every iteration of a counted loop that is a site, the starting strand runs
`loopEndRow`, which gives the loop's binder the upper endpoint. The node of that
row says only that the value is computed from the endpoint, so the row itself is
run here.

A run of the iterations in order is to be an execution of the source's
statements. The machine has no step from the end of one iteration to the next:
the next one's frame was made at the launch. The body has three nodes between
them, the update, the header and the launch. `passes` runs one row at each, in
the names of the activation that reached the loop (`Machine.asStatements`):

1. read the upper endpoint and give the binder the next iteration's value;
2. read the binder and the endpoint, and go to the launch;
3. with no event, go to the next iteration's first point.

Each row has to realize its node, and the references valid at each node keep
the offsets their formation read. The store after the third is the one the
machine has where the next iteration begins, but for the private bindings of
the launch. The sites are written by hand, so nothing here says that the
judgment permits them.
-/

namespace Kernel.ReadBodies.LoopIterations

open Kernel Kernel.ReadBodies.Fixtures
open Kernel.Modules.Fixtures.Forms (headText)
open OwnFixture (expectEq expectNone)

local instance iterationTyDecEq : DecidableEq Ty := Ty.decEq

/-! ## The row after all iterations -/

def word (n : Int) : Held := .owned (.int 64 false n)

/-- The binder's value each `loopEndRow` of a run leaves, with the endpoint. -/
def lastValues (txt : String) (site : SourceSite) (change : Row SourcePt → Row SourcePt := id) :
    Except String (List (Option Held × Option Held)) := do
  let some inp := inputsFrom (headText ++ txt) | throw "no inputs"
  let .ok plain := readBodies inp | throw "no plain body"
  let c : SiteCode := ⟨{ source := inp.src, params := plain.params inp.tc inp.prm }, [site]⟩
  let some fn := inp.src.fn? site.fn | throw "no function"
  let some pi := posInfo fn site.first | throw "no loop"
  let mut out := []
  for m in schedule c {} (fun _ _ => 0) 400 (Machine.start c) do
    let some st := m.strand? [] | continue
    let f :: _ := st.frames | continue
    if f.point.pos != site.first || f.point.phase != loopLaunchPhase || (c.siteAt f.point).isSome then continue
    let .ok store _ (.goto q) := execRow st.reach (change (loopEndRow fn f.point f.act)) m.store [] |
      throw "the row does not end"
    unless q == { f.point with phase := 2 } do throw "the row does not go to the header"
    out := out ++ [(store.root? (.binding f.act (loopBinder pi.stmt site.first)),
      m.store.root? (.binding f.act (hiddenName "upper" site.first)))]
  return out

/-- A row whose writes leave a value of their type that is not the one given. -/
def writing (h : Held) : Row SourcePt → Row SourcePt
  | .read p k => .read p fun v => writing h (k v)
  | .write p _ next => .write p h next
  | r => r

def loopAt (p : SPos) : SourceSite := { fn := "main", first := p, count := 1, form := .loop }

def counting : String := withMain "" "let s = 0_u64; for (i in 0_u64 .. 3_u64) { let a = i; }"

/-- The row after the iterations leaves the upper endpoint, and the comparison
tells another value from it. -/
def endFaults (change : Row SourcePt → Row SourcePt := id) : List String :=
  match lastValues counting (loopAt [1]) change with
  | .error why => [why]
  | .ok [(some got, some upper)] =>
    if upper != word 3 then ["another endpoint"] else if got == upper then [] else ["not the upper endpoint"]
  | .ok _ => ["not one end of the loop"]

#eval expectNone "the binder after all iterations" endFaults
#eval expectEq "a last value one too small" (endFaults (writing (word 2))) ["not the upper endpoint"]

/-! ## The three rows between two iterations -/

/-- What a run does in place of the three rows. -/
structure Change where
  /-- The update's event, from the one the body has. -/
  event : Ev Ty → Ev Ty := id
  /-- The value the update writes, from the endpoint's and the next one's. -/
  value : Held → Held → Held := fun _ next => next
  /-- Whether the update goes to the launch at once. -/
  skip : Bool := false

/-- What a strand has still to release, in other names. An activation it
retires is a called function's, which no member's name is exchanged with. -/
def pendingNamed (g : Root → Root) : Pending → Pending
  | .release p walk => .release (p.renamed g) walk
  | .endOfLife o r => .endOfLife o (r.map (Place.renamed g))
  | .drop x => .drop x

/-- A machine in the names of the source's statements, its strands running as
they are: what a strand has still to release is named as its store is. -/
def viewed (c : SiteCode) (m : Machine SourcePt) : Machine SourcePt :=
  let g := viewNames m.running
  { m with store := (m.asStatements c).store
           strands := m.strands.map fun st =>
             { st with frames := st.frames.map (Frame.asStatement g), pending := st.pending.map (pendingNamed g) } }

def launchPrivate : Root → Bool
  | .binding _ n => n.startsWith "%arg."
  | _ => false

/-- The bindings at which two stores differ, but for the private ones of a
launch. -/
def differ (s t : Store) : List String :=
  ((s.roots ++ t.roots).map (·.1)).eraseDups.filterMap fun r =>
    if launchPrivate r || s.root? r == t.root? r then none
    else some s!"{reprStr r}: {reprStr (s.root? r)} / {reprStr (t.root? r)}"

/-- The valuations of a frame after a step: the head's rebound references are
selected, and every other valid one keeps the value of each of its offsets
(`CapturesCarried`). -/
def carried (tc : TypeCells Ty) (rebound : List String) (a : AState Ty) (v v' : Valuation) (s : Store) (act : ActId) :
    Bool :=
  a.holders.all fun g => g.invalid.isSome ||
    if rebound.contains g.name then holderSelected tc v' s act g
    else g.targets.all (fun l => l.syms.all fun i => v' i == v i) &&
      g.dependencies.all fun d => d.selector.syms.all fun i => i.keyed || v' i == v i

/-- Which answers given at a node the judgment of its body, or of a later node,
depends on: those but `apart`, and those to `apart`. Each is found by taking
them all away at that node from an analysis that has every answer. -/
def dependsOn (tc : TypeCells Ty) (prog : OwnProgram Ty) (fn j : Nat) : List String :=
  let whole := fun (pr : Nat → Nat → Query Ty → Bool) =>
    (((prog[fn]?).map fun b => (analyzeBody tc (pr fn) b).pass.ins), (checkOwnership tc pr prog).map (·.rule),
      staticPremises tc pr prog)
  let all : Nat → Nat → Query Ty → Bool := fun _ _ _ => true
  let without := fun (apart : Bool) => whole fun g k q => !(g == fn && k == j && q.isApart == apart)
  (if without false == whole all then [] else [s!"a comparison or bound at node {j}"]) ++
    if without true == whole all then [] else [s!"a separation at node {j}"]

/-- What a program's run shows: how often one iteration went to the next, and
what was wrong. -/
structure Shown where
  passed : Nat := 0
  pendingRows : Nat := 0
  faults : List String := []
  /-- Where the stores differ in an iteration's own activation. -/
  residue : List String := []
  /-- The kinds of answers the judgment uses at the three nodes. -/
  asked : List String := []

def iterationOf (c : SiteCode) (f : Frame SourcePt) : Option MemberAt :=
  f.point.inside.filter fun w => c.iteration w && f.point.caller == some (.member w)

/-- The offsets one iteration's rows capture: those of the statements whose
activation is the one its frame, in the activation `own`, is read in. -/
def offsetsOf (inp : Inputs Ty) (r : ReadBodies Ty) (c : SiteCode) (ms : List (Machine SourcePt)) (own : ActId) :
    Valuation :=
  let held := ms.flatMap fun m =>
    match m.ended, m.strand? [], (viewed c m).strand? [] with
    | none, some st, some vst =>
      match st.pending, st.frames.find? (·.act == own), vst.frames with
      | [], some o, vf :: _ =>
        if vf.act != (o.point.inside.map (·.base)).getD own then []
        else Fixtures.captured inp r c.base.params (viewed c m) vst vf
      | _, _, _ => []
    | _, _, _ => []
  fun i => ((held.find? fun x => x.1.2 == i).map (·.2)).getD 0

/-- The run of a program in order, with what its loops' iterations and rows
show where the statements' names are read. -/
def shows (txt : String) (sites : List SourceSite) (change : Change := {}) : Except String Shown := do
  let some inp := inputsFrom (headText ++ txt) | throw "no inputs"
  let .ok plain := readBodies inp | throw "no plain body"
  let c : SiteCode := ⟨{ source := inp.src, params := plain.params inp.tc inp.prm }, sites⟩
  let .ok r := readLaunched inp c.sites | throw "no launched body"
  let nodes : NodeMap SourcePt Ty := { node := c.nodeOf r, memberEnd := c.memberEndNode r }
  let ms := schedule c {} (fun _ _ => 0) 600 (Machine.start c)
  unless (ms.getLast?.bind (·.ended)).isSome do throw "the run does not end"
  let mut out : Shown := {}
  for (u, v) in ms.zip (ms.drop 1) do
    if u.ended.isSome || v.ended.isSome then continue
    let some st := u.strand? [] | continue
    let f :: _ := st.frames | continue
    let vu := viewed c u
    let vv := viewed c v
    let some vst := vu.strand? [] | throw "no strand"
    let vf :: vrest := vst.frames | throw "no frame"
    let at_ := s!"{f.point.fn} {f.point.pos}/{f.point.phase}"
    -- What a member has still to release goes on in the statements' names.
    if !st.pending.isEmpty && f.point.inside.isSome then
      match stepBy c {} vu [] with
      | none => out := { out with faults := out.faults ++ [s!"{at_}: a release has no step"] }
      | some w =>
        let wrong := (differ w.store vv.store).map fun d => s!"{at_}: release {d}"
        out := { out with pendingRows := out.pendingRows + 1, faults := out.faults ++ wrong }
      continue
    let some w := iterationOf c f | continue
    if (c.memberEnd f.point).isNone then continue
    let some next := ((v.strand? []).bind (·.frames.head?)) | throw "no frame after an iteration"
    let some w' := iterationOf c next | continue
    if w'.region != w.region || next.act == f.act then continue
    let some vnext := ((vv.strand? []).bind (·.frames.head?)) | throw "no frame after an iteration"
    let pos := w.region.dropLast
    let some pi := (inp.src.fn? w.fn).bind (posInfo · pos) | throw "no loop"
    let binder := loopBinder pi.stmt pos
    let base := vf.act
    let some value := vv.store.root? (.binding base binder) | throw "the next iteration has no binder"
    let upper := Place.binding base (hiddenName "upper" pos)
    let some (.owned (.int 64 false hi)) := vu.store.get? upper | throw "no endpoint"
    let .owned (.int 64 false lo) := value | throw "the binder is no word"
    let here := fun (phase : Nat) (caller : Option SiteCaller) => ({ fn := w.fn, pos, phase, caller } : SourcePt)
    let some starter := vrest.find? fun g => g.act == base && (g.point.pos, g.point.phase) == (pos, loopLaunchPhase) |
      throw "no starter below the iterations"
    let outside := starter.point.caller
    let launchAt := here loopLaunchPhase (some (.launch (some (lo, hi)) [] starter.point.inside))
    let update := here loopLaunchPhase outside
    -- An iteration with nothing to execute stands at its end, which is the update.
    let first := if (c.memberEnd next.point).isSome then update else vnext.point
    let some (fn, j) := nodes update | throw "no update node"
    unless nodes.memberEnd f.point == some (fn, j) do throw "an iteration does not end at its update"
    let prog := r.prog.modify fn fun b => { b with nodes := b.nodes.modify j fun n =>
      { n with evs := (n.evs.take 1).map change.event ++ n.evs.drop 1 } }
    let row1 : Row SourcePt := .read upper fun h => .write (Place.binding base binder) (change.value h value)
      (.finish (.goto (if change.skip then launchAt else here 2 outside)))
    let row2 : Row SourcePt := .read (Place.binding base binder) fun i => .read upper fun h =>
      match i, h with
      | .owned (.int 64 false a), .owned (.int 64 false b) =>
        .finish (.goto (if a < b then launchAt else here (leavePhase 1) outside))
      | _, _ => .outside "a counted loop binder that is no u64"
    let row3 : Row SourcePt := .finish (.goto first)
    let rows := if change.skip then [row1, row3] else [row1, row2, row3]
    let old := offsetsOf inp r c ms f.act
    let new := offsetsOf inp r c ms next.act
    let mut store := vu.store.dropActivation f.act
    let mut point := update
    let mut val := old
    let mut bad : List String := []
    for row in rows do
      if !bad.isEmpty then continue
      let g : Frame SourcePt := { starter with point, origin := f.origin }
      let some (fn, j) := nodes point | bad := bad ++ ["no node"]
      out := { out with asked := (out.asked ++ dependsOn inp.tc r.prog fn j).eraseDups }
      let started := (u.counts g.origin).started
      let s := store
      let before := fun n => match execRow st.reach (row.beforeAccess point n) s [] with
        | .ok t _ _ => some t
        | .stuck _ => none
      unless frameRealizes inp.tc val prog nodes Fixtures.inRange fn j s before g [] started
          (execRow st.reach row s []) do bad := bad ++ [s!"the row at {point.pos}/{point.phase} misses its node"]
      match execRow st.reach row s [] with
      | .stuck why => bad := bad ++ [s!"stuck, {why}"]
      | .ok t _ (.goto q) =>
        -- The state at the node reached, with the valuation the machine there has.
        let some (fn', j') := nodes q | bad := bad ++ [s!"no node at {q.pos}/{q.phase}"]
        let some (_, a, _) := nodeAt? inp.tc prog Fixtures.inRange fn' j' | bad := bad ++ ["a node no state reaches"]
        let some b := prog[fn']? | bad := bad ++ ["no body"]
        unless carried inp.tc (reboundAt b j') a val new t base do
          bad := bad ++ [s!"offsets change at {q.pos}/{q.phase}"]
        store := t
        point := q
        val := new
      | .ok .. => bad := bad ++ ["another control"]
    if bad.isEmpty then
      if point != first then bad := [s!"ends at {point.pos}/{point.phase}"]
      let apart := ((store.roots ++ vv.store.roots).map (·.1)).eraseDups.filter fun r =>
        store.root? r != vv.store.root? r
      let members := (v.strands.flatMap (·.frames)).filter (·.point.inside.isSome)
      let inMember := fun (r : Root) => match r with
        | .binding a _ => launchPrivate r || (a != base && members.any (·.act == a))
        | _ => false
      let told := fun (rs : List Root) => rs.map fun r =>
        s!"{at_}: {reprStr r}: {reprStr (store.root? r)} / {reprStr (vv.store.root? r)}"
      bad := bad ++ told (apart.filter (!inMember ·))
      out := { out with residue := out.residue ++ told (apart.filter inMember) }
    if bad.isEmpty then out := { out with passed := out.passed + 1 }
    else out := { out with faults := out.faults ++ bad.map (s!"{at_}: {·}") }
  return out

/-- Programs with their loops, how often one iteration goes to the next and how
many rows release what a member's scope ends. -/
def loops : List (String × String × List SourceSite × Nat) :=
  let run := fun (p : SPos) (n : Nat) => ({ fn := "main", first := p, count := n } : SourceSite)
  let array := "let a = array_filled::<u64, 3>(value: 0_u64); "
  [("a body that ends in a call",
      withMain Fixtures.store "for (i in 0_u64 .. 3_u64) { let a = 1_u64; store(slot: &a, value: 3_u64); }", [loopAt [0]], 2),
   ("a body whose last statement is no call", counting, [loopAt [1]], 2),
   ("an empty body", withMain "" "for (i in 0_u64 .. 3_u64) { }", [loopAt [0]], 2),
   ("an outer reference", withMain "" (array ++ "let r = &a; for (i in 0_u64 .. 3_u64) { set r^[i] = 1_u64; }"),
      [loopAt [2]], 2),
   ("a reference to the iteration's element",
      withMain "" (array ++ "for (i in 0_u64 .. 3_u64) { let r = &a[i]; set r^ = 1_u64; let b = r^; }"),
      [loopAt [1]], 2),
   ("a reference formed before the loop",
      withMain "" (array ++ "let k = 1_u64; let r = &a[k]; for (i in 0_u64 .. 3_u64) { let b = r^; }"),
      [loopAt [3]], 2),
   ("a parallel group in the body", withMain "" "for (i in 0_u64 .. 3_u64) { let a = i; let b = 2_u64; }",
      [loopAt [0], run [0, 0, 0] 2], 2),
   ("a loop in the body", withMain "" "for (i in 0_u64 .. 2_u64) { for (j in 0_u64 .. 3_u64) { let a = j; } }",
      [loopAt [0], loopAt [0, 0, 0]], 5),
   ("a handle the body's scope ends",
      withMain "" "for (i in 0_u64 .. 3_u64) { let h = shared_new::<u64>(value: 1_u64); let a = i; }", [loopAt [0]], 2)]

#eval show IO Unit from do
  for (what, txt, sites, _) in loops do
    match shows txt sites with
    | .error why => IO.println s!"TRIAL {what}: {why}"
    | .ok s =>
      IO.println s!"TRIAL {what}: passed {s.passed}, releases {s.pendingRows}, faults {s.faults}, asked {s.asked}"
      for d in s.residue do IO.println s!"TRIAL   residue {d}"
  let exact : Ev Ty → Ev Ty
    | .init x (.op _ [.use p _]) => .init x (.leaf (.use p .bare))
    | e => e
  for (what, change) in [("the exact endpoint", ({ event := exact } : Change)),
      ("the endpoint written", { value := fun h _ => h }),
      ("the header skipped", { skip := true })] do
    match shows counting [loopAt [1]] change with
    | .error why => IO.println s!"TRIAL {what}: {why}"
    | .ok s => IO.println s!"TRIAL {what}: passed {s.passed}, faults {s.faults}, residue {s.residue}"
  throw (IO.userError "TRIAL done")

end Kernel.ReadBodies.LoopIterations
