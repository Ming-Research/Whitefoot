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
the offsets their formation read. The store after the third is compared with the
one the machine has where the next iteration begins. They differ at two kinds of
bindings:

- those of the iterations' own activations and the launch's private references to
  the starter's bindings, for which the source's statements have no step;
- a reference variable the finished iteration declared. No edge releases one, so
  it stays in the store after its scope, in a run of the source too, until it is
  declared again. The machine drops it with the iteration's activation. The
  state at the update does not have it in scope.

The judgment of these programs asks nothing at the three nodes. The sites are written by hand, so
nothing here says that the judgment permits them.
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

/-- The kinds of answers given at a node on which the judgment of the program
depends. Each is found by taking all of the kind away at that node from an
analysis that has every answer, and from one that has the one kind alone. -/
def dependsOn (tc : TypeCells Ty) (prog : OwnProgram Ty) (fn j : Nat) : List String :=
  let whole := fun (pr : Nat → Nat → Query Ty → Bool) =>
    (((prog[fn]?).map fun b => (analyzeBody tc (pr fn) b).pass.ins), (checkOwnership tc pr prog).map (·.rule),
      staticPremises tc pr prog)
  let uses := fun (apart : Bool) =>
    [fun (_ : Query Ty) => true, fun q => q.isApart == apart].any fun given =>
      whole (fun _ _ => given) != whole fun g k q => given q && !(g == fn && k == j && q.isApart == apart)
  (if uses false then ["a comparison or bound"] else []) ++ if uses true then ["a separation"] else []

/-- The kinds the judgment depends on at some node of a function, for a control. -/
def dependsSomewhere (txt fn : String) : List String :=
  match (inputsFrom (headText ++ txt)).bind fun inp => (readBodies inp).toOption.map (inp, ·) with
  | none => ["no body"]
  | some (inp, r) => match r.nodeAt fn ([0], 0) with
    | none => ["no node"]
    | some (fn, _) =>
      let all := List.range ((r.prog[fn]?).elim 0 (·.nodes.length))
      (all.flatMap (dependsOn inp.tc r.prog fn)).eraseDups

/-- What a program's run shows: how often one iteration went to the next, and
what was wrong. -/
structure Shown where
  passed : Nat := 0
  pendingRows : Nat := 0
  faults : List String := []
  /-- How many references a finished iteration declared stay in the store. -/
  stale : Nat := 0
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
    let some (_, atUpdate, _) := nodeAt? inp.tc prog Fixtures.inRange fn j | throw "no state reaches the update"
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
      let left := fun (r : Root) => match r with
        | .binding a x => a == base && !atUpdate.scope.contains x && (vv.store.root? r).isNone &&
            ((store.root? r).bind Held.targets).isSome
        | _ => false
      bad := bad ++ (apart.filter fun r => !inMember r && !left r).map fun r =>
        s!"{reprStr r}: {reprStr (store.root? r)} / {reprStr (vv.store.root? r)}"
      out := { out with stale := out.stale + (apart.filter left).length }
    if bad.isEmpty then out := { out with passed := out.passed + 1 }
    else out := { out with faults := out.faults ++ bad.map (s!"{at_}: {·}") }
  return out

/-- A program with its loops, how often one iteration goes to the next, how many
rows release what a member's scope ends, and how many references stay. -/
structure Case where
  what : String
  text : String
  sites : List SourceSite
  passed : Nat := 2
  releases : Nat := 3
  stale : Nat := 0

def loops : List Case :=
  let run := fun (p : SPos) (n : Nat) => ({ fn := "main", first := p, count := n } : SourceSite)
  let array := "let a = array_filled::<u64, 3>(value: 0_u64); "
  [{ what := "a body that ends in a call", sites := [loopAt [0]], releases := 6
     text := withMain Fixtures.store "for (i in 0_u64 .. 3_u64) { let a = 1_u64; store(slot: &a, value: 3_u64); }" },
   { what := "a body whose last statement is no call", sites := [loopAt [1]], text := counting },
   { what := "an empty body", sites := [loopAt [0]], releases := 0
     text := withMain "" "for (i in 0_u64 .. 3_u64) { }" },
   { what := "an outer reference", sites := [loopAt [2]]
     text := withMain "" (array ++ "let r = &a; for (i in 0_u64 .. 3_u64) { set r^[i] = 1_u64; }") },
   { what := "a reference to the iteration's element", sites := [loopAt [1]], releases := 6, stale := 2
     text := withMain "" (array ++ "for (i in 0_u64 .. 3_u64) { let r = &a[i]; set r^ = 1_u64; let b = r^; }") },
   { what := "a reference formed before the loop", sites := [loopAt [3]]
     text := withMain "" (array ++ "let k = 1_u64; let r = &a[k]; for (i in 0_u64 .. 3_u64) { let b = r^; }") },
   { what := "a parallel group in the body", sites := [loopAt [0], run [0, 0, 0] 2], releases := 6
     text := withMain "" "for (i in 0_u64 .. 3_u64) { let a = i; let b = 2_u64; }" },
   { what := "a loop in the body", sites := [loopAt [0], loopAt [0, 0, 0]], passed := 5, releases := 12
     text := withMain "" "for (i in 0_u64 .. 2_u64) { for (j in 0_u64 .. 3_u64) { let a = j; } }" },
   { what := "a handle the body's scope ends", sites := [loopAt [0]], releases := 12
     text := withMain "" "for (i in 0_u64 .. 3_u64) { let h = shared_new::<u64>(value: 1_u64); let a = i; }" }]

#eval expectNone "the way from one iteration to the next" <| loops.flatMap fun c =>
  match shows c.text c.sites with
  | .error why => [s!"{c.what}: {why}"]
  | .ok s => (s.faults ++ s.asked.map (s!"the judgment asks {·}")).map (s!"{c.what}: {·}") ++
      if (s.passed, s.pendingRows, s.stale) == (c.passed, c.releases, c.stale) then []
      else [s!"{c.what}: passed {s.passed}, releases {s.pendingRows}, references left {s.stale}"]

/-! ## The references a finished iteration leaves

The machine drops a reference with the iteration's activation, and a run of the
source's statements keeps it. Such a run is followed here step by step: each
step of the machine at a row of the source is taken by the interpreter from the
machine in the statements' names with the references left added to its store. It
has to reach the next machine in those names with the same references left, but
for those bound again, and to end the scopes of the same bindings.

Such a run has its own lists, and its steps need nothing but them. It is taken
on from step to step beside the other, and after each step holds the same in
another order: a step binds at the front of the store's list, so a reference
stays before the bindings older than the loop. -/

/-- The bindings finished iterations left: the references, and the names of
those whose scope has ended. -/
structure Left where
  roots : List (Root × Held) := []
  ended : List Root := []

/-- A machine in the statements' names, with what finished iterations left. -/
def Left.add (l : Left) (c : SiteCode) (m : Machine SourcePt) : Machine SourcePt :=
  let v := viewed c m
  { v with store := { v.store with roots := v.store.roots ++ l.roots }
           endedBindings := m.endedBindings.map (viewNames m.running) ++ l.ended }

/-- What is left after a step: a binding the machine has again is no longer left,
and none outlives its activation. -/
def Left.after (l : Left) (now : Store) : Left :=
  let stays := fun (r : Root) => (now.root? r).isNone && now.rootExists r
  ⟨l.roots.filter fun x => stays x.1, l.ended.filter stays⟩

/-- The run's own lists, `own`, where the machine has taken a step the source
has no row for: what is there stays in its place, and what is new comes before
it. -/
def Left.place (l : Left) (c : SiteCode) (v : Machine SourcePt) (own : Left) : Left :=
  let m := l.add c v
  ⟨(m.store.roots.filter fun x => !own.roots.any (·.1 == x.1)) ++
      own.roots.filterMap fun x => m.store.roots.find? (·.1 == x.1),
    (m.endedBindings.filter fun r => !own.ended.contains r) ++ own.ended.filter m.endedBindings.contains⟩

/-- The activations of the members that run. In the statements' names they hold
what the exchange of names moved out of the way, which no run of the statements
has there and which takes another name when a member ends. -/
def memberActs (m : Machine SourcePt) : List ActId :=
  ((m.strands.flatMap (·.frames)).filter (·.point.inside.isSome)).map (·.act)

/-- The names the run's own lists would lose by `Left.place` though their
activation goes on and is no member's, `members`. -/
def Left.lost (l : Left) (c : SiteCode) (v : Machine SourcePt) (own : Left) (members : List ActId) : List String :=
  let m := l.add c v
  let moved := fun (r : Root) => match r with
    | .binding a _ => members.contains a
    | _ => false
  let here := fun (r : Root) => !launchPrivate r && !moved r && m.store.rootExists r && (m.store.root? r).isNone
  ((own.roots.map (·.1)).filter here).map (s!"{reprStr ·} is lost") ++
    (own.ended.filter fun r => here r && !m.endedBindings.contains r).map (s!"the end of {reprStr ·} is lost")

/-- What the run's own lists have and the machine with what is left has not, or
the other way round, in any order. -/
def Left.apart (l : Left) (c : SiteCode) (v : Machine SourcePt) (own : Left) : List String :=
  let m := l.add c v
  let public_ := fun (xs : List (Root × Held)) => xs.filter fun x => !launchPrivate x.1
  let ended := fun (rs : List Root) => (rs.filter fun r => !launchPrivate r).eraseDups
  (if (public_ own.roots).isPerm (public_ m.store.roots) then []
    else "the run's own store holds otherwise" :: differ { roots := own.roots } { roots := m.store.roots }) ++
    if (ended own.ended).isPerm (ended m.endedBindings) then []
    else [s!"the run's own ended names {reprStr (ended own.ended)} / {reprStr (ended m.endedBindings)}"]

def scopesEnded (g : Root → Root) (es : List EvKind) : List (List Root) :=
  es.filterMap fun | .scopeEnd rs => some (rs.map g) | _ => none

/-- What a check of the references left does otherwise, for its controls. -/
structure Keeping where
  /-- Whether the references stay. -/
  keep : Bool := true
  /-- Whether the end of their scopes is known. -/
  ends : Bool := true
  /-- Whether the ends of the scopes of the owners are known. -/
  owners : Bool := true

/-- How many steps were compared, how many of them ended an activation with a
reference left in it, how many bound one again, whether the first iteration that
left a reference left the run's own store as the list with the references last,
and what was wrong. -/
structure Kept where
  steps : Nat := 0
  activations : Nat := 0
  again : Nat := 0
  first : Option Bool := none
  faults : List String := []

def keeps (txt : String) (sites : List SourceSite) (how : Keeping := {}) : Except String Kept := do
  let some inp := inputsFrom (headText ++ txt) | throw "no inputs"
  let .ok plain := readBodies inp | throw "no plain body"
  let c : SiteCode := ⟨{ source := inp.src, params := plain.params inp.tc inp.prm }, sites⟩
  let ms := schedule c {} (fun _ _ => 0) 900 (Machine.start c)
  unless (ms.getLast?.bind (·.ended)).isSome do throw "the run does not end"
  let mut out : Kept := {}
  let mut left : Left := {}
  let mut own : Left := match ms.head? with
    | some m => ⟨(viewed c m).store.roots, m.endedBindings.map (viewNames m.running)⟩
    | none => {}
  for (u, v) in ms.zip (ms.drop 1) do
    let some f := (u.strand? []).bind (·.frames.head?) | own := left.place c v own
    let vu := viewed c u
    let vv := viewed c v
    let at_ := s!"{f.point.fn} {f.point.pos}/{f.point.phase}"
    -- What the iteration has still to release at its end, a run of the statements releases too.
    let ends := (c.memberEnd f.point).isSome && ((u.strand? []).map (·.pending.isEmpty)).getD false
    let launches := f.point.caller matches some (.launch ..)
    let members := memberActs u ++ memberActs v
    if ends then
      let some w := f.point.inside | throw "an end outside a member"
      let gone := vu.store.roots.filter fun x => x.2.targets.isSome && !launchPrivate x.1 &&
        (vv.store.root? x.1).isNone && (match x.1 with | .binding a _ => a == w.base | _ => false)
      let here := v.endedBindings.map (viewNames v.running)
      let all := (u.endedBindings.map (viewNames u.running)).filter fun r =>
        !here.contains r && (vv.store.root? r).isNone && (match r with | .binding a _ => a == w.base | _ => false)
      let over := all.filter fun r => gone.any (·.1 == r)
      let over := if how.owners then all else over
      left := left.after vv.store
      left := ⟨(if how.keep then gone else []) ++ left.roots, (if how.ends then over else []) ++ left.ended⟩
      out := { out with faults := out.faults ++ (left.lost c v own members).map (s!"{at_}: {·}") }
      own := left.place c v own
      if out.first.isNone && !left.roots.isEmpty then
        out := { out with first := some (own.roots == (left.add c v).store.roots) }
      if gone.any fun x => !over.contains x.1 then
        out := { out with faults := out.faults ++ [s!"{at_}: a reference leaves before its scope ends"] }
    else if launches then
      out := { out with faults := out.faults ++ (left.lost c v own members).map (s!"{at_}: {·}") }
      own := left.place c v own
    else
      let some w := stepBy c {} (left.add c u) [] |
        out := { out with faults := out.faults ++ [s!"{at_}: no step"] }
      let left₀ := left
      let next := left.after vv.store
      let apart := differ w.store { vv.store with roots := vv.store.roots ++ next.roots }
      let said := scopesEnded (viewNames u.running) ((v.trace.toList.drop u.trace.size).map (·.kind))
      let says := scopesEnded id ((w.trace.toList.drop u.trace.size).map (·.kind))
      let wrong := apart ++ if said == says then [] else [s!"scopes ended {reprStr says} / {reprStr said}"]
      let over := left.roots.any fun x => !vv.store.rootExists x.1
      let again := left.roots.any fun x => (vv.store.root? x.1).isSome
      -- No step leaves without a value a name it bound again.
      let bound := (v.trace.toList.drop u.trace.size).filterMap fun e => match e.kind with
        | .refBind r _ _ => some (viewNames u.running r)
        | .access a =>
          if a.kind == .write && a.place.path.isEmpty then some (viewNames u.running a.place.root) else none
        | _ => none
      let back := next.roots.filter fun x => bound.contains x.1
      out := { out with
               steps := out.steps + 1, activations := out.activations + over.toNat, again := out.again + again.toNat
               faults := out.faults ++ wrong.map (s!"{at_}: {·}") ++
                 back.map fun x => s!"{at_}: {reprStr x.1} is bound and left" }
      left := next
      -- The run's own machine takes the same step from its own lists.
      let before := left₀.add c u
      let before := { before with store := { before.store with roots := own.roots }, endedBindings := own.ended }
      match stepBy c {} before [] with
      | none => out := { out with faults := out.faults ++ [s!"{at_}: no step of the run's own"] }
      | some o =>
        let ends := scopesEnded id ((o.trace.toList.drop u.trace.size).map (·.kind))
        own := ⟨o.store.roots, o.endedBindings⟩
        let same := ends.length == said.length && (ends.zip said).all fun (a, b) => a.isPerm b
        out := { out with faults := out.faults ++ (left.apart c v own ++
          if same then [] else ["the run ends other scopes"]).map (s!"{at_}: {·}") }
    -- Nothing left is the target of a reference the machine holds.
    for x in vv.store.roots do
      for t in (x.2.targets).getD [] do
        if left.roots.any (·.1 == t.root) then
          out := { out with faults := out.faults ++ [s!"{at_}: {reprStr x.1} refers to a reference left"] }
  return out

def inF (body : String) : String :=
  withMain (Fixtures.store ++ " fn take(h: Shared<u64>) -> result: unit pure { return unit; } " ++
    "fn f() -> result: u64 pure { let a = array_filled::<u64, 3>(value: 0_u64); " ++ body ++ " return 1_u64; }")
    "let x = f();"

def keptLoops : List (String × String × List SourceSite) :=
  let site := fun (p : SPos) => ({ fn := "f", first := p, count := 1, form := .loop } : SourceSite)
  [("a reference to the iteration's element",
      inF "for (i in 0_u64 .. 3_u64) { let r = &a[i]; set r^ = 1_u64; let b = r^; }", [site [1]]),
   ("a reference one iteration alone forms",
      inF "for (i in 0_u64 .. 3_u64) { if i < 1_u64 { let r = &a[i]; set r^ = 1_u64; } let b = i; }", [site [1]]),
   -- The spelling of an ended scope names a handle, which its call takes away.
   ("a name used again for an owner", inF ("for (i in 0_u64 .. 3_u64) { " ++
      "if i < 1_u64 { let r = &a[i]; set r^ = 1_u64; } " ++
      "else { let r = shared_new::<u64>(value: 1_u64); take(h: move r); } let b = i; } " ++
      "let r = shared_new::<u64>(value: 2_u64); take(h: move r);"), [site [1]]),
   ("a reference in each of two loops", inF ("for (i in 0_u64 .. 2_u64) { let r = &a[i]; for (j in 0_u64 .. 2_u64) " ++
      "{ let q = &a[j]; let b = q^; } let d = r^; }"), [site [1], site [1, 0, 1]])]

def keptFaults (how : Keeping := {}) : List String :=
  keptLoops.flatMap fun (what, txt, sites) => match keeps txt sites how with
    | .error why => [s!"{what}: {why}"]
    | .ok k => (k.faults ++ (if k.activations == 1 then [] else [s!"{k.activations} activations end with one left"]) ++
        if k.steps == 0 || (k.again == 0 && what != "a reference one iteration alone forms" &&
          what != "a name used again for an owner") then [s!"{k.steps} steps, {k.again} bound again"] else []).map
        (s!"{what}: {·}")

#eval expectNone "the references finished iterations leave" keptFaults
-- The control: an activation that ends would end a scope a second time.
#eval expectEq "the ends of the scopes forgotten" (keptFaults { ends := false }).isEmpty false
-- The names of the owners whose scope ended stay in the run as well.
#eval expectEq "the ends of the owners' scopes forgotten" (keptFaults { owners := false }).isEmpty false
-- The run's own store is not the list with the references put last: after the
-- first iteration that leaves one the two differ in order alone.
#eval expectEq "whether the run's own store is the list with the references last"
  (keptLoops.map fun (_, txt, sites) => match keeps txt sites with | .ok k => k.first | .error _ => none)
  (keptLoops.map fun _ => some false)

/-! ## Controls -/

/-- What stops each of the two ways between three iterations under a change. -/
def stopped (change : Change) : List String :=
  match shows counting [loopAt [1]] change with
  | .error why => [why]
  | .ok s => if s.passed == 0 then s.faults.eraseDups else ["an iteration goes to the next"]

/-- The update's event as it was on main: the exact endpoint. -/
def exact : Ev Ty → Ev Ty
  | .init x (.op _ [.use p _]) => .init x (.leaf (.use p .bare))
  | e => e

#eval expectEq "the event naming the exact endpoint" (stopped { event := exact })
  ["main [1, 0]/10: the row at [1]/19 misses its node"]
-- The header then leaves the loop.
#eval expectEq "the endpoint written between iterations" (stopped { value := fun h _ => h })
  ["main [1, 0]/10: the row at [1]/21 misses its node"]
#eval expectEq "the header skipped" (stopped { skip := true })
  ["main [1, 0]/10: the row at [1]/19 misses its node"]

-- Two elements passed apart compare their offsets, and two references passed on
-- are separate by an answer alone.
def both : String := "fn both(p: &u64, q: &u64) -> result: unit writes(p), writes(q) " ++
  "{ set p^ = 1_u64; set q^ = 2_u64; return unit; } "

def passed : String := "fn pass(p: &u64, q: &u64) -> result: unit writes(p), writes(q) " ++
  "{ both(p: p, q: q); return unit; } "

#eval expectEq "the answers two elements passed together use"
  (dependsSomewhere (withMain both ("let a = array_filled::<u64, 3>(value: 0_u64); let i = 0_u64; let k = 1_u64; " ++
    "both(p: &a[i], q: &a[k]);")) "main") ["a comparison or bound"]
#eval expectEq "the answers two references passed on use"
  (dependsSomewhere (withMain (both ++ passed) "let a = 0_u64; let b = 1_u64; pass(p: &a, q: &b);") "pass")
  ["a separation"]

end Kernel.ReadBodies.LoopIterations
