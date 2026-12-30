import Fixtures.ReadBodyRows
import Whitefoot.MemberSelections
import Whitefoot.MemberRowsProof
import Whitefoot.RowStops
import Fixtures.MemberProbe
import Whitefoot.ReadBodies.Launches

/-!
# The launches of small programs against their bodies

Each program is read with the launches of its sites, and run in both ways an implementation may take: its members one after
another, and overlapped. At every point the run is at, the row goes on along an
edge of the body or at a member's end, members stay at their own points, and
the launch, the members and where the starter goes on follow one another.
-/

namespace Kernel.ReadBodies.Fixtures

open Kernel
open Kernel.Modules.Fixtures.Forms (headText)
open OwnFixture (expectEq expectNone)

local instance launchTyDecEq : DecidableEq Ty := Ty.decEq

/-- The machines of one schedule: at each step the next that `pick` takes. -/
def schedule (c : SiteCode) (env : Env) (pick : Nat → Nat → Nat) :
    Nat → Machine SourcePt → List (Machine SourcePt)
  | 0, _ => []
  | n + 1, m =>
    let ms := nextMachines c env m
    match ms[pick n ms.length]? with
    | some m' => m :: schedule c env pick n m'
    | none => [m]

/-- What a check asks of a point: its node, whether members execute at it or end
there, and the node after the statement of its member. -/
structure Placed where
  nodeOf : SourcePt → Option (Nat × Nat)
  inMember : SourcePt → Option String
  memberEnd : SourcePt → Option String
  memberEndNode : SourcePt → Option (Nat × Nat)
  after : SourcePt → Option (Nat × Nat)

def placed (c : SiteCode) (r : ReadBodies Ty) : Placed :=
  { nodeOf := c.nodeOf r, inMember := c.inMember r, memberEnd := c.memberEnd, memberEndNode := c.memberEndNode r
    after := c.afterNode r }

/-- The nodes an edge leads to from a node. -/
def edges (r : ReadBodies Ty) (n : Nat × Nat) : List (Nat × Nat) :=
  (((r.prog[n.1]?).bind (·.nodes[n.2]?)).elim [] fun d => d.succ ++ d.back.toList).map (n.1, ·)

/-- The extra edge of chapter 9, from the launch to the starter's
continuation. Chapter 7 has only the edge into the members. -/
def starterEdge (c : SiteCode) (r : ReadBodies Ty) (s : SourceSite) : Option ((Nat × Nat) × (Nat × Nat)) := do
  let ph := if s.form == .run then runLaunchPoint else loopLaunchPhase
  let launch ← r.nodeAt s.fn (s.first, ph)
  let past ← match s.form with
    | .run => do
      let last ← s.positions.getLast?
      c.afterNode r (s.entry ([], 0) last)
    | _ => do
      let update ← r.nodeAt s.fn (s.first, 3)
      let f ← c.base.source.fn? s.fn
      let pi ← posInfo f s.first
      let node ← (r.prog[update.1]?).bind (·.nodes[update.2]?)
      let binder : RPlace Ty := wholeOf (loopBinder pi.stmt s.first)
      let upper : RPlace Ty := wholeOf (hiddenName "upper" s.first)
      guard (node.evs.head? == some (.assign binder (.leaf (.use upper .bare))))
      pure update
  return (launch, past)

/-- Only the structural fields used by numbered and reachableVertices.
These fixtures have no supplied definitions. The call reader supplies
the full chapter 9 view separately. -/
def callGraph (c : SiteCode) (r : ReadBodies Ty) (fn : Nat) : BodyView Ty :=
  let extra := c.sites.filterMap (starterEdge c r)
  let size := (r.prog[fn]?).elim 0 (·.nodes.length)
  let succ := fun j => ((edges r (fn, j)) ++ (extra.lookup (fn, j)).toList).map (·.2)
  { nodes := [], statements := [], entry := 0, normalExit := size, returnSink := size + 1,
    vertices := size + 2, succ, contributes := fun _ => [] }

/-- The code starts at the entry of main. Every source function enters
at its own first node, outside any member. -/
def entryFaults (c : SiteCode) (r : ReadBodies Ty) (p : Placed) : List String :=
  let start := (c.base.source.fn? "main").map entryOf
  (if start == some (Code.entry c) then [] else ["wrong code entry"]) ++
  (if c.sites.all fun s => (starterEdge c r s).any fun (a, b) =>
      a.1 == b.1 && (r.prog[a.1]?).any fun f => a.2 < f.nodes.length && b.2 < f.nodes.length
    then [] else ["missing starter edge"]) ++
  c.base.source.fns.flatMap fun f =>
    let e := entryOf f
    let outside := (p.inMember e).isNone && (p.memberEnd e).isNone
    (if outside then [] else ["an entry classified as a member"]) ++
    match r.parts.findIdx? (·.1 == f.name) with
    | none => ["missing function"]
    | some fn =>
      let graph := callGraph c r fn
      (if p.nodeOf e == some (fn, graph.entry) then [] else ["wrong function entry"]) ++
      (if graph.numbered && (r.prog[fn]?).any fun b => !b.nodes.isEmpty && b.edgesFormed then []
       else ["unnumbered body"])

/-- Whether the members of a launch follow it: the launch leads to the first of
a run, the end of each to the next, and the end of the last to where the
starter goes on. Each iteration of a loop starts where the launch leads, or
has nothing to execute. -/
def follows (p : Placed) (r : ReadBodies Ty) (form : SiteForm) (n : Nat × Nat) (ms : List SourcePt)
    (next : SourcePt) : Bool :=
  match form with
  | .run =>
    let starts := ms.map p.nodeOf ++ [p.nodeOf next]
    (starts.head?.bind id).any (edges r n).contains && ms.map p.after == starts.drop 1
  | _ => ms.all fun m => ((p.nodeOf m).or (p.memberEndNode m)).any (edges r n).contains

/-- What is wrong at the point a strand is at, of what `MembersRealized` and
`ControlCellsStructural` ask of it. -/
def faultsAt (c : SiteCode) (r : ReadBodies Ty) (p : Placed) (m : Machine SourcePt) (st : Strand SourcePt)
    (f : Frame SourcePt) : List String :=
  let pt := f.point
  match p.memberEnd pt with
  | some fn =>
    (if fn == pt.fn then [] else ["an end of another function"]) ++
    (if (p.inMember pt).isNone then [] else ["an end classified inside its member"]) ++
    (if (p.nodeOf pt).isNone then [] else ["a member's end at a node"]) ++
    match Code.rowAt c pt f.act with
    | .finish (.ret []) => []
    | _ => ["a member's end that does more than return"]
  | none =>
    match p.nodeOf pt with
    | none => ["no node"]
    | some n =>
      let inside := p.inMember pt == some pt.fn
      let member := fun q => p.inMember q == some pt.fn || p.memberEnd q == some pt.fn
      let outside := fun q => (p.inMember q).isNone && (p.memberEnd q).isNone
      let graph := callGraph c r n.1
      let reachable := reachableVertices graph
      let localNode := fun q => (p.nodeOf q).any fun k => k.1 == n.1 && reachable.contains k.2
      (if (r.parts[n.1]?).map (·.1) == some pt.fn &&
          (r.prog[n.1]?).any (fun b => n.2 < b.nodes.length) then [] else ["a node of another function"]) ++
      (if inside || outside pt then [] else ["a member of another function"]) ++
      match execRow st.reach (Code.rowAt c pt f.act) m.store [] with
      | .stuck why => [s!"stuck, {why}"]
      | .ok _ _ ctl =>
        let launch := match ctl, c.siteAt pt with
          | .overlap ms _ next, some s =>
            (if ((r.prog[n.1]?).bind (·.nodes[n.2]?)).any (·.evs.isEmpty) then [] else ["a launch with events"]) ++
            (if (edges r n).length == 1 then [] else ["a launch with other edges"]) ++
            (if ms.all fun x => member x.1 then [] else ["a member that starts at no member's point"]) ++
            (if ms.all fun x => localNode x.1 || p.memberEnd x.1 == some pt.fn then []
             else ["an unreachable member entry"]) ++
            (if (starterEdge c r s) == (p.nodeOf next).map (n, ·) then [] else ["wrong starter successor"]) ++
            (if follows p r s.form n (ms.map (·.1)) next then [] else ["members that do not follow the launch"])
          | .overlap .., none => ["a launch with no site"]
          | _, _ => []
        launch ++ (if inside && ctl.leaves then ["a member leaves its activation"] else []) ++
        ctl.continuations.flatMap fun q =>
          (if p.memberEnd q == some pt.fn ||
              (p.nodeOf q).any (fun k => k.1 == n.1 && (graph.succ n.2).contains k.2) then []
           else ["missing call graph successor"]) ++
          (match ctl with
            | .overlap .. => if (p.nodeOf q).isSome then [] else ["no node past the members"]
            | _ => match p.memberEnd q with
              | some _ => if (p.memberEndNode q).any (edges r n).contains then [] else ["a member's end off the body"]
              | none => if (p.nodeOf q).any (edges r n).contains then [] else [s!"an edge the body has not, to {q.pos} {q.phase}"]) ++
          (if (if inside then member q else outside q) then [] else ["a step in or out of a member"])

def schedules : List (Env × (Nat → Nat → Nat)) :=
  [({}, fun _ _ => 0), (MemberProbe.taking, fun _ _ => 0), (MemberProbe.taking, fun _ k => k - 1)]

/-- What reading, judging and running a program with the sites derived for it,
or those written `byHand`, shows, where its sites are the `listed` ones. `change`
changes what a point is taken for. -/
def launchDifferences (whole : String) (listed : List (String × DerivedSites.Listed))
    (change : SiteCode → ReadBodies Ty → Placed → Placed := fun _ _ p => p)
    (byHand : Option (List SourceSite) := none) : List String :=
  match inputsFrom (headText ++ whole) with
  | none => ["no program"]
  | some inp =>
    match readBodies inp with
    | .error us => [showUnread us]
    | .ok plain =>
      let base : SourceCodeK := { source := inp.src, params := plain.params inp.tc inp.prm }
      let c : SiteCode := (byHand.map fun sites => ⟨base, sites⟩).getD (siteCodeOf base)
      let got := c.sites.map fun s => (s.fn, s.first, s.count, s.form)
      (if got == listed then [] else [s!"the sites {reprStr got}"]) ++
      match readLaunched inp c.sites with
      | .error us => [showUnread us]
      | .ok r =>
        let p := change c r (placed c r)
        entryFaults c r p ++
        (if staticPremises inp.tc inRange r.prog then [] else
          ["the static premises: " ++ toString (unformed inp.tc r.prog ++
            (checkOwnership inp.tc inRange r.prog).map (·.rule))]) ++
        schedules.flatMap fun (env, pick) =>
          let ms := schedule c env pick 900 (Machine.start c)
          (ms.flatMap fun m => if m.ended.isSome then [] else m.strands.flatMap fun st =>
            match st.mode, st.pending, st.frames with
            | .run, [], f :: _ => (faultsAt c r p m st f).map fun why =>
                s!"{f.point.fn} {f.point.pos} {f.point.phase}: {why}"
            | _, _, _ => []).eraseDups ++
          if (ms.getLast?.bind (·.ended)).isSome then [] else ["the run does not end"]

def store : String :=
  "fn store(slot: &u64, value: u64) -> result: unit writes(slot) { set slot^ = value; return unit; }"

/-- Programs with their sites. -/
def launched : List (String × String × List (String × DerivedSites.Listed)) := [
  ("two calls", withMain store ("let left = 0_u64; let right = 0_u64; store(slot: &left, value: 3_u64); " ++
      "store(slot: &right, value: 5_u64); let sum = left +wrap right;"),
    [("main", [0], 2, .run), ("main", [2], 2, .run)]),
  ("a run that begins a loop's body", withMain store ("let left = 0_u64; let right = 0_u64; " ++
      "loop { store(slot: &left, value: 3_u64); store(slot: &right, value: 5_u64); if left == 3_u64 { break; } }"),
    [("main", [0], 2, .run), ("main", [2, 0, 0], 2, .run)]),
  ("a run at the end of its block", withMain store ("let left = 0_u64; " ++
      "if left == 0_u64 { let k = 1_u64; store(slot: &left, value: k); } if left == 1_u64 { let a = 1_u64; let b = 2_u64; }"),
    [("main", [2, 0, 0], 2, .run)]),
  ("a counted loop", withMain "" ("let s = 0_u64; for (i in 0_u64 .. 3_u64) { set s = s +wrap i; }"),
    [("main", [1], 1, .loop)]),
  ("a run in a member", withMain "" "for (i in 0_u64 .. 2_u64) { let a = 1_u64; let b = 2_u64; }",
    [("main", [0], 1, .loop), ("main", [0, 0, 0], 2, .run)]),
  ("an empty loop", withMain "" "for (i in 0_u64 .. 2_u64) { }", [("main", [0], 1, .loop)]),
  ("a run that uses outer references", withMain "" ("let left = 0_u64; let right = 0_u64; let r = &left; let q = &right; " ++
      "set r^ = 3_u64; set q^ = 5_u64; let sum = left +wrap right;"),
    [("main", [0], 2, .run), ("main", [4], 2, .run)]),
  ("a loop that uses an outer reference", withMain "" ("let a = array_filled::<u64, 4>(value: 0_u64); let r = &a; " ++
      "for (i in 0_u64 .. 4_u64) { set r^[i] = 1_u64; }"),
    [("main", [2], 1, .loop)])]

#eval expectNone "launches that differ from the bodies read with them" <| launched.flatMap fun (what, text, sites) =>
  (launchDifferences text sites).map fun d => s!"{what}: {d}\n"

/-! ## A site written by hand

The judgment derives no site for two calls that each take an owner, so theirs is
given. Chapter 7 accepts the body with the launch: each owner is gone in its own
member. With chapter 9's edge from the launch past the members, one way to the
statement after them has the owners still, and [LIV-1] rejects it. -/

def takers : String := withMain "fn take(h: Shared<u64>) -> result: unit pure { return unit; }"
  ("let a = shared_new::<u64>(value: 1_u64); let b = shared_new::<u64>(value: 2_u64); " ++
    "take(h: move a); take(h: move b);")

def takerSites : List SourceSite := [{ fn := "main", first := [2], count := 2 }]

#eval expectNone "members that take owners" (launchDifferences takers [("main", [2], 2, .run)] (byHand := some takerSites))

/-- The rules that reject the takers where the launch has an edge to the node
after the last member as well. -/
def pastTheGroup : List String :=
  match inputsFrom (headText ++ takers) with
  | none => ["no program"]
  | some inp =>
    match readLaunched inp takerSites with
    | .error us => [showUnread us]
    | .ok r =>
      match r.nodeAt "main" ([2], runLaunchPoint), r.nodeAt "main" ([4], 0) with
      | some (fn, launch), some (_, past) =>
        let prog := r.prog.modify fn fun b =>
          { b with nodes := b.nodes.modify launch fun n => { n with succ := n.succ ++ [past] } }
        ((checkOwnership inp.tc inRange prog).map (·.rule)).eraseDups
      | _, _ => ["no node"]

#eval expectEq "the rule that rejects an edge past the members" pastTheGroup ["LIV-1"]

/-! ## Controls

A body whose first member comes after every other point has an edge back to the
second, and is not read. -/

#guard refused ((launched.lookup "two calls").bind fun (t, _) => inputsFrom (headText ++ t)) fun f ds =>
  let own : BodyPt := ([2], 0)
  match placeLaunches params (readSource (.node "program" [])) [{ fn := "main", first := [2], count := 2 }] f ds with
  | .ok ds => ds.filter (·.1 != own) ++ ds.filter (·.1 == own)
  | .error _ => []

/-!
Each takes one point for another, and the comparison names what goes wrong. -/

def calls : String := ((launched.lookup "two calls").map (·.1)).getD ""
def outer : String := ((launched.lookup "a run that uses outer references").map (·.1)).getD ""

/-- Whether a change makes the comparison of a program report a difference. -/
def finds (text why : String) (change : SiteCode → ReadBodies Ty → Placed → Placed) : Bool :=
  (launchDifferences text ((launched.find? (·.2.1 == text)).elim [] (·.2.2)) change).any fun d => d.endsWith why

-- the launch at the node of its first member
#guard finds calls "members that do not follow the launch" fun _ r p =>
  { p with nodeOf := fun pt => if p.nodeOf pt == r.nodeAt "main" ([2], runLaunchPoint) then r.nodeAt "main" ([2], 0) else p.nodeOf pt }
-- the read of outer reference variables at the node of the launch
#guard finds outer s!"an edge the body has not, to {[4]} 0" fun c r p =>
  { p with nodeOf := fun pt =>
      if c.bodyPoint pt == some ([4], runReadPoint) then r.nodeAt "main" ([4], runLaunchPoint) else p.nodeOf pt }
-- a member's end taken for a point inside the member
#guard finds calls "an end classified inside its member" fun _ _ p =>
  { p with inMember := fun q => (p.memberEnd q).or (p.inMember q) }
#guard finds calls "a member of another function" fun _ _ p =>
  { p with inMember := fun q => (p.inMember q).map fun _ => "store" }
#guard finds calls "an entry classified as a member" fun c _ p =>
  { p with inMember := fun q => if q == Code.entry c then some q.fn else p.inMember q }

private theorem callerFixed (xs : List (ActId × MemberAt)) (a : ActId) (x : String)
    (away : ∀ y ∈ xs, a ≠ y.2.base ∧ a ≠ y.2.home y.1 x) :
    viewNames xs (.binding a x) = .binding a x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨base, other⟩ := away y List.mem_cons_self
    have same : y.2.exchange y.1 (.binding a x) = .binding a x := by
      simp [MemberAt.exchange, swapOwner, base, other]
    change viewNames ys (y.2.exchange y.1 _) = _
    rw [same]
    exact ih fun z hz => away z (List.mem_cons_of_mem _ hz)

#print axioms callerFixed

private theorem handBackStop (w : MemberAt) (a : ActId) {reach : StrandReach} {s : Store}
    {es : List RowEvent} {why : String} (stop : execRow reach (w.handBack a) s es = .stuck why) :
    stuckOwner why = some .ownership := by
  have ends : RowEnds (fun ctl => ctl = .ret []) (fun _ => False) (w.handBack a) :=
    w.handBack_ends a rfl
  exact (ends.stuck stop).resolve_left id

#print axioms handBackStop

private def directIndex (mixed : Bool) : Except String Unit := do
  let txt := withMain store ("let a = array_filled::<u64, 2>(value: 7_u64); let r = &a; " ++
    "let i = 1_u64; let b = 0_u64; let c = 0_u64; " ++
    "store(slot: &b, value: r^[i]); store(slot: &c, value: r^[i]); " ++
    (if mixed then "let d = r^[i]; " else "") ++ "let sum = b +wrap c;")
  let some inp := inputsFrom (headText ++ txt) | throw "no inputs"
  let .ok plain := readBodies inp | throw "no plain body"
  let c : SiteCode := ⟨{ source := inp.src, params := plain.params inp.tc inp.prm },
    [{ fn := "main", first := [5], count := if mixed then 3 else 2 }]⟩
  let .ok bodies := readLaunched inp c.sites | throw "no launched body"
  let ms := schedule c {} (fun _ _ => 0) 100 (Machine.start c)
  let mut seen := []
  for (m, next) in ms.zip (ms.drop 1) do
    let some st := m.strand? [] | continue
    let f :: _ := st.frames | continue
    let some (.call a) := f.point.caller | continue
    if f.point.phase != 0 || !st.pending.isEmpty then continue
    unless f.point.inside.isNone && f.readAct == a && f.act != a do throw "wrong activation"
    let .ok _ es (.call e args _ _) := execRow st.reach (Code.rowAt c f.point f.act) m.store [] |
      throw "no call"
    let some (fn, j) := c.nodeOf bodies f.point | throw "no node"
    let some body := bodies.prog[fn]? | throw "no body"
    let some node := body.nodes[j]? | throw "no call node"
    let some p := (node.evs.flatMap Ev.places).find? (·.steps.length == 2) | throw "no index"
    let .binding x := p.root | throw "no holder"
    let [.deref, .index _ i] := p.steps | throw "wrong path"
    let some k := body.syms.lookup i | throw "no offset"
    let home := homeIn f.point.inside (f.point.callAct?.getD f.act)
    unless home x == a && home k == a && x == binderName "r" [1] && k == binderName "i" [2] && !i.keyed do
      throw s!"wrong names {x} {k}"
    let some (.owned (.int 64 false n)) := m.store.get? (Place.binding (home k) k) | throw "no index value"
    let v : Valuation := fun _ => n.toNat
    let g := viewNames m.running
    let src := (m.asStatements c).store
    let same := fun act name => (Place.binding act name).renamed g == Place.binding f.readAct name
    let wrong := homeIn f.point.inside f.act x
    unless n == 1 && same (home x) x == !mixed && same (home k) k && !same wrong x && !same wrong k do
      throw "bad holder correspondence"
    let some (.ref original _) := m.store.get? (Place.binding a x) | throw "no original reference"
    let some (.ref copy _) := m.store.get? (Place.binding wrong x) | throw "no copy"
    unless original == copy do throw "different copy"
    if mixed then
      let [(a', w)] := m.running | throw "no unique exchange"
      unless w.base == a && w.region == [7] && w.given.contains x && a' != f.act && same a' x do
        throw "wrong waiting member"
      let some (.ref later _) := m.store.get? (Place.binding a' x) | throw "no waiting copy"
      unless later == original do throw "wrong waiting copy"
    let q := Query.ltLen i { p with steps := [.deref] }
    unless q.holds inp.tc v m.store (home x) && q.answerHolds inp.tc v src f.readAct do throw "no length"
    let some (.one target) := concretize inp.tc v m.store (home x) p | throw "no actual selection"
    let some (.one viewed) := concretize inp.tc v src f.readAct p | throw "no source selection"
    let atRead := fun name => (RowEvent.accesses es).any fun ac => ac.kind == .read && ac.place == name
    unless target.renamed g == viewed && atRead target && atRead (Place.binding a x) &&
        atRead (Place.binding a k) && !atRead (Place.binding wrong x) do throw "read mismatch"
    let some (.owned (.int 64 false value)) := m.store.get? target | throw "no value"
    let some (.owned (.int 64 false arg)) := args.lookup "value" | throw "no argument"
    let some child := (next.strand? []).bind (·.frames.head?) | throw "no callee"
    let some (.owned (.int 64 false got)) := next.store.get? (Place.binding child.act "value") |
      throw "no passed value"
    unless e.fn == "store" && child.point.fn == e.fn && value == 7 && value == arg && got == arg do
      throw "wrong value"
    seen := seen ++ [f.point.pos]
  unless seen == [[5], [6]] && (ms.getLast?.bind (·.ended)).isSome do throw s!"incomplete {repr seen}"

#eval show IO Unit from do
  for mixed in [false, true] do
    if let .error why := directIndex mixed then throw (IO.userError s!"mixed={mixed}: {why}")

end Kernel.ReadBodies.Fixtures
