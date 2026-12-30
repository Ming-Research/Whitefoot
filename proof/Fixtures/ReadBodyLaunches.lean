import Whitefoot.TypingStatements
import Fixtures.ReadBodyRows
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

private def callCopies (param : Bool) : Except String Unit := do
  let source := if param then
      withMain (store ++ " fn f(r: &u64) -> result: unit writes(r) { let y = 0_u64; " ++
        "store(slot: r, value: 3_u64); store(slot: &y, value: 5_u64); return unit; }")
        "let x = 0_u64; f(r: &x);"
    else withMain store ("let x = 0_u64; let y = 0_u64; let r = &x; " ++
      "store(slot: r, value: 3_u64); store(slot: &y, value: 5_u64);")
  let some inp := inputsFrom (headText ++ source) | throw "no inputs"
  let .ok plain := readBodies inp | throw "no plain body"
  let site : SourceSite := { fn := if param then "f" else "main", first := if param then [1] else [3], count := 2 }
  let c : SiteCode := ⟨{ source := inp.src, params := plain.params inp.tc inp.prm }, [site]⟩
  let .ok r := readLaunched inp c.sites | throw "no launched body"
  unless staticPremises inp.tc inRange r.prog do throw "ownership premises"
  let nodes : NodeMap SourcePt Ty := { node := c.nodeOf r, memberEnd := c.memberEndNode r }
  let ms := schedule c {} (fun _ _ => 0) 80 (Machine.start c)
  let mut prepared := false
  let mut begun := false
  let mut callsSeen := []
  for m in ms do
    if m.ended.isSome then continue
    let some st := m.strand? [] | throw "no strand"
    let f :: rest := st.frames | throw "no frame"
    let pt := f.point
    if pt.callAct?.isSome && pt.phase == 0 then callsSeen := callsSeen ++ [pt.pos]
    if begun then continue
    let some (fn, j) := nodes pt | throw "no node"
    let some b := r.prog[fn]? | throw "no body"
    let some nd := b.nodes[j]? | throw "no statement"
    let res := execRow st.reach (Code.rowAt c pt f.act) m.store []
    let ok := frameRealizes inp.tc (fun _ => 0) r.prog nodes inRange fn j m.store
      (rowStoreBefore c m st f) f rest (m.counts f.origin).started res
    match res with
    | .ok _ es (.overlap entries cells next) =>
      let [arg] := pt.refs | throw "expected one outer reference"
      unless prepared && (b.decl? arg.1).isSome && es.isEmpty && entries.length == 2 &&
          sameHeld (m.store.root? (.binding f.act arg.1)) (some arg.2) do throw "bad capture"
      for (_, args) in entries do
        unless sameHeld (args.lookup arg.1) (some arg.2) && !MemberControl.arguments b f.act args do
          throw "unexpected argument check"
      let privateOnly := entries.map fun e => (e.1, e.2.filter fun x => x.1 != arg.1)
      let control := frameRealizes inp.tc (fun _ => 0) r.prog nodes inRange fn j m.store
        (rowStoreBefore c m st f) f rest (m.counts f.origin).started
        (.ok m.store es (.overlap privateOnly cells next))
      unless !ok && control && nd.evs.isEmpty do throw s!"launch {ok}, control {control}"
      begun := true
    | .ok after [.access a none] (.goto q) =>
      if c.bodyPoint pt == some (site.first, runReadPoint) && pt.fn == site.fn then
        let [arg] := q.refs | throw "missing saved reference"
        let control := frameRealizes inp.tc (fun _ => 0) r.prog nodes inRange fn j m.store
          (rowStoreBefore c m st f) f rest (m.counts f.origin).started (.ok after [] (.goto q))
        unless !ok && control && nd.evs.isEmpty && a.kind == .read && a.place == Place.binding f.act arg.1 &&
            sameHeld (m.store.get? a.place) (some arg.2) do throw s!"preparation {ok}, control {control}"
        let some (ctx, state, old) := nodeAt? inp.tc r.prog inRange fn j | throw "no input"
        let tape := nodeTape (fun _ => 0) ctx (fun _ => none) state old
        let walk : Walk Ty Unit := siteWalk inp.src site pt
        let edited := { nd with evs := [.read ⟨.binding arg.1, []⟩] }
        let prog := r.prog.set fn { b with nodes := b.nodes.set j edited }
        let some (newCtx, newState, newNode) := nodeAt? inp.tc prog inRange fn j | throw "no new input"
        let newTape := nodeTape (fun _ => 0) newCtx (fun _ => none) newState newNode
        let accepted_ := staticPremises inp.tc inRange prog
        let matches_ := frameRealizes inp.tc (fun _ => 0) prog nodes inRange fn j m.store
          (rowStoreBefore c m st f) f rest (m.counts f.origin).started res
        let val : Valuation := fun _ => 0
        let before := rowStoreBefore c m st f
        let rt := stackRootTy prog nodes (readFrames nodes st.frames)
        let access := nodeAccesses (keyWidths val) newCtx newState newNode.evs
        let holder : List (SAccess Ty) := [⟨.read, [bindingLoc arg.1], false, none, none⟩]
        let es := [RowEvent.access a none]
        let held := fun xx => accessesHeld newCtx val m.store before rt f.readAct es xx
        let places := fun xx => accessesMatch inp.tc val m.store before f.readAct [] [a] xx
        let ctl := Control.goto q
        let next := controlMatches newCtx fn prog nodes val newState newNode.evs after f.readAct ctl
        let leaves := stepLeaves newCtx prog val m.store f.readAct before newState newNode after es ctl
        let sources := rowSources newCtx prog val m.store rt f.readAct before ⟨newState, 0, 0, []⟩ newNode.evs
        unless tape.isEmpty && !walk.sound tape && decide (newTape = [some .ref]) && walk.sound newTape &&
            accepted_ && !matches_ && !(held access) && places access && held holder && places holder &&
            decide (tapeOf newCtx (fun _ => none) holder = newTape) && next && leaves && sources do
          throw s!"held {held access}, places {places access}, binding {held holder} {places holder}, control {next}, leaves {leaves}, sources {sources}"
        prepared := true
      else unless ok do throw s!"earlier read {pt.fn} {pt.pos} {pt.phase}"
    | _ => unless ok do throw s!"earlier row {pt.fn} {pt.pos} {pt.phase}"
  unless begun && callsSeen == site.positions && (ms.getLast?.bind (·.ended)).isSome do throw "unfinished"

#eval show IO Unit from do
  let errors := [false, true].filterMap fun param => match callCopies param with
    | .ok _ => none
    | .error why => some s!"parameter {param}: {why}"
  unless errors.isEmpty do throw (IO.userError (String.intercalate ", " errors))

end Kernel.ReadBodies.Fixtures
