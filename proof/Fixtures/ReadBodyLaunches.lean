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
  | some _ =>
    (if (p.nodeOf pt).isNone && (p.inMember pt).isNone then [] else ["a member's end at a node"]) ++
    match Code.rowAt c pt f.act with
    | .finish (.ret []) => []
    | _ => ["a member's end that does more than return"]
  | none =>
    match p.nodeOf pt with
    | none => ["no node"]
    | some n =>
      let inside := (p.inMember pt).isSome
      let member := fun q => (p.inMember q).isSome || (p.memberEnd q).isSome
      match execRow st.reach (Code.rowAt c pt f.act) m.store [] with
      | .stuck why => [s!"stuck, {why}"]
      | .ok _ _ ctl =>
        let launch := match ctl, c.siteAt pt with
          | .overlap ms _ next, some s =>
            (if ((r.prog[n.1]?).bind (·.nodes[n.2]?)).any (·.evs.isEmpty) then [] else ["a launch with events"]) ++
            (if (edges r n).length == 1 then [] else ["a launch with other edges"]) ++
            (if ms.all fun x => member x.1 then [] else ["a member that starts at no member's point"]) ++
            (if follows p r s.form n (ms.map (·.1)) next then [] else ["members that do not follow the launch"])
          | _, _ => []
        launch ++ ctl.continuations.flatMap fun q =>
          (match ctl with
            | .overlap .. => if (p.nodeOf q).isSome then [] else ["no node past the members"]
            | _ => match p.memberEnd q with
              | some _ => if (p.memberEndNode q).any (edges r n).contains then [] else ["a member's end off the body"]
              | none => if (p.nodeOf q).any (edges r n).contains then [] else [s!"an edge the body has not, to {q.pos} {q.phase}"]) ++
          (if member q == inside then [] else ["a step in or out of a member"])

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

end Kernel.ReadBodies.Fixtures
