import Whitefoot.ViewsAgree
import Whitefoot.Walk
import Whitefoot.Unlaunched
import Whitefoot.CallProof.MemberRecall
import Whitefoot.MemberSelections
import Whitefoot.EventReads
import Whitefoot.MemberPremises
import Whitefoot.State
import Whitefoot.TypingStatements
import Fixtures.ReadBodyRows
import Fixtures.MemberProbe.Programs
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

/-- Two distinct holders must be read in the selected order even
when both have the same reference kind. -/
example (b : Body Ty) (x y : String) (first : b.isRef x = true)
    (second : b.isRef y = true) (different : x ≠ y) :
    b.matchesPreparation (some [x, y]) [.prepareRef x, .prepareRef y] = true ∧
    b.matchesPreparation (some [x, y]) [.prepareRef y, .prepareRef x] = false ∧
    b.matchesPreparation (some [x, y]) [.prepareRef x] = false := by
  simp [Body.matchesPreparation, Ev.preparedName, first, second, different, Ne.symm different]

/-- A row that ends by saving `a` as `r` and then `b` as `s`, where `r` refers to
`x` and `s` to `y`, judged as the end of a node with these events. -/
private def savesTwo (evs : List (Ev Ty)) (a b : Place) : Bool :=
  let act : ActId := ([], 0)
  let store : Store :=
    { roots := [(.binding act "r", .ref (Place.binding act "x")), (.binding act "s", .ref (Place.binding act "y"))],
      acts := [act] }
  let refs : List (String × Held) := [("r", .ref a), ("s", .ref b)]
  let pt : SourcePt := { fn := "main", pos := [0], caller := some (.launch none refs none) }
  savesPrepared act ({ evs } : Node Ty) (.finish (.goto pt)) store

#guard savesTwo [.prepareRef "r", .prepareRef "s"] (Place.binding ([], 0) "x") (Place.binding ([], 0) "y")
-- The events in another order, and one of them missing.
#guard !savesTwo [.prepareRef "s", .prepareRef "r"] (Place.binding ([], 0) "x") (Place.binding ([], 0) "y")
#guard !savesTwo [.prepareRef "r"] (Place.binding ([], 0) "x") (Place.binding ([], 0) "y")
-- The two values under each other's names, and one of another target.
#guard !savesTwo [.prepareRef "r", .prepareRef "s"] (Place.binding ([], 0) "y") (Place.binding ([], 0) "x")
#guard !savesTwo [.prepareRef "r", .prepareRef "s"] (Place.binding ([], 0) "x") (Place.binding ([], 0) "z")

/-- The reference-kind table alone cannot type a preparation read.
This is a store-level control, with no reachability claim. -/
example (c : Ctx Ty) (runs : String → Option Bool) (s : Store) (act : ActId)
    (x : String) (v : Owned) (found : s.root? (.binding act x) = some (.owned v))
    (decl : bindingKind c.body runs x = some .ref) :
    RefKinded c.tc c.body runs s act x ∧
      ¬ Kind.admitsAt c.tc (accessKind c runs ⟨.read, [bindingLoc x], false, none, some (.preparation x)⟩) (.owned v) := by
  constructor
  · intro κ h sel _ _ got selected
    obtain rfl := Option.some.inj (got.symm.trans found)
    cases selected
  · change ¬ Kind.admitsAt c.tc (bindingKind c.body runs x) (.owned v)
    rw [decl]
    exact id

/-- A preparation attempt checks the stored shape without requiring the read
to have succeeded or the target to remain valid. -/
example (c : Ctx Ty) (v : Valuation) (s : Store) (act : ActId) (x : String)
    (decl : c.body.isRef x = true) (kw : ReadWidths) (st : AState Ty) (n : Nat) :
    ((evAccesses kw c st n (.prepareRef x)).all
      (accessHeld c v s s (fun _ => none) act [] { kind := .read, place := Place.binding act x })) =
      (s.root? (.binding act x)).all (fun h => h.sel?.isSome) := by
  simp [evAccesses, accessHeld, decl]


/-- Even when the physical value has a selection, the table must agree
with the base's key mode and distinguish ranges from single places. -/
example (c : Ctx Ty) (runs : String → Option Bool) (s : Store) (act : ActId)
    (x : String) (b : RunBase) (es ks : List Place)
    (found : s.root? (.binding act x) = some (.range b es ks))
    (kind : RefKinded c.tc c.body runs s act x) :
    bindingKind c.body runs x ≠ some .ref ∧
      ∀ keyed, bindingKind c.body runs x = some (.run keyed) → b.keyed = keyed := by
  constructor
  · intro decl
    exact kind .ref _ _ decl (.inl rfl) found rfl
  · intro keyed decl
    have ok := kind (.run keyed) _ _ decl (.inr ⟨keyed, rfl⟩) found rfl
    exact (show b.keyed = keyed ∧ _ from ok).1

example (c : Ctx Ty) (runs : String → Option Bool) (s : Store) (act : ActId)
    (x : String) (p : Place) (ks : List Place)
    (found : s.root? (.binding act x) = some (.ref p ks))
    (kind : RefKinded c.tc c.body runs s act x) (keyed : Bool) :
    bindingKind c.body runs x ≠ some (.run keyed) := by
  intro decl
  exact kind (.run keyed) _ _ decl (.inr ⟨keyed, rfl⟩) found rfl

/-- At the row level an expression with an arbitrary continuation can
coincide with the entire preparation, including the continuation. -/
example (prm : RowParams) (src : Source) (act : ActId) (tok : Tok) (x : String)
    (scope : List (String × String)) (lookup : scope.lookup tok.text = some x)
    (next : List (String × Held) → Row SourcePt) :
    withExpr prm src act scope 3
      (.node "expr" [.node "atom" [.node "place" [.node "pbase" [.leaf tok]]]])
      (fun h => next [(x, h)]) =
    readRefs (fun _ => act) [x] [] next := by
  simp [withExpr, withAtom, withPlace, withSteps, Tree.kids, measured?, namedLast?, lookup, readRefs]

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
      let binder := loopBinder pi.stmt s.first
      let upper : RPlace Ty := wholeOf (hiddenName "upper" s.first)
      guard (node.evs.head? == some (.init binder (.op (.int 64 false) [.use upper .bare])))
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
    let names := match pt.caller with
      | some (.member w) => w.bound
      | _ => []
    match execRow st.reach (Code.rowAt c pt f.act) m.store [] with
    | .ok _ evs (.ret []) =>
      if (RowEvent.accesses evs).all fun a => match a.place.root with
          | .binding _ n => names.contains n
          | _ => false then []
      else ["a member's end that touches more than it hands back"]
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
    [("main", [0], 2, .run), ("main", [2], 2, .run), ("main", [4], 2, .run)]),
  ("a loop that uses an outer reference", withMain "" ("let a = array_filled::<u64, 4>(value: 0_u64); let r = &a; " ++
      "for (i in 0_u64 .. 4_u64) { set r^[i] = 1_u64; }"),
    [("main", [2], 1, .loop)]),
  ("a run in a loop that uses a reference bound outside it", withMain store ("let left = 0_u64; let right = 0_u64; " ++
      "let r = &left; loop { store(slot: r, value: 3_u64); store(slot: &right, value: 5_u64); " ++
      "if left == 3_u64 { break; } }"),
    [("main", [0], 2, .run), ("main", [3, 0, 0], 2, .run)])]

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
-- a point inside a member taken for its end
#guard finds calls "a member's end that does more than return" fun _ _ p =>
  { p with memberEnd := fun pt => (p.memberEnd pt).or (p.inMember pt) }
-- a member's end taken for a point inside the member
#guard finds calls "an end classified inside its member" fun _ _ p =>
  { p with inMember := fun q => (p.memberEnd q).or (p.inMember q) }
#guard finds calls "a member of another function" fun _ _ p =>
  { p with inMember := fun q => (p.inMember q).map fun _ => "store" }
#guard finds calls "an entry classified as a member" fun c _ p =>
  { p with inMember := fun q => if q == Code.entry c then some q.fn else p.inMember q }

private def pathProbe (txt : String) (sites : List SourceSite) (want : Nat) : Except String Unit := do
  let some inp := inputsFrom (headText ++ txt) | throw "no inputs"
  let .ok plain := readBodies inp | throw "no plain body"
  let c : SiteCode := ⟨{ source := inp.src, params := plain.params inp.tc inp.prm }, sites⟩
  let .ok r := readLaunched inp c.sites | throw "no launched body"
  let ms := schedule c {} (fun _ _ => 0) 110 (Machine.start c)
  let mut count := 0
  for (m, next) in ms.zip (ms.drop 1) do
    let some st := m.strand? [] | continue
    let g :: _ := st.frames | continue
    if g.act == g.readAct || !st.pending.isEmpty then continue
    let .ok _ _ (.call entry args _ _) := execRow st.reach (Code.rowAt c g.point g.act) m.store [] | continue
    if entry.fn != "store" then continue
    let some (fn, j) := c.nodeOf r g.point | throw "no node"
    let some b := r.prog[fn]? | throw "no body"
    let some nd := b.nodes[j]? | throw "no statement"
    let an := analyzeBody inp.tc (inRange fn) b
    let some initial := (an.pass.ins[j]?).bind id | throw "no incoming state"
    let ctx : Ctx Ty := { tc := inp.tc, pr := inRange fn, body := b, node := j, counted := countedAt b j }
    let mut state := initial
    for ev in nd.evs do
      if let .call _ (.ref p :: _) _ _ _ := ev then
        let [l] := Kernel.resolve state p | throw "not one resolved path"
        let .path ⟨root, []⟩ := l | throw "nontrivial path"
        let a : CodePath := ⟨root, []⟩
        let o : OverlapAt Ty := ⟨inp.tc, inRange fn j, fun q => if q == a then some l else none, []⟩
        unless o.sameArg state (.ref p) (.ref [a]) do throw "not the same argument"
        let some (.ref target keys) := args.lookup "slot" | throw "no slot"
        let some child := (next.strand? []).bind (·.frames.head?) | throw "no callee"
        unless child.point.fn == "store" do throw "wrong successor"
        let saved := entryName "slot"
        let passed := some (Held.ref target keys)
        unless args.lookup saved == passed &&
            next.store.root? (.binding child.act saved) == passed &&
            next.store.root? (.binding child.act "slot") == passed do
          throw "slot or its saved entry differs from the argument"
        let some (.one got) := rootSel next.store child.act (.refParam "slot") | throw "no entry slot"
        unless got == target do throw "entry differs"
        let ok := fun (s : Store) act (expected : Place) => match o.selected (fun _ => 0) s act (fun _ => none) a with
          | some (.one q) => q == expected
          | _ => false
        let kept := fun (before now : Store) act (expected : Place) =>
          let mem := before.recall now act
          l.heldAt inp.tc (fun _ => 0) mem act (fun _ => none) &&
            l.targetHeld inp.tc (fun _ => 0) mem act (fun _ => none) && ok mem act expected
        let atHome := match root with
          | .binding x => homeIn g.point.inside (g.point.callAct?.getD g.act) x
          | .refParam x => homeIn g.point.inside (g.point.callAct?.getD g.act) (entryName x)
          | _ => g.act
        let later := (ms.dropWhile fun u => !((u.strand? []).bind (·.frames.head?)).any
          fun f => f.act == child.act).takeWhile fun u => ((u.strand? []).bind (·.frames.head?)).any fun f =>
            f.act == child.act
        unless ok m.store atHome target && later.length > 1 &&
            later.all (fun u => kept m.store u.store atHome target) do throw "lost physical argument"
        if ok m.store g.act target || kept m.store next.store g.act target then throw "wrong activation"
        let names := viewNames m.running
        let source := (m.asStatements c).store
        let named := target.renamed names
        if let .refParam x := root then
          let savedRoot := Root.binding g.readAct (entryName x)
          unless atHome == g.readAct && names savedRoot == savedRoot do
            throw "parameter entry left its function activation"
          let some original := m.store.root? savedRoot | throw "no physical parameter entry"
          for u in later do
            let recalled := source.recall (u.store.renamed names) g.readAct
            unless recalled.root? savedRoot == some (original.renamed names) do
              throw "recalled entry lost its target or selectors"
            let some (.one q) := rootSel recalled g.readAct (.refParam x) |
              throw "lost forwarded parameter"
            unless q == named do throw "forwarded parameter changed target"
        unless ok source g.readAct named && later.all (fun u =>
            kept source (u.store.renamed names) g.readAct named) do throw "lost source argument"
        count := count + 1
      state := (evStep ctx state ev).1
  unless count == want && (ms.getLast?.bind (·.ended)).isSome do throw s!"observed {count} calls"

#eval show IO Unit from do
  let param := withMain (store ++ " fn f(r: &u64) -> result: unit writes(r) { let y = 0_u64; " ++
        "store(slot: r, value: 3_u64); store(slot: &y, value: 5_u64); return unit; }")
        "let x = 0_u64; f(r: &x);"
  let nested := withMain store ("let x = 0_u64; let y = 1_u64; let r = &x; " ++
    "if x == 0_u64 { set r = &y; let k = 3_u64; store(slot: r, value: k); } let z = 4_u64;")
  let tests : List (String × String × List SourceSite × Nat) :=
    [("direct", calls, [{ fn := "main", first := [2], count := 2 }], 2),
     ("param", param, [{ fn := "f", first := [1], count := 2 }], 2),
     ("nested", nested, [{ fn := "main", first := [3], count := 2 },
        { fn := "main", first := [3,0,0], count := 2 }], 1)]
  let errs := tests.filterMap fun (label, txt, ss, n) => match pathProbe txt ss n with
    | .ok _ => none
    | .error e => some (label ++ " " ++ e)
  unless errs.isEmpty do throw (IO.userError (reprStr errs))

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

/-- The waiting member holds the rebound r. Only the function owns its
entry image. Check both during each call and across its first step. -/
private def reboundParameter : Except String Unit := do
  let txt := withMain (store ++ " fn f(r: &u64) -> result: unit pure { " ++
    "let y = 7_u64; let b = 0_u64; let c = 0_u64; set r = &y; " ++
    "store(slot: &b, value: r^); store(slot: &c, value: r^); let d = r^; return unit; }")
    "let x = 1_u64; f(r: &x);"
  let some inp := inputsFrom (headText ++ txt) | throw "no inputs"
  let .ok plain := readBodies inp | throw "no plain body"
  let c : SiteCode := ⟨{ source := inp.src, params := plain.params inp.tc inp.prm },
    [{ fn := "f", first := [4], count := 3 }]⟩
  let ms := schedule c {} (fun _ _ => 0) 120 (Machine.start c)
  let mut seen := []
  for (m, next) in ms.zip (ms.drop 1) do
    let some st := m.strand? [] | continue
    let f :: _ := st.frames | continue
    let some (.call a) := f.point.caller | continue
    if f.point.phase != 0 || !st.pending.isEmpty then continue
    let [(waiting, w)] := m.running | throw "no waiting member"
    let names := viewNames m.running
    let saved := Root.binding a (entryName "r")
    let current := Root.binding a "r"
    let copy := Root.binding waiting "r"
    unless f.readAct == a && w.base == a && w.region == [6] && waiting != a &&
        names saved == saved && names copy == current && names current != current do
      throw "wrong source of entry or current binding"
    let some (.ref x ks) := m.store.root? saved | throw "missing function entry"
    let some (.ref y cs) := m.store.root? copy | throw "missing waiting copy"
    unless x == Place.binding ([], 0) (binderName "x" [0]) && y == Place.binding a (binderName "y" [0]) &&
        x != y && m.store.root? current == some (.ref y cs) do throw "lost rebind"
    let .ok _ es (.call _ args _ _) := execRow st.reach (Code.rowAt c f.point f.act) m.store [] |
      throw "no store call"
    unless args.lookup "value" == some (.owned (.int 64 false 7)) &&
        (RowEvent.accesses es).any (fun ac => ac.kind == .read && ac.place == y) do
      throw "call read the saved target"
    let recalled := (m.asStatements c).store.recall (next.store.renamed names) a
    unless recalled.root? saved == some ((Held.ref x ks).renamed names) &&
        recalled.root? current == some ((Held.ref y cs).renamed names) do throw "recall mixed the bindings"
    seen := seen ++ [f.point.pos]
  unless seen == [[4], [5]] && (ms.getLast?.bind (·.ended)).isSome do throw "incomplete rebound calls"

#eval show IO Unit from do
  if let .error why := reboundParameter then throw (IO.userError why)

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
  let mut failures : List String := []
  let some srcFn := inp.src.fn? site.fn | throw "no source function"
  let mut prepared : Option (String × Held) := none
  let mut targets : Option (Place × Place) := none
  let mut writes : List Place := []
  let mut returned := 0
  let mut begun := false
  let mut callsSeen := []
  for (m, successor) in ms.zip (ms.drop 1) do
    if m.ended.isSome then continue
    let some st := m.strand? [] | throw "no strand"
    let f :: rest := st.frames | throw "no frame"
    let pt := f.point
    if pt.callAct?.isSome && pt.phase == 0 then callsSeen := callsSeen ++ [pt.pos]
    if begun then
      let some (x, y) := targets | throw "missing declared targets"
      if !st.pending.isEmpty then continue
      let .ok _ events ctl := execRow st.reach (Code.rowAt c pt f.act) m.store [] | throw "member row"
      if let .call entry args _ _ := ctl then
        if entry.fn == "store" then
          let expected := if returned == 0 then x else y
          let other := if returned == 0 then y else x
          let some child := (successor.strand? []).bind (·.frames.head?) | throw "no store frame"
          let some (.ref actual _) := args.lookup "slot" | throw "no slot"
          let some (.ref saved _) := successor.store.root? (.binding child.act "slot") | throw "no saved slot"
          unless child.point.fn == "store" && actual == expected && saved == actual && actual != other &&
              actual.root != .binding f.act (binderName "x" [0]) do throw "wrong store target"
      if pt.fn == "store" then
        for e in events do
          if let .access a _ := e then
            if a.kind == .write && (a.place == x || a.place == y) then writes := writes ++ [a.place]
        if let .ret _ := ctl then
          returned := returned + 1
          unless sameHeld (successor.store.get? x) (some (.owned (.int 64 false 3))) &&
              sameHeld (successor.store.get? y) (some (.owned (.int 64 false (if returned == 1 then 0 else 5)))) do
            throw "wrong values on return"
      continue
    let some (fn, j) := nodes pt | throw "no node"
    let some b := r.prog[fn]? | throw "no body"
    let some nd := b.nodes[j]? | throw "no statement"
    let expected := c.preparationNames pt
    unless b.matchesPreparation expected nd.evs do throw "wrong preparation role"
    if let some names := expected then
      let [x] := names | throw "expected one preparation name"
      let .ok (_, made) := (spend (Ty := Ty) (.ref ⟨.binding x, [.deref]⟩)).run {} |
        throw "ordinary operand generation"
      let ordinary := made.evs
      let [.read ⟨.binding actual, []⟩] := ordinary | throw "expected ordinary bare read"
      unless actual == x do throw "wrong ordinary holder"
      unless b.matchesPreparation none ordinary &&
          !b.matchesPreparation expected ordinary && !b.matchesPreparation none nd.evs &&
          !b.matchesPreparation expected [] && !b.matchesPreparation expected (nd.evs ++ nd.evs) &&
          !b.matchesPreparation expected [.prepareRef (x ++ "!")] do
        throw "preparation role or name control"
    let saves := fun evs => (Code.rowAt c pt f.act).attemptsAll st.reach
      (fun row now _ => savesPrepared f.readAct ({ nd with evs } : Node Ty) row now) m.store []
    unless saves nd.evs do throw "the row does not save what its node prepares"
    -- A preparation in place of the node of any row but its own is refused,
    -- as is one of another name or number, and a saved value that is not the
    -- one the variable holds.
    match expected with
    | none => if saves [.prepareRef (binderName "r" [2])] then throw "a preparation at an ordinary row"
    | some names =>
      if saves (nd.evs ++ nd.evs) || saves (names.map fun x => .prepareRef (x ++ "!")) then
        throw "a preparation of other names"
      let savesOver := fun held => (Code.rowAt c pt f.act).attemptsAll st.reach
        (fun row now _ => savesPrepared f.readAct nd row
          (names.foldl (fun s x => s.setRoot (.binding f.readAct x) held) now)) m.store []
      if savesOver (some (.ref (Place.binding f.act "other"))) || savesOver none then
        throw "a saved value the variable does not hold"
    let res := execRow st.reach (Code.rowAt c pt f.act) m.store []
    let ok := frameRealizes inp.tc (fun _ => 0) r.prog nodes inRange fn j m.store
      (rowStoreBefore c m st f) f rest (m.counts f.origin).started res
    match res with
    | .ok after es (.overlap entries cells next) =>
      let [arg] := pt.refs | throw "expected one outer reference"
      let some saved := prepared | throw "no pre-read"
      let some main := st.frames.find? (fun g => g.point.fn == "main") | throw "no main"
      let x := Place.binding main.act (binderName "x" [0])
      let y := Place.binding f.act (binderName "y" (if param then [0] else [1]))
      targets := some (x, y)
      unless sameHeld (m.store.get? x) (some (.owned (.int 64 false 0))) &&
          sameHeld (m.store.get? y) (some (.owned (.int 64 false 0))) do throw "initial values"
      unless saved.1 == arg.1 && saved.2.same arg.2 && (b.decl? arg.1).isSome && es.isEmpty && entries.length == 2 &&
          sameHeld (m.store.root? (.binding f.act arg.1)) (some arg.2) do throw "bad capture"
      for (_, args) in entries do
        unless sameHeld (args.lookup arg.1) (some arg.2) do throw "wrong reference"
      unless ok && nd.evs.isEmpty do failures := failures ++ ["launch"]
      let accepted := fun xs => frameRealizes inp.tc (fun _ => 0) r.prog nodes inRange fn j m.store
        (rowStoreBefore c m st f) f rest (m.counts f.origin).started (.ok after es (.overlap xs cells next))
      let omitted := entries.map fun (p, args) => (p, args.filter fun z => z.1 != arg.1)
      let repeated := entries.map fun (p, args) => (p, args ++ [arg])
      let forged := entries.map fun (p, args) =>
        (p, args.map fun z => if z.1 == arg.1 then (z.1, Held.ref (Place.binding f.act z.1)) else z)
      -- The generic point has no expected input list. Compare against
      -- the source positions and the value actually read before launch.
      let complete := fun (xs : List (SourcePt × List (String × Held))) =>
        xs.length == site.positions.length && (site.positions.zip xs).all fun (p, point, args) =>
          match posInfo srcFn p with
          | none => false
          | some pi =>
            let want := memberBindings f.act pi ++ [saved]
            point.pos == p && args.length == want.length &&
              (args.zip want).all fun (u, v) => u.1 == v.1 && u.2.same v.2
      unless complete entries && !complete omitted && !complete repeated && !complete forged do
        failures := failures ++ ["source copies"]
      if accepted repeated then failures := failures ++ ["accepted duplicate copies"]
      if accepted forged then failures := failures ++ ["accepted holder as target"]
      -- Vary only the candidate input at a declared holder. These
      -- store-level checks do not authorize a use through the reference.
      let sourceRoot := Root.binding f.act arg.1
      let acceptsCopy := fun (old : Option Held) (candidate : Held) =>
        MemberControl.arguments (m.store.setRoot sourceRoot old) b f.act [(arg.1, candidate)]
      let first := x.below [Layout.slots, 0]
      let second := x.below [Layout.slots, 1]
      let span := Held.range x.run [first, second] [y]
      let empty := Held.range x.run [] [y]
      unless acceptsCopy (some span) span && acceptsCopy (some empty) empty &&
          !acceptsCopy none span && !acceptsCopy (some span) (.range x.run [second, first] [y]) &&
          !acceptsCopy (some span) (.range x.run [first, second]) &&
          !acceptsCopy (some empty) (.range y.run [] [y]) &&
          !acceptsCopy (some empty) (.range x.keyedBase [] [y]) &&
          !acceptsCopy (some empty) (.range x.run [] [x]) &&
          !acceptsCopy (some arg.2) (.ref y) do throw "incorrect copy provenance"
      begun := true
    | .ok after [.access a none] (.goto q) =>
      if c.bodyPoint pt == some (site.first, runReadPoint) && pt.fn == site.fn then
        let [arg] := q.refs | throw "missing saved reference"
        let control := frameRealizes inp.tc (fun _ => 0) r.prog nodes inRange fn j m.store
          (rowStoreBefore c m st f) f rest (m.counts f.origin).started (.ok after [] (.goto q))
        unless a.kind == .read && a.place == Place.binding f.act arg.1 &&
            sameHeld (m.store.get? a.place) (some arg.2) do throw "wrong holder read"
        let some (ctx, state, old) := nodeAt? inp.tc r.prog inRange fn j | throw "no input"
        let tape := nodeTape (fun _ => 0) ctx (fun _ => none) state old
        let walk : Walk Ty Unit := siteWalk inp.src site pt
        unless ok && !control && decide (tape = [some .ref]) && walk.sound tape do
          failures := failures ++ ["preparation"]
        let some held := m.store.get? a.place | throw "no input value"
        unless usedRefs srcFn site.positions == [arg.1] do throw "wrong source names"
        prepared := some (arg.1, held)
      else unless ok do throw s!"earlier read {pt.fn} {pt.pos} {pt.phase}"
    | _ => unless ok do throw s!"earlier row {pt.fn} {pt.pos} {pt.phase}"
  let some (x, y) := targets | throw "no launch"
  unless writes == [x, y] && returned == 2 do throw "wrong writes or missing return"
  unless begun && callsSeen == site.positions && (ms.getLast?.bind (·.ended)).isSome do throw "unfinished"
  unless failures.isEmpty do throw (String.intercalate ", " failures)

#eval show IO Unit from do
  let errors := [false, true].filterMap fun param => match callCopies param with
    | .ok _ => none
    | .error why => some s!"parameter {param}: {why}"
  unless errors.isEmpty do throw (IO.userError (String.intercalate ", " errors))

/-! ## A member's row as its statement

A binding a member declares is of the member's own activation, and its node
names it in the activation that reached the site. On the machine's own store
the comparisons of a completed and of an attempted row fail there, and they
hold of the frame as the source's statements have it
(`StatementRealizes`, `StatementAttempts`). -/

/-- What the comparisons say of a running frame's row: whether it realizes its
node, whether it attempts what the node lists, and whether the moves of a row
that ends in a scope exit fit (`edgeMovesFit`). -/
structure Compared where
  at_ : SPos × Nat
  /-- On the machine's own store, at the frame's own activation. -/
  raw : Bool × Bool
  /-- As the source's statements have the frame. -/
  statement : Bool × Bool × Bool
deriving BEq

instance : ToString Compared :=
  ⟨fun x => s!"{x.at_.1}/{x.at_.2} own names {x.raw}, statement's names {x.statement}"⟩

/-- A program read with its sites, and the machines of its run in which the
members follow one another. -/
private structure Sited where
  inp : Inputs Ty
  code : Started SiteCode
  bodies : ReadBodies Ty
  machines : List (Machine SourcePt)

private def sited (text : String) (sites : SourceCodeK → List SourceSite) : Except String Sited := do
  let some inp := inputsFrom (headText ++ text) | throw "no program"
  let .ok plain := readBodies inp | throw "no plain body"
  let base : SourceCodeK := { source := inp.src, params := plain.params inp.tc inp.prm }
  let code : SiteCode := ⟨base, sites base⟩
  let .ok r := readLaunched inp code.sites | throw "no launched body"
  let ms := schedule code {} (fun _ _ => 0) 900 (Machine.start code)
  unless (ms.getLast?.bind (·.ended)).isSome do throw "the run does not end"
  return ⟨inp, ⟨code, {}, EntryStart.formed_empty⟩, r, ms⟩

/-- The program with the values the rows captured so far. -/
private def Sited.realized (p : Sited) (held : List ((ActId × Sym) × Nat)) : Realized (Started SiteCode) SourcePt Ty :=
  { code := p.code, env := {}, tc := p.inp.tc, pr := inRange, prog := p.bodies.prog
    nodeOf := { node := p.code.code.nodeOf p.bodies, memberEnd := p.code.code.memberEndNode p.bodies }
    val := fun _ g x => (held.lookup (g.readAct, x)).getD 0 }

private def runsHere (m : Machine SourcePt) (st : Strand SourcePt) : Bool :=
  m.ended.isNone && st.pending.isEmpty && st.mode matches .run

/-- What `check` says of each running frame, with the offsets its row and those
before it captured, under the activation its statement is read in. -/
private def Sited.each {α : Type} (p : Sited)
    (check : Realized (Started SiteCode) SourcePt Ty → Machine SourcePt → Strand SourcePt → List α) : List α :=
  (p.machines.foldl (init := (([], []) : List ((ActId × Sym) × Nat) × List α)) fun acc m =>
    m.strands.foldl (init := acc) fun (held, found) st =>
      match st.frames with
      | f :: _ =>
        if runsHere m st then
          let held := captured p.inp p.bodies p.code.code.base.params (m.asStatements p.code.code) st
            (m.statementFrame f) ++ held
          (held, found ++ check (p.realized held) m st)
        else (held, found)
      | [] => (held, found)).2

private def comparedRow (R : Realized (Started SiteCode) SourcePt Ty) (m : Machine SourcePt) (st : Strand SourcePt) :
    Option Compared := do
  let f :: rest := st.frames | none
  let (fn, j) ← R.nodeOf f.point
  let (ctx, state, node) ← nodeAt? R.tc R.prog R.pr fn j
  let row := Code.rowAt R.code f.point f.act
  let realizes := frameRealizes R.tc (R.val m f) R.prog R.nodeOf R.pr fn j m.store (rowStoreBefore R.code m st f) f rest
    (m.counts f.origin).started (execRow st.reach row m.store [])
  let attempts := row.attemptsAll st.reach
      (attemptRealizes ctx R.prog R.nodeOf st.reach (readFrames R.nodeOf st.frames) (R.val m f) m.store f.readAct
        (rowStoreBefore R.code m st f) state node) m.store [] &&
    row.attemptsAll st.reach (fun row now _ => savesPrepared f.readAct node row now) m.store []
  letI : Decidable (StatementRealizes R m st f rest fn j) := by unfold StatementRealizes; infer_instance
  letI : Decidable (StatementAttempts R m st f ctx state node) := by unfold StatementAttempts; infer_instance
  let exits := node.evs.all fun e => !e.endsStep || e matches .scopeExit _
  let moves := match R.statementResult m st f with
    | .ok _ evs _ => edgeMovesFit R.tc ctx.body (m.statementFrame f).readAct st.reach (R.statementRow m f)
        (m.statementFrame f).point (R.statementStore m) node.evs (RowEvent.accesses evs)
    | .stuck _ => true
  return ⟨(f.point.pos, f.point.phase), (realizes, attempts),
    (decide (StatementRealizes R m st f rest fn j), decide (StatementAttempts R m st f ctx state node), !exits || moves)⟩

/-- Each end of a member, with whether `resumes` and `returnsTo` hold of the
frame it exposes. -/
private def endsHere (R : Realized (Started SiteCode) SourcePt Ty) (m : Machine SourcePt) (st : Strand SourcePt) :
    List (SPos × Bool × Bool) :=
  match st.frames with
  | f :: below :: _ =>
    if (R.nodeOf f.point).isNone then
      let returned := match execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | .ok _ _ (.ret []) => true
        | _ => false
      [(f.point.pos, MemberControl.resumes R.nodeOf f below,
        returned && MemberControl.returnsTo R.code.code R.prog R.nodeOf f below)]
    else []
  | f :: [] => if (R.nodeOf f.point).isNone then [(f.point.pos, false, false)] else []
  | [] => []

def declares : List (String × String) := [
  ("a call on a binding of the iteration",
    withMain store "for (i in 0_u64 .. 2_u64) { let a = 1_u64; store(slot: &a, value: 3_u64); }"),
  ("a binding read in the iteration",
    withMain "" "let s = 0_u64; for (i in 0_u64 .. 3_u64) { let a = 7_u64; let b = a; set s = s +wrap b; }")]

/-- A loop whose iterations use two references declared outside it. -/
def twoReferences (range : String) : String := withMain "" ("let a = array_filled::<u64, 4>(value: 0_u64); " ++
  "let b = array_filled::<u64, 4>(value: 7_u64); let r = &a; let q = &b; for (i in " ++ range ++ ") { set r^[i] = q^[i]; }")

private def twoSites (_ : SourceCodeK) : List SourceSite := [{ fn := "main", first := [4], form := .loop }]

private def derived (base : SourceCodeK) : List SourceSite := (siteCodeOf base).sites

private def statementPrograms : List (String × String × (SourceCodeK → List SourceSite)) :=
  launched.map (fun x => (x.1, x.2.1, derived)) ++ declares.map (fun x => (x.1, x.2, derived)) ++
    [("a loop that uses two references", twoReferences "0_u64 .. 4_u64", twoSites),
      ("an empty range", twoReferences "2_u64 .. 2_u64", twoSites)]

#eval show IO Unit from do
  let mut bad : List String := []
  let mut again := 0
  for (what, text, sites) in statementPrograms do
    match sited text sites, sited text (fun _ => []) with
    | .ok p, .ok plain =>
      let rows := p.each fun R m st => (comparedRow R m st).toList
      let own := plain.each fun R m st => (comparedRow R m st).toList
      if rows.isEmpty || own.isEmpty then bad := bad ++ [s!"{what}: no row"]
      bad := bad ++ (rows.filter fun x => x.statement != (true, true, true)).eraseDups.map (s!"{what}: {·}")
      -- Without members the two comparisons are one, and hold.
      bad := bad ++ (own.filter fun x => x.raw != (true, true) || x.statement != (true, true, true)).eraseDups.map
        (s!"{what} without sites: {·}")
      let ends := p.each endsHere
      bad := bad ++ (ends.filter fun x => !x.2.2).eraseDups.map fun x => s!"{what}: the end at {x.1} returns to no frame of its state"
      again := again + (ends.filter fun x => !x.2.1).length
    | .error why, _ | _, .error why => bad := bad ++ [s!"{what}: {why}"]
  -- The control: on the machine's own store the rows on a member's binding fail.
  for (what, text) in declares do
    if let .ok p := sited text derived then
      unless (p.each fun R m st => (comparedRow R m st).toList).any (fun x => x.raw == (false, false)) do
        bad := bad ++ [s!"{what}: every row meets the comparison on its own names"]
  -- `resumes` alone holds of no end above another iteration.
  if again == 0 then bad := bad ++ ["no iteration returns to another"]
  unless bad.isEmpty do throw (IO.userError (String.intercalate "\n" bad))

/-! ### The header of a counted loop that is a site

It reads the two endpoints, which its node lists, and then the references the
loop names, in their order. The row is compared whole. -/

/-- What the comparison says of the header of `twoReferences`, of the row the
machine runs and of rows and states that differ from it in one respect. -/
private def headerControls (R : Realized (Started SiteCode) SourcePt Ty) (m : Machine SourcePt) (st : Strand SourcePt) :
    List (String × Bool) :=
  match st.frames with
  | f :: rest =>
    if f.point.pos != [4] || f.point.phase != 2 then [] else
    match (R.nodeOf f.point).bind (fun p => (nodeAt? R.tc R.prog R.pr p.1 p.2).map (p.1, ·)), R.statementResult m st f with
    | some (fn, c, a, node), .ok store evs (.goto q) =>
      match q.caller, evs with
      | some (.launch range [x, y] inside), [lower, upper, first, second] =>
        let says := fun a evs range refs => statementRealizesAt R m st f rest fn (c, a, node)
          (.ok store evs (.goto { q with caller := some (.launch range refs inside) }))
        let unbound : AState Ty := { a with holders := a.holders.map fun h =>
          if h.name == y.1 then { h with bound := false } else h }
        let whole := [lower, upper, first, second]
        [("two different references", x.1 != y.1),
          ("the row", says a whole range [x, y]),
          ("the row without its last read", says a [lower, upper, first] range [x]),
          ("the row without its last reference", says a whole range [x]),
          ("the row with the last read in place of both", says a [lower, upper, second] range [y]),
          ("the row with the reads exchanged", says a [lower, upper, second, first] range [x, y]),
          ("the row with the references exchanged", says a whole range [y, x]),
          ("the row with another value of the last reference", says a whole range [x, (y.1, x.2)]),
          ("the row with a range its reads do not give", says a whole (range.map fun r => (r.1, r.2 + 1)) [x, y]),
          ("a reference no way to the loop binds", says unbound whole range [x, y])]
      | _, _ => [("the header saves two references", false)]
    | _, _ => [("the header goes on", false)]
  | [] => []

#eval show IO Unit from do
  let .ok p := sited (twoReferences "0_u64 .. 4_u64") twoSites | throw (IO.userError "no loop with two references")
  let found := (p.each headerControls).take 10
  let expected := [("two different references", true), ("the row", true)]
  unless found.take 2 == expected && found.length == 10 && (found.drop 2).all (!·.2) do
    throw (IO.userError s!"the header of a loop with two references: {found}")

/-- Both ranges have the same static inputs. Count actual events separately
and check the saved references against the bindings read at the header. -/
private def headerTapes (pos : SPos) (nested : Bool)
    (R : Realized (Started SiteCode) SourcePt Ty) (m : Machine SourcePt) (st : Strand SourcePt) :
    List (List Nat × List Bool) :=
  match st.frames with
  | [] => []
  | f :: _ =>
    let code := R.code.code
    let pt := f.point
    if pt.pos != pos || pt.phase != 2 || !code.isLoop pt.fn pt.pos ||
        pt.inside.isSome != nested || (code.siteAt pt).isSome then [] else
    match code.base.source.fn? pt.fn, (R.nodeOf pt).bind (fun p => nodeAt? R.tc R.prog R.pr p.1 p.2),
        execRow st.reach (code.rowAt pt f.act) m.store [] with
    | some fn, some (ctx, state, node), .ok _ events (.goto q) =>
      let formed := ctx.body.nodes.flatMap (·.evs)
      let table := fun x => formed.findSome? fun ev =>
        match ev with
        | .formRef y p => if x == y then some (placeRun (fun _ => none) p) else none
        | .formRange y .. => if x == y then some (some false) else none
        | .formEntries y .. => if x == y then some (some true) else none
        | _ => none
      let types : SourceTypes Ty := {
        literal := fun _ => none
        truth := Ty.bool
        row := fun _ _ _ => none
        construction := fun _ => none
        runs := fun _ x => (table x).join }
      let names := usedRefs fn [pt.pos]
      let actual := R.headerNames m f
      let home := match pt.inside with
        | some w => w.home f.act
        | none => fun _ => f.act
      let wrong := fun (idx : Nat) (x : String) =>
        if names.contains x then some false else types.runs idx x
      let tape := fun ns => nodeTape sourceWidths ctx (types.runs 0) state (node.preparing ns)
      let actualTape := nodeTape (keyWidths (R.val m f)).key ctx (types.runs 0) state (node.preparing actual)
      let typed := (names.all fun x => (table x).isSome) && referencesFormed R.prog types.runs [] &&
        !referencesFormed R.prog wrong [] && decide (actualTape = tape actual)
      let walk := loopHeaderWalk R.tc fn pt
      let plan := codePlan types R.tc code pt f.act
      let check := plan.sound R.tc ctx.body (types.runs 0)
      let viewed := match R.statementResult m st f with
        | .ok _ es (.goto dest) => es.length == events.length && dest.refs.map Prod.fst == actual &&
            dest.refs.all fun (x, v) => (R.statementStore m).get? (Place.binding f.readAct x) == some v
        | _ => false
      let saved := viewed && q.refs.map Prod.fst == actual && q.refs.all fun (x, v) =>
        match bindingKind ctx.body (types.runs 0) x, v with
        | some .ref, .ref _ _ => m.store.get? (st.reached (Place.binding (home x) x)) == some v &&
            (!nested || (f.act != f.readAct && m.store.get? (Place.binding f.readAct x) != some v))
        | _, _ => false
      let missing := { ctx.body with params := [], locals := [] }
      [([names.length, actual.length, events.length, (tape []).length, (tape names).length],
        [walk.sound (tape []), walk.sound (tape names), check (tape []), check ((tape []).take 1),
          plan.sound R.tc missing (types.runs 0) (tape []), typed, saved])]
    | _, _, _ => []

#eval show IO Unit from do
  for (range, n) in [("0_u64 .. 4_u64", 2), ("2_u64 .. 2_u64", 0)] do
    let .ok p := sited (twoReferences range) twoSites | throw (IO.userError "no loop")
    let found := p.each (headerTapes [4] false)
    unless found.head? == some ([2, n, 2 + n, 2, 4], [false, true, true, false, false, true, true]) do
      throw (IO.userError s!"{range} header walks: {found}")

-- Each outer iteration binds its own q. The inner header must read that
-- binding in the outer member even though its source point names main.
#eval show IO Unit from do
  let text := withMain "" ("let a = array_filled::<u64, 2>(value: 7_u64); let r = &a; " ++
    "for (i in 0_u64 .. 2_u64) { let q = r; for (j in 0_u64 .. 2_u64) { let x = q^[j]; } }")
  let .ok p := sited text derived | throw (IO.userError "no nested header")
  let found := p.each (headerTapes [2, 0, 1] true)
  let check := fun (n : Nat) => ([1, n, 2 + n, 2, 3], [false, true, true, false, false, true, true])
  unless found == [check 1, check 0, check 1, check 0] do
    throw (IO.userError s!"nested header walks: {found}")

/-- Check the row even at an exhausted machine. A strand can be at a
launch there without having performed the launch. -/
private def noLaunchHere (code : SiteCode) (m : Machine SourcePt) : Bool :=
  (m.members.all fun x => !x.2.taken) && m.strands.all fun st =>
    match st.frames with
    | [] => true
    | f :: _ =>
      match execRow st.reach (code.rowAt f.point f.act) m.store [] with
      | .ok _ _ (.overlap ..) => false
      | _ => true

private def beforeLaunch (code : SiteCode) (env : Env) : Bool :=
  walk code env (noLaunchHere code) (fun _ _ => ()) (fun _ _ => true) 100 () (Machine.start code)

theorem beforeLaunch_sound {code : SiteCode} {env : Env} (ok : beforeLaunch code env = true) :
    LaunchesNone code env ∧ ∀ m, Reaches code env (Machine.start code) m → NoneTaken m := by
  unfold beforeLaunch at ok
  constructor
  · intro m s st f frame store events members cells next row
    obtain ⟨reach, _, lookup, _, _, rest, frames⟩ := frame
    have all := (Bool.and_eq_true_iff.mp (walk_reaches ok reach)).2
    have found : m.strands.find? (·.id == s) = some st := lookup
    have here := List.all_eq_true.mp all st (List.mem_of_find?_eq_some found)
    change execRow st.reach (code.rowAt f.point f.act) m.store [] = _ at row
    simp [frames, row] at here
  · intro m reach x mem
    have all := (Bool.and_eq_true_iff.mp (walk_reaches ok reach)).1
    simpa using List.all_eq_true.mp all x mem

#print axioms beforeLaunch_sound

-- Replay from entry with the resource limit at the first counted header.
-- The row comparisons inspect that machine without taking another step.
private def stoppedHeader (range : String) (copies : Nat) : Except String Unit := do
  let p ← sited (twoReferences range) twoSites
  let first := fun (m : Machine SourcePt) => m.strands.find? fun st =>
    runsHere m st && st.frames.head?.any fun f => f.point.pos == [4] && f.point.phase == 2
  let some st := p.machines.findSome? first | throw "missing first header"
  let env : Env := { exhaust := fun id n => id == st.id && n == st.steps }
  let code := p.code.code
  let ms := schedule code env (fun _ _ => 0) 100 (Machine.start code)
  let some m := ms.getLast? | throw "empty execution"
  let some last := first m | throw "the limit missed the header"
  unless beforeLaunch code env && m.exhausted env && (nextMachines code env m).isEmpty do
    throw "the exhausted prefix reaches a launch or has a successor"
  match stepStrand code env m last.id with
  | .stop .exhausted => pure ()
  | _ => throw "wrong stop at the header"
  -- Remove each input in turn from a copy of the store. The row must
  -- stop at that read, with all earlier answers and no later ones.
  let some f := last.frames.head? | throw "missing header frame"
  let row := code.rowAt f.point f.act
  let inputs := fun store => (row.keyInputs last.reach store).map fun z => (z.1.place, z.2)
  let full := inputs m.store
  unless full.length == 2 + copies do throw "wrong header input count"
  for ((place, _), i) in full.zipIdx do
    let missing := m.store.setRoot place.root none
    unless inputs missing == full.take i do throw s!"wrong prefix before input {i}"
    match execRow last.reach row missing [] with
    | .stuck why =>
      unless stuckOwner why == some .ownership do throw s!"wrong stop at input {i}"
    | _ => throw s!"read past missing input {i}"
  let stopped := { p with machines := ms }
  let comparisons := stopped.each fun R u strand =>
    if u.exhausted env then (comparedRow { R with env } u strand).toList else []
  let raw := copies == 0
  unless comparisons == [⟨([4], 2), (raw, raw), (true, true, true)⟩] do
    throw s!"unexpected comparisons at the resource limit: {comparisons}"
  let tapes := stopped.each fun R u strand =>
    if u.exhausted env then headerTapes [4] false { R with env } u strand else []
  unless tapes == [([2, copies, 2 + copies, 2, 4], [false, true, true, false, false, true, true])] do
    throw s!"wrong reads at the resource limit: {tapes}"

#eval show IO Unit from do
  for (range, copies) in [("0_u64 .. 4_u64", 2), ("2_u64 .. 2_u64", 0)] do
    if let .error msg := stoppedHeader range copies then throw (IO.userError s!"{range}: {msg}")

#print axioms rowsAttemptTheirStatement_iff
#print axioms statementRealizes_plain
#print axioms orderedReturn_plain
#print axioms Realized.memberPremises_iff
#print axioms Realized.memberEdgeInputs_iff

end Kernel.ReadBodies.Fixtures
