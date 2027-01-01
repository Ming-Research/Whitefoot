import Whitefoot.EventReads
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

end Kernel.ReadBodies.Fixtures
