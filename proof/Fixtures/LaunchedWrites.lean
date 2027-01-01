import Fixtures.CallBoundaries

/-!
# The node a run is launched at (PAR-1, STATE-5)

Two statements that write apart are launched together. The point that launches
them and the entry of the first member are one point of the symbolic code
(`SPt.of`), but two nodes of the body: the launch has no event of its own. So
no list of the writes at the launch's node has them, and `ListedAt`, which
`WriteActsListed` and `CallWritesListed` say of each point, asks there for the
member's node. At every other point it asks for the node itself.
-/

namespace Kernel.ReadProgram.Fixtures.LaunchedWrites

local instance : DecidableEq Ty := Ty.decEq

def fill : SourceProgram := Declarations.extra "fn fill(out: &Array<u64, 2>) -> result: unit writes(out) {
  set out^[0_u64] = 2_u64;
  set out^[1_u64] = 2_u64;
  return unit;
}"

def calls : SourceProgram := Declarations.extra "fn put(slot: &u64) -> result: unit writes(slot) {
  set slot^ = 1_u64;
  return unit;
}

fn both(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {
  put(slot: a);
  put(slot: b);
  return unit;
}"

def views (r : Parallel) : ViewMap :=
  ⟨fun k => (r.calls.points.bodies.parts[k]?.map Prod.fst).getD "", fun _ j => j⟩

/-- The points of the code at an edge's source that have a node: that of the
activation that reaches the statement, and those of a member that is it. -/
def pointsAt (r : Parallel) (p : SPt) : List (SourcePt × Nat × Nat) :=
  let plain : SourcePt := { fn := p.fn, pos := p.pos, phase := p.phase }
  let member : MemberAt :=
    { fn := p.fn, region := p.pos, base := ([], 0), outer := [], given := [], seen := [], bound := [] }
  [plain, { plain with caller := some (.call ([], 0)) }, { plain with caller := some (.member member) }].filterMap
    fun pt => if SPt.of pt == p then (r.code.nodeOf r.calls.points.bodies pt).map (pt, ·) else none

/-- Of a point with a node: whether a site is launched there, the node, and whether
chapter 9 lists the writes at it. -/
abbrev Listed := Bool × (Nat × Nat) × Bool

/-- For each edge whose acts write through a reference, the points at its source. -/
def acts (p : SourceProgram) : Option (List (List Listed)) :=
  (readParallel (Review2428.choose p) p).toOption.map fun (r : Parallel) =>
    (r.symbolic.transfers ObligationProblem.derives).filterMap fun (p, s, acts) =>
      if !acts.any fun (a : Act r.input.chapterSetting) => a matches .through .. then none else
        some <| (pointsAt r p).filterMap fun (pt, i, j) => do
          let node ← (r.calls.points.bodies.prog[i]?).bind (·.nodes[j]?)
          return ((r.code.siteAt pt).isSome, (i, j), writesListed node.evs
            (writtenPaths r.calls.functions r.calls.nodeStates (views r) i j) (← s) acts)

/-- For each call that writes through a reference, the points it stands at. -/
def calledWrites (p : SourceProgram) : Option (List (List Listed)) :=
  (readParallel (Review2428.choose p) p).toOption.map fun (r : Parallel) =>
    (r.symbolic.calls ObligationProblem.derives).filterMap fun (p, s, info) => do
      let s ← s
      guard !(Kernel.callWrites r.input.chapterSetting info s.canon).isEmpty
      return (pointsAt r p).map fun (pt, i, j) => ((r.code.siteAt pt).isSome, (i, j),
        info.writesListed s (contributedPaths r.calls.functions r.calls.nodeStates (views r) i j))

/-- `ListedAt` of these points. Without `member`, a launch is asked for its own node. -/
def listed (member : Bool) (points : List Listed) : Bool :=
  points.all fun (launched, (i, j), _) => points.any fun (_, (i', j'), ok) =>
    ok && i == i' && (j == j' || member && launched)

#guard Review2428.faults fill == []
#guard Review2428.faults calls == []

-- The writes are missing where a site is launched, and only there.
#guard [acts fill, calledWrites calls].all fun found => found.any fun xs =>
  let all := xs.flatten
  all.any (fun x => x.1) && all.any (fun x => !x.1) && all.all fun x => x.1 != x.2.2

-- The member's node has those of the launch, which the launch's own does not.
#guard [acts fill, calledWrites calls].all fun found =>
  found.any fun xs => xs.all (listed true) && !xs.all (listed false)

-- A launch is not excused where no member lists the writes.
#guard !listed true [(true, (0, 1), false), (false, (0, 2), false)]
#guard !listed true [(true, (0, 1), false), (false, (1, 2), true)]
#guard !listed true [(false, (0, 1), false), (false, (0, 2), true)]

end Kernel.ReadProgram.Fixtures.LaunchedWrites
