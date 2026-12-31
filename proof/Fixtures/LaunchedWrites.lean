import Fixtures.CallBoundaries

/-!
# The node a run is launched at (PAR-1, STATE-5)

Two statements that write apart are launched together. The point that launches
them and the entry of the first member are one point of the symbolic code
(`SPt.of`), but two nodes of the body: the launch has no event of its own. So
`WriteActsListed` and `CallWritesListed`, which ask every point of an edge's
source for the write, are false of such a program at its launch, and hold at
every point where no site is launched.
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

/-- For each point the acts or the call of which write through a reference,
whether a site is launched there and whether chapter 9 lists the writes. -/
def acts (p : SourceProgram) : Option (List (Bool × Bool)) :=
  (readParallel (Review2428.choose p) p).toOption.map fun (r : Parallel) =>
    (r.symbolic.transfers ObligationProblem.derives).flatMap fun (p, s, acts) =>
      if !acts.any fun (a : Act r.input.chapterSetting) => a matches .through .. then [] else
        (pointsAt r p).filterMap fun (pt, i, j) => do
          let node ← (r.calls.points.bodies.prog[i]?).bind (·.nodes[j]?)
          return ((r.code.siteAt pt).isSome, writesListed node.evs
            (writtenPaths r.calls.functions r.calls.nodeStates (views r) i j) (← s) acts)

def calledWrites (p : SourceProgram) : Option (List (Bool × Bool)) :=
  (readParallel (Review2428.choose p) p).toOption.map fun (r : Parallel) =>
    (r.symbolic.calls ObligationProblem.derives).flatMap fun (p, s, info) =>
      (pointsAt r p).filterMap fun (pt, i, j) => do
        let s ← s
        guard !(Kernel.callWrites r.input.chapterSetting info s.canon).isEmpty
        return ((r.code.siteAt pt).isSome,
          info.writesListed s (contributedPaths r.calls.functions r.calls.nodeStates (views r) i j))

#guard Review2428.faults fill == []
#guard Review2428.faults calls == []

-- The writes are missing where a site is launched, and only there.
#guard (acts fill).any fun xs => xs.contains (true, false) && xs.contains (false, true) && xs.all fun x => x.1 != x.2
#guard (calledWrites calls).any fun xs =>
  xs.contains (true, false) && xs.contains (false, true) && xs.all fun x => x.1 != x.2

end Kernel.ReadProgram.Fixtures.LaunchedWrites
