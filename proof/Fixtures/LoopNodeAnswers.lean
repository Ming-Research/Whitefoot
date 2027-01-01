import Fixtures.ParallelLaws
import Whitefoot.Realizes

/-! # The questions answered yes at a launched loop's update, header and launch nodes

Each program has one loop. At each node the questions range over the captured
symbols and the places that the body and the node's entering state name. The
answers are the ones the reader gives the node, the function's row included.
The judgment permits no site at the second loop, so its site is given by hand. -/

namespace LoopNodeAnswers
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
local instance : DecidableEq Ty := Ty.decEq

/-- A reference formed before the loop and read by every iteration. -/
def outside := bundle "fn main(a: &Array<u64, 4>, w: &u64, k: u64) -> result: unit reads(a[k]), writes(w) contract {
  requires k < 4_u64;
} {
  set w^ = 1_u64;
  let r = &a^[k];
  for (
    i in 1_u64..3_u64
  ) {
    let x = r^;
  }
  return unit;
}
"

/-- The last node of each iteration takes an element out of a window to which
the iteration holds a reference. -/
def taking := bundle "fn last(window: &Slots<u64, 2>) -> taken: u64 writes(window.last), writes(window.len) contract {
  requires window^.len == 2_u64;
  ensures window^.len == 1_u64;
} {
  let x = take_back(window: window);
  return x;
}

fn main() -> result: unit pure {
  for (
    i in 1_u64..3_u64
  ) {
    let s = slots_new::<u64, 2>();
    place_back(window: &s, value: i);
    place_back(window: &s, value: i);
    let e = &s[0_u64];
    let x = last(window: &s);
  }
  return unit;
}
"

def rootText : SRoot → String
  | .binding x => x
  | .refParam x => x ++ "^"
  | .constant x => "const " ++ x
  | .state x => "state " ++ x

def placeText (p : RPlace Ty) : String :=
  rootText p.root ++ String.join (p.steps.map fun
    | .deref => "^"
    | .index _ i => s!"[{i}]"
    | .measure m => s!".measure {m}"
    | s => " " ++ (reprStr s.syms) ++ " other step")

def queryText : Query Ty → String
  | .ne a b => s!"{a} != {b}"
  | .lt a b => s!"{a} < {b}"
  | .le a b => s!"{a} <= {b}"
  | .ltLen i p => s!"{i} < len {placeText p}"
  | .leLen i p => s!"{i} <= len {placeText p}"
  | .ltPageCount _ i p => s!"{i} < pages {placeText p}"
  | .pageFilled _ i _ p => s!"filled {i} {placeText p}"
  | .variant p v => s!"{placeText p} is {v}"
  | .apart p q => s!"{placeText p} apart {placeText q}"

def locPlaces : Loc Ty → List (RPlace Ty)
  | .path p => [p]
  | .cover a _ s _ => [a, { a with steps := a.steps ++ s }]

/-- At a node: its source phase, whether the reader has a state there, the
questions other than separations answered yes, the separations answered yes,
and those of both that change what the node's events do. -/
structure Row where
  phase : Nat
  state : Bool
  values : List String
  apart : List String
  used : List String
  deriving Repr, DecidableEq

def rows (r : Parallel) : List Row :=
  letI := r.built.typeSys
  Id.run do
  let ps := r.calls.points
  let bodies := ps.bodies.prog
  let name := fun k => (ps.bodies.parts[k]?.map Prod.fst).getD ""
  let pr := fun k j q => (r.calls.functions.fn? (name k)).any fun f =>
    ((r.calls.nodeStates (name k) j).withRow f.boundary).pr q
  let states := statesOf r.symbolic ObligationProblem.derives
  let mut out := []
  for fn in List.range bodies.length do
    if name fn == "main" then
      if let some b := bodies[fn]? then
        for j in List.range b.nodes.length do
          if let some (c, a, node) := nodeAt? r.calls.cells bodies pr fn j then
            let locs := a.holders.flatMap fun h =>
              h.targets ++ h.dependencies.flatMap fun d => [d.target, d.selector]
            let named := b.nodes.flatMap fun n => n.evs.flatMap Ev.places
            let places := ((named ++ locs.flatMap locPlaces).flatMap fun p =>
              (List.range (p.steps.length + 1)).map fun n => { p with steps := p.steps.take n }).eraseDups
            let syms := (b.syms.map (·.1) ++ (List.range b.offsets.size).map Sym.at ++
              places.flatMap (·.steps.flatMap StepR.syms) ++ locs.flatMap Loc.syms).eraseDups
            let parts := (places.filterMap fun p => match p.steps with
              | [] => none
              | _ => some p)
            let asked : List (Query Ty) :=
              (syms.flatMap fun x => syms.flatMap fun y => [.ne x y, .lt x y, .le x y]) ++
              (syms.flatMap fun x => places.flatMap fun p =>
                [.ltLen x p, .leLen x p, .ltPageCount .unit x p]) ++
              (parts.flatMap fun p => [.variant p 0, .variant p 1]) ++
              (places.flatMap fun p => places.map fun q => .apart p q)
            let run := fun (answer : Query Ty → Bool) =>
              node.evs.foldl (fun (s : AState Ty × Nat) e =>
                let t := evStep { c with pr := fun _ => answer } s.1 e
                (t.1, s.2 + t.2.length)) (a, 0)
            let yes := asked.filter (pr fn j)
            let used := yes.filter fun q =>
              decide (run (fun x => x != q && pr fn j x) ≠ run (pr fn j))
            let pt := ps.sourcePoint fn j
            out := out ++ [{
              phase := (pt.map (·.phase)).getD 0
              state := pt.any fun p => (states.lookup (SPt.of p)).isSome
              values := ((yes.filter (!·.isApart)).map queryText).eraseDups
              apart := ((yes.filter (·.isApart)).map queryText).eraseDups
              used := used.map queryText }]
  return out

/-- A program read with the given sites. -/
def readAt (p : SourceProgram) (sites : List SourceSite) : Option Parallel := do
  let b := builtOf given p
  let o := outerOf b
  let calls ← (readCallsChecked b o sites).toOption
  return ⟨b, o, calls, certificates given p calls.points.code.base.params, []⟩

def site (q : SPos) : SourceSite := { fn := "main", first := q, count := 1, form := .loop }

/-- The rows of the header and the launch, both of phase 2 in the source, and
of the update. -/
def between (r : Parallel) : List Row := (rows r).filter fun x => x.phase == 2 || x.phase == loopLaunchPhase

def separate : List String := ["w^ apart a^[0]", "a^[0] apart w^"]

-- The function's row separates two reference parameters at every node. No
-- question about the captured offset is answered yes: its term is known only at
-- the node that captures it, where the question whether it is in bounds is.
#guard (readParallel given outside).toOption.any fun r =>
  r.unread.isEmpty && r.code.sites.map (fun s => (s.first, s.count)) == [([2], 1)] &&
    between r == [⟨2, true, [], separate, []⟩, ⟨2, true, [], separate, []⟩,
      ⟨loopLaunchPhase, false, [], separate, []⟩] &&
    (rows r).any fun x => x.values.contains "0 < len a^"

-- No state is read at the update of a loop that is a site, so nothing but the
-- row answers yes there. The header and the launch compare the literal offset
-- with itself. Whether the element kept is within the length is answered only
-- at the node that forms its reference: the reader answers a question about a
-- length only where an event of the node asks it.
#guard (readAt taking [site [0]]).any fun r =>
  between r == [⟨2, true, ["0 <= 0"], [], []⟩, ⟨2, true, ["0 <= 0"], [], []⟩, ⟨loopLaunchPhase, false, [], [], []⟩] &&
    ((rows r).filter fun x => x.values.contains "0 < len s@[0, 0, 0]").map (·.phase) == [0]

-- The same loop run in order has a state at its update.
#guard (readAt taking []).any fun r => (rows r).any fun x => x == ⟨3, true, ["0 <= 0"], [], []⟩

end LoopNodeAnswers
