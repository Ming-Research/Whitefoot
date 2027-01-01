import Fixtures.ParallelLaws
import Whitefoot.Realizes

/-! # The questions answered yes at a launched loop's update, header and launch nodes

Each program has one loop. At each node the questions range over the captured
symbols and the places that the body and the node's entering state name. The
answers are the ones the reader gives the node, the function's row included. -/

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

/-- The last node of each iteration takes an element out of a window. -/
def taking := bundle "fn main() -> result: unit pure {
  for (
    i in 1_u64..3_u64
  ) {
    let s = slots_new::<u64, 2>();
    place_back(window: &s, value: i);
    let x = take_back(window: &s);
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

/-- At a node: its source phase, whether the reader has a state there, its
events, the questions other than separations answered yes, the separations
answered yes, and those of both that change what the node's events do. -/
structure Row where
  node : Nat
  phase : Nat
  state : Bool
  asked : Nat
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
              node := j, phase := (pt.map (·.phase)).getD 0
              state := pt.any fun p => (states.lookup (SPt.of p)).isSome
              asked := asked.length
              values := (yes.filter (!·.isApart)).map queryText
              apart := (yes.filter (·.isApart)).map queryText
              used := used.map queryText }]
  return out

def report (src : SourceProgram) :=
  (readParallel given src).toOption.map fun r =>
    (r.unread.length, r.code.sites.map fun s => (s.first, s.count), rows r)

/-- The events of each node, by their places. -/
def events (r : Parallel) := r.calls.points.bodies.prog.map fun b => b.nodes.map fun n =>
  (n.evs.map fun e => ((match e with
    | .init x _ => "init " ++ x
    | .assign .. => "assign"
    | .read _ => "read"
    | _ => "other"), e.places.map placeText), n.succ, n.back)

/-- Why the loop of `main` at `q` is a site or none. -/
def permission (r : Parallel) (q : SPos) :=
  let prm := r.code.base.params
  let src := r.code.base.source
  let s : SourceSite := { fn := "main", first := q, form := .loop }
  (sitePermitted prm src s, s.certificatesHold prm src, (s.members prm src).map fun ms =>
    (ms.map (fun x => (x.1.mayWait, x.1.leaves)), (s.view src (ms.map (·.1))).map fun v =>
      v.permits (judgesOf prm src ms (s.loops src))))

def loops (body : String) := bundle ("fn main() -> result: unit pure {
  for (
    i in 1_u64..3_u64
  ) {
" ++ body ++ "  }
  return unit;
}
")

#eval report outside
#eval (readParallel given outside).toOption.map events
#eval report taking
#eval [taking, loops "    let s = slots_new::<u64, 2>();\n",
  loops "    let s = slots_new::<u64, 2>();\n    place_back(window: &s, value: i);\n",
  loops "    let s = array_filled::<u64, 2>(value: i);\n    let x = s[1_u64];\n"].map fun p =>
    (readParallel given p).toOption.map fun r => (r.unread.length, permission r [0])

end LoopNodeAnswers
