import Fixtures.ParallelExecution

namespace ParallelPaths
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
open ParallelLaws ParallelRuntime ParallelExecution
def trip := prog "  invariant first: 0_u64 <= 1_u64;
  invariant second: 1_u64 <= 2_u64;
  invariant third: 2_u64 <= 3_u64;
"
def middle := prog "  let a = 1_u64;
  invariant mid: 0_u64 <= a;
"
def branch := bundle "fn main() -> result: unit pure {
  invariant first: 0_u64 <= 1_u64;
  if 1_u64 < 2_u64 {
    return unit;
  } else {
    return unit;
  }
}
"
def afterReturn := prog "  return unit;
  invariant late: 0_u64 <= 1_u64;
"
def mul := prog "  for (
    j in 3_u64..6_u64
  ) {
    let a = j * j;
    let b = j;
  }
"
def layout (p : SourceProgram) := do
  let r ← (readParallel given p).toOption
  let layout := r.calls.points.layout r.built r.outer
  let pt : SourcePt := Code.entry r.code
  let v ← (← r.calls.functions.fn? "main").body
  return (layout.entry "main" == some pt, layout.site pt, firstExecution v v.vertices v.entry, v.entry,
    v.nodes.length, impossibleEntry r, expectedViews (testViews r))

open ParallelVariants
def twoArgs (a b : String) := bundle ("fn pick(x: u64, y: u64) -> result: u64 pure {
  return x;
}

fn main(items: &Array<u64, 4>) -> result: unit reads(items) {
  let i = 2_u64;
  let j = 1_u64;
  let a = pick(x: items^[" ++ a ++ "], y: items^[" ++ b ++ "]);
  let b = pick(x: items^[" ++ b ++ "], y: items^[" ++ a ++ "]);
  return unit;
}
")
def same := twoArgs "i" "i"
def swapped := twoArgs "i" "j"
def mix := twoArgs "i" "3_u64"
def structArg := bundle ("struct Packet {
  a: Array<u64, 4>;
}

" ++ argText "Packet" "buffer^.a[i]")
def deep := bundle (((argText "Array<u64, 4>" "buffer[buffer[buffer[i]]]").replace "buffer: &" "buffer: ").replace "reads(buffer)" "pure")
def repeated := argProgram "Array<Array<u64, 4>, 4>" "buffer^[i][i]"

-- Look at the exact edges, including paths between two executable siblings.
#guard graph trip == some (0,2,[4,5,6,0],1,[[1],[],[4],[],[5],[6],[0]],none)
#guard graph middle == some (0,4,[0,6,1],3,[[6],[2],[3],[],[0],[],[1]],none)
#guard graph branch == some (0,4,[10,0,1,2],3,[[5,6],[3],[3],[],[10],[1],[2],[],[7],[7],[0]],none)
#guard (graph afterReturn).any fun (_,_,_,_,_,failure) => failure == some (.unreachable 5)

-- Actual layout entry and the structural vertex before it.
#guard [loneReturn,trip].all fun p => layout p == some (true,some ("main",0),some 0,2,1,true,true)
#guard [middle,branch].all fun p => layout p == some (true,some ("main",0),some 0,4,3,true,true)

-- Preserve the two refutations of the original direct-edge requirement.
def DirectControl {C P T K : Type} [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) : Prop :=
  (∃ (fn : String) (f : Fn T K) (b : BodyView T), prog.fn? fn = some f ∧ f.body = some b ∧
    r.entry fn = some (Code.entry c) ∧ r.site (Code.entry c) = some (fn, b.entry)) ∧
  (∀ (fn : String) (f : Fn T K) (b : BodyView T) (e : P),
    prog.fn? fn = some f → f.body = some b → r.entry fn = some e → r.site e = some (fn, b.entry)) ∧
  (∀ (pt : P) (act : ActId) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T),
    r.site pt = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    RowEnds (fun ctl =>
        (∀ n ∈ ctl.continuations,
          (∃ j, r.site n = some (fn, j) ∧ j ∈ b.succ i) ∨ r.memberEnd n = some fn) ∧
        ∀ n ∈ ctl.memberEntries,
          (∃ j, r.site n = some (fn, j) ∧ j ∈ reachableVertices b) ∨ r.memberEnd n = some fn)
      (fun _ => True) (Code.rowAt c pt act)) ∧
  ∀ (fn : String) (f : Fn T K) (b : BodyView T), prog.fn? fn = some f → f.body = some b →
    b.numbered = true

theorem structuralMismatch {r : Parallel} {a : Realization Ty SourcePt}
    {f : Fn Ty RelClause} {v : BodyView Ty} {p : SourcePt}
    (fn : r.calls.functions.fn? "main" = some f) (body : f.body = some v)
    (entry : a.entry "main" = some p) (site : a.site p = some ("main",0)) (different : v.entry ≠ 0) :
    ¬ DirectControl r.code r.calls.functions a := by
  intro law
  have h := law.2.1 "main" f v p fn body entry
  rw [site] at h
  exact different (Prod.mk.inj (Option.some.inj h)).2.symm

-- Check every other bodiesAgree clause with the identity node map.
local instance : DecidableEq Ty := Ty.decEq
def withPath (r : Parallel) : Bool :=
  let ps := r.calls.points
  let vm : ViewMap := ⟨fun k => (ps.bodies.parts[k]?.map Prod.fst).getD "", fun _ j => j⟩
  functionsAll ps.bodies.prog r.calls.functions vm fun k b f =>
    match f.body with
    | none => b.nodes.isEmpty
    | some v => v.numbered && firstExecution v v.vertices v.entry == some (vm.node k 0) &&
      (List.range b.nodes.length).all fun j =>
        let st := r.calls.nodeStates (vm.name k) (vm.node k j)
        decide (vm.node k j < v.nodes.length) &&
          (decide (st.openedNames = b.atomicBinders) &&
            st.opened.all fun (x,t) => decide (b.decl? x = some (t,.ref)))
#guard [loneReturn,firstInvariant,firstStep,trip,middle,branch,mul,echo,pair,times,leading,inner,flat,serial,fromMain true,
  same,swapped,mix].all fun p => (readParallel given p).toOption.any fun r =>
    r.unread.isEmpty && withPath r && expectedViews (testViews r)

#guard (readParallel given mul).toOption.any fun r => enriched r && alternateState r
#guard !(readParallel given trip).toOption.any enriched
#guard results mul == some (0,[[0],[0,0,0]],true,true,true,28,
  [([0],19,some (7,19,19,false,false),true),([0,0,1],18,some (6,18,18,false,false),true)])

def hits (a b : List String) := some (0,[2,2],[(true,[a]),(true,[b])])
#guard calls swapped == hits ["items^","i@[0]","items^","j@[1]"] ["items^","j@[1]","items^","i@[0]"]
#guard calls same == hits ["items^","i@[0]","items^","i@[0]"] ["items^","i@[0]","items^","i@[0]"]
#guard calls mix == hits ["items^","i@[0]","items^"] ["items^","items^","i@[0]"]
#guard [swapped,same,mix].all fun p =>
  names p == some ([2,3].map fun j => [(s!"[{j}].0 argument x offset 0","@pos1"),
    (s!"[{j}].0 argument y offset 0","@pos0")]) &&
  (reached p input formed).any fun (done,ps) =>
    done && (ps.filter fun (pos,_,inside,_) => inside && (pos == [2] || pos == [3])).length == 2

#guard names structArg == some ([1,2].map fun j => [(s!"[{j}].0 argument x offset 1","@pos0")])
#guard names deep == some ([1,2].map fun j =>
  let x := s!"[{j}].0 argument x offset 0"
  [(x ++ " offset 0 offset 0","@pos2"),(x ++ " offset 0","@pos1"),(x,"@pos0")])
#guard calls deep == some (0,[],List.replicate 2 (true,[["buffer","i@[0]","buffer","buffer"]]))
#guard calls repeated == some (0,[],List.replicate 2 (true,[["buffer^","i@[0]","i@[0]"]]))
#guard names repeated == some ([1,2].map fun j =>
  let x := s!"[{j}].0 argument x offset "
  [(x ++ "0","@pos1"),(x ++ "1","@pos0")])

-- Inspect site identity and try to corrupt the name map on both actual calls.
def separateNames (p : SourceProgram) : Bool := Id.run do
  let .ok r := readParallel given p | return false
  let some body := r.calls.readings.lookup "main" | return false
  let mut sites := []
  for j in [:body.view.nodes.length] do
    for (q,_) in r.symbolic.table do
      if let some x := r.transferAt "main" j q then
        let [a,b] := x.names | return false
        if (translateIndex [a,a,b] (.index a.action)).isSome then return false
        if (x.raw.mapM (translateAccess [b])).isSome then return false
        if (r.indexNames body j x.pt [] x.info).isSome then return false
        if a.site.start >= b.site.start then return false
        sites := a.site :: b.site :: sites
  return sites.eraseDups.length == 4
#guard [same,swapped,mix].all separateNames
end ParallelPaths

namespace ParallelPaths
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ParallelVariants ParallelRuntime

def continuation (src : SourceProgram) := do
  let r ← (readParallel given src).toOption
  let l := r.calls.points.layout r.built r.outer
  let m := Machine.start r.code
  let st ← m.strand? []
  let f ← st.frames.head?
  let some (fn,j) := l.site f.point | none
  let .ok _ _ ctl := execRow st.reach (Code.rowAt r.code f.point f.act) m.store [] | none
  let [q] := ctl.continuations | none
  let v ← (← r.calls.functions.fn? fn).body
  return (j, v.succ j, (v.succ j).map (firstExecution v v.vertices), l.site q, r.memberEnd q)
def ordinary := prog "  let a = 1_u64;
"
def boundIndex := bundle ((argText "Array<u64, 4>" "buffer^[i]").replace
  "fn read(buffer: &Array<u64, 4>) -> result: unit reads(buffer) {\n  let i = 1_u64;"
  "fn read(buffer: &Array<u64, 4>, i: u64) -> result: unit reads(buffer) {")
def constantIndex := bundle ("const k: u64 = 2_u64;

" ++ argText "Array<u64, 4>" "buffer^[k]")
def loopIndex := bundle "fn echo(x: u64) -> result: u64 pure {
  return x;
}

fn main(items: &Array<u64, 4>) -> result: unit reads(items) {
  for (
    i in 0_u64..4_u64
  ) {
    let a = echo(x: items^[i]);
    let b = echo(x: items^[i]);
  }
  return unit;
}
"

-- DirectControl also requires direct edges between consecutive machine points.
#guard continuation ordinary == some (0,[1],[some 1],some ("main",1),none)
#guard continuation middle == some (0,[6],[some 1],some ("main",1),none)
theorem continuationMismatch {r : Parallel} {a : Realization Ty SourcePt}
    {f : Fn Ty RelClause} {v : BodyView Ty} {p q : SourcePt} {act reach store events store' ctl}
    (fn : r.calls.functions.fn? "main" = some f) (body : f.body = some v)
    (source : a.site p = some ("main",0)) (dest : a.site q = some ("main",1))
    (notEnd : a.memberEnd q = none) (different : 1 ∉ v.succ 0)
    (row : execRow reach (Code.rowAt r.code p act) store [] = .ok store' events ctl)
    (cont : q ∈ ctl.continuations) : ¬ DirectControl r.code r.calls.functions a := by
  intro law
  have atRow := law.2.2.1 p act "main" 0 f v source fn body
  rcases (atRow.exec row).1 q cont with ⟨j,h,mem⟩ | ended
  · rw [dest] at h
    cases h
    exact different mem
  · rw [notEnd] at ended
    contradiction

#guard calls boundIndex == some (0,[],List.replicate 2 (true,[["buffer^","i"]]))
#guard names boundIndex == some ([0,1].map fun j => [(s!"[{j}].0 argument x offset 0","i")])
#guard calls constantIndex == some (0,[3],List.replicate 2 (true,[["buffer^"]]))
#guard calls loopIndex == some (0,[1,2],List.replicate 2 (true,[["items^","i@[0, 0]"]]))
#guard names loopIndex == some ([0,1].map fun j => [(s!"[0, 0, {j}].0 argument x offset 0","@pos0")])
#guard (ParallelExecution.reached loopIndex ParallelExecution.input ParallelExecution.formed).any fun (done,ps) =>
  done && ([0,1].all fun k =>
    (ps.filter fun (pos,_,inside,_) => inside && pos == [0,0,k]).length >= 4)

-- Derive the translated evidence from the transfer alone.
open CallPlaces
example {r : Parallel} {fn : String} {j : Nat} {q : SPt} (x : NodeTransfer r fn j q) :
    ∃ xs, (actualAccesses x.before x.info).bind (List.mapM (translateAccess x.names)) = some xs ∧
      Evaluated x.boundary {x.info with valueAccesses := xs} x.site.args operandPath (operand x.boundary x.site.args) := by
  have got : (actualAccesses x.before x.info).bind (List.mapM (translateAccess x.names)) =
      some (observedCall x.boundary x.site.args x.info).valueAccesses := by
    rw [x.decoded]
    exact x.recovered
  exact ⟨_,got,x.actualEvaluation got⟩

end ParallelPaths

namespace ParallelPaths
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ParallelLaws
-- The path check must still reject an opened root that the body lacks.
def strayRoot (r : Parallel) : Parallel :=
  let bad := r.calls.readings.map fun (fn,b) =>
    (fn,{ b with states := b.states.map fun st => { st with opened := [("stray",Ty.u64)] } })
  {r with calls := {r.calls with readings := bad}}
#guard [loneReturn,pair].all fun p => (readParallel given p).toOption.any fun r =>
  let bad := strayRoot r
  withPath r && testViews bad == (List.replicate 15 true).set 2 false && entriesRelated bad && !withPath bad
end ParallelPaths

namespace ParallelPaths
open Kernel

private def graph (edges : Nat → List Nat) : BodyView Ty where
  nodes := [.other, .other]
  statements := [0,1]
  entry := 2
  vertices := 4
  normalExit := 0
  returnSink := 1
  succ := edges
  contributes _ := []

private def first (edges : Nat → List Nat) :=
  let b := graph edges
  firstExecution b b.vertices b.entry

#guard first (fun | 2 => [3] | 3 => [0] | _ => [1]) == some 0
#guard first (fun | 2 => [0,1] | _ => [0]) == none
#guard first (fun | 2 => [4] | _ => [0]) == none
#guard first (fun | 2 => [3] | _ => [2]) == none
#guard first (fun | 2 => [1] | _ => [0]) != some 0

end ParallelPaths
