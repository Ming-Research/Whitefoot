import Lean
import Fixtures.LaunchedWrites

namespace Kernel.ReadProgram.Fixtures.TmpPages
open LaunchedWrites

local instance : DecidableEq Ty := Ty.decEq

def paged : SourceProgram := Declarations.extra "fn probe(cells: &Paged<u8>) -> result: unit writes(cells) contract {
  requires cells^.pages.len > 0_u64;
  requires cells^.pages[0_u64].len > 0_u64;
} {
  set cells^.pages[0_u64][0_u64] = 1_u8;
  return unit;
}"

def nested : SourceProgram := Declarations.extra "fn probe(cells: &Array<Array<u8, 2>, 2>) -> result: unit writes(cells) {
  set cells^[0_u64][0_u64] = 1_u8;
  return unit;
}"

def tags (l : Loc Ty) : String :=
  let t := fun (p : RPlace Ty) => s!"{reprStr p.root} {reprStr (p.steps.map StepR.tag)}"
  match l with
  | .path p => t p
  | .cover a _ s _ => s!"cover {t a} {reprStr (s.map StepR.tag)}"

def paths (r : Parallel) : List String :=
  (r.symbolic.transfers ObligationProblem.derives).flatMap fun (p, _, acts) =>
    acts.filterMap fun (a : Act r.input.chapterSetting) =>
      match a with
      | .through x path _ _ => some s!"PAGES state {p.fn} {reprStr p.pos} {p.phase} {x} {reprStr path}"
      | _ => none

def events (r : Parallel) : List String :=
  let ps := r.calls.points
  let bs := ps.bodies.prog
  let vm := views r
  let st := r.calls.nodeStates
  let tc := r.calls.cells
  let fs := r.calls.functions
  letI := r.built.typeSys
  let pr := fun k j q => (fs.fn? (vm.name k)).any fun f => ((st (vm.name k) j).withRow f.boundary).pr q
  (List.range bs.length).flatMap fun fn =>
    match bs[fn]? with
    | none => []
    | some b =>
      let an := analyzeBody tc (pr fn) b
      (List.range b.nodes.length).flatMap fun j =>
        match (an.pass.ins[j]?).bind id, b.nodes[j]? with
        | some s, some node =>
          let c : Ctx Ty := { tc, pr := pr fn, body := b, node := j, counted := countedAt b j }
          let o := st (vm.name fn) j
          let given := match viewAt fs st vm fn j with
            | some (_, v, n, _) => nodeContributes fs v n
            | none => []
          (node.evs.foldl (fun (acc : List String × AState Ty) e =>
            (acc.1 ++ (if accessesAt fs st vm fn c acc.2 e then [] else
              (e.assigned.map fun p => s!"PAGES assigned {vm.name fn} {j} {tags (.path p)}") ++
              ((evAccesses oneRead c acc.2 0 e).flatMap fun a => a.locs.map fun l =>
                s!"PAGES access {vm.name fn} {j} {a.kind != .read} {o.sameAccess given (a.kind != .read) (a.ofTotal c) l} {tags l}") ++
              ((e.sourceReads c acc.2).map fun l => s!"PAGES named {vm.name fn} {j} {o.namesRead given l} {tags l}") ++
              given.map fun a => s!"PAGES path {vm.name fn} {j} {a.write} {o.stepwise a.path} {reprStr a.path} => {((o.resolve a.path).map tags).getD "none"}"),
             (evStep c acc.2 e).1)) ([], s)).1
        | _, _ => []

run_cmd do
  let mut out := ""
  for (n, p) in [("paged", paged), ("nested", nested)] do
    match readParallel (Review2428.choose p) p with
    | .error e => out := out ++ s!"PAGES {n} error {e.length}\n"
    | .ok r => out := out ++ s!"PAGES {n} {Review2428.faults p} unread {r.unread.length}\n" ++
        "\n".intercalate (paths r ++ events r) ++ s!"\nPAGES writes {reprStr (acts p)}\n"
  Lean.logInfo out

end Kernel.ReadProgram.Fixtures.TmpPages
