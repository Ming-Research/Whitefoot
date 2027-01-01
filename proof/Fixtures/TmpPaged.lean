import Lean
import Fixtures.PagedWrites

namespace Kernel.ReadProgram.Fixtures.TmpPaged

def relText : Rel → String
  | .cmp _ a b => s!"cmp {a.key} {b.key}"
  | .defined q a b => s!"defined {q} {a.key} {b.key}"
  | _ => "relation"

def statedText : Stated → String
  | .rel r => relText r
  | .range _ => "range"

def owedText : Obligation → String
  | .defined p i t => s!"defined {reprStr p} {i} {t.key}"
  | .scopedDefined p i _ t => s!"scoped {reprStr p} {i} {t.key}"
  | .holds p i s _ => s!"holds {reprStr p} {i} {statedText s}"
  | .routed i _ s => s!"routed {i} {statedText s}"
  | .entails ps s => s!"entails {ps.map statedText} {statedText s}"

def faultText : SiteFault → String
  | .noState => "no state"
  | .unread w => s!"unread {w}"
  | .operation v => s!"operation {reprStr v}"
  | .obligation o => s!"obligation {owedText o}"
  | .unformed f => s!"unformed {reprStr f}"
  | .shadowing n => s!"shadowing {n}"
  | .repeated n => s!"repeated {n}"

def show_ (r : Parallel) : List String :=
  let c := r.symbolic
  let derive : State r.input.chapterSetting → Obligation → Bool := ObligationProblem.derives
  let states := statesOf c derive
  (stateRejections r.params r.built.source c derive).map (fun x => s!"PAGED state {x.point.fn} {reprStr x.point.pos} {x.point.phase} {faultText x.fault}") ++
  (unformedSteps c derive states).map (fun p => s!"PAGED step {p.fn} {reprStr p.pos} {p.phase}") ++
  (r.symbolic.transfers derive).flatMap fun (p, _, acts) => acts.filterMap fun a => match a with
    | .measureThrough n x path m => some s!"PAGED measure {p.fn} {reprStr p.pos} {p.phase} {n} {x} {reprStr path} {m}"
    | .through x path _ _ => some s!"PAGED write {p.fn} {reprStr p.pos} {p.phase} {x} {reprStr path}"
    | _ => none

def countOnly : SourceProgram := Declarations.extra "fn fill(cells: &Paged<u8>) -> result: u64 reads(cells) contract {
  requires cells^.pages.len > 0_u64;
} {
  return cells^.pages[0_u64].len;
}"

run_cmd do
  let mut out := ""
  for (n, p) in [("paged", PagedWrites.paged), ("count", countOnly)] do
    match readParallel (Review2428.choose p) p with
    | .error e => out := out ++ s!"PAGED {n} error {e.length}\n"
    | .ok r => out := out ++ s!"PAGED {n} {Review2428.faults p}\n" ++ "\n".intercalate (show_ r) ++ "\n"
  Lean.logInfo out

end Kernel.ReadProgram.Fixtures.TmpPaged
