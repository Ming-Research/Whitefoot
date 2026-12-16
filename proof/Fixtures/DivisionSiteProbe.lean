import Whitefoot.FirstCaseState
import Whitefoot.FirstCaseDivision
import Whitefoot.FirstCaseProof.DivisorRead

/-!
# A diagnostic for item #1175, not a check

Reads natively what `divisionSiteAt` (`FirstCaseDivisionFacts.lean`) reads of
each division variant at the division point, with its own copies of the
reading, and reports it as error messages.
-/

namespace DivisionSiteProbe

open Kernel

def symOf (c : SourceCodeK) : SrcCode firstCaseStateSetting :=
  srcCode c.params (stateParamsOf c.params c.source) c.source

def actsFrom {σ : StateSetting} (sym : SrcCode σ) (p : SPt) : List (List (Act σ)) :=
  sym.table.flatMap fun (_, into) =>
    match into with
    | .entry _ => []
    | .step q acts => if q == p then [acts] else []
    | .join _ _ inputs => inputs.filterMap fun (q, acts) => if q == p then some acts else none
    | .header q acts _ => if q == p then [acts] else []
    | .continuation q before _ _ => if q == p then [before] else []
    | .invariant q acts _ _ => if q == p then [acts] else []

def actText {σ : StateSetting} : Act σ → String
  | .lit n v _ => s!"lit {n}={match v with | .int _ _ z => toString z | _ => "v"}"
  | .read n r p => s!"read {n} {r} {p.length}"
  | .row n r args _ => s!"row {n} '{r}' {args}"
  | .through r _ _ v => s!"through {r} {v}"
  | .write r _ _ v => s!"write {r} {v}"
  | .branch c t s => s!"branch {c} {t} {s}"
  | .atomic r v _ _ => s!"atomic {r} {v}"
  | .form n r _ _ _ => s!"form {n} {r}"
  | .declare x r v ver => s!"declare {x} {r} {v} {ver}"
  | .leave r => s!"leave {r}"
  | _ => "other"

def factText (f : Fact) : String :=
  match f.stated with
  | .rel (.cmp op a b) =>
    let t : Term → String := fun
      | .name x => x
      | .lit _ _ z => toString z
      | _ => "?"
    s!"[{f.cond.length}] {t a} {reprStr op} {t b}"
  | _ => s!"[{f.cond.length}] {f.id}"

def report (c : SourceCodeK) : String :=
  let sym := symOf c
  let p := SPt.of divisionPoint
  let edges := actsFrom sym p
  let st? := stateAt sym firstCaseDerives p
  let into := (sym.table.lookup p).map fun
    | .entry _ => "entry" | .step q _ => s!"step from {q.pos} {q.phase}" | .join .. => "join"
    | .header .. => "header" | .continuation .. => "continuation" | .invariant .. => "invariant"
  let succs := sym.table.filterMap fun (q, i) =>
    match i with
    | .step r _ => if r.fn == p.fn then some s!"{q.pos}/{q.phase}<-{r.pos}/{r.phase}" else none
    | _ => none
  s!"state={st?.isSome} into={into} edges={edges.length} acts={edges.map (·.map actText)} " ++
    s!"roots={(st?.map (·.roots)).getD []} " ++
    s!"facts={(st?.map fun (st : State firstCaseStateSetting) => st.facts.map factText).getD []} " ++
    s!"steps={succs}"

def say (text : String) : IO Unit := throw (IO.userError text)

#eval say s!"guarded: {report guardedDivisionCode}"
#eval say s!"unguarded: {report unguardedDivisionCode}"

end DivisionSiteProbe
