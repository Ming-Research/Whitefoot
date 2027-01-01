import Whitefoot.Delivery
import Whitefoot.Grammar

/-!
# Comparing a case with the syntactic stages

What the lexical and grammar judgments give a conformance case, and the
outcomes under which a case that a rule rejects agrees with them, as
`lake exe syntax` and `lake exe reader` read them. Which rule a class's failure
cites is attribution and is not compared.
-/

open Kernel

/-- A string of characters. -/
def ofChars (cs : List Char) : String := cs.foldl String.push ""

/-- What a judgment gives a case: a syntactic class that fails, or a pass of
every syntactic stage, which leaves the verdict to a later stage. -/
inductive CaseOutcome where
  | fails (c : SyntaxClass)
  | later
  deriving BEq, Repr

/-- The rules that own a production of the grammar. -/
def productionOwners : List String := (grammar.map (·.owner)).eraseDups

/-- The outcomes under which a case that a rule rejects agrees with the
syntactic stages: each class that the rule's conditions fall in, and a pass
when a later stage judges one of them. -/
def ruleOutcomes (r : String) : List CaseOutcome :=
  match r with
  | "FORM-1" => [.fails .raw, .fails .derivation]
  | "FORM-2" => [.fails .rendering]
  | "FORM-3" => [.fails .raw, .fails .membership, .fails .derivation]
  | "FORM-4" => [.fails .raw]
  | "FORM-5" => [.fails .raw, .fails .membership, .fails .derivation]
  | "FORM-7" => [.fails .value]
  | "FORM-8" => [.fails .raw]
  | "GRAM-1" => [.fails .membership]
  | "GRAM-2" | "GRAM-3" | "GRAM-4" | "GRAM-5" | "GRAM-9" => [.fails .derivation]
  | "MOD-13" => [.fails .derivation, .later]
  | _ => if productionOwners.contains r then [.fails .derivation, .later] else [.later]

/-- A failure as a short line. -/
def showFailure (f : SyntaxFailure) : String :=
  let what := if f.what.toList.length > 60 then ofChars (f.what.toList.take 60) ++ "..." else f.what
  s!"{repr f.cls} {f.rule} at {f.start}..{f.stop}: {what}"

/-- The first offset at which two byte sequences differ. -/
def firstDifference : List Nat → List Nat → Nat → Nat
  | a :: xs, b :: ys, i => if a == b then firstDifference xs ys (i + 1) else i
  | _, _, i => i

/-- Bytes shown on one line, LF written `\n`. -/
def showBytes (bs : List Nat) : String :=
  bs.foldl (fun s b => if b == 0x0A then s ++ "\\n" else s.push (Char.ofNat b)) ""

/-- What the syntactic stages and GIVE-1 give a case. -/
structure CaseJudgment where
  /-- Each failing segment of any record; when every segment passes, each
  record whose complete derivation fails; when every record derives, each
  record whose bytes differ from its canonical rendering. -/
  units : List (String × List SyntaxFailure)
  /-- When every syntactic stage passes, GIVE-1's failures. -/
  give : List String

/-- The judgment of a case's records. -/
def judgeCase (records : List (String × RecordKind × Bytes)) : CaseJudgment :=
  let verdicts := records.map fun (name, kind, bs) => (name, bs, judgeRecord kind bs)
  let segs := verdicts.flatMap fun (name, _, v) =>
    match v with
    | .segment fs => fs.map fun f => (name, f)
    | _ => []
  if !segs.isEmpty then { units := segs, give := [] }
  else
    let complete := verdicts.filterMap fun (name, _, v) =>
      match v with
      | .complete e => some (name, [e])
      | _ => none
    if !complete.isEmpty then { units := complete, give := [] }
    else
      let trees := verdicts.filterMap fun (name, bs, v) =>
        match v with
        | .derived t _ => some (name, bs, t)
        | _ => none
      let rendered := trees.filterMap fun (name, bs, t) =>
        let r := bytesOf (rendering t)
        if r == bs then none
        else
          let i := firstDifference bs r 0
          let what := s!"has `{showBytes ((bs.drop i).take 24)}`, renders `{showBytes ((r.drop i).take 24)}`"
          let f : SyntaxFailure := ⟨.rendering, "FORM-2", i, i, what⟩
          some (name, [f])
      if !rendered.isEmpty then { units := rendered, give := [] }
      else { units := [], give := trees.flatMap fun (_, _, t) => giveFailures t }

/-- The classes a failing unit admits. -/
def unitClasses (fs : List SyntaxFailure) : List SyntaxClass := (fs.map (·.cls)).eraseDups

/-- The comparison of one case: a difference, or none. -/
def compareCase (expect : String) (rejections : List String) (j : CaseJudgment) : Option String :=
  let units := j.units
  let model : List CaseOutcome :=
    if units.isEmpty then [.later] else (units.flatMap fun (_, fs) => unitClasses fs).eraseDups.map .fails
  let shown := if units.isEmpty then
      (if j.give.isEmpty then "passes every syntactic stage and GIVE-1"
       else s!"passes every syntactic stage, fails GIVE-1: {j.give.headD ""}")
    else "; ".intercalate (units.take 3 |>.map fun (n, fs) => s!"{(n.splitOn "/").getLast!}: {showFailure fs.head!}")
  if expect == "accept" || expect == "run" then
    if units.isEmpty && j.give.isEmpty then none else some s!"expected {expect}, the model {shown}"
  else
    let allowed := rejections.map fun r => (ruleOutcomes r).eraseDups
    let eachMet := allowed.all fun a => a.any model.contains
    let eachUnit := units.all fun (_, fs) =>
      (unitClasses fs).any fun c => allowed.any fun a => a.contains (.fails c)
    let giveOnly := !rejections.isEmpty && rejections.all (· == "GIVE-1")
    if eachMet && eachUnit && (!giveOnly || !j.give.isEmpty) then none
    else some s!"expected a rejection by {rejections}, the model {shown}"
