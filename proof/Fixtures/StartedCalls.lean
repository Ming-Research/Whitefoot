import Fixtures.DeclaredPlaces
import Fixtures.FirstCaseStates
import Whitefoot.StateAcceptance

/-!
# The requirements of started calls (#1837)

A call owes its callee's requirements in the caller's state before the call's
transfer [REL-3, REL-6]. `spawn` evaluates the arguments in the starting
strand [WAIT-3], so a started call owes them at its start, whichever way it is
written, and never at its join. Its postconditions hold only from the join of
a binding statement on [CALL-6].

Each program below is read into its symbolic code, and the four checks of
`StateAcceptance.lean` are compared with what the draft gives: the points where
the flow stops, the calls not checked, the calls not formed, and the calls
rejected, each by its site. A site of phase 0 is the start and one of phase 5
the join. The first concurrent case and its two variants with a division are
checked under their own setting.
-/

namespace StartedCalls

open Kernel Fixture

/-- What the checks of a symbolic code found. -/
private structure Found where
  flow : List SourcePt := []
  missing : List (SPt × String) := []
  unformed : List (SPt × String) := []
  /-- Each rejected call's site, with the number of the requirement. -/
  rejected : List (String × Option Nat) := []
  deriving BEq, Repr

private def found {σ : StateSetting} (prm : Params) (sp : SourceStateParams σ) (src : Source) (c : SrcCode σ)
    (derives : State σ → Obligation → Bool) : Found :=
  let states := statesOf c derives
  { flow := incompleteFlow prm src c states
    missing := missingCalls prm sp src c
    unformed := unformedCalls c states
    rejected := (callRejections c derives).map fun r =>
      (r.site, match r.obligation with
        | .holds .requirement i _ _ => some i
        | _ => none) }

private def compared (what : String) (got want : Found) : List String :=
  if got == want then [] else [s!"{what}: found {repr got}, not {repr want}"]

/-! ## Programs with contracts -/

/-- `gate` returns only a value of at least 5 that is no more than its
argument, so its return says the argument is at least 5. `need` requires that
of its own argument. -/
private def decls := "fn gate(x: u8) -> out: u8 pure waits contract {\n  ensures out <= x;\n  ensures out >= 5_u8;\n} {\n" ++
  "  if x < 5_u8 {\n    loop {\n      continue;\n    }\n  }\n  return x;\n}\n\n" ++
  "fn need(v: u8) -> r: u8 pure waits contract {\n  requires v >= 5_u8;\n} {\n  return v;\n}\n\n"

/-- The body of `start`, which knows nothing of its parameter `a`. -/
private def program (body : List String) : String :=
  decls ++ "fn start(a: u8) -> total: u8 pure waits {\n" ++ "".intercalate (body.map (· ++ "\n")) ++ "  return a;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure waits {\n  let total = start(a: 7_u8);\n" ++
  "  return std::process::exit_status(code: total);\n}\n"

private def foundIn (text : String) : Option Found :=
  (DeclaredPlaces.treeOf text).map fun tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    found params (sourceParams src (fnInfos tree src d) d) src (DeclaredPlaces.symOf tree) srcDerives

private structure Case where
  what : String
  text : String
  /-- The call that owes a requirement not derived, by its site. -/
  rejects : Option String := none

private def Case.failures (t : Case) : List String :=
  match foundIn t.text with
  | none => [s!"{t.what}: part L2's syntactic stages reject its source"]
  | some got => compared t.what got { rejected := t.rejects.toList.map (·, some 0) }

private def boundUnmet := program ["  let q = spawn need(v: a);", "  let t = q;"]

private def eatDecl := "fn eat(token: Token) -> done: unit pure waits {\n  let n = token.number;\n  return unit;\n}\n\n"

private def cases : List Case := [
  { what := "bound start, requirement unmet", text := boundUnmet, rejects := some "[0].0 call" },
  { what := "bound start, requirement met"
    text := program ["  let b = 6_u8;", "  let q = spawn need(v: b);", "  let t = q;"] },
  -- What the first join adds comes after both starts.
  { what := "requirement known only from another start's join"
    text := program ["  let p = spawn gate(x: a);", "  let q = spawn need(v: a);", "  let s = p;", "  let t = q;"]
    rejects := some "[1].0 call" },
  { what := "requirement known from a join before the start"
    text := program ["  let p = spawn gate(x: a);", "  let s = p;", "  let q = spawn need(v: a);", "  let t = q;"] },
  -- The value passed counts, not what the binding holds at the join.
  { what := "argument's binding overwritten before the join"
    text := program ["  let b = 6_u8;", "  let q = spawn need(v: b);", "  set b = 1_u8;", "  let t = q;"] },
  { what := "ordinary call before the join that gives its requirement"
    text := program ["  let p = spawn gate(x: a);", "  let q = need(v: a);", "  let s = p;"]
    rejects := some "[1].0 call" },
  { what := "whole-statement start, requirement unmet", text := program ["  spawn need(v: a);"]
    rejects := some "[0].0 call" },
  { what := "whole-statement start, requirement met", text := program ["  let b = 6_u8;", "  spawn need(v: b);"] },
  -- No join gives a whole-statement start's postconditions.
  { what := "ordinary call after a whole-statement start that would give its requirement"
    text := program ["  spawn gate(x: a);", "  let q = need(v: a);"], rejects := some "[1].0 call" },
  { what := "bound start that moves a part", text := DeclaredPlaces.movedToStart },
  { what := "whole-statement start that moves a part"
    text := DeclaredPlaces.program (DeclaredPlaces.purseDecl ++ eatDecl)
      ["  let s = make_purse(first: 6_u64);", "  spawn eat(token: move s.token);"] }]

private def report (what : String) (bad : List String) : IO Unit :=
  unless bad.isEmpty do throw (IO.userError (what ++ ":\n" ++ "\n".intercalate bad))

#eval report "started calls" (cases.flatMap Case.failures)

/-- What the checks give for the start in `boundUnmet` that `want` does not,
once `change` is made to the code's record of it. -/
private def finds (change : {σ : StateSetting} → SrcCode σ → SrcCode σ) (want : Found) : List String :=
  match DeclaredPlaces.treeOf boundUnmet with
  | none => ["part L2's syntactic stages reject its source"]
  | some tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    compared "changed record" (found params (sourceParams src (fnInfos tree src d) d) src
      (change (DeclaredPlaces.symOf tree)) srcDerives) want

-- A start that is not recorded is missing, and its join does not stand for
-- it. A start whose argument is no value of the state is not formed.
#eval report "controls" <|
  finds (fun c => { c with starts := [] }) { missing := [({ fn := "start", pos := [0] }, "need")] } ++
  finds (fun c => { c with starts := c.starts.map fun (p, acts, info) =>
      (p, acts, { info with values := info.values.map fun (x, _) => (x, "no value") }) })
    { unformed := [({ fn := "start", pos := [0] }, "need")], rejected := [("[0].0 call", some 0)] }

/-! ## The first concurrent case and its divisions -/

/-- The loop headers whose invariants are not all derived, as
`HeadersAccepted` asks. -/
private def headersRejected {σ : StateSetting} (c : SrcCode σ) (derives : State σ → Obligation → Bool) : List SPt :=
  let states := statesOf c derives
  c.order.filter fun q =>
    match SymCode.into c q with
    | .header e acts h =>
      match states.lookup e with
      | some st => (headerRejection derives h (SymCode.formed c q) (st.applyAll acts)
          ((SymCode.nextInputs c q).filterMap fun (p, acts) => (states.lookup p).map (·.applyAll acts))).isSome
      | none => true
    | _ => false

/-- Every check but the division's own finds nothing, and OP-17 answers the
division as `division` says. -/
private def firstFailures (what : String) (tree : Tree) (code : SourceCodeK)
    (division : Option Verdict → Bool) : List String :=
  let c := codeSym code
  compared what (found code.params (stateParamsOf code.params code.source) code.source c firstCaseDerives) {} ++
    (if (headersRejected c firstCaseDerives).isEmpty then [] else [s!"{what}: a loop header's invariants are not derived"]) ++
    (if (giveFailures tree).isEmpty then [] else [s!"{what}: GIVE-1 rejects a delivery"]) ++
    (if (sourceRejections code.params code.source firstCaseTyping).isEmpty then [] else [s!"{what}: chapter 12 rejects it"]) ++
    if division (FirstCaseStates.divisionVerdict c) then [] else [s!"{what}: OP-17's answer at the division"]

#eval report "the first concurrent case" <|
  firstFailures "no division" firstCaseTree firstCaseCode (·.isNone) ++
  firstFailures "guarded division" guardedDivisionTree guardedDivisionCode (fun v => match v with
    | some .accept => true
    | _ => false) ++
  firstFailures "unguarded division" unguardedDivisionTree unguardedDivisionCode (fun v => match v with
    | some (.reject "OP-17" .semantic "node" (.obligation (.atom "/defined" [_] [0, 1]) .unproved) _) => true
    | _ => false)

end StartedCalls
