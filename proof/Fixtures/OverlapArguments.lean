import Fixtures.ConcurrencyPremises
import Whitefoot.OverlapCase
import Whitefoot.Walk

/-! # A permitted pair forwarding the same reference

Both calls read the binding of `p` and pass its target `x`. The members
must be able to account for both places in the store before their call.
-/

namespace OverlapArguments

open Kernel Probe.ConcurrencyPremises

def source : Source :=
  readSource (.node "program" (judgedItems (linesBytes [
    "fn stay(actual_slot: &u64) -> result: unit pure {",
    "  return unit;",
    "}",
    "",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let x = 0_u64;",
    "  let p = &x;",
    "  stay(actual_slot: p);",
    "  stay(actual_slot: p);",
    "  return std::process::exit_status(code: 0_u8);",
    "}"
  ])))

def code : SiteCode := siteCodeOf { source, params := overlapCaseParams }

#guard code.sites == [{ fn := "main", first := [2], count := 2 }]

def target := Place.binding ([], 0) (binderName "x" [0])
def operand := Place.binding ([], 0) (binderName "p" [1])

-- Check the callee bindings, independently of its unused parameter.
def forwards (m : Machine SourcePt) : Bool :=
  let targets := m.trace.toList.filterMap fun e =>
    match e.kind with
    | .refBind (.binding _ "actual_slot") ts _ => some ts
    | _ => none
  m.ended == some (.owned (exitStatusValue 0)) && targets == [[target], [target]]

def reads (binding : Place) (m : Machine SourcePt) : List StrandId :=
  m.trace.toList.filterMap fun e =>
    match e.kind with
    | .access a => if a.kind == .read && a.place == binding then some e.origin else none
    | _ => none

def checkCalls {C : Type} [Code C SourcePt] (c : C) (env : Env) (binding : Place)
    (origins : List StrandId → Bool) : Bool :=
  walk c env.unordered (fun m => rowsStayLocalAt c env.unordered m && soloRowsAt c env.solo m)
    (fun _ _ => ()) (fun _ m => forwards m && origins (reads binding m)) 20 () (Machine.start c)

def eitherOrder (ids : List StrandId) : Bool := ids == [[0], [1]] || ids == [[1], [0]]

#guard checkCalls code.base {} operand (· == [[], []])
#guard checkCalls code {} operand (fun _ => true)
#guard checkCalls code overlapTaken operand (fun _ => true)
#guard checkCalls code {} operand (· == [[0], [1]])
#guard checkCalls code overlapTaken operand eitherOrder

-- The site is in a second activation. Its parameter selects a place in
-- the first activation that no name in the second one's scope denotes.
def nested : SiteCode := siteCodeOf {
  params := overlapCaseParams
  source := readSource (.node "program" (judgedItems (linesBytes [
    "fn stay(actual_slot: &u64) -> result: unit pure {",
    "  return unit;",
    "}",
    "fn relay(p: &u64) -> result: unit pure {",
    "  stay(actual_slot: p);",
    "  stay(actual_slot: p);",
    "  return unit;",
    "}",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let x = 0_u64;",
    "  relay(p: &x);",
    "  return std::process::exit_status(code: 0_u8);",
    "}"
  ]))) }

def parameter := Place.binding ([], 1) "p"

#guard nested.sites == [{ fn := "relay", first := [0], count := 2 }]
#guard checkCalls nested.base {} parameter (· == [[], []])
#guard checkCalls nested {} parameter (fun _ => true)
#guard checkCalls nested overlapTaken parameter (fun _ => true)
#guard checkCalls nested {} parameter (· == [[0], [1]])
#guard checkCalls nested overlapTaken parameter eitherOrder

end OverlapArguments
