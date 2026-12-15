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

def reads (m : Machine SourcePt) : List StrandId :=
  m.trace.toList.filterMap fun e =>
    match e.kind with
    | .access a => if a.kind == .read && a.place == operand then some e.origin else none
    | _ => none

def checkCalls {C : Type} [Code C SourcePt] (c : C) (env : Env)
    (origins : List StrandId → Bool) : Bool :=
  walk c env.unordered (rowsStayLocalAt c env.unordered) (fun _ _ => ())
    (fun _ m => forwards m && origins (reads m)) 20 () (Machine.start c)

#guard checkCalls code.base {} (· == [[], []])
#guard checkCalls code {} (fun _ => true)
#guard checkCalls code overlapTaken (fun _ => true)
#guard checkCalls code {} (· == [[0], [1]])
#guard checkCalls code overlapTaken (fun ids => ids == [[0], [1]] || ids == [[1], [0]])

end OverlapArguments
