module

public import Whitefoot.ThirdCaseExecution

@[expose] public section


namespace Kernel
namespace HeapCase

def complete (l : Linked) (c : SrcCode setting) : Bool :=
  let states := statesOf c derives
  c.unsettled.isEmpty && (incompleteFlow l.prm l.src c states).isEmpty &&
    (missingCalls l.prm (stateParams l) l.src c).isEmpty &&
    (unformedCalls c states).isEmpty && (unformedSteps c derives states).isEmpty

def headerChecks (c : SrcCode setting) (count : Nat) : List Bool :=
  c.table.filterMap fun (q, into) => match into with
    | .header e acts h =>
      let nexts := SymCode.nextInputs c q
      let inputs := nexts.filterMap fun (p, xs) => (stateAt c derives p).map (·.applyAll xs)
      some (h.invariants.length == count && !nexts.isEmpty && inputs.length == nexts.length &&
        (stateAt c derives e).any fun st => (headerRejection derives h (st.applyAll acts) inputs).isNone)
    | _ => none

def localChecks (c : SrcCode setting) : List Bool :=
  c.table.filterMap fun (_, into) => match into with
    | .invariant p acts i _ =>
      let os := owedAtInvariant i
      some (!os.isEmpty && (stateAt c derives p).any fun st => os.all (derives (st.applyAll acts)))
    | _ => none

def requirements (c : SrcCode setting) (name : String) : List Bool :=
  c.owedCalls.filterMap fun (q, before, info) =>
    if info.callee != name then none else
      some (info.contract.requires.length == 1 && (stateAt c derives q).any fun st =>
        (callRejection derives (some st) before info).isNone)

/-- Check presence as well as discharge. A missing read cannot satisfy a
bound just because it gives no rejection. -/
def bound (c : SrcCode setting) (i : Nat) : Bool :=
  (c.transfers derives).any fun (p, st, acts) =>
    p.fn == "total" && p.pos == [i] && st.any fun here =>
      acts.zipIdx.any fun (a, k) => a.place?.any fun path =>
        !path.path.subscripts.isEmpty && (judgeSubscripts derives here (acts.take k) path).isEmpty

def Check (goal : Linked → SrcCode setting → Prop) : Prop :=
  ∃ l, link thirdCaseSource (normal 12).inputs = some l ∧ goal l (sym l)

end HeapCase
open HeapCase

def ThirdCaseComplete : Prop :=
  Check fun l c => complete l c = true ∧ c.owedCalls.length = 4 ∧
    ∀ n ∈ ["box_slots_new#0", "place_back#1", "total", exitFn.name],
      (declared l.src n).isSome ∧ ∃ x ∈ c.owedCalls, x.2.2.callee = n

def ThirdCaseHeaders : Prop :=
  Check fun _ c => headerChecks c 1 = [true] ∧ HeadersAccepted setting c derives

def ThirdCaseLocal : Prop :=
  Check fun _ c => localChecks c = [true] ∧ invariantRejections c derives = []

def ThirdCaseRoom : Prop :=
  Check fun _ c => requirements c "place_back#1" = [true]

def ThirdCaseLength : Prop :=
  Check fun _ c => requirements c "total" = [true]

def ThirdCaseBounds : Prop :=
  Check fun _ c => bound c 0 ∧ bound c 1 ∧ bound c 2 ∧ bound c 3 ∧ subscriptRejections c derives = []

def ThirdCaseStates : Prop :=
  Check fun l c => callRejections c derives = [] ∧ stateRejections (stateParams l) l.src c derives = []

end Kernel
