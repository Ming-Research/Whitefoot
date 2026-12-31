module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Whitefoot.ArrayRows
import all Init.Data.String.Defs
import all Init.Data.Repr
import all Init.Data.ToString.Extra
public import Lean
public meta import Lean
public import Whitefoot.SecondCaseStatements

/-! What the kernel decides of the second program's bounds, step by step. Removed before the
change is handed in. -/

@[expose] public section

namespace Probe2093Kernel

open Kernel Kernel.ObligationProblem

def question (fn j : Nat) : Option (Query String) :=
  ((secondCaseIndices.filter fun u => u.fn == fn && u.node == j).flatMap (·.questions)).head?

def asked (fn j : Nat) : Option (State secondCaseStateSetting × Stated) := do
  let st ← secondCaseStateAt fn j
  let b ← secondCaseProg[fn]?
  let q ← question fn j
  match q.toObligation b j st with
  | some (.holds _ _ s _) => some (st, s)
  | _ => none

def mapped (x : Option (State secondCaseStateSetting × Stated)) : Option Der.Problem := do
  let (st, g) ← x
  let us := g.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (entryVersion st) (some us)
  let g' ← g.checkedValues secondCaseStateSetting m []
  problemOf t (mappedTyped st t m us) [] false g' [] (mappedMade m us)


def state : Bool := (asked 1 3).isSome
def problem : Bool := (mapped (asked 1 3)).isSome
def doms : Bool := (mapped (asked 1 3)).any (·.domains.isEmpty)
def facts : Bool := (mapped (asked 1 3)).any (fun p => p.facts.length > 0)
def schemas : Bool := (mapped (asked 1 3)).any (fun p => p.schemas.length < 100)
def formed : Bool := (mapped (asked 1 3)).any (fun p => decide p.WellFormed)
def lits : Bool := (mapped (asked 1 3)).any (fun p => (Der.elaborate p .negated).st.allLits.length > 0)
def bounds : Bool := (mapped (asked 1 3)).any (fun p => (Der.elaborate p .negated).st.bounds.length < 1000)
def proved : Bool := (mapped (asked 1 3)).any (fun p => Der.provedBy p)
def answer : Bool := (asked 1 3).any (fun x => derivesHolds x.1 [] x.2)
def second : Bool := (asked 2 3).any (fun x => derivesHolds x.1 [] x.2)
def pr1 : Bool := (question 1 3).any (secondCasePr 1 3)
def pr2 : Bool := (question 2 3).any (secondCasePr 2 3)

open Lean Meta in
/-- What the kernel says of a constant that should be `true`, at some limits. -/
meta def says (c : Name) : MetaM Unit := do
  for depth in [512, 8192, 65536, 1000000] do
    let ty ← mkEq (mkConst c) (mkConst ``Bool.true)
    let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let said ← try
        withTheReader Core.Context (fun x => { x with maxRecDepth := depth }) do
          addDecl (.thmDecl { name := (c ++ `holds).appendIndexAfter depth, levelParams := [], type := ty, value := pf })
        pure "true"
      catch ex => pure ((← ex.toMessageData.toString).take 200).toString
    logInfo m!"KERNEL {c} at {depth}: {said}"
    if said == "true" then return

run_meta says ``state
run_meta says ``problem
run_meta says ``doms
run_meta says ``facts
run_meta says ``schemas
run_meta says ``formed
run_meta says ``lits
run_meta says ``bounds
run_meta says ``proved
run_meta says ``answer
run_meta says ``second
run_meta says ``pr1
run_meta says ``pr2

end Probe2093Kernel
