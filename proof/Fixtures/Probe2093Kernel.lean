module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Whitefoot.ArrayRows
import all Init.Data.String.Defs
import all Init.Data.Repr
import all Init.Data.ToString.Extra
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

set_option maxRecDepth 100000

theorem state : (asked 1 3).isSome = true := by decide +kernel
theorem problem : (mapped (asked 1 3)).isSome = true := by decide +kernel
theorem doms : (mapped (asked 1 3)).any (·.domains.isEmpty) = true := by decide +kernel
theorem facts : (mapped (asked 1 3)).any (fun p => p.facts.length > 0) = true := by decide +kernel
theorem schemas : (mapped (asked 1 3)).any (fun p => p.schemas.length < 100) = true := by decide +kernel
theorem formed : (mapped (asked 1 3)).any (fun p => decide p.WellFormed) = true := by decide +kernel
theorem lits : (mapped (asked 1 3)).any (fun p => (Der.elaborate p .negated).st.allLits.length > 0) = true := by
  decide +kernel
theorem bounds : (mapped (asked 1 3)).any (fun p => (Der.elaborate p .negated).st.bounds.length < 1000) = true := by
  decide +kernel
theorem proved : (mapped (asked 1 3)).any (fun p => Der.provedBy p) = true := by decide +kernel
theorem answer : (asked 1 3).any (fun x => derivesHolds x.1 [] x.2) = true := by decide +kernel
theorem second : (asked 2 3).any (fun x => derivesHolds x.1 [] x.2) = true := by decide +kernel
theorem pr1 : (question 1 3).any (secondCasePr 1 3) = true := by decide +kernel
theorem pr2 : (question 2 3).any (secondCasePr 2 3) = true := by decide +kernel

end Probe2093Kernel
