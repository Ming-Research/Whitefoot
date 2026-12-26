import Fixtures.DeclaredPlaces

/-!
# A loop's invariant that reads through a reference (O6597)

`let a = 1_u64; let x = &a;`, then a counted loop with the invariant
`x^ <= 4_u64`, which the header owes at the entering and at each next-header
input [STATE-5]. Its read through `x` has to be defined there as well as its
value bounded. The programs are read from their source, and nothing binds `x`
again.
-/

namespace DeclaredPlaces.ReferenceInvariants

open Kernel Fixture

/-- Whether every loop header of the program owes an invariant and accepts it,
where the variable enters the loop at `a` and the body is `body`. -/
private def accepted (a : Nat) (body : String) : Option Bool :=
  (treeOf (program "" [s!"  let a = {a}_u64;", "  let x = &a;", "  for (", "    i in 0_u64..2_u64,",
      "    invariant low: x^ <= 4_u64", "  ) {", "    " ++ body, "  }"])).map fun tree =>
    let c := symOf tree
    let headers := c.table.filterMap fun (q, i) => match i with
      | .header e acts h => some (q, e, acts, h)
      | _ => none
    !headers.isEmpty && headers.all fun (q, e, acts, h) =>
      (stateAt c srcDerives e).any fun st =>
        !h.invariants.isEmpty && (headerRejection srcDerives h (SymCode.formed c q) (st.applyAll acts)
          ((SymCode.nextInputs c q).filterMap fun (p, acts) => (stateAt c srcDerives p).map (·.applyAll acts))).isNone

#guard accepted 1 "let t = 1_u64;" == some true
#guard accepted 1 "set x^ = 3_u64;" == some true
-- Broken where the loop is entered, and by a write in the body.
#guard accepted 5 "let t = 1_u64;" == some false
#guard accepted 1 "set x^ = 5_u64;" == some false

end DeclaredPlaces.ReferenceInvariants
