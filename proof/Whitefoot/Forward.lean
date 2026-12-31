module

public import Whitefoot.Interpreter

/-!
# Forwarding: how the forwarding construct reads and dispatches its operand (ERR-3)

The one reading of a forwarded operand's value (`forwardOutcome`) and the one
dispatch on it (`propagateCont`). Part L2's construct rows run them at the
forwarding construct (`Rows.lean`), and chapter 9's realization asks the
forwarding node's row to be that dispatch (`Realize.lean`).
-/

@[expose] public section


namespace Kernel

/-- How the forwarding construct reads its operand's owned value, given the
success-or-failure enum's success variant `okTag` and failure variant
`errTag`: a success with its payload, or a failure, kept whole to be
returned. A value of neither variant is excluded by ERR-3's judgment. Part
L2's construct rows take this reading as their parameter `RowParams.outcome`.
`Fixtures/Provisional.lean` gives it the prelude's tags until parts L3 and
L13 resolve the enum. -/
def forwardOutcome (okTag errTag : Nat) : Owned → Except String (Bool × Owned)
  | .agg h t (.full x .nil) =>
    if t = okTag then .ok (true, x)
    else if t = errTag then .ok (false, .agg h t (.full x .nil))
    else .error whyForwarded
  | _ => .error whyForwarded

-- spec ERR-3 c6863e18232d8dbd
-- spec ERR-3 3bef8647628a6787
-- spec ERR-3 5a65ef68c252b0be
/-- What the forwarding construct does with its operand's value, read by
`outcome` (`forwardOutcome` with the enum's two tags): on success it goes on
by `onOk` with the payload, which writes the binding the construct
introduces and goes on at its successor; on failure it goes on by `onErr`
with the failure unchanged, which returns it, an ordinary return and so an
exit of the function, where its postconditions are owed as at every exit
[REL-6]. The derived context record the checked program attaches to that
edge, the function and the node path, is written at no site and is no part
of the external history, so the model's return does not carry it: it is a
reading of the sentence. A reading that fails gives its reason, and a
reference is no success-or-failure value. Forwarding is no exception
construct: it is an ordinary dispatch and an ordinary return. -/
def propagateCont {P : Type} (outcome : Owned → Except String (Bool × Owned)) (onOk : Owned → Row P)
    (onErr : Held → Row P) : Held → Row P
  | .owned v =>
    match outcome v with
    | .ok (true, x) => onOk x
    | .ok (false, failure) => onErr (.owned failure)
    | .error why => .outside why
  | _ => .outside whyForwarded

end Kernel
