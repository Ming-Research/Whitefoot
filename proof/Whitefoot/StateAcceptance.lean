import Whitefoot.StateCode

/-!
# The requirements a call owes, derived in the caller's state (REL-6, part L8)

At each call a program makes, REL-6 owes each requirement of the callee,
with the call's arguments for the callee's parameters, derived by the one
derivation in the state at the call [REL-6, DER-1]. Part L8's symbolic code
records each call at its continuation point (`Into.continuation`): the
call's point, the acts that evaluate its arguments, and what the call is
given. `callRejections` reads every such point of a symbolic code and
derives what the call owes in the state its arguments are evaluated in, so
a program whose calls each derive their requirements has none.
-/

namespace Kernel

variable {σ : StateSetting}

/-- The terms a call gives its callee's parameters, over the caller's values
before the call [REL-6]. `State.termOf` gives an integer literal its value
directly, since the argument's node name is internal to the symbolic code.
Other arguments use their canonical value names, including references.
An absent argument gets a name no state binds. -/
def callArgTerms (st : State σ) (info : CallInfo σ) : List Term :=
  info.contract.params.map fun x =>
    match info.values.lookup x, info.refs.lookup x with
    | some v, _ => st.termOf v
    | none, some r => .name (st.canon r)
    | none, none => .name ("%unpassed " ++ x)

-- spec REL-6 4e37cfe44de95632
-- spec REL-6 c2ff1bbd001b0b01
-- spec REL-6 f1ddeebb896af379
/-- The REL-6 rejection of one call, if it has one: the first requirement of
its callee, in written order, that the one derivation does not derive in
the state at the call after the acts that evaluate its arguments. Where the
call's point has no state, nothing is derived there, so the call's first
requirement is named. -/
def callRejection (derives : State σ → Obligation → Bool) (here : Option (State σ)) (before : List (Act σ))
    (info : CallInfo σ) : Option Rejection6 :=
  match here with
  | some st =>
    let st := st.applyAll before
    rejectAt (stateDerivation σ derives) st info.site (owedAtCall info.contract (callArgTerms st info))
  | none =>
    (owedAtCall info.contract (info.contract.params.map fun x => .name ("%unpassed " ++ x))).head?.map
      fun o => { site := info.site, obligation := o }

/-- The REL-6 rejections of every call of a symbolic code, in the code's
order: each call whose callee's requirements are not all derived in its
caller's state names the first that is not. -/
def callRejections {C P : Type} [BEq P] [SymCode C P σ] (c : C) (derives : State σ → Obligation → Bool) :
    List Rejection6 :=
  (SymCode.order c).filterMap fun q =>
    match SymCode.into c q with
    | .continuation p before info _ => callRejection derives (stateAt c derives p) before info
    | _ => none

end Kernel
