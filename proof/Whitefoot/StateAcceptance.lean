import Whitefoot.StateSourceCode

/-!
# The requirements a call owes, derived in the caller's state (REL-6, part L8)

At each call a program makes, REL-6 owes each requirement of the callee,
with the call's arguments for the callee's parameters, derived by the one
derivation in the state at the call [REL-6, DER-1]. Part L8's symbolic code
records each call at its continuation point (`Into.continuation`): the
call's point, the acts that evaluate its arguments, and what the call is
given. `callRejections` checks the requirements of those continuations.
Before using it for source acceptance, `missingCalls` checks that every
source function call and every operation with a requirement reached the
symbolic code. An incomplete projection gives no source verdict.
-/

namespace Kernel

variable {σ : StateSetting}

/-- Calls missing from the order that `callRejections` visits [REL-3, REL-6].
Read the sites from each statement's own syntax, independently of the
edges that argument evaluation can project. A function needs a continuation
even when its declaration could not be read. Operations executed directly
by the rows owe a check here only if their declaration has requirements.
Match each occurrence once by caller, position and resolved callee. -/
def missingCalls (prm : Params) (sp : SourceStateParams σ) (src : Source) (c : SrcCode σ) :
    List (SPt × String) :=
  let written : List (SPt × String) := src.fns.flatMap fun f =>
    (fnPositions f).flatMap fun pos =>
      match stmtAt f.body pos with
      | none => []
      | some s =>
        let p : SPt := { fn := f.name, pos }
        s.stmt.own.filterMap fun call =>
          if call.prod != "call" then none
          else
            match resolveCall prm src call with
            | .function g => some (p, g)
            | .operation row =>
              if (sp.declared row).any (fun d => !d.contract.requires.isEmpty) then some (p, row) else none
            | .unresolved why => some (p, why)
            | _ => none
  c.order.foldl (fun (pending : List (SPt × String)) q =>
    match SymCode.into c q with
    | .continuation p _ info _ => pending.erase (p, info.callee)
    | _ => pending) written

/-- The caller's view and the terms substituted at the call [REL-3, REL-6].
`State.valuesFor` reads binding names. Give each nonliteral a fresh binding
to its evaluated value, so a later argument can change the original root
without changing that value. For a reference this preserves the captured
path and reads its target at the version just before the call. Only the
requirement check sees these bindings. -/
def callArgView (st : State σ) (info : CallInfo σ) : State σ × List Term :=
  info.contract.params.foldr (fun x (acc : State σ × List Term) =>
    let (view, args) := acc
    let actual := info.values.lookup x <|> info.refs.lookup x
    match actual.map st.termOf with
    | some (.name v) =>
      let root := view.unused ("call argument " ++ x) (view.names.map (·.1))
      let ver := view.unused ("call version " ++ x) [root]
      (view.declare root root v ver, .name root :: args)
    | some literal => (view, literal :: args)
    | none => (view, .name ("%unpassed " ++ x) :: args)) (st, [])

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
    let (view, args) := callArgView (st.applyAll before) info
    rejectAt (stateDerivation σ derives) view info.site (owedAtCall info.contract args)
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
