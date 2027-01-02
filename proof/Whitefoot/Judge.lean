module

public import Whitefoot.Graph
public import Whitefoot.Calls
public import Whitefoot.Match

/-!
# Chapter 9's judgments of a function

A function passes chapter 9 when its body completes only by returns, each
node of its body passes the rule that judges its kind, its row is well
formed, and its row is exact. A rejection names its rule, its site and its
payload.
-/

@[expose] public section


namespace Kernel

variable {T K : Type}

/-- A rejection of chapter 9, with the node it is at where it is at one. A
call whose callee's name resolves to no function is not one this chapter
judges: name resolution is another part's, and `unresolved` only keeps the
judgment total. -/
inductive L6Fail (T : Type) where
  | fn1 (f : Fn1Fail T)
  | fn11 (f : Fn11Fail)
  | fn10 (node : Nat) (f : Fn10Fail)
  | wait1 (node : Nat) (f : Wait1Fail)
  | eff1 (f : Eff1Fail)
  | eff2 (f : Eff2Fail)
  | eff5 (node : Nat) (f : Eff5Fail)
  | err2 (node : Nat) (f : Err2Fail)
  | err3 (node : Nat) (f : Err3Fail T)
  | unresolved (node : Nat) (callee : String)

-- spec FN-1 21ab60044be41602
-- spec FN-11 21ab60044be41602
-- spec FN-10 21ab60044be41602
-- spec WAIT-1 21ab60044be41602
-- spec EFF-1 85c9bb22eaf4ab34
-- spec EFF-2 21ab60044be41602
-- spec EFF-5 21ab60044be41602
-- spec ERR-2 21ab60044be41602
-- spec ERR-3 21ab60044be41602
/-- The stage that judges each rule of chapter 9 that rejects: the semantic
stage [DIAG-4]. -/
def L6Fail.stage : L6Fail T → Modules.Stage := fun _ => .semantic

/-- The judgments of a call at node `i` of `self`'s body, at a point whose
state is `st`: WAIT-1, then EFF-5, through the callee's boundary alone. EFF-5
asks OWN-7 with the node's answer to whether two places are apart, `self`'s
row's (`OverlapAt.withRow`), and then whether `self` names what the callee's
contract reads below its reference parameters (`unnamedRead`). -/
def callCheck [DecidableEq T] [TypeSys T] [ContractReads K] (prog : Prog T K) (self : Boundary T K) (st : OverlapAt T)
    (i : Nat) (site : CallSite) : Option (L6Fail T) :=
  match boundaryOf prog site.callee with
  | none => some (.unresolved i site.callee)
  | some callee =>
    match wait1Check self callee site with
    | some f => some (.wait1 i f)
    | none =>
      match callOperandCheck (st.withRow self) callee site with
      | some f => some (.eff5 i f)
      | none =>
        match eff5Check (st.withRow self) callee site with
        | some f => some (.eff5 i f)
        | none => (unnamedRead self st (footprint callee site.args)).map (L6Fail.eff5 i)

-- spec FN-10 99f45b788236a11e
/-- The judgment of node `i` by the rule of its kind. A marked self-tail call
is judged by FN-10 and by every ordinary call judgment; the marker supplies
no proof and changes no result shape. -/
def nodeCheck [DecidableEq T] [TypeSys T] [ContractReads K] (prog : Prog T K)
    (self : Boundary T K) (st : OverlapAt T) (i : Nat) : NodeView T → Option (L6Fail T)
  | .ret written => (returnCheck i self.results written).map L6Fail.fn1
  | .call site _ => callCheck prog self st i site
  | .tail site facts =>
    (match fn10Check self site facts with
     | some f => some (.fn10 i f)
     | none => callCheck prog self st i site)
  | .propagate mode t => (err3Check self mode t).map (L6Fail.err3 i)
  | .matchOn t arms hasElse => (err2Check t arms hasElse).map (L6Fail.err2 i)
  | .other => none

/-- The first access of a call or exchange at this node that the enclosing
row does not state. Borrowed offsets are evaluated at the call. -/
def undeclaredAt (prog : Prog T K) (self : Boundary T K) (b : BodyView T) (i : Nat) : Option PathAccess :=
  let accesses : List CallEffect := match (b.node i).callSite? with
    | some site =>
      borrowOffsetEffects site.borrowOffsets ++
        ((boundaryOf prog site.callee).toList.flatMap fun callee => callAccesses callee site.args)
    | none =>
      ((b.exchanges.lookup i).toList.flatMap fun (exchange : ExchangeOperands) =>
        borrowOffsetEffects exchange.offsets ++ exchangeEffects exchange)
  (accesses.filterMap fun e => project self.valueParams (b.rowAccess i e.access)).find?
    fun a => !self.row.any (·.states a)

/-- The rejection a node's failure `x` gives: a call that fails EFF-5 and also
makes an access its function's row does not state fails EFF-2 at the same
call, and EFF-2 is the rule defined first of the two [DIAG-1]. -/
def firstRule (prog : Prog T K) (self : Boundary T K) (b : BodyView T) (x : L6Fail T) : L6Fail T :=
  match x with
  | .eff5 i _ => ((undeclaredAt prog self b i).map fun a => L6Fail.eff2 (.undeclared a)).getD x
  | _ => x

/-- Chapter 9's judgment of a function whose body's points have the states
`states`: FN-11 first, so an unreachable statement is rejected before any
other judgment of the function; then each node in order, by the rule
`firstRule` names; then EFF-1 and EFF-2 of its row. A definition the build supplies has no body, and only its
row's form is judged. -/
def fnCheck [DecidableEq T] [TypeSys T] [ContractReads K] (prog : Prog T K)
    (states : Nat → OverlapAt T) (f : Fn T K) : Option (L6Fail T) :=
  match f.body with
  | none => (eff1Check f.boundary.params f.boundary.row).map L6Fail.eff1
  | some b =>
    match fn11Check b with
    | some x => some (.fn11 x)
    | none =>
      let fails := (List.range b.nodes.length).filterMap fun (i : Nat) =>
        nodeCheck prog f.boundary (states i) i (b.node i)
      match fails.head? with
      | some x => some (firstRule prog f.boundary b x)
      | none =>
        let exchangeFails := b.exchanges.findSome? fun (i, exchange) =>
          (exchangeOperandCheck ((states i).withRow f.boundary) exchange).map (L6Fail.eff5 i)
        match exchangeFails with
        | some x => some (firstRule prog f.boundary b x)
        | none =>
          match eff1Check f.boundary.params f.boundary.row with
          | some x => some (.eff1 x)
          | none => (eff2Check prog f.boundary b).map L6Fail.eff2

/-- A program passes chapter 9: every function passes `fnCheck`, what
OWN-7's judgment reads at each point of each function's body being
`states`'s; the state there is part L8's [STATE-1]. -/
def Accepted [DecidableEq T] [TypeSys T] [ContractReads K] (prog : Prog T K)
    (states : String → Nat → OverlapAt T) : Prop :=
  ∀ f ∈ prog, fnCheck prog (states f.name) f = none

end Kernel
