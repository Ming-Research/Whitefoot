import Fixtures.SourceStatementsOnSeveral
import Fixtures.StatementInstances
import Whitefoot.StateTypesProof

/-!
# Two names of one atomic statement that stand for one object [SHARE-2]

`atomic work = &ready, state = &stop, again = &stop` names the object of `stop`
twice, whose state is said to settle once. The edge into the block enters each
name's object in turn. Each entry is taken from the machine that waits
(`StatementInstances.takeAct`, which decides `ActTaken`), the third one too, though
the root of `state` stands at the object already. So no condition of an entry may
ask that every other root is elsewhere.

An entry at an object that another root is at must leave the store there as it is
(`AtomicPlacement`): the same entry with another value of the object is refused. At
an object no root is at, another strand may have written before the entry.
-/

namespace ObjectNamedTwice

open Kernel FirstCaseCorners LeavingAtomic SourceStatementsOnSeveral

private def text : String :=
  program "work = &ready, state = &stop, again = &stop" "work^ != again^" ["    set seen = again^;"]

private def said : List Said := [ordinary, settled, settled]

/-- The statement's point. -/
private def statementPt : SourcePt := sp "main" [5]

/-- One entry of an edge: the state and the arrival before it, its root, the place of
the object, and whether the entry is taken. -/
private structure Entry where
  st : State σ1
  before : ArrivalAt σ1
  root : String
  at_ : Place
  taken : Bool

/-- An arrival with one more root placed. -/
private def placing (a : ArrivalAt σ1) (root : String) (p : Place) : ArrivalAt σ1 :=
  { a with place := fun r => if r = root then some p else a.place r }

/-- The entries among the acts of an edge, each from the arrival the one before it
leads to. The object is the one the store has at the name's binding. -/
private def entries (s : Store) : State σ1 → List (Act σ1) → ArrivalAt σ1 → Option (List Entry)
  | _, [], _ => some []
  | st, .atomic root ver ty site :: acts, a => do
    let x ← referentBinding root
    let .ref p _ ← s.get? (Place.binding ([], 0) x) | none
    let act : Act σ1 := .atomic root ver ty site
    let none_ : SValuation :=
      { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun _ => none }
    let v := none_.supply [(ver, s.get? p)]
    let taken := (StatementInstances.takeAct (fun _ _ _ h => h) { v with place := fun _ => some p } st v a act).isSome
    let rest ← entries s (st.perform act) acts (placing a root p)
    return { st, before := a, root, at_ := p, taken } :: rest
  | st, act :: acts, a => entries s (st.perform act) acts a

/-- The entries of the statement at the first machine whose root context waits. -/
private def found : Option (List Entry) := do
  let src ← sourceOf text
  let prm := saying said
  let sym : SrcCode σ1 := srcCode prm (stateParamsOf prm src) src
  let code : SourceCodeK := { source := src, params := prm }
  let m ← (picked code {} 4000 (Machine.start code)).find? fun m =>
    (m.strand? []).any fun st => match st.mode with
      | .atomic .. => true
      | _ => false
  let acts ← sym.table.findSome? fun
    | (_, .step q acts) => if q == SPt.of statementPt then some acts else none
    | _ => none
  let st ← stateAt sym firstCaseDerives (SPt.of statementPt)
  entries m.store st acts
    { store := m.store, entry := m.store, history := ValidityDigest.ofTrace m.trace, took := fun _ => none,
      place := fun r => if (referentBinding r).isNone then some (Place.binding ([], 0) r) else none }

/-- Whether an entry may stand where another strand has changed the object before it. -/
private def changedStands (e : Entry) : Bool :=
  let after := placing { e.before with store := e.before.store.setRoot e.at_.root (some (.owned .unit)) } e.root e.at_
  decide (AtomicPlacement e.st e.before after e.root e.at_)

#eval expectNone "a statement with two names of one object" <|
  match found with
  | none => ["no edge into the block, or no machine that waits"]
  | some es =>
    problem (es.map (·.root) == (["work", "state", "again"].map fun x => referentName (binderName x [5, 0])))
        s!"the entries are of {es.map (·.root)}" ++
      problem (es.map (·.at_.root) == ([.state ready, .state stop, .state stop] : List Root)) "the names stand for other objects" ++
      problem (es.map (·.taken) == [true, true, true]) s!"taken: {es.map (·.taken)}" ++
      problem (es.map (fun e => storeRootApart e.st e.before e.at_.root) == [true, true, false])
        "the second name's root does not stand at the third's object" ++
      problem (es.map changedStands == [true, true, false]) s!"where the object changed: {es.map changedStands}"

end ObjectNamedTwice
