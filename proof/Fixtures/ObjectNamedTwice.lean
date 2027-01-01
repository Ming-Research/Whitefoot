import Fixtures.SourceStatementsOnSeveral
import Fixtures.StatementInstances
import Whitefoot.DescribeProof.HeldReferences.Spots
import Whitefoot.RowActsStatements.Storage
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

The block writes the object of `work`, which has one name (`OpenedOnce`), as
`ParametersReach.writtenOnce` asks of what an act writes in and `calledOnce` of what
a call does. The object of `state` and `again` has two, so an act or a call that
wrote in it would refute the field.
-/

namespace ObjectNamedTwice

open Kernel FirstCaseCorners LeavingAtomic SourceStatementsOnSeveral

private def text : String :=
  program "work = &ready, state = &stop, again = &stop" "work^ != again^" ["    set seen = again^;", "    set work^ = 5_u8;"]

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

/-- Placement alone admits the repeated place, but alignment cannot give that
place two distinct types. This tests the placement premise in isolation. -/
theorem repeated_place_types {σ : StateSetting} (a : ArrivalAt σ) (p : Place)
    (t u : σ.Ty) (different : t ≠ u) :
    let S : State σ := { roots := [("first", "v")], nodes := [⟨"v", .ver .base, t⟩] }
    let b := { a with place := fun _ => some p }
    AtomicPlacement S b b "again" p ∧
      ¬ ∃ A, DescribeProof.HeldReferences.Aligned σ b.store A ∧ A p t ∧ A p u := by
  refine ⟨⟨rfl, rfl, .inr rfl⟩, ?_⟩
  rintro ⟨A, aligned, first, second⟩
  exact different (DescribeProof.HeldReferences.ledFrom_type
    (aligned p t p u first second (StateProof.covers_self p)))

/-- The atomic act itself rules out that placement at a different type. -/
theorem repeated_type_refused {σ : StateSetting} (a : ArrivalAt σ) (p : Place)
    (t u : σ.Ty) (different : t ≠ u) (v : SValuation) :
    let S : State σ := { roots := [("first", "v")], nodes := [⟨"v", .ver .base, t⟩] }
    let b := { a with place := fun _ => some p }
    ¬ ActTaken σ S v b b (.atomic "again" "w" u "open") := by
  intro S b taken
  obtain ⟨q, ⟨placed, _⟩, _, _, _, _, _, _, _, _, _, _, _, matching⟩ := taken
  have eq : p = q := Option.some.inj placed
  have same : some t = some u := matching.1 ("first", "v") List.mem_cons_self rfl (congrArg some eq)
  exact different (Option.some.inj same)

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

private def source : Option (Source × RowParams × SrcCode σ1) := do
  let src ← sourceOf text
  let prm := saying said
  return (src, prm, srcCode prm (stateParamsOf prm src) src)

/-- The entries of the statement at the first machine whose root context waits. -/
private def found : Option (List Entry) := do
  let (src, prm, sym) ← source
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

/-! ## The names of an object that is written -/

/-- `OpenedOnce`, decided. -/
private def once (st : State σ1) (a : ArrivalAt σ1) (r : Root) : Bool :=
  st.roots.all fun x => st.roots.all fun y =>
    (st.formal? x.1).isSome || (st.formal? y.1).isSome || (referentBinding x.1).isNone ||
      (referentBinding y.1).isNone || ((a.place x.1).all fun p => (a.place y.1).all fun q =>
        p.root != r || q.root != r || x.1 == y.1)

private theorem once_iff {st : State σ1} {a : ArrivalAt σ1} {r : Root} : once st a r = true ↔ OpenedOnce st a r := by
  constructor
  · intro all x hx y hy fx fy bx by_ p q hp hq ep eq
    have one := List.all_eq_true.1 (List.all_eq_true.1 all x hx) y hy
    simpa [fx, fy, bx, by_, hp, hq, ep, eq] using one
  · intro opened
    refine List.all_eq_true.2 fun x hx => List.all_eq_true.2 fun y hy => ?_
    have one := opened x hx y hy
    cases fx : st.formal? x.1 with
    | some _ => simp
    | none =>
    cases fy : st.formal? y.1 with
    | some _ => simp
    | none =>
    cases bx : referentBinding x.1 with
    | none => simp
    | some _ =>
    cases by_ : referentBinding y.1 with
    | none => simp
    | some _ =>
    cases hp : a.place x.1 with
    | none => simp
    | some p =>
    cases hq : a.place y.1 with
    | none => simp
    | some q =>
    by_cases ep : p.root = r
    · by_cases eq : q.root = r
      · have same := one fx fy (by simp [bx]) (by simp [by_]) p q hp hq ep eq
        simp [same]
      · simp [eq]
    · simp [ep]

private instance {st : State σ1} {a : ArrivalAt σ1} {r : Root} : Decidable (OpenedOnce st a r) :=
  decidable_of_iff _ once_iff

/-- The writes through a reference among the acts: the state before each and the
roots it can write in. -/
private def writes : State σ1 → List (Act σ1) → List (State σ1 × List String)
  | _, [] => []
  | st, act :: acts =>
    (match act with
      | .through ref .. => [(st, (st.targetsOf st.nodes.length ref).map (·.root))]
      | _ => []) ++ writes (st.perform act) acts

/-- Those of the block's statements. -/
private def blockWrites : Option (List (State σ1 × List String)) := do
  let (_, _, sym) ← source
  return sym.table.flatMap fun
    | (_, .step q acts) =>
      if q.fn == "main" && [5, 0].isPrefixOf q.pos then
        ((stateAt sym firstCaseDerives q).map (writes · acts)).getD []
      else []
    | _ => []

#eval expectNone "the names of the objects a block may write" <|
  match blockWrites, found.bind List.getLast? with
  | some [(st, roots)], some e =>
    let a := placing e.before e.root e.at_
    problem (roots == [referentName (binderName "work" [5, 0])]) s!"the block writes in {roots}" ++
      problem (roots.map a.place == [some { root := .state ready, path := [] }]) "the block writes another object" ++
      problem (decide (OpenedOnce st a (.state ready))) "the object the block writes has two names" ++
      problem (!decide (OpenedOnce st a (.state stop))) "the object named twice has one name"
  | some ws, some _ => [s!"the block has {ws.length} writes"]
  | _, _ => ["no block, or no machine that waits"]

/-! ## The entries -/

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
