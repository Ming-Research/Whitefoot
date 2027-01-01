module

public import Whitefoot.ReadBodies.Types
public import Whitefoot.ReadRecords.Bodies
public import Whitefoot.RelRead
public import Whitefoot.StateReading

/-!
# The clauses an instance of a generic function leaves inactive (REL-3)

A relation of a generic function is formed at the symbolic instance, where a
value whose type is a type parameter is an integer, and again at each concrete
instance. One that needs an integer there and has a value of another type is
inactive: it is owed nowhere and holds nowhere. So the source of an instance
(`pieceOf`) leaves the clause out, and a step that names it states nothing
[PRF-1].

A clause that is formed at neither instance is not inactive. It stays, and the
judgment of the contract refuses it [REL-5].
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (STok)
open ReadRecords (child?)

/-- An entry as the record holds it: its category, its root and its suffixes. -/
abbrev WrittenEntry := Cat × String × List String

/-- The entries of a row's tokens. -/
def writtenEntries (row : List STok) : List WrittenEntry :=
  (row.foldr (init := (([], none), [])) fun t ((after, root), done) =>
    match t, root with
    | .lit "reads", some r => (([], none), (Cat.reads, r, after) :: done)
    | .lit "writes", some r => (([], none), (Cat.writes, r, after) :: done)
    | .binder r, _ => ((after, some r), done)
    | .lit s, _ => ((s :: after, none), done)
    | .path _, _ => ((after, none), done)).2

/-- The type of a constant that a clause of a declaration names, and the integer
of a named one. A const parameter has none before the instance gives it. -/
def clauseConstant (sc : NameScope) (x : String) : Option (MT × Option Int) :=
  match lookup sc (constNameUse x none sc.d.site) with
  | .ok (.local l) => (constParamTy sc l.name).map fun t => (.owned t, none)
  | .ok (.target (.decl (.decl m n) d) _) =>
    (namedConstTy sc m n).map fun t => (.owned t, namedConstInt sc (.decl m n) d)
  | _ => none

/-- The relations at an instance, or at the symbolic one, where a value whose
type is a type parameter is taken as an integer. -/
def clauseSetting (sc : NameScope) (inv : Inventory) (symbolic : Bool) : RelSetting :=
  let I : ChapterInput :=
    { inv, symbolicLayout := fun _ => (1, 1), order := {}, consts := clauseConstant sc
      rowPaths := fun _ _ => [], rowWrites := fun _ => [], rowOp := fun _ => none, constructed := fun _ _ => none
      rowRefs := fun _ => [], component := fun _ => [], Carried := Empty, carries := fun _ => []
      carriedClause := Empty.elim, accessible := fun _ _ => true, partDepth := 0 }
  { I.relSetting with isInteger := fun t : MT => match t with
      | .owned (.param _) => symbolic
      | u => I.relSetting.isInteger u }

/-- Which clauses of a block are not formed where its names have these types:
first its requirements, then its postconditions. -/
def unformedClauses (σ : RelSetting) (consts written : List String) (params results : List (String × σ.Ty))
    (b : ContractBlock) : List Bool :=
  let ctx : PlaceCtx σ := { params, consts, written, results }
  let one := match results with
    | [r] => some r.2
    | _ => none
  let requires := b.requires.map fun s =>
    (statedFailure σ ctx .requirement ((s.expand b.defines).measures σ (namesTy σ params))).isSome
  let ensures := b.ensures.map fun e =>
    let routed := (e.route.map (Route.names σ one)).getD []
    let body := (e.body.expand b.defines).measures σ (namesTy σ (routed ++ params ++ results))
    match e.route with
    | none => (statedFailure σ ctx .postcondition body).isSome
    | some rt => (routeFailure σ ctx rt).isSome || (statedFailure σ (routedCtx σ ctx rt) .postcondition body).isSome
  requires ++ ensures

/-- A clause that is inactive: the offset it starts at, and its name where it is
a range clause. -/
structure InactiveClause where
  start : Nat
  name : Option String

/-- The clauses of the declaration `n` that are inactive at the instance with
the types `ts`, the consts `cs` and the functions `fs`. -/
def inactiveClauses (sc : NameScope) (inv : Inventory) (ts : List Ty) (cs : List CArg) (fs : List FnTy) (n : Tree) :
    List InactiveClause :=
  if ts.isEmpty then [] else
    match child? n "contract_block" with
    | none => []
    | some block =>
      match RelRead.contractBlock block with
      | none => []
      | some b =>
        let h := sc.d.header
        let consts := ((block.tokens.filter (satisfies · .ident)).map (·.text)).eraseDups.filter fun x =>
          (clauseConstant sc x).isSome
        let written := ((writtenEntries h.row).filter (·.1 == .writes)).map (·.2.1)
        let unformed (symbolic : Bool) (us : List Ty) : List Bool :=
          let typed (x : Modules.Param) : String × MT := (x.name, (paramMT sc x).subst us cs fs)
          unformedClauses (clauseSetting sc inv symbolic) consts written (h.params.map typed) (h.results.map typed) b
        let here := unformed false ts
        if here.all (!·) then [] else
          let symbolic := unformed true ((List.range ts.length).map Ty.param)
          let clauses := block.kids.filter (·.prod == "requires_clause") ++ block.kids.filter (·.prod == "ensures_clause")
          let stated := b.requires ++ b.ensures.map (·.body)
          ((clauses.zip stated).zip (here.zip symbolic)).filterMap fun ((c, s), x, y) =>
            if x && !y then
              c.tokens.head?.map fun t => { start := t.start, name := match s with
                | .range r => some r.name
                | .rel _ => none }
            else none

/-- A contract block without the clauses that start at some offsets, and any
other node as it is. -/
def withoutClauses (starts : List Nat) (k : Tree) : Tree :=
  if k.prod = "contract_block" then
    .node "contract_block" (k.kids.filter fun c => !(c.tokens.head?.any fun t => starts.contains t.start))
  else k

theorem withoutClauses_other (starts : List Nat) (k : Tree) (h : k.prod ≠ "contract_block") :
    withoutClauses starts k = k := ite_eq_right h

theorem withoutClauses_prod (starts : List Nat) (k : Tree) : (withoutClauses starts k).prod = k.prod := by
  unfold withoutClauses
  split
  · rename_i h
    rw [h]
    rfl
  · rfl

/-- A declaration without the clauses that start at some offsets. -/
def dropClauses (starts : List Nat) (n : Tree) : Tree := .node n.prod (n.kids.map (withoutClauses starts))

end Kernel.ReadProgram
