import Fixtures.ArrivalMoments
import Fixtures.LeavingAtomic

/-!
# The target each live reference selects, along real runs

`ReferencesSelect` (`Whitefoot/DescribeStatements.lean`) says of each arrival a
run's edges pass that a live reference has one selected target, which resolves
to the place the reference holds (`SelectedSource`). Here the acts of every edge
the runs of these programs take are taken one by one, and at each arrival the
statement is decided of every reference node it speaks of.
-/

namespace SelectedReferences

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments

/-- As `recorded`, but the end of an atomic statement's state adds no event, as
`ArrivalAt.leaving` reads it. -/
def followed {d : TypeDecls} : HistoryOf (tracedOf d) := fun act place content t =>
  match act, place with
  | .leave _, some ⟨.state _, _⟩ => t
  | _, _ => recorded act place content t

/-- The references at an arrival of which the statement is false: the name,
with whether a valid binding holds it (`true`) or none holds it at the edge's
source (`false`). -/
def unselected {σ : StateSetting} [DecidableEq σ.Ty] (source st : State σ) (a : ArrivalAt σ) (v : SValuation) :
    List (String × Bool) :=
  let memo := evalAll σ v st
  st.nodes.filterMap fun n => do
    let ref := n.name
    guard (st.canon ref == ref)
    let h ← contentIn memo ref
    let ty ← (st.tyOf ref).bind σ.referent
    guard (st.readsTarget ref)
    let valid := referenceValid st a v ref
    guard (valid || !source.has ref)
    let selects := match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v memo) with
      | [t] => targetAt σ st v a.store t h ty
      | _ => false
    guard !selects
    return (ref, valid)

/-- What fails along the run of a program's `main` in activation after
activation: the edge, how many of its acts are taken, and the references. -/
def failures (prm : RowParams) (text : String) : List String :=
  match treeOf text with
  | none => ["the text derives no tree"]
  | some tree =>
    let σ := tracedOf (typeDeclsOf tree)
    let src := readSource tree
    let code : SourceCode := { source := src, params := prm }
    let sym : SrcCode σ := Kernel.srcCode prm (tracedParams tree) src
    let derives : State σ → Obligation → Bool := ObligationProblem.derives
    let F : FactsSpec σ := { src, sym, derives, hist := fun t => t, referent := referentBinding }
    let ks : List FactsCarry := match machines code with
      | [] => []
      | m :: rest => (rest.foldl (init := [factsStart F m]) fun ks m =>
          match ks with
          | k :: _ =>
            let arrivals := stepArrivals k.prev m
            factsFrom F k.records (withReturns code sym k arrivals) k.problems arrivals m :: ks
          | [] => []).reverse
    let read := fun (k : FactsCarry) (f : Frame SourcePt) =>
      arrivalRead σ F.hist F.referent (some k.records) [] f k.prev
    let value := fun (k : FactsCarry) (f : Frame SourcePt) =>
      witnessValuation src (read k f) f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
    let ended := (ks.getLast?.bind (·.prev.ended)).bind statusOf
    (if ended == some 0 then [] else [s!"the run ends with {ended}"]) ++
    ks.zipIdx.flatMap fun (k, i) =>
      match atPoint k.prev with
      | none => []
      | some f =>
        let at_ := s!"{f.point.fn} {f.point.pos} {f.point.phase}"
        match stateAt sym derives (SPt.of f.point), src.fn? f.point.fn with
        | some st, some fn =>
          let next := (ks.drop (i + 1)).findSome? fun k' =>
            (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none
          match next with
          | none => []
          | some (k', g) =>
            (symEdgesOf prm (tracedParams tree) src fn f.point).flatMap fun (e : SymEdge σ) =>
              if e.dst != g.point then [] else
              (List.range (e.acts.length + 1)).flatMap fun n =>
                match takeActsWith followed (value k' g) st (e.acts.take n) (read k f) (value k f) with
                | none => [s!"{at_} to {g.point.pos} {g.point.phase}: act {n} of {e.acts.length} is not taken"]
                | some (b, w) =>
                  (unselected st (st.applyAll (e.acts.take n)) b w).map fun (ref, valid) =>
                    s!"{at_} to {g.point.pos} {g.point.phase}, after {n} of {e.acts.length}: {ref}, " ++
                      if valid then "valid" else "not held"
        | _, _ => [s!"no state at {at_}"]

/-- A block whose last statement puts a reference to a binding of the block
into `p`: one edge forms the reference and ends the binding. -/
def blockEnd : String := program "" ["  let a = 1_u64;", "  let p = &a;", "  if a == 1_u64 {",
  "    let t = 3_u64;", "    set p = &t;", "  }", "  let e = a;"]

/-- A program whose `main` waits. -/
def waiting (decls : String) (body : List String) : String :=
  decls ++ "fn main() -> status: std::process::ExitStatus pure waits {\n" ++ "".intercalate (body.map (· ++ "\n")) ++
    "  return std::process::exit_status(code: 0_u8);\n}\n"

/-- An atomic block that puts a reference into its state into `p`, which
outlives the statement. -/
def stateOutlived : String := waiting "" ["  let a = 1_u64;", "  let p = &a;", "  let cell = shared_new::<u64>(value: 3_u64);",
  "  atomic value = &cell {", "    set p = &value^;", "    set value^ = 5_u64;", "  }", "  let e = a;", "  let z = e;"]

/-- A call whose later argument moves the binding an earlier one refers to,
which acceptance refuses, and one whose later argument moves another. -/
def argumentEnded (moved : String) : String := program (purseDecl ++
  "fn take(slot: &u64, purse: Purse) -> made: u64 reads(slot) {\n  let Purse(count: c, token: t) = move purse;\n" ++
  "  let Token(number: n, mark: m) = move t;\n  return n;\n}\n\n")
  ["  let s = make_purse(first: 6_u64);", "  let o = make_purse(first: 7_u64);",
   s!"  let x = take(slot: &s.count, purse: move {moved});", "  let y = x;"]

def report (what : String) (found : List String) : IO Unit :=
  FirstCaseCorners.expectNone what found

def atomicParams : RowParams := LeavingAtomic.withVariants [("main", binderName "cell" [2])]

#eval report "blockEnd" (failures DeclaredPlaces.params blockEnd)
#eval report "stateOutlived" (failures atomicParams stateOutlived)
#eval report "argumentEnded s" (failures DeclaredPlaces.params (argumentEnded "s"))
#eval report "argumentEnded o" (failures DeclaredPlaces.params (argumentEnded "o"))
#eval report "stepped" (failures DeclaredPlaces.params stepped)
#eval report "looped" (failures DeclaredPlaces.params looped)
#eval report "between" (failures DeclaredPlaces.params between)
#eval report "released" (failures (releasing ["b", "c"]) released)
#eval report "parted" (failures DeclaredPlaces.params parted)
#eval report "propagated" (failures (releasing ["b", "c"]) propagated)

end SelectedReferences
