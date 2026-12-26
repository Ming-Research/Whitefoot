import Fixtures.ArrivalMoments
import Fixtures.LeavingAtomic

/-!
# The target each live reference selects, along real runs

`ReferencesSelect` (`Whitefoot/DescribeStatements.lean`) says of each arrival a
run's edges pass that a live reference has one selected target, which resolves
to the place the reference holds (`SelectedSource`). Here the acts of every edge
the runs of these programs take are taken one by one, and at each arrival the
statement is decided of every reference node it speaks of.

The runs show two faults of the statement:

- it counts as live every reference no root holds at the edge's source, also
  one a later act of the edge has ended: a block whose last statement puts a
  reference to its own binding into an outer one forms it and ends it on one
  edge (`blockEnd`);
- the end of an atomic statement ends no reference into the object's state in
  the trace (`invEvOf`), while its root leaves the symbolic state [SHARE-2,
  REF-2], so each such reference stays valid without a target (`stateOutlived`).

Where an unheld reference counts as live only until an act after the one that
formed it ends it, the first fault is gone.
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
    List (String × Held × Bool) :=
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
    return (ref, h, valid)

/-- What an act taken from the arrival `a` ends of references: the event of the
place it changes, or of the root that leaves scope. -/
def endOf {σ : StateSetting} [DecidableEq σ.Ty] (st : State σ) (a : ArrivalAt σ) (v : SValuation) :
    Act σ → Option (InvEv Place Root)
  | .write root path w _ => (placeUnder σ st v root path).map w.event
  | .through ref path w _ =>
    match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) with
    | [t] => (throughPlace σ st v a.store ref t path).map w.event
    | _ => none
  | .leave root => some (.scopeEnd (a.leaving root))
  | _ => none

/-- A reference of which the statement is false after some acts of an edge. -/
structure Failure where
  edge : String
  taken : Nat
  ref : String
  /-- Whether a valid binding holds it; otherwise none held it before the edge. -/
  valid : Bool
  /-- Whether an act of the edge after the one that formed it ends it. -/
  ended : Bool
  deriving BEq, Repr

def Failure.text (f : Failure) : String :=
  s!"{f.edge}, after {f.taken}: {f.ref}, {if f.valid then "valid" else "unheld"}{if f.ended then ", ended" else ""}"

/-- What fails along the run of a program's `main` in activation after
activation: the edge, how many of its acts are taken, and the references. -/
def failures (prm : RowParams) (text : String) : Except String (List Failure) :=
  match treeOf text with
  | none => .error "the text derives no tree"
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
    if ended != some 0 then .error s!"the run ends with {ended}" else
    (ks.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) => do
      let some f := atPoint k.prev | return []
      let at_ := s!"{f.point.fn} {f.point.pos} {f.point.phase}"
      let some st := stateAt sym derives (SPt.of f.point) | .error s!"no state at {at_}"
      let some fn := src.fn? f.point.fn | .error s!"no function at {at_}"
      let some (k', g) := (ks.drop (i + 1)).findSome? (fun (k' : FactsCarry) =>
        (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | return []
      let edges := (symEdgesOf prm (tracedParams tree) src fn f.point).filter fun (e : SymEdge σ) => e.dst == g.point
      let found ← edges.mapM fun (e : SymEdge σ) => do
        let edge := s!"{at_} to {g.point.pos} {g.point.phase}"
        let passed ← (List.range (e.acts.length + 1)).mapM fun n =>
          match takeActsWith followed (value k' g) st (e.acts.take n) (read k f) (value k f) with
          | none => Except.error s!"{edge}: act {n} of {e.acts.length} is not taken"
          | some (b, w) => .ok (n, st.applyAll (e.acts.take n), b, w)
        return passed.flatMap fun (n, now, b, w) => (unselected st now b w).map fun ((ref, h, valid) : String × Held × Bool) =>
          let ended := ((passed.take n).zip e.acts).any fun ((_, before, c, u), act) =>
            before.has ref && (endOf before c u act).any h.endedBy
          ({ edge, taken := n, ref, valid, ended } : Failure)
      return found.flatten).map List.flatten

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

/-- A reference put in place on both arms of a conditional, read after it, and
one a loop rebinds, read in it and after it. -/
def rebound : String := program (pairDecl ++ "fn bump(slot: &u64) -> made: u64 writes(slot) {\n" ++
    "  set slot^ = 9_u64;\n  return 4_u64;\n}\n\n")
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let k = 7_u64;", "  let p = &k;", "  if k == 7_u64 {",
   "    set p = &s.left;", "  } else {", "    set p = &s.right;", "  }", "  let a = p^;", "  let q = &s.right;",
   "  for (i in 0_u64..2_u64) {", "    let b = q^;", "    set q = &s.left;", "    let c = bump(slot: q);", "  }",
   "  let d = q^;", "  set p^ = d;", "  let e = p^;"]

/-- Fails the build unless what `found` is of a program is as expected. -/
def expect (what : String) (ok : List Failure → Bool) (found : Except String (List Failure)) : IO Unit :=
  match found with
  | .error e => throw (IO.userError s!"{what}: {e}")
  | .ok fs => if ok fs then pure () else throw (IO.userError s!"{what}: {fs.map Failure.text}")

/-- Only ended references the statement still counts as live, one at least. -/
def endedOnly (fs : List Failure) : Bool := !fs.isEmpty && fs.all fun f => !f.valid && f.ended

def atomicParams : RowParams := LeavingAtomic.withVariants [("main", binderName "cell" [2])]

/-! ## A reference formed and ended on one edge -/

#eval expect "blockEnd" endedOnly (failures DeclaredPlaces.params blockEnd)
#eval expect "looped" endedOnly (failures DeclaredPlaces.params looped)
#eval expect "between" endedOnly (failures DeclaredPlaces.params between)
-- An argument moved after a reference into it is formed.
#eval expect "argumentEnded s" endedOnly (failures DeclaredPlaces.params (argumentEnded "s"))

/-! ## A reference into the state of an atomic statement that has completed -/

#eval expect "stateOutlived" (fun fs => !fs.isEmpty && fs.all (·.valid)) (failures atomicParams stateOutlived)

/-! ## Runs in which every live reference selects its target -/

#eval expect "argumentEnded o" (·.isEmpty) (failures DeclaredPlaces.params (argumentEnded "o"))
#eval expect "rebound" (·.isEmpty) (failures DeclaredPlaces.params rebound)
#eval expect "stepped" (·.isEmpty) (failures DeclaredPlaces.params stepped)
#eval expect "released" (·.isEmpty) (failures (releasing ["b", "c"]) released)
#eval expect "parted" (·.isEmpty) (failures DeclaredPlaces.params parted)
#eval expect "propagated" (·.isEmpty) (failures (releasing ["b", "c"]) propagated)

end SelectedReferences
