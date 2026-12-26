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

/-- The run of a program with what the check of facts carries at each machine. -/
structure Followed where
  d : TypeDecls
  prm : RowParams
  params : SourceStateParams (tracedOf d)
  src : Source
  sym : SrcCode (tracedOf d)
  carries : List FactsCarry

/-- The arrival a frame reads at a machine. -/
def Followed.read (r : Followed) (k : FactsCarry) (f : Frame SourcePt) : ArrivalAt (tracedOf r.d) :=
  arrivalRead (tracedOf r.d) (fun t => t) referentBinding (some k.records) [] f k.prev

def Followed.value (r : Followed) (k : FactsCarry) (f : Frame SourcePt) : SValuation :=
  witnessValuation r.src (r.read k f) f.act f.point ((k.wits.lookup f.act).getD { last := f.point })

def Followed.stateOf (r : Followed) (f : Frame SourcePt) : Except String (State (tracedOf r.d)) :=
  match stateAt r.sym (ObligationProblem.derives (σ := tracedOf r.d)) (SPt.of f.point) with
  | some st => .ok st
  | none => .error s!"no state at {f.point.fn} {f.point.pos} {f.point.phase}"

def followRun (prm : RowParams) (text : String) : Except String Followed :=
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
    let ended := (ks.getLast?.bind (·.prev.ended)).bind statusOf
    if ended != some 0 then .error s!"the run ends with {ended}" else
    .ok { d := typeDeclsOf tree, prm, params := tracedParams tree, src, sym, carries := ks }

/-- What fails along the run of a program's `main` in activation after
activation: the edge, how many of its acts are taken, and the references. -/
def failures (prm : RowParams) (text : String) : Except String (List Failure) := do
  let r ← followRun prm text
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) => do
    let some f := atPoint k.prev | return []
    let at_ := s!"{f.point.fn} {f.point.pos} {f.point.phase}"
    let st ← r.stateOf f
    let some fn := r.src.fn? f.point.fn | .error s!"no function at {at_}"
    let some (k', g) := (r.carries.drop (i + 1)).findSome? (fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | return []
    let edges := (symEdgesOf r.prm r.params r.src fn f.point).filter fun (e : SymEdge (tracedOf r.d)) =>
      e.dst == g.point
    let found ← edges.mapM fun (e : SymEdge (tracedOf r.d)) => do
      let edge := s!"{at_} to {g.point.pos} {g.point.phase}"
      let passed ← (List.range (e.acts.length + 1)).mapM fun n =>
        match takeActsWith followed (r.value k' g) st (e.acts.take n) (r.read k f) (r.value k f) with
        | none => Except.error s!"{edge}: act {n} of {e.acts.length} is not taken"
        | some (b, w) => .ok (n, st.applyAll (e.acts.take n), b, w)
      return passed.flatMap fun (n, now, b, w) => (unselected st now b w).map fun ((ref, h, valid) : String × Held × Bool) =>
        let ended := ((passed.take n).zip e.acts).any fun ((_, before, c, u), act) =>
          before.has ref && (endOf before c u act).any h.endedBy
        ({ edge, taken := n, ref, valid, ended } : Failure)
    return found.flatten
  return found.flatten

/-! ## The version a reference variable holds now -/

/-- The reference variables whose binding is valid and whose current version
reads a target. With each: whether `referenceValid` counts the version itself
as held, and whether the version selects one target, the place it holds. -/
def bound {σ : StateSetting} [DecidableEq σ.Ty] (st : State σ) (a : ArrivalAt σ) (v : SValuation) :
    List (String × Bool × Bool) :=
  let memo := evalAll σ v st
  st.roots.filterMap fun (root, ver) => do
    let ty ← (st.tyOf ver).bind σ.referent
    guard (st.readsTarget ver)
    let p ← a.place root
    guard (σ.refValid a.history p.root)
    let h ← contentIn memo ver
    let selects := match (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v memo) with
      | [t] => targetAt σ st v a.store t h ty
      | _ => false
    return (root, referenceValid st a v ver, selects)

/-- `bound` at each point where the run's `main` executes a row next. -/
def boundAlong (prm : RowParams) (text : String) : Except String (List (String × String × Bool × Bool)) := do
  let r ← followRun prm text
  let found ← r.carries.mapM fun (k : FactsCarry) => do
    let some f := atPoint k.prev | return []
    let st ← r.stateOf f
    return (bound st (r.read k f) (r.value k f)).map fun x => (s!"{f.point.fn} {f.point.pos} {f.point.phase}", x)
  return found.flatten

/-! ## The end of another passage's call -/

/-- At each arrival after a call that ran a body, for each such arrival at the
same point: whether the history is the arrival's own, and how many references
the statement speaks of have no target there, with the history of the other
arrival put in place of its own. The numbers are of the values a valid binding
holds and of the current versions (`bound`). `CallEnded` admits the end of any call the activation made
at the point, so also these histories. -/
def acrossCalls (prm : RowParams) (text : String) : Except String (List (Bool × Nat × Nat)) := do
  let r ← followRun prm text
  let after := r.carries.zipIdx.filterMap fun ((k, i) : FactsCarry × Nat) => do
    let f ← atPoint k.prev
    let k1 ← r.carries[i + 1]?
    let inner ← atPoint k1.prev
    guard (inner.act != f.act)
    (r.carries.drop (i + 1)).findSome? fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (i, f.point, k', g) else none
  let found ← after.mapM fun (i, call, k, g) => do
    let st ← r.stateOf g
    return (after.filter fun (_, call', _, _) => call' == call).map fun (j, _, k', g') =>
      let a := { r.read k g with history := (r.read k' g').history }
      let v := r.value k g
      (i == j, (unselected st st a v).length, ((bound st a v).filter fun x => !x.2.2).length)
  return found.flatten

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

/-- A loop that ends the target of `r` in its second passage alone, before a
call. In the first program `r` is bound once and the value it refers into moves
away; in the second the passage puts a reference to its own binding into `r`. -/
def movedLater : String := program (pairDecl ++ "fn four() -> made: u64 pure {\n  return 4_u64;\n}\n\n")
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let r = &s.left;", "  for (i in 0_u64..2_u64) {",
   "    if i == 1_u64 {", "      let q = move s;", "    }", "    let c = four();",
   "    set s = Pair(left: 3_u64, right: 4_u64);", "  }", "  let e = 1_u64;"]

def reboundLater : String := program "fn four() -> made: u64 pure {\n  return 4_u64;\n}\n\n"
  ["  let k = 1_u64;", "  let r = &k;", "  for (i in 0_u64..2_u64) {", "    if i == 1_u64 {", "      let t = 3_u64;",
   "      set r = &t;", "    }", "    let c = four();", "  }", "  let e = k;"]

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

/-! ## Probe: joined versions, and the end of another passage's call -/

def showing {α : Type} [Repr α] (what : String) (found : Except String α) : IO Unit :=
  match found with
  | .error e => throw (IO.userError s!"{what}: {e}")
  | .ok x => throw (IO.userError s!"{what}: {repr x}")

#eval showing "bound rebound" (boundAlong DeclaredPlaces.params rebound)
#eval showing "bound reboundLater" (boundAlong DeclaredPlaces.params reboundLater)
#eval showing "across movedLater" (acrossCalls DeclaredPlaces.params movedLater)
#eval showing "across reboundLater" (acrossCalls DeclaredPlaces.params reboundLater)

end SelectedReferences
