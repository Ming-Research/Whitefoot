import Fixtures.SelectedReferences

/-!
# A reference no binding holds, along real runs

`v[lo..hi][i]` forms a reference to a run and uses it in the same statement; no
variable ever holds it. An access through it is taken as `ActTaken` asks, so
`referenceValid` counts it. It counts neither a value that a variable was given
and holds no longer, though a read of the variable gave that value its name, nor
one whose binding has ended [REF-1, REF-2].
-/

namespace TemporaryReferences

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

/-- One act, taken as `takeAct` does, and the forming of a run, which that has
no case for, where the machine selects the run its operands name (`rangeAt`). -/
def takeOne {σ : StateSetting} [DecidableEq σ.Ty] (history : HistoryOf σ) (later : SValuation) (st : State σ)
    (act : Act σ) (a : ArrivalAt σ) (v : SValuation) : Option (ArrivalAt σ × SValuation) :=
  match act with
  | .formRange name _ root path ty selector extent =>
    let batch := supplied st act later
    let u := v.supply batch
    if (st.nodes.all fun n => (batch.lookup n.name).isNone) && newNodesB st u act &&
        rangeAt σ st u a name root path ty selector (st.canonTerm extent)
    then some (a, placed u a) else none
  | _ => takeActsWith history later st [act] a v

/-- An act that uses a reference, by its kind and the reference. -/
def useOf {σ : StateSetting} : Act σ → Option (String × String)
  | .through ref .. => some ("write", ref)
  | .readThrough _ ref _ => some ("read", ref)
  | .refPart _ ref .. => some ("part", ref)
  | _ => none

/-- What the acts of an edge do from an arrival: the uses of a reference that are
taken, and the first act that is not, by its place among them. -/
def usesOn {σ : StateSetting} [DecidableEq σ.Ty] (history : HistoryOf σ) (later : SValuation) :
    Nat → State σ → List (Act σ) → ArrivalAt σ → SValuation → List (String × String) × Option Nat
  | _, _, [], _, _ => ([], none)
  | i, st, act :: acts, a, v =>
    match takeOne history later st act a v with
    | none => ([], some i)
    | some (b, w) =>
      let (uses, stop) := usesOn history later (i + 1) (st.perform act) acts b w
      ((useOf act).toList ++ uses, stop)

/-- The kinds of the uses of a temporary run (`runActs` names one so) that the
run of a program's `main` takes, and the edges with an act it does not take. -/
def temporaryUses (text : String) : Except String (List String × List String) := do
  let r ← followRun DeclaredPlaces.params text
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) =>
      show Except String (List (List String × List String)) from do
    let some f := atPoint k.prev | return []
    let st ← r.stateOf f
    let some fn := r.src.fn? f.point.fn | .error s!"no function {f.point.fn}"
    let some (k', g) := (r.carries.drop (i + 1)).findSome? (fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | return []
    let edges := (symEdgesOf r.prm r.params r.src fn f.point).filter fun (e : SymEdge (tracedOf r.d)) => e.dst == g.point
    return edges.map fun (e : SymEdge (tracedOf r.d)) =>
      let (uses, stop) := usesOn recorded (r.value k' g) 0 st e.acts (r.read k f) (r.value k f)
      ((uses.filter fun (u : String × String) => u.2.endsWith " run").map (·.1),
        (stop.map fun n => s!"{f.point.pos} {f.point.phase}, act {n} of {e.acts.length}").toList)
  return (found.flatten.flatMap (·.1), found.flatten.flatMap (·.2))

private def ones := "  let v = array_filled::<u64, 3>(value: 1_u64);"

#eval expectRun "a write through a run no binding holds" (· == (["write"], []))
  (temporaryUses (program "" [ones, "  set v[1_u64..3_u64][0_u64] = 9_u64;", "  let a = v[1_u64];", "  let b = a;"]))
#eval expectRun "a read through a run no binding holds" (· == (["read"], []))
  (temporaryUses (program "" [ones, "  let a = v[1_u64..3_u64][0_u64];", "  let b = a;"]))

/-- The references the acts of `main` formed, as the state has them where its last
row executes: how many have a content there, and how many `referenceValid`
counts. -/
def formedAtEnd (text : String) : Except String (Nat × Nat) := do
  let r ← followRun DeclaredPlaces.params text
  let some (k, f) := (r.carries.filterMap fun (k : FactsCarry) => (atPoint k.prev).map fun f => (k, f)).getLast?
    | .error "no arrival"
  let st ← r.stateOf f
  let (a, v) := (r.read k f, r.value k f)
  let formed := st.nodes.filter fun n => match n.kind with
    | .val (.ref _) => (contentIn (evalAll _ v st) n.name).isSome
    | _ => false
  return (formed.length, (formed.filter fun n => referenceValid st a v n.name).length)

private def two := ["  let a = 1_u64;", "  let c = 2_u64;", "  let r = &a;"]

#eval expectRun "a variable's reference" (· == (1, 1)) (formedAtEnd (program "" (two ++ ["  let e = r^;"])))
-- The first of the two is what `r` held before.
#eval expectRun "a variable bound again" (· == (2, 1))
  (formedAtEnd (program "" (two ++ ["  let d = r^;", "  set r = &c;", "  let e = r^;"])))
-- The condition is of a call's result, so the state keeps both ways and the variable
-- has a version of the join.
#eval expectRun "a variable bound again on one arm" (· == (2, 0))
  (formedAtEnd (program "fn four() -> made: u64 pure {\n  return 4_u64;\n}\n\n"
    (two ++ ["  let z = four();", "  if z == 4_u64 {", "    set r = &c;", "  }", "  let e = r^;"])))
#eval expectRun "a variable whose reference a move ended" (· == (1, 0))
  (formedAtEnd (program pairDecl
    ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let r = &s.left;", "  let q = move s;", "  let e = 1_u64;"]))

end TemporaryReferences
