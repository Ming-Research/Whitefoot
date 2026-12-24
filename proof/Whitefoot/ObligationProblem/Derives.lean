import Whitefoot.ObligationProblem.Translate
import Whitefoot.StateProof.ReadMap.Source

/-!
# The derivation of an obligation in a state (parts L8 and L9)

`derives` maps each name an obligation reads to a value of the state
(`State.valuesFor`), as a fact written over such names enters a state, and
asks `derivesValues` of the clause over those values.
-/

namespace Kernel.ObligationProblem

open ReadMapProof

variable {σ : StateSetting}

mutual
/-- `Shaped`, decided. -/
def shapedB (V : List String) : Term → Bool
  | .lit .. | .name _ => true
  | .entry t => t.isRead && shapedB V t
  | .field t _ | .payload t _ _ | .measure t _ => shapedB V t
  | .deref t => (bareName t).all (!V.contains ·) && shapedB V t
  | .index t i | .add t i | .sub t i | .mul t i => shapedB V t && shapedB V i
  | .row _ _ args => shapedTsB V args

def shapedTsB (V : List String) : Terms → Bool
  | .nil => true
  | .cons t r => shapedB V t && shapedTsB V r
end

/-- `RelShaped`, decided. -/
def relShapedB (V : List String) : Rel → Bool
  | .truth1 _ a => relShapedB V a
  | .truth2 _ a b => relShapedB V a && relShapedB V b
  | .cmp _ a b | .defined _ a b | .paired a b => shapedB V a && shapedB V b
  | .isV t _ _ | .bare t => shapedB V t
  | .unchanged t => t.isRead && t.selectsReferent && shapedB V t

/-- `BindersShaped`, decided. -/
def bindersShapedB : List String → List Binder → Bool
  | _, [] => true
  | V, b :: bs => shapedB V b.lo && shapedB V b.hi && bindersShapedB (b.var :: V) bs

/-- `StatedShaped`, decided. -/
def statedShapedB : Stated → Bool
  | .rel r => relShapedB [] r
  | .range c => bindersShapedB [] c.binders && (c.guards ++ c.concl).all (relShapedB (c.binders.map (·.var)))

/-- A root's version at the function's entry, where the state has it at the
type of the root's version now. -/
def entryVersion (st : State σ) (r : String) : Option String :=
  let e := entryVerName r
  if st.isVer e && match st.rootVer r with
      | some cur =>
        match st.tyOf e, st.tyOf cur with
        | some a, some b => σ.sameTy a b
        | _, _ => false
      | none => true
  then some e else none

/-- The names a map gives that are known to hold values of their types: each
name's own value whose type is no reference's, and the referent of a reference
that is no range, where it is no formal's. -/
def mappedTyped (st t : State σ) (m : ReadMap) (us : List ReadUse) : List String :=
  (us.filterMap fun u =>
    match u.selection with
    | none => (m.name u.root).filter fun y => (t.tyOf y).any fun ty => (σ.referent ty).isNone
    | some _ => if (m.length u.root).isNone && !st.selectsFormal u.root then u.mapped m else none).eraseDups

/-- Whether a clause, under premises, is derived in a state: the state is
formed, no read is of a name in scope that a constant has too, each read of the
clauses has a value there, and the one derivation derives the clause over those
values. -/
def derivesStated (st : State σ) (ps : List Stated) (g : Stated) : Bool :=
  let us := (ps ++ [g]).flatMap Stated.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (entryVersion st) (some us)
  st.WellFormed && us.all (fun u => (st.names.lookup u.root).isNone || (σ.constant u.root).isNone) &&
    (ps ++ [g]).all statedShapedB &&
    match ps.mapM (Stated.checkedValues σ m · []), g.checkedValues σ m [] with
    | some ps', some g' => derivesValues t (mappedTyped st t m us) ps' g'
    | _, _ => false

/-- Whether a read is the whole of a range the state resolves a reference to.
A range is no value, so no comparison states that one is defined: the
reference is valid wherever the obligation is asked (`frameReads`). -/
def rangeReferent (st : State σ) (t : Term) : Bool :=
  let made (x : String) (pick : ReadMap → String → Option String) : Bool :=
    let (_, m) := st.valuesFor [x] (entryVersion st) (some (t.readUses []))
    (m.length x).isSome && (pick m x).isSome
  match t with
  | .deref (.name x) => made x ReadMap.deref
  | .deref (.entry (.name x)) => made x ReadMap.entryDeref
  | _ => false

/-- The one derivation of an obligation in a state. A read is defined where it
has a value, which the comparison of it with itself asks, and a range where
its reference is one (`rangeReferent`). -/
def derives (st : State σ) : Obligation → Bool
  | .holds _ _ s _ | .routed _ _ s => derivesStated st [] s
  | .entails ps g => derivesStated st ps g
  | .defined _ _ t => !t.hasStep || rangeReferent st t || derivesStated st [] (.rel (.paired t t))
  | .scopedDefined _ _ bs t =>
    derivesStated st [] (.range { name := "", binders := bs, guards := [], concl := [.paired t t] })

end Kernel.ObligationProblem
