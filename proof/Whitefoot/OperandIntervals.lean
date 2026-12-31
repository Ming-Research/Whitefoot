module

public import Whitefoot.StateJoin
public import Whitefoot.StateSource

/-!
# The intervals of an occurrence's operands (OP-17, OP-18)

`readOccurrence` gives an operand its interval where the state holds it as one
value. An exact multiplication asks for those of its other operands too, which
the facts of the state give.
-/

@[expose] public section


namespace Kernel

/-- The interval of an integer value of a state [OP-18], from the greatest
integer its facts leave the value and the least: `StateSetting.theorySup` is the
least bound above which the theory step finds a contradiction with no case tried
(`ObligationProblem.sup_least`), so each end is the one [OP-18]'s search
(`intervalOf`) looks for. -/
def basisInterval {σ : StateSetting} (st : State σ) (x : String) (ty : IntTy) : Option Itv :=
  if basisContradictory σ st then none
  else
    let v := st.canon x
    let most := fun (t : Term) => σ.theorySup (st.plainRels ++ rangeRels σ st [v]) t
    some ⟨((most (.sub (tK 0) (.name v))).map (- ·)).getD ty.lo, (most (.name v)).getD ty.hi⟩

/-- An occurrence with the intervals of its operands: a constant's is its value,
and every other integer's is read of the state. -/
def allIntervals {σ : StateSetting} (st : State σ) (args : List String) (occ : Occurrence) : Occurrence :=
  let itvs := ((args.zip occ.tys).zip occ.ctx.itvs).map fun ((x, t), known) =>
    match known, t with
    | some i, _ => some i
    | none, .int bits signed => (IntTy.ofShape? bits signed).bind (basisInterval st x)
    | none, _ => none
  { occ with ctx := { occ.ctx with itvs } }

/-- The intervals of the operands of an exact multiplication, whose Domain
reads them [OP-17]. -/
def withIntervals {σ : StateSetting} (st : State σ) (args : List String) (occ : Occurrence) : Occurrence :=
  if occ.op != .mul then occ else allIntervals st args occ

end Kernel
