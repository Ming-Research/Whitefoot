module

public import Whitefoot.DescribeStatements.Formed

@[expose] public section


namespace Kernel

variable {R : Reader}

/-! ## Calls started before a loop (#2063) -/

namespace Reader

variable (R : Reader)

/-- A point a way of one step passes and does not end at: one with a tag, or
one a call goes on at. -/
def Between (src : SourceProgram) (q : SPt) : Prop :=
  q.tag ≠ "" ∨ ∃ p before info after, SymCode.into (R.symbolic src) q = .continuation p before info after

/-- An edge of the symbolic code, a loop's back edge among them. -/
def EdgeTo (src : SourceProgram) (p q : SPt) : Prop :=
  p ∈ (SymCode.into (R.symbolic src) q).incoming ∨ ∃ acts, (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q

/-- Edges lead from one point to another, over none but those a way of one step
passes. -/
inductive Leads (src : SourceProgram) : SPt → SPt → Prop
  | here (p : SPt) : Leads src p p
  | on (p q r : SPt) : R.EdgeTo src p q → (q = r ∨ R.Between src q) → Leads src q r → Leads src p r

/-- What the symbolic code has of the calls that are started.

- `alone`: a row that starts a call makes no other.
- `loops`: on a way of one step between two points in the reach of a start
  (`startReach`), or from the start itself, a loop whose next iteration the way
  begins stands after the start. So the activation entered it after the start:
  the state on entering has what the name of each argument stands for, the
  name stands for the same in the state that comes back, and that state has
  every value of the first. A header keeps the values of the entering state alone (`FromHeader`),
  and no statement of a run says which names that state has. -/
structure StartsPrecede (src : SourceProgram) : Prop where
  alone : ∀ p acts info, (p, acts, info) ∈ (R.symbolic src).starts → ¬ PassesCall (R.symbolic src) p
  loops : ∀ p before info, (p, before, info) ∈ (R.symbolic src).starts →
    ∀ first last, (first = p ∨ startReach p first = true) → startReach p last = true →
    ∀ q b e acts eacts h st est, SymCode.into (R.symbolic src) q = .header e eacts h →
      (b, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
      (b = first ∨ (R.Between src b ∧ R.Leads src first b)) → (q = last ∨ (R.Between src q ∧ R.Leads src q last)) →
      R.stateAt src e = some est → R.stateAt src b = some st →
      (∀ n ∈ (est.applyAll eacts).nodes, n ∈ (st.applyAll acts).nodes) ∧
        ∀ y x, (y, x) ∈ info.values →
          (est.applyAll eacts).has ((est.applyAll eacts).canon x) = true ∧
            (est.applyAll eacts).canon x = (st.applyAll acts).canon x

end Reader

/-- `Reader.StartsPrecede` of every accepted program, by the shape of the code
that `srcCode` builds of its blocks. `DescribeProof/StartsPrecede.lean` proves
it. -/
def StartedCallsPrecede : Prop :=
  AcceptedCodeFormed → ∀ (R : Reader) (src : SourceProgram), R.Accepts src → R.Reads src →
    StateLaws (R.setting src) → R.StartsPrecede src

end Kernel
