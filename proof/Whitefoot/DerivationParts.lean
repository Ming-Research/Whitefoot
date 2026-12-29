import Whitefoot.Derivation

/-! # Restricting the completed problem of DER-1 -/

namespace Kernel

open Der

/-- Keep the read order and any subset of what the decision reads.
Definitions enter the decision only through their cases. -/
structure Der.St.PartOf (q st : St) : Prop where
  reads : q.reads.Sublist st.reads
  lits : q.lits ⊆ st.lits
  bounds : q.bounds ⊆ st.bounds
  facts : q.facts ⊆ st.facts
  insts : q.insts ⊆ st.insts
  defs : ∀ d ∈ q.defs, ∃ d' ∈ st.defs, d'.cases = d.cases
  choices : q.choices ⊆ st.choices

/-- Even a part keeping join choices cannot refute a satisfiable problem. -/
def DerPartSound : Prop :=
  ∀ (s : Strategy) (q e : Elab), q.st.PartOf e.st → q.refuted s = true →
    ¬ ∃ I, e.st.Holds I

end Kernel
