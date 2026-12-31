module

public import Whitefoot.Derivation

/-! # Restricting the completed problem of DER-1 -/

@[expose] public section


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

/-- A part without join choices cannot gain a refutation by changing
which pairs of reads are open. -/
def DerPartRefutes : Prop :=
  ∀ (s s' : Strategy) (q e : Elab), q.st.PartOf e.st → q.st.choices = [] →
    q.refuted s = true → e.refuted s' = true

/-- Answer only on success, after checking the size of the whole problem. -/
def Der.partShortcut (part : Elab → Option Elab) (s : Strategy) (p : Problem) : Option Outcome :=
  let e := elaborate p .negated
  match e.ceiling, part e with
  | none, some q => if q.refuted s then some .proved else none
  | _, _ => none

def DerPartShortcutSound : Prop :=
  ∀ (part : Elab → Option Elab), (∀ e q, part e = some q → q.st.PartOf e.st ∧ q.st.choices = []) →
    ∀ s, ShortcutSound (partShortcut part s)

end Kernel
