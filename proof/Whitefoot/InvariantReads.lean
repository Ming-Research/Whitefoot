import Whitefoot.Ownership
import Whitefoot.StateSourceCode

/-!
# That a body lists what its invariants read

Chapter 7 judges a read of an invariant as any other access: its binding is
live [OWN-17] and a reference it goes through is valid [REF-2]. It takes the
reads from the body (`Node.reads`), since a relation is erased and no event of
a row stands for it. `InvariantReadsListed` says that the body lists each read
the symbolic code makes for an invariant, the steps of a local invariant's
certificate and of a loop's separation certificate included [PRF-1], at a
position of the node that the relation is judged at, and each read a counted loop makes of its endpoints and its counter
where it comes to its header. What a body lists beyond them can refuse a program and
admits none.

It says too that the body declares the binding as a reference exactly where
its type in the symbolic state is a reference's (`State.modeOf`, `Declares`):
chapter 7 asks of a read of an own-mode binding that it is live and of a read
through a reference that it is valid (`accessRejection`), and nothing of a
name the body declares neither way.
-/

namespace Kernel

/-- The place chapter 7 judges for a use of a clause whose name stands for the
binding `x`: the binding, or what the reference in it selects. The steps below
it are the relation's own [REL-4]. -/
def ReadUse.placeOf {Ty : Type} (u : ReadUse) (x : String) : RPlace Ty :=
  { root := .binding x, steps := if u.selection.isSome then [.deref] else [] }

/-- The reads of a certificate's step: both sides of its comparison, with the
binding a multiplicity names, or the values a named step is applied to
[PRF-1]. A step's own variables are bound in the fact it names, not in it. -/
def ProofUse.readUses : ProofUse → List ReadUse
  | .cmp _ a b => a.readUses [] ++ b.readUses []
  | .named _ args => args.flatMap (Term.readUses [])
  | .scaled m _ a b => (Term.name m).readUses [] ++ a.readUses [] ++ b.readUses []

/-- What a site's relations and their steps read. -/
def ReadSite.readUses {σ : StateSetting} (r : ReadSite σ) : List ReadUse :=
  r.clauses.flatMap Stated.readUses ++ r.steps.flatMap ProofUse.readUses

/-- How a body binds the root `x` of a state [TYPE-12]: as a reference where
the type of its version is a reference's. -/
def State.modeOf {σ : StateSetting} (st : State σ) (x : String) : Option BindMode :=
  ((st.rootVer x).bind st.tyOf).map fun ty => if (σ.referent ty).isSome then .ref else .own

/-- The body declares the binding `p` begins at with the mode `mode`, where
one is given, and `p` reads through the binding exactly where that is a
reference: a relation selects a referent of a reference alone, and reads no
reference itself [REL-5]. What a reference refers to is a root of the state
beside it (`referentBinding`) and no binding a relation names. -/
def Declares {Ty : Type} (b : Body Ty) (p : RPlace Ty) (mode : Option BindMode) : Prop :=
  ∀ m, mode = some m → ∀ x, p.root = .binding x → (b.decl? x).map (·.2) = some m ∧
    p.steps = (if m = .ref then [.deref] else []) ∧ referentBinding x = none

theorem declares_none {Ty : Type} (b : Body Ty) (p : RPlace Ty) : Declares b p none := fun _ h => by cases h

/-- The body lists the read of `p` at the node `at_`, judged in its entry
state, and declares its binding with the mode `mode`. -/
def ReadBefore {Ty : Type} (prog : OwnProgram Ty) (at_ : Option (Nat × Nat)) (p : RPlace Ty)
    (mode : Option BindMode) : Prop :=
  ∃ i j b node, at_ = some (i, j) ∧ prog[i]? = some b ∧ b.nodes[j]? = some node ∧
    ({ place := p } : ClauseRead Ty) ∈ node.reads ∧ Declares b p mode

/-- The body lists the read of `p` at the node `at_`, judged after its events:
after all of them where none ends a scope and none hands the activation on to
itself [FN-10], after which its bindings are the next passage's; otherwise before the scope exit and
after the ends of its innermost scopes. The scopes not ended by then are of
bindings that are roots where the relation is read (`here`), so every binding
the exit ends that is no root there has ended for the judgment too; and none
the exit ends is a root where the edge arrives (`later`), so the edge ends each
of them. It declares the binding as for `ReadBefore`. -/
def ReadAfter {Ty : Type} (prog : OwnProgram Ty) (at_ : Option (Nat × Nat)) (here later : String → Prop)
    (p : RPlace Ty) (mode : Option BindMode) : Prop :=
  ∃ i j b node r, at_ = some (i, j) ∧ prog[i]? = some b ∧ b.nodes[j]? = some node ∧ r ∈ node.reads ∧ r.place = p ∧
    Declares b p mode ∧
    (((∀ f n, Ev.transfer f n ∉ node.evs) ∧ (∀ scopes, Ev.scopeExit scopes ∉ node.evs) ∧
        r.after = node.evs.length ∧ r.left = 0) ∨
      ∃ scopes, node.evs[r.after]? = some (.scopeExit scopes) ∧
        (∀ xs ∈ scopes.drop r.left, ∀ x ∈ xs, here x) ∧ ∀ xs ∈ scopes, ∀ x ∈ xs, ¬ later x)

section

variable {σ : StateSetting} {Ty : Type}

/-- `x` is a root of the state at a point after some acts. -/
def RootAt (state : SPt → Option (State σ)) (input : SPt × List (Act σ)) (x : String) : Prop :=
  ∃ st, state input.1 = some st ∧ ((st.applyAll input.2).rootVer x).isSome = true

/-- The name of the counter of the loop whose header an edge passes. -/
def Arrive.counter (a : Arrive σ) : Option String :=
  a.passes.bind fun p => p.1.counted.map (·.name)

/-- The counter's name where the edge's `i`th relations are the header's:
the last of those read up to it. -/
def Arrive.counterAt (a : Arrive σ) (i : Nat) : Option String :=
  if i + 1 = a.reads.length then a.counter else none

/-- `x` is a root where the edge's `i`th relations, of the input `input`, are
read. Those of a loop's header, the last ones, are read where the state that
enters the loop holds too: a binding of a block that a further iteration's edge
ends is no root there. -/
def Arrive.rootAt (state : SPt → Option (State σ)) (a : Arrive σ) (i : Nat) (input : SPt × List (Act σ))
    (x : String) : Prop :=
  RootAt state input x ∧
    (i + 1 = a.reads.length → ∀ h entering last, a.passes = some (h, entering, last) → RootAt state entering x)

/-- Each binding a site's relations and their steps read is `listed`, with the
mode its type in the state there gives it. A bound variable is no
binding, a named constant has none, and `counter`, the counter's name of a loop
whose header the relations stand at, holds its value there by the loop's own
rule (`BinderHolds`). -/
def ReadSite.Listed (state : SPt → Option (State σ)) (r : ReadSite σ) (counter : Option String)
    (listed : RPlace Ty → Option BindMode → Prop) : Prop :=
  ∀ st, state r.input.1 = some st → ∀ u ∈ r.readUses, (∀ b ∈ u.scope, b.var ≠ u.root) →
    counter ≠ some u.root → ∀ x, (st.applyAll r.input.2).names.lookup u.root = some x →
      listed (u.placeOf x) ((st.applyAll r.input.2).modeOf x)

/-- What a loop reads at its header beside its invariants, `st` being the state
of an edge that comes there: the binding `x`, or where `through` is true what
the reference in it selects.

- `endpoint`: an endpoint of a counted loop.
- `counter`: the root its counter takes the next value from, where the state has
  it. -/
inductive HeaderRead (h : HeaderInfo) (st : State σ) : String → Bool → Prop
  | endpoint (y x : String) : y ∈ h.endpoints → st.names.lookup y = some x → HeaderRead h st x false
  | counter (b : Counted) : h.counted = some b → (st.rootVer b.next).isSome = true → HeaderRead h st b.next false

/-- The place of a read a loop makes at its header. -/
def headerPlace {Ty : Type} (x : String) (through : Bool) : RPlace Ty :=
  { root := .binding x, steps := if through then [.deref] else [] }

/-- The bodies list what the invariants of the symbolic code read, what
the steps of their certificates read, and what a loop reads at its header
beside them (`HeaderRead`), at the same position. `nodeOf` gives a machine
point its node.

- The steps of a loop's separation certificate are read with the loop's
  invariants, on each edge that comes to its header.
- A relation an edge passes is listed at the node the edge goes to, judged
  before its events, or at the node it comes from, judged after them. The first
  is where a loop's invariants and one before a statement are judged, and the
  second one at the end of a block: after a join of two arms it would be judged
  with the state of the other arm too.
- One after a loop's header is listed at the loop's head. It reads the loop's
  counter itself and no referent of it, a counter being an integer.
- One before a function's first statement is listed at its first node.

Part L2 gives a program's bodies this form (#2169), once the bodies (#2174) and
the symbolic code (#2175) are read from one source. -/
def InvariantReadsListed (c : SrcCode σ) (state : SPt → Option (State σ)) (fns : List SourceFn)
    (nodeOf : SourcePt → Option (Nat × Nat)) (prog : OwnProgram Ty) : Prop :=
  (∀ e ∈ c.arrivals, ∀ a ∈ e.2,
    (∀ (i : Nat) (r : ReadSite σ), a.reads[i]? = some r → r.Listed state (a.counterAt i) fun p mode =>
      ReadBefore prog (nodeOf e.1.2) p mode ∨
        ReadAfter prog (nodeOf e.1.1) (a.rootAt state i r.input) (RootAt state (SPt.of e.1.2, [])) p mode) ∧
    (∀ r ∈ a.afterHeader, r.Listed state a.counter (ReadBefore prog (nodeOf e.1.2)) ∧
      ∀ u ∈ r.readUses, (∀ b ∈ u.scope, b.var ≠ u.root) → a.counter = some u.root → u.selection = none) ∧
    ∀ h entering last, a.passes = some (h, entering, last) → ∀ st, state last.1 = some st →
      ∀ x through, HeaderRead h (st.applyAll last.2) x through →
        ReadBefore prog (nodeOf e.1.2) (headerPlace x through) ((st.applyAll last.2).modeOf x) ∨
          ReadAfter prog (nodeOf e.1.1) (fun y => RootAt state last y ∧ RootAt state entering y)
            (RootAt state (SPt.of e.1.2, [])) (headerPlace x through) ((st.applyAll last.2).modeOf x)) ∧
  ∀ f ∈ fns, ∀ e ∈ c.entryReads, e.1 = f.name → ∀ r ∈ e.2,
    r.Listed state none (ReadBefore prog (nodeOf (entryWith f).1))

end

end Kernel
