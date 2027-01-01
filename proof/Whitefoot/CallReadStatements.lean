module

public import Whitefoot.DescribeStatements.Premises
public import Whitefoot.OwnProofs.Interface

/-!
# What a call leaves of the bindings its caller reads (part L8)

An invariant at the end of a block may be judged after the events of a node that
makes a call (`ReadAfter`). Chapter 7 judges its reads in the state those events
leave, and the strand runs in the activation again only when the callee has
returned. On the described prefix up to that return, `CallsKeepReads` says that what the judgment admits still stands then.

- `Usable`: what the analysis says of a binding a relation may read.
- `Stands`: what a machine has of it.
-/

@[expose] public section


namespace Kernel

namespace DescribeProof.RootsLive

section Judged

variable {Ty : Type}

/-- The analysis's state `a` lets a relation read the binding `x`: an own-mode
one is live, and a reference variable has a valid holder. -/
def Usable (b : Body Ty) (a : AState Ty) (x : String) : Prop :=
  (b.isOwn x = true ∧ x ∈ a.live) ∨ (b.isRef x = true ∧ ∃ h ∈ a.holders, h.name = x ∧ h.invalid = none)

/-- What a machine has of a binding a relation may read. -/
def Stands (s : Store) (t : History) (b : Body Ty) (act : ActId) (x : String) : Prop :=
  (b.isOwn x = true ∧ ∃ v, s.root? (.binding act x) = some (.owned v)) ∨
    (b.isRef x = true ∧ ∃ h ts, s.root? (.binding act x) = some h ∧ h.targets = some ts ∧
      refValid t (.binding act x) = true)

end Judged

/-- The strand runs in the activation, as `Reader.RunsIn` says of a source
machine. -/
def Acts {P : Type} (m : Machine P) (s : StrandId) (act : ActId) : Prop :=
  ∃ st g callers, m.strand? s = some st ∧ st.mode = .run ∧ st.frames = g :: callers ∧ g.act = act

end DescribeProof.RootsLive

open DescribeProof.RootsLive in
/-- A call leaves what a relation after it may read (#2135). The row at the
machine `x` makes a call in the activation `f.act`, and `y` is the first machine
at which the strand runs in that activation again. Each binding `z` usable in
the state the call's node leaves stands at `y`: the callee ends none of its
caller's references that the judgment keeps [EFF-5], and the return gives the
bindings their results.

The judgment compares the paths the call's row writes with the reference's own
[REF-2], and asks nothing of a write below another variant's payload or of one
at a primitive type, which moves no referent. So a proof needs of the callee's
run that the writes under such an entry are at places of the type it names, and
not only that they are at or below it. -/
def CallsKeepReads : Prop :=
  StepStaysCovered →
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed),
    DescribePremises w permits src env start received → RaceFreeRuns (R.started src start received) env →
    ∀ (x n1 y : Machine SourcePt) (earlier before : List (Machine SourcePt)) (s : StrandId) (st : Strand SourcePt)
      (f : Frame SourcePt) (store : Store) (evs : List RowEvent) (entry : SourcePt) (args : List (String × Held))
      (dests : List Place) (resume : SourcePt),
      DescribedSoFar (R := R) src env start received y before → y.ended = none → (n1 :: x :: earlier) <:+ (y :: before) →
      stepBy (R.started src start received) env x s = some n1 → Ready x s f → x.strand? s = some st →
      (w.realized src env start received).result x st f = .ok store evs (.call entry args dests resume) → Acts y s f.act →
      (∀ n rest, (n :: rest) <:+ before → earlier.length < rest.length → ¬ Acts n s f.act) →
      ∀ i j b o z, w.nodeOf f.point = some (i, j) → (R.bodies src)[i]? = some b →
        (w.realized src env start received).outAt i j = some o → Usable b o z → Stands y.store y.trace b f.act z

end Kernel
