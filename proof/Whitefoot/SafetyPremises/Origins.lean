module

public import Whitefoot.MemberTurns
public import Whitefoot.SafetyPremises.Common

/-!
# Where the rows of an execution without taken permissions come from

A row of such an execution is the row of a node of chapter 7's body, or the
return of a member (`OrderedReturn`), which has no node. A guard is of the
atomic statement whose node its frame waits at.
-/

@[expose] public section


namespace Kernel

variable {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
  (received : start.Formed)

/-- A guard is read at the header of the frame that is actually waiting. -/
def OrderedHeader (m : Machine SourcePt) : Prop :=
  ∀ s (st : Strand SourcePt) f fs o hd seen next,
    m.ended = none → m.strand? s = some st → st.completed = false → st.pending = [] →
    st.frames = f :: fs → st.mode = .atomic o hd seen next → hd.words[seen.length]? = none →
    (hd.held o).any (fun j => m.strands.any fun y => y.id != st.id && y.holding.contains j) = false →
    ∃ fn j c a node, w.nodeOf f.point = some (fn, j) ∧
      nodeAt? (R.cells src) (R.bodies src) (R.answers src) fn j = some (c, a, node) ∧
      node.beginsAtomic = true

/-- The row's actual node, or both chapters' marks of the return.
The ownership stop exclusion alone would lose this distinction. -/
structure OrderedOrigins (m : Machine SourcePt) : Prop where
  row : ∀ s st f fs, RunningFrame (R.started src start received) env m s st f → st.frames = f :: fs →
    (∃ fn j c a node, w.nodeOf f.point = some (fn, j) ∧
      nodeAt? (R.cells src) (R.bodies src) (R.answers src) fn j = some (c, a, node)) ∨
    ∃ below tail name, fs = below :: tail ∧
      OrderedReturn (R.bodies src) w.nodeOf (R.started src start received) m st f below ∧
      w.memberEnd f.point = some name
  header : OrderedHeader w src m

end Kernel
