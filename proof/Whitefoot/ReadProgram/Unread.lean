module

public import Whitefoot.ReadProgram.LinkedSource
public import Whitefoot.ReadProgram.ClauseAccess
public import Whitefoot.ReadProgram.StateInputs

/-!
# What the data of the calls and the states leaves unread

`unreadData` lists every place of the bound unit that the data of this
directory does not hold as the draft has it. A program with an entry gets no
verdict: that is no acceptance and no rejection. Beside it stands
`unreadProgram`, of the records alone. A generic function that no chapter
judges as written is no entry (`uninstantiated`).
-/

@[expose] public section


namespace Kernel.ReadProgram

open ReadRecords (Unread)

/-- The unread places of a program already built. -/
def Built.unread (b : Built) (o : Outer) (sel : Selected) : List Unread :=
  let prm := rowInputs b o sel
  let sp := stateParams b o prm (chapterInput b o prm)
  b.unreadCallables ++ o.unread ++ sel.unread ++ b.unreadInvariants ++ b.unreadClauses ++ b.clauseAccess ++
    b.overCarried prm sp id

/-- The unread places of a program: of its source, its signatures, its calls,
its places, its clauses and the types that carry invariants. -/
def unreadData (g : Given) (src : SourceProgram) : List Unread :=
  let b := builtOf g src
  unreadSource g src ++ b.unread (outerOf b) (selectedOf b)

end Kernel.ReadProgram
