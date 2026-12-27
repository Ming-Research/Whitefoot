import Whitefoot.ExchangeOf
import Whitefoot.Judgments
import Whitefoot.MemberKinds
import Whitefoot.ViewsTyped

/-!
# What two views of one program give part L4

`RealizesProgram` takes conjuncts of chapter 7's bodies that other chapters
judge of the source. `ViewsRealize` states that they follow where the two
views agree (`ViewsAgree`), both chapters accept, the program is within the
limit of what is proved (`coarseCallsOk`, `RowAloneSeparates`) and the source
was read as typing judged it (`ViewPremises`). `RealizesRest` is what is left
for the run and the code. `ViewsCoverWrites` and `ViewsCoverReads` are the
two halves of the effect cover chapter 9 takes of part L4 (`RowCoverHyp`)
up to the first taken launch (`NoneTaken`, #2118 owes both thereafter),
and `ViewsOverlapSound` its overlap answers. `GuardReadsCovered`
(`ViewsProof/Guarded.lean`) says what `ViewsCoverReads` does of an atomic
statement's guard, whose reads are accesses of no row, and
`GuardReadsDeclared` puts them under the declared one.
-/

namespace Kernel

/-- What `ViewsRealize` takes of the program beside acceptance. None is a
condition of acceptance.

- `agree`: the views describe one program. The reading of a program (#762)
  proves it of the two views it gives.
- `calls` and `rows`: the program is within the limit that #2018 (positions,
  window parts and contracts), #2090 (captured lengths) and #2047 (parameters a
  row does not name) remove.
- `read`: each call is a written one chapters 4, 6 and 8 accept (#762).
- `formations`: each formation and each selection through a reference is a
  written one chapter 6 types (#762).
- `events`: the rest of what is asked of an event's places and types, with each
  value a return gives having the type its result declares (#762). FN-1's
  judgment gives the number of values a return gives.
- `parts`: the types of a written place and of its locations agree (#762).
- `constants`: no event writes a named constant itself [SET-1] (#762).
- `exchanges`: OP-11 admits every exchange [OP-11] (#762 reads which operands
  copy).
- `constArgs`: CONST-2 accepts a const program that lists each constant a
  call may write [CONST-2] (#762 reads it). -/
structure ViewPremises {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K] (tc : TypeCells T)
    (pr : Nat → Nat → Query T → Bool) (bodies : OwnProgram T) (prog : Prog T K)
    (states : String → Nat → OverlapAt T) (vm : ViewMap) : Prop where
  agree : ViewsAgree tc pr bodies prog states vm
  calls : coarseCallsOk prog states = true
  rows : RowAloneSeparates prog states
  read : CallsRead tc bodies
  formations : FormationsRead tc bodies
  events : otherEventsTyped tc bodies = true
  parts : writtenStructural tc pr bodies = true
  constants : constantsUnwritten tc pr bodies = true
  exchanges : ∃ (_ : Repr T) (copyAt : Nat → Nat → Nat → Bool),
    ∀ x ∈ programOp11 tc pr copyAt bodies, x.2.accepts = true
  constArgs : ∃ (inv : Inventory) (p : ConstProgram),
    judgeConst2 inv p = .accept ∧ ∀ x ∈ constWritesOf prog, x ∈ p.writes

/-- The conjuncts of `RealizesProgram` that no judgment of the two views
gives: the bodies' form and names, the entry, each step of a running frame,
what the store owes to two places held apart (`CutEntriesApart`, #2018 and
#814), what the host gives (`HostValuesFit`), and what a run keeps. #1225 owes the entry's node with the steps. -/
def RealizesRest {C P T : Type} [Code C P] [DecidableEq T] (c : C) (env : Env) (tc : TypeCells T)
    (pr : Nat → Nat → Query T → Bool) (bodies : OwnProgram T) (nodeOf : NodeMap P T)
    (val : Machine P → Frame P → Valuation) : Prop :=
  programFormed tc pr bodies = true ∧ namesFormed bodies = true ∧
  nodeOf (Code.entry c) = some (0, 0) ∧ (EntryRealized c tc bodies nodeOf ∧ entryReturnsOne bodies = true) ∧
  (∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P), RunningFrame c env m s st f →
    ∃ fn j, nodeOf f.point = some (fn, j) ∧
      stepRealizes tc (val m f) bodies nodeOf pr fn j m.store f.act (rowStoreBefore c m st f) st.frames
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true) ∧
  CutEntriesApart c env tc pr bodies nodeOf val ∧
  (CreationsWalkTheirType c env tc bodies nodeOf ∧ HostValuesFit c env tc pr bodies nodeOf val) ∧
  CapturesKept c env tc pr bodies nodeOf val ∧ LawfulCells tc

/-- Code that realizes the rest realizes an accepted program whose two views
agree: `programArgsApart` and `refArgsApart` follow from EFF-5 and OP-11,
`callsTyped` from GRAM-8, TYPE-5, TYPE-8, OP-12, OWN-13, WAIT-3, FN-1 and FN-10,
`tailArgsFromParams` from FN-10, `rowsCover` from EFF-1, EFF-2 and CONST-2,
and `apartGround` from the function's row. No judgment gives
`writesFromRows`: it is a clause of the views' agreement (`viewsAgree`), which
the reading of a program (#762) proves. -/
def ViewsRealize : Prop :=
  ∀ (C P T K : Type) [Code C P] [DecidableEq T] [TypeSys T] [ContractReads K] (c : C) (env : Env)
    (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (bodies : OwnProgram T) (prog : Prog T K)
    (states : String → Nat → OverlapAt T) (vm : ViewMap) (nodeOf : NodeMap P T)
    (val : Machine P → Frame P → Valuation),
    accepted tc pr bodies = true → Accepted prog states → ViewPremises tc pr bodies prog states vm →
    RealizesRest c env tc pr bodies nodeOf val → RealizesProgram c env tc pr bodies nodeOf val

/-- The write half of `RowCoverHyp`: each write of a step at a place its
activation was passed (`PassedIn`) lies under each cut of a written path of
chapter 9's body. -/
def ViewsCoverWrites : Prop :=
  ∀ (C P T K : Type) [Code C P] [DecidableEq T] [TypeSys T] [ContractReads K] (R : Realized C P T) (prog : Prog T K)
    (r : Realization T P) (vm : ViewMap),
    ViewsAgree R.tc R.pr R.prog prog r.states vm → RunsAgree vm R.nodeOf r R.val →
    RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val →
    ∀ m, NoneTaken m → RowKindCoveredAt true R.code R.env prog r m

/-- The read half: each read of a step at a place its activation was passed
lies under each cut of a path of chapter 9's body, or is of a descriptor word
that says which place a position of such a cut selects. -/
def ViewsCoverReads : Prop :=
  ∀ (C P T K : Type) [Code C P] [DecidableEq T] [TypeSys T] [ContractReads K] (R : Realized C P T) (prog : Prog T K)
    (r : Realization T P) (vm : ViewMap),
    ViewsAgree R.tc R.pr R.prog prog r.states vm → RunsAgree vm R.nodeOf r R.val →
    RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val →
    ∀ m, NoneTaken m → RowKindCoveredAt false R.code R.env prog r m

/-- Two paths chapter 9 holds disjoint select places that share no storage, at
each machine whose cells are lawful, whose state answers truly and whose
running frames hold well-formed references. -/
def ViewsOverlapSound : Prop :=
  ∀ (C P T : Type) [Code C P] [DecidableEq T] (c : C) (env : Env) (r : Realization T P) (m : Machine P),
    (∀ fn i, LawfulCells (r.states fn i).tc) → AnswersHoldAt c env r m → ReferencesHeldAt c env m →
    ResolvedOverlapSoundAt c env r m

end Kernel
