import Whitefoot.ConcurrencyProof.HeldLive
import Whitefoot.OwnProofs.CountSteps
import Whitefoot.OwnProofs.WaitingAbove

/-!
# What holds on reaching a machine

`Arrival` is what the entry and the steps already taken give of a machine
before its own row is read: the objects its atomic statements hold live, its
frames agree with the analysis and its handles are counted, or the host ended
the execution. A step gives it in that order. The count at the source keeps
the objects alive, the agreement of the frames may read that they live, and
the count at the destination rests on the source alone (`Arrival.step`).

What reads the machine's own row comes after. `Arrival.facts` completes
`MachineFacts` from the types the row hands its handles on at, which functions
wait and the fit of the objects' states there, with the count of each path to
the machine (`CountSteps.trailed`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L4's relation and part L1's machine.
-/

namespace Kernel

open CountSteps HandleTypes

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}

/-- What is known on reaching `m`, before a row there is read. -/
structure Realized.Arrival (R : Realized C P Ty) (m : Machine P) : Prop where
  inv : OtherStep.Inv m
  live : m.statementsLive
  agreed : R.AgreedRun m
  balance : Balance R m none

namespace Realized.Arrival

/-- The handles are counted at every arrival, one the host ended included. -/
theorem counted (h : R.Arrival m) : HandlesCountedIn m :=
  h.balance.elim StrandCount.Count.counted fun done => done.2.1

/-- The start, from the data of the entry and static checks. -/
theorem initial (agreed : R.AgreedRun (Machine.start R.code))
    (entry : EntryRealized (P := P) R.code R.tc R.prog R.nodeOf)
    (point : R.nodeOf (Code.entry R.code) = some (0, 0)) (formed : namesFormed R.prog = true)
    (body : ∃ b, R.prog[0]? = some b) (law : LawfulCells R.tc) : R.Arrival (Machine.start R.code) :=
  ⟨OtherStep.Inv.start R.code, HeldLive.All.initial R.code, agreed,
    .inl (CountSteps.initial entry point formed body law fun _ eq => nomatch eq)⟩

/-- One step, from strict predecessors alone. The agreement of the frames is
the step's own obligation and may read that the objects live. -/
theorem step {src : StepSource} (h : R.Arrival m) (past : EvidenceBefore R m')
    (taken : stepAt R.code R.env m src = some m') (agree : m'.statementsLive → R.AgreedRun m') : R.Arrival m' :=
  have live : m'.statementsLive := HeldLive.All.step h.live h.inv h.counted taken
  ⟨(OtherStep.Inv.step h.inv taken).next, live, agree live,
    past.advance taken (OpenStates.reaches_of_agreed h.agreed) h.balance (fun _ _ _ eq => nomatch eq)
      fun _ _ _ eq => nomatch eq⟩

end Realized.Arrival

/-- At a machine whose strict predecessors have their evidence, a begin names
an object some creation made, at each type a creation on a path to the machine
made it with. Of the machine's own row it reads the handle types alone. -/
theorem begins_typed (entry : EntryRealized (P := P) R.code R.tc R.prog R.nodeOf)
    (point : R.nodeOf (Code.entry R.code) = some (0, 0)) (formed : namesFormed R.prog = true)
    (body : ∃ b, R.prog[0]? = some b) (law : LawfulCells R.tc) (plain : literalsWithoutHandles R.prog = true)
    (past : EvidenceBefore R m)
    (types : ∀ u v src, Reaches R.code R.env (Machine.start R.code) u → stepAt R.code R.env u src = some v →
      Reaches R.code R.env v m → RowsKeepHandleTypesAt R u)
    (rows : RowsKeepHandleTypesAt R m) (bare : R.ReachedWith (fun _ => True) m) (live : m.ended = none)
    (st : Strand P) (mem : st ∈ m.strands) (f : Frame P) (after : Store) (o : ObjId)
    (cap : beginCapture R.code m st = some (f, after, o)) :
    m.walks.any (·.1 == o) = true ∧ ∀ t, CreatedAs R.code R.env R.prog R.nodeOf m o t →
      beginAtType R.tc R.prog R.nodeOf st.frames f after o t = true := by
  have once : ∀ {H : List (ObjId × Ty)}, Trail R m H → ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t' :=
    fun trail => trail.once entry past.creations
  have typed : ∀ {H : List (ObjId × Ty)}, Trail R m H →
      ∃ u, (o, u) ∈ H ∧ beginAtType R.tc R.prog R.nodeOf st.frames f after o u = true := fun trail =>
    have count := trailed entry point formed body law plain trail past types live
    begin_typed rows bare count.registry (once trail) (count.typed _ rfl) mem live cap
  refine ⟨?_, fun t created => ?_⟩
  · obtain ⟨H, trail⟩ := Trail.of_reaches bare.2.2.1
    obtain ⟨u, listed, _⟩ := typed trail
    obtain ⟨w, walk⟩ := (trail.walked entry past.creations).1 o u listed
    exact List.any_eq_true.mpr ⟨_, walk, beq_self_eq_true o⟩
  · obtain ⟨H, trail, listed⟩ := Trail.of_created bare.2.2.1 created
    obtain ⟨u, listed', fits⟩ := typed trail
    rw [once trail o t u listed listed']
    exact fits

/-- The facts of the machine, once its own row is there to read. -/
theorem Realized.Arrival.facts (h : R.Arrival m) (bare : R.ReachedWith (fun _ => True) m)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (states : StatesFit R.code R.env R.tc R.pr R.prog R.nodeOf m)
    (types : ∀ u v src, Reaches R.code R.env (Machine.start R.code) u → stepAt R.code R.env u src = some v →
      Reaches R.code R.env v m → RowsKeepHandleTypesAt R u)
    (rows : RowsKeepHandleTypesAt R m) (past : EvidenceBefore R m)
    (entry : EntryRealized (P := P) R.code R.tc R.prog R.nodeOf)
    (point : R.nodeOf (Code.entry R.code) = some (0, 0)) (formed : namesFormed R.prog = true)
    (body : ∃ b, R.prog[0]? = some b) (law : LawfulCells R.tc) (plain : literalsWithoutHandles R.prog = true) :
    R.facts m :=
  ⟨h.live, outsideState_of_unheld (beginsUnheld_of_waits waiting bare) bare, states,
    begins_typed entry point formed body law plain past types rows bare⟩

/-- With the facts of every strict predecessor, those of the machine itself
complete the facts of every machine passed, by whatever path. -/
theorem passedFacts (now : R.facts m)
    (past : ∀ u v src, Reaches R.code R.env (Machine.start R.code) u → stepAt R.code R.env u src = some v →
      Reaches R.code R.env v m → R.facts u) : PassedFacts R.code R.env R.tc R.pr R.prog R.nodeOf m := by
  intro u reach path
  cases path with
  | refl => exact now
  | step u v _ src first rest => exact past u v src reach first rest

end Kernel
