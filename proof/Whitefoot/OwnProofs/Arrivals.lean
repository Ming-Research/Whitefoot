import Whitefoot.ConcurrencyProof.HeldLive
import Whitefoot.OwnProofs.CountSteps
import Whitefoot.OwnProofs.ReturnStep
import Whitefoot.OwnProofs.SharesReached
import Whitefoot.OwnProofs.WaitingAbove

/-!
# What holds on reaching a machine

`Arrival` is what the entry and the steps already taken give of a machine
before its own row is read: the objects its atomic statements hold live, its
frames agree with the analysis and its handles are counted, or the host ended
the execution. A step gives it in that order. The count at the source keeps
the objects alive, the edge with their life gives the agreement of the frames
(`agreedRun_step`), and the count at the destination rests on the source alone
(`Arrival.step`).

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

/-- The start, from the checks of the entry. -/
theorem initial (checks : R.EntryChecks) (law : LawfulCells R.tc) : R.Arrival (Machine.start R.code) :=
  ⟨OtherStep.Inv.start R.code, HeldLive.All.initial R.code, checks.initial,
    .inl (CountSteps.initial checks law fun _ eq => nomatch eq)⟩

/-- One step, from strict predecessors and the edge crossed. Of the machine it
leads to it takes that it is arrived at and that a frame put at the entry of a
function has a node there, and nothing of a row, an answer or a shared object. -/
theorem step {src : StepSource} (h : R.Arrival m) (past : EvidenceBefore R m') (arrived : R.Arrived m')
    (captures : R.Carries m src m') (entries : R.EntryNodes m')
    (taken : stepAt R.code R.env m src = some m') : R.Arrival m' :=
  have reach := OpenStates.reaches_of_agreed h.agreed
  have live : m'.statementsLive := HeldLive.All.step h.live h.inv h.counted taken
  ⟨(OtherStep.Inv.step h.inv taken).next, live,
    agreedRun_step returnAgrees R m m' src (past.here reach taken).reached ⟨captures, arrived, entries, live⟩ h.agreed taken,
    past.advance taken reach h.balance (fun _ _ _ eq => nomatch eq) fun _ _ _ eq => nomatch eq⟩

end Realized.Arrival

/-- At a machine whose strict predecessors have their evidence, a begin names
an object some creation made, at each type a creation on a path to the machine
made it with. Of the machine's own row it reads the handle types alone. -/
theorem begins_typed (plain : literalsWithoutHandles R.prog = true) (past : EvidenceBefore R m)
    (types : R.Before (RowsKeepHandleTypesAt R) m)
    (rows : RowsKeepHandleTypesAt R m) (bare : R.ReachedWith (fun _ => True) m) (live : m.ended = none)
    (st : Strand P) (mem : st ∈ m.strands) (f : Frame P) (after : Store) (o : ObjId)
    (cap : beginCapture R.code m st = some (f, after, o)) :
    m.walks.any (·.1 == o) = true ∧ ∀ t, CreatedAs R.code R.env R.prog R.nodeOf m o t →
      beginAtType R.tc R.prog R.nodeOf st.frames f after o t = true := by
  have once : ∀ {H : List (ObjId × Ty)}, Trail R m H → ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t' :=
    fun trail _ _ _ a b => trail.once bare.1 _ _ _ a b
  have typed : ∀ {H : List (ObjId × Ty)}, Trail R m H →
      ∃ u, (o, u) ∈ H ∧ beginAtType R.tc R.prog R.nodeOf st.frames f after o u = true := fun trail =>
    have count := trailed plain trail (Realized.ReachedOver.arrived bare) past types live
    begin_typed rows bare count.registry (once trail) (count.typed _ rfl) mem live cap
  refine ⟨?_, fun t created => ?_⟩
  · obtain ⟨H, trail⟩ := Trail.of_reaches bare.2.2.1
    obtain ⟨u, listed, _⟩ := typed trail
    obtain ⟨w, walk⟩ := (trail.walked bare.1).1 o u listed
    exact List.any_eq_true.mpr ⟨_, walk, beq_self_eq_true o⟩
  · obtain ⟨H, trail, listed⟩ := Trail.of_created bare.2.2.1 created
    obtain ⟨u, listed', fits⟩ := typed trail
    rw [once trail o t u listed listed']
    exact fits

/-- The facts of the machine, once its own row is there to read. -/
theorem Realized.Arrival.facts (h : R.Arrival m) (bare : R.ReachedWith (fun _ => True) m)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (states : StatesFit R.code R.env R.tc R.pr R.prog R.nodeOf m)
    (plain : literalsWithoutHandles R.prog = true) (past : EvidenceBefore R m)
    (types : R.Before (RowsKeepHandleTypesAt R) m) (rows : RowsKeepHandleTypesAt R m) : R.facts m :=
  ⟨h.live, outsideState_of_unheld (beginsUnheld_of_waits waiting bare) bare, states,
    begins_typed plain past types rows bare⟩

end Kernel
