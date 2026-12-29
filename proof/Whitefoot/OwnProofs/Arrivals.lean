import Whitefoot.ConcurrencyProof.HeldLive
import Whitefoot.OwnProofs.CountSteps
import Whitefoot.OwnProofs.ReturnStep
import Whitefoot.OwnProofs.SharesReached
import Whitefoot.OwnProofs.WaitingAbove
import Whitefoot.OwnProofs.WordsThere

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
the machine (`CountSteps.trailed`). One of these facts reads no row of the
machine: the word of a cell is there for as long as a handle of it is
(`words_on_arrival`).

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

section
variable (plain : literalsWithoutHandles R.prog = true) (past : EvidenceBefore R m)
  (types : R.Before (RowsKeepHandleTypesAt R) m)
include plain past types

/-- At a machine whose strict predecessors have their evidence, a begin names
objects some creation made, each at each type a creation on a path to the
machine made it with. Of the machine's own row it reads the handle types
alone. -/
theorem begins_typed (rows : RowsKeepHandleTypesAt R m) (bare : R.ReachedWith (fun _ => True) m) (live : m.ended = none)
    (st : Strand P) (mem : st ∈ m.strands) (f : Frame P) (after : Store) (os : List ObjId)
    (cap : beginCapture R.code m st = some (f, after, os)) (o : ObjId) (ho : o ∈ os) :
    m.walks.any (·.1 == o) = true ∧ ∀ t, CreatedAs R.code R.env R.prog R.nodeOf m o t →
      beginAtType R.tc R.prog R.nodeOf st.frames f after o t = true := by
  have typed : ∀ {H : List (ObjId × ObjKind × Ty)}, Trail R m H →
      ∃ u, (o, .shared, u) ∈ H ∧ beginAtType R.tc R.prog R.nodeOf st.frames f after o u = true := fun trail =>
    have count := trailed plain trail (Realized.ReachedOver.arrived bare) past types live
    begin_typed rows bare count.registry (fun _ _ _ a b => trail.once bare.1 _ _ _ a b) (count.typed _ rfl) mem live cap ho
  refine ⟨?_, fun t created => ?_⟩
  · obtain ⟨H, trail⟩ := Trail.of_reaches bare.2.2.1
    obtain ⟨u, listed, _⟩ := typed trail
    obtain ⟨w, walk⟩ := (trail.walked bare.1).1 o _ listed
    exact List.any_eq_true.mpr ⟨_, walk, beq_self_eq_true o⟩
  · obtain ⟨H, k, trail, listed⟩ := Trail.of_created bare.2.2.1 created
    obtain ⟨u, listed', fits⟩ := typed trail
    rw [(Prod.mk.inj (trail.once bare.1 o _ _ listed listed')).2]
    exact fits

/-- At such a machine the statement bindings of a running frame that name one
object are declared alike. Of its own row this too reads the handle types. -/
theorem bindings_alike (rows : RowsKeepHandleTypesAt R m) (bare : R.ReachedWith (fun _ => True) m) (s : StrandId)
    (st : Strand P) (f : Frame P) (fn j : Nat) (running : RunningFrame R.code R.env m s st f)
    (point : R.nodeOf f.point = some (fn, j)) :
    rowNamesAlike (nodeAt? R.tc R.prog R.pr fn j) m.store f.act
      (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true := by
  obtain ⟨H, trail⟩ := Trail.of_reaches bare.2.2.1
  have count := trailed plain trail (Realized.ReachedOver.arrived bare) past types running.2.1
  exact names_alike rows bare count.registry (fun _ _ _ a b => trail.once bare.1 _ _ _ a b) (count.typed _ rfl)
    running point

/-- The word of each cell a stored handle names is there on arrival, whatever
the machine's own row is. -/
theorem words_on_arrival (arrived : R.Arrived m) : WordsThere R.tc R.prog R.nodeOf m := by
  intro live
  obtain ⟨H, trail⟩ := Trail.of_reaches arrived.2.2.1
  exact words_there arrived trail (trailed plain trail arrived past types live) live

/-- At a machine each before which is reached, the objects the stored handles
name live and count a handle. -/
theorem handles_on_arrival (arrived : R.Arrived m) (live : m.ended = none) : m.handlesLive := by
  intro h mem o named
  obtain ⟨H, trail⟩ := Trail.of_reaches arrived.2.2.1
  have count := trailed plain trail arrived past types live
  have stored : 0 < (storeHandles m.store).count o :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨h, mem, named⟩)
  have balance := count.balance o
  obtain ⟨ob, found, some_⟩ := HandleCount.counted_object (m := m) (o := o) (by omega)
  refine ⟨ob, found, ?_, some_⟩
  have bound := ((Reachability.reached arrived.2.2.1).balance o).2
  cases alive : ob.live with
  | true => rfl
  | false =>
    rw [found] at bound
    simp only [Reachability.positive, Reachability.live, alive, some_, ↓reduceIte, Bool.false_eq_true] at bound
    omega

omit plain past types [DecidableEq Ty] in
/-- A row that keeps the handles makes none. -/
theorem row_handles (keeps : RowsKeepHandlesAt R m)
    (bare : R.ReachedWith (fun _ => True) m) (s : StrandId) (st : Strand P) (f : Frame P)
    (running : RunningFrame R.code R.env m s st f) : rowHandlesHeld R.code m st f = true := by
  unfold rowHandlesHeld
  split
  · rename_i store evs ctl res
    obtain ⟨fn, j, point, _⟩ := realizes_at bare.1 running
    have kept := (keeps s st f fn j store evs ctl running point res).1
    refine List.all_eq_true.mpr fun h mem => List.all_eq_true.mpr fun o named => ?_
    have old : o ∈ storeHandles m.store :=
      kept.mem_iff.mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨h, mem, named⟩))
    obtain ⟨h', mem', named'⟩ := List.mem_flatMap.mp old
    exact List.any_eq_true.mpr ⟨h', mem', List.contains_iff_mem.mpr named'⟩
  · rfl

/-- The facts of the machine, once its own row is there to read. -/
theorem Realized.Arrival.facts (h : R.Arrival m) (rows : RowsKeepHandleTypesAt R m)
    (bare : R.ReachedWith (fun _ => True) m) (waiting : ∃ waits, WaitsFormed waits R.prog)
    (keeps : RowsKeepHandlesAt R m) (frozen : FrozenContentsFit R.code R.env R.tc R.prog R.nodeOf m)
    (states : StatesFit R.code R.env R.tc R.pr R.prog R.nodeOf m) : R.facts m :=
  ⟨h.live, outsideState_of_unheld (beginsUnheld_of_waits waiting bare) bare,
    ⟨states, begins_typed plain past types rows bare⟩,
    frozen, handles_on_arrival plain past types (Realized.ReachedOver.arrived bare), row_handles keeps bare,
    words_on_arrival plain past types (Realized.ReachedOver.arrived bare), bindings_alike plain past types rows bare⟩

/-- With the facts of its strict predecessors these are the facts of every
machine on every path to it. -/
theorem Realized.Arrival.passedFacts (h : R.Arrival m) (rows : RowsKeepHandleTypesAt R m)
    (bare : R.ReachedWith (fun _ => True) m) (waiting : ∃ waits, WaitsFormed waits R.prog)
    (keeps : RowsKeepHandlesAt R m) (frozen : FrozenContentsFit R.code R.env R.tc R.prog R.nodeOf m)
    (states : StatesFit R.code R.env R.tc R.pr R.prog R.nodeOf m) (before : R.Before R.facts m) :
    PassedFacts R.code R.env R.tc R.pr R.prog R.nodeOf m :=
  before.inclusive (h.facts plain past types rows bare waiting keeps frozen states)

end

end Kernel
