module

public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.OwnProofs.CountSteps
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.OwnProofs.SharesReached
public import Whitefoot.OwnProofs.WaitingAbove
public import Whitefoot.OwnProofs.WordsThere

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

@[expose] public section


namespace Kernel

open CountSteps HandleTypes

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P}

/-- What is known on reaching `m`, before a row there is read. -/
structure SeqRun.Arrival (R : SeqRun C P Ty) (m : Machine P) : Prop where
  live : m.statementsLive
  agreed : R.AgreedRun m
  balance : Balance R m none

namespace SeqRun.Arrival

omit [Code C P] [DecidableEq Ty] in
/-- A shift leaves the objects of atomic statements alive: it changes no
object and no strand's hold on one. -/
theorem unmoved {s : StrandId} (old : m.statementsLive) (sh : R.Shift m s m') : m'.statementsLive := by
  refine HeldLive.All.unmoved old sh.same.1 fun t ht => ?_
  rcases sh.mem ht with rfl | ⟨mem, _⟩
  · exact ⟨sh.st, List.mem_of_find?_eq_some sh.found, fun _ held => held⟩
  · exact ⟨t, mem, fun _ held => held⟩

/-- The handles are counted at every arrival, one the host ended included. -/
theorem counted (h : R.Arrival m) : HandlesCountedIn m :=
  h.balance.elim StrandCount.Count.counted fun done => done.2.1

/-- The start, from the checks of the entry. -/
theorem initial (checks : R.EntryChecks) (law : LawfulCells R.tc) (here : R.At (Machine.start R.code)) :
    R.Arrival (Machine.start R.code) :=
  ⟨HeldLive.All.initial R.code, checks.initial here,
    .inl (CountSteps.initial checks law here.root fun _ eq => nomatch eq)⟩

/-- One step, from strict predecessors and the edge crossed. Of the machine it
leads to it takes that it is arrived at and that a frame put at the entry of a
function has a node there, and nothing of a row, an answer or a shared object. -/
theorem step {src : StepSource} (h : R.Arrival m) (past : EvidenceBefore R m') (arrived : R.Arrived m')
    (captures : R.Carries m src m') (entries : R.EntryNodes m')
    (taken : R.Goes m src m') : R.Arrival m' :=
  have reach := OpenStates.reaches_of_agreed h.agreed
  have live : m'.statementsLive := by
    cases reach.steps taken with
    | honest step => exact HeldLive.All.step h.live reach.owes h.counted step
    | shift sh => exact unmoved h.live sh
  ⟨live, agreedRun_step returnAgrees R m m' src (past.here reach taken).reached ⟨captures, arrived, entries, live⟩ h.agreed taken,
    past.advance taken reach h.balance (fun _ _ _ eq => nomatch eq) (fun _ _ _ eq => nomatch eq)
      fun _ _ _ _ eq => nomatch eq⟩

end SeqRun.Arrival

section
variable (plain : literalsWithoutHandles R.prog = true) (past : EvidenceBefore R m)
  (types : R.Before R.RowsKeepHandleTypesAt m)
include plain past types

/-- At a machine whose strict predecessors have their evidence, a begin names
objects some creation made, each at each type a creation on a path to the
machine made it with. Of the machine's own row it reads the handle types
alone. -/
theorem begins_typed (rows : R.RowsKeepHandleTypesAt m) (bare : R.ReachedWith (fun _ => True) m) (live : m.ended = none)
    (calm : R.Calm m)
    (st : Strand P) (mem : st ∈ m.strands) (f : Frame P) (after : Store) (os : List ObjId)
    (cap : beginCapture R.code m st = some (f, after, os)) (o : ObjId) (ho : o ∈ os) :
    m.walks.any (·.1 == o) = true ∧ ∀ t, R.CreatedAs m o t →
      beginAtType R.tc R.prog R.nodeOf st.frames f after o t = true := by
  have typed : ∀ {H : List (ObjId × ObjKind × Ty)}, Trail R m H →
      ∃ u, (o, .shared, u) ∈ H ∧ beginAtType R.tc R.prog R.nodeOf st.frames f after o u = true := fun trail =>
    have count := trailed plain trail (SeqRun.ReachedOver.arrived bare) past types live
    begin_typed rows bare count.registry (fun _ _ _ a b => trail.once bare.1 _ _ _ a b) (count.typed _ rfl) mem live
      calm cap ho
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
theorem bindings_alike (rows : R.RowsKeepHandleTypesAt m) (bare : R.ReachedWith (fun _ => True) m) (s : StrandId)
    (st : Strand P) (f : Frame P) (fn j : Nat) (running : R.Running m s st f)
    (point : R.nodeOf f.point = some (fn, j)) :
    rowNamesAlike (nodeAt? R.tc R.prog R.pr fn j) m.store f.act
      (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true := by
  obtain ⟨H, trail⟩ := Trail.of_reaches bare.2.2.1
  have count := trailed plain trail (SeqRun.ReachedOver.arrived bare) past types running.2.1
  exact names_alike rows bare count.registry (fun _ _ _ a b => trail.once bare.1 _ _ _ a b) (count.typed _ rfl)
    running point

/-- The word of each cell a stored handle names is there on arrival, whatever
the machine's own row is. -/
theorem words_on_arrival (arrived : R.Arrived m) : WordsThereOn R.tc R.prog R.nodeOf (·.frames) m := by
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
  have bound := (arrived.2.2.1.safe.balance o).2
  cases alive : ob.live with
  | true => rfl
  | false =>
    rw [found] at bound
    simp only [Reachability.positive, Reachability.live, alive, some_, ↓reduceIte, Bool.false_eq_true] at bound
    omega

omit plain past types in
/-- A row that keeps the handles makes none. -/
theorem row_handles (keeps : R.RowsKeepHandlesAt m)
    (bare : R.ReachedWith (fun _ => True) m) (s : StrandId) (st : Strand P) (f : Frame P)
    (running : R.Running m s st f) : rowHandlesHeld R.code m st f = true := by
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
theorem SeqRun.Arrival.facts (h : R.Arrival m) (rows : R.RowsKeepHandleTypesAt m)
    (bare : R.ReachedWith (fun _ => True) m) (waiting : ∃ waits, WaitsFormed waits R.prog)
    (keeps : R.RowsKeepHandlesAt m) (frozen : R.FrozenFitAt m)
    (states : R.StatesFitAt m) : R.facts m :=
  ⟨h.live, outsideState_of_unheld (beginsUnheld_of_waits waiting bare) bare,
    ⟨states, begins_typed plain past types rows bare⟩,
    frozen, handles_on_arrival plain past types (SeqRun.ReachedOver.arrived bare), row_handles keeps bare,
    fun _ => words_on_arrival plain past types (SeqRun.ReachedOver.arrived bare), bindings_alike plain past types rows bare⟩

/-- With the facts of its strict predecessors these are the facts of every
machine on every path to it. -/
theorem SeqRun.Arrival.passedFacts (h : R.Arrival m) (rows : R.RowsKeepHandleTypesAt m)
    (bare : R.ReachedWith (fun _ => True) m) (waiting : ∃ waits, WaitsFormed waits R.prog)
    (keeps : R.RowsKeepHandlesAt m) (frozen : R.FrozenFitAt m)
    (states : R.StatesFitAt m) (before : R.Before R.facts m) :
    R.passedFacts m :=
  before.inclusive (h.facts plain past types rows bare waiting keeps frozen states)

end

end Kernel
