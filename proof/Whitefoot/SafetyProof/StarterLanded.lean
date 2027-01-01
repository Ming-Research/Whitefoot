module

public import Whitefoot.DescribeProof.Executed
public import Whitefoot.OwnProofs.Arrivals
public import Whitefoot.OwnProofs.MemberReading
public import Whitefoot.OwnProofs.ReadsTyped
public import Whitefoot.OwnProofs.ReferenceTracking
public import Whitefoot.SafetyProof.StarterFacts

/-! # A first launch meets what a launch takes of its starter

Chapter 7's results hold up to the first machine where a site is launched
(`LandsAt`), whether or not the members then overlap. For a launch with none
before it they give the facts of `StarterFacts.lean`, so those facts can be
met. A launch after another needs them from elsewhere: after one whose members
ran in order (#2253), or one whose members overlapped (#2118). -/

@[expose] public section

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {ms : Nat → Machine SourcePt} {j : Nat}

/-- A machine before the launch was stepped from on the way there. -/
theorem steppedBefore (run : RunTo (R.started src start received) env ms j) {n : Nat} (lt : n < j) :
    StrictlyBefore (R.started src start received) env (ms j) (ms n) := by
  obtain ⟨by_, step⟩ := run.2 n lt
  exact ⟨run.started (Nat.le_of_lt lt), ms (n+1), by_, step, run.reaches lt (Nat.le_refl j)⟩

/-- Every row before a first launch is typed. -/
theorem rowsOfLanded (landed : LandsAt w permits src env start received (ms j))
    (run : RunTo (R.started src start received) env ms j) (attempts : AttemptsMatch w src env start received)
    (keys : KeysFollowTheirNode (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src)
      w.nodeOf w.types w.ownVal w.keyOrigins) (st : Strand SourcePt) :
    StarterRows w src (R.started src start received) env ms j st := by
  intro n lt parent frame fs look frames idle mode step
  have here := landed.before (steppedBefore run lt)
  have reach := (steppedBefore run lt).1
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨x, look', active⟩, _⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (look.symm.trans look')
  have running : (w.realized src env start received).run.Running (ms n) st.id parent frame :=
    Realized.run_running.mpr ⟨reach, live, look, idle, mode, fs, frames⟩
  obtain ⟨fn, i, cx, input, node, there, found, answers⟩ :=
    rowTypedAt (runs := w.types.runs) partBoundariesHold here.source attempts.attempts here.ownership.named running
      fun fn i b point body => (referencesKindedAt attempts.attempts here.ownership.named here.rows.references
        here.source (fun u at_ => here.counted u (Realized.run_passedBy.mp at_)) live look frames point body
        fun _ => running).2 mode
  have aligned := ((keys (ms n) st.id parent frame fs fn i cx input node reach live look active idle frames there
    found).1 mode).1
  exact ⟨fn, i, cx, input, node, _, _, there, found, aligned.expansion, answers⟩

/-- The object of a statement the starter may write is the first it holds. -/
theorem writableOfLanded (landed : LandsAt w permits src env start received (ms j))
    (attempts : AttemptsMatch w src env start received) (live : (ms j).ended = none) {st : Strand SourcePt}
    (look : (ms j).strand? st.id = some st) :
    ∀ f ∈ readFrames w.nodeOf st.frames, ∀ o,
      WritableStates.WritableAt (w.realized src env start received).run (ms j).trace f o →
      st.reach.readOnly = false ∧ ∃ rest, st.reach.holding = o :: rest := by
  have mem : st ∈ (ms j).strands := List.mem_of_find?_eq_some look
  have plain := plainPoints (c := R.started src start received) (sourceJudged landed.accepts) landed.contexts.sites
    (sitesFollow_of_formed landed.contexts.sites) landed.rows.texts landed.rows.once landed.reaches landed.launchFree st mem
  rw [readFrames_plain _ plain]
  intro f member o open_
  have head := open_.first landed.landed.arrived live look member
  have free : st.readOnly = false := by
    cases ro : st.readOnly with
    | false => rfl
    | true =>
      obtain ⟨fn, i, b, x, point, body, label, writes, _⟩ := open_
      have atomic := StateLanding.atomic_of_binder (BinderSet.label_binder i (Pr.label_lt label) x label)
      have no := OpenStates.openReadOnly attempts.headers landed.run mem ro (g := f) member
        ⟨fn, i, point, body, atomic, label⟩
      rw [writes] at no
      cases no
  cases holds : st.holding with
  | nil => rw [holds] at head; cases head
  | cons first rest =>
    rw [holds] at head
    cases head
    simp [Strand.reach, holds, free]

/-- The word of each cell a stored handle names is there. It is read from the
rows before the launch: their evidence, and the types they keep handles at. -/
theorem wordsOfLanded (landed : LandsAt w permits src env start received (ms j))
    (plain : literalsWithoutHandles (R.bodies src) = true)
    (past : CountSteps.EvidenceBefore (w.realized src env start received).run (ms j))
    (types : (w.realized src env start received).run.Before
      (w.realized src env start received).run.RowsKeepHandleTypesAt (ms j))
    (live : (ms j).ended = none) {st : Strand SourcePt} (look : (ms j).strand? st.id = some st) :
    StarterWords w src (ms j) st := by
  have mem : st ∈ (ms j).strands := List.mem_of_find?_eq_some look
  have own := plainPoints (c := R.started src start received) (sourceJudged landed.accepts) landed.contexts.sites
    (sitesFollow_of_formed landed.contexts.sites) landed.rows.texts landed.rows.once landed.reaches landed.launchFree st mem
  have there := words_on_arrival (R := (w.realized src env start received).run) plain past types landed.landed.arrived
    live st mem
  unfold StarterWords
  rw [readFrames_plain _ own]
  exact there

#print axioms rowsOfLanded
#print axioms writableOfLanded
#print axioms wordsOfLanded

end Kernel.MemberEntry
