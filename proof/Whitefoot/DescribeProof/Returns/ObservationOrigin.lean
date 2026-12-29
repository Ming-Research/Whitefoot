import Whitefoot.DescribeProof.Returns.ObservationSteps
import Whitefoot.DescribeProof.ClauseReads.Begins
import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd

/-!
# Starting a descriptor comparison in the declaring activation

Retain the actual entry store and frame depth. The permissions of the
call that created this activation can cover more than its own row.
-/

namespace Kernel.ReferentVersions

open CallWrites

section
variable {C P T : Type} [Code C P] [DecidableEq T] {R : Realized C P T}
  {m n : Machine P} {w : Ongoing R}

def rowChoices (w : Ongoing R) (s : Store) : Ongoing R :=
  { w with chosen := fun q => q ∈ writeEntryPlaces s w.body w.call.act }

/-- At entry there are no younger frames and no pending host writes. -/
theorem at_row_choices {before : Store} {args : List (String × Held)} (begun : Begun w m before args) :
    (rowChoices w m.store).At m := by
  obtain ⟨st, f, run, here⟩ := begun.running
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  obtain ⟨above, g, shape, act, _, _, held⟩ := begun.under.parts run.2.2.1
  have order := StackOrder.activationOrder begun.reached (List.mem_of_find?_eq_some run.2.2.1)
  rw [stack] at shape order
  obtain ⟨_, _, _, only⟩ := front_order shape order
  obtain ⟨rfl, rfl⟩ := only (here.trans act.symm)
  obtain ⟨_, rfl⟩ := List.cons.inj shape
  refine ⟨begun.under.body, ⟨within_writes, begun.under.live.2⟩, begun.under.depth,
    st, [], f, run.2.2.1, stack, here, fun _ empty => by cases empty, held, ?_⟩
  intro k d ws p v mode
  rw [run.2.2.2.2.1] at mode
  cases mode

/-- The comparison needs the ready entry and its path to the call,
independently of the valuation selected by the symbolic trace. -/
structure ObservationOrigin (w : Ongoing R) (m n : Machine P) (base : Place) : Prop where
  during : w.At m
  chosen : ∀ q, w.chosen q → q ∈ writeEntryPlaces m.store w.body w.call.act
  running : ∃ st f, RunningFrame R.code R.env m w.call.strand st f ∧ f.act = w.call.act
  old : w.Old base.root
  path : DirectPath R.code R.env w.call.strand w.call.depth m n

theorem origin_of_begun {before : Store} {args : List (String × Held)} (begun : Begun w m before args)
    {x : String} {base : Place} {ks : List Place}
    (root : m.store.root? (.binding w.call.act (entryName x)) = some (.ref base ks))
    (path : DirectPath R.code R.env w.call.strand w.call.depth m n) :
    ObservationOrigin (rowChoices w m.store) m n base := by
  obtain ⟨st, f, run, here⟩ := begun.running
  have during := at_row_choices begun
  have old := during.passed_old begun.reached run here root (ts := [base]) rfl
  exact ⟨during, fun _ h => h, begun.running, old.1 base List.mem_cons_self, path⟩

end

open DescribeProof ClauseReads

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}

/-- An entry reference rules out a started strand. Both other origins
supply the same saved store that the reading assigns to this activation. -/
theorem origin_at_ready {n : Machine SourcePt} {prior : List (Machine SourcePt)}
    (runs : RunsAt w permits src env start received n)
    (ex : Execution (R.started src start received) env (n :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → Direct (R.started src start received) env k)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready n s f)
    {x : String} {base : Place} {ks : List Place}
    (root : (R.reading src n prior s f).entry.root? (.binding f.act (entryName x)) = some (.ref base ks)) :
    ∃ (W : Ongoing (w.realized src env start received)) m earlier,
      Begins (n :: prior) s f.act m earlier ∧ (R.reading src n prior s f).entry = m.store ∧
      W.call.strand = s ∧ W.call.act = f.act ∧ ObservationOrigin W m n base := by
  have all : ∀ k l, (k :: l) <:+ (n :: prior) → (w.realized src env start received).Reached k ∧
      (w.realized src env start received).AgreedRun k := fun k l sub => (runs.suffix ex sub).owned
  obtain ⟨live, st, found, _, _, _, rest, frames⟩ := id ready
  have origin := began (R := w.realized src env start received) prior n ex direct all live found (pre := []) frames
  cases origin with
  | started begins owned =>
    rw [entry_begins runs.toLandsAt ex ready begins] at root
    obtain ⟨_, eq⟩ := owned _ _ root
    cases eq
  | first begins strand act depth path =>
    subst s
    have saved := entry_begins runs.toLandsAt ex ready begins
    rw [saved, act] at root
    rw [depth] at path
    have initial := runs.source.earlier (.refl _) runs.reaches
    obtain ⟨b, body, _⟩ := initial.2.2.2.2.2
    have begun := start_begun initial body
    refine ⟨_, _, _, begins, saved, ?_, ?_, origin_of_begun begun root path⟩
    · rfl
    · exact act.symm
  | called begins from_ pending mode stack row act depth path =>
    have saved := entry_begins runs.toLandsAt ex ready begins
    rw [saved, act] at root
    rw [depth] at path
    obtain ⟨fn, j, b, node, e, fa, ws, cb, boundary, point, caller, atNode, last, called, _, body, _⟩ :=
      call_sides runs.static from_.1 from_.2.2.2.2.2.1 (SharesKept.running_of from_ pending mode stack) stack row
    obtain ⟨pos, begun, _⟩ :=
      call_checked from_ (runs.source.earlier from_.next_reached.2.2.1 (CallScope.reaches_of_above path.above))
        pending mode stack row point caller atNode last called body
    refine ⟨_, _, _, begins, saved, ?_, ?_, origin_of_begun begun root path⟩
    · rfl
    · exact act.symm

end Kernel.ReferentVersions
