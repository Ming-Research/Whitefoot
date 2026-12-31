module

public import Whitefoot.OwnProofs.FrameSteps

/-!
# The roots tracked at every frame

While a join or an atomic header waits, the row has already run. Track
its output at the point where the strand will resume. Such a strand has
no queued work. A strand with a pending release is at its actual point.
Every root a valid reference selects is tracked, whatever its kind. The
local roots, which the exit proofs read, follow. The fact is an instance of
the induction over a run in `FrameSteps.lean`; it reads no holding, no trace
and no caller.
-/

@[expose] public section


namespace Kernel.ExitHistory

open Strands

variable {C P Ty : Type} [DecidableEq Ty] {R : SeqRun C P Ty}
  {s : StrandId} {fs : List (Frame P)} {f : Frame P} {xs : List (Strand P)}
  {m n : Machine P} {st : Strand P} {e : List Effect} {u v : Store}

/-- Every frame of a strand belongs to it and is tracked at its point. -/
def Frames (R : SeqRun C P Ty) (u : Store) (s : StrandId) (fs : List (Frame P)) :=
  ∀ g ∈ fs, R.order.home g.act.1 = s ∧ R.order.home g.origin = s ∧ RootAligned R u g

/-- A strand whose row has run is tracked at the point where it goes on:
its frames while it runs or waits on the host, and the resumed frames while it waits at a join or
an atomic statement, without queued work. -/
def Ready (R : SeqRun C P Ty) (u : Store) (st : Strand P) : Prop :=
  match st.mode with
  | .run => Frames R u st.id st.frames
  | .joining _ _ p | .atomic _ _ _ p =>
    st.pending = [] ∧ Frames R u st.id (FrameSteps.resume p st.frames)
  | .host .. => st.pending = [] ∧ Frames R u st.id st.frames

/-- What a row leaves, read as the induction over a run reads it. -/
private theorem lands {t : History} {h : List ObjId} {callers : List (Frame P)} {ctl : Control P}
    (land : Landing R u f ctl) :
    FrameSteps.Lands (fun u _ _ g _ => RootAligned R u g) (fun _ _ _ _ _ => True) u t h f callers ctl := by
  cases ctl <;> simp only [Landing, FrameSteps.Lands] at land ⊢
  all_goals first | exact land | exact land.1 | exact ⟨land, trivial⟩ | trivial

variable [Code C P]

/-- Root tracking as a fact of the induction over a run. -/
def rootTracking {K : Machine P → Prop} (R : SeqRun C P Ty) : FrameSteps.Tracking R K where
  At u _ _ g _ := RootAligned R u g
  Wait _ _ _ _ _ := True
  Closed _ := True
  keep hk k := fun fn j b a pt hb ha => (k fn j b a pt hb ha).keep (hk _ List.mem_cons_self).1
  keepWait _ _ := trivial
  children _ k := k
  childrenWait _ _ := trivial
  move _ _ at_ here k := fun fn' j' b' a' pt hb ha => k fn' j' b' a' (at_.trans (here.symm.trans pt)) hb ha
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial reach := by
    have point : R.nodeOf (Code.entry R.code) = some (0, 0) := reach.1.2.2.2.2.2.2.2.2.2.1
    have entry : Entry R (Code.entry R.code) (Code.entryStart (P := P) R.code).args :=
      ⟨0, point, StartState.names reach.1 reach.2.2.2.2.2⟩
    rw [StartState.store_eq R.code]
    refine Entry.aligned (f := { point := Code.entry R.code, act := (Code.entryStart (P := P) R.code).act, origin := [] })
      entry reach ?_
    rintro ⟨x, v⟩ arg ts ht
    have away : ∀ q : Place, q ∈ ts ∨ q ∈ v.support.places →
        outsideAct (Code.entryStart (P := P) R.code).act q = true := by
      intro q hq
      have apart := StartState.outside R.code arg (q := q)
        (by show q ∈ v.targets.getD [] ∨ _; rw [show v.targets = some ts from ht]; exact hq)
      cases root : q.root with
      | binding a y =>
        have ne : a ≠ (Code.entryStart (P := P) R.code).act := fun eq => apart y (by rw [root, eq])
        simp [outsideAct, root, ne]
      | _ => simp [outsideAct, root]
    exact ⟨List.all_eq_true.mpr fun q hq => away q (.inl hq), List.all_eq_true.mpr fun q hq => away q (.inr hq)⟩
  landing reach run _ res _ input := by exact lands (row_landing reach run res input).1
  call reach run _ res input _ hN _ _ := by
    rw [hN]
    obtain ⟨land, passed⟩ := row_landing reach run res input
    exact Entry.aligned land.2 reach passed
  start reach run _ res input _ hN _ := by
    rw [hN]
    obtain ⟨land, passed⟩ := row_landing reach run res input
    exact Entry.aligned land.2 reach (fun z hz ts ht => by rw [passed z hz] at ht; cases ht)
  tail reach run _ res input _ hN _ _ := by
    rw [hN]
    obtain ⟨land, passed⟩ := row_landing reach run res input
    exact Entry.aligned land reach passed

private theorem frames_of {K : Machine P → Prop} {fs : List (Frame P)} {s : StrandId} {t : History} {h : List ObjId}
    (k : FrameSteps.Stack (rootTracking (K := K) R) u t h s fs) : Frames R u s fs := by
  induction fs with
  | nil => intro _ hg; cases hg
  | cons g rest ih =>
    simp only [FrameSteps.Stack] at k
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact k.1
    · exact ih k.2 x hx

private theorem ready_of {K : Machine P → Prop} {t : History}
    (k : FrameSteps.Ready (rootTracking (K := K) R) u t st) : Ready R u st := by
  unfold FrameSteps.Ready at k
  unfold Ready
  cases mode : st.mode with
  | run =>
    simp only [mode] at k ⊢
    exact frames_of k
  | joining ids cells p =>
    simp only [mode] at k ⊢
    exact ⟨k.1, frames_of k.2.1⟩
  | atomic o hd seen p =>
    simp only [mode] at k ⊢
    exact ⟨k.1, frames_of k.2.1⟩
  | host k' dest writes p produced =>
    simp only [mode] at k ⊢
    exact ⟨k.1, frames_of k.2⟩

private theorem ready_at {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (live : m.ended = none) (mem : st ∈ m.strands) :
    FrameSteps.Ready (rootTracking (K := K) R) m.store m.trace st :=
  FrameSteps.ready (rootTracking R) reach live mem

/-- At every machine that has run, a strand that goes on is tracked at the
point where it goes on, for every root its valid references select. -/
theorem rootAligned_ready {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (live : m.ended = none) (mem : st ∈ m.strands) :
    Ready R m.store st :=
  ready_of (ready_at reach live mem)

/-- A strand with a release queued is at its actual point. -/
theorem rootAligned_pending (reach : R.Reached m) (live : m.ended = none)
    (mem : st ∈ m.strands) (due : st.pending ≠ []) : ∀ g ∈ st.frames, RootAligned R m.store g := by
  have ready := ready_at reach live mem
  exact fun g hg => (frames_of (ready.running (ready.pending due)) g hg).2.2

/-- The roots the analysis keeps for the references a row leaves, of every
kind. -/
theorem rootTracked_row (d : RowWhole C P Ty) : RootTracks d.store d.f.act d.output := by
  obtain ⟨_, live, found, _, mode, callers, frames⟩ := d.running
  have ready := ready_at d.reached live (List.mem_of_find?_eq_some found)
  have frame := frames_of (ready.running mode) d.f (by rw [frames]; exact List.mem_cons_self)
  exact run_tracks d (frame.2.2 d.fn d.j d.b d.input d.point d.body d.state)

theorem tracked_row (d : RowWhole C P Ty) : Tracks d.store d.f.act d.output :=
  (rootTracked_row d).tracks

theorem aligned_pending (reach : R.Reached m) (live : m.ended = none)
    (mem : st ∈ m.strands) (due : st.pending ≠ []) : ∀ g ∈ st.frames, Aligned R m.store g :=
  fun g hg => (rootAligned_pending reach live mem due g hg).tracks

/-- Every frame of a strand of a machine a realized run reaches is an
activation that strand runs. -/
theorem frame_ids {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (live : m.ended = none) (mem : st ∈ m.strands) :
    ∀ g ∈ st.frames, R.order.home g.act.1 = st.id :=
  (ready_at reach live mem).ids

end Kernel.ExitHistory
