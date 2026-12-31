module

public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.HeldReferences.NumberArguments
public import Whitefoot.DescribeProof.Returns.WindowSlots

/-! # The written places belong to the same set as the entry paths

Attribution is available on the calling row, before any result of the
call. It rules out a read-only descriptor even when the write names only
a subpart of an argument.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open HeldReferences StateProof Kernel.WaysKept

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {b : BodyReturn R src m prior} {v : SValuation}

theorem entry_arguments {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (hv : b.args v) (cov : CoversUnder (R.setting src) b.state b.a1 v) :
    ReturnArgs (R.setting src) b.state b.info v b.params := by
  letI := R.bodyTypes src
  have runs := (h.lands free so.execution).earlier so.execution b.row.before
  obtain ⟨owned, agreed⟩ := runs.owned
  obtain ⟨live, _, found, _, pending, mode, rest, stack⟩ := b.row.ready
  obtain rfl := Option.some.inj (b.row.running.symm.trans found)
  have running : RunningFrame (R.started src start received) env b.made b.s b.strand b.g :=
    ⟨runs.reaches, live, b.row.running, pending, mode, rest, stack⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, bound⟩, _⟩ :=
    ClauseReads.call_sides h.static owned agreed running stack b.row.row
  exact return_args b.k.act (bound.names.symm ▸ bound.distinct) (b.given.2.2.2.2.2 v hv cov)

theorem written_aligned {σ : StateSetting} {st : State σ} {info : CallInfo σ} {a : ArrivalAt σ}
    {A : Place → σ.Ty → Prop} (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (tracked : ∀ name r, (name, r) ∈ info.refs → TracksEither st v a.store A (st.canon r))
    (attributed : ∀ w ∈ callPlaces σ st info v a.store, attributedWrite st a w.1 w.2 = true)
    {arg : Held} {t rty : σ.Ty} (refers : σ.referent t = some rty)
    {d : Place} (written : WritesPlace σ st info v a.store arg t d) :
    ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → A p tp := by
  obtain ⟨ref, row, mem, content, typed, tg, selected, qs, places, hd⟩ := written
  have known := (written_known wf formed mem).2
  have path : HeldReferences.Tracked σ st v a.store A ref := by
    refine TracksEither.ordinary ?_ ?_
    rotate_left
    · intro tg one
      exact call_writable formed mem (List.mem_filter.mp (show tg ∈
        (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) by
          rw [one]; exact List.mem_cons_self)).1
    obtain ⟨⟨name, _⟩, _, actual⟩ := List.mem_filterMap.mp mem
    obtain ⟨r, listed, canonical⟩ := Kernel.WaysKept.actual_ref actual
    change ref = st.canon r at canonical
    rw [canonical]
    exact tracked name r listed
  obtain ⟨other, only, settled⟩ := path arg t rty content typed refers known
  have hit : (tg.root, d) ∈ callPlaces σ st info v a.store := by
    refine StateProof.CallWrites.mem_callPlaces.mpr ⟨(ref, row), mem, tg, selected, rfl, ?_⟩
    change d ∈ (rowPlaces σ st v a.store ref tg row).getD []
    rw [places]
    exact hd
  rw [only, List.mem_singleton] at selected
  subst other
  intro p tp hp
  rcases settled.places (p, tp) hp with placed | word
  · exact placed
  have yes : attributedWrite st a tg.root d = true := attributed _ hit
  rw [readOnly_attributes (settled.word _ hp word.beside)] at yes
  cases yes

end Kernel.DescribeProof.Returns
