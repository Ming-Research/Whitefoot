module

public import Whitefoot.DescribeProof.ClauseReads.FirstReplacement

/-!
# Written targets over a returning chain of self transfers

Induct on the remaining length of the recorded execution. At the first
transfer, type the outgoing activation's written targets in the actual
argument store. Reconstruct them after the suffix using only the incoming
activation's written targets. No postcondition is used.
-/

@[expose] public section


namespace Kernel.ClauseReads

open DescribeProof CallWrites ReadyArrivalsProof

private theorem top_at_depth {C P T : Type} [Code C P] {A : Realized C P T}
    {W : Ongoing A.run} {m : Machine P} {st : Strand P} {f : Frame P}
    (now : W.At m) (run : RunningFrame A.code A.env m W.call.strand st f)
    (stack : st.frames = f :: W.below) :
    f.act = W.call.act ∧ ∃ j, A.nodeOf f.point = some (W.call.fn, j) := by
  obtain ⟨above, g, shape, act, point, _⟩ := now.parts run.2.2.1
  have size := congrArg List.length (stack.symm.trans shape)
  simp only [List.length_cons, List.length_append] at size
  have nil : above = [] := List.length_eq_zero_iff.mp (by omega)
  rw [nil, List.nil_append, stack] at shape
  have eq := (List.cons.inj shape).1
  subst g
  exact ⟨act, point⟩

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {n : Machine SourcePt} {later : List (Machine SourcePt)}
  {last : Strand SourcePt} {f : Frame SourcePt} {store : Store}
  {events : List RowEvent} {ctl : Control SourcePt}

private theorem written_chain_aux (runs : RunsAt w permits src env start received n)
    (ex : Execution (R.started src start received) env (n :: later))
    (res : (w.realized src env start received).result n last f = .ok store events ctl)
    (empty : ctl.pendingDest = []) (fuel : Nat) :
    ∀ {W : Ongoing (w.realized src env start received).run} {a b : Machine SourcePt}
      {prior : List (Machine SourcePt)} {before : Store} {args : List (String × Held)} {rt},
      later.length < prior.length + fuel →
      AboveIn W.call.strand W.call.depth a b prior (n :: later) →
      ReadyArgs W a before args → Checked W before args rt →
      RunningFrame (R.started src start received) env n W.call.strand last f →
      last.frames = f :: W.below →
      ∀ y T, (y, T, BindMode.ref) ∈ W.body.params → W.body.writesParam y = true → ∀ u,
        (entryName y, u) ∈ args → selFitsExcept (R.cells src) store [] T u.sel? = true := by
  let A := w.realized src env start received
  induction fuel with
  | zero =>
    intro W a b prior before args rt len segment
    have size := segment.starts.length_le
    simp only [List.length_cons] at size
    omega
  | succ fuel ih =>
    intro W a b prior before args rt len segment h checked run stack y T param writes u copy
    have runs_ := (Realized.run_running (R := A)).mpr run
    rcases segment.first_transfer ex runs.source h.under with endAt |
      ⟨m, earlier, v, st, k, lt, pre, _, made, transfer, _, post⟩
    · have act := (top_at_depth endAt run stack).1
      exact (h.last_written checked (Realized.run_passesAbove.mpr (segment.path ex)) runs.source runs_ res empty act y T param writes u copy).1
    obtain ⟨a', b', prior', z, g, rest, since, frame, clearing, sid, top, ready, act⟩ :=
      first_replacement made transfer post ex run
    have fresh : ¬ FrameStep.Allocated m g.act := by
      rw [act, transfer.1]
      exact BegunFrames.call_unnumbered _
    have atA := runs.suffix ex rest.starts
    have exA := execution_suffix _ _ _ ex rest.starts
    obtain ⟨strand, fr, below, argStore, evs, passed, rel, row, _, receivedAt, kept⟩ :=
      received_at atA exA clearing ready since frame fresh
    rw [sid] at row
    have eq : strand = st := Option.some.inj (row.found.symm.trans made.2.2.1)
    subst strand
    obtain ⟨_, _, old, _, _, _, _, _, shape, oldAct, running, _⟩ := transfer
    have eq := (List.cons.inj (row.frames.symm.trans shape)).1
    subst fr
    rw [oldAct] at kept
    have ran : A.result m st old = .ok argStore evs (.tail g.point passed rel) := row.ran
    have found := strand?_of_nodup (strandIds_nodup (newest_reached exA)) (EntryRecords.clearing_top clearing).1
    obtain ⟨live, z', there, _, pending, mode, _⟩ := ready
    have eq : z' = z := Option.some.inj (there.symm.trans found)
    subst z'
    rw [sid] at found
    have first : RunningFrame A.code A.env a' W.call.strand z g :=
      ⟨newest_reached exA, live, found, pending, mode, _, top⟩
    obtain ⟨fn, body, decl, point, next, check⟩ :=
      replacement_checked (A := A) made.1 made.2.2.2.2.2.1 row atA.source first top receivedAt
    have through : AboveIn W.call.strand W.call.depth a b prior (a' :: b' :: prior') :=
      ⟨pre.starts.trans ((List.suffix_cons _ _).trans since),
        fun x l sub => segment.deep x l (sub.trans rest.starts)⟩
    have path := through.path exA
    obtain ⟨j, le, now, _⟩ := h.current (Realized.run_passesAbove.mpr path) atA.source
      (Realized.run_running.mpr first) (by simp [top])
    obtain ⟨i, node⟩ := (top_at_depth now first top).2
    have sameFn : fn = W.call.fn := (Prod.mk.inj (Option.some.inj (point.symm.trans node))).1
    subst fn
    have sameBody := Option.some.inj (decl.symm.trans h.under.body)
    subst body
    have shorter : later.length < prior'.length + fuel := by
      have l₁ := pre.starts.length_le
      have l₂ := since.length_le
      simp only [List.length_cons] at l₁ l₂
      omega
    have depth := h.under.depth
    rw [← depth] at rest
    have ends := ih (W := replacing A a' W.call.strand z g W.below W.call.fn W.body) shorter rest next check run stack
    have exM := execution_suffix _ m earlier ex ((List.suffix_cons _ _).trans post.starts)
    obtain ⟨fit, typed⟩ :=
      h.last_written checked (Realized.run_passesAbove.mpr (pre.path exM)) made.1 running ran rfl oldAct y T param writes u copy
    exact next.written_after check (Realized.run_passesAbove.mpr (rest.path ex)) runs.source runs_ res empty
      (next.current (Realized.run_passesAbove.mpr (rest.path ex)) runs.source runs_ (by simp [stack, replacing])) ends fit typed (by
        intro q hq
        cases ht : u.targets with
        | none => simp [ht] at hq
        | some ts =>
          have inside : q ∈ ts := by simpa [ht] using hq
          obtain ⟨_, _, startRun, startAct⟩ := h.running
          have older := (h.under.passed_old h.first h.reached startRun startAct (h.root copy) ht).1 q inside
          exact replacement_kept h path atA.source first top act lt kept older
            (fun c hc => checked.written_apart copy ht writes c hc q inside))

/-- At a return or another transfer at the same depth, the actual values
selected by every original written reference still fit. -/
theorem written_chain (runs : RunsAt w permits src env start received n)
    (ex : Execution (R.started src start received) env (n :: later))
    {W : Ongoing (w.realized src env start received).run} {a b : Machine SourcePt}
    {prior : List (Machine SourcePt)} {before : Store} {args : List (String × Held)} {rt}
    (segment : AboveIn W.call.strand W.call.depth a b prior (n :: later))
    (h : ReadyArgs W a before args) (checked : Checked W before args rt)
    (run : RunningFrame (R.started src start received) env n W.call.strand last f)
    (stack : last.frames = f :: W.below)
    (res : (w.realized src env start received).result n last f = .ok store events ctl)
    (empty : ctl.pendingDest = []) :
    ∀ y T, (y, T, BindMode.ref) ∈ W.body.params → W.body.writesParam y = true → ∀ u,
      (entryName y, u) ∈ args → selFitsExcept (R.cells src) store [] T u.sel? = true :=
  written_chain_aux runs ex res empty (later.length + 1) (W := W) (prior := prior)
    (by omega) segment h checked run stack

end Kernel.ClauseReads
