module

public import Whitefoot.OwnProofs.CaptureDelayed
public import Whitefoot.OwnProofs.CaptureJoinResults
public import Whitefoot.OwnProofs.CaptureWaitInput

/-! # Resume from a particular earlier account on this prefix -/

@[expose] public section


namespace Kernel.CaptureArrival

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
  {d : RowDone C P Ty} {p : P} {y z : Strand P}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {start i : Nat}

theorem WaitingOn.deliver {entry : Holder Ty → Loc Ty → Prop} {G : TargetMap}
    {chosen : Holder Ty → Option (RowSelection Ty)}
    (wait : WaitingOn d p ms ss start i y)
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (reach : d.R.Reached (ms i)) (agree : d.R.AllAgree (ms i))
    (turn : ss i = .strand d.strand)
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
    (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run)
    (original : Delivery d entry G chosen d.store (d.R.rootTy d.st.frames d.store)) :
    ResumeStore d y (ms i).store (ms (i+1)).store ∧
      rangesWellFormed (ms (i+1)).store = true ∧
      Delivery d entry G chosen (ms (i+1)).store (d.R.rootTy z.frames (ms (i+1)).store) := by
  obtain ⟨_, _, _, look, paused⟩ := wait.current
  cases paused.mode with
  | all _ mode | one _ _ _ _ mode =>
    exact wait.join_delivery past reach agree mode turn step found original
  | guard ctl mode =>
    have edge := RowControl.control_edge d
    rw [ctl] at edge
    obtain ⟨_, _, _, last⟩ := edge.2
    have only := StateLanding.alone d.toRowWhole (Ev.mem_of_getLast? last) rfl
    have saved := wait.atomic_delivery past reach mode turn step found run only original
    rw [turn] at step
    have stored := (paused.acquisition look mode step found run).1
    obtain ⟨f, rest, stack, _⟩ := paused.stack
    have top : f ∈ y.frames := by rw [stack]; exact List.mem_cons_self
    obtain ⟨_, _, taken⟩ := stepBy_next (show stepBy d.R.code d.R.env (ms i) d.strand = _ from step)
    refine ⟨?_, ?_, saved⟩
    · rw [stored]
      exact ⟨rfl, fun _ _ _ => rfl⟩
    rw [stored]
    exact SharesKept.ranges_at (stepStrand_next_shape taken).1 agree look top

variable [PointReading P]
  {tracks : Nat → ActId → Holder Ty → Loc Ty → Prop}
  {reads : Nat → ActId → List (Nat × Nat)} {vs : Nat → ActId → Valuation}

/-- A caller suspended under the wait uses its own account at the
entering cut. Only the head's point is shared with the waiting row. -/
theorem WaitingOn.keep_caller {g : Frame P} {rest : List (Frame P)} (wait : WaitingOn d p ms ss start (i+1) y)
    (prefixRun : Chosen d.R.toRealized ms ss tracks reads i vs)
    (stack : d.st.frames = d.f :: rest) (mem : g ∈ rest)
    (source : d.R.val d.m g = vs start g.act)
    (sameValue : vs start g.act = vs i g.act)
    (sameOrigin : tracks start g.act = tracks i g.act)
    (silent : reads (i+1) g.act = [])
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (after : Reaches d.R.code d.R.env (Machine.start d.R.code) (ms (i+1)))
    (past : ∀ j, start < j → j < i+1 → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1))) :
    TurnLanding d.R.toRealized ms ss i g.act (vs i g.act) (tracks i g.act)
      (reads (i+1) g.act) (vs i g.act) (tracks i g.act) := by
  obtain ⟨lt, atStart, _, look, waitNow⟩ := wait.current
  have initial := prefixRun.accounts start (Nat.le_of_lt_succ lt) g.act
  rw [atStart, ← source, sameOrigin] at initial
  obtain ⟨_, _, _, _, _, _, site⟩ := waiting_at d stack mem
  have was : g ∈ d.st.frames := by rw [stack]; exact List.mem_cons_of_mem _ mem
  obtain ⟨G, paths⟩ := initial.at_frame (R := d.R) free before d.running.2.2.1 was
    site.waits.point site.waits.body site.waits.state
  have out := Paths.through_row d stack mem site.waits.point site.waits.body site.waits.state paths
  have arrived := wait.caller_paths past stack mem site.waits.point site.waits.body site.waits.state out
  obtain ⟨f, tail, frames, _, _, old⟩ := waitNow.stack
  have eq := (List.cons.inj (old.symm.trans stack)).2
  subst tail
  have member : g ∈ y.frames := by rw [frames]; exact List.mem_cons_of_mem _ mem
  rw [source, sameValue] at arrived
  have both := Paths.account (R := d.R) (m := ms i) (old := vs i g.act) (reads := []) arrived
    free after look member site.waits.point site.waits.body site.waits.state (by simp) (.inl rfl)
  rw [silent]
  exact ⟨both.1, both.2, fun _ _ => rfl, .ordinary (.kept (.inl rfl) (.halted (R := d.R) free after look waitNow.halted member)), .same _ _⟩

/-- At entry the two indices coincide. At every intervening turn this
returns the same equations for the following cut, including guard resets.
Other outstanding waits can be installed together by Chosen.extend_with. -/
theorem WaitingOn.keep (wait : WaitingOn d p ms ss start (i+1) y)
    (prefixRun : Chosen d.R.toRealized ms ss tracks reads i vs)
    (source : d.R.val d.m d.f = vs start d.f.act)
    (sameValue : vs start d.f.act = vs i d.f.act)
    (sameOrigin : tracks start d.f.act = tracks i d.f.act)
    (silent : reads (i+1) d.f.act = []) (shape : CaptureFresh.sourceShape d.b = true)
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (after : Reaches d.R.code d.R.env (Machine.start d.R.code) (ms (i+1)))
    (past : ∀ j, start < j → j < i+1 → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1))) :
    TurnLanding d.R.toRealized ms ss i d.f.act (vs i d.f.act) (tracks i d.f.act)
      (reads (i+1) d.f.act) (vs i d.f.act) (tracks i d.f.act) := by
  obtain ⟨lt, atStart, _, look, waitNow⟩ := wait.current
  obtain ⟨f, _, frames, act, _, _⟩ := waitNow.stack
  have idle : Idle (ms i) (ms (i+1)) (ss i) d.f.act :=
    act ▸ Idle.halted (R := d.R) free after look waitNow.halted (by rw [frames]; exact List.mem_cons_self : f ∈ y.frames)
  have initial := prefixRun.accounts start (Nat.le_of_lt_succ lt) d.f.act
  rw [atStart, ← source, sameOrigin] at initial
  have current := (wait.accounts initial shape free before after past).2
  rw [source, sameValue] at current
  rw [silent]
  refine ⟨current, ?_, fun _ _ => rfl, .ordinary (.kept (.inl rfl) idle), .same _ _⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact .inl rfl

/-- The entry account is looked up at the index carried by the wait,
not at an arbitrary occurrence of the same control. The only new
operand equations are those of the actual successor. -/
theorem WaitingOn.resume_head (wait : WaitingOn d p ms ss start i y)
    (prefixRun : Chosen d.R.toRealized ms ss tracks reads i vs)
    (source : d.R.val d.m d.f = vs start d.f.act)
    (sameValue : vs start d.f.act = vs i d.f.act)
    (sameOrigin : tracks start d.f.act = tracks i d.f.act)
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (now : Reaches d.R.code d.R.env (Machine.start d.R.code) (ms i))
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (reach : d.R.Reached (ms i)) (agree : d.R.AllAgree (ms i))
    (turn : ss i = .strand d.strand)
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
    (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ k, d.R.nodeOf p = some (d.fn, k) → ∀ a v, (a, v) ∈ reads (i+1) d.f.act →
      CaptureFresh.freshAt d.b k a = true)
    (same : ∀ a v w, (a, v) ∈ reads (i+1) d.f.act → (a, w) ∈ reads (i+1) d.f.act → v = w) :
    ResumeStore d y (ms i).store (ms (i+1)).store ∧
      ∃ v tr, TurnLanding d.R.toRealized ms ss i d.f.act (vs i d.f.act) (tracks i d.f.act)
      (reads (i+1) d.f.act) v tr := by
  obtain ⟨lt, atStart, _⟩ := wait.current
  have initial := prefixRun.accounts start (Nat.le_of_lt lt) d.f.act
  rw [atStart, ← source, sameOrigin] at initial
  obtain ⟨⟨G, chosen, original⟩, _⟩ := wait.accounts initial shape free before now past
  obtain ⟨kept, wf, saved⟩ := wait.deliver past reach agree turn step found run original
  exact ⟨kept, wait.land (source.trans sameValue) turn step found run saved free now wf shape fresh same⟩

open SharesKept CapturePrefix

/-- A suspended frame cannot name the activation above it. This also
covers the base of an empty range and the roots of key selectors. -/
theorem ResumeStore.lower {f g : Frame P} {rest : List (Frame P)}
    {prior : Holder Ty → Loc Ty → Prop} {previous : List (Nat × Nat)} {v : Valuation}
    (kept : ResumeStore d y (ms i).store (ms (i+1)).store)
    (account : Account d.R.toRealized (ms i) g.act prior previous v)
    (free : d.R.toRealized.MemberFree)
    (now : Reaches d.R.code d.R.env (Machine.start d.R.code) (ms i))
    (reach : d.R.Reached (ms i)) (agree : d.R.AgreedRun (ms i)) (live : (ms i).ended = none)
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
    (look : (ms i).strand? d.strand = some y) (found : (ms (i+1)).strand? d.strand = some z)
    (paused : Paused d p y) (stack : y.frames = f :: rest) (act : f.act = d.f.act)
    (moved : z.frames = { f with point := p } :: rest) (below : g ∈ rest) :
    TurnLanding d.R.toRealized ms ss i g.act v prior [] v prior := by
  have member : y ∈ (ms i).strands := List.mem_of_find?_eq_some look
  have was : g ∈ y.frames := by rw [stack]; exact List.mem_cons_of_mem _ below
  have dest : g ∈ z.frames := by rw [moved]; exact List.mem_cons_of_mem _ below
  have order := StackOrder.activationOrder reach member
  rw [stack] at order
  have older := ((List.pairwise_cons.mp order).1 g below).2
  rw [act] at older
  have same (r) (nf : r.isFrozen = false) (acc : ExitFacts.accessible d.R.order g.act r) (held : ExitFacts.stateHeld y.holding r) :
      (ms (i+1)).store.root? r = (ms i).store.root? r := by
    refine kept.roots r (StrandLocal.readable_of_accessible
      (ExitHistory.frame_ids reach live member g was) r nf acc held) ?_
    intro name eq
    subst r
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le older (ExitFacts.accessible.le acc))
  obtain ⟨head, tail, frames, _, point, _⟩ := paused.stack
  have eq := (List.cons.inj (stack.symm.trans frames)).1
  subst head
  have here : d.R.nodeOf f.point = some (d.fn, d.j) := by rw [point]; exact d.point
  obtain ⟨k, next, _⟩ := paused.edge
  have types : d.R.rootTy z.frames (ms (i+1)).store = d.R.rootTy y.frames (ms i).store := by
    rw [moved, rootTy_top (R := d.R) (f := f) (f' := { f with point := p }) rfl here next, ← stack, paused.types, paused.types]
    exact kept.types
  obtain ⟨fn, j, b, a, _, pos, body, state, _⟩ := agree.share live d.strand y look g was
  obtain ⟨G, paths⟩ := account.at_frame (R := d.R) free now look was pos body state
  have result : Paths prior d.R.tc v (ms (i+1)).store (d.R.rootTy z.frames (ms (i+1)).store)
      g.act G b a := by
    refine paths.kept (fun _ => rfl) (ranges_at live agree.agree look was)
      (.of_same fun _ => same _ rfl ExitFacts.accessible.self trivial) ?_ (fun _ _ _ r _ _ => congrFun types r)
    intro h mem valid r nf hit
    obtain ⟨value, ts, root, targets, sel⟩ := hit
    have named : Named d.R (ms i).store g r :=
      ⟨h.name, value, ts, root, targets, sel, fn, j, b, a, pos, body, state, h, mem, valid, rfl⟩
    obtain ⟨acc, held⟩ := named_at reach live look was named
    exact same r nf acc held
  have both := Paths.account (R := d.R) (m := ms i) (old := v) (reads := []) result free
    (now.tail step) found dest pos body state (by simp) (.inl rfl)
  exact ⟨both.1, both.2, fun _ _ => rfl, .ordinary (.kept (.inl rfl) (.below (R := d.R) now look stack below)), .same _ _⟩

theorem WaitingOn.resume_stack (wait : WaitingOn d p ms ss start i y)
    (prefixRun : Chosen d.R.toRealized ms ss tracks reads i vs)
    (source : d.R.val d.m d.f = vs start d.f.act)
    (sameValue : vs start d.f.act = vs i d.f.act)
    (sameOrigin : tracks start d.f.act = tracks i d.f.act)
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (now : Reaches d.R.code d.R.env (Machine.start d.R.code) (ms i))
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (reach : d.R.Reached (ms i)) (agree : d.R.AgreedRun (ms i))
    (silent : ∀ act ∈ waitingActs (ms (i+1)), reads (i+1) act = [])
    (turn : ss i = .strand d.strand)
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
    (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ k, d.R.nodeOf p = some (d.fn, k) → ∀ a v, (a, v) ∈ reads (i+1) d.f.act →
      CaptureFresh.freshAt d.b k a = true)
    (same : ∀ a v w, (a, v) ∈ reads (i+1) d.f.act → (a, w) ∈ reads (i+1) d.f.act → v = w) :
    ∀ g ∈ z.frames, ∃ v tr, TurnLanding d.R.toRealized ms ss i g.act (vs i g.act) (tracks i g.act)
      (reads (i+1) g.act) v tr := by
  obtain ⟨kept, head⟩ := wait.resume_head prefixRun source sameValue sameOrigin free before now past
    reach agree.agree turn step found run shape fresh same
  obtain ⟨_, _, _, look, paused⟩ := wait.current
  have taken : stepBy d.R.code d.R.env (ms i) d.strand = some (ms (i+1)) := by
    rw [turn] at step
    exact step
  obtain ⟨w, hit, result⟩ := paused.turn look taken
  have eq := Option.some.inj (hit.symm.trans found)
  subst w
  rcases result with ⟨again, _, _⟩ | ⟨_, f, rest, frames, moved, act, _⟩
  · cases again.mode with
    | all _ h | one _ _ _ _ h | guard _ h => rw [run] at h; contradiction
  intro g mem
  have plain := free.stack (now.tail step) found
  have id := plain g mem
  rw [moved, List.mem_cons] at mem
  rcases mem with rfl | below
  · change ∃ v tr, TurnLanding d.R.toRealized ms ss i f.act (vs i f.act) (tracks i f.act)
      (reads (i+1) f.act) v tr
    rw [act]
    exact head
  · have waits : g.act ∈ waitingActs (ms (i+1)) := by
      rw [← id]
      exact waiting_below (f := { f with point := p }) found (by rw [speakers_plain plain, moved]) below
    rw [silent _ waits]
    obtain ⟨_, _, actual⟩ := stepBy_next taken
    exact ⟨_, _, kept.lower (prefixRun.accounts i (Nat.le_refl _) g.act) free now reach agree
      (stepStrand_next_shape actual).1 step look found paused frames act moved below⟩

omit [PointReading P] in
theorem Paused.replaced {m n : Machine P} (wait : Paused d p y)
    (look : m.strand? d.strand = some y)
    (step : stepBy d.R.code d.R.env m d.strand = some n) :
    ∃ w, n.strands = Strands.setL m.strands w ∧ w.id = d.strand := by
  obtain ⟨f, rest, frames, _, _, _⟩ := wait.stack
  obtain ⟨u, e, taken, rfl⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨st, found, running⟩, unspent⟩ := stepStrand_next_shape taken
  obtain rfl := Option.some.inj (look.symm.trans found)
  cases wait.mode with
  | guard _ mode =>
    obtain ⟨w, set, id, _⟩ :=
      Strands.atomic_record live look running unspent wait.empty mode frames taken
    exact ⟨w, set, id.trans (ExitOthers.strand_id look)⟩
  | all _ mode | one _ _ _ _ mode =>
    obtain ⟨w, set, id, _⟩ :=
      Strands.joining_strands live look running unspent wait.empty mode frames taken
    exact ⟨w, set, id.trans (ExitOthers.strand_id look)⟩

/-- Resume the waiting stack and install every activation at the same
cut. A different strand may supply the next row's operand readings. -/
theorem WaitingOn.extend {keep : ActId → Prop} (wait : WaitingOn d p ms ss start i y)
    (prefixRun : Chosen d.R.toRealized ms ss tracks reads i vs)
    (source : d.R.val d.m d.f = vs start d.f.act)
    (sameValue : vs start d.f.act = vs i d.f.act)
    (sameOrigin : tracks start d.f.act = tracks i d.f.act)
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (now : Reaches d.R.code d.R.env (Machine.start d.R.code) (ms i))
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (reach : d.R.Reached (ms i)) (arrival : d.R.Arrival (ms i))
    (silent : ∀ act ∈ waitingActs (ms (i+1)), reads (i+1) act = [])
    (turn : ss i = .strand d.strand)
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
    (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run)
    (goes : d.R.Goes (ms i) (ss i) (ms (i+1)))
    (shape : ∀ (fn : Nat) (b : Body Ty), d.R.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (same : ∀ act a v w, (a, v) ∈ reads (i+1) act → (a, w) ∈ reads (i+1) act → v = w)
    (present : ∀ act, reads (i+1) act ≠ [] → ∃ t ∈ (ms (i+1)).strands, ∃ h ∈ t.frames, h.act = act)
    (reading : ∀ t ∈ (ms (i+1)).strands, ∀ h ∈ t.frames, reads (i+1) h.act ≠ [] →
      (∃ rest, t.frames = h :: rest) ∧ t.mode = .run ∧
      ∀ fn j b, d.R.nodeOf h.point = some (fn, j) → d.R.prog[fn]? = some b →
        ∀ a v, (a, v) ∈ reads (i+1) h.act → CaptureFresh.freshAt b j a = true)
    (fixed : ∀ a, keep a → TurnLanding d.R.toRealized ms ss i a (vs i a) (tracks i a)
      (reads (i+1) a) (vs i a) (tracks i a))
    (history : ∀ j < i, ∀ a, TurnTaken d.R.toRealized ms ss reads j a (vs j a) (vs (j+1) a)
      (tracks j a) (tracks (j+1) a)) :
    ∃ origins ws, Chosen d.R.toRealized ms ss origins reads (i+1) ws ∧
      (∀ j ≤ i, origins j = tracks j ∧ ws j = vs j) ∧
      (∀ a, keep a → ws (i+1) a = vs i a ∧ origins (i+1) a = tracks i a) ∧
      ∀ j < i+1, ∀ a, TurnTaken d.R.toRealized ms ss reads j a (ws j a) (ws (j+1) a)
        (origins j a) (origins (j+1) a) := by
  obtain ⟨_, _, _, look, paused⟩ := wait.current
  have taken : stepBy d.R.code d.R.env (ms i) d.strand = some (ms (i+1)) := by
    rw [turn] at step
    exact step
  obtain ⟨w, set, id⟩ := paused.replaced look taken
  obtain ⟨_, _, actual⟩ := stepBy_next taken
  have live := (stepStrand_next_shape actual).1
  apply prefixRun.extend_turn history step fixed
  intro a elsewhere
  clear elsewhere
  revert a
  refine turn_cases (R := d.R) (prefixRun.accounts i (Nat.le_refl _)) free now reach arrival live
    step goes shape same present reading
    (fun a => ∃ v tr, TurnLanding d.R.toRealized ms ss i a (vs i a) (tracks i a) (reads (i+1) a) v tr)
    (fun _ _ _ land => ⟨_, _, land.at_turn⟩) ?_ ?_
  · intro t hit
    rw [turn] at hit
    have eq : t = z := Option.some.inj (hit.symm.trans found)
    subst t
    refine wait.resume_stack prefixRun source sameValue sameOrigin free before now past reach
      arrival.agreed silent turn step found run (shape _ _ d.body) ?_ (same _)
    intro k point a v mem
    obtain ⟨u, hu, result⟩ := paused.turn look taken
    have eq : u = z := Option.some.inj (hu.symm.trans found)
    subst u
    rcases result with ⟨again, _, _⟩ | ⟨_, f, rest, _, frames, act, _⟩
    · cases again.mode with
      | all _ h | one _ _ _ _ h | guard _ h => rw [run] at h; contradiction
    have top : { f with point := p } ∈ z.frames := by rw [frames]; exact List.mem_cons_self
    rw [← act] at mem
    exact (reading z (List.mem_of_find?_eq_some found) _ top
      (List.ne_nil_of_mem mem)).2.2 _ _ _ point d.body a v mem
  · intro t ht missing
    have hit := strand?_of_nodup (strandIds_nodup (now.tail step)) ht
    rcases strand_after set id hit with ⟨eq, _⟩ | ⟨_, prior⟩
    · rw [eq, look] at missing
      contradiction
    · rw [prior] at missing
      contradiction

end Kernel.CaptureArrival
