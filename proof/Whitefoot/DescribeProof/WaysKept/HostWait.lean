module

public import Whitefoot.DescribeProof.WaysKept.Stack
public import Whitefoot.OwnProofs.FrozenSteps
public import Whitefoot.OwnProofs.OtherRoots

/-!
# The store while a host answer is pending [WAIT-2]

Until production, each step belongs to another strand and preserves
the roots of the write targets. Production changes the mode to carry
an answer. Taking that answer makes the caller ready again.
-/

@[expose] public section


namespace Kernel.WaysKept

open DescribeProof Others ReadyArrivalsProof

section Machines

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

def HostStage (s : StrandId) (f : Frame P) (writes : List Place) (store : Store) (m : Machine P) : Prop :=
  Ready m s f ∨ ∃ st k dest value rest, m.strand? s = some st ∧ st.completed = false ∧
    st.pending = [] ∧ st.frames = f :: rest ∧ st.mode = .host k dest writes f.point value ∧
    (value = none → ∀ p ∈ writes, m.store.get? p = store.get? p)

theorem host_stage_step
    (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Landed n)
    {m n : Machine P} {s : StrandId} {f : Frame P} {writes : List Place} {store : Store}
    (reach : Reaches R.code R.env (Machine.start R.code) m) {src : StepSource}
    (step : stepAt R.code R.env m src = some n) (live : n.ended = none)
    (stage : HostStage s f writes store m) (away : ¬ Ready m s f) : HostStage s f writes store n := by
  obtain ⟨st, k, dest, value, rest, found, done, idle, stack, mode, same⟩ := Or.resolve_left stage away
  have lands := good n (reach.tail step)
  obtain ⟨_, owned, run, edge⟩ := lands.back reach step
  by_cases mine : src = .strand s
  · subst mine
    have from_ := RootsLive.step_from lands reach found step
    obtain ⟨u, e, raw, eq⟩ := ConsumeKeeps.stepBy_commit from_.2.2.2.1
    obtain ⟨going, _, more⟩ := stepStrand_next_shape raw
    have strands := Strands.resumed_strands going found done more idle stack mode raw
    have sid := ExitOthers.strand_id found
    have now := SharesKept.own_strand from_ (X := { st with steps := st.steps + 1, mode := .run })
      (by rw [eq]; exact strands) sid
    exact .inl ⟨live, _, now, done, idle, rfl, rest, stack⟩
  by_cases supplied : src = .host s
  · subst supplied
    obtain ⟨x, j, d, ws, next, _, before, _, _, _, atHost, strands⟩ := HostCalls.produced_strands step
    have equal : x = st := Option.some.inj (before.symm.trans found)
    subst x
    rw [mode] at atHost
    cases atHost
    have after := Strands.strandAt_setL_self (xs := m.strands)
      (st := { st with mode := .host k dest writes f.point (some (R.env.inputs.hostOutcome st.origin k)) }) found rfl
    rw [← strands] at after
    exact .inr ⟨_, k, dest, _, rest, after, done, idle, stack, rfl, fun no => nomatch no⟩
  have kept := record_kept owned found mine supplied step live
  refine .inr ⟨st, k, dest, value, rest, kept.trans found, done, idle, stack, mode, ?_⟩
  intro pending p mem
  have read := OtherRoots.host_readable owned (List.mem_of_find?_eq_some found) mode p (List.mem_cons_of_mem _ mem)
    (FrozenSteps.waiting_unfrozen owned run (List.mem_of_find?_eq_some found) mode p (List.mem_cons_of_mem _ mem))
  rw [ExitOthers.strand_id found] at read
  have all := source_keeps owned run edge step mine supplied found
    (by rw [stack]; exact List.cons_ne_nil _ _)
  exact (StrandLocal.get?_same all (q := p) read).trans (same pending p mem)

theorem host_stage_since
    (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Landed n)
    {x : Machine P} {later : List (Machine P)} {s : StrandId} {f : Frame P}
    {writes : List Place} {store : Store} (first : HostStage s f writes store x) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ¬ Ready n s f) →
      HostStage s f writes store y := by
  intro before
  induction before with
  | nil =>
    intro y _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact first
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex sub live none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact first
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have mid := ih y0 earlier shorter (running_of_stepAt step)
      (fun n rest sub' => none_ n rest (sub'.trans (List.suffix_cons _ _)))
    exact host_stage_step good (newest_reached earlier) step live mid
      (none_ y0 before (List.suffix_refl _) (Nat.le_of_succ_le_succ shorter.length_le))

end Machines

/-- Just before production the places in the host write list still
have the values left by the argument row, including any places for
which the host will produce no value. -/
theorem host_wait_store {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (sub : prior <:+ ms) {s : StrandId} {act : ActId} {made n : Machine SourcePt}
    {earlier later : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args true dest writes next))
    (before : (n :: later) <:+ prior) (lt : earlier.length < later.length) (live : n.ended = none)
    {st : Strand SourcePt} {k : Nat} (look : n.strand? s = some st)
    (waiting : st.mode = .host k dest writes next none) :
    ∀ p ∈ writes, n.store.get? p = store.get? p := by
  have good : ∀ m, Reaches (R.started src start received) env (Machine.start (R.started src start received)) m →
      (w.realized src env start received).Landed m :=
    fun _ path => (h.runsAt free path).landed
  have exn := execution_suffix ms n later ex (before.trans sub)
  have inside := List.suffix_of_suffix_length_le row.before before (Nat.succ_le_succ (Nat.le_of_lt lt))
  obtain ⟨m, tail, source, step⟩ := next_machine (n :: later) made earlier exn inside (Nat.succ_lt_succ lt)
  have running := RootsLive.runs_before exn live tail
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  have own := (read_ready (h.runsAt free reach).toLandsAt row.ready).symm.trans row.own
  obtain ⟨going, x, found, done, idle, mode, rest, stack⟩ := id row.ready
  have eq : x = strand := Option.some.inj (found.symm.trans row.running)
  subst x
  let f := { g with point := next }
  have first : HostStage s f writes store m := by
    by_cases mine : source = .strand s
    · subst mine
      have sid := ExitOthers.strand_id found
      have from_ := RootsLive.step_from (R := w.realized src env start received)
        (good m (reach.tail (s := .strand s) step)) reach found step
      have same := OtherRoots.made_store (R := (w.realized src env start received).run)
        (show HostCalls.Made (w.realized src env start received).run made s strand g rest store events fn args
          dest writes next from ⟨⟨⟨from_.1.2.2.1, rfl, Realized.run_calm⟩, going, found, idle, mode, rest, stack⟩, done, stack, row.row⟩) from_.2.2.2.1
      obtain ⟨u, e, control, eq⟩ := rowStep_of_stepFrom from_ idle mode stack row.row
      have set_ : ∀ {X : Strand SourcePt},
          u.strands = Strands.setL (made.afterRow s store events).strands X → X.id = s → m.strand? s = some X := by
        intro X strands id
        refine SharesKept.own_strand from_ ?_ id
        rw [eq]
        show u.strands = _
        rw [strands, Machine.afterRow_strands]
      simp only [applyControl, ↓reduceIte] at control
      split at control
      · cases control
      · cases control
        let j := ((made.afterRow s store events).counts g.origin).hostCalls
        refine .inr ⟨HostCalls.waiting strand g rest j dest writes next none, j, dest, none, rest,
          set_ ?_ sid, done, idle, rfl, rfl, ?_⟩
        · rw [Strands.setStrand_strands, Machine.emit_strands, Strands.setCounts_strands]
          rfl
        · rw [same]
          exact fun _ _ _ => rfl
    · have kept := record_kept (h.runsAt free reach).source found mine
        (not_supplied (R := (w.realized src env start received).run) found (ready_away row.ready found) step) step running
      exact absurd ⟨running, strand, kept.trans found, done, idle, mode, rest, stack⟩
        (row.last m _ (tail.trans before) (Nat.lt_succ_self _) g row.own)
  have stage := host_stage_since (R := w.realized src env start received) good first later n exn tail live (by
    intro y l suffix size ready
    have below := (suffix.trans (List.suffix_cons n later)).trans before
    have path := newest_reached (execution_suffix ms y l ex (below.trans sub))
    exact row.last y l below size f ((read_ready (h.runsAt free path).toLandsAt ready).trans own) ready)
  rcases stage with ⟨_, y, hy, _, _, run, _⟩ | ⟨y, _, _, _, _, hy, _, _, _, atHost, same⟩
  · have eq := Option.some.inj (hy.symm.trans look)
    subst y
    rw [waiting] at run
    cases run
  · have eq := Option.some.inj (hy.symm.trans look)
    subst y
    rw [waiting] at atHost
    cases atHost
    exact same rfl

end Kernel.WaysKept
