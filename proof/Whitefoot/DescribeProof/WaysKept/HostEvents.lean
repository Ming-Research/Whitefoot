import Whitefoot.ConcurrencyProof.SerialRowStore
import Whitefoot.DescribeProof.WaysKept.Returns
import Whitefoot.OwnProofs.HostCalls

/-!
# The writes of a host outcome [HOST-2, HOST-3]

For immediate production the row has run and the call count advances
before the host writes. For delayed production the starting store is
the one at the end of the wait. Marking these events as the host's
changes no access. Neither list includes the later destination write.
-/

namespace Kernel.WaysKept

open SerialRowStore SerialMemberCalls

variable {P : Type} {m n : Machine P} {s : StrandId} {pairs : List (Place × Held)}

theorem produced_writes {hs : List ObjId} {call : Nat} {v : Held}
    (record : m.record = true) (ok : produce m s hs call v pairs = .ok n) : SerialRowStore.Wrote m n pairs := by
  obtain ⟨u, wrote, rfl⟩ := HostCalls.produce_step ok
  have first := wrote_silent s (ks := [.hostProduce call v (pairs.map Prod.snd)]) record
    fun _ no => by cases List.mem_singleton.mp no
  have all : SerialRowStore.Wrote m u pairs := first.trans (wrote_writes (first.record.trans record) wrote)
  obtain ⟨es, trace, same⟩ := all.logs
  refine ⟨all.record, all.puts, _, Machine.markHost_append trace, fun a => ?_⟩
  have access := same a
  rw [access]
  constructor
  · rintro ⟨e, mem, kind⟩
    exact ⟨{ e with byHost := true }, List.mem_map.mpr ⟨e, mem, rfl⟩, kind⟩
  · rintro ⟨e, mem, kind⟩
    obtain ⟨old, here, rfl⟩ := List.mem_map.mp mem
    exact ⟨old, here, kind⟩

private theorem succeeded {last : Machine SourcePt} {x : Except String (Machine SourcePt)}
    (ok : x.toOption = some last) : x = .ok last := by
  revert ok
  cases x <;> simp [Except.toOption]

theorem immediate_writes {after seen last : Machine SourcePt} {origin : StrandId}
    {strand : Strand SourcePt} {events : List RowEvent} {fn : HostFn} {args : List Owned} {v : Held}
    (record : after.record = true)
    (ok : hostNowEnd? after seen s origin strand events fn args v pairs = some last) :
    SerialRowStore.Wrote after last pairs := by
  unfold hostNowEnd? at ok
  dsimp only at ok
  split at ok
  · have first := (wrote_keep (m := after)
      (n := after.setCounts origin { after.counts origin with hostCalls := (after.counts origin).hostCalls + 1 })
      rfl rfl rfl).trans (wrote_silent s
        (ks := [.hostNow fn args (after.counts origin).hostCalls v (pairs.map Prod.snd) (RowEvent.accesses events)])
        record fun _ no => by cases List.mem_singleton.mp no)
    exact first.trans (wrote_writes (first.record.trans record) (succeeded ok))
  · cases ok

/-- A delayed outcome retains the actual machine immediately before
production, so preservation across the wait can be proved separately. -/
theorem host_writes {ms : List (Machine SourcePt)} {made last : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt} {v : Held} {values : List Held}
    (record : made.record = true)
    (recorded : ∀ before later, (last :: before :: later) <:+ ms.tail → before.record = true)
    (ok : HostWrote ms s made earlier g strand store events fn args waits dest writes next v values last) :
    ∃ before, (before = made.afterRow s store events ∨
      ∃ later st, (last :: before :: later) <:+ ms.tail ∧ earlier.length < later.length ∧
        waits = true ∧ before.strand? s = some st ∧
        st.mode = .host (made.counts g.origin).hostCalls dest writes next none ∧ st.origin = g.origin) ∧
      SerialRowStore.Wrote before last ((writes.map strand.reached).zip values) := by
  unfold HostWrote at ok
  dsimp only at ok
  split at ok
  · rename_i delayed
    obtain ⟨before, later, st, produced, sub, lt, running, mode, origin, run, rfl, _⟩ := ok
    exact ⟨before, .inr ⟨later, st, sub, lt, delayed, running, mode, origin⟩,
      (produced_writes (recorded before later sub) run).keep rfl rfl rfl⟩
  · obtain ⟨_, _, run⟩ := ok
    exact ⟨made.afterRow s store events, .inl rfl, immediate_writes ((Machine.afterRow_record _ _ _ _).trans record) run⟩

private theorem puts_head {a b : Store} {d : Place} (puts : Puts a pairs b)
    (off : ∀ x ∈ pairs, x.1.covers d ≠ true) :
    RowKept.SameHead (a.get? d) (b.get? d) := by
  induction pairs generalizing a with
  | nil =>
    obtain rfl := puts
    exact .same _
  | cons x xs ih =>
    obtain ⟨u, _, put, rest⟩ := puts
    exact (RowKept.Edit.head (.inr ⟨_, put⟩) (off x List.mem_cons_self)).trans
      (ih rest fun y hy => off y (List.mem_cons_of_mem _ hy))

theorem host_spares {r : Root} {i : Nat} {h : Held} (wrote : SerialRowStore.Wrote m n pairs)
    (valid : refValid n.trace r = true) (bound : lastBind n.trace r = some (i, heldPlaces h, h.support))
    (old : i < m.trace.size)
    {z d : Place} (above : d.covers z = true)
    (hz : (z ∈ heldPlaces h ∧ d ≠ z) ∨ z ∈ h.support.places) :
    ∀ x ∈ pairs, x.1.covers d ≠ true := by
  intro x hx covers
  obtain ⟨e, he, kind⟩ := (wrote.logs.events (writeAt x.1)).mp (List.mem_map.mpr ⟨x, hx, rfl⟩)
  rcases hz with ⟨mem, ne⟩ | mem
  · obtain ⟨ev, is, ends⟩ := StepHeads.covered_ends kind rfl covers above (covers_lt above ne)
    rw [StepHeads.spared_since valid bound old mem e he ev is] at ends
    cases ends
  · exact StepHeads.spared_support valid bound old mem he kind rfl (ov_covers_trans covers above)

/-- Only writes in the actual outcome need to spare the reference. A write
to the target itself is allowed, but a range base is protected even for
an empty range. -/
theorem host_heads {r : Root} {i : Nat} {h : Held} (wrote : SerialRowStore.Wrote m n pairs)
    (valid : refValid n.trace r = true) (bound : lastBind n.trace r = some (i, heldPlaces h, h.support))
    (old : i < m.trace.size) : HeadsKept m.store n.store h := by
  intro z d above hz
  exact puts_head wrote.puts (host_spares (h := h) wrote valid bound old above hz)

open FrameSteps DescribeProof Others

/-- Even a partial answer contains only owned values. Use the type
of the corresponding target before redirecting its place. -/
theorem host_pair_typed {σ : StateSetting} {targets : List (Place × σ.Ty)}
    {values : List Held} {redirect : Place → Place} (fit : hostWritesFit σ targets values = true)
    {x : Place × Held} (hx : x ∈ ((targets.map Prod.fst).map redirect).zip values) :
    ∃ p ty b, ((p, ty), .owned b) ∈ targets.zip values ∧ x = (redirect p, .owned b) ∧
      σ.typed b ty = true := by
  rw [List.map_map, List.zip_map_left] at hx
  obtain ⟨⟨⟨p, ty⟩, v⟩, mem, rfl⟩ := List.mem_map.mp hx
  have ok := List.all_eq_true.mp fit _ mem
  cases v with
  | owned b => exact ⟨p, ty, b, mem, rfl, (Bool.and_eq_true_iff.mp ok).2⟩
  | _ => cases ok

theorem immediate_silent {after seen last : Machine SourcePt} {origin : StrandId}
    {strand : Strand SourcePt} {events : List RowEvent} {fn : HostFn} {args : List Owned} {v : Held}
    (plain : ∀ x ∈ pairs, x.2.targets = none)
    (ok : hostNowEnd? after seen s origin strand events fn args v pairs = some last) :
    Silent after.trace last.trace := by
  unfold hostNowEnd? at ok
  dsimp only at ok
  split at ok
  · exact (emit_silent (by rfl) _ _ (by simp)).trans (pairs_silent (succeeded ok) plain)
  · cases ok

/-- In the delayed case the production itself belongs to the execution
prefix. In the immediate case the destination write has yet to happen. -/
theorem host_quiet {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (sub : prior <:+ ms) {act : ActId} {now made last : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt} {v : Held} {values : List Held}
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (given : HostGives R src made g strand store fn args writes params v values)
    (ok : HostWrote (now :: prior) s made earlier g strand store events fn args waits dest writes next v values last) :
    FrameSteps.Quiet act made.trace last.trace := by
  have calls : (Control.host fn args waits dest writes next).Calls := trivial
  unfold HostWrote at ok
  dsimp only at ok
  split at ok
  · obtain ⟨before, later, _, _, within, lt, _⟩ := ok
    exact (called_quiet h free ex sub calls row (later := before :: later) within
      (Nat.lt_succ_of_lt lt)).1
  · obtain ⟨_, _, run⟩ := ok
    have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
    have reached := (h.runsAt free reach).owned.1
    refine (row_unbound (R := w.realized src env start received) (u := store) reached s
      (calls_bind_none calls row.row) act).trans ((immediate_silent ?_ run).quiet act)
    obtain ⟨_, _, _, targets, _, passed, fit, _⟩ := given
    rw [← passed.2.2.2.2]
    intro x hx
    obtain ⟨_, _, _, _, rfl, _⟩ := host_pair_typed fit hx
    rfl

open FrameStep ReadyArrivalsProof

/-- The production of a delayed result is itself a machine of the
execution. Include all intervening steps, even those of other strands. -/
theorem delayed_heads {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {now : Machine SourcePt} (within : (now :: prior) <:+ ms)
    {act : ActId} {made last : Machine SourcePt}
    {earlier later : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args true dest writes next))
    (before : (last :: later) <:+ prior) (after : earlier.length < later.length)
    {x : String} {held : Held}
    (root : made.store.root? (.binding act x) = some held)
    (valid : refValid last.trace (.binding act x) = true) : HeadsKept made.store last.store held := by
  intro z d above hz
  have refers := held_targets (h := held) (z := z) (List.mem_append.mpr (hz.imp_left And.left))
  have sub := (List.suffix_cons now prior).trans within
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  have reached := (h.runsAt free reach).owned.1
  obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAt reached _ _ _ root refers
  have calls : (Control.host fn args true dest writes next).Calls := trivial
  obtain ⟨quiet, allocated⟩ := called_quiet h free ex sub calls row before after
  have inv := inv_reaches reach (inv_start (R.started src start received))
  have exLast := execution_suffix ms last later ex (before.trans sub)
  have invLast := inv_reaches (newest_reached exLast) (inv_start (R.started src start received))
  have path : StepHeads.Path made last := by
    refine StepHeads.reaches_path (suffix_reaches (earlier := earlier) later last exLast ?_) inv
    exact List.suffix_of_suffix_length_le row.before before (Nat.succ_le_succ (Nat.le_of_lt after))
  obtain ⟨_, _, _, step⟩ := next_machine ms last later ex (before.trans sub)
    (Nat.lt_of_le_of_lt before.length_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) within.length_le))
  exact waiting_heads (held := held) inv invLast path allocated
    (fun {_} on old => called_live h free ex sub row trivial before after (running_of_stepAt step) on old)
    (StackOrder.targetsAt reached root refers) valid bound ((quiet x).trans bound) above
    (hz.imp_left fun ⟨mem, ne⟩ => ⟨mem, covers_lt above ne⟩)


/-- Validity can be read at an earlier point of the trace when the
binding is the same. -/
theorem valid_prefix {a b : History} {r : Root} (pre : a.toList <+: b.toList)
    (same : lastBind b r = lastBind a r) (valid : refValid b r = true) : refValid a r = true := by
  obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
  rw [same] at last
  have size : a.size ≤ b.size := by simpa using pre.length_le
  obtain ⟨extra, eq⟩ := pre
  simp only [refValid, refValidWith, same, last, List.all_eq_true, List.mem_filter, List.mem_range] at valid ⊢
  intro k hk
  have old := valid k ⟨Nat.lt_of_lt_of_le hk.1 size, hk.2⟩
  have get : b[k]? = a[k]? := by
    rw [← Array.getElem?_toList, ← Array.getElem?_toList, ← eq, List.getElem?_append_left (by simpa using hk.1)]
  rw [get] at old
  exact old

/-- With no wait the last machine is internal to the step. Split at the
end of the argument row, before the host begins writing. -/
theorem host_machine_heads {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {now : Machine SourcePt} (within : (now :: prior) <:+ ms)
    {act : ActId} {made last : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt} {v : Held} {values : List Held}
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (given : HostGives R src made g strand store fn args writes params v values)
    (ok : HostWrote (now :: prior) s made earlier g strand store events fn args waits dest writes next v values last)
    {x : String} {held : Held} (root : made.store.root? (.binding act x) = some held)
    (valid : refValid last.trace (.binding act x) = true) : HeadsKept made.store last.store held := by
  have sub := (List.suffix_cons now prior).trans within
  have quiet := host_quiet h free ex sub row given ok
  cases waits with
  | true =>
    simp only [HostWrote, ↓reduceIte, List.tail_cons] at ok
    obtain ⟨before, later, _, _, priorEnd, lt, _⟩ := ok
    exact delayed_heads h free ex within row (later := before :: later) priorEnd (Nat.lt_succ_of_lt lt) root valid
  | false =>
    simp only [HostWrote, Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨_, _, run⟩ := ok
    have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
    have reached := (h.runsAt free reach).owned.1
    have inv := inv_reaches reach (inv_start (R.started src start received))
    have allocated := inv.acts act (inv.bound act x (by rw [root]; rfl))
    have rel := (FrameStep.Rel.refl (s := s) inv).row (y := s) row.row
    have path := StepHeads.Path.of_rel rel
    have wrote := immediate_writes ((Machine.afterRow_record _ _ _ _).trans inv.record) run
    obtain ⟨es, trace, _⟩ := wrote.logs
    have calls : (Control.host fn args false dest writes next).Calls := trivial
    have first := row_unbound (R := w.realized src env start received) (u := store) reached s
      (calls_bind_none calls row.row) act
    have mid := valid_prefix ⟨es, trace.symm⟩ ((quiet x).trans (first x).symm) valid
    intro z d above hz
    have refers := held_targets (h := held) (z := z) (List.mem_append.mpr (hz.imp_left And.left))
    obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAt reached _ _ _ root refers
    have old : i < (made.afterRow s store events).trace.size := by
      exact OtherSteps.last_below ((first x).trans bound)
    refine RowKept.SameHead.trans ?_ (host_heads (h := held) wrote valid ((quiet x).trans bound) old z d above hz)
    refine waiting_heads (held := held) inv rel.now path allocated (fun {_} _ present => ?_)
      (StackOrder.targetsAt reached root refers) mid bound ((first x).trans bound) above
      (hz.imp_left fun ⟨mem, ne⟩ => ⟨mem, covers_lt above ne⟩)
    change _ ∈ (made.afterRow s store events).store.acts
    rw [Machine.afterRow_store, RowFormedStep.row_acts row.row]
    exact present

open DescribeProof.Formed StateProof.Extend

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

/-- Every return preserves the heads above the caller's surviving
reference. Only a place covered by the row needs the machine comparison. -/
theorem return_heads (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (calls : ∀ n ∈ ms, n.CallsOrLaunch (R.code src))
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop} (ended : R.CallEnded src s act ms p q a a1 args a2)
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 { a2 with history := view } params result)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true) :
    HeadsKept a1.store a2.store held := by
  obtain ⟨now, prior, made, earlier, g, strand, store, events, c, atEnd, passedArgs, within, row, rfl, rfl,
    ends, given, leaves⟩ := ended
  have sub := (List.suffix_cons now prior).trans within
  have know := FormalsApart.runsKnown covered formed h.static
  cases ends with
  | body entry passed dests resume top rs ends _ =>
    change CalleeEnds R src prior s g.act earlier top rs atEnd at ends
    have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
    rw [← Others.read_ready (h.runsAt free reach).toLandsAt row.ready, row.own] at ends
    obtain ⟨_, acts, _⟩ := call_continues know h.accepts into state
    intro z d above hz
    exact body_heads (a2 := a2) (view := view) h free ex sub row ends (a := R.reading src made earlier s g) rfl taken
      (wellFormed_iff.1 (know.states _ _ state)) acts
      (call_operands h.reads into) admits covers returned leaves.1 (leaves.2 _ _ _ _ into state v admits covers)
      mem place holds valid1 valid2 above hz
  | host fn inputs waits dest writes next running result values found host wrote =>
    obtain rfl := Option.some.inj (row.running.symm.trans found)
    obtain ⟨_, acts, _⟩ := call_continues know h.accepts into state
    have history : a2.history = R.history src atEnd.trace := leaves.1
    have still : refValid atEnd.trace (.binding act root) = true := by
      rw [← (h.validity atEnd.trace _).1, ← history]
      exact valid2
    intro z d above hz
    by_cases over : ∃ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store, x.2.covers d = true
    · obtain ⟨x, hx, cover⟩ := over
      have written := leaves.2 _ _ _ _ into state v admits covers
      rw [get_below (written x hx) cover]
      have hz' : z ∈ heldPlaces held ++ held.support.places := List.mem_append.mpr (hz.imp_left And.left)
      obtain ⟨before_, _, heads⟩ := binding_before h.laws taken (wellFormed_iff.1 (know.states _ _ state))
        acts (call_operands h.reads into) ⟨v, admits, covers⟩ mem place holds (held_targets hz') valid1
      exact (heads z hz' d above).symm.trans
        (host_machine_heads h free ex within row host wrote (held := held) before_ still z d above hz)
    · exact head_unwritten returned fun x hx => Bool.eq_false_iff.2 fun cover => over ⟨x, hx, cover⟩
  | joined =>
    have mem : made ∈ ms := (row.before.trans sub).subset List.mem_cons_self
    have phase := ClauseReads.ready_sourcePhase (calls made mem) row.ready
    exact unwritten_heads returned (ClauseReads.joined_passes_none h.reads phase into row.row)
  | inPlace _ _ _ _ _ _ _ _ _ _ _ owned =>
    have call := ClauseReads.continuation_formed know.formed into state
    have argsAt := given _ _ _ _ into state v admits covers
    exact unwritten_heads returned (InPlaceCalls.refs_none (Bool.and_eq_true_iff.1 call).1 argsAt owned)

end Kernel.WaysKept
