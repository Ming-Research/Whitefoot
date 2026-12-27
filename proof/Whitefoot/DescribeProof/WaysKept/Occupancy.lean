import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
import Whitefoot.DescribeProof.WaysKept.KeptFits
import Whitefoot.DescribeProof.WaysKept.Returns
import Whitefoot.DescribeProof.WaysKept.Written

/-!
# Occupancy of a caller's targets through a call (#2136)

The two stores after argument evaluation can differ at an empty result
destination [OP-12]. A passed reference reaches no such destination.
Thus at every target under a passed argument the callee begins with the
same value as the arrival. If a reference of the caller to that target
survives, the callee leaves it occupied [REF-2].
-/

namespace Kernel.WaysKept

open DescribeProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- This uses the history of the caller's binding, even when the callee
does not read the passed reference in a clause. -/
theorem body_occupied (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier k rs atEnd)
    {root : String} {held : Held} {ts : List Place} (bound : made.store.root? (.binding act root) = some held)
    (refers : held.targets = some ts) (valid : refValid atEnd.trace (.binding act root) = true)
    {before : Store} (agrees : ∀ p, (∀ d ∈ dests, store.get? d = none → d.overlaps p = false) →
      before.get? p = store.get? p)
    {name : String} {v : Held} {us : List Place} (given : (name, v) ∈ passed) (ht : v.targets = some us)
    {p q : Place} (target : p ∈ us) (over : p.covers q = true) (mem : q ∈ ts) (present : before.holds q = true) :
    ∃ a, atEnd.store.get? q = some (.owned a) := by
  have quiet := (quiet_through_return h free ex (List.suffix_cons m prior) row ends).1
  obtain ⟨under, n, later, below, callers, returns, after, frames, waits⟩ := ends.returns
  have reach₀ := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  have reachₙ := newest_reached (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior)))
  have same : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro k l there g' now eq
    rw [ClauseReads.ready_own h free
      (newest_reached (execution_suffix _ k l ex (there.trans (List.suffix_cons m prior)))) now,
      ClauseReads.ready_own h free reach₀ row.ready, eq]
  have own : g.act = act := (ClauseReads.ready_own h free reach₀ row.ready).symm.trans row.own
  obtain ⟨n₁, step, path⟩ := callee_path ex row returns after frames (waits.trans own.symm) same
  obtain ⟨owned₀, run₀⟩ := Others.owned_reached h free reach₀
  have owned₁ := (Others.owned_reached h free (reach₀.tail (s := .strand s) step)).1
  have ownedₙ := (Others.owned_reached h free reachₙ).1
  have from_ : (w.realized src env start received).StepFrom made s strand n₁ :=
    ⟨owned₀, run₀.agree, row.running, step, run₀.share, run₀, owned₁.2.2.2.2⟩
  obtain ⟨_, st₀, found₀, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found₀)
  obtain ⟨liveₙ, stₙ, foundₙ, _, pendingₙ, modeₙ, restₙ, stackₙ⟩ := returns.ready
  obtain rfl := Option.some.inj (returns.running.symm.trans foundₙ)
  obtain ⟨storeₙ, evsₙ, resₙ, rfl⟩ := returns.row
  obtain ⟨fn, j, b, node, e, fa, ws, cb, _, point, caller, atNode, last, called, _, body, _⟩ :=
    ClauseReads.call_sides h owned₀ run₀ (SharesKept.running_of from_ pending mode stack) stack row.row
  have began := CallWrites.callee_act from_ pending mode stack row.row point caller atNode last called path ownedₙ
    returns.running frames (waits.trans own.symm)
  obtain ⟨_, begun, checked, clear⟩ :=
    CallWrites.call_checked from_ pending mode stack row.row point caller atNode last called body
  obtain ⟨_, _, param, _, copy⟩ := passed_reference begun checked given ht
  have sameAt := agrees p fun d hd gone => (clear param copy ht).1 d hd gone p target
  have present₀ : store.holds q = true := by
    unfold Store.holds
    rw [← get_below sameAt over]
    exact present
  obtain ⟨i, _, recorded, _⟩ := ExitHistory.recordedAt owned₀ _ _ _ bound refers
  have first := FrameStep.stepAt_rel (src := .strand s)
    (FrameStep.inv_reaches reach₀ (FrameStep.inv_start (R.started src start received))) step
  have grew : made.trace.size ≤ n₁.trace.size := by simpa using first.trace.length_le
  rw [Machine.afterRow_store]
  exact occupied_under begun checked (h.tails cb (List.mem_of_getElem? body)) path ownedₙ
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩ resₙ began given ht target over present₀
    valid ((quiet root).trans recorded) (Nat.lt_of_lt_of_le (OtherSteps.last_below recorded) grew) mem

/-- A covered target takes its value from the callee's store. At an
uncovered target the row may still write a descendant, but the head
there is the same, hence it still holds an owned value. -/
theorem returned_present {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {a a' : ArrivalAt σ} {params sent : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (wf : StateProof.Extend.WF st) (formed : info.formedIn st = true)
    (returned : CallReturned σ st info v a a' params result) (args : ReturnArgs σ st info v sent)
    {t : Store} (written : ∀ x ∈ callPlaces σ st info v a.store, a'.store.get? x.2 = t.get? x.2)
    {q : Place} (kept : ∀ e ∈ sent, ∀ p ∈ heldPlaces e.held, p.covers q = true →
      a.store.holds q = true → ∃ u, t.get? q = some (.owned u))
    (present : (ownedAt a.store q).isSome = true) : (ownedAt a'.store q).isSome = true := by
  by_cases covered : ∃ x ∈ callPlaces σ st info v a.store, x.2.covers q = true
  · obtain ⟨⟨name, z⟩, hz, over⟩ := covered
    obtain ⟨e, he, _, _, p, hp, above⟩ := written_argument wf formed args hz
    have holds : a.store.holds q = true := by
      unfold Store.holds
      cases here : a.store.get? q with
      | some => rfl
      | none => simp [ownedAt, here] at present
    obtain ⟨u, atEnd⟩ := kept e he p hp (ov_covers_trans above over) holds
    unfold ownedAt
    rw [get_below (written _ hz) over, atEnd]
    rfl
  · have same := head_eq (head_unwritten (d := q) returned fun x hx =>
      Bool.eq_false_iff.mpr fun above => covered ⟨x, hx, above⟩)
    simpa only [Option.isSome_map, present] using congrArg Option.isSome same

end Kernel.WaysKept
