module

import all Init.Data.Repr
public import Whitefoot.DescribeProof.Forms.RootsApart
public import Whitefoot.DescribeProof.WaysKept.CallActs
public import Whitefoot.DescribeProof.Forms.Eaten
public import Whitefoot.DescribeProof.Forms.Leaving
public import Whitefoot.DescribeProof.Forms.Returning.Later
public import Whitefoot.DescribeProof.Forms.Returning.Releasing
public import Whitefoot.DescribeProof.FirstReads
public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.DescribeProof.Forms.Returning.Successor
public import Whitefoot.DescribeProof.InPlaceExit
public import Whitefoot.DescribeProof.InPlaceBinding

/-!
# The edge selected by a returned operation (#2192)

An operation that supplies the sole result either ends the activation
or passes the result to the row for cleanup, a join or atomic completion.
Only a release adds consumption acts before the scope ends.
-/

@[expose] public section


namespace Kernel.FormsProof

/-- The slot of a function's first result, spelled as the rows build it. -/
theorem return_slot_name : (toString "ret" ++ toString (0 : Nat)) = "ret0" := by decide

theorem return_slot_reserved (pos : SPos) : ¬ OpenName (hiddenName s!"ret{0}" pos) := by
  show ¬ OpenName (hiddenName (toString "ret" ++ toString (0 : Nat)) pos)
  rw [return_slot_name]
  exact hidden_reserved (w := "#ret") (by decide +kernel) (by decide +kernel) pos

/-- What a return's row does once it has the values `hs`. -/
def returningRow (prm : RowParams) (src : Source) (fn : SourceFn) (pt : SourcePt) (act : ActId) (s : Tree)
    (hs : List Held) : Row SourcePt :=
  if hs.length != ((List.range fn.results.length).map (returnedSlot act pt.pos)).length then
    .outside "a return of another number of values than its function declares"
  else routeReturn fn.body pt.pos
    (fun ph => writeAll (((List.range fn.results.length).map (returnedSlot act pt.pos)).zip hs)
      ((if pt.phase == 1 then
          edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase (takenNames prm src pt.fn s pt.pos)
        else edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase []) (some ((pt.pos, ph), []))))
    (fun ph => writeAll (((List.range fn.results.length).map (returnedSlot act pt.pos)).zip hs)
      (.finish (.goto { pt with phase := ph })))
    (if (prm.release pt act (returnScope posInfo fn s pt.pos pt.phase
        (takenAt prm src pt.fn fn.body s pt.pos pt.phase))).isEmpty then
      match ownedAll hs with
      | some vs => .finish (.ret vs)
      | none => .outside whyReturnRef
    else
      writeAll (((List.range fn.results.length).map (returnedSlot act pt.pos)).zip hs)
        (.finish (.scopeExit (returnScope posInfo fn s pt.pos pt.phase
            (takenAt prm src pt.fn fn.body s pt.pos pt.phase))
          (prm.release pt act (returnScope posInfo fn s pt.pos pt.phase
            (takenAt prm src pt.fn fn.body s pt.pos pt.phase))) { pt with phase := 4 })))

end Kernel.FormsProof

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof
open _root_.Kernel.DescribeProof.Formed (early0)

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
  {src : Source} {fn : SourceFn} {pt : SourcePt} {stmt expr : Tree}
  {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ}

/-- The symbolic routing test uses a fixed activation. The list of
released roots, and hence its emptiness, is independent of that choice. -/
private theorem release_empty (each : ReleasesEach prm) (pt : SourcePt) (act : ActId) (gone : List String) :
    (prm.release pt act gone).isEmpty = (prm.release pt ([], 0) gone).isEmpty := by
  have same := congrArg List.isEmpty (each.places pt act gone)
  have other := congrArg List.isEmpty (each.places pt ([], 0) gone)
  have mapped : ∀ {α β : Type} (g : α → β) (xs : List α), (xs.map g).isEmpty = xs.isEmpty := by
    intro α β g xs
    cases xs <;> rfl
  simp only [mapped] at same other
  exact same.trans other.symm

private theorem single_count {act : ActId} {pos : SPos} {v : Owned} {n : Nat}
    (count : ¬ ([Held.owned v].length != ((List.range n).map (returnedSlot act pos)).length) = true) :
    n = 1 := by
  rw [List.length_map, List.length_range, bne_iff_ne] at count
  exact (Classical.byContradiction count).symm

/-- A single result which continues through cleanup, waiting or atomic
completion has actually been written. Slot agreement alone would also
accept an absent value. For a failed propagation `v` is the enclosing error. -/
theorem deferred_delivery {act : ActId} {reach : StrandReach} {u store : Store}
    {own events : List RowEvent} {v : Owned} {ctl : Control SourcePt}
    (each : ReleasesEach prm) (named : pt.fn = fn.name) (plain : reach.redirect = []) (phase : pt.phase = 0)
    (later : ∀ rs, ctl ≠ .ret rs)
    (ran : execRow reach (returningRow prm src fn pt act stmt [.owned v]) u own = .ok store events ctl) :
    let slot := returnedSlot act pt.pos 0
    let scope := returnScope posInfo fn stmt pt.pos pt.phase []
    ∃ p, leavesVia prm fn stmt pt (takenAt prm src fn.name fn.body stmt pt.pos pt.phase) = some p ∧
      u.put slot (some (.owned v)) = some store ∧
      events = own ++ [.access { kind := .write, place := slot } none] ∧
      (p = 4 → ctl = .scopeExit scope (prm.release pt act scope) { pt with phase := 4 }) ∧
      (p = 14 → ctl = .goto { pt with phase := 14 }) := by
  intro slot scope
  have write : ∀ c : Control SourcePt,
      execRow reach (.write slot (.owned v) (.finish c)) u own = .ok store events ctl →
      u.put slot (some (.owned v)) = some store ∧
      events = own ++ [.access { kind := .write, place := slot } none] ∧ ctl = c := by
    intro c row
    rw [execRow] at row
    dsimp only at row
    split at row
    · rename_i written _ put
      change u.put ((returnedSlot act pt.pos 0).redirectBy reach.redirect) (some (.owned v)) = some written at put
      rw [plain] at put
      rw [execRow] at row
      cases row
      refine ⟨put, ?_, rfl⟩
      change own ++ RowEvent.ofWrite { kind := .write, place := slot.redirectBy reach.redirect }
        (slot.redirectBy reach.redirect) (.owned v) = _
      rw [plain]
      rfl
    · cases row
  unfold returningRow at ran
  split at ran
  · rw [execRow] at ran
    cases ran
  next count =>
    have one : fn.results.length = 1 := single_count count
    have single : ((List.range 1).map (returnedSlot act pt.pos)).zip [Held.owned v] =
        [(returnedSlot act pt.pos 0, .owned v)] := rfl
    rw [one, single, routeReturn] at ran
    split at ran
    · rename_i atomic
      refine ⟨12, by simp only [leavesVia, phase, routeReturn, atomic, ↓reduceIte], ?_⟩
      rw [ite_eq_right (by simp [phase])] at ran
      unfold edge at ran
      simp only [Option.map_some] at ran
      cases dest : throughCompletion fn.body pt.pos pt.phase ((pt.pos, 12), []) with
      | mk point passed =>
        obtain ⟨pos, ph⟩ := point
        rw [dest] at ran
        dsimp only at ran
        split at ran <;> obtain ⟨put, log, _⟩ := write _ ran <;>
          exact ⟨put, log, (fun h => nomatch h), fun h => nomatch h⟩
    · rename_i atomic
      split at ran
      · rename_i starts
        obtain ⟨put, log, dest⟩ := write _ ran
        exact ⟨14, by simp only [leavesVia, phase, routeReturn, atomic, starts, Bool.false_eq_true, ↓reduceIte],
          put, log, (fun h => nomatch h), fun _ => dest⟩
      · rename_i starts
        split at ran
        · change execRow reach (.finish (.ret [v])) u own = .ok store events ctl at ran
          rw [execRow] at ran
          cases ran
          exact False.elim (later _ rfl)
        · rename_i release
          obtain ⟨put, log, dest⟩ := write _ ran
          have empty : takenAt prm src pt.fn fn.body stmt pt.pos pt.phase = [] := by simp [takenAt, phase]
          rw [empty] at dest
          refine ⟨4, ?_, put, log, fun _ => dest, fun h => nomatch h⟩
          rw [release_empty each pt act, named, phase] at release
          simp only [leavesVia, phase, routeReturn, atomic, starts, release, Bool.false_eq_true, ↓reduceIte]

/-- Specialize the write to the edge selected by the caller. The ordinary
result starts with equal stores. The error construction may already have
a symbolic temporary in the exception list. -/
theorem deferred_delivery_at {act : ActId} {reach : StrandReach} {u store symbolic : Store}
    {own events : List RowEvent} {v : Owned} {ctl : Control SourcePt} {aside : List String} {p : Nat}
    (each : ReleasesEach prm) (named : pt.fn = fn.name) (plain : reach.redirect = []) (phase : pt.phase = 0)
    (later : ∀ rs, ctl ≠ .ret rs)
    (ran : execRow reach (returningRow prm src fn pt act stmt [.owned v]) u own = .ok store events ctl)
    (via : leavesVia prm fn stmt pt (takenAt prm src fn.name fn.body stmt pt.pos pt.phase) = some p)
    (before : FormsProof.Beside act aside symbolic u) :
    let scope := returnScope posInfo fn stmt pt.pos pt.phase []
    FormsProof.Beside act (hiddenName s!"ret{0}" pt.pos :: aside) symbolic store ∧
      events = own ++ [.access { kind := .write, place := returnedSlot act pt.pos 0 } none] ∧
      (p = 4 → ctl = .scopeExit scope (prm.release pt act scope) { pt with phase := 4 }) ∧
      (p = 14 → ctl = .goto { pt with phase := 14 }) := by
  intro scope
  obtain ⟨q, route, put, log, cleanup, wait⟩ := deferred_delivery each named plain phase later ran
  have eq := Option.some.inj (route.symm.trans via)
  subst q
  refine ⟨?_, log, cleanup, wait⟩
  have kept : FormsProof.Beside act (hiddenName s!"ret{0}" pt.pos :: aside) symbolic u :=
    sameOn_fewer before fun _ away x hx => away x (List.mem_cons_of_mem _ hx)
  exact kept.trans (sameOn_fewer (sameOn_put put) fun _ away => away _ List.mem_cons_self)

/-- The exact write gives slot presence independently of slotsAgree. -/
theorem deferred_written {act : ActId} {reach : StrandReach} {u store : Store}
    {own events : List RowEvent} {v : Owned} {ctl : Control SourcePt}
    (each : ReleasesEach prm) (named : pt.fn = fn.name) (plain : reach.redirect = []) (phase : pt.phase = 0)
    (later : ∀ rs, ctl ≠ .ret rs)
    (ran : execRow reach (returningRow prm src fn pt act stmt [.owned v]) u own = .ok store events ctl) :
    (∃ p, leavesVia prm fn stmt pt (takenAt prm src fn.name fn.body stmt pt.pos pt.phase) = some p) ∧
      store.get? (returnedSlot act pt.pos 0) = some (.owned v) := by
  obtain ⟨p, via, put, _⟩ := deferred_delivery each named plain phase later ran
  exact ⟨⟨p, via⟩, StateProof.get?_put_self (p := returnedSlot act pt.pos 0) put⟩

/-- Every release from a source binding misses a reserved slot. The
concrete activation matters for the places, even though the names are
selected using the symbolic activation. -/
theorem reserved_after_release (each : ReleasesEach prm) (at_ : SourcePt) (act : ActId)
    {gone : List String} (names : NamesOf OpenName gone) {name : String} (reserved : ¬ OpenName name)
    (store : Store) :
    (store.emptied ((prm.release at_ act gone).map (·.1))).get? (Place.binding act name) =
      store.get? (Place.binding act name) := by
  rw [each.places]
  apply emptied_apart
  intro p mem
  obtain ⟨x, released, rfl⟩ := List.mem_map.1 mem
  obtain ⟨_, walks⟩ := each at_
  rw [releasedRoots_filter walks] at released
  apply ov_overlaps_of_root
  intro eq
  exact reserved ((Root.binding.inj eq).2 ▸ names x (List.mem_filter.1 released).1)

/-- At phase zero the ordinary cleanup and the edge to atomic completion
release only source bindings. The child wait issues no releases. -/
private theorem deferred_scope {act : ActId} {v : Owned}
    (names : FnNames fn) (phase : pt.phase = 0) :
    RowFinishes (fun c => ∀ gone rel q, c = .scopeExit gone rel q →
      NamesOf OpenName gone ∧ ∃ at_, rel = prm.release at_ act gone)
      (returningRow prm src fn pt act stmt [.owned v]) := by
  unfold returningRow routeReturn
  split
  · exact .outside _
  split
  · apply RowFinishes.of_writeAll
    rw [ite_eq_right (by simp [phase])]
    unfold edge
    simp only [Option.map_some]
    cases dest : throughCompletion fn.body pt.pos pt.phase ((pt.pos, 12), []) with
    | mk point passed =>
      obtain ⟨pos, ph⟩ := point
      dsimp only
      split
      · exact .finish _ (fun _ _ _ eq => nomatch eq)
      · refine .finish _ ?_
        intro gone rel q eq
        cases eq
        refine ⟨fun x mem => ?_, _, rfl⟩
        exact (SourceNames.leaving_source names x mem).resolve_left List.not_mem_nil
  · split
    · exact RowFinishes.of_writeAll (.finish _ (fun _ _ _ eq => nomatch eq))
    · split
      · exact .finish _ (fun _ _ _ eq => nomatch eq)
      · apply RowFinishes.of_writeAll
        refine .finish _ ?_
        intro gone rel q eq
        cases eq
        refine ⟨fun x mem => ?_, pt, rfl⟩
        have empty : takenAt prm src pt.fn fn.body stmt pt.pos pt.phase = [] := by simp [takenAt, phase]
        rw [empty, phase] at mem
        simp only [returnScope, List.nil_append] at mem
        exact SourceNames.pointScope_plain names pt.pos 0 x (List.mem_filter.1 mem).1

/-- Compare the populated slot after the releases of the actual control.
The store equality supplied by the step is independent of the call edge. -/
theorem deferred_after_releases {act : ActId} {reach : StrandReach} {u store : Store}
    {own events : List RowEvent} {v : Owned} {ctl : Control SourcePt}
    (each : ReleasesEach prm) (names : FnNames fn) (named : pt.fn = fn.name)
    (plain : reach.redirect = []) (phase : pt.phase = 0) (later : ∀ rs, ctl ≠ .ret rs)
    (ran : execRow reach (returningRow prm src fn pt act stmt [.owned v]) u own = .ok store events ctl) :
    (storeAfterReleases store ctl).get? (returnedSlot act pt.pos 0) = some (.owned v) := by
  have written := (deferred_written each named plain phase later ran).2
  have scope := own_execRow_finishes reach (deferred_scope names phase) ran
  cases ctl <;> try exact written
  case scopeExit gone rel q =>
    obtain ⟨open_, at_, rfl⟩ := scope gone rel q rfl
    exact (reserved_after_release each at_ act open_ (name := hiddenName s!"ret{0}" pt.pos)
      (return_slot_reserved pt.pos) store).trans written

/-- The saved value is still present at the ready frame. The intermediate
machine may have work pending, so compare its emptied store. -/
theorem deferred_at_ready {R : Reader} {w : Witness R} {permits : HostPermits} {source : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits source env start received)
    (free : RaceFreeRuns (R.started source start received) env)
    {m made n : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (ex : Execution (R.started source start received) env (m :: prior))
    {s : StrandId} {f g : Frame SourcePt} {strand st : Strand SourcePt}
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {store u : Store} {events own : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R source prior s f.readAct made earlier g strand store events ctl)
    {s0 : Tree} {initial : State (R.setting source)} {inputs : SValuation → Prop}
    (here : Here R source made earlier s g strand fn s0 initial inputs)
    {roots : List String} {dst : SourcePt} (leads : Leads [] roots dst ctl)
    (sub : (n :: made :: earlier) <:+ (m :: prior))
    (step : stepBy (R.started source start received) env made s = some n)
    (found : n.strand? s = some st)
    (phase : g.point.phase = 0) {v : Owned}
    (ran : execRow strand.reach
      (returningRow (R.params source) (R.source source) fn g.point g.readAct stmt [.owned v]) u own =
        .ok store events ctl) :
    f.point = dst ∧ m.store.get? (returnedSlot f.readAct g.point.pos 0) = some (.owned v) := by
  obtain ⟨point, same⟩ := operation_slots_since h free ex ready arrives row leads sub step found
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  have recording := ExitHistory.recording (h.runsAt free reach).source
  have after := leads.store (R := R) (src := source) recording row.ready row.running here.reach_plain
    row.row ((stepBy_started (R.started source start received) env made s).trans step) found
  have later : ∀ rs, ctl ≠ .ret rs := by
    rcases leads with ⟨rfl | rfl, _⟩ | ⟨_, rfl⟩ <;> intro rs <;> nofun
  refine ⟨point, (same (hiddenName s!"ret{0}" g.point.pos)).trans ?_⟩
  rw [after]
  exact deferred_after_releases h.reads.places.releases (h.contexts.names.source _ here.mem)
    here.named here.reach_plain phase later ran

/-- The one returned value has no field projection. The same valuation
that takes the remaining acts must account for every exit at this site.
The stored value is required even if the table has no matching exit. -/
theorem SlotsAfterLeaves.returned {R : Reader} {source : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {w : Owned}
    {S : State (R.setting source)} {b : ArrivalAt (R.setting source)} {out : SValuation → Prop}
    {taken : List (Act (R.setting source))}
    (laws : StateLaws (R.setting source)) (wf : S.WellFormed = true) (formed : S.actsFormed taken = true)
    (found : (R.source source).fn? f.point.fn = some fn) (one : fn.results.length = 1)
    (late : [4, 9, 12, 13, 14].contains f.point.phase = true)
    (begins : FirstReads.Begins (fun r => r ≠ .binding f.readAct (hiddenName "result" f.point.pos))
      (Code.rowAt (R.code source) f.point f.act))
    (written : m.store.get? (returnedSlot f.readAct f.point.pos 0) = some (.owned w))
    (values : ∀ y ∈ (R.symbolic source).exits, y.point.fn = f.point.fn → y.point.pos = f.point.pos →
      ∀ v, out v → contentIn (evalAll (R.setting source) v S) (S.canon y.value) = some (.owned w)) :
    SlotsAfterLeaves R source m prior s f S taken b out := by
  intro last vs steps v admitted _
  obtain ⟨u, held, keeps⟩ := StateProof.Identities.acts_keep laws steps wf formed v admitted
  have more := Grows.acts laws wf formed
  have final := more.trans (Grows.measures laws more.two)
  have low : f.point.phase < 17 := by
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at late
    omega
  have slot : (R.reading source m prior s f).store.get? (Place.binding f.readAct
      (hiddenName s!"ret{0}" f.point.pos)) = some (.owned w) := written
  unfold hiddenSlots
  dsimp only
  rw [ite_eq_left late, found]
  simp only [Option.map_some, Option.getD_some, Option.bind_some, one]
  unfold slotsAgree
  refine List.all_eq_true.2 fun z mem => ?_
  rcases List.mem_append.1 mem with mem | listed
  · rcases List.mem_append.1 mem with result | mem
    · exfalso
      apply List.ne_nil_of_mem result
      generalize Code.rowAt (R.code source) f.point f.act = row at begins ⊢
      cases row <;> first | rfl | exact ite_eq_right fun e => begins (congrArg Place.root e)
    obtain ⟨y, inside, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨there, near⟩ := List.mem_filter.1 inside
    obtain ⟨name, pos⟩ := Bool.and_eq_true_iff.1 near
    obtain ⟨i, lt, rfl⟩ := List.mem_map.1 mem
    have below := List.mem_range.1 lt
    have zero : i = 0 := by omega
    subst i
    have value := final.holds keeps (values y there (beq_iff_eq.1 name) (beq_iff_eq.1 pos) u held)
    simp only [↓reduceIte, slot, value, held_itself]
  · split at listed
    · split at listed
      · rw [ite_eq_right (by omega), show f.point.phase - 20 = 0 by omega] at listed
        simp at listed
      · cases listed
    · cases listed

/-- A call in the original statement cannot go directly to the join
successor at phase 9. Waiting first saves the result at phase 14. -/
theorem deferred_phase {p : Nat} {taken : List String} (phase : pt.phase = 0)
    (via : leavesVia prm fn stmt pt taken = some p) :
    p = 4 ∨ p = 12 ∨ p = 14 := by
  simp only [leavesVia, phase, routeReturn] at via
  split at via
  · exact .inr (.inl (Option.some.inj via).symm)
  split at via
  · exact .inr (.inr (Option.some.inj via).symm)
  split at via
  · cases via
  · exact .inl (Option.some.inj via).symm

/-- Use the exact destination of the retained call edge. Both the
ordinary result and the enclosing error are compared after releases.
The first read condition is the one supplied by return_begins. -/
theorem deferred_slots {R : Reader} {w : Witness R} {permits : HostPermits} {source : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits source env start received)
    (free : RaceFreeRuns (R.started source start received) env)
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (ex : Execution (R.started source start received) env (m :: prior))
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt}
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {store u : Store} {events priorEvents : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R source prior s f.readAct made earlier g strand store events ctl)
    {s0 : Tree} {initial : State (R.setting source)} {inputs : SValuation → Prop}
    (here : Here R source made earlier s g strand fn s0 initial inputs)
    (phase : g.point.phase = 0) {v : Owned} {p k : Nat}
    (via : leavesVia (R.params source) fn s0.stmt g.point
      (takenAt (R.params source) (R.source source) fn.name fn.body s0.stmt g.point.pos g.point.phase) = some p)
    (ran : execRow strand.reach
      (returningRow (R.params source) (R.source source) fn g.point g.readAct s0.stmt [.owned v]) u priorEvents =
        .ok store events ctl)
    {ed d : SymEdge (R.setting source)} {before : List (Act (R.setting source))}
    {c : SymCall (R.setting source)}
    (built : ed ∈ mkEdge fn g.point [] k (some ((g.point.pos, p), [])) before (some c) [])
    (dst : d.dst = ed.dst)
    {S : State (R.setting source)} {a b : ArrivalAt (R.setting source)} {args out : SValuation → Prop}
    {first taken : List (Act (R.setting source))} {own extra roots aside : List String}
    (going : GoingFrom R source made earlier s g S args (some a) strand.reach d store events ctl
      first own extra roots aside b out)
    (wf : (S.applyAll first).WellFormed = true) (formed : (S.applyAll first).actsFormed taken = true)
    (values : ∀ y ∈ (R.symbolic source).exits, y.point.fn = g.point.fn → y.point.pos = g.point.pos →
      ∀ z, out z → contentIn (evalAll (R.setting source) z (S.applyAll first))
        ((S.applyAll first).canon y.value) = some (.owned v)) :
    SlotsAfterLeaves R source m prior s f (S.applyAll first) taken b out := by
  obtain ⟨n, sub, step, _⟩ := left_by (h.lands free ex) ex ready arrives row
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  have recording := ExitHistory.recording (h.runsAt free reach).source
  obtain ⟨_, _, found, _⟩ := end_step recording row.ready row.running here.reach_plain row.row step going
  obtain ⟨point, written⟩ := deferred_at_ready (roots := own ++ roots) h free ex ready arrives row here
    going.leads sub step found phase ran
  have one : fn.results.length = 1 := by
    unfold returningRow at ran
    split at ran
    · cases ran
    next count => exact single_count count
  have dest : f.point = { fn := g.point.fn, pos := g.point.pos, phase := p } := by
    simp only [mkEdge, Option.map_some, Formed.stays_here here.stands, Option.toList_some,
      List.map_cons, List.map_nil, List.mem_singleton] at built
    rw [point, dst, built]
  have name : f.point.fn = g.point.fn := by rw [dest]
  have pos : f.point.pos = g.point.pos := by rw [dest]
  have foundFn : (R.source source).fn? f.point.fn = some fn := by rw [name]; exact here.fn_
  have target : ReturnTarget f.point.phase := by
    rw [dest]
    rcases deferred_phase phase via with four | twelve | fourteen
    · exact .inl four
    · exact .inr (.inr (.inl twelve))
    · exact .inr (.inr (.inr fourteen))
  have begins := return_begins (pt := f.point) (s0 := s0) h.reads (by rw [dest]) foundFn here.mem
    (by rw [pos]; exact here.stands) target f.readAct
  have caller : f.point.caller = none := by rw [dest]
  have ownAct : f.readAct = f.act := (SourcePt.reading_plain caller).1 _
  refine SlotsAfterLeaves.returned (w := v) h.laws wf formed foundFn one (ReturnTarget.late target) ?_ ?_ ?_
  · rw [← ownAct]
    exact begins
  · rw [pos]
    exact written
  · rw [name, pos]
    exact values

def returnRest (σ : StateSetting) (prm : RowParams) (fn : SourceFn) (pt : SourcePt) (stmt : Tree)
    (phase : Nat) : List (Act σ) :=
  if phase == 4 then
    (releasedRoots prm pt (returnScope posInfo fn stmt pt.pos pt.phase [])).map fun r =>
      .write r [] .consumed s!"{pt.pos}.{pt.phase} {s!"{r} released"}"
  else []

/-- The continuation has exactly the root names of the row's reading.
Argument consumption and the call can both change their versions. -/
theorem edge_has_root {R : Reader} {source : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {initial S : State (R.setting source)} {cut : ArrivalAt (R.setting source)}
    {inputs : SValuation → Prop} (accepts : R.Accepts source) (reads : R.Reads source)
    (laws : StateLaws (R.setting source))
    (state : R.stateAt source (SPt.of f.point) = some initial) (wf : initial.WellFormed = true)
    (origin : EdgeFrom R source m prior s f S cut inputs) (x : String) :
    FormsProof.HasRoot S x ↔ FormsProof.HasRoot initial x := by
  cases origin with
  | point _ _ found _ =>
    cases Option.some.inj (state.symm.trans found)
    exact Iff.rfl
  | called q before after info st _ _ _ _ _ _ into found _ _ _ _ _ =>
    have same := Option.some.inj (state.symm.trans found)
    subst st
    have args := WaysKept.call_operands reads into
    obtain ⟨_, formed, call⟩ := call_transfer accepts reads into state
    obtain ⟨_, _, ready, _, _⟩ := call_continues_of_reads accepts reads laws into state
    constructor
    · rintro ⟨r, mem, eq⟩
      obtain ⟨y, old, name⟩ := caller_roots laws args.rootless ready call r mem
      exact ⟨y, old, name.trans eq⟩
    · rintro ⟨r, mem, eq⟩
      obtain ⟨⟨y, ver⟩, kept, name⟩ := acts_roots laws wf formed args.operands.eating mem
      have now : ((callContinuation (R.setting source) (initial.applyAll before) info).rootVer y).isSome = true := by
        rw [ResultDeclaration.call_roots laws ready call]
        exact ExitProof.lookup_isSome_of_mem kept
      obtain ⟨z, lookup⟩ := Option.isSome_iff_exists.1 now
      exact ⟨(y, z), StateProof.mem_of_lookup _ lookup, name.trans eq⟩

/-- On the edge to phase 4 the machine ends the scope, but the state
still names its roots. Every release is therefore owed. Start at the
actual call continuation, after any acts constructing the error. -/
theorem deferred_consumptions {R : Reader} {source : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {t : Store} {events : List RowEvent}
    {S : State (R.setting source)} {inputs held : SValuation → Prop}
    {cut a : ArrivalAt (R.setting source)} {done : List (Act (R.setting source))}
    (writes : WritesTake R source env start m prior)
    {s0 : Tree} {initial : State (R.setting source)} {incoming : SValuation → Prop}
    (here : Here R source m prior s f strand fn s0 initial incoming)
    {w : Witness R} {permits : HostPermits} {received : start.Formed}
    (h : DescribePremises w permits source env start received)
    (free : RaceFreeRuns (R.started source start received) env)
    (reach : Reaches (R.started source start received) env (Machine.start (R.started source start received)) m)
    {u : Store} {priorEvents : List RowEvent} {v : Owned} {control : Control SourcePt}
    (phase : f.point.phase = 0) (later : ∀ rs, control ≠ .ret rs)
    (ran : execRow strand.reach (Code.rowAt (R.code source) f.point f.act) m.store [] = .ok t events control)
    (delivery : execRow strand.reach
      (returningRow (R.params source) (R.source source) fn f.point f.readAct stmt [.owned v]) u priorEvents =
        .ok t events control)
    (via : leavesVia (R.params source) fn stmt f.point
      (takenAt (R.params source) (R.source source) fn.name fn.body stmt f.point.pos f.point.phase) = some 4)
    (along : AlongFrom R source m prior s f S inputs (some cut) done a held)
    (before : ValidAs m s f.readAct priorEvents (S.applyAll done) a)
    {temps : List String} (compared : FormsProof.Beside f.readAct temps a.store u)
    (names : ∀ x, FormsProof.HasRoot (S.applyAll done) x ↔ x ∉ temps ∧ FormsProof.HasRoot S x)
    (places : ∀ r, a.place r = (R.reading source m prior s f).place r)
    (early : ∀ root, .leave root ∈ done → ∀ caller, (R.source source).fn? f.point.fn = some caller →
      ∀ pos, root ∉ rootsBefore caller pos)
    (leaves : ∀ pre root post, done = pre ++ .leave root :: post → (S.applyAll pre).formal? root = none)
    {d : SymEdge (R.setting source)} (dst : d.dst = { f.point with phase := 4 }) :
    let scope := returnScope posInfo fn stmt f.point.pos f.point.phase []
    let rel := (R.params source).release f.point f.readAct scope
    let aside := hiddenName s!"ret{0}" f.point.pos :: temps
    let acts := returnRest (R.setting source) (R.params source) fn f.point stmt 4
    d.acts = done ++ acts → FormsProof.OnEdge R source f S (done ++ acts) →
    (∀ x ∈ scope, FormsProof.HasRoot initial x) →
    ((atomicAround fn.body f.point.pos).isSome = false → ∀ next,
      R.stateAt source (SPt.of ⟨fn.name, f.point.pos, 4, none⟩) = some next →
      ∀ x ∈ scope, (next.rootVer x).isSome = true) →
    (∀ x ∈ temps, ¬ OpenName x) →
    ∃ b out, ActsTaken (R.setting source) (S.applyAll done) acts a b held out ∧
      b.store = a.store.emptied (rel.map Prod.fst) ∧
      GoingFrom R source m prior s f S inputs (some cut) strand.reach d t events control
        (done ++ acts) scope [] [] aside b out := by
  intro scope rel aside acts shape edge inScope stays away
  have absent : ¬ FormsProof.HasRoot initial (hiddenName s!"ret{0}" f.point.pos) := by
    rintro ⟨r, mem, eq⟩
    obtain ⟨wf, typed⟩ := (RootTypes.coded R source h.accepts h.reads h.laws here.mem).rows
      f.point here.named initial here.state here.caller
    exact (root_apart_at h.reads here.mem (typed_root_kind wf typed r mem)
      (.inr rfl)).2 f.point.pos (eq.trans (congrArg (hiddenName · f.point.pos) return_slot_name))
  have atCut := edge_has_root h.accepts h.reads h.laws here.state here.wellFormed along.edgeFrom
  have present : ∀ x ∈ scope, FormsProof.HasRoot (S.applyAll done) x := by
    intro x hx
    refine (names x).2 ⟨fun mem => away x mem ?_, (atCut x).2 (inScope x hx)⟩
    simp only [scope, returnScope, List.nil_append] at hx
    exact SourceNames.pointScope_plain (h.contexts.names.source _ here.mem)
      f.point.pos f.point.phase x (List.mem_filter.1 hx).1
  have each := h.reads.places.releases
  have plain := here.reach_plain
  have own : ∀ x ∈ scope, referentBinding x = none := by
    intro x mem
    simp only [scope, returnScope, List.nil_append] at mem
    exact (pointScope_own (params_own h.reads here.mem) f.point.pos f.point.phase x
      (List.mem_filter.1 mem).1).1
  have formed : ∀ acts after, (SPt.of f.point, some S, acts ++ after) ∈
      (R.symbolic source).transfers (R.derives source) → S.actsFormed acts = true := by
    intro acts after mem
    have all := transfers_formed R source h.accepts h.reads _ _ _ mem
    rw [actsFormed_append, Bool.and_eq_true] at all
    exact all.1
  obtain ⟨beside, log, cleanup, _⟩ :=
    deferred_delivery_at each here.named plain phase later delivery via compared
  have reserved : ¬ OpenName (hiddenName s!"ret{0}" f.point.pos) :=
    return_slot_reserved f.point.pos
  have valid := slot_write_valid_as (g := f) (strand := strand) h free reach ran reserved log before
  have apart : ∀ x ∈ aside, ¬ OpenName x ∧ ¬ FormsProof.HasRoot (S.applyAll done) x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | mem
    · exact ⟨reserved, fun has => absent ((atCut _).1 ((names _).1 has).2)⟩
    · exact ⟨away x mem, fun has => ((names x).1 has).1 mem⟩
  let ctl := Control.scopeExit scope rel { f.point with phase := 4 }
  have outside : (atomicAround fn.body f.point.pos).isSome = false := by
    apply Bool.eq_false_iff.2
    intro inside
    simp [leavesVia, phase, routeReturn, inside] at via
  have target : d.dst = ⟨fn.name, f.point.pos, 4, none⟩ := by
    rw [dst]
    show (⟨f.point.fn, f.point.pos, 4, f.point.caller⟩ : SourcePt) = _
    rw [here.named, here.caller]
  have actual : control = ctl := cleanup rfl
  rw [actual] at ran ⊢
  let last := S.applyAll (done ++ acts)
  have roots : ∀ x, FormsProof.HasRoot last x ↔ FormsProof.HasRoot (S.applyAll done) x := by
    intro x
    unfold last
    rw [State.applyAll_append]
    exact consumes_roots (fun r => s!"{f.point.pos}.{f.point.phase} {s!"{r} released"}") x
      (releasedRoots (R.params source) f.point scope) _
  have retained : ∀ x ∈ scope, FormsProof.HasRoot last x :=
    fun x hx => (roots x).2 (present x hx)
  have keeps : KeepsReferences (S.applyAll done) f.readAct t a.store := by
    intro r mem h there _
    exact (beside.root (.binding f.readAct r.1) fun x hx eq =>
      (apart x hx).2 ⟨r, mem, (Root.binding.inj eq).2⟩).trans there
  have noneEnded : endedIn last f.readAct (scope.map (Root.binding f.readAct)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro root mem
    obtain ⟨inside, away⟩ := mem_ended.1 mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 inside
    obtain ⟨y, hy, eq⟩ := retained x hx
    exact away y hy (by rw [eq])
  obtain ⟨walk, spec⟩ := each f.point
  have sub : ∀ x ∈ releasedRoots (R.params source) f.point scope, x ∈ scope := by
    rw [releasedRoots_filter spec]
    exact fun _ hx => (List.mem_filter.1 hx).1
  have owed := owed_each spec plain f.readAct scope
  have mapped : rel.map Prod.fst =
      (releasedRoots (R.params source) f.point scope).map (Place.binding f.readAct) :=
    each.places _ _ _
  obtain ⟨b, out, after, taken, placed, store, validAfter⟩ :=
    releases_taken_from writes here.ready here.at_ formed ran
      (fun r => s!"{f.point.pos}.{f.point.phase} {s!"{r} released"}")
      (releasedRoots (R.params source) f.point scope) (pre := []) along edge
      (by simpa only [List.append_nil] using valid) keeps
      (fun x hx => own x (sub x hx)) (fun x hx => by
        rw [places]
        exact reading_place (own x (sub x hx))) owed
  have noLeave : ∀ act ∈ acts, ∀ root, act = .leave root → False := by
    intro act mem root eq
    simp only [acts, returnRest, beq_self_eq_true, ↓reduceIte] at mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    cases eq
  refine ⟨b, out, taken, by rw [mapped]; exact store, {
    acts := by simp only [shape, List.map_nil, List.append_nil]
    early := fun root mem => ?_
    leaves := fun pre root post eq => ?_
    bound := fun _ h => by cases h
    extras := fun _ h => by cases h
    leads := .inr ⟨rel, by rw [dst, List.append_nil]⟩
    hidden := fun x hx => .inr ⟨by rw [shape]; exact retained x hx, fun next found =>
      stays outside next (by rw [← target]; exact found) x hx⟩
    along := after
    places := fun r => by rw [placed, places]
    left := ?_ }⟩
  · rcases List.mem_append.1 mem with prev | later
    · exact early root prev
    · exact (noLeave _ later root rfl).elim
  · obtain ⟨suffix, before⟩ := leave_before noLeave eq
    exact leaves pre root suffix before
  · have owedAt : leftOwed strand.reach (S.applyAll d.acts) f.readAct ctl =
        owedConsumes strand.reach [] rel := by
      rw [shape]
      change owedConsumes strand.reach (endedIn last f.readAct (scope.map (Root.binding f.readAct))) rel = _
      rw [noneEnded]
    rw [owedAt]
    refine ⟨validAfter, ?_, fun x hx => .inr ⟨(apart x hx).1, fun y hy eq =>
      (apart x hx).2 ((roots x).1 ⟨y, hy, eq⟩)⟩, fun _ _ impossible => nomatch impossible⟩
    rw [owed, consumed_places, store]
    exact beside_ended _ beside

theorem single_edge (phase : pt.phase = 0) (kind : stmt.prod = "return_stmt")
    (one : stmt.kids.filter (·.prod == "expr") = [expr])
    (decl : declaredCall? prm sp src fn.name expr = some dc) (inside : dc.endsRow = false)
    (nonempty : stmtEdges prm sp src fn pt stmt rd fuel ≠ []) :
    match leavesVia prm fn stmt pt (takenAt prm src fn.name fn.body stmt pt.pos pt.phase) with
    | none => ∃ e ∈ stmtEdges prm sp src fn pt stmt rd fuel, ∃ x c,
        e.exit = some x ∧ e.call = some c ∧ c.after = [] ∧ x.value = c.info.result
    | some p => ∃ (acts : List (Act σ)) (info : CallInfo σ), info.result = s!"{pt.pos}.0 {"result"}" ∧
        info.resultTy = dc.decl.resultTy ∧ stmtEdges prm sp src fn pt stmt rd fuel =
        mkEdge fn pt [] 0 (some ((pt.pos, p), [])) acts
          (some { info, after := returnRest σ prm fn pt stmt p, applies := dc.applies }) [] := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  obtain rfl : ph = 0 := phase
  have test : testKind? stmt = none := by simp [testKind?, valueForm?, kind]
  dsimp only
  cases via : leavesVia prm fn stmt ⟨name, pos, 0, caller⟩ (takenAt prm src fn.name fn.body stmt pos 0) with
  | none =>
    obtain ⟨e, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    refine ⟨e, mem, ?_⟩
    cases built : callInfoOf rd fuel dc (fun tag => s!"{pos}.{0} {tag}") s!"{pos}.0 {"result"}" s!"{pos}.0 {"call"}" with
    | none =>
      simp only [stmtEdges, early0, test, Option.getD_none, kind, one, decl, inside, via,
        Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.map_nil, List.isEmpty_nil, built] at mem
      cases mem
    | some pair =>
      obtain ⟨acts, info⟩ := pair
      simp only [stmtEdges, early0, test, Option.getD_none, kind, one, decl, inside, via,
        Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.map_nil, List.isEmpty_nil, built] at mem
      have result := (RootTypes.info_result built).1
      have same := List.mem_singleton.1 mem
      subst e
      exact ⟨_, _, rfl, rfl, rfl, result.symm⟩
  | some p =>
    cases built : callInfoOf rd fuel dc (fun tag => s!"{pos}.{0} {tag}") s!"{pos}.0 {"result"}" s!"{pos}.0 {"call"}" with
    | none =>
      apply False.elim
      apply nonempty
      simp only [stmtEdges, early0, test, Option.getD_none, kind, one, decl, inside, via,
        Bool.false_eq_true, ↓reduceIte, Option.toList_some, List.map_cons, List.map_nil,
        List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil, built, List.append_nil]
    | some pair =>
      obtain ⟨acts, info⟩ := pair
      refine ⟨acts, info, (RootTypes.info_result built).1, (RootTypes.info_result built).2, ?_⟩
      simp only [stmtEdges, early0, test, Option.getD_none, kind, one, decl, inside, via,
        Bool.false_eq_true, ↓reduceIte, Option.toList_some, List.map_cons, List.map_nil,
        List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil, built, List.append_nil, List.nil_append]
      <;> rfl

/-- Keep the actual destination chosen by completion and the leaves which
`mkEdge` appends to the continuation, on either continuing branch. -/
theorem continuing_call {k : Nat} {q : Arrival} {acts : List (Act σ)} {info : CallInfo σ}
    {after : List (Act σ)} {applies : Option String} :
    ∃ ed ∈ mkEdge fn pt [] k (some q) acts (some { info, after, applies }) [], ∃ c : SymCall σ,
      ed.call = some c ∧ c.info = info ∧ ed.exit = none ∧ ed.acts = acts := by
  simp only [mkEdge, Option.map_some, Option.toList_some, List.map_cons, List.map_nil]
  generalize throughCompletion fn.body pt.pos pt.phase q = dest
  obtain ⟨⟨pos, ph⟩, passed⟩ := dest
  exact ⟨_, List.mem_cons_self .., _, rfl, rfl, rfl, rfl⟩

/-- In a delayed return the exit will read the name given by this call.
Keep that name when selecting the edge through cleanup. -/
theorem deferred_edge (phase : pt.phase = 0) (kind : stmt.prod = "return_stmt")
    (one : stmt.kids.filter (·.prod == "expr") = [expr])
    (decl : declaredCall? prm sp src fn.name expr = some dc) (inside : dc.endsRow = false)
    (nonempty : stmtEdges prm sp src fn pt stmt rd fuel ≠ [])
    {p : Nat} (via : leavesVia prm fn stmt pt (takenAt prm src fn.name fn.body stmt pt.pos pt.phase) = some p) :
    ∃ ed ∈ stmtEdges prm sp src fn pt stmt rd fuel, ∃ c : SymCall σ,
      ed.call = some c ∧ ed.exit = none ∧ c.info.result = s!"{pt.pos}.0 {"result"}" ∧
      c.info.resultTy = dc.decl.resultTy ∧
      ed ∈ mkEdge fn pt [] 0 (some ((pt.pos, p), [])) ed.acts
        (some { info := c.info, after := returnRest σ prm fn pt stmt p, applies := dc.applies }) [] := by
  have selected := single_edge phase kind one decl inside nonempty
  rw [via] at selected
  obtain ⟨acts, info, name, typed, edges⟩ := selected
  rw [edges]
  obtain ⟨ed, mem, c, call, same, live, built⟩ := continuing_call (fn := fn) (pt := pt) (k := 0)
    (q := ((pt.pos, p), [])) (acts := acts) (info := info) (applies := dc.applies)
    (after := returnRest σ prm fn pt stmt p)
  subst info
  subst acts
  exact ⟨ed, mem, c, call, live, name, typed, mem⟩

/-- When no further row is needed, the source return supplies both
the last call and the exit bearing its result name. -/
theorem single_return {R : Reader} {source : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {s0 : Tree} {st : State (R.setting source)} {inputs : SValuation → Prop}
    (pr : DescribePremises w permits source env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (known : CodeKnown R source)
    (ex : Execution (R.started source start received) env (m :: prior))
    (described : R.Described source env start (m :: prior)) (walks : ExpressionsTake R source env start m prior)
    (h : Here R source m prior s f strand fn s0 st inputs)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code source) f.point f.act) m.store [] = .ok store events (.ret rs))
    (phase : f.point.phase = 0) (kind : s0.stmt.prod = "return_stmt")
    (one : s0.stmt.kids.filter (·.prod == "expr") = [expr])
    {call : DeclaredCall (R.setting source)}
    (decl : declaredCall? (R.params source) (R.stateParams source) (R.source source) fn.name expr = some call)
    (inside : call.endsRow = false)
    (direct : leavesVia (R.params source) fn s0.stmt f.point
      (takenAt (R.params source) (R.source source) fn.name fn.body s0.stmt f.point.pos f.point.phase) = none)
    {reader : ActReads (R.setting source)} {scope : List (String × String)} {k : Held → Row SourcePt}
    (edges : symEdgesOf (R.params source) (R.stateParams source) (R.source source) fn f.point =
      stmtEdges (R.params source) (R.stateParams source) (R.source source) fn f.point s0.stmt reader fuel)
    (read : statementRead (R.params source) (R.source source) fn f.point = some (s0.stmt, scope, fuel))
    (shape : Code.rowAt (R.code source) f.point f.act =
      withExpr (R.params source) (R.source source) f.readAct scope fuel expr k)
    (returns : ∀ r, k (.owned r) = .finish (.ret [r])) :
    R.EndsAt source m prior s f rs (m.afterRow s store events) := by
  have nonempty := (h.listed pr.accepts pr.reads).1
  rw [edges] at nonempty
  have selected := single_edge phase kind one decl inside nonempty
  rw [direct] at selected
  obtain ⟨e, mem, x, c, leaves, called, empty, name⟩ := selected
  rw [← edges] at mem
  have item : (rowExprs s0.stmt).head? = some expr := by simp [rowExprs, kind, one]
  exact single_ends pr covered formed known ex described walks h row mem leaves called empty name
    (single_walk h.at_ row h.fn_ read item shape returns)

/-- Both the original and the rewritten statement run the same return
continuation once the sole operation has been identified. -/
theorem single_statement {pi : PosInfo} (phase : pt.phase = 0)
    (kind : pi.stmt.prod = "return_stmt") (one : pi.stmt.kids.filter (·.prod == "expr") = [expr])
    (decl : declaredCall? prm sp src pt.fn expr = some dc) (inside : dc.endsRow = false) (act : ActId) :
    stmtRow (fun q _ => q) prm src posInfo pt act fn pi =
      withExpr prm src act pi.scope pi.fuel expr fun value => returningRow prm src fn pt act pi.stmt [value] := by
  obtain ⟨call, object, library⟩ := operation_path decl inside
  have tail : tailArgs prm src fn expr = none := by
    rcases declared_cases decl with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨ck, _, _, _, _, _, kids, _, resolved, _, _⟩
    · cases inside
    · cases inside
    simp [tailArgs, kids, resolved]
  obtain ⟨name, pos, ph, site⟩ := pt
  obtain rfl : ph = 0 := phase
  simp only [stmtRow, early0, kind, one, tail, call, object, library,
    Nat.reduceBEq, Bool.true_or, ↓reduceIte]
  <;> rfl

/-- A returned operation cannot also be a self-tail call. -/
theorem single_row {s0 : Tree} (caller : pt.caller = none) (named : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (phase : pt.phase = 0)
    (moved : partMove? (scopeAt fn pt.pos) s0.stmt = none)
    (kind : s0.stmt.prod = "return_stmt") (one : s0.stmt.kids.filter (·.prod == "expr") = [expr])
    (decl : declaredCall? prm sp src fn.name expr = some dc) (inside : dc.endsRow = false) (act : ActId) :
    let n := s0.stmt.tokens.length * 4 + 8
    (∃ pi, ReadAt prm sp src fn pt s0 pi (actReads prm sp src fn pt) n id) ∧
    statementRead prm src fn pt = some (s0.stmt, scopeAt fn pt.pos, n) ∧
    sourceRowOf prm src posInfo pt act =
      withExpr prm src act (scopeAt fn pt.pos) n expr fun value => returningRow prm src fn pt act s0.stmt [value] := by
  dsimp only
  have listed : listStage? prm src pt.fn s0.stmt pt.phase = none := by simp [listStage?, kind, one]
  obtain ⟨pi, info, stmt, scope, fuels, _⟩ := position_info stands
  refine ⟨statement_row caller named stands listed moved, ?_, ?_⟩
  · simp [statementRead, info, stmt, scope, listed, moved, fuels]
  have same : fn.name = pt.fn := by simpa using List.find?_some named
  rw [same] at decl
  unfold sourceRowOf sourceRowWith
  simp only [caller, named, info, stmt, scope, listed, moved]
  rw [single_statement (pi := pi) phase (by rw [stmt, kind]) (by rw [stmt, one]) decl inside act,
    stmt, scope, fuels]

/-- Only the immediate branch of the return row can finish with ret.
The release list has the same roots for every activation. -/
theorem immediate_of_finish (each : ReleasesEach prm) (named : pt.fn = fn.name) (phase : pt.phase = 0)
    {act : ActId} {rs : List Owned}
    (cannot : (∀ v, RowFinishes (fun c => c ≠ .ret rs) (returningRow prm src fn pt act stmt [v])) → False) :
    leavesVia prm fn stmt pt (takenAt prm src fn.name fn.body stmt pt.pos pt.phase) = none ∧
      ∀ r, returningRow prm src fn pt act stmt [.owned r] = .finish (.ret [r]) := by
  let gone := returnScope posInfo fn stmt pt.pos pt.phase (takenAt prm src pt.fn fn.body stmt pt.pos pt.phase)
  have ok : ¬ (1 != ((List.range fn.results.length).map (returnedSlot act pt.pos)).length) = true ∧
      ¬ (atomicAround fn.body pt.pos).isSome = true ∧ ¬ startsWhole fn.body = true ∧
      (prm.release pt act gone).isEmpty = true := by
    apply Classical.byContradiction
    intro bad
    apply cannot
    intro v
    unfold returningRow routeReturn
    split
    · exact .outside _
    next count =>
      split
      · apply RowFinishes.of_writeAll
        rw [ite_eq_right (by simp [phase])]
        exact RowFinishes.of_edge (fun _ eq => nomatch eq) (fun _ _ _ _ eq => nomatch eq)
      next atomic =>
        split
        · exact RowFinishes.of_writeAll (.finish _ (fun eq => nomatch eq))
        next starts =>
          split
          · rename_i empty
            exact False.elim (bad ⟨count, atomic, starts, empty⟩)
          · exact RowFinishes.of_writeAll (.finish _ (fun eq => nomatch eq))
  obtain ⟨count, atomic, starts, empty⟩ := ok
  constructor
  · have none_ : (prm.release pt ([], 0) gone).isEmpty = true := by
      exact (release_empty each pt act gone).symm.trans empty
    unfold gone at none_
    rw [named, phase] at none_
    simp only [leavesVia, routeReturn, phase, atomic, starts, none_, Bool.false_eq_true, ↓reduceIte]
  · intro r
    unfold returningRow routeReturn
    dsimp only [List.length]
    unfold gone at empty
    rw [ite_eq_right count, ite_eq_right atomic, ite_eq_right starts, ite_eq_left empty]
    rfl

theorem immediate_of_ret (each : ReleasesEach prm) (named : pt.fn = fn.name) (phase : pt.phase = 0)
    {act : ActId} {scope : List (String × String)} {reach : StrandReach} {initial store : Store}
    {events : List RowEvent} {rs : List Owned}
    (ran : execRow reach (withExpr prm src act scope fuel expr fun v => returningRow prm src fn pt act stmt [v])
      initial [] = .ok store events (.ret rs)) :
    leavesVia prm fn stmt pt (takenAt prm src fn.name fn.body stmt pt.pos pt.phase) = none ∧
      ∀ r, returningRow prm src fn pt act stmt [.owned r] = .finish (.ret [r]) := by
  apply immediate_of_finish (rs := rs) each named phase
  intro off
  refine (own_execRow_finishes (Q := fun c => c ≠ .ret rs) reach ?_ ran) rfl
  apply RowFinishes.of_withExpr
  exact off

/-- A single operation returned at the original statement, before any
part-move rewriting. Its actual ret control excludes all deferred paths. -/
theorem ordinary_return_ends {R : Reader} {source : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {s0 : Tree} {st : State (R.setting source)} {inputs : SValuation → Prop}
    (pr : DescribePremises w permits source env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (known : CodeKnown R source)
    (ex : Execution (R.started source start received) env (m :: prior))
    (described : R.Described source env start (m :: prior)) (walks : ExpressionsTake R source env start m prior)
    (h : Here R source m prior s f strand fn s0 st inputs)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code source) f.point f.act) m.store [] = .ok store events (.ret rs))
    (phase : f.point.phase = 0) (kind : s0.stmt.prod = "return_stmt")
    (one : s0.stmt.kids.filter (·.prod == "expr") = [expr])
    {call : DeclaredCall (R.setting source)}
    (decl : declaredCall? (R.params source) (R.stateParams source) (R.source source) fn.name expr = some call)
    (inside : call.endsRow = false)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = none) :
    R.EndsAt source m prior s f rs (m.afterRow s store events) := by
  obtain ⟨⟨_, read⟩, statement, shape⟩ := single_row h.caller h.fn_ h.stands phase moved kind one decl inside f.readAct
  have edges := read.edges
  rw [(read.whole phase).1] at edges
  have startRow : Code.rowAt (R.code source) f.point f.act =
      sourceRowOf (R.params source) (R.source source) posInfo f.point f.readAct := by
    rw [h.own]
    exact (h.row row (fun _ eq => nomatch eq)).resolve_right (by simp [phase])
  rw [← startRow] at shape
  have ran := row
  rw [shape] at ran
  obtain ⟨direct, returns⟩ := immediate_of_ret pr.reads.places.releases h.named phase ran
  exact single_return pr covered formed known ex described walks h row phase kind one decl inside direct
    edges statement shape returns

end Kernel.DescribeProof.InPlaceCalls
