module

public import Whitefoot.DescribeProof.Forms.Landing
public import Whitefoot.DescribeProof.BodyWrites
public import Whitefoot.DescribeProof.BoundRoots
public import Whitefoot.DescribeProof.JoinDelivery
public import Whitefoot.DescribeProof.Forms.Hidden
public import Whitefoot.DescribeProof.Others.Places
public import Whitefoot.DescribeProof.BodyEdges
public import Whitefoot.DescribeProof.ReturnTrace
public import Whitefoot.DescribeProof.Forms.Closing
public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.BodyKept
public import Whitefoot.DescribeProof.Forms.ListSlots
public import Whitefoot.DescribeProof.ListLanding
public import Whitefoot.DescribeProof.AfterReturn
public import Whitefoot.DescribeProof.CallWay
public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.DescribeProof.RootTypes.Arrive
public import Whitefoot.DescribeProof.Forms.Carrying
public import Whitefoot.DescribeProof.ResultDeclaration
public import Whitefoot.DescribeProof.SitePlaces

/-!
# A call whose result the next row takes (part L8, #2187)

The machine writes one slot. The symbolic edge leaves the result in
the call's own node. Even when temporary bindings leave before the next
row, the valuation there still gives that node the value written.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {pt : SourcePt} {act : ActId} {prm : RowParams}
  {sp : SourceStateParams σ} {source : Source} {c : SrcCode σ} {row : Row SourcePt} {a : ArrivalAt σ}

private theorem early_result {st : State σ} {v : SValuation} {h : Held}
    (phase : pt.phase = 1)
    (slot : a.store.get? (.binding act (hiddenName "result" pt.pos)) = some h)
    (value : contentIn (evalAll σ v st) (st.canon s!"{pt.pos}.0 result") = some h) :
    slotsAgree σ st v a act (hiddenSlots prm sp source c row pt act) = true := by
  rw [SitePlaces.early_slots (show pt.phase < 4 ∨ 5 ≤ pt.phase ∧ pt.phase ≤ 7 by omega)]
  cases row <;> first | rfl | split
  all_goals simp [slotsAgree, slotContent, slot, value, sameHeld_self]

theorem return_slots (laws : StateLaws σ) {st : State σ} {info : CallInfo σ}
    (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (phase : pt.phase = 1) (name : info.result = s!"{pt.pos}.0 result")
    {result : RootEntry σ.toRelSetting} (typed : ResultEntry σ info result)
    {rs : List Owned} (returned : result.held = .owned (packResults rs))
    {store : Store} (size : rs.length = 1)
    (puts : StepShares.Puts store
      ([Place.binding act (hiddenName "result" pt.pos)].zip (rs.map Held.owned)) a.store)
    {a1 a2 b : ArrivalAt σ} {args out : SValuation → Prop} {after : List (Act σ)}
    (made : (callContinuation σ st info).actsFormed after = true) (all : AllLeave after)
    (taken : ActsTaken σ (callContinuation σ st info) after a2 b (FromCall st info a1 a2 result.held args) out)
    {v : SValuation} (admitted : out v) :
    slotsAgree σ ((callContinuation σ st info).applyAll after).readMeasures v a act
      (hiddenSlots prm sp source c row pt act) = true := by
  apply early_result (h := result.held) phase
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp size
    obtain ⟨u, _, put, rest⟩ := puts
    change a.store = u at rest
    rw [rest, returned]
    exact get?_put_self put
  · obtain ⟨w, from_, keeps, _⟩ := leaves_back taken all v admitted
    have initial := (Extend.callContinuation_wf laws (Extend.wellFormed_iff.1 wf) formed).2
    have more := Grows.acts laws initial.wellFormed made
    rw [← name]
    exact (more.trans (Grows.measures laws more.two)).holds keeps
      (ResultDeclaration.result_value laws wf formed typed from_).1


/-- A covered valuation after evaluating arguments comes from a covered
one before evaluation. In the nonempty case the first act supplies coverage. -/
private theorem covered_input (laws : StateLaws σ) {st : State σ} {before : List (Act σ)}
    {a1 : ArrivalAt σ} {inputs args : SValuation → Prop} {u : SValuation}
    (taken : ActsTaken σ st before a a1 inputs args) (wf : st.WellFormed = true)
    (formed : st.actsFormed before = true) (given : args u) (cov : CoversUnder σ (st.applyAll before) a1 u) :
    ∃ v, inputs v ∧ CoversUnder σ st a v ∧ KeepsInputs st v u := by
  cases before with
  | nil =>
    cases taken
    exact ⟨u, given, cov, Identities.keeps_refl _ _⟩
  | cons act acts =>
    obtain ⟨_, _, firstAct, rest⟩ := taken_cons taken
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨sub, next⟩ := Identities.perform_ok laws wf formed.1
    obtain ⟨w, from_, keep⟩ := Identities.acts_keep laws rest next formed.2 u given
    obtain ⟨v, hv, covers, first⟩ := fromAct_keeps (firstAct w from_)
    exact ⟨v, hv, covers, fun n hn => (first n hn).trans (Identities.keeps_down wf next sub keep n hn)⟩

/-- At expression i the earlier slots still have their old names. The
new slot takes the result of this call. This also covers the last call,
when the next row takes the whole list. -/
theorem listed_slots (laws : StateLaws σ) {st : State σ} {info : CallInfo σ}
    {before after : List (Act σ)} {a1 a2 b now : ArrivalAt σ} {inputs args out : SValuation → Prop}
    {result : RootEntry σ.toRelSetting} {i : Nat} {names : List String}
    {old : List (String × String × Option (Nat × Nat))}
    (wf : st.WellFormed = true) (pre : st.actsFormed before = true)
    (formed : info.formedIn (st.applyAll before) = true)
    (post : (callContinuation σ (st.applyAll before) info).actsFormed after = true)
    (taken : ActsTaken σ st before a a1 inputs args)
    (typed : ResultEntry σ info result)
    (rest : ActsTaken σ (callContinuation σ (st.applyAll before) info) after a2 b
      (FromCall (st.applyAll before) info a1 a2 result.held args) out)
    (slots : ∀ v, inputs v → CoversUnder σ st a v → slotsAgree σ st v a act old = true)
    (prior : ∀ j < i, ∀ x, names[j]? = some x → (s!"#list{j}", x, none) ∈ old)
    (name : names[i]? = some info.result)
    (kept : ∀ j < i, now.store.get? (listSlot act j) = a.store.get? (listSlot act j))
    (written : now.store.get? (listSlot act i) = some result.held)
    {w : SValuation} (admitted : out w) :
    slotsAgree σ ((callContinuation σ (st.applyAll before) info).applyAll after).readMeasures w now act
      ((names.take (i + 1)).zipIdx.map fun (x, j) => (s!"#list{j}", x, none)) = true := by
  have grown := Grows.acts laws wf pre
  have called := (transfersExtend σ (fun _ _ => false) laws).2.2.2.2.1 (st.applyAll before) info grown.two formed
  have call : Grows (st.applyAll before) (callContinuation σ (st.applyAll before) info) :=
    ⟨grown.two, called.2, called.1.1.1, keepsNames_call _ info⟩
  obtain ⟨u, from_, last⟩ := Identities.acts_keep laws rest call.two post w admitted
  have more := Grows.acts laws call.two post
  have final := more.trans (Grows.measures laws more.two)
  have resultValue := final.holds last (ResultDeclaration.result_value laws grown.two formed typed from_).1
  obtain ⟨v1, hv1, cov1, keep⟩ := from_.1
  obtain ⟨v, hv, cov, first⟩ := covered_input laws taken wf pre hv1 cov1
  have agree := slots v hv cov
  unfold slotsAgree at agree ⊢
  refine List.all_eq_true.2 ?_
  intro slot mem
  obtain ⟨⟨x, j⟩, member, rfl⟩ := List.mem_map.1 mem
  have at_ := List.mk_mem_zipIdx_iff_getElem?.1 member
  have lt : j < i + 1 := by
    have len := (List.getElem?_eq_some_iff.1 at_).1
    rw [List.length_take] at len
    omega
  rw [List.getElem?_take_of_lt lt] at at_
  dsimp only
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
  · have one := List.all_eq_true.1 agree _ (prior j earlier x at_)
    have same := kept j earlier
    unfold listSlot at same
    rw [same]
    cases held : a.store.get? (Place.binding act s!"#list{j}") with
    | none => rfl
    | some h =>
      dsimp only at one
      rw [held] at one
      have oldValue : contentIn (evalAll σ v st) (st.canon x) = some h := (sameHeld_eq one).symm
      have value := final.holds last (call.holds keep (grown.holds first oldValue))
      simp only [slotContent, value, sameHeld_self]
  · have eq := Option.some.inj (at_.symm.trans name)
    unfold listSlot at written
    simp only [slotContent, eq, written, resultValue, sameHeld_self]

/-- The next stage lists one more slot. The final stage (17) lists
all slots, and an intervening part move does not change the index. -/
theorem list_slot_names {fn : SourceFn} {t : Tree} {xs : List Tree} {i : Nat} {second : Bool}
    {next : Row SourcePt}
    (found : source.fn? pt.fn = some fn) (stands : stmtAt fn.body pt.pos = some t)
    (stage : listStage? prm source fn.name t.stmt pt.phase = some (xs, i, second))
    (bound : i < xs.length)
    (begins : FirstReads.Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) next) :
    let names := listedValues prm sp source fn.name pt.pos (scopeAt fn pt.pos) xs
    (∀ j < i, ∀ x, names[j]? = some x →
      (s!"#list{j}", x, none) ∈ hiddenSlots prm sp source c row pt act) ∧
    hiddenSlots prm sp source c next { pt with phase := afterListed xs.length i } act =
      (names.take (i + 1)).zipIdx.map fun (x, j) => (s!"#list{j}", x, none) := by
  intro names
  obtain ⟨kind, exprs, _, _⟩ := EntryCalls.stage_facts stage
  have phases := (RootTypes.stage_return stage).2.1
  have index : i = (if pt.phase = 0 then 0 else (pt.phase - 20) / 2) := (RootTypes.stage_next stage).1
  have count : (if pt.phase = 17 then names.length else (pt.phase - 20) / 2) = i := by
    split <;> split at index <;> omega
  have length : names.length = xs.length := by simp only [names, listedValues, List.length_map, List.length_zipIdx]
  have made : (if afterListed xs.length i = 17 then names.length else (afterListed xs.length i - 20) / 2) = i + 1 := by
    unfold afterListed
    split <;> split <;> omega
  have late : ¬ [4, 9, 12, 13, 14].contains (afterListed xs.length i) = true := by
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, afterListed]
    split <;> omega
  constructor
  · intro j lt x at_
    unfold hiddenSlots
    apply List.mem_append_right
    simp only [found, Option.bind_some, stands, Option.map_some, kind, beq_self_eq_true, ↓reduceIte, ← exprs]
    rw [count]
    exact List.mem_map.2 ⟨(x, j), List.mk_mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_take_of_lt lt]; exact at_), rfl⟩
  · unfold hiddenSlots
    simp only [found, Option.bind_some, stands, Option.map_some, kind, beq_self_eq_true, ↓reduceIte, ← exprs,
      late, Bool.false_eq_true, List.append_nil]
    rw [made]
    cases next <;> first | rfl | (dsimp only; rw [ite_eq_right (fun e => begins (congrArg Place.root e))]; rfl)

open FirstReads in
private theorem after_list_begins {R : Reader} {src : SourceProgram} {fn : SourceFn}
    {t : Tree} {xs : List Tree} {i : Nat} {second : Bool}
    (reads : R.Reads src) (plain : pt.caller = none) (found : (R.source src).fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some t)
    (stage : listStage? (R.params src) (R.source src) fn.name t.stmt pt.phase = some (xs, i, second)) (a : ActId) :
    let q := { pt with phase := afterListed xs.length i }
    Begins (fun r => r ≠ .binding a (hiddenName "result" pt.pos)) (Code.rowAt (R.code src) q a) := by
  intro q
  have names : ∀ g ∈ (R.source src).fns, FnNamesOf Unhashed g := fun g hg => reads_unhashed reads hg
  have late : q.phase = 17 ∨ (20 ≤ q.phase ∧ q.phase % 2 = 0) := by
    simp only [q, afterListed]
    split <;> omega
  have same : q.caller = none := plain
  have source : Begins (fun r => r ≠ .binding a (hiddenName "result" pt.pos))
      (sourceRowOf (R.params src) (R.source src) posInfo q a) := by
    obtain ⟨pi, info, stmt⟩ : ∃ pi, posInfo fn q.pos = some pi ∧ pi.stmt = t.stmt := by
      unfold posInfo
      rw [show q.pos = pt.pos from rfl, stands]
      exact ⟨_, rfl, rfl⟩
    have mem := List.mem_of_find?_eq_some found
    have named : q.fn = fn.name := (show fn.name = pt.fn by simpa using List.find?_some found).symm
    have kind := (congrArg Tree.prod stmt).trans (EntryCalls.stage_facts stage).1
    refine listed_begins (names fn mem) same found info kind ?_ a
    rcases late with final | ⟨large, even⟩
    · exact .inl final
    · right
      have mod : ((q.phase - 20) % 2 == 1) = false := beq_eq_false_iff_ne.2 (by omega)
      rw [named, stmt]
      have next := (RootTypes.stage_next stage).2 q.phase large
      rw [mod] at next
      exact ⟨_, _, next⟩
  exact FormsProof.row_begins reads (d := q) same (by omega)
    (by unfold runLeavePhase; omega) (by unfold loopLaunchPhase; omega) source

/-- A call writes only under the roots placed before it. A hidden
slot separate from all of them keeps its value even for a table row. -/
private theorem call_keeps_slot (laws : StateLaws σ) {st : State σ} {info : CallInfo σ}
    {a1 a2 : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {v : SValuation} (cover : CoversUnder σ st a1 v)
    (returned : CallReturned σ st info v a1 a2 params result) {j : Nat}
    (off : ∀ r ∈ st.roots, ∀ p, a1.place r.1 = some p → p.root ≠ (listSlot act j).root) :
    a2.store.get? (listSlot act j) = a1.store.get? (listSlot act j) := by
  apply returned.2.2.1
  intro w mem t target selected qs places q among
  have written : (t.root, q) ∈ callPlaces σ st info v a1.store :=
    StateProof.CallWrites.mem_callPlaces.2 ⟨w, mem, t, List.mem_filter.2 ⟨target, selected⟩, rfl, by rw [places]; exact among⟩
  obtain ⟨ver, p, root, _, placed, same⟩ := CallWriteApart.place_root laws cover written
  have away := off (t.root, ver) root p placed
  rw [ov_overlaps_of_root (show q.root ≠ (listSlot act j).root by rw [same]; exact away)]
  exact Bool.false_ne_true

/-- The stage determines the same symbolic slot names for an operation
and a body call. Only the proof of the concrete writes differs. -/
theorem delivered_list_slots {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (known : CodeKnown R src)
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt}
    (own : g.readAct = f.readAct)
    {fn : SourceFn} {t : Tree} {xs : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name t.stmt g.point.phase = some (xs, i, second))
    (point : f.point = { g.point with phase := afterListed xs.length i })
    {q : SPt} {before after : List (Act (R.setting src))} {c : SymCall (R.setting src)}
    {ed : SymEdge (R.setting src)}
    (live : ed ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn) (source : ed.src = g.point)
    (listed : CallLanding.ListName (R.params src) (R.stateParams src) (R.source src) fn g.point xs i ed c)
    {st : State (R.setting src)} {inputs args out : SValuation → Prop} {a1 a2 b : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q before c.info after st inputs a1 args)
    {result : RootEntry (R.setting src).toRelSetting}
    (typed : ResultEntry (R.setting src) c.info result)
    (here : Here R src made earlier s g strand fn t st inputs)
    (old : ∀ j < i, m.store.get? (listSlot f.readAct j) = made.store.get? (listSlot f.readAct j))
    (written : m.store.get? (listSlot f.readAct i) = some result.held)
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll before) c.info) after a2 b
      (FromCall (st.applyAll before) c.info a1 a2 result.held args) out)
    {v : SValuation} (admitted : out v) :
    slotsAgree (R.setting src) ((callContinuation (R.setting src) (st.applyAll before) c.info).applyAll after).readMeasures
      v (R.reading src m prior s f) f.readAct
      (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) f.point f.act) f.point f.readAct) = true := by
  obtain ⟨_, pre, formed, afterOk⟩ := Arrivals.continuation_formed h.accepts h.reads known at_
  have name := listed live source
  have bound := (List.getElem?_eq_some_iff.1 name).1
  simp only [listedValues, List.length_map, List.length_zipIdx] at bound
  have begins : FirstReads.Begins (fun r => r ≠ .binding f.readAct (hiddenName "result" g.point.pos))
      (Code.rowAt (R.code src) f.point f.act) := by
    rw [point]
    rw [show f.readAct = f.act from (SourcePt.reading_plain (show f.point.caller = none by rw [point]; exact here.caller)).1 _]
    exact after_list_begins h.reads here.caller here.fn_ here.stands stage _
  obtain ⟨mem, next⟩ := list_slot_names (sp := R.stateParams src) (c := R.symbolic src)
    (row := Code.rowAt (R.code src) g.point g.act) here.fn_ here.stands stage bound begins
  rw [← point] at next
  rw [next]
  have earlierSlots := here.slots st at_.state
  rw [own] at earlierSlots
  exact listed_slots (now := R.reading src m prior s f) h.laws (known.states _ _ at_.state) pre formed afterOk at_.taken typed taken
    earlierSlots mem name old written admitted

/-- Read the old slots under the same inputs as the argument acts.
The interval through the callee ends at `atEnd`. The one remaining
step writes the new slot and resumes the caller. -/
theorem body_list_slots {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (known : CodeKnown R src)
    (free : RaceFreeRuns (R.started src start received) env) {m made atEnd : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g k : Frame SourcePt}
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {fn : SourceFn} {t : Tree} {xs : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name t.stmt g.point.phase = some (xs, i, second))
    (point : f.point = { g.point with phase := afterListed xs.length i })
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {entry resume : SourcePt}
    {given : List (String × Held)}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given [listSlot g.act i] resume))
    {q : SPt} {before after : List (Act (R.setting src))} {c : SymCall (R.setting src)}
    {ed : SymEdge (R.setting src)}
    (live : ed ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn) (source : ed.src = g.point)
    (listed : CallLanding.ListName (R.params src) (R.stateParams src) (R.source src) fn g.point xs i ed c)
    {st : State (R.setting src)} {inputs args out : SValuation → Prop} {a1 a2 b : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q before c.info after st inputs a1 args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {rs : List Owned}
    (kept : BodyKept R src (m :: prior) s made earlier g store events (.call entry given [listSlot g.act i] resume)
      (st.applyAll before) c.info a1 args a2 params result atEnd k rs)
    (post : ResultGiven R src c.info a1
      { a2 with history := ClauseReads.bodyHistory R src (m :: prior) made earlier g k atEnd } params result)
    (argued : ArgumentsGiven R src made s g st before c.info (R.reading src made earlier s g) inputs store events
      (.call entry given [listSlot g.act i] resume) a1 args)
    (others : OthersKeep R src env made earlier)
    (here : Here R src made earlier s g strand fn t st inputs) (rootless : Rootless before)
    (reads : ReadsThere R src m prior)
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll before) c.info) after a2 b
      (FromCall (st.applyAll before) c.info a1 a2 result.held args) out)
    {v : SValuation} (admitted : out v) :
    slotsAgree (R.setting src) ((callContinuation (R.setting src) (st.applyAll before) c.info).applyAll after).readMeasures
      v (R.reading src m prior s f) f.readAct
      (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) f.point f.act) f.point f.readAct) = true := by
  obtain ⟨_, pre, _, _⟩ := Arrivals.continuation_formed h.accepts h.reads known at_
  obtain ⟨written, same⟩ := returned_list_slot h free ex ready arrives here.caller row kept.ends
  obtain ⟨frame, higher, _, _, _, under, _, running, _⟩ := returned_writes h free ex ready arrives row kept.ends
  have mine : g.act.1 = s := by
    have own := ready_own (h.runsAt free (newest_reached ex)).toLandsAt ready
    rw [frame] at own
    exact own
  obtain ⟨_, u, hu, cov⟩ := acts_covered h.laws at_.taken here.wellFormed pre here.admits
  have returned := ((return_arguments reads row at_ (fun _ => argued) kept.toStoreKept kept.contract post).2.2 u hu cov).1
  have interval : ∀ j < i, atEnd.store.get? (listSlot g.act j) = a1.store.get? (listSlot g.act j) := by
    intro j lt
    have apart : ∀ d ∈ [listSlot g.act i], d.overlaps (listSlot g.act j) = false := by
      intro d mem
      rw [List.mem_singleton.mp mem]
      exact list_slot_apart lt
    have root : KeptRoot s under.holding k.act (listSlot g.act j).root := by
      refine ⟨mine, fun x eq => ?_⟩
      exact (Nat.ne_of_lt higher) (congrArg Prod.snd (Root.binding.inj eq).1)
    rw [← kept_place (q := listSlot g.act j) kept running root (fun d mem => apart d (List.mem_filter.1 mem).1)]
    apply call_keeps_slot h.laws cov returned
    intro r mem p placed
    obtain ⟨r', earlierRoot, sameName⟩ := rootless_roots rootless st r mem
    rw [at_.place, ← sameName] at placed
    have away := ListStage.slot_unplaced h others here j r' earlierRoot p placed
    rw [here.own] at away
    exact away
  have old : ∀ j < i, m.store.get? (listSlot f.readAct j) = made.store.get? (listSlot f.readAct j) := by
    intro j lt
    have own : g.readAct = g.act := (SourcePt.reading_plain here.caller).1 _
    have initial : a1.store.get? (listSlot g.readAct j) = made.store.get? (listSlot g.readAct j) :=
      ListStage.keeps_slot h.laws at_.taken here.wellFormed pre here.admits rootless
        (ListStage.slot_unplaced h others here j)
    rw [own] at initial
    rw [same j lt, ← row.own, own, interval j lt, initial]
  exact delivered_list_slots h known row.own stage point live source listed at_ post.typed here old
    (written.trans (congrArg some kept.returned.symm)) taken admitted

/-- The argument acts can change versions, but every root of the
continuation was already placed at the call. -/
theorem caller_roots {st : State σ} {acts : List (Act σ)} {info : CallInfo σ}
    (laws : StateLaws σ) (rootless : Rootless acts) (wf : (st.applyAll acts).WellFormed = true)
    (formed : info.formedIn (st.applyAll acts) = true) :
    RootsFrom st (callContinuation σ (st.applyAll acts) info) := by
  refine (rootless_roots rootless st).trans ?_
  rintro ⟨r, ver⟩ mem
  have now : ((callContinuation σ (st.applyAll acts) info).rootVer r).isSome = true :=
    ExitProof.lookup_isSome_of_mem mem
  rw [ResultDeclaration.call_roots laws wf formed] at now
  obtain ⟨old, lookup⟩ := Option.isSome_iff_exists.1 now
  exact ⟨(r, old), mem_of_lookup _ lookup, rfl⟩

/-- A place read at the call cannot belong to the younger activation.
For shared state we need only preservation of the caller's holdings. -/
theorem caller_kept_root {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (made :: earlier))
    (others : OthersKeep R src env made earlier)
    {s : StrandId} {g : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {t : Tree}
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src made earlier s g strand fn t st inputs)
    {callee : ActId} (higher : g.act.2 < callee.2)
    {holding : List ObjId} (held : ∀ o ∈ strand.holding, o ∈ holding) :
    ∀ r ∈ st.roots, ∀ p, (R.reading src made earlier s g).place r.1 = some p →
      KeptRoot s holding callee p.root := by
  have within := Arrivals.stores_within (h.lands free ex) ex
  have mine : g.readAct.1 = s := by
    rw [here.own]
    exact ready_own (h.runsAt free (newest_reached ex)).toLandsAt here.ready
  obtain ⟨_, z, found, _, _, _, callers, frames⟩ := here.ready
  rw [Option.some.inj (found.symm.trans here.at_)] at frames
  intro r mem p loc
  refine ⟨Arrivals.placed_readable (R := R) (src := src) (f := g) (state := st) (holding := holding) within mine
    (fun o no => others.apart s g strand callers o here.at_ frames (fun ho => no (held o ho)) st here.state)
    r mem p loc, ?_⟩
  intro x eq
  have near := Arrivals.placed_within (R := R) (src := src) within s g loc
  rw [here.own, eq] at near
  exact Nat.not_le_of_lt higher near.le

/-- When the same callers are below the resumed frame, a root that
stood for a parameter's referent still cannot hold a reference. Its
binding, if any, is a value binding of an older frame. -/
theorem caller_reference {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    {m made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (before : DescribedSoFar (R := R) src env start received made earlier)
    {s : StrandId} {f g : Frame SourcePt} {strand now : Strand SourcePt}
    {callers : List (Frame SourcePt)} (running : made.strand? s = some strand)
    (stack : strand.frames = g :: callers)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some now) (resumed : now.frames = f :: callers)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of g.point) = some st) :
    ∀ r ∈ st.roots, ∀ p, (R.reading src made earlier s g).place r.1 = some p →
      ∀ v, m.store.get? p = some v → v.targets.isNone = false → p = Place.binding g.readAct r.1 := by
  obtain ⟨_, origin⟩ := RootPlaces.placed_at (h.lands free before.execution) covered before running stack
  have owned := (h.runsAt free reach).source
  obtain ⟨live, z, hz, _, due, mode, _⟩ := ready
  obtain rfl := Option.some.inj (found.symm.trans hz)
  have run : RunningFrame (R.started src start received) env m s now f :=
    ⟨reach, live, found, due, mode, callers, resumed⟩
  intro r mem p loc v get ref
  rcases origin.roots st state r mem p loc with rfl | ⟨o, _, rfl⟩ | ⟨z, points⟩
  · cases constant : constantOfRoot r.1 with
    | none => rw [rootPlace_binding _ constant]
    | some c =>
      rw [rootPlace_of _ constant] at get
      rw [constant_owned (Realized.run_at.mp owned.2.2.1) get] at ref
      cases ref
  · rw [StackOrder.object_owned owned (k := .shared) (o := o) get] at ref
    cases ref
  · rw [Parameters.pointed_owned owned (Realized.run_running.mpr run) resumed (origin.given z p points) get] at ref
    cases ref

/-- A single result write cannot alter a different root of the caller. -/
theorem single_result_away {u t : Store} {callee : ActId} {dest p : Place} {rs : List Owned}
    (puts : StepShares.Puts (u.dropActivation callee) ([dest].zip (rs.map Held.owned)) t)
    (size : [dest] ≠ [] → rs.length = [dest].length)
    (old : ∀ x, p.root ≠ .binding callee x) (apart : p.root ≠ dest.root) :
    t.get? p = u.get? p := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (size (List.cons_ne_nil _ _))
  obtain ⟨next, _, put, rest⟩ := puts
  change t = next at rest
  rw [rest, FrameStep.get?_put_apart put (ov_overlaps_of_root (Ne.symm apart))]
  exact FrameStep.get?_of_root (FrameStep.root?_drop_other _ _ old)

/-- Off the hidden destination the arrival still holds exactly the
store seen when the caller resumes. -/
theorem result_beside {Z : Root → Prop} {u t : Store} {d : Root} {v : Held}
    (written : StrandLocal.SameOn Z (u.setRoot d (some v)) t) :
    StrandLocal.SameOn (fun r => Z r ∧ r ≠ d) u t :=
  ⟨fun r hr => (written.root r hr.1).trans (Store.root?_setRoot_other _ _ hr.2),
    fun a x hx => written.act a x hx.1⟩

theorem list_name_reserved (i : Nat) : ¬ OpenName s!"#list{i}" := by
  intro name
  apply name.apart "#list" (by decide)
  show "#list".toList <+: ("#list" ++ toString i).toList
  rw [String.toList_append]
  exact List.prefix_append _ _

/-- The stage determines which held operands leave. Both ways of delivering
a list item use the same walk for the surviving roots and versions. The
caller supplies the history at its own delivery point. -/
theorem listed_leaves {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (known : CodeKnown R src)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {s : StrandId}
    {g : Frame SourcePt} {strand : Strand SourcePt}
    {fn : SourceFn} {t : Tree} {xs : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name t.stmt g.point.phase = some (xs, i, second))
    {c : SymCall (R.setting src)} {ed : SymEdge (R.setting src)}
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g ed.callPoint ed.acts c.info (walkLeaves ed c.after).2 st inputs a1 args)
    (here : Here R src made earlier s g strand fn t st inputs)
    (land : CallLanding.ListLanding fn g.point xs i ed c)
    (history : ∀ x (move : PartMove) (name : String × String), xs[i]? = some x →
      partMove? (scopeAt fn g.point.pos) (.node "return_stmt" [x]) = some move →
      name ∈ move.names g.point.pos → Act.leave name.2 ∈ c.after →
      historyLeft (callContinuation (R.setting src) (st.applyAll ed.acts) c.info) a2 a2 name.2 = true)
    {value : Held}
    (follow : ∀ v, FromCall (st.applyAll ed.acts) c.info a1 a2 value args v →
      let S := callContinuation (R.setting src) (st.applyAll ed.acts) c.info
      CoversUnder (R.setting src) S a2 v → versionsFollow (R.setting src) S v a2 = true) :
    let S := callContinuation (R.setting src) (st.applyAll ed.acts) c.info
    let T := (S.applyAll (walkLeaves ed c.after).2).readMeasures
    (walkLeaves ed c.after).1 = [] ∧ RootsFrom st T ∧
    ∃ out, ActsTaken (R.setting src) S (walkLeaves ed c.after).2 a2 a2
        (FromCall (st.applyAll ed.acts) c.info a1 a2 value args) out ∧
      ∀ v, out v → CoversUnder (R.setting src) T a2 v → versionsFollow (R.setting src) T v a2 = true := by
  obtain ⟨none, all, leaves⟩ := land.after here.stands
    (RootTypes.stmt_derived h.reads here.mem here.stands).self stage
  obtain ⟨_, pre, formed, _⟩ := Arrivals.continuation_formed h.accepts h.reads known at_
  have startWF := Extend.wellFormed_iff.1 here.wellFormed
  have before := RootTypes.applyAll_wf h.laws startWF pre
  have quiet := Extend.callContinuation_quiet h.laws before formed
  have initial := states_referents h.laws known.formed known.states _ _ here.state
  have named := (FormalsNamed.acts h.laws startWF pre initial).same (quiet.1.known.trans
    (CallReads.callValued_versions before.wellFormed c.info (Extend.callFormed_of formed).formed.nodes).known)
  obtain ⟨out, taken, versions⟩ := held_operands_leave (gone := (walkLeaves ed c.after).2)
    h.laws quiet.2.wellFormed named (fun a mem => by
      rw [all] at mem
      obtain ⟨x, move, name, found, moved, held, rfl⟩ := leaves a mem
      have valid := history x move name found moved held mem
      obtain ⟨⟨y, _⟩, _, rfl⟩ := List.mem_map.1 held
      exact ⟨y, g.point.pos, rfl, valid⟩) follow
  have original := caller_roots h.laws land.arguments.rootless before.wellFormed formed
  let S := callContinuation (R.setting src) (st.applyAll ed.acts) c.info
  let T := (S.applyAll (walkLeaves ed c.after).2).readMeasures
  have gone : AllLeave (walkLeaves ed c.after).2 := by
    rw [all]
    intro a mem
    obtain ⟨_, _, name, _, _, _, eq⟩ := leaves a mem
    exact ⟨name.2, eq⟩
  have old : RootsFrom st T := by
    intro r mem
    unfold T at mem
    rw [(readMeasures_kept _).roots] at mem
    exact original r (Formed.leaves_roots gone r mem)
  exact ⟨none, old, out, taken, versions⟩

/-- On a list edge the result needs no declaration. The only acts after
the call end the operands held for this expression. In particular the
same output valuations give the versions and all of the slot values. -/
theorem take_list_result {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (known : CodeKnown R src)
    (free : RaceFreeRuns (R.started src start received) env) {m made atEnd : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g k : Frame SourcePt}
    (covered : RunsCovered) (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {fn : SourceFn} {t : Tree} {xs : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name t.stmt g.point.phase = some (xs, i, second))
    (point : f.point = { g.point with phase := afterListed xs.length i })
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {entry resume : SourcePt}
    {given : List (String × Held)}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given [listSlot g.act i] resume))
    {c : SymCall (R.setting src)}
    {ed : SymEdge (R.setting src)}
    (live : ed ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn) (source : ed.src = g.point)
    (listed : CallLanding.ListName (R.params src) (R.stateParams src) (R.source src) fn g.point xs i ed c)
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g ed.callPoint ed.acts c.info (walkLeaves ed c.after).2 st inputs a1 args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {rs : List Owned}
    (kept : BodyKept R src (m :: prior) s made earlier g store events (.call entry given [listSlot g.act i] resume)
      (st.applyAll ed.acts) c.info a1 args a2 params result atEnd k rs)
    (post : ResultGiven R src c.info a1
      { a2 with history := ClauseReads.bodyHistory R src (m :: prior) made earlier g k atEnd } params result)
    (argued : ArgumentsGiven R src made s g st ed.acts c.info (R.reading src made earlier s g) inputs store events
      (.call entry given [listSlot g.act i] resume) a1 args)
    (others : OthersKeep R src env made earlier)
    (here : Here R src made earlier s g strand fn t st inputs)
    (land : CallLanding.ListLanding fn g.point xs i ed c)
    (reads : ReadsThere R src m prior)
    (spent : ∀ x (move : PartMove) (name : String × String), xs[i]? = some x →
      partMove? (scopeAt fn g.point.pos) (.node "return_stmt" [x]) = some move →
      name ∈ move.names g.point.pos → Act.leave name.2 ∈ c.after →
      ∀ r j ts base, lastBind (made.emit s (events.map RowEvent.toEvKind)).trace r = some (j, ts, base) →
      refValid (made.emit s (events.map RowEvent.toEvKind)).trace r = true →
      ∀ q : Place, q ∈ ts ∨ q ∈ base.places → q.root ≠ .binding g.act name.2)
    (follow : ∀ v, FromCall (st.applyAll ed.acts) c.info a1 a2 result.held args v →
      let S := callContinuation (R.setting src) (st.applyAll ed.acts) c.info
      CoversUnder (R.setting src) S a2 v → versionsFollow (R.setting src) S v a2 = true) :
    let S := callContinuation (R.setting src) (st.applyAll ed.acts) c.info
    let T := (S.applyAll (walkLeaves ed c.after).2).readMeasures
    (walkLeaves ed c.after).1 = [] ∧
    ∃ out, ActsTaken (R.setting src) S (walkLeaves ed c.after).2 a2 a2
        (FromCall (st.applyAll ed.acts) c.info a1 a2 result.held args) out ∧
      Arrivals.TakenResult R src m prior s f T [] a2 out := by
  have ex := so.execution
  obtain ⟨_, pre, formed, _⟩ := Arrivals.continuation_formed h.accepts h.reads known at_
  have startWF := Extend.wellFormed_iff.1 here.wellFormed
  have before := RootTypes.applyAll_wf h.laws startWF pre
  obtain ⟨_, trace⟩ := arguments_trace h free ex ready arrives row kept.ends
  have logged : ExitHistory.Logged atEnd.store atEnd.trace := by
    obtain ⟨_, n, later, _, _, ret, _⟩ := kept.ends.returns
    have reach := newest_reached (execution_suffix (m :: prior) n later ex
      (ret.before.trans (List.suffix_cons m prior)))
    obtain ⟨_, _, ran, eq⟩ := ret.row
    rw [eq, Machine.afterRow_store]
    exact row_logged (h.runsAt free reach) ret.ready ret.running ran
  obtain ⟨under, _, _, _, _, _, _, endRun, _, _, _, _, _, _, higher, held, stack, ⟨now, found, resumed⟩, _, endEq, _⟩ :=
    returned_at h free ex ready arrives row kept.ends
  have running : atEnd.strand? s = some under := by
    rw [endEq, ExitOthers.afterRow_strand?]
    exact endRun
  have beforeCall := soFar_before so row.before
  have references := caller_reference h covered free beforeCall row.running stack (newest_reached ex)
    ready found resumed here.state
  obtain ⟨_, _, _, puts, size, under', now', endFound, nowFound, holding, _⟩ :=
    returned_writes h free ex ready arrives row kept.ends
  obtain rfl := Option.some.inj (running.symm.trans endFound)
  obtain rfl := Option.some.inj (found.symm.trans nowFound)
  have original := caller_roots h.laws land.arguments.rootless before.wellFormed formed
  have readable := caller_kept_root h free beforeCall.execution others here higher held
  have refs : RefsLast (callContinuation (R.setting src) (st.applyAll ed.acts) c.info) g.act atEnd.trace a2 := by
    refine Arrivals.placed_refs_of_get logged ?_ ?_
    · intro r mem p loc
      obtain ⟨r', earlierRoot, sameName⟩ := original r mem
      rw [kept.same.2.1, at_.place, ← sameName] at loc
      refine kept_place kept running (readable r' earlierRoot p loc) ?_
      intro d hd
      obtain rfl := List.mem_singleton.mp (List.mem_filter.1 hd).1
      have away := ListStage.slot_unplaced h others here i r' earlierRoot p loc
      rw [here.own] at away
      exact ov_overlaps_of_root (Ne.symm away)
    · intro r mem p loc v get ref
      obtain ⟨r', earlierRoot, sameName⟩ := original r mem
      rw [kept.same.2.1, at_.place, ← sameName] at loc
      have away := ListStage.slot_unplaced h others here i r' earlierRoot p loc
      rw [here.own] at away
      have same := single_result_away (p := p) puts size (readable r' earlierRoot p loc).2 away
      rw [← sameName, ← here.own]
      exact references r' earlierRoot p loc v (same.trans get) ref
  obtain ⟨none, old, out, taken, versions⟩ := listed_leaves (a2 := a2) h known stage at_ here land
    (fun x move name found moved held mem => by
      have off := spent x move name found moved held mem
      obtain ⟨⟨y, _⟩, _, rfl⟩ := List.mem_map.1 held
      have place : a2.place (binderName y g.point.pos) = some (Place.binding g.act (binderName y g.point.pos)) := by
        rw [kept.same.2.1, at_.place, ← here.own]
        exact reading_place (binder_own _ _)
      exact held_history_after_call (made := made) (s := s) (events := events)
        h.validity place (show a2.history = R.history src atEnd.trace from kept.history) refs
        (BoundRoots.return_quiet h free ex ready arrives row kept.ends) off trace) follow
  refine ⟨none, out, taken, ?_⟩
  have own := row.own.symm.trans here.own
  have reach := newest_reached ex
  have mine : f.readAct.1 = s := by
    rw [Others.read_ready (h.runsAt free reach).toLandsAt ready]
    exact ready_own (h.runsAt free reach).toLandsAt ready
  have same := result_beside (u := a2.store) (d := (listSlot g.act i).root)
    (one_binding_written (d := listSlot g.act i)
      (empty := Control.vacated store (.call entry given [listSlot g.act i] resume)) rfl
      (fun _ mem => (List.mem_filter.1 mem).1)
      (kept.kept under running) size puts)
  let S := callContinuation (R.setting src) (st.applyAll ed.acts) c.info
  let T := (S.applyAll (walkLeaves ed c.after).2).readMeasures
  refine Arrivals.taken_result (S := T) (gone := []) (out := out) (b := a2) h.validity ?_
    (ExitHistory.recordedAt (h.runsAt free reach).source) same
    (fun _ => ⟨⟨trivial, fun _ eq => nomatch eq⟩, fun eq => nomatch eq⟩) ?_ ?_ ?_
    (fun _ mem => absurd mem List.not_mem_nil) versions ?_
  · intro r mem
    obtain ⟨r', prev, name⟩ := old r mem
    rw [show a2.history = R.history src atEnd.trace from kept.history, (h.validity _ _).1, own]
    refine (BoundRoots.returned_valid h free ex ready arrives row kept.ends ?_ ?_).symm
    · intro p hp eq
      obtain rfl := List.mem_singleton.mp hp
      exact ListStage.slot_absent h here i r' prev (name.trans (Root.binding.inj eq).2)
    · intro _ _ _ last q sel p hp
      obtain rfl := List.mem_singleton.mp hp
      exact BoundRoots.returned_unreferred h free ex ready arrives row kept.ends (list_name_reserved i) last sel
  · intro r mem p loc
    obtain ⟨r', prev, name⟩ := old r mem
    rw [kept.same.2.1, at_.place, ← name] at loc
    have off := ListStage.slot_unplaced h others here i r' prev p loc
    rw [here.own] at off
    exact ⟨readable r' prev p loc, off⟩
  · intro r mem p loc v get ref
    obtain ⟨r', prev, name⟩ := old r mem
    rw [kept.same.2.1, at_.place, ← name] at loc
    rw [← row.own, ← name]
    exact references r' prev p loc v get ref
  · intro x v get ok q mem
    have member : q ∈ v.places := List.mem_append_left _ (by cases v <;> exact mem)
    have near := Arrivals.stores_within (h.lands free ex) ex m List.mem_cons_self f.readAct x v get q member
    have obj := ready_held h free reach ready found x v get ok q member
    rw [holding] at obj
    refine ⟨⟨StrandLocal.readable_of_accessible mine q.root near obj, ?_⟩, ?_⟩
    · intro y eq
      rw [own, eq] at near
      exact Nat.not_le_of_lt higher near.le
    · have plain := (BoundRoots.reached_plain h free reach).store (.binding f.readAct x) v get q member
      exact fun eq => list_name_reserved i (plain.named g.act _ eq)
  · intro v hv _
    exact body_list_slots h known free ex ready arrives stage point row live source listed at_ kept post
      argued others here land.arguments.rootless reads taken hv

end Kernel.DescribeProof
