module

public import Whitefoot.DescribeProof.Forms.Carrying
public import Whitefoot.DescribeProof.Forms.RowEnd
public import Whitefoot.DescribeProof.Forms.Simple

/-!
# A row that went on by an edge took it (part L8, #2025)

`Reader.EdgeTakenBy` speaks of the machine after the step that executed a row,
of the moment the way from there is compared with, and of the acts of an edge.
`Going` speaks of the row alone: what it left, by which edge, and the arrival
that edge's first acts lead to. Together with what holds of that arrival and the
row's trace, the bindings that leave scope and the state at the next point
(`Closes`), it gives `EdgeTakenBy` (`going_taken`): the bindings leave in any
order (`leaves_chain`), and the machine after the step holds what the state reads
there (`end_step`, `end_same`, `end_follows`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof

/-! ## The roots that leave, one by one -/

/-- Each of these acts lets a binding leave whose end the row has on this way, or
of which no valid reference of the activation selects a place. So all are taken, in the
order given. -/
theorem leaves_chain_own {σ : StateSetting} {act : ActId} {t : History} {ends : List Root} {hist : Array Event → σ.History}
    (reads : ReadsTrace σ hist) : ∀ (gone : List (Act σ)) {st : State σ} {a : ArrivalAt σ},
    Reader.validAt st act t ends a = true → RefsLast st act t a →
    (∀ x ∈ gone, ∃ root, x = .leave root ∧ a.place root = some (.binding act root) ∧
      (Root.binding act root ∈ ends ∨ OwnUnselected t act (.binding act root))) →
    ∃ b, LeavesIn act t ends st gone a b
  | [], st, a, valid, _, _ => ⟨a, .nil st a valid⟩
  | x :: gone, st, a, valid, refs, each => by
    obtain ⟨root, rfl, place, known⟩ := each x List.mem_cons_self
    obtain ⟨h, left, valid', refs'⟩ := leave_step_own reads valid refs place known
    obtain ⟨b, rest⟩ := leaves_chain_own reads gone valid' refs' fun y hy => each y (List.mem_cons_of_mem _ hy)
    exact ⟨b, .cons st root gone a h b valid left rest⟩

/-- `leaves_chain_own` where no valid reference of any activation selects a place of
the bindings. -/
theorem leaves_chain {σ : StateSetting} {act : ActId} {t : History} {ends : List Root} {hist : Array Event → σ.History}
    (reads : ReadsTrace σ hist) (gone : List (Act σ)) {st : State σ} {a : ArrivalAt σ}
    (valid : Reader.validAt st act t ends a = true) (refs : RefsLast st act t a)
    (each : ∀ x ∈ gone, ∃ root, x = .leave root ∧ a.place root = some (.binding act root) ∧
      (Root.binding act root ∈ ends ∨ Unselected t (.binding act root))) :
    ∃ b, LeavesIn act t ends st gone a b :=
  leaves_chain_own reads gone valid refs fun x mem =>
    let ⟨root, eq, place, known⟩ := each x mem
    ⟨root, eq, place, known.imp_right fun un => un.own⟩

/-! ## The edge -/

section Taken

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {st0 : State (R.setting src)} {inputs out : SValuation → Prop}
  {strand : Strand SourcePt} {e : SymEdge (R.setting src)} {t : Store} {events : List RowEvent} {c : Control SourcePt}
  {made : List (Act (R.setting src))} {own extra roots aside : List String} {a : ArrivalAt (R.setting src)}

variable (m s f t events) in
/-- The trace after a row that made the records `events` and the consumptions
`owed` its strand owes. -/
abbrev rowTrace (owed : List RowEvent) : History := (m.afterRow s t (events ++ owed)).trace

variable (t) in
/-- The row's store once those consumptions are made. -/
abbrev rowStore (owed : List RowEvent) : Store := t.emptied ((RowEvent.accesses owed).map (·.place))

/-- The successor reads its slots after the outstanding releases. The
valuation covers the arrival just before the trailing scope exits, as
in the last comparison of `Reader.EdgeTakenBy`. -/
def EdgeSlots (R : Reader) (src : SourceProgram) (s : StrandId) (f : Frame SourcePt)
    (st0 : State (R.setting src)) (out : SValuation → Prop) (e : SymEdge (R.setting src))
    (made : List (Act (R.setting src))) (a : ArrivalAt (R.setting src)) (m1 : Machine SourcePt) : Prop :=
  ∀ st1, m1.strand? s = some st1 → ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll made) a v →
    slotsAgree (R.setting src) (st0.applyAll e.acts) v { a with store := m1.store.emptied st1.owedPlaces } f.readAct
      (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) e.dst f.act) e.dst
        f.readAct) = true

variable (R src m s f st0 t events e made own extra roots aside a out) in
/-- What the end of an edge asks besides the row and the acts before the roots
that leave (`Going`), where `owed` are the consumptions the strand owes and `m1`
is the machine after the step.

- `places`, `rooted`: each root of the arrival's state is at its own binding, an
  object's state or outside the activation; a binding that leaves scope on the
  way is one of these roots, or nothing refers into it.
- `empty`, `away`: of the bindings `aside`, where the stores differ, a root of
  `extra` is empty in the row's store, and no valid reference in that store goes
  to a place of any.
- `whole`, `logged`: a reference stands in the whole of a root's own binding, and
  the row's trace put it there last.
- `extras`: no valid reference goes into a root of `extra`.
- `formal`: no root that leaves is a reference parameter's referent.
- `follows`: before the roots leave, the versions follow the arrival's store.
- `next`: the state at the point the edge goes to has none but the roots left.
- `slots`, `gives`: the hidden slots a later row takes, and the arguments of a
  call the row started, hold the contents of their names. -/
structure Closes (m1 : Machine SourcePt) (owed : List RowEvent) : Prop where
  places : OwnPlaces f.readAct (st0.applyAll made) a
  rooted : ∀ x ∈ own ++ roots, (∀ y ∈ (st0.applyAll made).roots, y.1 ≠ x) →
    Unreferred (rowTrace m s t events owed) (.binding f.readAct x)
  empty : ∀ x ∈ aside, x ∈ extra → (rowStore t owed).root? (.binding f.readAct x) = none
  away : ∀ p h, (rowStore t owed).get? p = some h → (R.setting src).refValid a.history p.root = true →
    ∀ q ∈ heldPlaces h, ∀ x ∈ aside, q.root ≠ .binding f.readAct x
  whole : ∀ r ∈ (st0.applyAll made).roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held →
    held.targets.isNone = false → q = .binding f.readAct r.1
  logged : ExitHistory.Logged t (m.afterRow s t events).trace
  extras : ∀ x ∈ extra, Unselected (rowTrace m s t events owed) (.binding f.readAct x)
  formal : ∀ x ∈ extra ++ roots, (st0.applyAll made).formal? x = none
  follows : ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll made) a v →
    versionsFollow (R.setting src) (st0.applyAll made) v a = true
  next : ∃ T, R.stateAt src (SPt.of e.dst) = some T ∧ ∀ x ∈ T.roots, ∃ y ∈ (st0.applyAll e.acts).roots, y.1 = x.1
  slots : EdgeSlots R src s f st0 out e made a m1
  gives : R.StartGives src m s f (st0.applyAll e.acts) out

variable {fn : SourceFn}

/-- The order in which the roots leave does not change the state after the edge. -/
theorem going_state {origin : Option (ArrivalAt (R.setting src))} {r : StrandReach}
    (going : GoingFrom R src m prior s f st0 inputs origin r e t events c made own extra roots aside a out) :
    st0.applyAll e.acts = (st0.applyAll made).applyAll ((extra ++ roots).map Act.leave) := by
  obtain ⟨order, ordered, perm⟩ := going.acts
  rw [ordered, State.applyAll_append]
  exact DescribeProof.Formed.leaves_perm (perm.map _) (fun x mem => by
    obtain ⟨root, _, rfl⟩ := List.mem_map.1 mem
    exact ⟨root, rfl⟩) _

/-- The second row appends symbolic leaves for its consumed operands.
These names are separate from the roots ended by the control. -/
theorem going_leaves_with (reads : ReadsTrace (R.setting src) (R.history src)) (recording : m.record = true)
    {origin : Option (ArrivalAt (R.setting src))} {r : StrandReach}
    (going : GoingFrom R src m prior s f st0 inputs origin r e t events c made own extra roots aside a out)
    {owed : List RowEvent} (owes : leftOwed r (st0.applyAll e.acts) f.readAct c = owed)
    (rooted : ∀ x ∈ own ++ roots, (∀ y ∈ (st0.applyAll made).roots, y.1 ≠ x) →
      Unreferred (rowTrace m s t events owed) (.binding f.readAct x))
    (whole : ∀ r ∈ (st0.applyAll made).roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held →
      held.targets.isNone = false → q = .binding f.readAct r.1)
    (logged : ExitHistory.Logged t (m.afterRow s t events).trace)
    (extras : ∀ x ∈ extra, Unselected (rowTrace m s t events owed) (.binding f.readAct x))
    (held : List String)
    (spent : ∀ x ∈ held, referentBinding x = none ∧
      Unselected (rowTrace m s t events owed) (.binding f.readAct x)) :
    ∀ rest, List.Perm rest ((extra ++ roots ++ held).map Act.leave) → ∃ last,
      LeavesIn f.readAct (rowTrace m s t events owed) ((own ++ roots).map (Root.binding f.readAct))
        (st0.applyAll made) rest a last := by
  subst owes
  have left := going.left
  have quiet := owed_unbound r (st0.applyAll e.acts) f.readAct c
  have refs := end_refs (t' := t) recording logged left quiet whole
  have valid : Reader.validAt (st0.applyAll made) f.readAct
      (rowTrace m s t events (leftOwed r (st0.applyAll e.acts) f.readAct c))
      ((own ++ roots).map (Root.binding f.readAct)) a = true := by
    refine end_valid left fun x there => ?_
    obtain ⟨mem, off⟩ := mem_ended.1 there
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 mem
    exact rooted n hn fun y hy eq => off y hy (by rw [eq])
  have ofGone : ∀ x ∈ (extra ++ roots ++ held).map (Act.leave (σ := R.setting src)), ∃ root, x = .leave root ∧
      a.place root = some (.binding f.readAct root) ∧ (Root.binding f.readAct root ∈
        (own ++ roots).map (Root.binding f.readAct) ∨
          Unselected (rowTrace m s t events (leftOwed r (st0.applyAll e.acts) f.readAct c))
            (.binding f.readAct root)) := by
    intro x mem
    obtain ⟨root, hr, rfl⟩ := List.mem_map.1 mem
    rcases List.mem_append.1 hr with hr | saved
    · refine ⟨root, rfl, (going.places root).trans (reading_place (going.bound root hr)), ?_⟩
      rcases List.mem_append.1 hr with hr | hr
      · exact .inr (extras root hr)
      · exact .inl (List.mem_map_of_mem (List.mem_append_right _ hr))
    · obtain ⟨plain, off⟩ := spent root saved
      exact ⟨root, rfl, (going.places root).trans (reading_place plain), .inr off⟩
  intro rest perm
  exact leaves_chain reads rest valid refs fun x mem => ofGone x (perm.mem_iff.1 mem)

/-- A row can discharge its scope ends in any order. The argument uses the
arrival just before cleanup, so it also applies after a call has returned. -/
theorem going_leaves (reads : ReadsTrace (R.setting src) (R.history src)) (recording : m.record = true)
    {origin : Option (ArrivalAt (R.setting src))} {r : StrandReach}
    (going : GoingFrom R src m prior s f st0 inputs origin r e t events c made own extra roots aside a out)
    {owed : List RowEvent} (owes : leftOwed r (st0.applyAll e.acts) f.readAct c = owed)
    (rooted : ∀ x ∈ own ++ roots, (∀ y ∈ (st0.applyAll made).roots, y.1 ≠ x) →
      Unreferred (rowTrace m s t events owed) (.binding f.readAct x))
    (whole : ∀ r ∈ (st0.applyAll made).roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held →
      held.targets.isNone = false → q = .binding f.readAct r.1)
    (logged : ExitHistory.Logged t (m.afterRow s t events).trace)
    (extras : ∀ x ∈ extra, Unselected (rowTrace m s t events owed) (.binding f.readAct x)) :
    ∀ rest, List.Perm rest ((extra ++ roots).map Act.leave) → ∃ last,
      LeavesIn f.readAct (rowTrace m s t events owed) ((own ++ roots).map (Root.binding f.readAct))
        (st0.applyAll made) rest a last := by
  simpa only [List.append_nil] using
    going_leaves_with reads recording going owes rooted whole logged extras [] (fun _ mem => by cases mem)

/-- The strand that executed a row which went on by the edge `e` took that edge
to the point it goes to, for the moment `v` that the row's trace and store give
with the consumptions its strand owes. -/
theorem going_taken (reads : ReadsTrace (R.setting src) (R.history src)) (recording : m.record = true)
    (bare : m.unrecorded = m) (ready : Ready m s f) (running : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1)
    (fn_ : (R.source src).fn? f.point.fn = some fn)
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (noCall : e.call = none) (noExit : e.exit = none) (noState : e.opens = [])
    (started : R.StartedHold src (m :: prior) s f inputs)
    (going : Going R src m prior s f st0 inputs strand.reach e t events c made own extra roots aside a out)
    {owed : List RowEvent} (owes : leftOwed strand.reach (st0.applyAll e.acts) f.readAct c = owed)
    (closes : Closes R src m s f st0 out e t events made own extra roots aside a m1 owed)
    (dst : g.point = e.dst) (same : g.act = f.act) (near : g.readAct = f.readAct)
    {st1 : Strand SourcePt} (found : m1.strand? s = some st1) :
    R.EdgeTakenBy src m prior s f g m1 st1 { trace := rowTrace m s t events owed, store := rowStore t owed }
      ((own ++ roots).map (Root.binding f.readAct)) inputs := by
  subst owes
  obtain ⟨order, ordered, perm⟩ := going.acts
  have eq := going_state going
  have ended : ∀ x ∈ goneNames st0 e own roots,
      ∀ y ∈ ((st0.applyAll made).applyAll ((extra ++ roots).map Act.leave)).roots, y.1 ≠ x := by
    intro x mem
    rw [← eq]
    exact (mem_gone.1 mem).2
  obtain ⟨st2, _, found', _, _, _, beside⟩ := end_step recording bare ready running plain row step going
  obtain rfl := Option.some.inj (found'.symm.trans found)
  have left := going.left
  unfold Reader.EdgeTakenBy
  rw [near, dst, same]
  refine ⟨fn, e, st0, made, order.map Act.leave, a, out, fn_, edge_, rfl, noCall, noExit,
    going.along.state, going.along.walk, started, closes.gives, ordered, going.along.taken,
    fun root mem pos => going.early root mem fn fn_ pos, fun root mem o at_ => ?_,
    end_holds left closes.places closes.empty closes.away, fun gone' perm' => ?_, fun next state r mem ended => ?_,
    fun r _ => going.places r, fun r mem => ?_, ?_, fun v holds covers => ?_⟩
  · have hr : root ∈ extra ++ roots := by
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp mem
      cases eq
      exact perm.mem_iff.1 hx
    rw [going.places root, reading_place (going.bound root hr)] at at_
    cases (show Root.binding f.readAct root = .state o from congrArg Place.root (Option.some.inj at_))
  · exact going_leaves reads recording going rfl closes.rooted closes.whole closes.logged closes.extras gone'
      (perm'.trans (perm.map _))
  · obtain ⟨n, hn, eq⟩ := List.mem_map.1 ended
    obtain rfl := (Root.binding.inj eq).2
    rw [ordered] at mem
    obtain ⟨before, off⟩ := left_roots mem
    rcases List.mem_append.1 hn with hn | hn
    · rcases going.hidden r.1 hn with ⟨_, none_⟩ | ⟨_, there⟩
      · exact absurd rfl (none_ r before)
      · exact there next state
    · exact absurd (perm.mem_iff.2 (List.mem_append_right _ hn)) off
  · rw [noState] at mem
    cases mem
  · have same := end_same beside (fun x mem => List.mem_append_left roots mem) left.apart ended closes.places
    rw [← eq] at same
    exact same
  · have kept := end_follows covers (closes.follows v holds covers) beside
      (fun x mem => List.mem_append_left roots mem) left.apart ended closes.places closes.formal
    rw [← eq] at kept
    exact ⟨kept, closes.slots _ found v holds covers⟩

/-- If a machine scope end still has a symbolic root after the edge,
the destination retains its version. This also applies after a call. -/
theorem GoingFrom.kept_versions {origin : Option (ArrivalAt (R.setting src))} {r : StrandReach}
    (going : GoingFrom R src m prior s f st0 inputs origin r e t events c made own extra roots aside a out)
    {T : State (R.setting src)} (state : R.stateAt src (SPt.of e.dst) = some T) :
    ∀ x ∈ own ++ roots, ∀ y ∈ (st0.applyAll e.acts).roots, y.1 = x → (T.rootVer x).isSome = true := by
  intro x mem y hy eq
  obtain ⟨order, ordered, perm⟩ := going.acts
  rw [ordered] at hy
  obtain ⟨before, off⟩ := left_roots hy
  rcases List.mem_append.1 mem with hn | hn
  · rcases going.hidden x hn with ⟨_, none_⟩ | ⟨_, there⟩
    · exact absurd eq (none_ y before)
    · exact there T state
  · exact absurd (perm.mem_iff.2 (List.mem_append_right _ (by rw [eq]; exact hn))) off

/-- The consumptions the state at the next point says the strand owes
(`Reader.leftView`) are those the state after the edge does. -/
theorem owed_next {r : StrandReach} {names : List String} {rel : List (Place × (Owned → List ObjId))} {q : SourcePt}
    {act : ActId} {S T : State (R.setting src)} (state : R.stateAt src (SPt.of q) = some T)
    (fewer : ∀ x ∈ T.roots, ∃ y ∈ S.roots, y.1 = x.1)
    (kept : ∀ x ∈ names, ∀ y ∈ S.roots, y.1 = x → (T.rootVer x).isSome = true) :
    owedConsumes r ((R.stateAt src (SPt.of q)).elim (names.map (Root.binding act))
      (endedIn · act (names.map (Root.binding act)))) rel =
        owedConsumes r (endedIn S act (names.map (Root.binding act))) rel := by
  rw [state]
  show owedConsumes r (endedIn T act (names.map (Root.binding act))) rel = _
  congr 1
  unfold endedIn
  refine List.filter_congr fun x mem => ?_
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 mem
  show (T.roots.all fun y => Root.binding act n != .binding act y.1) =
    S.roots.all fun y => Root.binding act n != .binding act y.1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro off y hy eq
    obtain ⟨ver, there⟩ := Option.isSome_iff_exists.1 (kept n hn y hy (Root.binding.inj eq).2.symm)
    exact off (n, ver) (StateProof.mem_of_lookup _ there) rfl
  · intro off y hy eq
    obtain ⟨z, hz, name⟩ := fewer y hy
    exact off z hz (by rw [name]; exact eq)

/-- The row went on by an edge, whose acts were taken: what
`GroupTakesEdges.goes` asks of the step. -/
theorem went_taken (reads : ReadsTrace (R.setting src) (R.history src)) (recording : m.record = true)
    (bare : m.unrecorded = m) (ready : Ready m s f) (running : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    (own_ : f.readAct = f.act)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1)
    (fn_ : (R.source src).fn? f.point.fn = some fn)
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (noCall : e.call = none) (noExit : e.exit = none) (noState : e.opens = [])
    (started : R.StartedHold src (m :: prior) s f inputs)
    (going : Going R src m prior s f st0 inputs strand.reach e t events c made own extra roots aside a out)
    (closes : Closes R src m s f st0 out e t events made own extra roots aside a m1
      (leftOwed strand.reach (st0.applyAll e.acts) f.readAct c))
    (near : ({ f with point := e.dst } : Frame SourcePt).readAct = f.readAct)
    {st1 : Strand SourcePt} (found : m1.strand? s = some st1) (on : st1.goesOn = some g) :
    match c with
    | .scopeExit names rel _ =>
      let gone := names.map (Root.binding f.act)
      R.EdgeTaken src m prior s f g m1 st1 (R.leftView src m s g strand.reach t events gone rel) gone
    | _ => R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨st2, g', found', on', dst, same, _⟩ := end_step recording bare ready running plain row step going
  obtain rfl : st1 = st2 := Option.some.inj (found.symm.trans found')
  obtain rfl : g = g' := Option.some.inj (on.symm.trans on')
  have near : g.readAct = f.readAct := by
    unfold Frame.readAct
    rw [dst, same]
    exact near
  have taken := going_taken reads recording bare ready running plain row step fn_ edge_ noCall noExit noState
    started going rfl closes dst same near found
  rcases going.leads with ⟨rfl | rfl, none_⟩ | ⟨rel, rfl⟩
  · obtain ⟨_, _, _, _, _, _, store, trace⟩ := goto_step ready running row step
    have view : m1.view = { trace := (m.afterRow s t (events ++ [])).trace, store := t } := by
      show ({ trace := m1.trace, store := m1.store } : MomentView) = _
      rw [store, trace, List.append_nil]
    show R.EdgeTaken src m prior s f g m1 st1 m1.view []
    rw [none_] at taken
    rw [view]
    exact ⟨inputs, taken⟩
  · obtain ⟨_, _, _, _, _, _, store, trace⟩ := join_step ready running row step
    have view : m1.view = { trace := (m.afterRow s t (events ++ [])).trace, store := t } := by
      show ({ trace := m1.trace, store := m1.store } : MomentView) = _
      rw [store, trace, List.append_nil]
    show R.EdgeTaken src m prior s f g m1 st1 m1.view []
    rw [none_] at taken
    rw [view]
    exact ⟨inputs, taken⟩
  · obtain ⟨T, state, fewer⟩ := closes.next
    have kept := going.kept_versions state
    have owes := owed_next (r := strand.reach) (rel := rel) (act := f.readAct) state fewer kept
    show R.EdgeTaken src m prior s f g m1 st1
      (R.leftView src m s g strand.reach t events ((own ++ roots).map (Root.binding f.act)) rel)
      ((own ++ roots).map (Root.binding f.act))
    refine ⟨inputs, ?_⟩
    unfold Reader.leftView
    dsimp only
    rw [near, dst, ← own_, owes]
    exact taken

end Taken

end FormsProof

end Kernel
