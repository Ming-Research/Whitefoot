module

public import Whitefoot.DescribeProof.Forms.BoundRoots
public import Whitefoot.DescribeProof.InPlaceWay
public import Whitefoot.DescribeProof.Forms.Narrowing
public import Whitefoot.DescribeProof.Forms.Closed

/-!
# Scope ends after an operation (#2192)

The row records a moment before cleanup. Reading measures changes neither
the roots held there nor the validity of their references. The continuation
takes the scope ends itself or leaves them for the walk past a header.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals StrandLocal
open _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {S : State (R.setting src)} {b : ArrivalAt (R.setting src)}
  {out : SValuation → Prop} {t : MomentView} {ends : List Root}

/-- At the destination every surviving root comes from the continuation
after all scope ends. Each departing root was present before cleanup,
even if a header moved its end past the measures. -/
theorem operation_next (accepts : R.Accepts src) (reads : R.Reads src) (known : CodeKnown R src)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {fn : SourceFn} (hf : fn ∈ (R.source src).fns) {e : SymEdge (R.setting src)}
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (source : e.src = g.point) (dst : e.dst = f.point)
    {c : SymCall (R.setting src)} (called : e.call = some c)
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a args)
    {first taken late : List (Act (R.setting src))} {roots : List String}
    (split : walkLeaves e c.after = (late, first ++ taken)) (whole : taken ++ late = roots.map Act.leave) :
    let C := callContinuation (R.setting src) (st.applyAll e.acts) c.info
    (∀ x ∈ roots, ∃ ver, (x, ver) ∈ (C.applyAll first).roots) ∧
    ∃ U, R.stateAt src (SPt.of f.point) = some U ∧
      ∀ x ∈ U.roots, ∃ y ∈ (C.applyAll (first ++ roots.map Act.leave)).roots, y.1 = x.1 := by
  intro C
  obtain ⟨state, _, _, formed⟩ := continuation_formed accepts reads known at_
  have route := (call_route accepts reads hf live called).2
  rw [source, dst, split] at route
  rw [split] at state
  obtain ⟨gone, perm, legs⟩ := route_legs route [] late rfl fun _ mem => absurd mem List.not_mem_nil
  have both : AllLeave (taken ++ late) := by
    intro x yes
    rw [whole] at yes
    obtain ⟨r, _, eq⟩ := List.mem_map.mp yes
    exact ⟨r, eq.symm⟩
  have allTaken : AllLeave taken := fun x mem => both x (List.mem_append_left late mem)
  have allLate : AllLeave late := fun x mem => both x (List.mem_append_right taken mem)
  have all : AllLeave gone := fun x mem => allLate x (perm.mem_iff.mp mem)
  let T := C.applyAll (first ++ taken)
  have kept := readMeasures_kept T
  constructor
  · intro x mem
    have leave : Act.leave (σ := R.setting src) x ∈ taken ++ late := by
      rw [whole]
      exact List.mem_map_of_mem mem
    rcases List.mem_append.mp leave with early | later
    · rw [split] at formed
      change C.actsFormed (first ++ taken) = true at formed
      rw [actsFormed_append, Bool.and_eq_true] at formed
      exact leaves_present allTaken formed.2 x early
    obtain ⟨ver, there⟩ := legs_present known.laws known.formed known.states
      (stated_or_stays accepts reads) legs state all x (perm.mem_iff.mpr later)
    change (x, ver) ∈ T.readMeasures.roots at there
    rw [kept.roots] at there
    unfold T at there
    rw [State.applyAll_append] at there
    exact ⟨ver, Formed.leaves_roots allTaken _ there⟩
  obtain ⟨U, stateU, narrow⟩ := legs_narrows known.laws known.formed known.states
    (stated_or_stays accepts reads) legs state all
  refine ⟨U, stateU, fun x mem => ?_⟩
  obtain ⟨ver, there⟩ := narrow.roots x mem
  change (x.1, ver) ∈ (T.readMeasures.applyAll gone).roots at there
  rw [leaves_perm perm all, (leaves_same allLate kept.roots kept.known).1] at there
  refine ⟨(x.1, ver), ?_, rfl⟩
  rw [← whole, ← List.append_assoc, State.applyAll_append C (first ++ taken) late]
  exact there

/-- Once the operation result has been used, the ordinary row rules give
both the store at the moment and every order of the remaining scope ends. -/
theorem operation_cleanup {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st : State (R.setting src)}
    {inputs args : SValuation → Prop} {a : ArrivalAt (R.setting src)}
    (here : Here R src m prior s f strand fn s0 st inputs) (kept : OthersKeep R src env m prior)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events ctl)
    {d : SymEdge (R.setting src)} {first : List (Act (R.setting src))} {own extra roots aside : List String}
    (going : GoingCut R src m prior s f S args (some a) strand.reach d store events ctl
      first own extra roots aside b out)
    (fromRow : ∀ r ∈ (S.applyAll first).roots, referentBinding r.1 = none ∨ ∃ y ∈ st.roots, y.1 = r.1)
    (present : ∀ x ∈ roots, ∃ ver, (x, ver) ∈ (S.applyAll first).roots)
    (held : List String)
    (spent : ∀ x ∈ held, referentBinding x = none ∧
      Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct x)) :
    let owed := leftOwed strand.reach (S.applyAll d.acts) f.readAct ctl
    OwnPlaces f.readAct (S.applyAll first) b ∧
    Reader.holdsAt (S.applyAll first) (rowStore store owed) b = true ∧
    ∀ rest, List.Perm rest ((extra ++ roots ++ held).map Act.leave) → ∃ last,
      LeavesIn f.readAct (rowTrace m s store events owed) ((own ++ roots).map (Root.binding f.readAct))
        (S.applyAll first) rest b last := by
  have places := end_places here kept fromRow going.places
  have logged := row_logged (h.runsAt free reach) here.ready here.at_ row
  have recording := ExitHistory.recording (h.runsAt free reach).source
  have whole := end_whole here (h.runsAt free reach) kept fromRow going.places row going.left
  have quiet := owed_unbound strand.reach (S.applyAll d.acts) f.readAct ctl
  have plain := machine_plain h.static
    (fun u src before step => h.contexts.places u _ src before (free u before) step) reach
  have hidden : ∀ {x}, ¬ OpenName x → Unreferred (m.afterRow s store events).trace (.binding f.readAct x) :=
    fun no => row_unreferred h.static plain row no
  refine ⟨places, end_holds going.left places
    (fun x _ mem => end_empty here (h.runsAt free reach) row _ (going.only x mem)) ?_, ?_⟩
  · intro p held there _ q sel x mem
    have no : ¬ OpenName x := by
      rcases going.left.apart x mem with ⟨only, _⟩ | ⟨no, _⟩
      · exact only.reserved
      · exact no
    exact away_unreferred logged (hidden no) there q sel
  · have saved : ∀ x ∈ held, referentBinding x = none ∧
        Unselected (rowTrace m s store events (leftOwed strand.reach (S.applyAll d.acts) f.readAct ctl))
          (.binding f.readAct x) := by
      intro x mem
      refine ⟨(spent x mem).1, ?_⟩
      rw [rowTrace, afterRow_events]
      refine unselected_records m s _ (spent x mem).2 ?_
      intro q ts base bind
      obtain ⟨_, impossible⟩ := quiet _ bind
      cases impossible
    refine going_leaves_with h.validity recording going.toGoingFrom rfl ?_ whole logged
      (fun x mem => (owed_unreferred quiet (hidden (going.only x mem).reserved)).unselected) held saved
    intro x mem off
    rcases List.mem_append.1 mem with hiddenName | leaves
    · rcases going.hidden x hiddenName with ⟨no, _⟩ | ⟨⟨y, hy, eq⟩, _⟩
      · exact owed_unreferred quiet (hidden no)
      · rw [going.ordered] at hy
        exact absurd eq (off y (left_roots hy).1)
    obtain ⟨ver, there⟩ := present x leaves
    exact absurd rfl (off (x, ver) there)

/-- Read the moment of the actual control. A join uses the machine
entering the wait. A scope exit records just the consumptions owed for
owners still represented by the state. -/
theorem operation_moment {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    {d : SymEdge (R.setting src)} {inputs : SValuation → Prop} {a : ArrivalAt (R.setting src)}
    {first : List (Act (R.setting src))} {own extra roots aside : List String}
    (going : GoingCut R src made earlier s g S inputs (some a) strand.reach d store events ctl
      first own extra roots aside b out)
    (caller : d.dst.caller = g.point.caller) (point : f.point = d.dst)
    {U : State (R.setting src)} (state : R.stateAt src (SPt.of f.point) = some U)
    (fewer : ∀ x ∈ U.roots, ∃ y ∈ (S.applyAll d.acts).roots, y.1 = x.1) :
    let owed := leftOwed strand.reach (S.applyAll d.acts) g.readAct ctl
    R.Moment src m prior s f { trace := rowTrace made s store events owed, store := rowStore store owed }
      ((own ++ roots).map (Root.binding f.readAct)) := by
  rcases going.leads with ⟨rfl | rfl, none_⟩ | ⟨rel, rfl⟩
  · rw [none_]
    obtain ⟨_, saved, trace, moment⟩ := ListCalls.goto_arrival h free ex ready arrives row caller
    have view : m.view = { trace := rowTrace made s store events [], store := rowStore store [] } := by
      change ({ trace := m.trace, store := m.store } : MomentView) = _
      rw [saved, trace]
      unfold rowTrace
      rw [List.append_nil] <;> rfl
    rw [view] at moment
    exact moment
  · rw [none_]
    obtain ⟨n, sub, step, _⟩ := left_by (h.lands free ex) ex ready arrives row
    obtain ⟨_, _, _, _, _, _, saved, trace⟩ := join_step row.ready row.running row.row step
    refine .inr ⟨_, _, _, _, _, _, _, row, rfl, n, sub, ?_⟩
    change ({ trace := rowTrace made s store events [], store := rowStore store [] } : MomentView) =
      { trace := n.trace, store := n.store }
    rw [saved, trace]
    unfold rowTrace
    rw [List.append_nil] <;> rfl
  · have kept := going.kept_versions (T := U) (by rw [← point]; exact state)
    have owes := owed_next (r := strand.reach) (rel := rel) (act := f.readAct) state fewer kept
    refine .inr ⟨_, _, _, _, _, _, _, row, rfl, ?_⟩
    unfold Reader.leftView
    dsimp only [leftOwed, List.nil_append]
    rw [row.own, owes]

/-- Compare the slots at the measured state, using the valuations admitted
by the very acts which take the early scope ends. -/
def SlotsAfterLeaves (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt)
    (S : State (R.setting src)) (taken : List (Act (R.setting src)))
    (b : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop :=
  ∀ last vs, ActsTaken (R.setting src) S taken b last out vs →
    ∀ v, vs v → CoversUnder (R.setting src) (S.applyAll taken).readMeasures last v →
      slotsAgree (R.setting src) (S.applyAll taken).readMeasures v (R.reading src m prior s f) f.readAct
        (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
          (Code.rowAt (R.code src) f.point f.act) f.point f.readAct) = true

theorem SlotsAfterLeaves.empty {taken : List (Act (R.setting src))}
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = []) :
    SlotsAfterLeaves R src m prior s f S taken b out := by
  intro last vs acts v hv cover
  rw [empty]
  rfl

theorem measured_at (laws : StateLaws (R.setting src)) (wf : S.WellFormed = true)
    {late : List (Act (R.setting src))} (all : AllLeave late)
    (leaves : ∀ rest, List.Perm rest late → ∃ last, LeavesIn f.readAct t.trace ends S rest b last)
    (holds : Reader.holdsAt S t.store b = true)
    (same : SameOn (ReadUnder (S.applyAll late) b) b.store m.store)
    (versions : ∀ v, out v → CoversUnder (R.setting src) S b v →
      versionsFollow (R.setting src) (S.applyAll late) v b = true)
    (slots : ∀ v, out v → CoversUnder (R.setting src) S.readMeasures b v →
      slotsAgree (R.setting src) S.readMeasures v (R.reading src m prior s f) f.readAct
        (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
          (Code.rowAt (R.code src) f.point f.act) f.point f.readAct) = true) :
    TakenAt R src m prior s f S.readMeasures late b out t ends := by
  have kept := readMeasures_kept S
  have more := StateProof.measuresCover laws wf
  have narrow := narrows_same wf more.1 kept.roots kept.known
  obtain ⟨roots, known⟩ := leaves_same all kept.roots kept.known
  refine ⟨?_, holds_down narrow holds, ?_, ?_, slots⟩
  · intro rest perm
    obtain ⟨last, chain⟩ := leaves rest perm
    exact ⟨last, leavesIn_down chain narrow fun x mem _ => ⟨x.2, by rw [kept.roots]; exact mem⟩⟩
  · unfold ReadUnder
    rw [roots]
    exact same
  · intro v hv cover
    refine follows_same (leaves_wellFormed all wf) (leaves_wellFormed all more.1) ?_ roots known
      (fun _ _ => rfl) (versions v hv (covers_down laws wf cover)) (leaves_covers all cover)
    rw [(leaves_state all S).1, (leaves_state all S.readMeasures).1]
    exact more.2.1.1.1

/-- Every leaving on an edge uses the same decision about passing a header. -/
theorem scopes_together {σ : StateSetting} {e : SymEdge σ} {first acts taken late : List (Act σ)}
    (split : walkLeaves e acts = (late, first ++ taken)) (all : AllLeave taken) :
    taken = [] ∨ late = [] := by
  unfold walkLeaves at split
  rw [List.partition_eq_filter_filter] at split
  obtain ⟨left, right⟩ := Prod.mk.inj split
  cases passes : e.passed.isEmpty with
  | true =>
    right
    rw [← left]
    refine List.filter_eq_nil_iff.2 fun act _ => ?_
    cases act <;> simp [passes]
  | false =>
    left
    apply List.eq_nil_iff_forall_not_mem.2
    intro act mem
    have there := List.mem_append_right first mem
    rw [← right] at there
    obtain ⟨x, rfl⟩ := all act mem
    have off := (List.mem_filter.1 there).2
    simp [passes] at off

theorem finish_scopes (laws : StateLaws (R.setting src)) (wf : S.WellFormed = true)
    {taken late : List (Act (R.setting src))} (together : taken = [] ∨ late = [])
    (leaves : ∀ rest, List.Perm rest (taken ++ late) → ∃ last, LeavesIn f.readAct t.trace ends S rest b last)
    (holds : Reader.holdsAt S t.store b = true)
    (same : SameOn (ReadUnder (S.applyAll (taken ++ late)) b) b.store m.store)
    (versions : ∀ v, out v → CoversUnder (R.setting src) S b v →
      versionsFollow (R.setting src) (S.applyAll (taken ++ late)) v b = true)
    (slots : SlotsAfterLeaves R src m prior s f S taken b out) :
    ∃ last vs, ActsTaken (R.setting src) S taken b last out vs ∧
      last = { b with history := last.history } ∧
      TakenAt R src m prior s f (S.applyAll taken).readMeasures late last vs t ends := by
  rcases together with rfl | rfl
  · obtain ⟨_, chain⟩ := leaves late (.refl _)
    exact ⟨b, out, .nil _ _ _, rfl, measured_at laws wf (leavesIn_all chain) leaves holds same versions
      (slots b out (.nil _ _ _))⟩
  rw [List.append_nil] at leaves same versions
  obtain ⟨last, chain⟩ := leaves taken (.refl _)
  obtain ⟨vs, acts⟩ := leaves_taken chain (.refl _) out
  have formed := leaves_wellFormed (leavesIn_all chain) wf
  have eq := leavesIn_same chain
  refine ⟨last, vs, acts, eq, measured_at laws formed (fun _ mem => by cases mem) ?_
    (leavesIn_holds chain holds) ?_ ?_ (slots last vs acts)⟩
  · intro rest perm
    obtain rfl := perm.eq_nil
    exact ⟨last, .nil _ _ (leavesIn_last chain)⟩
  · rw [eq]
    exact same
  · exact follow_on (later := []) chain acts (fun _ mem => by cases mem) formed versions

/-- Symbolic leaves remove their bindings. Machine scope ends can also
name retained bindings whose versions must survive at the destination. -/
theorem finish_walk (laws : StateLaws (R.setting src))
    {e : SymEdge (R.setting src)} {acts first taken late : List (Act (R.setting src))}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} {own names roots : List String}
    (split : walkLeaves e acts = (late, first ++ taken))
    (whole : taken ++ late = names.map Act.leave)
    (walk : ActsTaken (R.setting src) S first a b inputs out) (kept : a.sameBut b)
    (wf : (S.applyAll first).WellFormed = true)
    (formal : ∀ x ∈ names, (S.applyAll first).formal? x = none)
    (follow : ∀ v, out v → CoversUnder (R.setting src) (S.applyAll first) b v →
      versionsFollow (R.setting src) (S.applyAll first) v b = true)
    (survive : ∀ U, R.stateAt src (SPt.of f.point) = some U →
      ∀ x ∈ own ++ roots, ∀ y ∈ (S.applyAll (first ++ names.map Act.leave)).roots,
        y.1 = x → (U.rootVer x).isSome = true)
    (moment : R.Moment src m prior s f t ((own ++ roots).map (Root.binding f.readAct)))
    (leaves : ∀ rest, List.Perm rest (names.map Act.leave) → ∃ last,
      LeavesIn f.readAct t.trace ((own ++ roots).map (Root.binding f.readAct)) (S.applyAll first) rest b last)
    (holds : Reader.holdsAt (S.applyAll first) t.store b = true)
    (same : SameOn (ReadUnder ((S.applyAll first).applyAll (names.map Act.leave)) b) b.store m.store)
    (slots : SlotsAfterLeaves R src m prior s f (S.applyAll first) taken b out) :
    let T := (S.applyAll (walkLeaves e acts).2).readMeasures
    ∃ last vs view gone, ActsTaken (R.setting src) S (walkLeaves e acts).2 a last inputs vs ∧
      a.sameBut last ∧ R.Moment src m prior s f view gone ∧
      TakenAt R src m prior s f T (walkLeaves e acts).1 last vs view gone ∧
      ∀ U, R.stateAt src (SPt.of f.point) = some U →
        ∀ x ∈ (T.applyAll (walkLeaves e acts).1).roots, Root.binding f.readAct x.1 ∈ gone →
          ∃ ver, (x.1, ver) ∈ U.roots := by
  have all : AllLeave (taken ++ late) := by
    rw [whole]
    intro act mem
    obtain ⟨x, _, eq⟩ := List.mem_map.mp mem
    exact ⟨x, eq.symm⟩
  have together := scopes_together split (fun act mem => all act (List.mem_append_left _ mem))
  rw [← whole] at leaves same
  obtain ⟨last, vs, more, eq, landed⟩ := finish_scopes (prior := prior) laws wf together leaves holds same
    (fun v hv cover => by rw [whole]; exact leaves_follow names formal (follow v hv cover)) slots
  rw [split]
  dsimp only
  rw [State.applyAll_append]
  refine ⟨last, vs, _, _, walk.append more, ?_, moment, landed, ?_⟩
  · rw [eq]
    exact kept
  intro U state x mem ended
  have measures := readMeasures_kept ((S.applyAll first).applyAll taken)
  have later : AllLeave late := fun act h => all act (List.mem_append_right _ h)
  rw [(leaves_same later measures.roots measures.known).1, ← State.applyAll_append, whole,
    ← State.applyAll_append] at mem
  obtain ⟨name, hn, equal⟩ := List.mem_map.mp ended
  obtain rfl := (Root.binding.inj equal).2
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (survive U state _ hn x mem rfl)
  exact ⟨ver, StateProof.mem_of_lookup _ found⟩

end Kernel.DescribeProof.InPlaceCalls
