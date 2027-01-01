module

public import Whitefoot.DescribeProof.Forms.Binding
public import Whitefoot.DescribeProof.Forms.Closed
public import Whitefoot.DescribeProof.Forms.ListTypes

/-!
# A result slot written before a jump (#2122)

The evaluated expression may exchange values. Use the logged final
store to recover each last binding, even if the expression wrote
through a reference. The slot itself is outside the roots of the state.
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof DescribeProof.Formed OtherSteps

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {strand st1 : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs out : SValuation → Prop} {a : ArrivalAt (R.setting src)}
  {acts : List (Act (R.setting src))} {events : List RowEvent} {t : Store} {gone aside : List String}
  {n : SourcePt} {edge : SymEdge (R.setting src)}

/-- A jump needs the same comparisons as a row that makes a handle.
The only machine change after the row is the successor point. -/
theorem jump_finished (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (writes : WritesTake R src env start m prior)
    (others : OthersKeep R src env m prior) (here : Here R src m prior s f strand fn s0 st0 inputs)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events (.goto n))
    (step : stepBy (R.code src) env m s = some m1)
    (along : Along R src m prior s f st0 inputs acts a out) (onEdge : OnEdge R src f st0 acts)
    (rootless : Rootless acts)
    (left : RowLeaves m s f.readAct events t (st0.applyAll acts) a [] aside [])
    (spent : ∀ z ∈ gone, (R.reading src m prior s f).place z = some (.binding f.readAct z) ∧
      referentBinding z = none ∧ Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct z))
    (member : edge ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (made : edge.acts = acts ++ gone.map .leave)
    (dst : edge.dst = n) (near : ({ f with point := n } : Frame SourcePt).readAct = f.readAct)
    (noCall : edge.call = none) (noExit : edge.exit = none) (noState : edge.opens = [])
    (slots : ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll acts) a v →
      slotsAgree (R.setting src) (st0.applyAll acts) v { a with store := t } f.readAct
        (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) n f.act) n f.readAct) = true)
    (found : m1.strand? s = some st1) (on : st1.goesOn = some g) :
    R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨st, callers, at_, mode, frames, pending, store, trace⟩ := goto_step here.ready here.at_ row step
  have formed : st0.actsFormed acts = true := by
    obtain ⟨after, mem⟩ := onEdge
    have all := here.formed _ mem
    rw [actsFormed_append, Bool.and_eq_true] at all
    exact all.1
  have places := fun r => (acts_keep premises.laws along.taken here.wellFormed formed along.admits).2.2 r
    (unplaced rootless r)
  have closed := Opening.closed_rootless rootless
  have fromRow := closed_roots premises.laws closed here.wellFormed formed
  have own := end_places here others fromRow places
  have logged := row_logged (premises.runsAt free reach) here.ready here.at_ row
  have plain := machine_plain premises.static
      (fun u source before step => premises.contexts.places u m source before (free u before) step) reach
  have beside : Beside f.readAct (aside ++ []) a.store t := by
    rw [List.append_nil]
    exact left.beside
  have taken : ObjectTaken R src m prior s f st0 inputs m1 n acts a out := by
    refine {
      along, places
      strand := ⟨st, callers, f.children, at_, mode, owes_none pending, frames⟩
      holds := ?_
      valid := ?_
      same := ?_
      follows := ?_ }
    · rw [store]
      refine end_holds left own (fun _ _ mem => by cases mem) ?_
      intro p v there _ q sel x mem
      have hidden : ¬ OpenName x := ((left.apart x mem).resolve_left fun h => by cases h.2).1
      exact away_unreferred logged (row_unreferred premises.static plain row hidden) there q sel
    · rw [trace]
      have valid := end_valid (t' := t) (ends := []) left fun x mem => absurd (mem_ended.1 mem).1 List.not_mem_nil
      rwa [List.append_nil] at valid
    · intro names
      rw [store]
      exact end_same (names := []) beside (fun _ mem => by cases mem) left.apart
        (fun _ mem => by cases mem) own
    · intro names v cover follows formal
      rw [store]
      exact end_follows (names := []) cover follows beside (fun _ mem => by cases mem) left.apart
        (fun _ mem => by cases mem) own formal
  refine object_edge made taken ?_ ?_ premises.validity
    (quiet_starts here.at_ row (q := n) (own := []) (roots := []) (.inl ⟨.inl rfl, rfl⟩) _)
    here.fn_ member noCall noExit noState here.started (fun _ mem => (rootless.within.leaves mem).elim)
    ?_ dst near (by rw [store]; exact slots) found on
  · intro _
    have recording := ExitHistory.recording (premises.runsAt free reach).owned.1
    have whole := end_whole here (premises.runsAt free reach) others fromRow places row left
    have last := end_refs (t' := t) recording logged left (fun _ mem => by cases mem) whole
    rw [trace]
    rwa [List.append_nil] at last
  · intro z mem
    obtain ⟨atZ, binding, quiet⟩ := spent z mem
    refine ⟨(places z).trans atZ, ?_, by rw [trace, afterRow_events]; exact quiet⟩
    exact ((states_referents premises.laws (acceptedCodeFormed R src premises.accepts premises.reads)
      (accepted_wellFormed R src premises.accepts premises.reads premises.laws) _ _ here.state).acts
        premises.laws (StateProof.Extend.wellFormed_iff.1 here.wellFormed) formed).own binding
  · refine along_follows premises.laws writes here.ready here.wellFormed here.formed here.follows along onEdge
      (fun op mem => closed_no_effect (closed op mem)) ?_ ?_
    · intro op mem cross
      rw [rootless.within op mem] at cross
      cases cross
    · intro pre root post splitAt
      exact (rootless.within.leaves (root := root) (by rw [splitAt]; simp)).elim

/-- A write to one reserved binding preserves validity at the state's
roots. The prefix through the write includes any new reference binding. -/
theorem write_slot {startRow next : Row SourcePt} {v : Held} {i : Nat}
    {st : State (R.setting src)} {Post : Store → List RowEvent → Control SourcePt → Prop} {Site : Prop}
    (plain : m.Plain) (safe : RowPlain startRow) (straight : strand.reach.redirect = [])
    (path : RowPrefix strand.reach startRow m.store (.write (listSlot f.readAct i) v next) a.store events)
    (valid : ValidAs m s f.readAct events st a)
    (absent : ∀ r ∈ st.roots, r.1 ≠ s!"#list{i}")
    (rest : ∀ u more, a.store.put (listSlot f.readAct i) (some v) = some u →
      RowLeaves m s f.readAct (events ++ more) u st a [] [s!"#list{i}"] [] →
      Does strand.reach Post Site next u (events ++ more)) :
    Does strand.reach Post Site (.write (listSlot f.readAct i) v next) a.store events := by
  have reserved : ¬ OpenName s!"#list{i}" := fun h =>
    h.apart "#list" (List.mem_cons_of_mem _ (by decide +kernel)) (by
      show "#list".toList <+: ("#list" ++ toString i).toList
      rw [String.toList_append]
      exact List.prefix_append _ _)
  have same : (listSlot f.readAct i).redirectBy strand.reach.redirect = listSlot f.readAct i := by
    rw [straight]
    rfl
  cases hd : ({ kind := .write, place := listSlot f.readAct i } : Access).defined a.store strand.reach.writeHolding with
  | false =>
    refine ⟨fun _ _ _ eq => ?_, fun _ eq owner => ?_⟩ <;> simp only [execRow, same, hd] at eq
    · cases eq
    · rw [← RowResult.stuck.inj eq, ownership_owns.2.2.2] at owner
      cases owner
  | true =>
    obtain ⟨u, put⟩ : ∃ u, a.store.put (listSlot f.readAct i) (some v) = some u := ⟨_, rfl⟩
    obtain ⟨more, added⟩ : ∃ more, RowEvent.ofWrite { kind := .write, place := listSlot f.readAct i }
        (listSlot f.readAct i) v = more := ⟨_, rfl⟩
    have path' := path.step (.write (a := { kind := .write, place := listSlot f.readAct i }) (by rw [same]) hd put)
    rw [added] at path'
    have before := open_apart (act := f.readAct) (prefix_plain safe plain.store path).2.2 reserved
    have after := open_apart (act := f.readAct) (prefix_plain safe plain.store path').2.2 reserved
    have kept := sameOn_put put
    have left : RowLeaves m s f.readAct (events ++ more) u st a [] [s!"#list{i}"] [] := by
      refine ⟨?_, sameOn_fewer kept (fun r off => off _ List.mem_cons_self),
        fun x mem => .inr (by rw [List.mem_singleton.1 mem]; exact ⟨reserved, absent⟩), fun _ _ mem => by cases mem⟩
      rw [List.append_nil]
      intro r mem
      refine (valid r mem).trans (valid_records_apart more (fun ev there => ?_)
        (unreferred_emit (reserved_unreferred plain reserved) before)
        (fun p ts b there => after p ts b (List.mem_append_right _ there))).symm
      rw [← added] at there
      rcases ofWrite_mem there with rfl | ⟨ts, rfl⟩
      · exact .inr rfl
      · exact fun eq => absent r mem (Root.binding.inj eq.symm).2
    have go := rest u more put left
    refine ⟨fun _ _ _ eq => ?_, fun _ eq => ?_⟩ <;> simp only [execRow, same, hd, put, added] at eq
    · exact go.1 _ _ _ eq
    · exact go.2 _ eq

/-- The row writes the expression's Held value without inspecting its
constructor. A later return checks for an owned value. -/
def ValueFilled (σ : StateSetting) (act : ActId) (i : Nat) (before after : Store) (ty : Option σ.Ty) : Prop :=
  Earlier act i before after ∧ ∃ h, after.get? (listSlot act i) = some h ∧
    ∀ t, ty = some t → typedHeld σ h t = true

theorem Filled.value {σ : StateSetting} {act : ActId} {i : Nat} {before after : Store} {ty : Option σ.Ty}
    (filled : Filled σ act i before after ty) : ValueFilled σ act i before after ty := by
  obtain ⟨same, w, read, typed⟩ := filled
  exact ⟨same, .owned w, read, typed⟩

theorem ValueFilled.kept {σ : StateSetting} {act : ActId} {i : Nat} {before written after : Store} {ty : Option σ.Ty}
    (filled : ValueFilled σ act i before written ty)
    (kept : ∀ j, j ≤ i → after.get? (listSlot act j) = written.get? (listSlot act j)) :
    ValueFilled σ act i before after ty := by
  obtain ⟨same, h, read, typed⟩ := filled
  exact ⟨fun j lt => (kept j (Nat.le_of_lt lt)).trans (same j lt), h, (kept i (Nat.le_refl i)).trans read, typed⟩

theorem ValueFilled.owned {σ : StateSetting} {act : ActId} {i : Nat} {before after : Store} {ty : Option σ.Ty}
    (filled : ValueFilled σ act i before after ty) {v : Owned}
    (got : after.get? (listSlot act i) = some (.owned v)) : Filled σ act i before after ty := by
  obtain ⟨same, h, read, typed⟩ := filled
  obtain rfl := Option.some.inj (read.symm.trans got)
  exact ⟨same, v, got, typed⟩

def WritesValue (R : Reader) (src : SourceProgram) (env : Env) (m : Machine SourcePt) (s : StrandId)
    (f : Frame SourcePt) (strand : Strand SourcePt) (i n : Nat) (ty : Option (R.setting src).Ty) : Prop :=
  ∀ t events ctl, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events ctl →
    ∀ m1 st1, stepBy (R.code src) env m s = some m1 → m1.strand? s = some st1 →
      st1.goesOn = some { f with point := { f.point with phase := afterListed n i } } ∧
      ValueFilled (R.setting src) f.readAct i m.store (m1.store.emptied st1.owedPlaces) ty

/-- For an ordinary expression the row itself fills the slot. Keep
the store just before that write to compare the earlier slots. -/
theorem value_takes {es : List Tree} {e stmt value : Tree} {second : Bool} {x tag : String}
    {i fuel : Nat} {rd : ActReads (R.setting src)} {written : Tree → Tree}
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (others : OthersKeep R src env m prior) (here : Here R src m prior s f strand fn s0 st0 inputs)
    (row : AtReads R src env start m prior s f st0 strand fn stmt rd fuel written)
    (stageAt : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (name : (listedValues (R.params src) (R.stateParams src) (R.source src) fn.name f.point.pos (scopeAt fn f.point.pos) es)[i]? = some x)
    (inside : (f.point.pos, written value) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd f.point.pos written value)
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel tag value =
      some (acts, x))
    (steps : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct rd.names fuel value fun h =>
        .write (listSlot f.readAct i) h (.finish (.goto { f.point with phase := afterListed es.length i })))
    (spent : ∀ u evs ctl, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok u evs ctl →
      ∀ z ∈ gone, (R.reading src m prior s f).place z = some (.binding f.readAct z) ∧
        referentBinding z = none ∧ Unselected (m.emit s (evs.map RowEvent.toEvKind)).trace (.binding f.readAct z))
    (member : edge ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (made : edge.acts = acts ++ gone.map .leave)
    (dst : edge.dst = { f.point with phase := afterListed es.length i })
    (noCall : edge.call = none) (noExit : edge.exit = none) (noState : edge.opens = []) :
    Continues R src env m prior s f strand ∧
      WritesValue R src env m s f strand i es.length (rd.exprTy value) := by
  have rootless := expr_rootless gives
  have onEdge : OnEdge R src f st0 acts := by
    obtain ⟨_, begins, _, mem⟩ := (here.listed premises.accepts premises.reads).2.1 edge member
    obtain ⟨after, eq⟩ := begins.1 _ _ made rootless.plain
    exact ⟨after, eq ▸ mem⟩
  have does : Does strand.reach (fun u evs ctl =>
      ctl = .goto { f.point with phase := afterListed es.length i } ∧
      ∃ b out h, Along R src m prior s f st0 inputs acts b out ∧
        b.store.put (listSlot f.readAct i) (some h) = some u ∧
        RowLeaves m s f.readAct evs u (st0.applyAll acts) b [] [s!"#list{i}"] [] ∧
        ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll acts) b v →
          StandsFor rd (st0.applyAll acts) value x v h)
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
    have stood := Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st0) (strand := strand)
      premises.validity
    rw [steps] at stood ⊢
    refine does_binding (binding_rows (premises.runsAt free reach) (premises.tries free) here.ready here.at_ here.reach_plain)
      (.inr ⟨_, rfl, fun _ => rfl⟩) stood.path fun present => ?_
    refine does_expr_typed row.expressions row.ordinary row.ready row.at_ row.fn_ row.reads inside origin gives here.along onEdge stood
      present fun h b out acc along _ after says => ?_
    rw [List.nil_append] at along after says
    refine write_slot (f := f) (a := b) (strand := strand) (i := i) (machine_plain premises.static
      (fun u source before step => premises.contexts.places u m source before (free u before) step) reach)
      (SiteCode.rowAt_plain premises.contexts.names f.point f.act) here.reach_plain after.path after.valid ?_
      fun u more put left => does_finish ⟨rfl, b, out, h, along, put, left, says⟩
    intro r mem
    obtain ⟨r', mem', eq⟩ := rootless_roots rootless st0 r mem
    rw [← eq]
    exact slot_absent premises here i r' mem'
  obtain ⟨tail, transfer⟩ := onEdge
  have formed := here.formed _ transfer
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have same : ∀ {b out}, Along R src m prior s f st0 inputs acts b out →
      Earlier f.readAct i m.store b.store := fun along j _ =>
    keeps_slot premises.laws along.taken here.wellFormed formed.1 along.admits rootless
      (slot_unplaced premises others here j)
  refine ⟨⟨fun u evs ctl ran => ?_, does.2⟩, ?_⟩
  rotate_left
  · intro u evs ctl ran m1 st1 step found
    obtain ⟨rfl, b, out, h, along, put, _, says⟩ := does.ok ran
    obtain ⟨st, callers, at_, mode, frames, pending, store, _⟩ := goto_step here.ready here.at_ ran step
    obtain rfl := Option.some.inj (found.symm.trans at_)
    refine ⟨by simp [Strand.goesOn, mode, frames], ?_⟩
    rw [owes_none pending, store]
    obtain ⟨v, hv, cov⟩ := (acts_covered premises.laws along.taken here.wellFormed formed.1 along.admits).2
    exact ⟨fun j lt => (earlier_slot put lt).trans (same along j lt), h, StateProof.get?_put_self put,
      (says v hv cov).2⟩
  obtain ⟨rfl, b, out, h, along, put, left, says⟩ := does.ok ran
  refine ⟨fun _ eq => (nomatch eq), fun _ _ _ eq => (nomatch eq), ?_⟩
  intro m1 st1 g step found on
  refine jump_finished premises free reach row.writes others here ran step along ⟨tail, transfer⟩ rootless left
    (spent _ _ _ ran) member made dst rfl noCall noExit noState ?_ found on
  exact filled_slots (m1 := { m with store := u }) here premises.reads premises.laws stageAt item name along
    ⟨tail, transfer⟩ (rootless_naming rootless) (same along) put (fun _ => rfl) (fun v hv cov => (says v hv cov).1)

end Kernel.FormsProof.ListStage
