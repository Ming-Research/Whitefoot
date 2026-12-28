import Whitefoot.DescribeProof.Forms.ListStages
import Whitefoot.DescribeProof.Forms.ObjectEdge
import Whitefoot.DescribeProof.Forms.HandleSlot
import Whitefoot.DescribeProof.Forms.Hidden
import Whitefoot.TypeProof.BoundaryDecode
import Whitefoot.DescribeProof.Forms.Owned
import Whitefoot.DescribeProof.Forms.Holes

/-!
# Filling a slot of a returned list (part L8, #2122)

A creation or share writes a handle to the result slot. The edge makes a
value of its own there, without declaring a source binding. The content
known at that act and the handle written by the control agree. Earlier
slots survive both the write and the creation of a new object's state.
-/

namespace Kernel.FormsProof.ListStage

open DescribeProof StrandLocal

variable {act : ActId} {i : Nat} {u t : Store} {h : Held}

/-- Only the slot at the current ordinal can change. -/
theorem earlier_slot (put : u.put (listSlot act i) (some h) = some t) {j : Nat} (lt : j < i) :
    t.get? (listSlot act j) = u.get? (listSlot act j) := by
  apply StateProof.get?_put_apart put
  unfold listSlot Place.binding
  apply overlaps_root
  intro eq
  have same : i = j := Nat.repr_inj.mp (Formed.append_cancel "#list" (Root.binding.inj eq).2)
  exact (Nat.ne_of_lt lt) same.symm

variable {R : Reader} {src : SourceProgram} {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {strand st1 : Strand SourcePt} {fn : SourceFn} {s0 e : Tree}
  {st0 : State (R.setting src)} {inputs out : SValuation → Prop} {es : List Tree} {second : Bool}
  {a : ArrivalAt (R.setting src)} {acts : List (Act (R.setting src))} {x : String}

/-- The row wrote the value, or the control wrote it and may also have
set a state. The successor reads the same list in either case. -/
theorem filled_slots (here : Here R src m prior s f strand fn s0 st0 inputs)
    (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (stageAt : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (name : (listedValues (R.params src) (R.stateParams src) (R.source src) fn.name f.point.pos (scopeAt fn f.point.pos) es)[i]? = some x)
    (along : Along R src m prior s f st0 inputs acts a out) (edge : OnEdge R src f st0 acts)
    (named : ∀ op ∈ acts, naming op = true)
    (same : ∀ j, j < i → u.get? (listSlot f.readAct j) = (R.reading src m prior s f).store.get? (listSlot f.readAct j))
    (put : u.put (listSlot f.readAct i) (some h) = some t)
    (kept : ∀ j, m1.store.get? (listSlot f.readAct j) = t.get? (listSlot f.readAct j))
    (value : ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll acts) a v →
      contentIn (evalAll (R.setting src) v (st0.applyAll acts)) ((st0.applyAll acts).canon x) = some h) :
    let dst := { f.point with phase := afterListed es.length i }
    ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll acts) a v →
      slotsAgree (R.setting src) (st0.applyAll acts) v { a with store := m1.store } f.readAct
        (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) dst f.act) dst
          f.readAct) = true := by
  intro dst v holds covers
  obtain ⟨tail, mem⟩ := edge
  have formed := here.formed _ mem
  rw [actsFormed_append, Bool.and_eq_true] at formed
  refine after (b := { a with store := m1.store }) here reads stageAt (by unfold afterListed; split <;> omega) ?_
  rw [finished_count (List.getElem?_eq_some_iff.mp item).1]
  refine Recorded.finish ?_ name ?_ (value v holds covers)
  · refine keep laws along.taken here.wellFormed formed.1 named (before here stageAt) ?_ holds covers
    intro j lt
    exact (kept j).trans ((earlier_slot put lt).trans (same j lt))
  · exact (kept i).trans (StateProof.get?_put_self put)

/-- The machine's write in both object controls. A creation additionally
changes an object state, which is disjoint from every list slot. -/
def HandleRow (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (f : Frame SourcePt)
    (strand : Strand SourcePt) (u : Store) (events : List RowEvent) (i : Nat) (next : SourcePt) (o : ObjId) : Prop :=
  let ran := execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store []
  (∃ kind walk v, ran = .ok u events (.create kind walk v (listSlot f.readAct i) next) ∧
    o = (f.origin, (m.counts f.origin).creations)) ∨
  ran = .ok u events (.share o (listSlot f.readAct i) next)

theorem handle_step {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} {events : List RowEvent} {next : SourcePt} {o : ObjId}
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (here : Here R src m prior s f strand fn s0 st0 inputs)
    (step : stepBy (R.started src start received) env m s = some m1)
    (row : HandleRow R src m f strand u events i next o) :
    (∀ st1, m1.strand? s = some st1 →
      st1.goesOn = some { f with point := next } ∧ st1.owedPlaces = []) ∧
    ∃ written, u.put (listSlot f.readAct i) (some (.owned (.handle o))) = some written ∧
      ∀ j, m1.store.get? (listSlot f.readAct j) = written.get? (listSlot f.readAct j) := by
  have from_ := step_from premises free reach here.at_ step
  obtain ⟨run, callers, frames⟩ := ready_running reach here.ready here.at_
  unfold HandleRow at row
  dsimp only at row
  have goes : ∀ st1, m1.strand? s = some st1 →
      m1.strand? s = some { strand with
        steps := strand.steps + 1
        frames := { f with point := next } :: callers } →
      st1.goesOn = some { f with point := next } ∧ st1.owedPlaces = [] := by
    intro st1 found after
    obtain rfl := Option.some.inj (found.symm.trans after)
    exact ⟨by simp [Strand.goesOn, run.2.2.2.2.1], owes_none (st := strand) run.2.2.2.1⟩
  rcases row with ⟨kind, walk, v, created, rfl⟩ | shared
  · obtain ⟨_, written, _, put, kept, _, after⟩ := create_leaves from_ run frames created
    refine ⟨fun st1 found => goes st1 found after, ?_⟩
    exact ⟨written, put, fun j => kept.get? (r := (listSlot f.readAct j).root) [] (by intro eq; cases kind <;> cases eq)⟩
  · obtain ⟨put, _, after⟩ := share_leaves from_ run frames shared
    exact ⟨fun st1 found => goes st1 found after, _, put, fun _ => rfl⟩

theorem handle_written {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} {events : List RowEvent} {next : SourcePt} {o : ObjId}
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (here : Here R src m prior s f strand fn s0 st0 inputs)
    (step : stepBy (R.started src start received) env m s = some m1)
    (row : HandleRow R src m f strand u events i next o) :
    ∃ written, u.put (listSlot f.readAct i) (some (.owned (.handle o))) = some written ∧
      ∀ j, m1.store.get? (listSlot f.readAct j) = written.get? (listSlot f.readAct j) :=
  (handle_step premises free reach here step row).2

section Handles

variable {w : Witness R} {permits : HostPermits} {env : Env}
  {start : EntryStart} {received : start.Formed} {events : List RowEvent} {o : ObjId}
  {ty : (R.setting src).Ty} {held : SValuation → Prop} {next : SourcePt}

/-- As in #2124's return proof, the ordinal contains digits alone. A
list slot is neither a parameter, a keyed binder, nor a referent. -/
theorem slot_absent (premises : DescribePremises w permits src env start received)
    (here : Here R src m prior s f strand fn s0 st0 inputs) (i : Nat) :
    ∀ r ∈ st0.roots, r.1 ≠ s!"#list{i}" := by
  have chars : (s!"#list{i}").toList = "#list".toList ++ (toString i).toList := by
    show ("#list" ++ toString i).toList = _
    rw [String.toList_append]
  have free : ∀ c, c ∉ "#list".toList → c.isDigit = false → c ∉ (s!"#list{i}").toList := by
    intro c no digit mem
    rw [chars] at mem
    exact Bool.false_ne_true (digit.symm.trans (L3.digits_toList i c ((List.mem_append.1 mem).resolve_left no)))
  have apart : ∀ x q, s!"#list{i}" ≠ binderName x q := by
    intro x q eq
    refine free '@' (by decide +kernel) (by decide) ?_
    rw [eq, RootTypes.binder_chars]
    exact List.mem_append_right _ List.mem_cons_self
  intro r mem same
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (ExitProof.lookup_isSome_of_mem (b := r.2) mem)
  have named := (RootTypes.roots_named R src premises.accepts premises.reads premises.laws here.mem).1
    f.point here.named here.caller st0 here.state r.1 ver found
  rw [same] at named
  rcases named with bind | ⟨y, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, _, _, _, eq⟩
  · rcases RootTypes.binding_root premises.reads here.mem bind with param | ⟨_, _, eq, _⟩
    · refine RootTypes.param_char premises.reads here.mem param (c := '#') (by decide) ?_
      rw [chars]
      exact List.mem_append_left _ (by decide +kernel)
    · exact apart _ _ eq
  · refine free '^' (by decide +kernel) (by decide) ?_
    rw [eq, referentName, String.toList_append]
    exact List.mem_append_right _ (by decide +kernel)
  · exact apart _ _ eq
  · exact apart _ _ eq

/-- At the start of the row, no state root occupies any result slot. -/
theorem slot_unplaced (premises : DescribePremises w permits src env start received)
    (others : OthersKeep R src env m prior) (here : Here R src m prior s f strand fn s0 st0 inputs) (i : Nat) :
    ∀ r ∈ st0.roots, ∀ p, (R.reading src m prior s f).place r.1 = some p →
      p.root ≠ (listSlot f.readAct i).root := by
  intro r mem p at_ is
  have own := others.placed s f here.ready st0 here.state r mem p at_ (.inl ⟨_, is⟩)
  exact slot_absent premises here i r mem (Root.binding.inj ((congrArg Place.root own).symm.trans is)).2

/-- The argument can take values, but it cannot introduce a reference to
the slot. Nor can its acts place a root at that binding. -/
theorem slot_separate (premises : DescribePremises w permits src env start received)
    (plain : m.Plain) (others : OthersKeep R src env m prior)
    (here : Here R src m prior s f strand fn s0 st0 inputs) (i : Nat)
    (rootless : Formed.Rootless acts)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    {ctl : Control SourcePt}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok a.store events ctl) :
    SlotApart (st0.applyAll acts) (m.emit s (events.map RowEvent.toEvKind)).trace a (.binding f.act s!"#list{i}") := by
  have reserved : ¬ OpenName s!"#list{i}" := fun h =>
    h.apart "#list" (List.mem_cons_of_mem _ (by decide +kernel)) (by
      show "#list".toList <+: ("#list" ++ toString i).toList
      rw [String.toList_append]
      exact List.prefix_append _ _)
  have records := (SiteCode.rowAt_plain premises.contexts.names f.point f.act).checked _ _ _ _ _ plain.store
    (fun _ none_ => by cases none_) row
  refine ⟨fun r v ts there targets => ?_, ?_, fun r mem p at_ is => ?_⟩
  · have open_ : v.Plain := records.2.1 r v there
    refine ⟨fun q hq => open_root reserved (open_ q ?_), fun q hq => open_root reserved (open_ q ?_)⟩
    · unfold Held.places
      rw [targets]
      exact List.mem_append_left _ hq
    · exact List.mem_append_right _ hq
  · have un := row_unreferred premises plain row reserved (s := s) (act := f.act)
    rwa [afterRow_events] at un
  · obtain ⟨r', mem', eq⟩ := rootless_roots rootless st0 r mem
    rw [← eq, places] at at_
    rw [← here.own] at is
    exact slot_unplaced premises others here i r' mem' p at_ is

/-- An object control and the edge's own-value act agree on the exact
handle. In particular a creation cannot choose a different fresh object. -/
theorem handle_taken (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
    (others : OthersKeep R src env m prior)
    (here : Here R src m prior s f strand fn s0 st0 inputs)
    (step : stepBy (R.started src start received) env m s = some m1)
    (row : HandleRow R src m f strand a.store events i next o)
    (content : m1.store.get? (listSlot f.readAct i) = some (.owned (.handle o)))
    (along : Along R src m prior s f st0 inputs acts a held) (rootless : Formed.Rootless acts)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (formed : (Act.own x ty).formedIn (st0.applyAll acts) = true)
    (typed : ∀ obj, typedHeld (R.setting src) (.owned (.handle obj)) ty = true)
    (valid : ValidAs m s f.readAct events (st0.applyAll acts) a) :
    ObjectTaken R src m prior s f st0 inputs m1 next (acts ++ [.own x ty]) a
      (FromKnown (st0.applyAll acts) (.own x ty) a a held x (.owned (.handle o))) ∧ EndsQuiet m m1 s events := by
  have plain := machine_plain premises free reach
  unfold HandleRow at row
  dsimp only at row
  rw [here.own] at row content
  change m1.store.root? (.binding f.act s!"#list{i}") = _ at content
  rcases row with ⟨kind, walk, v, created, _⟩ | shared
  · have apart := slot_separate premises plain others here i rootless places created
    obtain ⟨obj, taken, stored, quiet⟩ := created_kept premises free reach within others here.ready here.at_ along
      rootless places formed typed valid apart created step
    have same : obj = o := Owned.handle.inj (Held.owned.inj (Option.some.inj (stored.symm.trans content)))
    exact ⟨same ▸ taken, quiet⟩
  · have apart := slot_separate premises plain others here i rootless places shared
    obtain ⟨taken, _, quiet⟩ := shared_kept premises free reach here.ready here.at_ along places formed typed valid
      apart shared step
    exact ⟨taken, quiet⟩

end Handles

/-- An object event takes the edge to the next expression or to the
return of the list. The only new name is the handle of this very event.
The final leaves of held operands are handled by `object_edge`. -/
theorem object_finished {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} {events : List RowEvent} {o : ObjId}
    {edge : SymEdge (R.setting src)} {gone : List String} {ty : (R.setting src).Ty} {held : SValuation → Prop}
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
    (writes : WritesTake R src env start m prior)
    (here : Here R src m prior s f strand fn s0 st0 inputs)
    (stageAt : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (name : (listedValues (R.params src) (R.stateParams src) (R.source src) fn.name f.point.pos (scopeAt fn f.point.pos) es)[i]? = some x)
    (step : stepBy (R.started src start received) env m s = some m1)
    (row : HandleRow R src m f strand a.store events i { f.point with phase := afterListed es.length i } o)
    (same : ∀ j, j < i → a.store.get? (listSlot f.readAct j) =
      (R.reading src m prior s f).store.get? (listSlot f.readAct j))
    (onEdge : OnEdge R src f st0 (acts ++ [.own x ty]))
    (rootless : Formed.Rootless acts)
    (others : OthersKeep R src env m prior)
    (along : Along R src m prior s f st0 inputs acts a held)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (typed : ∀ obj, typedHeld (R.setting src) (.owned (.handle obj)) ty = true)
    (valid : ValidAs m s f.readAct events (st0.applyAll acts) a)
    (refs : gone ≠ [] → RefsLast (st0.applyAll acts) f.readAct (m.emit s (events.map RowEvent.toEvKind)).trace a)
    (left : ∀ y ∈ gone, a.place y = some (.binding f.readAct y) ∧
      (st0.applyAll (acts ++ [.own x ty])).formal? y = none ∧
      Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct y))
    (member : edge ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (made : edge.acts = (acts ++ [.own x ty]) ++ gone.map .leave)
    (dst : edge.dst = { f.point with phase := afterListed es.length i })
    (noCall : edge.call = none) (noExit : edge.exit = none) (noState : edge.opens = [])
    (found : m1.strand? s = some st1) (on : st1.goesOn = some g) :
    R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨written, put, kept⟩ := handle_written premises free reach here step row
  have own : (Act.own x ty).formedIn (st0.applyAll acts) = true := by
    obtain ⟨tail, mem⟩ := onEdge
    have formed := here.formed _ mem
    rw [actsFormed_append, Bool.and_eq_true, actsFormed_append, Bool.and_eq_true] at formed
    have one := formed.1.2
    rw [State.actsFormed, Bool.and_eq_true] at one
    exact one.1
  have content := (kept i).trans (StateProof.get?_put_self put)
  obtain ⟨taken, quiet⟩ := handle_taken premises free reach within others here step row content along rootless places own
    typed valid
  have last : gone ≠ [] → RefsLast (st0.applyAll (acts ++ [.own x ty])) f.readAct m1.trace a := by
    intro nonempty
    apply quiet.last (R := R) (src := src)
    unfold RefsLast
    rw [slot_roots]
    exact refs nonempty
  have all : Formed.Rootless (acts ++ [.own x ty]) :=
    Formed.rootless_append rootless (Formed.rootless_one rfl)
  refine object_edge made taken last (fun y hy => ⟨(left y hy).1, (left y hy).2.1,
    quiet.unselected (left y hy).2.2⟩) premises.validity ?_ here.fn_ member noCall noExit noState here.started
    (fun _ mem => (all.within.leaves mem).elim) ?_ dst rfl ?_ found on
  · intro z store evs entry args dest next rel at_ ran
    obtain rfl := Option.some.inj (here.at_.symm.trans at_)
    rcases row with ⟨_, _, _, created, _⟩ | shared
    · rw [created] at ran
      cases ran
    · rw [shared] at ran
      cases ran
  · refine along_follows premises.laws writes here.ready here.wellFormed here.formed here.follows taken.along onEdge
      ?_ ?_ ?_
    · intro op mem
      have quiet := all op mem
      cases op <;> first | rfl | exact quiet
    · intro op mem cross
      rw [all.within op mem] at cross
      cases cross
    · intro pre root post splitAt
      apply False.elim
      apply all.within.leaves (root := root)
      rw [splitAt]
      exact List.mem_append_right _ List.mem_cons_self
  · refine filled_slots (m1 := m1) here premises.reads premises.laws stageAt item name taken.along onEdge
      (rootless_naming all) same put kept ?_
    intro v holds _
    rw [State.applyAll_append]
    exact own_known own holds

end Kernel.FormsProof.ListStage
