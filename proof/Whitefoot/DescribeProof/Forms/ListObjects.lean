import Whitefoot.DescribeProof.Forms.ListStages
import Whitefoot.DescribeProof.Forms.ObjectEdge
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
    (name : (listedValues (R.params src) (R.source src) f.point.pos (scopeAt fn f.point.pos) es)[i]? = some x)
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
        (hiddenSlots (R.params src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) dst f.act) dst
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
  (∃ walk v, ran = .ok u events (.create .shared walk v (listSlot f.readAct i) next) ∧
    o = (f.origin, (m.counts f.origin).creations)) ∨
  ran = .ok u events (.share o (listSlot f.readAct i) next)

theorem handle_written {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} {events : List RowEvent} {next : SourcePt} {o : ObjId}
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (here : Here R src m prior s f strand fn s0 st0 inputs)
    (step : stepBy (R.started src start received) env m s = some m1)
    (row : HandleRow R src m f strand u events i next o) :
    ∃ written, u.put (listSlot f.readAct i) (some (.owned (.handle o))) = some written ∧
      ∀ j, m1.store.get? (listSlot f.readAct j) = written.get? (listSlot f.readAct j) := by
  have from_ := step_from premises free reach here.at_ step
  obtain ⟨run, callers, frames⟩ := ready_running reach here.ready here.at_
  unfold HandleRow at row
  dsimp only at row
  rcases row with ⟨walk, v, created, rfl⟩ | shared
  · obtain ⟨_, written, _, put, kept, _⟩ := create_leaves from_ run frames created
    exact ⟨written, put, fun j => kept.get? (r := (listSlot f.readAct j).root) [] (by intro eq; cases eq)⟩
  · obtain ⟨put, _⟩ := share_leaves from_ run frames shared
    exact ⟨_, put, fun _ => rfl⟩

/-- An object event takes the edge to the next expression or to the
return of the list. The only new name is the handle of this very event.
The final leaves of held operands are handled by `object_edge`. -/
theorem object_finished {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} {events : List RowEvent} {o : ObjId}
    {edge : SymEdge (R.setting src)} {gone : List String} {ty : (R.setting src).Ty} {held : SValuation → Prop}
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (writes : WritesTake R src env start m prior)
    (here : Here R src m prior s f strand fn s0 st0 inputs)
    (stageAt : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (name : (listedValues (R.params src) (R.source src) f.point.pos (scopeAt fn f.point.pos) es)[i]? = some x)
    (step : stepBy (R.started src start received) env m s = some m1)
    (row : HandleRow R src m f strand a.store events i { f.point with phase := afterListed es.length i } o)
    (same : ∀ j, j < i → a.store.get? (listSlot f.readAct j) =
      (R.reading src m prior s f).store.get? (listSlot f.readAct j))
    (onEdge : OnEdge R src f st0 (acts ++ [.own x ty]))
    (rootless : Formed.Rootless acts)
    (taken : ObjectTaken R src m prior s f st0 inputs m1 { f.point with phase := afterListed es.length i }
      (acts ++ [.own x ty]) a (FromKnown (st0.applyAll acts) (.own x ty) a a held x (.owned (.handle o))))
    (refs : gone ≠ [] → RefsLast (st0.applyAll (acts ++ [.own x ty])) f.readAct m1.trace a)
    (left : ∀ y ∈ gone, a.place y = some (.binding f.readAct y) ∧
      (st0.applyAll (acts ++ [.own x ty])).formal? y = none ∧ Unselected m1.trace (.binding f.readAct y))
    (member : edge ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (made : edge.acts = (acts ++ [.own x ty]) ++ gone.map .leave)
    (dst : edge.dst = { f.point with phase := afterListed es.length i })
    (noCall : edge.call = none) (noExit : edge.exit = none) (noState : edge.opens = [])
    (found : m1.strand? s = some st1) (on : st1.goesOn = some g) :
    R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨written, put, kept⟩ := handle_written premises free reach here step row
  have all : Formed.Rootless (acts ++ [.own x ty]) :=
    Formed.rootless_append rootless (Formed.rootless_one rfl)
  refine object_edge made taken refs left premises.validity ?_ here.fn_ member noCall noExit noState here.started
    (fun _ mem => (all.within.leaves mem).elim) ?_ dst rfl ?_ found on
  · intro z store evs entry args dest next rel at_ ran
    obtain rfl := Option.some.inj (here.at_.symm.trans at_)
    rcases row with ⟨_, _, created, _⟩ | shared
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
    obtain ⟨tail, mem⟩ := onEdge
    have formed := here.formed _ mem
    rw [actsFormed_append, Bool.and_eq_true, actsFormed_append, Bool.and_eq_true] at formed
    have own : (Act.own x ty).formedIn (st0.applyAll acts) = true := (Bool.and_eq_true_iff.1 formed.1.2).1
    rw [State.applyAll_append]
    exact own_known own holds

end Kernel.FormsProof.ListStage
