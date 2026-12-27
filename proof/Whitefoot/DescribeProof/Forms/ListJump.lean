import Whitefoot.DescribeProof.Forms.Closed
import Whitefoot.DescribeProof.Forms.ListTypes

/-!
# A result slot written before a jump (#2122)

The evaluated expression may exchange values. Use the logged final
store to recover each last binding, even if the expression wrote
through a reference. The slot itself is outside the roots of the state.
-/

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
        (hiddenSlots (R.params src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) n f.act) n f.readAct) = true)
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
  have own := end_places here others premises.laws closed formed places
  have logged := row_logged premises free reach here.ready here.at_ row
  have plain := machine_plain premises free reach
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
      exact away_unreferred logged (row_unreferred premises plain row hidden) there q sel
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
    have recording := ExitHistory.recording (Others.owned_reached premises free reach).1
    have whole := end_whole here premises free reach others closed formed places row left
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

end Kernel.FormsProof.ListStage
