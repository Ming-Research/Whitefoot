module

public import Whitefoot.DescribeProof.Forms.Leaving
public import Whitefoot.DescribeProof.Forms.ObjectEnd
public import Whitefoot.OwnProofs.ExitHoldPend

/-!
# The end of a row that completes an atomic statement (part L8, #2123)

The step ends the handle the statement counted as for each object it holds
(`complete_leaves`). It changes no store, and its records end the references of its
own strand into the states of those objects [SHARE-2] (`completes_valid`): those
that the states' roots leaving scope end in the symbolic state, one root after
another (`states_leave`). So the acts by which the roots leave lead to an arrival
that agrees with the machine after the step (`completed_taken`), where the roots
name just the objects held; two of them may name one object. Where the statement's
handle was the last, the strand still owes the object's end of life, which is the
release of no place.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof OtherSteps StateProof StrandLocal

/-! ## The machine -/

section Machine

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {Q : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}

/-- What completing the statement on the objects records: for each, its completion
and the end of the handle it counted as. -/
def Completes (s : StrandId) : List ObjId → History → History → Prop
  | [], t, u => u = t
  | o :: os, t, u => ∃ g, Completes s os
      (Creation.appendEvents (Creation.appendEvents t s g [.atomicEnd o]) s g [.handleEnd o]) u

omit [Code C P] [DecidableEq Ty] in
/-- The end of one handle records itself after the completion. -/
theorem ended_trace {x mc : Machine P} {o : ObjId} {pend : List Pending} (recording : x.record = true)
    (ended : endHandle (x.emit s [.atomicEnd o]) s o none = .ok (mc, pend)) :
    mc.trace = Creation.appendEvents (Creation.appendEvents x.trace s (x.originOf s) [.atomicEnd o]) s (x.originOf s)
      [.handleEnd o] ∧ mc.record = true := by
  simp only [endHandle] at ended
  repeat' split at ended
  all_goals first
    | (cases ended; done)
    | (cases ended
       refine ⟨?_, ?_⟩
       · simp only [Machine.emit, Machine.setObj, recording, ↓reduceIte]
         rfl
       · first
         | exact recording
         | simp [Machine.emit, Machine.setObj, recording])

omit [Code C P] [DecidableEq Ty] in
/-- A completion records just that. -/
theorem complete_trace : ∀ (os : List ObjId) {x mc : Machine P} {pend : List Pending}, x.record = true →
    completeStatement x s os = .ok (mc, pend) → Completes s os x.trace mc.trace
  | [], _, _, _, _, ok => by
    simp only [completeStatement] at ok
    cases ok
    exact rfl
  | o :: os, x, _, _, recording, ok => by
    simp only [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i ended
      split at ok
      · cases ok
      · rename_i rest
        cases ok
        obtain ⟨trace, record⟩ := ended_trace recording ended
        have more := complete_trace os record rest
        rw [trace] at more
        exact Exists.intro _ more

/-- The step of a completion leaves the store of its row and its own records. -/
theorem complete_leaves (hfrom : Q.run.StepFrom m s st m') (run : RunningFrame Q.code Q.env m s st f)
    (hfr : st.frames = f :: callers) {n : P}
    (hres : Q.result m st f = .ok store evs (.atomicEnd n)) :
    m'.store = store ∧
      Completes s st.holding (m.afterRow s store evs).trace m'.trace ∧
      ∃ st1, m'.strand? s = some st1 ∧ st1.mode = .run ∧ st1.owedPlaces = [] ∧
        st1.frames = { f with point := n } :: callers := by
  obtain rfl : st.id = s := ExitOthers.strand_id hfrom.2.2.1
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom hfrom run.2.2.2.1 run.2.2.2.2.1 hfr hres
  simp only [applyControl] at control
  split at control
  case h_2 => cases control
  rename_i mc pend ok
  cases control
  have found := RowControl.acting_found hfrom eq
    ((OwnStep.complete_strands st.holding ok).trans (Machine.afterRow_strands m st.id store evs)) rfl
  refine ⟨?_, ?_, _, found, run.2.2.2.2.1, ?_, rfl⟩
  · rw [eq]
    exact (StackOrder.complete_store st.holding ok).trans (Machine.afterRow_store m st.id store evs)
  · have traced := complete_trace st.holding ((Machine.afterRow_record _ _ _ _).trans hfrom.2.1.1) ok
    rw [eq]
    exact traced
  · show List.filterMap _ (pend ++ st.pending) = []
    rw [run.2.2.2.1, List.append_nil]
    refine List.filterMap_eq_nil_iff.2 fun it mem => ?_
    obtain ⟨_, _, rfl⟩ := Hold.completeStatement_pend _ _ _ _ ok it mem
    rfl

end Machine

/-! ## The references the completion ends -/

section History

variable {t u : History} {r : Root} {s : StrandId} {o : ObjId} {held : Held} {i : Nat} {ts : List Place}
  {base : RefSupport} {rs xs ys : List Root}

variable (ts base rs) in
/-- A reference with these targets and this support selects a place of one of the
roots. -/
abbrev Hits : Prop := ∃ q : Place, (q ∈ ts ∨ q ∈ base.places) ∧ q.root ∈ rs

theorem hits_append : Hits ts base (xs ++ ys) ↔ Hits ts base xs ∨ Hits ts base ys := by
  constructor
  · rintro ⟨q, sel, hit⟩
    rcases List.mem_append.1 hit with hit | hit
    · exact .inl ⟨q, sel, hit⟩
    · exact .inr ⟨q, sel, hit⟩
  · rintro (⟨q, sel, hit⟩ | ⟨q, sel, hit⟩)
    · exact ⟨q, sel, List.mem_append_left _ hit⟩
    · exact ⟨q, sel, List.mem_append_right _ hit⟩

/-- A reference stays valid at the end of scopes it selects no place of. -/
theorem scope_valid (last : lastBind t r = some (i, ts, base)) (off : r ∉ rs) :
    refValid (t.push (endOf rs)) r = true ↔ refValid t r = true ∧ ¬ Hits ts base rs := by
  have quiet : Unbinding (endOf rs) := fun _ _ _ h => nomatch h
  constructor
  · intro valid
    obtain ⟨old, spares, _⟩ := valid_of_push last quiet valid
    obtain ⟨one, two, _⟩ := spares (.scopeEnd rs) rfl
    have two : base.places.any (rangePathEnds (.scopeEnd rs)) = false := two
    refine ⟨old, ?_⟩
    rintro ⟨q, mem | mem, hit⟩
    · exact List.any_eq_false.1 one q mem (by simpa [invalidates, machineRel] using hit)
    · exact List.any_eq_false.1 two q mem (by simpa [rangePathEnds, invalidates, rangePathRel] using hit)
  · rintro ⟨old, spared⟩
    refine Creation.valid_push last old (endOf rs) (last_unbinding quiet) (fun ev h => ?_)
      (Creation.completes_none fun o ends => nomatch ends)
    have h : some (InvEv.scopeEnd rs) = some ev := h
    cases h
    refine ⟨List.any_eq_false.2 fun q mem => ?_, ?_, Bool.eq_false_iff.2 fun h => off (List.contains_iff_mem.1 h)⟩
    · have far : q.root ∉ rs := fun hit => spared ⟨q, .inl mem, hit⟩
      simpa [invalidates, machineRel] using far
    · show base.places.any (rangePathEnds (.scopeEnd rs)) = false
      refine List.any_eq_false.2 fun q mem => ?_
      have far : q.root ∉ rs := fun hit => spared ⟨q, .inr mem, hit⟩
      simpa [rangePathEnds, invalidates, rangePathRel] using far

/-- The records of one completion bind no reference. -/
theorem completed_last (g : StrandId) :
    lastBind (Creation.appendEvents (Creation.appendEvents t s g [.atomicEnd o]) s g [.handleEnd o]) r =
      lastBind t r := by
  rw [Creation.append_cons, Creation.append_nil, Creation.append_cons, Creation.append_nil,
    last_unbinding (e := ⟨s, .handleEnd o, g, false⟩) (fun _ _ _ h => nomatch h),
    last_unbinding (e := ⟨s, .atomicEnd o, g, false⟩) (fun _ _ _ h => nomatch h)]

/-- The records of one completion end the references of its strand into the
object's state, and no other. -/
theorem completed_valid (g : StrandId) (mine : r.strand? = some s) (last : lastBind t r = some (i, ts, base)) :
    refValid (Creation.appendEvents (Creation.appendEvents t s g [.atomicEnd o]) s g [.handleEnd o]) r = true ↔
      refValid t r = true ∧ ¬ Hits ts base [.state o] := by
  have completes : completesState r ts base ⟨s, .atomicEnd o, g, false⟩ = true ↔ Hits ts base [.state o] := by
    simp only [Hits, completesState, mine, beq_self_eq_true, Bool.true_and, List.any_eq_true, List.mem_append,
      beq_iff_eq, List.mem_singleton]
  have quiet : Unbinding (⟨s, .atomicEnd o, g, false⟩ : Event) := fun _ _ _ h => nomatch h
  have ends : refValid ((t.push ⟨s, .atomicEnd o, g, false⟩).push ⟨s, .handleEnd o, g, false⟩) r =
      refValid (t.push ⟨s, .atomicEnd o, g, false⟩) r :=
    valid_after_quiet (e := ⟨s, .handleEnd o, g, false⟩) (fun _ _ _ h => nomatch h) (by simp [invEvOf])
      fun _ h => nomatch h
  rw [Creation.append_cons, Creation.append_nil, Creation.append_cons, Creation.append_nil, ends]
  constructor
  · intro valid
    obtain ⟨old, _, calm⟩ := valid_of_push last quiet valid
    exact ⟨old, fun hit => Bool.false_ne_true (calm.symm.trans (completes.2 hit))⟩
  · rintro ⟨old, spared⟩
    exact Creation.valid_push last old _ (last_unbinding quiet) (fun ev h => by simp [invEvOf] at h)
      (Bool.eq_false_iff.2 fun hit => spared (completes.1 hit))

theorem completes_last : ∀ (os : List ObjId) {t : History}, Completes s os t u → lastBind u r = lastBind t r
  | [], _, done => by
    obtain rfl : u = _ := done
    rfl
  | _ :: os, _, done => by
    obtain ⟨g, rest⟩ := done
    exact (completes_last os rest).trans (completed_last g)

/-- So do those of a completion on several objects. -/
theorem completes_valid (mine : r.strand? = some s) : ∀ (os : List ObjId) {t : History}, Completes s os t u →
    lastBind t r = some (i, ts, base) →
      (refValid u r = true ↔ refValid t r = true ∧ ¬ Hits ts base (os.map Root.state))
  | [], _, done, _ => by
    obtain rfl : u = _ := done
    exact ⟨fun valid => ⟨valid, fun ⟨_, _, no⟩ => absurd no List.not_mem_nil⟩, And.left⟩
  | o :: os, t, done, last => by
    obtain ⟨g, rest⟩ := done
    rw [completes_valid mine os rest ((completed_last g).trans last), completed_valid g mine last]
    have split : Hits ts base ((o :: os).map Root.state) ↔ _ :=
      hits_append (xs := [.state o]) (ys := os.map Root.state)
    rw [split, not_or, and_assoc]

/-- A completion ends the references of its strand that the end of the scopes of the
same objects' states ends. -/
theorem completes_scope {os js : List ObjId} (mine : r.strand? = some s) (done : Completes s os t u)
    (same : ∀ i, i ∈ os ↔ i ∈ js) (off : ∀ o, r ≠ .state o) :
    refValid u r = refValid (t.push (endOf (js.map Root.state))) r := by
  have quiet : Unbinding (endOf (js.map Root.state)) := fun _ _ _ h => nomatch h
  have members : ∀ x, x ∈ os.map Root.state ↔ x ∈ js.map Root.state := fun x => by
    simp only [List.mem_map, same]
  rw [Bool.eq_iff_iff]
  cases last : lastBind t r with
  | none =>
    constructor
    · intro valid
      obtain ⟨_, _, _, eq⟩ := ConsumeKeeps.lastBind_of_valid valid
      rw [completes_last os done, last] at eq
      cases eq
    · intro valid
      obtain ⟨_, _, _, eq⟩ := ConsumeKeeps.lastBind_of_valid valid
      rw [last_unbinding quiet, last] at eq
      cases eq
  | some x =>
    obtain ⟨i, ts', base'⟩ := x
    have hits : Hits ts' base' (os.map Root.state) ↔ Hits ts' base' (js.map Root.state) := by
      simp only [Hits, members]
    rw [completes_valid mine os done last, scope_valid last (fun mem => by
      obtain ⟨o, _, eq⟩ := List.mem_map.1 mem
      exact off o eq.symm), hits]

theorem ended_both : held.endedBy (.scopeEnd (xs ++ ys)) =
    (held.endedBy (.scopeEnd xs) || held.endedBy (.scopeEnd ys)) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, ended_scope, ended_scope, ended_scope]
  exact hits_append (ts := held.targets.getD []) (base := held.support)

variable {σ : StateSetting} {hist : Array Event → σ.History} {S : State σ} {act : ActId} {a : ArrivalAt σ}

theorem state_apart {x : String} {os : List ObjId} : Root.binding act x ∉ os.map Root.state := fun mem => by
  obtain ⟨_, _, eq⟩ := List.mem_map.1 mem
  cases eq

/-- With the end of one more state's scope in its history an arrival is one that
state's root has left. -/
theorem state_left (reads : ReadsTrace σ hist) {gone : List ObjId}
    (valid : ∀ x ∈ S.roots, σ.refValid a.history (.binding act x.1) =
      refValid (t.push (endOf (gone.map Root.state))) (.binding act x.1))
    (refs : RefsLast S act t a) {root : String} (place : a.place root = some ⟨.state o, []⟩) :
    historyLeft S a { a with history := hist (t.push (endOf ((gone ++ [o]).map Root.state))) } root = true := by
  have leaving : a.leaving root = [.state o] := by simp [ArrivalAt.leaving, place]
  simp only [historyLeft, validAfter, leaving, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  intro x mem q at_
  refine .inr fun held there => ?_
  cases owned : held.targets.isNone with
  | true => exact .inl rfl
  | false =>
    obtain ⟨rfl, last⟩ := refs x mem q at_ held there owned
    refine .inr ?_
    have now := valid_scope (rs := (gone ++ [o]).map Root.state) last state_apart
    have before := valid_scope (rs := gone.map Root.state) last state_apart
    have both : held.endedBy (.scopeEnd ((gone ++ [o]).map Root.state)) =
        (held.endedBy (.scopeEnd (gone.map Root.state)) || held.endedBy (.scopeEnd [.state o])) := by
      rw [List.map_append]
      exact ended_both
    show σ.refValid (hist _) (.binding act x.1) = (σ.refValid a.history (.binding act x.1) && _)
    rw [(reads _ _).1, valid x mem, now, before, both, Bool.not_or, Bool.and_assoc]

/-- The roots placed at objects' states leave one after another. Each valuation
admitted after them has the contents of one admitted before. -/
theorem states_leave (reads : ReadsTrace σ hist) : ∀ (bs : List (String × ObjId)) {S : State σ} {a : ArrivalAt σ}
    {gone : List ObjId} {prior : SValuation → Prop},
    (∀ x ∈ S.roots, σ.refValid a.history (.binding act x.1) =
      refValid (t.push (endOf (gone.map Root.state))) (.binding act x.1)) →
    RefsLast S act t a → (∀ b ∈ bs, a.place b.1 = some ⟨.state b.2, []⟩) →
    ∃ h out, ActsTaken σ S (bs.map fun b => .leave b.1) a { a with history := h } prior out ∧
      (∀ x ∈ (S.applyAll (bs.map fun b => .leave b.1)).roots, σ.refValid h (.binding act x.1) =
        refValid (t.push (endOf ((gone ++ bs.map (·.2)).map Root.state))) (.binding act x.1)) ∧
      ∀ w, out w → (bs = [] ∧ prior w) ∨ ∃ v, prior v ∧ CoversUnder σ S a v ∧ KeepsInputs S v w
  | [], S, a, gone, prior, valid, _, _ =>
    ⟨a.history, prior, .nil S a prior, fun x mem => by
      rw [List.map_nil, List.append_nil]
      exact valid x mem, fun _ holds => .inl ⟨rfl, holds⟩⟩
  | (root, o) :: bs, S, a, gone, prior, valid, refs, places => by
    have place : a.place root = some ⟨.state o, []⟩ := places _ List.mem_cons_self
    let a1 : ArrivalAt σ := { a with history := hist (t.push (endOf ((gone ++ [o]).map Root.state))) }
    have left : historyLeft S a a1 root = true := state_left reads valid refs place
    have refs1 : RefsLast (S.perform (.leave root)) act t a1 := refs.leave root
    obtain ⟨h, out, taken, now, keeps⟩ := states_leave reads bs (S := S.perform (.leave root)) (a := a1)
      (gone := gone ++ [o]) (prior := FromAct S (.leave root) a a1 prior) (fun x _ => (reads _ _).1) refs1
      (fun b mem => places b (List.mem_cons_of_mem _ mem))
    refine ⟨h, out, .cons S (.leave root) _ a a1 _ prior out (permit := .ordinary trivial) (fun v _ _ => ⟨[], fun _ _ => rfl, ?_⟩) taken,
      fun x mem => ?_, fun w holds => .inr ?_⟩
    · rw [supply_nil]
      refine ⟨rfl, fun x mem gone => ?_, left⟩
      have known : S.has x.name = true := has_of_mem (show x ∈ S.nodes from mem)
      rw [known] at gone
      cases gone
    · have now := now x mem
      rw [List.append_assoc] at now
      exact now
    · rcases keeps w holds with ⟨_, from_⟩ | ⟨v1, from_, _, more⟩
      · exact fromAct_keeps from_
      · obtain ⟨v, before, covers, same⟩ := fromAct_keeps from_
        refine ⟨v, before, covers, fun n mem => (same n mem).trans ?_⟩
        have one := more n mem
        rwa [evalAll_of_nodes v1 (show (S.perform (Act.leave root)).nodes = S.nodes from rfl),
          evalAll_of_nodes w (show (S.perform (Act.leave root)).nodes = S.nodes from rfl)] at one

end History

/-! ## The arrival -/

section Arrival

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {evs : List RowEvent} {n : SourcePt}

/-- The end of a row that completes the statement on the objects the strand holds,
which are those whose states the roots of `bs` stand for. The store stays as it
was. -/
theorem completed_taken {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (reads : ReadsTrace (R.setting src) (R.history src)) (ready : Ready m s f) (at_ : m.strand? s = some strand)
    (along : Along R src m prior s f st0 inputs done a held)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (valid : ValidAs m s f.readAct evs (st0.applyAll done) a)
    (refs : RefsLast (st0.applyAll done) f.readAct (m.emit s (evs.map RowEvent.toEvKind)).trace a)
    (mine : f.readAct.1 = s) {bs : List (String × ObjId)} (named : ∀ i, i ∈ strand.holding ↔ i ∈ bs.map (·.2))
    (place : ∀ b ∈ bs, a.place b.1 = some ⟨.state b.2, []⟩)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok a.store evs (.atomicEnd n))
    (step : stepBy (R.started src entryStart received) env m s = some m1) :
    ∃ a1 out, ObjectTaken R src m prior s f st0 inputs m1 n (done ++ bs.map fun b => .leave b.1) a1 out ∧
      a1.store = a.store ∧ m1.store = a.store ∧
      ∀ v, out v → (bs = [] ∧ held v) ∨
        ∃ v0, held v0 ∧ CoversUnder (R.setting src) (st0.applyAll done) a v0 ∧ KeepsInputs (st0.applyAll done) v0 v := by
  have hfrom := step_from h free reach at_ step
  obtain ⟨run, callers, frames⟩ := ready_running reach ready at_
  obtain ⟨store, ends, st1, found, mode, owes, going⟩ := complete_leaves hfrom run frames row
  rw [afterRow_events] at ends
  obtain ⟨history, out, taken, now, keeps⟩ := states_leave reads (gone := []) (prior := held) bs
    (fun x mem => (valid x mem).trans
      (valid_scope_apart (fun _ no => absurd no List.not_mem_nil) List.not_mem_nil).symm) refs place
  refine ⟨_, out, object_taken (Z := fun _ => True) (fun x mem => ?_) (along.step taken fun _ => rfl)
    places (by rw [store]; exact .refl _) (fun _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
    ⟨st1, callers, f.children, found, mode, owes, going⟩, rfl, store, keeps⟩
  rw [State.applyAll_append] at mem
  refine (now x mem).trans (completes_scope
    (show (Root.binding f.readAct x.1).strand? = some s from congrArg some mine) ends named fun _ no => ?_).symm
  cases no

end Arrival

end FormsProof

end Kernel
