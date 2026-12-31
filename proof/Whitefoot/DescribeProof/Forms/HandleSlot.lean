module

public import Whitefoot.DescribeProof.Forms.ObjectEnd
public import Whitefoot.OwnProofs.UnmadeBindings

/-!
# A handle that goes to a hidden slot (part L8, #2123)

A `set`, an expression statement and a `return` keep the handle their first row
makes in a slot of the statement, and their edge names it by a value of its own
without a declaration. That act moves no arrival. So the arrival has the store and
the history from before the row's control, while the machine has the handle in the
slot and, after a creation, the new object. No root of the state is placed at
either, and no reference names one: the slot's name is no source name, and the
object was not made yet (`StackOrder.unmade_last_after`). So the arrival agrees with
the machine (`created_kept`, `shared_kept`), and the value has the slot's content
under each valuation the run admits (`FromKnown`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof OtherSteps StateProof StrandLocal

/-! ## The trace -/

section Trace

variable {t : History} {r : Root} {s g : StrandId}

/-- A write at a root that the last binding does not name leaves the reference as
valid as it was. -/
theorem valid_write_apart {p : Place} (far : ∀ i ts b, lastBind t r = some (i, ts, b) →
      ∀ q, q ∈ ts ∨ q ∈ b.places → q.root ≠ p.root) :
    refValid (t.push ⟨s, Creation.written p, g, false⟩) r = refValid t r := by
  have same : lastBind (t.push ⟨s, Creation.written p, g, false⟩) r = lastBind t r :=
    last_unbinding fun _ _ _ h => nomatch h
  rw [Bool.eq_iff_iff]
  constructor
  · exact DescribeProof.valid_before same
  · intro valid
    obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
    refine Creation.valid_push last valid _ same (fun ev h => ?_) (Creation.completes_none fun _ ends => nomatch ends)
    obtain rfl : ev = .write p := by
      have is : invEvOf (fun _ => none) (⟨s, Creation.written p, g, false⟩ : Event) = some (.write p) := by
        simp [invEvOf, Creation.written]
      exact Option.some.inj (h.symm.trans is)
    refine ⟨List.any_eq_false.2 fun q mem => ?_, ?_, rfl⟩
    · rw [(write_apart (Ne.symm (far i ts base last q (.inl mem)))).1]
      exact Bool.false_ne_true
    · show base.places.any (rangePathEnds (.write p)) = false
      refine List.any_eq_false.2 fun q mem => ?_
      rw [(write_apart (Ne.symm (far i ts base last q (.inr mem)))).2]
      exact Bool.false_ne_true

/-- The events of a creation leave as valid as it was a reference whose last
binding names neither the object nor the root of the handle's place. -/
theorem valid_created_apart {k : ObjKind} {o : ObjId} {d : Place} (far : ∀ i ts b, lastBind t r = some (i, ts, b) →
      ∀ q, q ∈ ts ∨ q ∈ b.places → q.root ≠ k.root o ∧ q.root ≠ d.root) :
    refValid (Creation.createdTrace t s g k o d) r = refValid t r := by
  have quiet : Unbinding (⟨s, .create o, g, false⟩ : Event) := fun _ _ _ h => nomatch h
  have made : refValid (t.push ⟨s, .create o, g, false⟩) r = refValid t r :=
    valid_after_quiet quiet (by simp [invEvOf]) fun _ h => nomatch h
  have last1 : lastBind (t.push ⟨s, .create o, g, false⟩) r = lastBind t r := last_unbinding quiet
  have wrote : Unbinding (⟨s, Creation.written ⟨k.root o, []⟩, g, false⟩ : Event) := fun _ _ _ h => nomatch h
  have last2 : lastBind ((t.push ⟨s, .create o, g, false⟩).push ⟨s, Creation.written ⟨k.root o, []⟩, g, false⟩) r =
      lastBind t r := (last_unbinding wrote).trans last1
  simp only [Creation.createdTrace, Creation.append_cons, Creation.append_nil]
  rw [valid_write_apart (p := d) fun i ts b last q mem => (far i ts b (last2.symm.trans last) q mem).2,
    valid_write_apart (p := ⟨k.root o, []⟩) fun i ts b last q mem => (far i ts b (last1.symm.trans last) q mem).1, made]

/-- So do those of a share, of a reference whose last binding does not name the
root of the handle's place. -/
theorem valid_shared_apart {o : ObjId} {d : Place} (far : ∀ i ts b, lastBind t r = some (i, ts, b) →
      ∀ q, q ∈ ts ∨ q ∈ b.places → q.root ≠ d.root) :
    refValid (Creation.appendEvents (Creation.appendEvents t s g [.share o]) s g [Creation.written d]) r =
      refValid t r := by
  have quiet : Unbinding (⟨s, .share o, g, false⟩ : Event) := fun _ _ _ h => nomatch h
  have made : refValid (t.push ⟨s, .share o, g, false⟩) r = refValid t r :=
    valid_after_quiet quiet (by simp [invEvOf]) fun _ h => nomatch h
  have last1 : lastBind (t.push ⟨s, .share o, g, false⟩) r = lastBind t r := last_unbinding quiet
  simp only [Creation.append_cons, Creation.append_nil]
  rw [valid_write_apart (p := d) fun i ts b last q mem => far i ts b (last1.symm.trans last) q mem, made]

/-- The last binding names no root the trace refers to nowhere. -/
theorem last_apart {x : Root} (un : Unreferred t x) {i : Nat} {ts : List Place} {b : RefSupport}
    (last : lastBind t r = some (i, ts, b)) : ∀ q, q ∈ ts ∨ q ∈ b.places → q.root ≠ x := by
  obtain ⟨e, at_, kind⟩ := last_event last
  exact un i e at_ r ts b kind

end Trace

/-! ## The end of the row -/

section Slot

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {evs : List RowEvent} {name x : String} {ty : (R.setting src).Ty} {n : SourcePt}

/-- The state after a value of its own has the roots it had. -/
theorem slot_roots : (st0.applyAll (done ++ [.own name ty])).roots = (st0.applyAll done).roots := by
  rw [State.applyAll_append]
  exact own_roots _ name ty

/-- A store with a value put at a binding is the store it was off that root. -/
theorem sameOn_put {t t' : Store} {act : ActId} {w : Option Held} (put : t.put (Place.binding act x) w = some t') :
    SameOn (· ≠ .binding act x) t t' := by
  rw [Place.binding, Store.put_root] at put
  obtain rfl := Option.some.inj put
  exact ⟨fun _ apart => Store.root?_setRoot_other _ _ apart, fun _ _ _ => by rw [FrameStep.setRoot_acts]⟩

/-- The slot the handle goes to is apart from what the state and the references
name. -/
structure SlotApart (st : State (R.setting src)) (t : History) (a : ArrivalAt (R.setting src)) (d : Root) : Prop where
  held : ∀ r v ts, a.store.root? r = some v → v.targets = some ts → ExitFacts.rootsOf ts v.support (· ≠ d)
  traced : Unreferred t d
  placed : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → p.root ≠ d

/-- The end of a creation's row whose handle goes to a hidden slot. -/
theorem created_kept {k : ObjKind} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
    (others : OthersKeep R src env m prior) (ready : Ready m s f) (at_ : m.strand? s = some strand)
    (along : Along R src m prior s f st0 inputs done a held) (rootless : DescribeProof.Formed.Rootless done)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (formed : (Act.own name ty).formedIn (st0.applyAll done) = true)
    (typed : ∀ o, typedHeld (R.setting src) (.owned (.handle o)) ty = true)
    (valid : ValidAs m s f.readAct evs (st0.applyAll done) a)
    (apart : SlotApart (st0.applyAll done) (m.emit s (evs.map RowEvent.toEvKind)).trace a (.binding f.act x))
    {walk : Owned → List ObjId} {v : Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok a.store evs (.create k walk v (Place.binding f.act x) n))
    (step : stepBy (R.started src entryStart received) env m s = some m1) :
    ∃ o, ObjectTaken R src m prior s f st0 inputs m1 n (done ++ [.own name ty]) a
        (FromKnown (st0.applyAll done) (.own name ty) a a held name (.owned (.handle o))) ∧
      m1.store.root? (.binding f.act x) = some (.owned (.handle o)) ∧ EndsQuiet m m1 s evs := by
  have hfrom := step_from h free reach at_ step
  obtain ⟨run, callers, frames⟩ := ready_running reach ready at_
  obtain ⟨_, after, _, put, kept, trace, found⟩ := create_leaves hfrom (Realized.run_running.mpr run) frames row
  have absent := made_absent (f := f) hfrom
  refine ⟨(f.origin, (m.counts f.origin).creations), ?_, ?_, ends_created (afterRow_events ..).symm trace⟩
  · have before := created_root_apart k within (others.apart s f strand callers _ at_ frames (Hold.unheld hfrom.1 at_ f.origin) st0
      along.state)
    have placed : ∀ r ∈ (st0.applyAll done).roots, ∀ p, a.place r.1 = some p →
        p.root ≠ k.root (f.origin, (m.counts f.origin).creations) := by
      intro r mem p there
      obtain ⟨r', mem', eq⟩ := rootless_roots rootless st0 r mem
      exact before r' mem' p ((places r'.1).symm.trans (by rw [eq]; exact there))
    refine object_taken
      (Z := fun r => r ≠ k.root (f.origin, (m.counts f.origin).creations) ∧ r ≠ .binding f.act x)
      (fun r mem => ?_) (along.step (taken_own formed (typed _) a held) fun _ => rfl) places
      ((sameOn_fewer (sameOn_put put) fun _ z => z.2).trans (sameOn_fewer kept fun _ z => z.1))
      (fun _ => ⟨(fun wrong => by cases k <;> cases wrong), (fun wrong => nomatch wrong)⟩)
      (fun r mem p there => ?_) (fun r v ts there targets => ?_)
      ⟨_, callers, f.children, found, run.2.2.2.2.1, owes_none run.2.2.2.1, rfl⟩
    · rw [slot_roots] at mem
      rw [valid r mem, trace, afterRow_events]
      refine (valid_created_apart fun i ts b last q names => ⟨?_, last_apart apart.traced last q names⟩).symm
      have unmade := StackOrder.unmade_last_after (k := k) hfrom.1 absent run row (fun _ _ _ e => nomatch e)
        (by rw [afterRow_events]; exact last)
      exact names.elim (unmade.1 q) (unmade.2 q)
    · rw [slot_roots] at mem
      exact ⟨placed r mem p there, apart.placed r mem p there⟩
    · have unmade := StackOrder.unmade_after (k := k) hfrom.1 absent run row (fun _ _ _ e => nomatch e) there targets
      have slot := apart.held r v ts there targets
      exact ⟨fun q mem => ⟨unmade.1 q mem, slot.1 q mem⟩, fun q mem => ⟨unmade.2 q mem, slot.2 q mem⟩⟩
  · rw [show m1.store.root? (.binding f.act x) = after.root? (.binding f.act x) from
      kept.root _ fun wrong => by cases k <;> cases wrong]
    rw [Place.binding, Store.put_root] at put
    rw [← Option.some.inj put]
    exact Store.root?_setRoot_self _ _ _

/-- The end of a share's row whose handle goes to a hidden slot. -/
theorem shared_kept {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (ready : Ready m s f) (at_ : m.strand? s = some strand)
    (along : Along R src m prior s f st0 inputs done a held)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (formed : (Act.own name ty).formedIn (st0.applyAll done) = true)
    (typed : ∀ o, typedHeld (R.setting src) (.owned (.handle o)) ty = true)
    (valid : ValidAs m s f.readAct evs (st0.applyAll done) a)
    (apart : SlotApart (st0.applyAll done) (m.emit s (evs.map RowEvent.toEvKind)).trace a (.binding f.act x))
    {o : ObjId} (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok a.store evs (.share o (Place.binding f.act x) n))
    (step : stepBy (R.started src entryStart received) env m s = some m1) :
    ObjectTaken R src m prior s f st0 inputs m1 n (done ++ [.own name ty]) a
        (FromKnown (st0.applyAll done) (.own name ty) a a held name (.owned (.handle o))) ∧
      m1.store.root? (.binding f.act x) = some (.owned (.handle o)) ∧ EndsQuiet m m1 s evs := by
  have hfrom := step_from h free reach at_ step
  obtain ⟨run, callers, frames⟩ := ready_running reach ready at_
  obtain ⟨put, trace, found⟩ := share_leaves hfrom (Realized.run_running.mpr run) frames row
  refine ⟨object_taken (Z := (· ≠ .binding f.act x)) (fun r mem => ?_)
    (along.step (taken_own formed (typed _) a held) fun _ => rfl) places (sameOn_put put) (fun _ wrong => nomatch wrong)
    (fun r mem p there => ?_) apart.held ⟨_, callers, f.children, found, run.2.2.2.2.1, owes_none run.2.2.2.1, rfl⟩, ?_,
    ends_shared (afterRow_events ..).symm trace⟩
  · rw [slot_roots] at mem
    rw [valid r mem, trace, afterRow_events]
    exact (valid_shared_apart fun _ _ _ last => last_apart apart.traced last).symm
  · rw [slot_roots] at mem
    exact apart.placed r mem p there
  · rw [Place.binding, Store.put_root] at put
    rw [← Option.some.inj put]
    exact Store.root?_setRoot_self _ _ _

end Slot

end FormsProof

end Kernel
