import Whitefoot.DescribeProof.Forms.Made
import Whitefoot.DescribeProof.Forms.RowEnd
import Whitefoot.OwnProofs.ExitHolding

/-!
# The end of a row that makes or shares an object (part L8, #2123)

Such a row ends with the control `.create` or `.share`, and its step writes the
handle after the row (`create_leaves`, `share_leaves`). The acts that evaluate its
operands lead to an arrival with the store of the row. The two acts that bind the
handle then lead to one that agrees with the machine after the step
(`ObjectTaken`): they are followed by the bindings that leave scope, if any, or by
nothing. A creation also writes the state of the object it makes, where the
machine's store differs from the arrival's: the object is new, so no root of the
state is placed there and no reference names it (`created_taken`). After a share
the two stores are the same (`shared_taken`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof OtherSteps StateProof StrandLocal

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}

/-- A step of an accepted program's strand, as the ownership proofs take one. -/
theorem step_from {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    {strand : Strand SourcePt} (at_ : m.strand? s = some strand)
    (step : stepBy (R.started src entryStart received) env m s = some m1) :
    (w.realized src env entryStart received).StepFrom m s strand m1 := by
  obtain ⟨reached, run⟩ := Others.owned_reached h free reach
  have next := (Others.owned_reached h free (Reaches.tail (s := StepSource.strand s) reach step)).1
  exact ⟨reached, run.agree, at_, step, run.share, run, next.2.2.2.2⟩

/-- A ready strand's frame runs. -/
theorem ready_running
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (ready : Ready m s f)
    {strand : Strand SourcePt} (at_ : m.strand? s = some strand) :
    RunningFrame (R.started src entryStart received) env m s strand f ∧ ∃ callers, strand.frames = f :: callers := by
  obtain ⟨running, st, found, _, owes, mode, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (found.symm.trans at_)
  exact ⟨⟨reach, running, found, owes, mode, callers, frames⟩, callers, frames⟩

/-- A strand with nothing pending owes the release of no place. -/
theorem owes_none {P : Type} {st : Strand P} (h : st.pending = []) : st.owedPlaces = [] := by
  unfold Strand.owedPlaces
  rw [h]
  rfl

variable (R src m prior s f st0 inputs) in
/-- The acts `acts` of an edge that binds a handle are taken to the arrival `a`,
which has every root where the reading before the row has it. It has the validity
of the machine `m1` after the step and, at each ordinary root, what that machine
holds. What the state reads, once the bindings `gone` have left scope, is the same
in both stores, and its versions follow the machine's. The strand runs on at the
point `n` and owes the release of no place. -/
structure ObjectTaken (m1 : Machine SourcePt) (n : SourcePt) (acts : List (Act (R.setting src)))
    (a : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop where
  along : Along R src m prior s f st0 inputs acts a out
  places : ∀ r, a.place r = (R.reading src m prior s f).place r
  holds : Reader.holdsAt (st0.applyAll acts) m1.store a = true
  valid : Reader.validAt (st0.applyAll acts) f.readAct m1.trace [] a = true
  same : ∀ gone : List String, SameOn (ReadUnder ((st0.applyAll acts).applyAll (gone.map Act.leave)) a) a.store
    m1.store
  follows : ∀ (gone : List String) v, CoversUnder (R.setting src) (st0.applyAll acts) a v →
    versionsFollow (R.setting src) (st0.applyAll acts) v a = true →
    (∀ x ∈ gone, (st0.applyAll acts).formal? x = none) →
      versionsFollow (R.setting src) ((st0.applyAll acts).applyAll (gone.map Act.leave)) v
        { a with store := m1.store } = true
  strand : ∃ st1 callers kids, m1.strand? s = some st1 ∧ st1.mode = .run ∧ st1.owedPlaces = [] ∧
    st1.frames = { f with point := n, children := kids } :: callers

/-- An arrival that has the validity of the machine's trace and, wherever its roots
are placed and its references name places, the machine's store. -/
theorem object_taken {Z : Root → Prop} {acts : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} {n : SourcePt}
    (valid : ∀ r ∈ (st0.applyAll acts).roots, (R.setting src).refValid a.history (.binding f.readAct r.1) =
      Kernel.refValid m1.trace (.binding f.readAct r.1))
    (along : Along R src m prior s f st0 inputs acts a out)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (kept : SameOn Z a.store m1.store) (constants : ∀ x, Z (.constant x))
    (placed : ∀ r ∈ (st0.applyAll acts).roots, ∀ p, a.place r.1 = some p → Z p.root)
    (unnamed : ∀ r v ts, a.store.root? r = some v → v.targets = some ts → ExitFacts.rootsOf ts v.support Z)
    (strand : ∃ st1 callers kids, m1.strand? s = some st1 ∧ st1.mode = .run ∧ st1.owedPlaces = [] ∧
      st1.frames = { f with point := n, children := kids } :: callers) :
    ObjectTaken R src m prior s f st0 inputs m1 n acts a out where
  along
  places
  holds := made_holds kept placed unnamed
  valid := leaves_first valid fun x mem => absurd (mem_ended.1 mem).1 List.not_mem_nil
  same := fun gone => sameOn_fewer kept fun x under => by
    rcases under with ⟨k, rfl⟩ | ⟨r, mem, p, at_, rfl⟩
    · exact constants k
    · rw [leaves_roots, List.mem_filter] at mem
      exact placed r mem.1 p at_
  follows := fun gone v cover follows formal => by
    have covers := leaves_cover gone cover
    have both := made_reads covers kept constants fun r mem p at_ => by
      rw [leaves_roots, List.mem_filter] at mem
      exact placed r mem.1 p at_
    exact both.2.trans (leaves_follow gone formal follows)
  strand

variable {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {evs : List RowEvent} {name y root ver : String} {ty : (R.setting src).Ty} {d : Place} {n : SourcePt}

/-- The end of a creation's row. -/
theorem created_taken {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (others : OthersKeep R src env m prior) (writes : WritesTake R src env entryStart m prior)
    (reads : ReadsTrace (R.setting src) (R.history src)) (ready : Ready m s f) (at_ : m.strand? s = some strand)
    (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ [.own name ty, .declare y root name ver]))
    (rootless : DescribeProof.Formed.Rootless done)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (formed : (Act.own name ty).formedIn (st0.applyAll done) = true)
    (typed : ∀ o, typedHeld (R.setting src) (.owned (.handle o)) ty = true)
    (valid : ValidAs m s f.readAct evs (st0.applyAll done) a)
    (refs : RefsLast (st0.applyAll done) f.readAct (m.emit s (evs.map RowEvent.toEvKind)).trace a)
    (place : a.place root = some d) {walk : Owned → List ObjId} {v : Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok a.store evs (.create .shared walk v d n))
    (step : stepBy (R.started src entryStart received) env m s = some m1) :
    ∃ a1 out, ObjectTaken R src m prior s f st0 inputs m1 n
      (done ++ [.own name ty, .declare y root name ver]) a1 out := by
  have hfrom := step_from h free reach at_ step
  obtain ⟨run, callers, frames⟩ := ready_running reach ready at_
  obtain ⟨x, after, rfl, put, kept, trace, found⟩ := create_leaves hfrom run frames row
  rw [afterRow_events] at trace
  have unnamed : ∀ r v ts, a.store.root? r = some v → v.targets = some ts →
      ExitFacts.rootsOf ts v.support (· ≠ .state (f.origin, (m.counts f.origin).creations)) :=
    fun _ _ _ there targets => StackOrder.unmade_after hfrom.1 (made_absent (f := f) hfrom) run row
      (fun _ _ e => nomatch e) there targets
  obtain ⟨a1, out, along1, same, history, stored⟩ := arrives_created writes ready at_ along edge formed reads (typed _)
    valid refs unnamed place put trace
  have apart := apart_placed (others.apart s f strand callers _ at_ frames (Hold.unheld hfrom.1 at_ f.origin) st0
    along.state)
  have placed := made_placed (a := a) (o := (f.origin, (m.counts f.origin).creations)) (name := name) (y := y)
    (ver := ver) (ty := ty) rootless
    (fun r mem p there => apart r mem p ((places r.1).symm.trans there)) place
  refine ⟨a1, out, object_taken (Z := (· ≠ .state (f.origin, (m.counts f.origin).creations)))
    (fun _ _ => by rw [history]; exact (reads _ _).1) along1 (fun r => (congrFun same r).trans (places r))
    (by rw [stored]; exact kept) (fun _ e => nomatch e)
    (fun r mem p there => placed r mem p (by rw [← same]; exact there)) ?_ ⟨_, callers, f.children, found, ?_, ?_, rfl⟩⟩
  · rw [stored]
    exact unnamed_put put unnamed
  · exact run.2.2.2.2.1
  · exact owes_none run.2.2.2.1

/-- The end of a share's row. -/
theorem shared_taken {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (writes : WritesTake R src env entryStart m prior) (reads : ReadsTrace (R.setting src) (R.history src))
    (ready : Ready m s f)
    (at_ : m.strand? s = some strand) (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ [.own name ty, .declare y root name ver]))
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (formed : (Act.own name ty).formedIn (st0.applyAll done) = true)
    (typed : ∀ o, typedHeld (R.setting src) (.owned (.handle o)) ty = true)
    (valid : ValidAs m s f.readAct evs (st0.applyAll done) a)
    (refs : RefsLast (st0.applyAll done) f.readAct (m.emit s (evs.map RowEvent.toEvKind)).trace a)
    (place : a.place root = some d) {o : ObjId}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok a.store evs (.share o d n))
    (step : stepBy (R.started src entryStart received) env m s = some m1) :
    ∃ a1 out, ObjectTaken R src m prior s f st0 inputs m1 n
      (done ++ [.own name ty, .declare y root name ver]) a1 out := by
  have hfrom := step_from h free reach at_ step
  obtain ⟨run, callers, frames⟩ := ready_running reach ready at_
  obtain ⟨put, trace, found⟩ := share_leaves hfrom run frames row
  rw [afterRow_events] at trace
  obtain ⟨a1, out, along1, same, history, stored⟩ := arrives_shared writes ready at_ along edge formed reads (typed _)
    valid refs place put trace
  refine ⟨a1, out, object_taken (Z := fun _ => True) (fun _ _ => by rw [history]; exact (reads _ _).1) along1
    (fun r => (congrFun same r).trans (places r)) (by rw [stored]; exact .refl _) (fun _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
    ⟨_, callers, f.children, found, ?_, ?_, rfl⟩⟩
  · exact run.2.2.2.2.1
  · exact owes_none run.2.2.2.1

end FormsProof

end Kernel
