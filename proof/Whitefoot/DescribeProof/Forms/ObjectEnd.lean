module

public import Whitefoot.DescribeProof.ArrivalReads
public import Whitefoot.DescribeProof.Forms.HeldSlots
public import Whitefoot.DescribeProof.Forms.Made
public import Whitefoot.DescribeProof.Forms.RootNames
public import Whitefoot.DescribeProof.Forms.RowEnd
public import Whitefoot.OwnProofs.ExitHolding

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

@[expose] public section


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
    (w.realized src env entryStart received).run.StepFrom m s strand m1 := by
  exact DescribeProof.RootsLive.step_from
    (h.runsAt free (Reaches.tail (s := StepSource.strand s) reach step)).landed reach at_ step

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

/-! ## The references the trace put last -/

section Last

variable {σ : StateSetting} {S T : State σ} {act : ActId} {t : History} {a b : ArrivalAt σ}

/-- Events that put no reference anywhere leave the last ones as they are. -/
theorem RefsLast.later (refs : RefsLast S act t a) {new : List Event} (quiet : ∀ e ∈ new, Unbinding e) :
    RefsLast S act (t ++ new.toArray) a := by
  intro r mem q at_ held there refers
  obtain ⟨is, last⟩ := refs r mem q at_ held there refers
  refine ⟨is, fun valid => ?_⟩
  rw [last_quiet new t quiet]
  refine last ?_
  have none_ := valid_reorder (t := t) (A := new) (B := []) (fun _ mem => absurd mem List.not_mem_nil) quiet valid
  simpa using none_

/-- A root placed where an owned value is put holds no reference. -/
theorem RefsLast.put (refs : RefsLast S act t a) {root : String} {o : ObjId} (place : b.place = a.place)
    (put : a.store.put (Place.binding act root) (some (.owned (.handle o))) = some b.store)
    (more : ∀ r ∈ T.roots, r.1 = root ∨ ∃ r' ∈ S.roots, r'.1 = r.1)
    (at_root : a.place root = some (.binding act root)) :
    RefsLast T act t b := by
  rw [Place.binding, Store.put_root] at put
  have stored := (Option.some.inj put).symm
  have old : ∀ q held, b.store.get? q = some held → held.targets.isNone = false →
      q.root ≠ .binding act root ∧ a.store.get? q = some held := by
    intro q held there refers
    rw [stored] at there
    by_cases same : q.root = .binding act root
    · exfalso
      unfold Store.get? at there
      rw [same, Store.root?_setRoot_self] at there
      split at there
      · cases there
        cases refers
      · obtain ⟨v, _, eq⟩ := Option.map_eq_some_iff.1 there
        rw [← eq] at refers
        cases refers
      · cases there
    · refine ⟨same, ?_⟩
      unfold Store.get? at there ⊢
      rw [Store.root?_setRoot_other _ _ same] at there
      exact there
  intro r mem q at_ held there refers
  rw [place] at at_
  obtain ⟨apart, there⟩ := old q held there refers
  rcases more r mem with is | ⟨r', mem', is⟩
  · rw [is, at_root] at at_
    exact absurd (congrArg Place.root (Option.some.inj at_)).symm apart
  · rw [← is] at at_ ⊢
    exact refs r' mem' q at_ held there refers

/-- The roots once a binding is declared for a value of its own. -/
theorem declared_roots {name y root ver : String} {ty : σ.Ty} :
    ∀ r ∈ (S.applyAll [.own name ty, .declare y root name ver]).roots, r.1 = root ∨ ∃ r' ∈ S.roots, r'.1 = r.1 := by
  intro r mem
  have mem : r ∈ ((S.perform (.own name ty)).perform (.declare y root name ver)).roots := mem
  rcases declare_roots _ _ _ _ _ r mem with is | old
  · exact .inl is
  · rw [own_roots] at old
    exact .inr ⟨r, old, rfl⟩

end Last

variable (m m1 s) in
/-- The trace of the machine `m1` is that of `m` with a row's records and then
events that put no reference anywhere. -/
def EndsQuiet (evs : List RowEvent) : Prop := ∃ new : List Event,
  m1.trace = (m.emit s (evs.map RowEvent.toEvKind)).trace ++ new.toArray ∧ ∀ e ∈ new, Unbinding e

/-- A creation's events are of that kind, and so are a share's. -/
theorem ends_created {k : ObjKind} {evs : List RowEvent} {u : History} {g : StrandId} {o : ObjId} {d : Place}
    (eq : (m.emit s (evs.map RowEvent.toEvKind)).trace = u) (trace : m1.trace = Creation.createdTrace u s g k o d) :
    EndsQuiet m m1 s evs := by
  subst eq
  simp only [Creation.createdTrace, Creation.append_cons, Creation.append_nil] at trace
  refine ⟨[⟨s, .create o, g, false⟩, ⟨s, Creation.written ⟨k.root o, []⟩, g, false⟩, ⟨s, Creation.written d, g, false⟩],
    by rw [trace]; apply Array.ext'; simp, fun e mem r ts b h => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> cases h

theorem ends_shared {evs : List RowEvent} {u : History} {g : StrandId} {o : ObjId} {d : Place}
    (eq : (m.emit s (evs.map RowEvent.toEvKind)).trace = u)
    (trace : m1.trace = Creation.appendEvents (Creation.appendEvents u s g [.share o]) s g [Creation.written d]) :
    EndsQuiet m m1 s evs := by
  subst eq
  simp only [Creation.append_cons, Creation.append_nil] at trace
  refine ⟨[⟨s, .share o, g, false⟩, ⟨s, Creation.written d, g, false⟩],
    by rw [trace]; apply Array.ext'; simp, fun e mem r ts b h => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> cases h

/-- What the row leaves unselected stays so, and its last references are the
machine's. -/
theorem EndsQuiet.unselected {evs : List RowEvent} (ends : EndsQuiet m m1 s evs) {x : Root}
    (un : Unselected (m.emit s (evs.map RowEvent.toEvKind)).trace x) : Unselected m1.trace x := by
  obtain ⟨new, trace, quiet⟩ := ends
  rw [trace]
  exact un.append new quiet

theorem EndsQuiet.last {evs : List RowEvent} (ends : EndsQuiet m m1 s evs) {S : State (R.setting src)} {act : ActId}
    {a : ArrivalAt (R.setting src)} (refs : RefsLast S act (m.emit s (evs.map RowEvent.toEvKind)).trace a) :
    RefsLast S act m1.trace a := by
  obtain ⟨new, trace, quiet⟩ := ends
  rw [trace]
  exact refs.later quiet

variable {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {evs : List RowEvent} {name y root ver : String} {ty : (R.setting src).Ty} {d : Place} {n : SourcePt}

/-- Shared state is excluded by the holding. A frame cannot place a root
at a frozen object or a word cell, even before the creation. -/
theorem created_root_apart (k : ObjKind) {o : ObjId}
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
    (apart : storeRootApart st0 (R.reading src m prior s f) (.state o) = true) :
    ∀ r ∈ st0.roots, ∀ p, (R.reading src m prior s f).place r.1 = some p → p.root ≠ k.root o := by
  intro r mem p there eq
  have near := (Arrivals.placed_within within s f there).1
  rw [eq] at near
  cases k with
  | shared => exact apart_placed apart r mem p there eq
  | frozen =>
    have ordinary := (Arrivals.placed_within within s f there).2
    rw [eq] at ordinary
    cases ordinary
  | word => exact near.elim

/-- The end of a creation's row. -/
theorem created_taken {k : ObjKind} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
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
    (binding : referentBinding root = none) (place : a.place root = some d) {walk : Owned → List ObjId} {v : Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok a.store evs (.create k walk v d n))
    (step : stepBy (R.started src entryStart received) env m s = some m1) :
    ∃ a1 out, ObjectTaken R src m prior s f st0 inputs m1 n
      (done ++ [.own name ty, .declare y root name ver]) a1 out ∧ a1.place = a.place ∧
      (∃ o, a.store.put d (some (.owned (.handle o))) = some a1.store) ∧ EndsQuiet m m1 s evs := by
  have hfrom := step_from h free reach at_ step
  obtain ⟨run, callers, frames⟩ := ready_running reach ready at_
  obtain ⟨x, after, rfl, put, kept, trace, found⟩ := create_leaves hfrom (Realized.run_running.mpr run) frames row
  rw [afterRow_events] at trace
  have later := ends_created rfl trace
  have unnamed : ∀ r v ts, a.store.root? r = some v → v.targets = some ts →
      ExitFacts.rootsOf ts v.support (· ≠ k.root (f.origin, (m.counts f.origin).creations)) :=
    fun _ _ _ there targets => StackOrder.unmade_after (k := k) hfrom.1 (made_absent (f := f) hfrom) run row
      (fun _ _ _ e => nomatch e) there targets
  obtain ⟨a1, out, along1, same, history, stored⟩ := arrives_created writes ready at_ along edge formed reads (typed _)
    valid refs unnamed binding place put trace
  have apart := created_root_apart k within (others.apart s f strand callers _ at_ frames (Hold.unheld hfrom.1 at_ f.origin) st0
    along.state)
  have placed := made_placed (k := k) (a := a) (o := (f.origin, (m.counts f.origin).creations)) (name := name) (y := y)
    (ver := ver) (ty := ty) rootless
    (fun r mem p there => apart r mem p ((places r.1).symm.trans there)) place
  refine ⟨a1, out, object_taken (Z := (· ≠ k.root (f.origin, (m.counts f.origin).creations)))
    (fun _ _ => by rw [history]; exact (reads _ _).1) along1 (fun r => (congrFun same r).trans (places r))
    (by rw [stored]; exact kept) (fun _ e => by cases k <;> cases e)
    (fun r mem p there => placed r mem p (by rw [← same]; exact there)) ?_ ⟨_, callers, f.children, found, ?_, ?_, rfl⟩,
    same, ⟨_, put.trans (congrArg some stored.symm)⟩, later⟩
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
    (binding : referentBinding root = none) (place : a.place root = some d) {o : ObjId}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok a.store evs (.share o d n))
    (step : stepBy (R.started src entryStart received) env m s = some m1) :
    ∃ a1 out, ObjectTaken R src m prior s f st0 inputs m1 n
      (done ++ [.own name ty, .declare y root name ver]) a1 out ∧ a1.place = a.place ∧
      (∃ o, a.store.put d (some (.owned (.handle o))) = some a1.store) ∧ EndsQuiet m m1 s evs := by
  have hfrom := step_from h free reach at_ step
  obtain ⟨run, callers, frames⟩ := ready_running reach ready at_
  obtain ⟨put, trace, found⟩ := share_leaves hfrom (Realized.run_running.mpr run) frames row
  rw [afterRow_events] at trace
  have later := ends_shared rfl trace
  obtain ⟨a1, out, along1, same, history, stored⟩ := arrives_shared writes ready at_ along edge formed reads (typed _)
    valid refs binding place put trace
  refine ⟨a1, out, object_taken (Z := fun _ => True) (fun _ _ => by rw [history]; exact (reads _ _).1) along1
    (fun r => (congrFun same r).trans (places r)) (by rw [stored]; exact .refl _) (fun _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
    ⟨_, callers, f.children, found, ?_, ?_, rfl⟩, same, ⟨_, put.trans (congrArg some stored.symm)⟩, later⟩
  · exact run.2.2.2.2.1
  · exact owes_none run.2.2.2.1

end FormsProof

end Kernel
