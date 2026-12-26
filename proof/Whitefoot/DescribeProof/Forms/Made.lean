import Whitefoot.DescribeProof.Forms.Placed
import Whitefoot.DescribeProof.Forms.RootNames
import Whitefoot.DescribeProof.Forms.RowEnd
import Whitefoot.DescribeProof.Others
import Whitefoot.OwnProofs.ExitSeparate
import Whitefoot.OwnProofs.ShareStep

/-!
# The machine a creation or a share leaves, and its edge's arrival (part L8, #2123)

After its row a creation makes the object and writes its handle to the event's
binding (`create_leaves`), a share writes the further handle (`share_leaves`).
The edge's two acts (`taken_object`) lead to an arrival that has the machine's
history and, but for the state of the object just made, its store
(`arrives_created`, `arrives_shared`). The handle the acts bind is the one this
row of the machine made or gave: `(f.origin, (m.counts f.origin).creations)`, or
the object the row's control names.

What the edge's state reads is the same in both, since no root of it is placed at
the state of an object that was not made yet (`made_reads`), and the arrival has at
each ordinary root what the machine does (`made_holds`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof OtherSteps StateProof Growing StrandLocal

/-! ## The machine -/

section Machine

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {Q : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}

/-- The step of a creation leaves the store of its row with the handle of the new
object at the event's binding, but for the object's own state, and its trace. -/
theorem create_leaves (hfrom : Q.StepFrom m s st m') (run : RunningFrame Q.code Q.env m s st f)
    (hfr : st.frames = f :: callers) {w : Owned → List ObjId} {v : Owned} {d : Place} {n : P}
    (hres : Q.result m st f = .ok store evs (.create .shared w v d n)) :
    ∃ name after, d = Place.binding f.act name ∧
      store.put d (some (.owned (.handle (f.origin, (m.counts f.origin).creations)))) = some after ∧
      SameOn (· ≠ .state (f.origin, (m.counts f.origin).creations)) after m'.store ∧
      m'.trace = Creation.createdTrace (m.afterRow s store evs).trace s ((m.afterRow s store evs).originOf s)
        (f.origin, (m.counts f.origin).creations) d ∧
      m'.strand? s = some { st with steps := st.steps + 1, frames := { f with point := n } :: callers } := by
  have step := WaitingCreate.step_of hfrom run hfr hres
  obtain ⟨name, _, _, _, rfl, _⟩ := WaitingCreate.destination hfrom.1 run hres
  have stored := step.stored
  rw [Place.binding, Store.put_root] at stored
  refine ⟨name, _, rfl, Store.put_root _ _ _, ?_, step.trace, step.strand⟩
  rw [← Option.some.inj stored]
  refine ⟨fun r apart => ?_, fun _ _ _ => Iff.rfl⟩
  by_cases here : r = .binding f.act name
  · rw [here, Store.root?_setRoot_self, Store.root?_setRoot_self]
  · rw [Store.root?_setRoot_other _ _ here, Store.root?_setRoot_other _ _ here,
      Store.root?_setRoot_other _ _ apart]

/-- The step of a share leaves the store of its row with a further handle of the
object at the event's binding, and its trace. -/
theorem share_leaves (hfrom : Q.StepFrom m s st m') (run : RunningFrame Q.code Q.env m s st f)
    (hfr : st.frames = f :: callers) {o : ObjId} {d : Place} {n : P}
    (hres : Q.result m st f = .ok store evs (.share o d n)) :
    store.put d (some (.owned (.handle o))) = some m'.store ∧
      m'.trace = Creation.appendEvents (Creation.appendEvents (m.afterRow s store evs).trace s
        ((m.afterRow s store evs).originOf s) [.share o]) s ((m.afterRow s store evs).originOf s)
        [Creation.written d] ∧
      m'.strand? s = some { st with steps := st.steps + 1, frames := { f with point := n } :: callers } := by
  obtain rfl : st.id = s := ExitOthers.strand_id hfrom.2.2.1
  have straight : st.redirect = [] :=
    (exitStackOrigins C P Ty Q m st.id st hfrom.1 run.2.1 hfrom.2.2.1).1
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom hfrom run.2.2.2.1 run.2.2.2.2.1 hfr hres
  have still : ({ st with steps := st.steps + 1, frames := f :: callers } : Strand P).reached d = d :=
    Strand.reached_nil straight d
  simp only [applyControl, still] at control
  split at control
  case h_2 => cases control
  rename_i mc ok
  cases control
  obtain ⟨stored, traced⟩ :=
    RowControl.share_ok ((Machine.afterRow_record _ _ _ _).trans hfrom.2.1.1) ok
  rw [Machine.afterRow_store] at stored
  have found := RowControl.acting_found hfrom eq
    ((OwnStep.share_strands ok).trans (Machine.afterRow_strands m st.id store evs)) rfl
  refine ⟨?_, ?_, found⟩
  · rw [eq]
    exact stored
  · rw [eq]
    exact traced

/-- The object a creation makes has no record yet. -/
theorem made_absent (hfrom : Q.StepFrom m s st m') : m.obj? (f.origin, (m.counts f.origin).creations) = none := by
  cases found : m.obj? (f.origin, (m.counts f.origin).creations) with
  | none => rfl
  | some ob =>
    exfalso
    obtain ⟨⟨q, ob'⟩, hq, _⟩ := Option.map_eq_some_iff.mp found
    have same : q = (f.origin, (m.counts f.origin).creations) := by simpa using List.find?_some hq
    subst same
    have wf := reachableWellFormed C P Q.code Q.env m hfrom.1.2.2.1
    exact Nat.lt_irrefl _ (wf.2.2.2.2.1 _ ob' (List.mem_of_find?_eq_some hq))

end Machine

/-! ## The arrival -/

section History

variable {σ : StateSetting} {st : State σ} {a b a' : ArrivalAt σ}

/-- Which references a change leaves valid is said of the arrival before it by
those the state's roots hold and it counts as valid. -/
theorem historyAfter_same (store : b.store = a.store) (place : b.place = a.place)
    (same : ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held →
      held.targets.isNone = false → σ.refValid b.history q.root = σ.refValid a.history q.root) {p : Place}
    {h : Option Held} {ev : InvEv Place Root} (after : historyAfter st b a' p h ev = true) :
    historyAfter st a a' p h ev = true := by
  simp only [historyAfter, validAfter, store, place, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at after ⊢
  refine ⟨fun r mem q at_ => ?_, after.2⟩
  rcases after.1 r mem q at_ with here | each
  · exact .inl here
  · refine .inr fun held there => ?_
    cases owned : held.targets.isNone with
    | true => exact .inl rfl
    | false =>
      rcases each held there with none_ | eq
      · rw [owned] at none_
        cases none_
      · exact .inr (by rw [eq, same r mem q at_ held there owned])

theorem RefsLast.bound {act : ActId} {t : History} (h : RefsLast st act t a) : BoundLast st a t := by
  intro r mem q at_ held there refers
  obtain ⟨rfl, last⟩ := h r mem q at_ held there refers
  exact ⟨rfl, ⟨act, r.1, rfl⟩, last⟩

end History

section Arrival

variable {R : Reader} {src : SourceProgram} {env : Env} {m m' : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {name y root ver : String}
  {ty : (R.setting src).Ty} {evs : List RowEvent} {t : History}

/-- The arrival's own history counts at the state's references as that of the
machine's trace after the row. -/
theorem valid_same (reads : ReadsTrace (R.setting src) (R.history src)) {st : State (R.setting src)}
    (valid : ValidAs m s f.readAct evs st a) (refs : RefsLast st f.readAct t a)
    (trace : t = (m.emit s (evs.map RowEvent.toEvKind)).trace) :
    ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held →
      held.targets.isNone = false →
      (R.setting src).refValid (R.history src t) q.root = (R.setting src).refValid a.history q.root := by
  intro r mem q at_ held there refers
  obtain ⟨rfl, _⟩ := refs r mem q at_ held there refers
  show (R.setting src).refValid (R.history src t) (.binding f.readAct r.1) =
    (R.setting src).refValid a.history (.binding f.readAct r.1)
  rw [valid r mem, trace]
  exact (reads _ _).1

/-- The arrival after the two acts of a creation's edge. It has the machine's
history, and its store but for the state of the object the row made. -/
theorem arrives_created (writes : WritesTake R src env m prior) (ready : Ready m s f) {strand : Strand SourcePt}
    (at_ : m.strand? s = some strand) (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ [.own name ty, .declare y root name ver]))
    (formed : (Act.own name ty).formedIn (st0.applyAll done) = true)
    (reads : ReadsTrace (R.setting src) (R.history src)) {o : ObjId}
    (typed : typedHeld (R.setting src) (.owned (.handle o)) ty = true)
    (valid : ValidAs m s f.readAct evs (st0.applyAll done) a)
    (refs : RefsLast (st0.applyAll done) f.readAct (m.emit s (evs.map RowEvent.toEvKind)).trace a)
    (unnamed : ∀ r v ts, a.store.root? r = some v → v.targets = some ts →
      ExitFacts.rootsOf ts v.support (· ≠ .state o)) {d : Place} (place : a.place root = some d) {after : Store}
    (put : a.store.put d (some (.owned (.handle o))) = some after) (kept : SameOn (· ≠ .state o) after m'.store)
    {g : StrandId}
    (trace : m'.trace = Creation.createdTrace (m.emit s (evs.map RowEvent.toEvKind)).trace s g o d) :
    ∃ a1 out, Along R src m prior s f st0 inputs (done ++ [.own name ty, .declare y root name ver]) a1 out ∧
      a1.place = a.place ∧ a1.history = R.history src m'.trace ∧ SameOn (· ≠ .state o) a1.store m'.store := by
  have tied : BoundLast (st0.applyAll done)
      { a with history := R.history src (m.emit s (evs.map RowEvent.toEvKind)).trace }
      (m.emit s (evs.map RowEvent.toEvKind)).trace :=
    fun r mem q at_ held there refers => refs.bound r mem q at_ held there refers
  obtain ⟨a1, out, along1, stored, places, hist⟩ := taken_object writes ready at_ along edge formed typed
    valid.validWith place put (H := R.history src m'.trace) fun a1 _ _ now =>
      historyAfter_same (b := { a with history := R.history src (m.emit s (evs.map RowEvent.toEvKind)).trace })
        rfl rfl (valid_same reads valid refs rfl)
        (historyAfter_create reads rfl tied unnamed (.handle o) (now.trans (by rw [trace])))
  exact ⟨a1, out, along1, places, hist, by rw [stored]; exact kept⟩

/-- The arrival after the two acts of a share's edge has the machine's history
and its store. -/
theorem arrives_shared (writes : WritesTake R src env m prior) (ready : Ready m s f) {strand : Strand SourcePt}
    (at_ : m.strand? s = some strand) (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ [.own name ty, .declare y root name ver]))
    (formed : (Act.own name ty).formedIn (st0.applyAll done) = true)
    (reads : ReadsTrace (R.setting src) (R.history src)) {o : ObjId}
    (typed : typedHeld (R.setting src) (.owned (.handle o)) ty = true)
    (valid : ValidAs m s f.readAct evs (st0.applyAll done) a)
    (refs : RefsLast (st0.applyAll done) f.readAct (m.emit s (evs.map RowEvent.toEvKind)).trace a)
    {d : Place} (place : a.place root = some d)
    (put : a.store.put d (some (.owned (.handle o))) = some m'.store) {g : StrandId}
    (trace : m'.trace = Creation.appendEvents (Creation.appendEvents (m.emit s (evs.map RowEvent.toEvKind)).trace
      s g [.share o]) s g [Creation.written d]) :
    ∃ a1 out, Along R src m prior s f st0 inputs (done ++ [.own name ty, .declare y root name ver]) a1 out ∧
      a1.place = a.place ∧ a1.history = R.history src m'.trace ∧ a1.store = m'.store := by
  have tied : BoundLast (st0.applyAll done)
      { a with history := R.history src (m.emit s (evs.map RowEvent.toEvKind)).trace }
      (m.emit s (evs.map RowEvent.toEvKind)).trace :=
    fun r mem q at_ held there refers => refs.bound r mem q at_ held there refers
  obtain ⟨a1, out, along1, stored, places, hist⟩ := taken_object writes ready at_ along edge formed typed
    valid.validWith place put (H := R.history src m'.trace) fun a1 _ _ now =>
      historyAfter_same (b := { a with history := R.history src (m.emit s (evs.map RowEvent.toEvKind)).trace })
        rfl rfl (valid_same reads valid refs rfl)
        (historyAfter_share reads rfl tied (.handle o) (now.trans (by rw [trace])))
  exact ⟨a1, out, along1, places, hist, stored⟩

end Arrival

/-! ## What the state after the acts reads -/

section Reads

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {o : ObjId}

/-- No root of a state is placed at the state of an object that is apart from
all of them. -/
theorem apart_placed (apart : storeRootApart st a (.state o) = true) :
    ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → p.root ≠ .state o := by
  intro r mem p at_
  have both := List.all_eq_true.1 apart r mem
  simp only [at_, Option.all_some, Bool.and_eq_true, bne_iff_ne] at both
  exact both.1

/-- So is none of the state after the acts of a creation's or a share's edge,
where the new root is placed at a binding and so are the named constants. -/
theorem made_placed {done : List (Act σ)} (rootless : DescribeProof.Formed.Rootless done)
    (before : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → p.root ≠ .state o)
    (constants : ∀ c p, a.place (State.constRootName c) = some p → p.root ≠ .state o) {name y root ver : String}
    {ty : σ.Ty} {act : ActId} {x : String} (place : a.place root = some (Place.binding act x)) :
    ∀ r ∈ (st.applyAll (done ++ [.own name ty, .declare y root name ver])).roots, ∀ p, a.place r.1 = some p →
      p.root ≠ .state o := by
  intro r mem p at_
  rw [State.applyAll_append] at mem
  rcases declare_roots ((st.applyAll done).perform (.own name ty)) y root name ver r mem with eq | mem
  · rw [eq, place] at at_
    cases at_
    exact fun wrong => nomatch wrong
  · rw [own_roots] at mem
    rcases rootless_roots rootless st r mem with ⟨r', mem', eq⟩ | ⟨c, eq⟩
    · exact before r' mem' p (by rw [eq]; exact at_)
    · exact constants c p (by rw [← eq]; exact at_)

/-- What a state reads whose roots are placed off an object's state is the same
in a store that differs there alone, and its versions follow both stores alike. -/
theorem made_reads {store : Store} {v : SValuation} (cover : CoversUnder σ st a v)
    (kept : SameOn (· ≠ .state o) a.store store)
    (placed : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → p.root ≠ .state o) :
    Untouched σ st v a { a with store } ∧ versionsFollow σ st v { a with store } = versionsFollow σ st v a :=
  ⟨Others.untouched_of_kept (a' := { a with store }) kept
    (fun x _ _ _ => (kept.root (.constant x) fun e => nomatch e).symm) cover placed,
    Others.versionsFollow_same (a' := { a with store }) rfl rfl kept cover placed⟩

/-- A store that gets an owned value at a binding holds no reference that it did
not. -/
theorem unnamed_put {Z : Root → Prop} {s t : Store} {act : ActId} {x : String} {w : Owned}
    (put : s.put (Place.binding act x) (some (.owned w)) = some t)
    (unnamed : ∀ r v ts, s.root? r = some v → v.targets = some ts → ExitFacts.rootsOf ts v.support Z) :
    ∀ r v ts, t.root? r = some v → v.targets = some ts → ExitFacts.rootsOf ts v.support Z := by
  rw [Place.binding, Store.put_root] at put
  obtain rfl := Option.some.inj put
  intro r v ts look targets
  by_cases here : r = .binding act x
  · rw [here, Store.root?_setRoot_self] at look
    cases look
    cases targets
  · rw [Store.root?_setRoot_other _ _ here] at look
    exact unnamed r v ts look targets

/-- The arrival has at each ordinary root what the store holds that differs from
its own at the state of an object no reference names. -/
theorem made_holds {store : Store} (kept : SameOn (· ≠ .state o) a.store store)
    (placed : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → p.root ≠ .state o)
    (unnamed : ∀ r v ts, a.store.root? r = some v → v.targets = some ts →
      ExitFacts.rootsOf ts v.support (· ≠ .state o)) : Reader.holdsAt st store a = true := by
  have self : ∀ h : Option Held, sameHeld h h = true := fun h => by
    cases h with
    | none => rfl
    | some h => cases h <;> simp [sameHeld, Held.same]
  simp only [Reader.holdsAt, List.all_eq_true, Bool.or_eq_true, Option.all_eq_true, Bool.and_eq_true]
  intro r mem
  refine .inr fun p at_ h found => ?_
  have there : a.store.get? p = some h := (kept.get? p.path (placed r mem p at_)).symm.trans found
  refine ⟨by rw [there]; exact self _, .inr fun q sel => ?_⟩
  have away : q.root ≠ .state o := by
    obtain ⟨root, path⟩ := p
    cases path with
    | nil =>
      have look : a.store.root? root = some h := there
      cases h with
      | owned w => exact absurd sel List.not_mem_nil
      | ref z b => exact (unnamed _ _ _ look rfl).1 q sel
      | range b es keys => exact (unnamed _ _ _ look rfl).1 q sel
    | cons i path =>
      have look : a.store.get? ⟨root, i :: path⟩ = some h := there
      cases whole : a.store.root? root with
      | none => simp [Store.get?, whole] at look
      | some v =>
        cases v with
        | owned v =>
          simp only [Store.get?, whole, Option.map_eq_some_iff] at look
          obtain ⟨w, _, rfl⟩ := look
          exact absurd sel List.not_mem_nil
        | ref z b => simp [Store.get?, whole] at look
        | range b es keys => simp [Store.get?, whole] at look
  rw [show store.get? q = a.store.get? q from kept.get? q.path away]
  exact self _

end Reads

end FormsProof

end Kernel
