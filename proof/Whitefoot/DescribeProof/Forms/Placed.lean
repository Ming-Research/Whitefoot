module

public import Whitefoot.DescribeProof.Forms.Edges
public import Whitefoot.DescribeProof.Forms.Owned
public import Whitefoot.OwnProofs.UnmadeObjects
public import Whitefoot.OwnProofs.WaitingCreate

/-!
# The edge that binds a handle its row made (part L8, #2123)

The control of a creation and of a share gives the binding a handle of the
object the machine has just made or shared (EXEC-2, SHARE-1), and the edge does
so by two acts: a value of its own (`Act.own`), and the declaration of the root
that holds it. The value is known to be the handle this row made, no other one
(`taken_own`), and the declaration then holds under every valuation the run
admits (`taken_object`).

The history after the declaration is that of the machine: a creation's trace
gains the creation, the write of the new object's state and the write of the
handle, a share's the share and the write (`historyAfter_create`,
`historyAfter_share`). The write of the state ends no reference, since none
names an object that was not made yet (`UnmadeObjects.lean`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof OtherSteps StateProof Growing

/-! ## The trace -/

section Trace

variable {t : History} {r : Root} {held : Held}

/-- What the reference of a root was last bound to stays so after an event
that binds nothing. -/
private theorem last_kept {e : Event} (quiet : Unbinding e)
    (last : refValid t r = true → ∃ i, lastBind t r = some (i, held.targets.getD [], held.support)) :
    refValid (t.push e) r = true →
      ∃ i, lastBind (t.push e) r = some (i, held.targets.getD [], held.support) := by
  intro valid
  have same : lastBind (t.push e) r = lastBind t r := last_unbinding quiet
  rw [same]
  exact last (valid_before same valid)

private theorem written_kind (s o : StrandId) (p : Place) :
    invEvOf (fun _ => none) (⟨s, Creation.written p, o, false⟩ : Event) = some (.write p) := by
  simp [invEvOf, Creation.written]

private theorem written_quiet (s o : StrandId) (p : Place) :
    Unbinding (⟨s, Creation.written p, o, false⟩ : Event) := fun _ _ _ h => nomatch h

/-- A write of an object's state ends no reference that names nothing of it. -/
theorem state_spares {k : ObjKind} {o : ObjId} (apart : ∀ q ∈ held.targets.getD [] ++ held.support.places, q.root ≠ k.root o) :
    held.endedBy (.write ⟨k.root o, []⟩) = false := by
  unfold Held.endedBy
  refine Bool.or_eq_false_iff.2 ⟨List.any_eq_false.mpr fun q mem => ?_, ?_⟩
  · have ne := apart q (List.mem_append_left _ mem)
    simp [invalidates, machineRel, Ne.symm ne]
  · change held.support.places.any (rangePathEnds (.write ⟨k.root o, []⟩)) = false
    refine List.any_eq_false.mpr fun q mem => ?_
    have ne := apart q (List.mem_append_right _ mem)
    simp [rangePathEnds, invalidates, rangePathRel, Place.covers, ne]

/-- The events of a creation end the references that the write of the handle
ends, and no other. -/
theorem valid_created {k : ObjKind} {o : ObjId} {d : Place} (s g : StrandId)
    (last : refValid t r = true → ∃ i, lastBind t r = some (i, held.targets.getD [], held.support))
    (apart : ∀ q ∈ held.targets.getD [] ++ held.support.places, q.root ≠ k.root o) :
    refValid (Creation.createdTrace t s g k o d) r = (refValid t r && !held.endedBy (.write d)) := by
  have quiet : Unbinding (⟨s, .create o, g, false⟩ : Event) := fun _ _ _ h => nomatch h
  have made : refValid (t.push ⟨s, .create o, g, false⟩) r = refValid t r :=
    valid_after_quiet quiet (by simp [invEvOf]) fun _ h => nomatch h
  have last1 := last_kept quiet last
  have state := valid_after_change last1 (written_kind s g ⟨k.root o, []⟩) (written_quiet s g _) rfl
  have last2 := last_kept (written_quiet s g ⟨k.root o, []⟩) last1
  have handle := valid_after_change last2 (written_kind s g d) (written_quiet s g d) rfl
  simp only [Creation.createdTrace, Creation.append_cons, Creation.append_nil]
  rw [handle, state, made, state_spares apart, Bool.not_false, Bool.and_true]

/-- The events of a share end the references that the write of the handle ends,
and no other. -/
theorem valid_shared {o : ObjId} {d : Place} (s g : StrandId)
    (last : refValid t r = true → ∃ i, lastBind t r = some (i, held.targets.getD [], held.support)) :
    refValid (Creation.appendEvents (Creation.appendEvents t s g [.share o]) s g [Creation.written d]) r =
      (refValid t r && !held.endedBy (.write d)) := by
  have quiet : Unbinding (⟨s, .share o, g, false⟩ : Event) := fun _ _ _ h => nomatch h
  have made : refValid (t.push ⟨s, .share o, g, false⟩) r = refValid t r :=
    valid_after_quiet quiet (by simp [invEvOf]) fun _ h => nomatch h
  have handle := valid_after_change (last_kept quiet last) (written_kind s g d) (written_quiet s g d) rfl
  simp only [Creation.append_cons, Creation.append_nil]
  rw [handle, made]

end Trace

/-! ## The history the declaration leaves -/

section Histories

variable {σ : StateSetting} {hist : Array Event → σ.History} {st : State σ} {a a' : ArrivalAt σ} {t : History}
  {d : Place} {o : ObjId} {s g : StrandId}

/-- The trace after the creation of an object no reference names, whose handle
goes to `d`, is the history after the declaration of the root placed there. -/
theorem historyAfter_create {k : ObjKind} (reads : ReadsTrace σ hist) (before : a.history = hist t) (tied : BoundLast st a t)
    (unnamed : ∀ r v ts, a.store.root? r = some v → v.targets = some ts →
      ExitFacts.rootsOf ts v.support (· ≠ k.root o)) (w : Owned)
    (after : a'.history = hist (Creation.createdTrace t s g k o d)) :
    historyAfter st a a' d (some (.owned w)) (.write d) = true := by
  refine historyAfter_of_held reads before tied after (fun q held _ _ _ there refers whole _ last => ?_)
    fun _ is refers => by cases is; simp [Held.targets] at refers
  refine valid_created s g last fun z mem => ?_
  have look : a.store.root? q.root = some held := by simpa [Store.get?, whole] using there
  cases targets : held.targets with
  | none => simp [targets] at refers
  | some ts =>
    have apart := unnamed _ _ _ look targets
    rw [targets] at mem
    exact (List.mem_append.1 mem).elim (apart.1 z) (apart.2 z)

/-- The trace after a share whose handle goes to `d` is the history after the
declaration of the root placed there. -/
theorem historyAfter_share (reads : ReadsTrace σ hist) (before : a.history = hist t) (tied : BoundLast st a t)
    (w : Owned)
    (after : a'.history =
      hist (Creation.appendEvents (Creation.appendEvents t s g [.share o]) s g [Creation.written d])) :
    historyAfter st a a' d (some (.owned w)) (.write d) = true :=
  historyAfter_of_trace reads before tied after (fun _ _ _ _ _ _ _ last => valid_shared s g last)
    fun _ is refers => by cases is; simp [Held.targets] at refers

/-- A declaration is taken with any history that is right after its write. -/
theorem declared_with {y root x ver : String} {a1 : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st [.declare y root x ver] a a1 prior out) {H : σ.History}
    (after : ∀ v p, prior v → CoversUnder σ st a v → a1.place root = some p →
      historyAfter st a { a1 with history := H } p (contentIn (evalAll σ v st) (st.canon x)) (.write p) = true) :
    ∃ out', ActsTaken σ st [.declare y root x ver] a { a1 with history := H } prior out' := by
  have swap : ∀ (v : SValuation) (batch : List (String × Option Held)), prior v → CoversUnder σ st a v →
      (∀ n ∈ st.nodes, batch.lookup n.name = none) → ActTaken σ st (v.supply batch) a a1 (.declare y root x ver) →
      ActTaken σ st (v.supply batch) a { a1 with history := H } (.declare y root x ver) := by
    intro v batch admitted covers fresh here
    obtain ⟨p, place, put, entry, took, others, kept, free, typed, _, path⟩ := here
    refine ⟨p, place, put, entry, took, others, kept, free, typed, ?_, path⟩
    rw [evalAll_supply v st batch fresh]
    exact after v p admitted covers place
  cases taken with
  | cons _ _ _ _ _ _ _ _ here rest =>
    cases rest
    refine ⟨_, .cons st _ [] a _ _ prior _ (permit := .ordinary trivial) (fun v admitted covers => ?_) (.nil _ _ _)⟩
    obtain ⟨batch, fresh, act⟩ := here v admitted covers
    exact ⟨batch, fresh, swap v batch admitted covers fresh act⟩
  | known _ _ _ _ _ _ _ z h _ value here rest =>
    cases rest
    refine ⟨_, .known st _ [] a _ _ prior z h _ (permit := .ordinary trivial) value (fun v admitted covers => ?_) (.nil _ _ _)⟩
    obtain ⟨batch, fresh, act, content⟩ := here v admitted covers
    exact ⟨batch, fresh, swap v batch admitted covers fresh act, content⟩

end Histories

/-! ## The two acts -/

section Object

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)}

/-- The state after a value of its own has the roots it had. -/
theorem own_roots {σ : StateSetting} (st : State σ) (name : String) (ty : σ.Ty) :
    (st.perform (.own name ty)).roots = st.roots :=
  addValue_roots st name .own ty

/-- The two acts that bind a new handle are taken under every valuation
admitted before them. The handle `h` is the one the machine's row made: the
store after them is the arrival's with `h` at the root's place, and their
history is any one that is right after that write. -/
theorem taken_object (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f) {strand : Strand SourcePt}
    (at_ : m.strand? s = some strand) (along : Along R src m prior s f st0 inputs done a held)
    {name y root ver : String} {ty : (R.setting src).Ty}
    (edge : OnEdge R src f st0 (done ++ [.own name ty, .declare y root name ver]))
    (formed : (Act.own name ty).formedIn (st0.applyAll done) = true) {h : Held}
    (typed : typedHeld (R.setting src) h ty = true) {acc : List RowEvent}
    (valid : ValidWith m s f.readAct acc (st0.applyAll done) a) (binding : referentBinding root = none)
    {p : Place} (place : a.place root = some p)
    {store : Store} (put : a.store.put p (some h) = some store) {H : (R.setting src).History}
    (after : ∀ a1 : ArrivalAt (R.setting src), a1.store = store → a1.place = a.place → a1.history = H →
      historyAfter (st0.applyAll done) a a1 p (some h) (.write p) = true) :
    ∃ a1 out, Along R src m prior s f st0 inputs (done ++ [.own name ty, .declare y root name ver]) a1 out ∧
      a1.store = store ∧ a1.place = a.place ∧ a1.history = H := by
  have own := taken_own formed typed a held
  have along1 := along.step own fun _ => rfl
  have state1 : st0.applyAll (done ++ [.own name ty]) = (st0.applyAll done).perform (.own name ty) := by
    rw [State.applyAll_append]
    rfl
  have roots := own_roots (st0.applyAll done) name ty
  have valid1 : ValidWith m s f.readAct acc (st0.applyAll (done ++ [.own name ty])) a := by
    unfold ValidWith keepsValid at valid ⊢
    rw [state1, roots]
    exact valid
  have content : ∀ v, FromKnown (st0.applyAll done) (.own name ty) a a held name h v →
      contentIn (evalAll (R.setting src) v (st0.applyAll (done ++ [.own name ty])))
        ((st0.applyAll (done ++ [.own name ty])).canon name) = some h := by
    intro v from_
    rw [state1]
    exact own_known formed from_
  have type : (st0.applyAll (done ++ [.own name ty])).tyOf
      ((st0.applyAll (done ++ [.own name ty])).canon name) = some ty := by
    rw [state1]
    have fresh : (st0.applyAll done).fresh name = true := formed
    change ((st0.applyAll done).addValue name .own ty).tyOf
      (((st0.applyAll done).addValue name .own ty).canon name) = some ty
    rw [addValue_canon_self (Option.isNone_iff_eq_none.1 (fresh_parts fresh).2.1)]
    exact Extend.addValue_tyOf (fresh_parts fresh).1 _ _
  have row := along1.inRow (acts := [.declare y root name ver]) valid1 (by simpa using edge)
  obtain ⟨a1, out, taken, stored, places, _⟩ := writes.takes s f strand ready at_ _ _ a _ acc row trivial p (some h)
    store
    (fun v from_ _ => ⟨⟨binding, place, (content v from_).symm, rfl⟩, (valued_at (content v from_) type typed).2⟩)
    (fun wrong => nomatch wrong) put
  obtain ⟨out', taken'⟩ := declared_with (H := H) taken fun v q from_ _ at1 => by
    rw [places, place] at at1
    cases at1
    rw [content v from_, state1]
    have right := after { a1 with history := H } stored places rfl
    unfold historyAfter validAfter at right ⊢
    rw [roots]
    exact right
  refine ⟨{ a1 with history := H }, out', ?_, stored, places, rfl⟩
  have whole := along1.step taken' fun _ => places
  rw [List.append_assoc] at whole
  exact whole

end Object

end FormsProof

end Kernel
