module

public import Whitefoot.CallProof.OutsideKept
public import Whitefoot.DescribeProof.BodyKept
public import Whitefoot.StateProof.CallWrites

/-!
# The store the caller takes from a body call

The machine's edits have physical places. The caller lists a symbolic
root beside each such place. If a write covers a proper prefix of another
write, separation makes their symbolic roots the same. Otherwise the head
at the prefix survived the edits, including its variant and its size.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open CallProof

def Listed (ws : List (String × Place)) (q : Place) : Prop := ∃ x, (x, q) ∈ ws

variable {ws : List (String × Place)} {a b : Store}

/-- Strict ancestors must be containers even if the last slot is empty. -/
def ParentAt (s : Store) (p : Place) : Prop :=
  (∃ hp tag ps, s.get? p = some (.owned (.agg hp tag ps))) ∨
  ∃ m, s.get? p = some (.owned (.keyed m))

/-- The physical ancestors can include a sparse parent above the
parameter's referent. Only the version path requires aggregates throughout. -/
theorem ancestors (edits : KeptOutside (fun _ => True) (Listed ws) a b)
    (separate : ∀ w ∈ ws, ∀ v ∈ ws, v.2.covers w.2 = true → v.1 = w.1)
    (shapes : ∀ w ∈ ws, ∀ i < w.2.path.length,
      ParentAt a ⟨w.2.root, w.2.path.take i⟩) :
    ∀ w ∈ ws, ancestorsKept ws a b w = true := by
  intro w hw
  unfold ancestorsKept
  refine List.all_eq_true.mpr fun i hi => ?_
  let p : Place := ⟨w.2.root, w.2.path.take i⟩
  have above : p.covers w.2 = true := ov_covers_iff.mpr ⟨rfl, List.take_prefix i _⟩
  dsimp only
  rw [Bool.or_eq_true]
  by_cases hit : ∃ v ∈ ws, v.2.covers p = true
  · obtain ⟨v, hv, over⟩ := hit
    refine Or.inl (List.any_eq_true.mpr ⟨v, hv, ?_⟩)
    rw [Bool.and_eq_true, beq_iff_eq]
    exact ⟨separate w hw v hv (ov_covers_trans over above), over⟩
  right
  have head := edits.head (q := p) trivial (by
    rintro d ⟨x, hx⟩
    exact Bool.eq_false_iff.mpr fun cov => hit ⟨(x, d), hx, cov⟩)
  rcases shapes w hw i (List.mem_range.mp hi) with ⟨hp, tag, ps, was⟩ | ⟨m, was⟩
  · change a.get? p = _ at was
    rw [was] at head
    have after : ∃ qs, b.get? p = some (.owned (.agg hp tag qs)) ∧ ps.length = qs.length := by
      generalize b.get? p = h at head ⊢
      cases head with
      | same => exact ⟨_, rfl, rfl⟩
      | agg len => exact ⟨_, rfl, len⟩
    obtain ⟨qs, now, len⟩ := after
    simp only [p] at was now
    simp [was, now, len]
  · change a.get? p = _ at was
    rw [was] at head
    have after : ∃ n : Sparse, b.get? p = some (.owned (.keyed n)) ∧ n.numbers = m.numbers := by
      generalize b.get? p = h at head ⊢
      cases head with
      | same => exact ⟨_, rfl, rfl⟩
      | keyed eq => exact ⟨_, rfl, eq⟩
    obtain ⟨n, now, eq⟩ := after
    simp only [p] at was now
    simp [was, now, eq]

open StateProof.CallWrites (mem_callPlaces chosenTargets)

/-- What a call returned, from the places its row writes and the values its
clauses read, under one valuation. The setting is any, so the code may be the
whole function's or a member's. -/
theorem assembled {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation} {a b : ArrivalAt σ}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} (same : a.sameBut b)
    (compared : callCompared σ st info v a.store params = true)
    (outside : ∀ p, (∀ w ∈ callPlaces σ st info v a.store, ¬ w.2.overlaps p) → b.store.get? p = a.store.get? p)
    (one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, chosenTargets st v w = [t] ∧
      rowPlaces σ st v a.store w.1 t w.2 = some qs)
    (written : ∀ w ∈ callPlaces σ st info v a.store, attributedWrite st a w.1 w.2 = true ∧
      PlaceApart st a w.1 w.2 (atCall := true) ∧ PlaceApart st b w.1 w.2 (atCall := true) ∧
      ancestorsKept (callPlaces σ st info v a.store) a.store b.store w = true)
    (shown : shownAlike σ st v a b (callPlaces σ st info v a.store) = true)
    (lookups : lookupsKept st a b (callPlaces σ st info v a.store) = true)
    (read : CallReadSources σ st info v (returnFrame σ params result a.store b.store b.history))
    (typed : StoreTyped σ st b) (constants : ConstantsKept σ.toRelSetting a.entry a.store)
    (table : ∀ op, σ.rowOp info.callee = some op →
      rowExecuted σ info.callee params result a.store b.store = true ∧ rowAgrees σ st info v a b params = true) :
    CallReturned σ st info v a b params result := by
  have rows : rowExecuted σ info.callee params result a.store b.store = true ∧
      rowAgrees σ st info v a b params = true := by
    cases body : σ.rowOp info.callee with
    | none => simp [rowExecuted, rowAgrees, body]
    | some op => exact table op body
  refine ⟨same, compared, ?_, ?_, shown, lookups, read, typed, constants, rows⟩
  · intro p free
    apply outside
    rintro ⟨r, q⟩ hq
    obtain ⟨w, hw, t, ht, _, hq⟩ := mem_callPlaces.mp hq
    obtain ⟨listed, yes⟩ := List.mem_filter.mp ht
    obtain ⟨t', qs, unique, resolved⟩ := one w hw
    rw [unique] at ht
    have eq := List.mem_singleton.mp ht
    subst t'
    rw [resolved] at hq
    exact free w hw t listed yes qs resolved q hq
  · intro w hw
    obtain ⟨t, qs, unique, resolved⟩ := one w hw
    refine ⟨t, qs, unique, resolved, fun q hq => ?_⟩
    have mem : (t.root, q) ∈ callPlaces σ st info v a.store := by
      refine mem_callPlaces.mpr ⟨w, hw, t, ?_, rfl, ?_⟩
      · rw [unique]
        exact List.mem_singleton_self _
      · rw [resolved]
        exact hq
    exact written _ mem

variable {R : Reader} {src : SourceProgram} {prior earlier : List (Machine SourcePt)} {s : StrandId}
  {made atEnd : Machine SourcePt} {g : Frame SourcePt} {store : Store} {events : List RowEvent}
  {c : Control SourcePt} {st : State (R.setting src)} {info : CallInfo (R.setting src)}
  {a1 a2 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}

/-- The machine and the arrival agree on the written places even when
another part of the same binding was moved into a by-value argument. -/
theorem takenAfter (same : a1.sameBut a2)
    (ended : CallEnds R src prior s made earlier g store events params atEnd c)
    (edits : KeptOutside (fun _ => True) (Listed ws) a1.store a2.store)
    (separate : ∀ w ∈ ws, ∀ v ∈ ws, v.2.covers w.2 = true → v.1 = w.1)
    (shapes : ∀ w ∈ ws, ∀ i < w.2.path.length,
      ParentAt a1.store ⟨w.2.root, w.2.path.take i⟩)
    {Z : Root → Prop} (kept : StrandLocal.SameOn Z atEnd.store (a2.store.emptied (c.vacated store)))
    (targets : ∀ w ∈ ws, Z w.2.root ∧ ∀ d ∈ c.vacated store, d.overlaps w.2 = false) :
    TakenAfter R src prior s made earlier g store events c ws a1 a2 params atEnd where
  same := same
  ended := ended
  outside := by
    intro p free
    refine edits.apart (q := p) trivial ?_
    rintro q ⟨x, listed⟩
    exact Bool.eq_false_iff.mpr (free (x, q) listed)
  around := ancestors edits separate shapes
  taken := fun w hw => place_of_emptied kept (targets w hw).1 (targets w hw).2

/-- Apply the call comparison at this very return. The second half of
`CallWriteApart` takes the store constructed above, so the lookup result
and both apart judgments are for the same set of physical places. -/
theorem returned {env : Env} {start : EntryStart} {m : Machine SourcePt} {f : Frame SourcePt}
    {strand : Strand SourcePt} {k : SPt} {before after : List (Act (R.setting src))}
    {inputs args : SValuation → Prop} {v : SValuation} {result : RootEntry (R.setting src).toRelSetting}
    (apart : CallWriteApart R src env start m prior) (ready : Ready m s f)
    (arrived : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events c)
    (at_ : ArgumentsAt R src made earlier s g k before info after st inputs a1 args)
    (value : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (table : ∀ op, (R.setting src).rowOp info.callee = some op →
      rowExecuted (R.setting src) info.callee params result a1.store a2.store = true ∧
      rowAgrees (R.setting src) (st.applyAll before) info v a1 a2 params = true)
    (taken : TakenAfter R src (m :: prior) s made earlier g store events c
      (callPlaces (R.setting src) (st.applyAll before) info v a1.store) a1 a2 params atEnd)
    (compared : callCompared (R.setting src) (st.applyAll before) info v a1.store params = true)
    (one : ∀ w ∈ callWrites (R.setting src) info (st.applyAll before).canon,
      ∃ t qs, chosenTargets (st.applyAll before) v w = [t] ∧
        rowPlaces (R.setting src) (st.applyAll before) v a1.store w.1 t w.2 = some qs)
    (shown : shownAlike (R.setting src) (st.applyAll before) v a1 a2
      (callPlaces (R.setting src) (st.applyAll before) info v a1.store) = true)
    (typed : StoreTyped (R.setting src) (st.applyAll before) a2)
    (constants : ConstantsKept (R.setting src).toRelSetting a1.entry a1.store)
    (source : ∀ cl tag, (cl, tag) ∈ info.returnClauses → ∀ u ∈ cl.readUses,
      ReturnSelectionSource (R.setting src) (st.applyAll before) info v
        (returnFrame (R.setting src) params result a1.store a2.store a2.history) u)
    (available : ∀ cl tag, (cl, tag) ∈ info.returnClauses → ∀ u ∈ cl.readUses,
      u.available (R.setting src) (returnFrame (R.setting src) params result a1.store a2.store a2.history)) :
    CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result := by
  obtain ⟨first, later⟩ := apart s f ready arrived made earlier g strand store events c row k before info after st
    inputs a1 args at_ v value covers
  obtain ⟨last, lookups, _⟩ := later a2 params atEnd taken
  exact assembled taken.same compared taken.outside one
    (fun w hw => ⟨(first w hw).1, (first w hw).2, last w hw, taken.around w hw⟩) shown lookups
    (fun cl tag hc u hu => ⟨available cl tag hc u hu, source cl tag hc u hu⟩) typed constants table

end Kernel.DescribeProof.Returns
