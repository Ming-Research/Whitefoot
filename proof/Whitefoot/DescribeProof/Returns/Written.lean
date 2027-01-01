module

public import Whitefoot.DescribeProof.Returns.OrdinaryWrites
public import Whitefoot.StateProof.Header.Observed
public import Whitefoot.DescribeProof.Returns.Physical
public import Whitefoot.DescribeProof.Returns.Statements
public import Whitefoot.DescribeProof.EntryArrivals
public import Whitefoot.StateCallsAgree
public import Whitefoot.StateProof.Selections
public import Whitefoot.StateProof.Untouched
public import Whitefoot.StateProof.CallWrites
public import Whitefoot.StateProof.Extend.Call

/-!
# From a substituted write back to the argument it writes

`actualWrite` keeps the canonical value name and substitutes positions.
Recover the parameter of the original entry, so a caller passing the
same value twice still uses the right parameter for each effect.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {params : List (RootEntry σ.toRelSetting)} {x : String × RowRegion} {s : Store}

theorem actual_ref {w : String × RowRegion} (act : info.actualWrite st.canon w = some x) :
    ∃ r, info.refs.lookup w.1 = some r ∧ x.1 = st.canon r := by
  unfold CallInfo.actualWrite at act
  obtain ⟨r, ref, rest⟩ := Option.bind_eq_some_iff.mp act
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨r, ref, ?_⟩
  cases sel : w.2.selection <;> rw [sel] at rest
  case' interval =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  all_goals
    obtain ⟨_, _, final⟩ := Option.bind_eq_some_iff.mp rest
    have eq := Option.some.inj final
    exact congrArg Prod.fst eq.symm

/-- Recover the caller's write from a writes entry of the callee.
Use the steps in the boundary, since the tokens of a field and a
window part can coincide. Keep the parameter name even when two
arguments give the same canonical reference. -/
theorem entry_write {T K : Type} [TypeSys T] [ContractReads K]
    {b : Boundary T K} {sig : EntrySig σ} {tyOf : T → σ.Ty}
    (agree : CallViewsAgree info.callee sig tyOf b) (formed : info.formedIn st = true)
    {e : Entry} (mem : e ∈ b.row) (kind : e.cat = .writes) :
    ∃ row, (e.root, row) ∈ σ.rowWrites info.callee ∧ writtenAs row e.steps = true ∧
      ∃ r region, info.refs.lookup e.root = some r ∧
        info.actualWrite st.canon (e.root, row) = some (st.canon r, region) ∧
        (st.canon r, region) ∈ callWrites σ info st.canon := by
  have all := agree.regions
  unfold Boundary.regionsRead at all
  have listed : (e.root, e.steps) ∈ b.entriesOf .writes :=
    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨mem, by rw [kind]; rfl⟩, rfl⟩
  obtain ⟨row, hr, written⟩ := regionsWritten_right (Bool.and_eq_true_iff.mp all).2 listed
  obtain ⟨ref, region, actual, _⟩ := (Extend.callFormed_of formed).writes _ hr
  obtain ⟨r, lookup, same⟩ := actual_ref (st := st) actual
  change ref = st.canon r at same
  subst ref
  exact ⟨row, hr, written, r, region, lookup, actual, List.mem_filterMap.mpr ⟨_, hr, actual⟩⟩

/-- No key in the arguments is left over after pairing the
parameters with the actuals. Each parameter has a distinct key. -/
theorem named_argument (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    {name : String} (key : name ∈ info.values.map (·.1) ++ info.refs.map (·.1)) :
    ∃ e ∈ params, e.name = name := by
  have h := CallReads.formed_of formed
  have names : params.map (·.name) = info.contract.params := by
    have first := congrArg (List.map Prod.fst) args.1
    rw [List.map_map, h.params] at first
    exact first
  have size : (info.values.map (·.1) ++ info.refs.map (·.1)).length ≤ (params.map (·.name)).length :=
    Nat.le_of_eq (h.count.trans (congrArg List.length names.symm))
  suffices name ∈ params.map (·.name) from List.mem_map.mp this
  refine CallReads.nodup_full _ _ (List.nodup_cons.mp args.2.1).2 ?_ size name key
  intro y hy
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
  rcases (args.2.2 e he).2 with ⟨_, _, lookup, _⟩ | ⟨_, _, lookup, _⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, mem_of_lookup _ lookup, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, mem_of_lookup _ lookup, rfl⟩)

theorem reference_value (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    {e : RootEntry σ.toRelSetting} (he : e ∈ params) {r : String} (ref : info.refs.lookup e.name = some r) :
    ∃ ty, σ.referent e.ty = some ty ∧ st.tyOf (st.canon r) = some e.ty ∧
      contentIn (evalAll σ v st) (st.canon r) = some e.held := by
  rcases (args.2.2 e he).2 with ⟨_, _, val, _⟩ | ⟨r', ty, other, held, tp, refers, _⟩
  · exact absurd (List.mem_map.mpr ⟨_, mem_of_lookup _ ref, rfl⟩)
      (CallReads.nodup_apart (CallReads.formed_of formed).keys e.name
        (List.mem_map.mpr ⟨_, mem_of_lookup _ val, rfl⟩))
  · obtain rfl := Option.some.inj (ref.symm.trans other)
    exact ⟨ty, refers, tp, held⟩

theorem reference_entry (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    {name r : String} (ref : info.refs.lookup name = some r) :
    ∃ e ∈ params, e.name = name ∧ ∃ ty, σ.referent e.ty = some ty ∧ st.tyOf (st.canon r) = some e.ty ∧
      contentIn (evalAll σ v st) (st.canon r) = some e.held := by
  obtain ⟨e, he, name⟩ := named_argument (name := name) formed args
    (List.mem_append_right _ (List.mem_map.mpr ⟨_, mem_of_lookup _ ref, rfl⟩))
  rw [← name] at ref
  exact ⟨e, he, name, reference_value formed args he ref⟩

/-- A substituted write names a reference, with the type and content
of that very parameter in the return frame. -/
theorem write_argument (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (mem : x ∈ callWrites σ info st.canon) :
    ∃ w ∈ σ.rowWrites info.callee, info.actualWrite st.canon w = some x ∧
      ∃ e ∈ params, e.name = w.1 ∧ ∃ r ty, info.refs.lookup e.name = some r ∧ x.1 = st.canon r ∧
        σ.referent e.ty = some ty ∧ st.tyOf x.1 = some e.ty ∧
        contentIn (evalAll σ v st) x.1 = some e.held := by
  obtain ⟨w, hw, act⟩ := List.mem_filterMap.mp mem
  obtain ⟨r, ref, eq⟩ := actual_ref (st := st) act
  obtain ⟨e, he, name, ty, refers, tp, held⟩ := reference_entry formed args ref
  rw [← name] at ref
  exact ⟨w, hw, act, e, he, name, r, ty, ref, eq, refers, eq.symm ▸ tp, eq.symm ▸ held⟩

/-- The first resolution in `rowPlaces` is in the physical store. The
second resolution and the shape checks can only reject it. -/
theorem physical_places {t : RefTarget} {ref : String} {row : RowRegion} {ps : List Place}
    {h : Held} {ty : σ.Ty} (found : rowPlaces σ st v s ref t row = some ps)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root ref).ref = some h)
    (type : (st.tyOf (st.rangeSource t.root ref).ref).bind σ.referent = some ty) :
    row.places σ (fun y => ((row.positions.map fun z => (z, contentIndex (evalAll σ v st) z)).lookup y).join)
      ty h (captureContents s h) = some ps := by
  unfold rowPlaces at found
  dsimp only at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, hc, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, ht, found⟩ := Option.bind_eq_some_iff.mp found
  obtain rfl := Option.some.inj (held.symm.trans hc)
  obtain rfl := Option.some.inj (type.symm.trans ht)
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨qs, places, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  exact places.trans (congrArg some (show qs = ps from Option.some.inj found))

/-- Every place resolved at a writes entry of the boundary belongs to
the caller's list, under the root selected for that argument. -/
theorem written_places (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, chosenTargets st v w = [t] ∧
      rowPlaces σ st v s w.1 t w.2 = some qs)
    {name : String} {row : RowRegion} (mem : (name, row) ∈ σ.rowWrites info.callee) :
    ∃ r region, info.refs.lookup name = some r ∧
      info.actualWrite st.canon (name, row) = some (st.canon r, region) ∧
      ∃ a ∈ params, a.name = name ∧ ∃ ty t ps, σ.referent a.ty = some ty ∧
        chosenTargets st v (st.canon r, region) = [t] ∧
        region.places σ (fun y => ((region.positions.map fun z =>
          (z, contentIndex (evalAll σ v st) z)).lookup y).join) ty a.held (captureContents s a.held) = some ps ∧
        ∀ p ∈ ps, (t.root, p) ∈ callPlaces σ st info v s := by
  obtain ⟨refName, region, actual, _⟩ := (Extend.callFormed_of formed).writes _ mem
  obtain ⟨r, ref, same⟩ := actual_ref (st := st) actual
  change refName = st.canon r at same
  subst refName
  have listed : (st.canon r, region) ∈ callWrites σ info st.canon :=
    List.mem_filterMap.mpr ⟨_, mem, actual⟩
  obtain ⟨a, ha, name, ty, refers, tp, held⟩ := reference_entry formed args ref
  obtain ⟨t, ps, only, resolved⟩ := one _ listed
  have canon := Growing.canon_of_has well (has_of_tyOf tp)
  refine ⟨r, region, ref, actual, a, ha, name, ty, t, ps, refers, only, ?_, ?_⟩
  · refine physical_places resolved ?_ ?_
    · change contentIn _ (st.canon (st.canon r)) = _
      rw [canon, held]
    · change (st.tyOf (st.canon (st.canon r))).bind σ.referent = _
      rw [canon, tp]
      exact refers
  · intro p hp
    refine mem_callPlaces.mpr ⟨_, listed, t, ?_, rfl, ?_⟩
    · rw [only]
      exact List.mem_singleton_self _
    · rw [resolved]
      exact hp

/-- The chosen target survives canonicalization. The write still uses
the captured value even when another parameter has the same root. -/
theorem write_target (well : st.WellFormed = true) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params) (mem : x ∈ callWrites σ info st.canon)
    (source : ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → σ.referent e.ty = some ty →
      SelectedSource σ st v s r e.held ty ∧ TargetKept σ st v r) :
    ∃ w ∈ σ.rowWrites info.callee, info.actualWrite st.canon w = some x ∧
      ∃ e ∈ params, e.name = w.1 ∧ ∃ r, info.refs.lookup e.name = some r ∧ x.1 = st.canon r ∧
      ∃ t ty, σ.referent e.ty = some ty ∧ st.tyOf x.1 = some e.ty ∧
      contentIn (evalAll σ v st) x.1 = some e.held ∧ chosenTargets st v x = [t] ∧
      targetAt σ st v s t e.held ty = true ∧
      contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some e.held ∧
      (st.tyOf (st.rangeSource t.root x.1).ref).bind σ.referent = some ty := by
  obtain ⟨w, hw, actual, e, he, name, r, ty, ref, eq, refers, tp, held⟩ := write_argument formed args mem
  obtain ⟨t, only, at_⟩ := (source e he r ty ref refers).1
  have canon := Growing.canon_of_has well (has_of_tyOf tp)
  refine ⟨w, hw, actual, e, he, name, r, ref, eq, t, ty, refers, tp, held, ?_, at_, ?_, ?_⟩
  · rw [eq] at canon
    unfold chosenTargets
    rw [eq, CallReads.targetsOf_canon canon]
    exact only
  · change contentIn _ (st.canon x.1) = _
    rw [canon, held]
  · change (st.tyOf (st.canon x.1)).bind σ.referent = _
    rw [canon, tp]
    exact refers

/-- Passing a reference preserves the complete capture, including
the projection of an empty range. -/
theorem write_capture {before : Store} {h : Held} {ty : σ.Ty} {mode : Option RangeMode} {p : Place}
    (typed : captureTyped σ ty mode before p h = true)
    (same : ∀ q ∈ heldPlaces h, s.get? q = before.get? q) :
    captureTyped σ ty mode s p h = true ∧
      ∃ a, captureContents s h = some a ∧ captureContents before h = some a := by
  refine ⟨EntryFrame.captured_agree (fun q hq => (same q hq).symm) typed, ?_⟩
  rw [captureContents_agree h same]
  cases h with
  | ref q ks =>
    obtain ⟨a, found⟩ := EntryFrame.captured_present typed q (List.mem_singleton.mpr rfl)
    exact ⟨a, by simp [captureContents, ownedAt, found], by simp [captureContents, ownedAt, found]⟩
  | range => exact ⟨_, rfl, rfl⟩
  | _ => cases typed

end Kernel.DescribeProof.Returns
