import Whitefoot.DescribeProof.EntryArrivals
import Whitefoot.StateCallsAgree
import Whitefoot.StateProof.CallWrites
import Whitefoot.StateProof.Extend.Call

/-!
# From a substituted write back to the argument it writes

`actualWrite` keeps the canonical value name and substitutes positions.
Recover the parameter of the original entry, so a caller passing the
same value twice still uses the right parameter for each effect.
-/

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {params : List (RootEntry σ.toRelSetting)} {x : String × RowRegion} {s : Store}

private theorem actual_ref {w : String × RowRegion} (act : info.actualWrite st.canon w = some x) :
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

/-- No key in the reference arguments is left over after pairing the
parameters with the actuals. Each parameter has a distinct key. -/
private theorem named_argument (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    {name r : String} (ref : info.refs.lookup name = some r) :
    ∃ e ∈ params, e.name = name := by
  have h := CallReads.formed_of formed
  have names : params.map (·.name) = info.contract.params := by
    have first := congrArg (List.map Prod.fst) args.1
    rw [List.map_map, h.params] at first
    exact first
  have size : (info.values.map (·.1) ++ info.refs.map (·.1)).length ≤ (params.map (·.name)).length :=
    Nat.le_of_eq (h.count.trans (congrArg List.length names.symm))
  suffices name ∈ params.map (·.name) from List.mem_map.mp this
  refine CallReads.nodup_full _ _ (List.nodup_cons.mp args.2.1).2 ?_ size name
    (List.mem_append_right _ (List.mem_map.mpr ⟨_, mem_of_lookup _ ref, rfl⟩))
  intro y hy
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
  rcases (args.2.2 e he).2 with ⟨_, _, lookup, _⟩ | ⟨_, _, lookup, _⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, mem_of_lookup _ lookup, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, mem_of_lookup _ lookup, rfl⟩)

private theorem reference_entry (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    {name r : String} (ref : info.refs.lookup name = some r) :
    ∃ e ∈ params, e.name = name ∧ ∃ ty, σ.referent e.ty = some ty ∧ st.tyOf (st.canon r) = some e.ty ∧
      contentIn (evalAll σ v st) (st.canon r) = some e.held := by
  obtain ⟨e, he, name⟩ := named_argument formed args ref
  rw [← name] at ref
  refine ⟨e, he, name, ?_⟩
  rcases (args.2.2 e he).2 with ⟨_, _, val, _⟩ | ⟨r', ty, other, held, tp, refers, _⟩
  · exact absurd (List.mem_map.mpr ⟨_, mem_of_lookup _ ref, rfl⟩)
      (CallReads.nodup_apart (CallReads.formed_of formed).keys e.name
        (List.mem_map.mpr ⟨_, mem_of_lookup _ val, rfl⟩))
  · obtain rfl := Option.some.inj (ref.symm.trans other)
    exact ⟨ty, refers, tp, held⟩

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
private theorem physical_places {t : RefTarget} {ref : String} {row : RowRegion} {ps : List Place}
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
  exact places.trans (congrArg some (show qs = ps from Option.some.inj found))

/-- Every place resolved at a writes entry of the boundary belongs to
the caller's list, under the root selected for that argument. -/
theorem entry_places {T K : Type} [TypeSys T] [ContractReads K]
    {b : Boundary T K} {sig : EntrySig σ} {tyOf : T → σ.Ty}
    (agree : CallViewsAgree info.callee sig tyOf b) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, chosenTargets st v w = [t] ∧
      rowPlaces σ st v s w.1 t w.2 = some qs)
    {e : Entry} (mem : e ∈ b.row) (kind : e.cat = .writes) :
    ∃ row r region, writtenAs row e.steps = true ∧ info.refs.lookup e.root = some r ∧
      info.actualWrite st.canon (e.root, row) = some (st.canon r, region) ∧
      ∃ a ∈ params, a.name = e.root ∧ ∃ ty t ps, σ.referent a.ty = some ty ∧
        chosenTargets st v (st.canon r, region) = [t] ∧
        region.places σ (fun y => ((region.positions.map fun z =>
          (z, contentIndex (evalAll σ v st) z)).lookup y).join) ty a.held (captureContents s a.held) = some ps ∧
        ∀ p ∈ ps, (t.root, p) ∈ callPlaces σ st info v s := by
  obtain ⟨row, _, written, r, region, ref, actual, listed⟩ := entry_write agree formed mem kind
  obtain ⟨a, ha, name, ty, refers, tp, held⟩ := reference_entry formed args ref
  obtain ⟨t, ps, only, resolved⟩ := one _ listed
  have canon := Growing.canon_of_has well (has_of_tyOf tp)
  refine ⟨row, r, region, written, ref, actual, a, ha, name, ty, t, ps, refers, only, ?_, ?_⟩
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
private theorem canonical_target (well : st.WellFormed = true) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params) (mem : x ∈ callWrites σ info st.canon)
    (source : ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → σ.referent e.ty = some ty →
      contentIn (evalAll σ v st) (st.canon r) = some e.held → st.tyOf (st.canon r) = some e.ty →
      SelectedSource σ st v s r e.held ty) :
    ∃ e ∈ params, ∃ t ty, chosenTargets st v x = [t] ∧
      targetAt σ st v s t e.held ty = true ∧
      contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some e.held ∧
      (st.tyOf (st.rangeSource t.root x.1).ref).bind σ.referent = some ty := by
  obtain ⟨_, _, _, e, he, _, r, ty, ref, eq, refers, tp, held⟩ := write_argument formed args mem
  obtain ⟨t, only, at_⟩ := source e he r ty ref refers (eq ▸ held) (eq ▸ tp)
  have canon := Growing.canon_of_has well (has_of_tyOf tp)
  refine ⟨e, he, t, ty, ?_, at_, ?_, ?_⟩
  · rw [eq] at canon
    unfold chosenTargets
    rw [eq, CallReads.targetsOf_canon canon]
    exact only
  · change contentIn _ (st.canon x.1) = _
    rw [canon, held]
  · change (st.tyOf (st.canon x.1)).bind σ.referent = _
    rw [canon, tp]
    exact refers

/-- Specialize the live-reference clause of #2161 at the caller's
argument evaluation. #2162 gives liveness also for temporary arguments
and for parameters that no return clause reads. -/
theorem write_target {R : Reader} {src : SourceProgram} {start : State (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    {store : Store} {passed : List (String × Held)} {params : List (RootEntry (R.setting src).toRelSetting)}
    (well : (start.applyAll before).WellFormed = true) (formed : info.formedIn (start.applyAll before) = true)
    (gives : ArgumentsPassed R src start before info a inputs store passed a1 values)
    (hv : values v) (cov : CoversUnder (R.setting src) (start.applyAll before) a1 v)
    (args : ReturnArgs (R.setting src) (start.applyAll before) info v params)
    (mem : x ∈ callWrites (R.setting src) info (start.applyAll before).canon)
    (selects : ∀ r h tr ty,
      contentIn (evalAll (R.setting src) v (start.applyAll before)) ((start.applyAll before).canon r) = some h →
      (start.applyAll before).tyOf ((start.applyAll before).canon r) = some tr →
      (R.setting src).referent tr = some ty → (start.applyAll before).placesKnown r = true →
      LiveReference start a inputs before a1 values v r →
      SelectedSource (R.setting src) (start.applyAll before) v a1.store r h ty ∧
        TargetKept (R.setting src) (start.applyAll before) v r) :
    let st := start.applyAll before
    ∃ e ∈ params, ∃ t ty, chosenTargets st v x = [t] ∧
      targetAt (R.setting src) st v a1.store t e.held ty = true ∧
      contentIn (evalAll (R.setting src) v st) (st.rangeSource t.root x.1).ref = some e.held ∧
      (st.tyOf (st.rangeSource t.root x.1).ref).bind (R.setting src).referent = some ty := by
  refine canonical_target (s := a1.store) well formed args mem ?_
  intro e _ r ty ref refers content tp
  have live := (gives.references v hv cov e.name r e.held e.ty ty ref content tp refers).1
  have formation : info.argumentsFormed (start.applyAll before) = true := (Bool.and_eq_true_iff.mp formed).1
  exact (selects r e.held e.ty ty content tp refers (EntryRows.references_known formation ref) live).1

/-- Transfer the room for the last slot from the physical aggregate to
the version. There need not yet be a value in the slot. -/
theorem writes_alike {version stored : Owned} {q : Path}
    (physical : StateProof.CallWrites.Takes stored stored q)
    (shapes : ∀ y : Path, y <+: q → y ≠ q → shapeAt (some version) y = shapeAt (some stored) y) :
    writesAlike version stored q = true := by
  refine StateProof.CallWrites.Takes.alike ⟨fun y hy ne => ?_, fun ne => ?_⟩
  · rw [shapes y hy ne]
    exact physical.above y hy ne
  obtain ⟨p, i, rfl⟩ := snoc_of_ne ne
  have shorter : p ≠ p ++ [i] := by
    intro eq
    have := congrArg List.length eq
    simp at this
  have same := shapes p (List.prefix_append _ _) shorter
  have agg := (physical.above p (List.prefix_append _ _) shorter).2
  obtain ⟨a, found, slot⟩ := (setAt_isSome p stored i none).mp (physical.part ne)
  rw [shapeAt_some, found, Option.map_some] at agg
  rw [shapeAt_some, shapeAt_some, found, Option.map_some] at same
  obtain ⟨b, at_, shape⟩ := Option.map_eq_some_iff.mp same
  exact (setAt_isSome p version i none).mpr ⟨b, at_, setAt_shaped shape.symm agg slot⟩

private theorem checked {p : Prop} [Decidable p] (h : p) : (guard p : Option Unit) = some () := by
  simp [guard, h]

/-- Assemble the physical and version lookups of a row. Use the
captured positions for both, including when the selection is empty. -/
theorem resolve_write {t : RefTarget} {h : Held} {ty : σ.Ty} {w stored target : Owned} {ps : List Place}
    (only : chosenTargets st v x = [t])
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some h)
    (type : (st.tyOf (st.rangeSource t.root x.1).ref).bind σ.referent = some ty)
    (ver : (st.rootVer t.root).bind (contentValue (evalAll σ v st)) = some w)
    (data : (st.rangeSource t.root x.1).stored (v.place t.root)
      ((st.projectionOf t.root).bind (contentIn (evalAll σ v st))) s = some stored)
    (select : (st.rangeSource t.root x.1).selected (v.place t.root)
      ((st.projectionOf t.root).bind (contentIn (evalAll σ v st))) h w = some target)
    (places :
      let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex (evalAll σ v st) z)).lookup y).join
      x.2.places σ idx ty h (captureContents s h) = some ps ∧ x.2.places σ idx ty h (some target) = some ps)
    (room : ∀ z ∈ ps, ∃ q, pathOf st v t.root x.1 z = some q ∧ StateProof.CallWrites.Takes stored stored q ∧
      ∀ y : Path, y <+: q → y ≠ q → shapeAt (some w) y = shapeAt (some stored) y) :
    rowPlaces σ st v s x.1 t x.2 = some ps := by
  have mem : t ∈ chosenTargets st v x := by rw [only]; exact List.mem_cons_self
  have chosen := (List.mem_filter.mp mem).2
  have ok : (ps.all fun z => (pathOf st v t.root x.1 z).any (writesAlike w stored)) = true := by
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨q, at_, physical, shapes⟩ := room z hz
    rw [at_]
    exact writes_alike physical shapes
  unfold rowPlaces
  dsimp only
  refine Option.bind_eq_some_iff.mpr ⟨(), checked chosen, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨h, held, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨ty, type, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨w, ver, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨stored, data, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨target, select, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨ps, places.1, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(), checked places.2, ?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨(), checked ok, rfl⟩

end Kernel.DescribeProof.Returns
