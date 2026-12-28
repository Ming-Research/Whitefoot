import Whitefoot.DescribeProof.Returns.Physical
import Whitefoot.DescribeProof.EntryArrivals
import Whitefoot.StateCallsAgree
import Whitefoot.StateProof.Selections
import Whitefoot.StateProof.Untouched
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

private theorem reference_entry (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    {name r : String} (ref : info.refs.lookup name = some r) :
    ∃ e ∈ params, e.name = name ∧ ∃ ty, σ.referent e.ty = some ty ∧ st.tyOf (st.canon r) = some e.ty ∧
      contentIn (evalAll σ v st) (st.canon r) = some e.held := by
  obtain ⟨e, he, name⟩ := named_argument (name := name) formed args
    (List.mem_append_right _ (List.mem_map.mpr ⟨_, mem_of_lookup _ ref, rfl⟩))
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
    (within : heldWithin σ st v t x.1 = true)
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
  refine Option.bind_eq_some_iff.mpr ⟨(), checked ok, ?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨(), checked within, rfl⟩

/-- The physical capture is already known. It remains to compare
the row on that value to the row on the selected part of the version. -/
def WriteParts (st : State σ) (v : SValuation) (s : Store) (x : String × RowRegion)
    (t : RefTarget) (h : Held) (ty : σ.Ty) (actual : Owned) : Prop :=
  let memo := evalAll σ v st
  let parent := (st.projectionOf t.root).bind (contentIn memo)
  let src := st.rangeSource t.root x.1
  let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex memo z)).lookup y).join
  ∃ w stored target ps,
    (st.rootVer t.root).bind (contentValue memo) = some w ∧
    src.stored (v.place t.root) parent s = some stored ∧
    src.selected (v.place t.root) parent h w = some target ∧
    x.2.places σ idx ty h (some actual) = some ps ∧
    x.2.places σ idx ty h (some target) = some ps ∧
    ((st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [] → heldWithin σ st v t x.1 = true) ∧
    ∀ z ∈ ps, ∃ q, pathOf st v t.root x.1 z = some q ∧ StateProof.CallWrites.Takes stored stored q ∧
      ∀ y : Path, y <+: q → y ≠ q → shapeAt (some w) y = shapeAt (some stored) y

/-- A write below the capture uses the shape of each ancestor of the
capture and then the path selected by the row. The last slot may be
empty, including when it is the next slot of a window. -/
private theorem takes_through {w a : Owned} {r tail : Path} (part : w.at? r = some a)
    (above : ∀ y : Path, y <+: r → y ≠ r → (shapeAt (some w) y).join.isSome = true)
    (below : StateProof.CallWrites.Takes a a tail) : StateProof.CallWrites.Takes w w (r ++ tail) := by
  constructor
  · intro y hy ne
    refine ⟨rfl, ?_⟩
    by_cases under : r <+: y
    · obtain ⟨u, rfl⟩ := under
      have sub := (List.prefix_append_right_inj r).1 hy
      have present := (below.above u sub (fun eq => ne (by rw [eq]))).2
      rw [shapeAt_some, rel_at?_append, part]
      exact present
    · exact above y ((List.prefix_or_prefix_of_prefix hy (List.prefix_append r tail)).resolve_right under)
        (fun eq => under (by rw [eq]; exact List.prefix_refl _))
  · intro ne
    by_cases empty : tail = []
    · subst tail
      rw [List.append_nil] at ne ⊢
      exact setAt_of_at ne part
    exact setAt_below part (below.part empty)

/-- A strict ancestor with a descendant is either an aggregate or a
map. In version coordinates the location check excludes the latter. -/
private theorem shapes_of_unmapped {w a : Owned} {r : Path}
    (part : w.at? r = some a) (clear : w.unmapped r = true) :
    ∀ y : Path, y <+: r → y ≠ r → (shapeAt (some w) y).join.isSome = true := by
  rintro y ⟨tail, rfl⟩ ne
  cases tail with
  | nil => exact absurd (List.append_nil y).symm ne
  | cons i rest =>
    have notMap := unmapped_iff.mp clear y (i :: rest) rfl (List.cons_ne_nil _ _)
    rw [rel_at?_append] at part
    obtain ⟨b, found, step⟩ := Option.bind_eq_some_iff.mp part
    rw [shapeAt_some, found]
    cases b with
    | agg => rfl
    | keyed m => exact absurd found (notMap m)
    | _ => cases step

private theorem within_unmapped {src : RangeSource} {p : Place} {ks : List Place} {r : Path}
    {base : Option Place} {parent : Option Held} {ty refTy : Option σ.Ty} {w : Owned}
    (locs : src.locs ≠ []) (path : src.versionPath base parent p = some r)
    (within : src.within σ base parent (some (.ref p ks)) refTy ty (some w) = true) :
    w.unmapped r = true := by
  have nonempty : src.locs.isEmpty = false := by
    cases h : src.locs with
    | nil => exact absurd h locs
    | cons => rfl
  rw [RangeSource.within, nonempty, Bool.false_or, Option.any_some] at within
  have check := (Bool.and_eq_true_iff.1 (List.all_eq_true.mp within p List.mem_cons_self)).2
  rw [path] at check
  exact check

/-- For a plain capture from an ordinary root, the physical walk
also selects the version's value. Only the physical row needs to be
resolved, even if the argument points inside the root. -/
theorem WriteParts.plain {a : ArrivalAt σ} {t : RefTarget} {ty : σ.Ty}
    {q : Place} {ks : List Place} {actual : Owned} {ps : List Place}
    (cover : CoversUnder σ st a v) (ordinary : st.formal? t.root = none)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some (.ref q ks))
    (plain : t.capture = .plain) (target : targetAt σ st v a.store t (.ref q ks) ty = true)
    (here : ownedAt a.store q = some actual)
    (physical :
      let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex (evalAll σ v st) z)).lookup y).join
      x.2.places σ idx ty (.ref q ks) (some actual) = some ps)
    (within : (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [] → heldWithin σ st v t x.1 = true)
    (above : (st.writeSource (st.locationsOf t) t.root x.1).locs = [] → t.path ≠ [] →
      ∀ p w r, v.place t.root = some p → ownedAt a.store p = some w → q = ⟨p.root, p.path ++ r⟩ → w.unmapped r = true)
    (below : ∀ z ∈ ps, ∃ tail, z = ⟨q.root, q.path ++ tail⟩ ∧ StateProof.CallWrites.Takes actual actual tail) :
    WriteParts st v a.store x t (.ref q ks) ty actual := by
  obtain ⟨p, ver, baseTy, hp, root, _, _, src⟩ := sourceAt_of_targetAt
    (v' := v) (memo := evalAll σ v st) (tyOf := st.tyOf) target
    (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  have proj : st.projectionOf t.root = none := by
    unfold State.projectionOf
    rw [ordinary]
    rfl
  have selected : selectedPlace σ a.store (contentIndex (evalAll σ v st)) baseTy (.ref p) t.path = some q := by
    rcases src with ⟨_, _, parent, par, sel⟩ | ⟨saved, _⟩ | ⟨_, _, _, _, elem, _⟩
    · rw [proj, parentIn] at par
      cases par
      exact sel
    · rw [plain] at saved
      cases saved
    · rw [plain] at elem
      cases elem
  obtain ⟨w, r, _, stored, rfl, walk, part⟩ := selected_ref selected here
  obtain ⟨b, hb, agree⟩ := cover.2.2.2.1 (t.root, ver) (mem_of_lookup _ root)
  change a.place t.root = some b at hb
  rw [← cover.2.1, hp] at hb
  cases hb
  change RootAgreement st _ _ _ t.root ver p at agree
  unfold RootAgreement at agree
  rw [ordinary] at agree
  have value : contentValue (evalAll σ v st) ver = some w := by
    unfold contentValue
    rw [← agree.1]
    exact stored
  have projection : (st.rangeSource t.root x.1).projection = none := proj
  have clear : w.unmapped r = true := by
    by_cases empty : t.path = []
    · rw [empty, walkPath] at walk
      cases walk
      rfl
    let src := st.writeSource (st.locationsOf t) t.root x.1
    by_cases noLoc : src.locs = []
    · exact above noLoc empty p w r hp stored rfl
    have ok := within noLoc
    change contentIn (evalAll σ v st) src.ref = _ at held
    unfold heldWithin at ok
    dsimp only at ok
    rw [root, Option.any_some, hp, value] at ok
    change src.within σ (some p) _ (contentIn (evalAll σ v st) src.ref) _ _ (some w) = true at ok
    rw [held] at ok
    exact within_unmapped noLoc (versionPath_plain (src := src) proj p _ r) ok
  have shapes := shapes_of_unmapped part clear
  refine ⟨w, w, actual, ps, ?_, ?_, ?_, physical, physical, within, ?_⟩
  · rw [root]
    exact value
  · rw [RangeSource.stored, projection, hp]
    exact stored
  · rw [RangeSource.selected, hp, versionPath_plain projection]
    exact part
  · intro z hz
    obtain ⟨tail, rfl, takes⟩ := below z hz
    refine ⟨r ++ tail, ?_, takes_through part shapes takes, fun _ _ _ => rfl⟩
    change pathOf st v t.root x.1 ⟨p.root, (p.path ++ r) ++ tail⟩ = some (r ++ tail)
    rw [List.append_assoc, pathOf, hp, versionPath_plain projection]

/-- Writing the entire referent needs no layout or index evidence.
The capture check already types the only terminal observation. -/
private theorem whole_places {q p : Place} {ks : List Place} {ty : σ.Ty} {mode : Option RangeMode}
    {actual : Owned} (idx : String → Option Int)
    (typed : captureTyped σ ty mode s p (.ref q ks) = true)
    (here : captureContents s (.ref q ks) = some actual) :
    RowRegion.places σ { path := [] } idx ty (.ref q ks) (some actual) = some [q] := by
  rw [captureTyped, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at typed
  obtain ⟨⟨_, eq⟩, good⟩ := typed
  subst p
  change ownedAt s q = some actual at here
  rw [here, Option.any_some] at good
  have parts : RowRegion.parts σ { path := [] } idx ty (some actual) false =
      [{ path := [], value := some actual }] := by
    change observePath σ idx [] [] ty (some actual) false = _
    rw [observe_nil, Option.all_some, good]
  unfold RowRegion.places
  dsimp only
  rw [parts]
  change some [Place.mk q.root (q.path ++ [])] = some [q]
  rw [List.append_nil]

/-- For ordinary direct references, check the argument's ancestors
and the physical row separately. Projected and saved captures still
need their version coordinates. -/
def ResolveParts (st : State σ) (v : SValuation) (s : Store) (x : String × RowRegion)
    (t : RefTarget) (h : Held) (ty : σ.Ty) (actual : Owned) : Prop :=
  match h, st.formal? t.root, t.capture with
  | .ref q _, none, .plain =>
    let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex (evalAll σ v st) z)).lookup y).join
    ((st.writeSource (st.locationsOf t) t.root x.1).locs = [] → t.path ≠ [] →
      ∀ p w r, v.place t.root = some p → ownedAt s p = some w → q = ⟨p.root, p.path ++ r⟩ → w.unmapped r = true) ∧
    ((st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [] → heldWithin σ st v t x.1 = true) ∧
    (x.2 ≠ { path := [] } → PhysicalRow σ x.2 idx ty actual)
  | _, _, _ => WriteParts st v s x t h ty actual

theorem ResolveParts.written {a : ArrivalAt σ} {p : Place} {mode : Option RangeMode}
    {t : RefTarget} {ty : σ.Ty} {h : Held} {actual : Owned}
    (parts : ResolveParts st v a.store x t h ty actual) (laws : StateLaws σ)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some h)
    (cover : CoversUnder σ st a v) (target : targetAt σ st v a.store t h ty = true)
    (typed : captureTyped σ ty mode a.store p h = true) (here : captureContents a.store h = some actual) :
    WriteParts st v a.store x t h ty actual := by
  unfold ResolveParts at parts
  cases h with
  | ref q ks =>
    cases ordinary : st.formal? t.root with
    | some d => rw [ordinary] at parts; exact parts
    | none =>
      rw [ordinary] at parts
      cases plain : t.capture <;> rw [plain] at parts
      case plain =>
        obtain ⟨above, within, rest⟩ := parts
        by_cases whole : x.2 = { path := [] }
        · refine WriteParts.plain (ps := [q]) cover ordinary held plain target here ?_ within above ?_
          · rw [whole]
            exact whole_places _ typed here
          · intro z hz
            obtain rfl := List.mem_singleton.mp hz
            exact ⟨[], by simp, StateProof.CallWrites.Takes.whole _ _⟩
        have valid : typedHeld σ (.owned actual) ty = true := by
          rw [captureTyped, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at typed
          obtain ⟨⟨_, eq⟩, good⟩ := typed
          change ownedAt a.store q = some actual at here
          rw [eq, here, Option.any_some] at good
          exact good
        obtain ⟨ps, physical, below⟩ := (rest whole).places laws valid q ks
        exact WriteParts.plain cover ordinary held plain target here physical within above below
      all_goals exact parts
  | _ => exact parts

theorem WriteParts.resolve {t : RefTarget} {h : Held} {ty : σ.Ty} {actual : Owned}
    (parts : WriteParts st v s x t h ty actual)
    (only : chosenTargets st v x = [t])
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some h)
    (type : (st.tyOf (st.rangeSource t.root x.1).ref).bind σ.referent = some ty)
    (captured : captureContents s h = some actual) :
    ∃ ps, rowPlaces σ st v s x.1 t x.2 = some ps := by
  obtain ⟨w, stored, target, ps, ver, data, sel, physical, symbolic, within, room⟩ := parts
  refine ⟨ps, resolve_write only held type ver data sel ⟨?_, symbolic⟩ ?_ room⟩
  · rw [captured]
    exact physical
  by_cases empty : (st.writeSource (st.locationsOf t) t.root x.1).locs = []
  · obtain ⟨root, found, _⟩ := Option.bind_eq_some_iff.mp ver
    simp only [heldWithin, found, Option.any_some, RangeSource.within, empty, List.isEmpty_nil, Bool.true_or]
  exact within empty

end Kernel.DescribeProof.Returns
