module

public import Whitefoot.StateProof.PlacesAgree
public import Whitefoot.DescribeProof.ReferentVersions.ReturnStores
public import Whitefoot.DescribeProof.ReferentVersions.StoredWhole

/-! # A changed projected version has an original written slot (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.CallReads StateProof.Growing
  StateProof.Extend StateProof.Writes DescribeProof

/-- A missing input can erase a version even when no path was selected.
With an actual capture, a change requires a differing outermost write. -/
theorem differing_path_of_change {Q : Path → Prop} {input new old : Option Held} {p : Owned}
    (fold : Became Q Q input new old) (actual : ownedOf input = some p) (changed : new ≠ old) :
    ∃ w q, old = some (.owned w) ∧ DifferingWrite Q w p q := by
  rcases fold with ⟨_, same⟩ | ⟨none_, _⟩ | ⟨w, y, m, prev, found, next, mix, due⟩
  · exact (changed same).elim
  · cases none_.symm.trans actual
  obtain rfl := Option.some.inj (found.symm.trans actual)
  apply Classical.byContradiction
  intro absent
  have eq := (mixed_differences mix due).untouched fun q diff => absent ⟨w, q, prev, diff⟩
  exact changed (by rw [prev, next, eq])

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
  {info : CallInfo σ} {r old new : String} {d : FormalReads} {ty : σ.Ty} {h : Held}
  {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
  {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

/-- Read the change at the valuation supplied by this particular return. -/
theorem changed_capture_path (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (root : st.rootVer r = some old) (next : (callWritten σ st info).rootVer r = some new)
    (changed : contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old)
    {p : Owned} (present : captureContents b.store h = some p) :
    ∃ w q, contentIn (evalAll σ v st) old = some (.owned w) ∧
      DifferingWrite (PathAt st info v a.store r) w p q := by
  let u := v.supply (newInputs st (callWritten σ st info) (rootContent st b))
  have inv := callWritten_inv laws (wellFormed_iff.mp wf) (callFormed_of formed)
  have inputs : CallInputs st info b u := by
    intro n mem fresh prev start src reg kind
    exact newInputs_own inv.wf v mem fresh kind
  have memo : evalAll σ u st = evalAll σ v st := evalAll_supply v st _ newInputs_fresh
  have keeps : KeepsInputs st v u := fun n _ => by rw [memo]
  have fold := regions_reached laws wf formed cover ret keeps rfl rfl inputs
  obtain ⟨o, first, _, writes⟩ := fold.ver r new next
  have eqOld := Option.some.inj (first.symm.trans root)
  subst o
  have carry := Same.of_kept wf inv.wf.wellFormed inv.rooted.adds.nodes u
  have mem : (r, old) ∈ st.roots := mem_of_lookup _ root
  rw [carry.content _ (has_of_isVer (wf_rootVer wf _ mem)), memo] at writes
  obtain ⟨c, captured, picked⟩ := root_capture laws cover (call_rooted formed) ret.1 mem
  have eq := Option.some.inj ((picked d formal).symm.trans cap)
  subst c
  exact differing_path_of_change writes (captured.after.trans present) changed

/-- The original slot index and the declaration are recovered without
assuming that the holder is live or the returned slots are typed. -/
theorem RowStart.changed_range {base : RunBase} {es keys : List Place} {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (next : (callWritten σ st info).rootVer r = some new)
    (changed : contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old) :
    ReferentThere σ a.store ty (.range base es keys) ∧
    ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧ e.path.steps = [] ∧
      ∃ i z tail, es[i]? = some z ∧ (r, z.below tail) ∈ callPlaces σ st info v a.store ∧
        PathAt st info v a.store r ([i] ++ tail) := by
  obtain ⟨_, q, _, path, _⟩ := changed_capture_path laws S.wf.wellFormed formed cover ret formal cap root next
    changed (p := projectRange b.store es) rfl
  obtain ⟨p, listed, _, e, mem, write, param, cut, z, tail, hit, eq, physical⟩ :=
    S.written_path laws selected formed cover ret formal cap root type path
  obtain ⟨bare, i, cutEq, slot⟩ := hit
  subst cut p q
  refine ⟨?_, e, mem, write, param, bare, i, z, tail, slot, listed, path⟩
  have member : (r, old) ∈ st.roots := mem_of_lookup _ root
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, old) member
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨c, t, F⟩ := Iterations.formalParts_of laws agree
  have eqCap := Option.some.inj ((formal_frame cover (call_rooted formed) member formal F).1.symm.trans cap)
  have eqTy := Option.some.inj (F.verTy.symm.trans type)
  subst c t
  exact before.stored_whole laws cover formal F.entryTy F.capture ⟨e, mem, write, param, bare⟩

/-- A whole observation checks the type of every occupied slot. Its
optional type check does not, by itself, establish occupancy. -/
theorem returned_observed_slot {base : RunBase} {es keys : List Place} {el : σ.Ty}
    {z : Place} {w : Owned} (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (mode : d.mode.isSome = true) (whole : [] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false)
    (elem : σ.element ty = some el) (hz : z ∈ es) (found : ownedAt b.store z = some w) :
    typedHeld σ (.owned w) el = true := by
  obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp hz
  have typed := (returned_of (u := v) rfl rfl rfl ret).typed
  refine typed_after (memo := a.inputs d) ret.1 (mem_of_lookup _ root) formal cap rfl type typed whole
    (part := { path := [i], value := some w, typed := typedHeld σ (.owned w) el }) ?_
  rw [mode, captureContents, observe_elements _ _ _ _ _ elem]
  refine List.mem_map.mpr ⟨i, List.mem_range.mpr ?_, ?_⟩
  · rw [projectRange_count]
    exact (List.getElem?_eq_some_iff.mp slot).1
  · simp only [projectRange_get, slot, Option.bind_some, found, Option.all_some, List.nil_append]

/-- An indexed observation types just the slot selected by its frozen
index. The index is into the original capture, not the base array. -/
theorem returned_indexed_slot {base : RunBase} {es keys : List Place} {el : σ.Ty}
    {i : Nat} {z : Place} {w : Owned} (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (mode : d.mode.isSome = true)
    (seen : [.index (Int.ofNat i)] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false)
    (elem : σ.element ty = some el) (slot : es[i]? = some z) (found : ownedAt b.store z = some w) :
    typedHeld σ (.owned w) el = true := by
  have typed := (returned_of (u := v) rfl rfl rfl ret).typed
  refine typed_after (memo := a.inputs d) ret.1 (mem_of_lookup _ root) formal cap rfl type typed seen
    (part := { path := [i], value := some w, typed := typedHeld σ (.owned w) el }) ?_
  have inside := (List.getElem?_eq_some_iff.mp slot).1
  rw [mode, captureContents, PlacesAgree.observe_run b.store es elem [] [] inside]
  apply List.mem_cons_of_mem
  rw [observe_nil, projectRange_get, slot, Option.bind_some, found]
  exact List.mem_cons_self

/-- Unselected slots keep their input value. Other roots cannot write
an original slot of this range. Only intersecting writes through the
range itself need an independent proof of the returned element type. -/
theorem RowStart.returned_range {base : RunBase} {es keys : List Place} {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (next : (callWritten σ st info).rootVer r = some new)
    (changed : contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old)
    (edited : ∀ el, σ.element ty = some el → ∀ z ∈ es, ∀ p,
      (r, p) ∈ callPlaces σ st info v a.store → p.overlaps z = true →
      ∃ w, ownedAt b.store z = some w ∧ typedHeld σ (.owned w) el = true) :
    ReferentThere σ b.store ty (.range base es keys) := by
  obtain ⟨there, e, mem, _, param, bare, _⟩ :=
    S.changed_range laws selected formed cover ret before formal cap root type next changed
  obtain ⟨_, _, nodup, inside, el, elem, slots⟩ := there
  refine ⟨projectRange b.store es, rfl, nodup, inside, el, elem, ?_⟩
  intro z hz
  obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp hz
  have cut : CutPath e (.range base es keys) [i] z := ⟨bare, i, rfl, slot⟩
  by_cases hit : ∃ p, (r, p) ∈ callPlaces σ st info v a.store ∧ p.overlaps z = true
  · obtain ⟨p, listed, meet⟩ := hit
    exact edited el elem z hz p listed meet
  have same : ownedAt b.store z = ownedAt a.store z := by
    apply (returned_of (u := v) rfl rfl rfl ret).changed.value
    rintro p ⟨w, listed, t, ps, one, places, member⟩
    by_cases mine : t.root = r
    · apply Bool.eq_false_iff.mpr
      intro meet
      exact hit ⟨p, mem_callPlaces.mpr ⟨w, listed, t, by rw [one]; exact List.mem_cons_self,
        mine, by rw [places]; exact member⟩, meet⟩
    exact other_at_apart laws S.wf.wellFormed formed cover ret before S.separate
      (fun r d formal => S.saved r d (S.formal formal)) (S.rows laws selected cover (call_rooted formed)).2 S.apart
      formal cap (fun _ _ _ _ => mem) param cut ⟨w, listed, t, ps, one, places, mine, member⟩
  rw [same]
  exact slots z hz

/-- If no write through this root covers the slot, an overlapping
write is strictly below it. The returned parent then still holds
an aggregate or a keyed value, even if the slot's children changed. -/
theorem returned_edit_occupied {z : Place} (ret : CallReturned σ st info v a b params result)
    {p : Place} (listed : (r, p) ∈ callPlaces σ st info v a.store) (hit : p.overlaps z = true)
    (covered : ∀ q, (r, q) ∈ callPlaces σ st info v a.store → q.covers z = true →
      (ownedAt b.store z).isSome = true) :
    (ownedAt b.store z).isSome = true := by
  by_cases over : ∃ q, (r, q) ∈ callPlaces σ st info v a.store ∧ q.covers z = true
  · obtain ⟨q, mem, covers⟩ := over
    exact covered q mem covers
  have noneOver : ∀ q, (r, q) ∈ callPlaces σ st info v a.store → q.covers z = false :=
    fun q mem => Bool.eq_false_iff.mpr fun covers => over ⟨q, mem, covers⟩
  have below : z.covers p = true := by
    simpa only [Place.overlaps, noneOver p listed, Bool.false_or] using hit
  have strict : z ≠ p := by
    intro eq
    exact over ⟨p, listed, by rw [eq, covers_self]⟩
  rcases (returned_of (u := v) rfl rfl rfl ret).own r p listed z below strict noneOver with
    ⟨_, _, _, _, _, found, _⟩ | ⟨_, _, _, found, _⟩
  · exact Option.isSome_iff_exists.mpr ⟨_, found⟩
  · exact Option.isSome_iff_exists.mpr ⟨_, found⟩

theorem returned_observed_edit {base : RunBase} {es keys : List Place} {el : σ.Ty}
    {z : Place} (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (mode : d.mode.isSome = true) (whole : [] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false)
    (elem : σ.element ty = some el) (hz : z ∈ es)
    {p : Place} (listed : (r, p) ∈ callPlaces σ st info v a.store) (hit : p.overlaps z = true)
    (covered : ∀ q, (r, q) ∈ callPlaces σ st info v a.store → q.covers z = true →
      (ownedAt b.store z).isSome = true) :
    ∃ w, ownedAt b.store z = some w ∧ typedHeld σ (.owned w) el = true := by
  have occupied := returned_edit_occupied ret listed hit covered
  obtain ⟨w, found⟩ := Option.isSome_iff_exists.mp occupied
  exact ⟨w, found, returned_observed_slot ret formal cap root type mode whole elem hz found⟩

theorem returned_attribution {q : Place} (ret : CallReturned σ st info v a b params result)
    (listed : (r, q) ∈ callPlaces σ st info v a.store) : attributedWrite st a r q = true := by
  obtain ⟨w, mem, t, chosen, eq, found⟩ := mem_callPlaces.mp listed
  have returned := returned_of (u := v) rfl rfl rfl ret
  obtain ⟨target, ps, one, places⟩ := returned.one w mem
  rw [one, List.mem_singleton] at chosen
  subst t
  rw [places] at found
  have attr := returned.attributed w mem target ps one places q found
  rw [eq] at attr
  exact attr

/-- A write attributed to a projected parameter starts at or below
one of its original slots. If it covers a slot, disjointness forces
that same ordinal and the two places coincide. -/
theorem covering_slot_eq {base : RunBase} {es keys : List Place} {z q : Place}
    (laws : StateLaws σ) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (hz : z ∈ es) (listed : (r, q) ∈ callPlaces σ st info v a.store) (over : q.covers z = true) :
    q = z := by
  have attr := returned_attribution ret listed
  obtain ⟨_, _, _, _, _, _, y, physical, above⟩ := attributed_selection formal cap root type attr
  obtain ⟨x, hx, below⟩ := FollowsProof.physical_held physical
  have under := ov_covers_trans below above
  obtain ⟨c, captured, fixed⟩ := root_capture laws cover (call_rooted formed) ret.1 (mem_of_lookup _ root)
  have same := Option.some.inj ((fixed d formal).symm.trans cap)
  subst c
  obtain ⟨i, left⟩ := List.mem_iff_getElem?.mp (show x ∈ es from hx)
  obtain ⟨j, right⟩ := List.mem_iff_getElem?.mp hz
  have ordinal := placesApart_index (captured.apart base es keys rfl) left right
    (ov_covers_trans under over) (covers_self z)
  subst j
  have slot := Option.some.inj (left.symm.trans right)
  subst x
  exact Kernel.covers_antisymm over under

/-- Agreement with the end store is needed only at the selected
place. No equality of the two stores on an enclosing array is used. -/
theorem returned_slot_from_end {base : RunBase} {es keys : List Place} {last : Store}
    (laws : StateLaws σ) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (stored : ∀ z ∈ es, (r, z) ∈ callPlaces σ st info v a.store → (ownedAt last z).isSome = true) :
    ∀ z ∈ es, ∀ q, (r, q) ∈ callPlaces σ st info v a.store → q.covers z = true →
      (ownedAt b.store z).isSome = true := by
  intro z hz q listed over
  have same := covering_slot_eq laws formed cover ret formal cap root type hz listed over
  subst q
  have eq : b.store.get? z = last.get? z := atEnd (r, z) listed
  rw [ownedAt_eq, eq, ← ownedAt_eq]
  exact stored z hz listed

/-- Apply the whole observation to the changed version. Only writes
covering a slot need a separate occupancy argument. -/
theorem RowStart.returned_observed_range {last : Store} {base : RunBase} {es keys : List Place} {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (next : (callWritten σ st info).rootVer r = some new)
    (changed : contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old)
    (mode : d.mode.isSome = true) (whole : [] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false)
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (stored : ∀ z ∈ es, (r, z) ∈ callPlaces σ st info v a.store → (ownedAt last z).isSome = true) :
    ReferentThere σ b.store ty (.range base es keys) := by
  have covered := returned_slot_from_end laws formed cover ret formal cap root type atEnd stored
  refine S.returned_range laws selected formed cover ret before formal cap root type next changed ?_
  intro el elem z hz p listed hit
  exact returned_observed_edit ret formal cap root type mode whole elem hz listed hit (covered z hz)

/-- A terminal observation at a single frozen index selects the slot
at that index. Missing and out-of-bounds indices give only support. -/
private theorem indexed_terminal {base : RunBase} {es keys : List Place} {el : σ.Ty}
    {x : String} {part : ObservedPart} {y : Place} (idx : String → Option Int)
    (elem : σ.element ty = some el)
    (mem : part ∈ ({ path := [.index x] } : RowRegion).parts σ idx ty
      (some (projectRange a.store es)) true)
    (terminal : part.support = false) (physical : physicalObservation (.range base es keys) part = some y) :
    ∃ i : Nat, idx x = some (Int.ofNat i) ∧ es[i]? = some y := by
  change part ∈ observePath σ idx [((idx x).map ObservationStep.index).getD .missing]
    [] ty (some (projectRange a.store es)) true at mem
  cases value : idx x with
  | none =>
    rw [value] at mem
    change part ∈ observePath σ idx [.missing] [] ty (some (projectRange a.store es)) true at mem
    rw [observe_missing, List.mem_singleton] at mem
    subst part
    cases terminal
  | some n =>
    rw [value] at mem
    change part ∈ observePath σ idx [.index n] [] ty (some (projectRange a.store es)) true at mem
    by_cases bound : 0 ≤ n ∧ n.toNat < (projectRange a.store es).partCount
    · have eq : Int.ofNat n.toNat = n := Int.toNat_of_nonneg bound.1
      have inside : n.toNat < es.length := by rw [← projectRange_count a.store es]; exact bound.2
      rw [← eq, PlacesAgree.observe_run a.store es elem [] [] inside, observe_nil] at mem
      rcases List.mem_cons.mp mem with mark | cell
      · subst part
        cases terminal
      rw [List.mem_singleton] at cell
      subst part
      change (es[n.toNat]?.map fun p => (⟨p.root, p.path ++ []⟩ : Place)) = some y at physical
      obtain ⟨p, slot, same⟩ := Option.map_eq_some_iff.mp physical
      rw [List.append_nil] at same
      exact ⟨n.toNat, congrArg some eq.symm, slot.trans (congrArg some same)⟩
    · rw [observe_slot idx n [] [] ty el _ elem, ite_eq_right bound] at mem
      have absent : part = absentPart [] := List.mem_singleton.mp mem
      subst part
      cases terminal

/-- Recover each edited slot's observation from its own attributed
write. Different slots may use different position bindings. -/
theorem RowStart.returned_indexed_range {last : Store} {base : RunBase} {es keys : List Place} {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (next : (callWritten σ st info).rootVer r = some new)
    (changed : contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old)
    (indexed : ∀ row ∈ d.writes, ∃ x, row = { path := [.index x] })
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (stored : ∀ z ∈ es, (r, z) ∈ callPlaces σ st info v a.store → (ownedAt last z).isSome = true) :
    ReferentThere σ b.store ty (.range base es keys) := by
  have member : (r, old) ∈ st.roots := mem_of_lookup _ root
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, old) member
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨c, _, F⟩ := Iterations.formalParts_of laws agree
  have same := Option.some.inj ((formal_frame cover (call_rooted formed) member formal F).1.symm.trans cap)
  subst c
  have mode : d.mode.isSome = true := (capture_mode F.held).symm
  have held := F.held
  simp only [captureTyped, Bool.and_eq_true] at held
  have covered := returned_slot_from_end laws formed cover ret formal cap root type atEnd stored
  refine S.returned_range laws selected formed cover ret before formal cap root type next changed ?_
  intro el elem z hz p listed hit
  obtain ⟨w, found⟩ := Option.isSome_iff_exists.mp (returned_edit_occupied ret listed hit (covered z hz))
  obtain ⟨row, written, _, part, mem, terminal, y, physical, above⟩ :=
    attributed_selection formal cap root type (returned_attribution ret listed)
  obtain ⟨x, rfl⟩ := indexed row written
  let eval := frozenIndex st a.entry (a.inputs d) d
  obtain ⟨i, value, slot⟩ := indexed_terminal (a := a) (x := x) (fun x => eval (.name x))
    elem mem terminal physical
  obtain ⟨j, other⟩ := List.mem_iff_getElem?.mp hz
  have ordinal : i = j := by
    rcases Bool.or_eq_true_iff.mp hit with over | under
    · exact placesApart_index held.1.1.2 slot other (ov_covers_trans above over) (covers_self z)
    · exact placesApart_index held.1.1.2 slot other above under
  subst j
  have seen : [.index (Int.ofNat i)] ∈ d.regions σ eval false := by
    unfold FormalReads.regions
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨{ path := [.index x] }, List.mem_append_right _ written, ?_⟩))
    simp [RowRegion.region, value]
  exact ⟨w, found, returned_indexed_slot ret formal cap root type mode seen elem other found⟩

end Kernel.ReferentVersions
