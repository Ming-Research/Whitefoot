module

public import Whitefoot.DescribeProof.ReferentVersions.ChangedRanges

/-! # Ordinary captures selected by a returning call (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.Writes StateProof.Growing DescribeProof

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
  {r old : String} {d : FormalReads} {ty : σ.Ty} {z : Place} {keys : List Place}

/-- Every attributed call write through this root lies in the captured
object, even if a different holder now names it. -/
theorem returned_under_root {p : Place} (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.ref z keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (listed : (r, p) ∈ callPlaces σ st info v a.store) : z.covers p = true := by
  obtain ⟨_, _, _, _, _, _, _, physical, above⟩ :=
    attributed_selection formal cap root type (returned_attribution ret listed)
  obtain ⟨q, member, below⟩ := FollowsProof.physical_held physical
  have same : q = z := List.mem_singleton.mp member
  subst q
  exact ov_covers_trans below above

/-- A terminal observation covering the root cannot be a field,
measure or window selector. Keep the very row used for attribution. -/
theorem written_root_declared (laws : StateLaws σ)
    (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.ref z keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (listed : (r, z) ∈ callPlaces σ st info v a.store) :
    ({ path := [] } : RowRegion) ∈ d.writes := by
  obtain ⟨row, written, _, part, mem, terminal, y, physical, above⟩ :=
    attributed_selection formal cap root type (returned_attribution ret listed)
  have atRoot : y = ⟨z.root, z.path ++ part.path⟩ := (Option.some.inj physical).symm
  rw [atRoot] at above
  have prefixAtRoot : z.path ++ part.path <+: z.path ++ [] := by
    rw [List.append_nil]
    exact (covers_iff.mp above).2
  have empty : part.path = [] :=
    List.prefix_nil.mp ((List.prefix_append_right_inj z.path).mp prefixAtRoot)
  let eval := frozenIndex st a.entry (a.inputs d) d
  have whole : row.reached.region eval = [] :=
    terminal_whole laws (fun x => eval (.name x)) _ [] ty _ part mem terminal empty
  rw [reached_whole whole] at whole
  obtain ⟨path, sel, suffix⟩ := row
  cases sel with
  | whole =>
    simp [RowRegion.region] at whole
    obtain ⟨rfl, rfl⟩ := whole
    exact written
  | _ => simp [RowRegion.region] at whole

theorem written_root_observed (laws : StateLaws σ)
    (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.ref z keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (listed : (r, z) ∈ callPlaces σ st info v a.store) :
    [] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false := by
  have declared := written_root_declared laws ret formal cap root type listed
  unfold FormalReads.regions
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
    ⟨{ path := [] }, List.mem_append_right _ declared, rfl⟩))

/-- StoreTyped checks the type of a present value. The occupancy
argument comes separately from the selected write or its parent. -/
theorem returned_observed_root (laws : StateLaws σ) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.ref z keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (whole : [] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false)
    (occupied : (ownedAt b.store z).isSome = true) : ReferentThere σ b.store ty (.ref z keys) := by
  have member : (r, old) ∈ st.roots := mem_of_lookup _ root
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, old) member
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨c, _, F⟩ := Iterations.formalParts_of laws agree
  have same := Option.some.inj ((formal_frame cover (call_rooted formed) member formal F).1.symm.trans cap)
  subst c
  have mode : d.mode.isSome = false := (capture_mode F.held).symm
  obtain ⟨w, found⟩ := Option.isSome_iff_exists.mp occupied
  refine ⟨w, found, ?_⟩
  have typed := (returned_of (u := v) rfl rfl rfl ret).typed
  refine typed_after (memo := a.inputs d) ret.1 member formal cap rfl type typed whole
    (part := { path := [], value := some w, typed := typedHeld σ (.owned w) ty }) ?_
  rw [mode, captureContents, found, observe_nil]
  exact List.mem_cons_self

theorem returned_written_root {last : Store} (laws : StateLaws σ) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.ref z keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (listed : (r, z) ∈ callPlaces σ st info v a.store)
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (occupied : (ownedAt last z).isSome = true) : ReferentThere σ b.store ty (.ref z keys) := by
  have whole := written_root_observed laws ret formal cap root type listed
  refine returned_observed_root laws formed cover ret formal cap root type whole ?_
  have eq : b.store.get? z = last.get? z := atEnd (r, z) listed
  rw [ownedAt_eq, eq, ← ownedAt_eq]
  exact occupied

theorem returned_below_root {p : Place} (laws : StateLaws σ) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.ref z keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (listed : (r, p) ∈ callPlaces σ st info v a.store)
    (outside : (r, z) ∉ callPlaces σ st info v a.store)
    (whole : [] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false) :
    ReferentThere σ b.store ty (.ref z keys) := by
  have under := returned_under_root ret formal cap root type listed
  have hit : p.overlaps z = true := Bool.or_eq_true_iff.mpr (.inr under)
  refine returned_observed_root laws formed cover ret formal cap root type whole
    (returned_edit_occupied ret listed hit ?_)
  intro q mem above
  have eq := Kernel.covers_antisymm above (returned_under_root ret formal cap root type mem)
  subst q
  exact (outside mem).elim

/-- Even an empty selection needs a present input to rule out version
erasure. For an ordinary observation, transport presence from the old
version through the two stores. A range always has its projection. -/
theorem RowStart.unchanged_unselected {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
    {info : CallInfo σ} {r old new : String} {d : FormalReads} {ty : σ.Ty}
    {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {h : Held} {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (next : (callWritten σ st info).rootVer r = some new)
    (tracked : Tracked body.row alive r d)
    (seen : d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false ≠ [])
    (untouched : ∀ p, (r, p) ∉ callPlaces σ st info v a.store) :
    contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new = contentIn (evalAll σ v st) old := by
  have noPath : ∀ q, ¬ PathAt st info v a.store r q := by
    intro q path
    obtain ⟨p, listed, _⟩ := S.written_path laws selected formed cover ret formal cap root type path
    exact untouched p listed
  have member : (r, old) ∈ st.roots := mem_of_lookup _ root
  obtain ⟨place, placed, agree⟩ := cover.2.2.2.1 (r, old) member
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨c, t, F⟩ := Iterations.formalParts_of laws agree
  have same := Option.some.inj ((formal_frame cover (call_rooted formed) member formal F).1.symm.trans cap)
  subst c
  have present : (captureContents b.store h).isSome = true := by
    cases h with
    | owned =>
      have held := F.held
      cases held
    | range => rfl
    | ref z keys =>
      have returned := returned_of (u := v) rfl rfl rfl ret
      have apart : ∀ q, StateProof.CallWrites.WrittenAt st info v a.store q →
          ∃ other, other ≠ r ∧ StateProof.CallWrites.PhysicalApart st b other q := by
        intro q written
        rcases written_split r written with ⟨e, mem, x, path, _⟩ | other
        · exact (noPath x ⟨e, mem, path⟩).elim
        obtain ⟨name, ne, _, after⟩ := returned.others r q other
        exact ⟨name, ne, .of_place after⟩
      have kept := reads_kept laws cover (call_rooted formed) returned.changed returned.same
        returned.kept untouched member apart placed
      rw [formal] at kept
      have ordinary : ∀ base es ks, Held.ref z keys ≠ .range base es ks := by
        intro base es ks eq
        cases eq
      have after := ((kept _ _ F.capture F.entryTy).2 ordinary (observed_some seen)).1
      have prior := (F.plain ordinary (observed_some seen)).1
      obtain ⟨ver, _, _, first, _, _, value⟩ := before.current laws cover formal
      have eq := Option.some.inj (first.symm.trans root)
      subst ver
      exact after.trans (prior.symm.trans (value.present tracked))
  obtain ⟨_, actual⟩ := Option.isSome_iff_exists.mp present
  apply Classical.byContradiction
  intro changed
  obtain ⟨_, q, _, diff⟩ := changed_capture_path laws S.wf.wellFormed formed cover ret formal cap root next
    changed actual
  exact noPath q diff.1

theorem CutAt.whole_steps {steps : List RowStep} (cut : CutAt σ ty [] steps) : steps = [] := by
  cases cut
  rfl

/-- A whole observation suffices even when only a descendant is
writable. A strict descendant edit keeps the root occupied. Without
any selection the observed version could not have changed. -/
theorem RowStart.returned_observed_parameter {new : String}
    {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
    {last : Store} {h : Held} {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (next : (callWritten σ st info).rootVer r = some new)
    (changed : contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old)
    (tracked : Tracked body.row alive r d)
    (whole : [] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false)
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (stored : ∀ z ∈ heldPlaces h, (r, z) ∈ callPlaces σ st info v a.store → (ownedAt last z).isSome = true) :
    ReferentThere σ b.store ty h := by
  have member : (r, old) ∈ st.roots := mem_of_lookup _ root
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, old) member
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨c, t, F⟩ := Iterations.formalParts_of laws agree
  obtain ⟨captured, index⟩ := formal_frame cover (call_rooted formed) member formal F
  have same := Option.some.inj (captured.symm.trans cap)
  subst c
  cases h with
  | owned =>
    have held := F.held
    cases held
  | range base es keys =>
    exact S.returned_observed_range laws selected formed cover ret before formal cap root type next changed
      (capture_mode F.held).symm whole atEnd stored
  | ref z keys =>
    by_cases direct : (r, z) ∈ callPlaces σ st info v a.store
    · exact returned_written_root laws formed cover ret formal cap root type direct atEnd
        (stored z List.mem_cons_self direct)
    by_cases someWrite : ∃ p, (r, p) ∈ callPlaces σ st info v a.store
    · obtain ⟨p, listed⟩ := someWrite
      exact returned_below_root laws formed cover ret formal cap root type listed direct whole
    rw [index] at whole
    have seen : d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false ≠ [] := by
      intro empty
      rw [empty] at whole
      cases whole
    exact (changed (S.unchanged_unselected laws selected formed cover ret before formal cap root type next
      tracked seen (fun p listed => someWrite ⟨p, listed⟩))).elim

/-- The whole read gives the root type. A strict write cannot select
the root, so the changed version needs no end-store occupancy input. -/
theorem RowStart.returned_partial_parameter {new : String}
    {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
    {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (formal : st.formal? r = some d) (cap : a.capture d = some (.ref z keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (next : (callWritten σ st info).rootVer r = some new)
    (changed : contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old)
    (tracked : Tracked body.row alive r d)
    (read : ({ path := [] } : RowRegion) ∈ d.reads)
    (strict : ({ path := [] } : RowRegion) ∉ d.writes) :
    ReferentThere σ b.store ty (.ref z keys) := by
  refine S.returned_observed_parameter (last := b.store) laws selected formed cover ret before formal cap
    root type next changed tracked ?_ (fun _ _ => rfl) ?_
  · unfold FormalReads.regions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨{ path := [] }, List.mem_append_left _ read, rfl⟩))
  intro p mem listed
  have eq : p = z := List.mem_singleton.mp mem
  subst p
  exact (strict (written_root_declared laws ret formal cap root type listed)).elim

/-- A whole write supplies both the observation and the tracking row. -/
theorem RowStart.returned_whole_parameter {new : String}
    {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
    {last : Store} {h : Held} {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (next : (callWritten σ st info).rootVer r = some new)
    (changed : contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old)
    (declared : ({ path := [] } : RowRegion) ∈ d.writes)
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (stored : ∀ z ∈ heldPlaces h, (r, z) ∈ callPlaces σ st info v a.store → (ownedAt last z).isSome = true) :
    ReferentThere σ b.store ty h := by
  have whole : [] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false := by
    unfold FormalReads.regions
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨{ path := [] }, List.mem_append_right _ declared, rfl⟩))
  have reached := (S.rows laws selected cover (call_rooted formed)).2
  obtain ⟨e, mem, write, param, cut⟩ := reached r d old ty _ formal root type cap _ declared
  have elements : d.mode.isSome = true → e.path.steps = [] := by
    intro range
    rw [← captured_mode laws cover formal root (parameter_root (call_rooted formed) formal root) cap] at range
    cases h with
    | owned | ref => cases range
    | range => exact cut.resolve_right fun ⟨_, _, eq⟩ => by cases eq
  exact S.returned_observed_parameter laws selected formed cover ret before formal cap root type next
    changed (tracked_row mem write param elements) whole atEnd stored

end Kernel.ReferentVersions
