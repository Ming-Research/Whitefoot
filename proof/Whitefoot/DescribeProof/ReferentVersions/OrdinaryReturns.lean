import Whitefoot.DescribeProof.ReferentVersions.ChangedRanges

/-! # Ordinary captures selected by a returning call (#2263) -/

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
theorem written_root_observed (laws : StateLaws σ)
    (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.ref z keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (listed : (r, z) ∈ callPlaces σ st info v a.store) :
    [] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false := by
  obtain ⟨row, written, _, part, mem, terminal, y, physical, above⟩ :=
    attributed_selection formal cap root type (returned_attribution ret listed)
  have atRoot : y = ⟨z.root, z.path ++ part.path⟩ := (Option.some.inj physical).symm
  rw [atRoot] at above
  have empty : part.path = [] :=
    List.prefix_nil.mp ((List.prefix_append_right_inj z.path).mp (covers_iff.mp above).2)
  let eval := frozenIndex st a.entry (a.inputs d) d
  have whole : row.reached.region eval = [] :=
    terminal_whole laws (fun x => eval (.name x)) _ [] ty _ part mem terminal empty
  rw [reached_whole whole] at whole
  unfold FormalReads.regions
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨row, ?_, whole⟩))
  exact List.mem_append_right _ written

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
  have hit : p.overlaps z = true := Bool.or_eq_true.mpr (.inr under)
  refine returned_observed_root laws formed cover ret formal cap root type whole
    (returned_edit_occupied ret listed hit ?_)
  intro q mem above
  have eq := Kernel.covers_antisymm above (returned_under_root ret formal cap root type mem)
  subst q
  exact (outside mem).elim

end Kernel.ReferentVersions
