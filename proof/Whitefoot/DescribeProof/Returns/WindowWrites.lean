import Whitefoot.DescribeProof.Returns.TableBounds
import Whitefoot.DescribeProof.Returns.WindowObservations
import Whitefoot.DescribeProof.Returns.SuppliedRegions
import Whitefoot.StateProof.ExitView
import Whitefoot.WindowRecords

/-! # The write that lists each retained window's root -/

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Extend StateProof.CallWrites WindowRecords

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {op : WinOp}

private def lengthRow : RowRegion := { path := [], selection := .measure "len" }
private def wholeRow : RowRegion := { path := [] }

/-- Even an empty transfer has a length write on both operands. -/
private theorem window_write {name : String} {i : Nat} (mem : (name, i) ∈ windowRefs op) :
    (name, wholeRow) ∈ windowWrites op ∨ (name, lengthRow) ∈ windowWrites op := by
  have all : (windowRefs op).all (fun p => decide ((p.1, wholeRow) ∈ windowWrites op ∨
      (p.1, lengthRow) ∈ windowWrites op)) = true := by cases op <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp all _ mem)

private theorem terminal_part {row : RowRegion} {ty : σ.Ty} {idx : String → Option Int} {w : Option Owned}
    (kind : row = wholeRow ∨ row = lengthRow)
    (good : (row.parts σ idx ty w false).all (fun part => part.typed && part.backed) = true) :
    ∃ part ∈ row.parts σ idx ty w false, part.support = false := by
  rcases kind with rfl | rfl
  · simp [wholeRow, RowRegion.parts, RowRegion.region, observePath]
  · simp only [lengthRow, RowRegion.parts, RowRegion.region, List.map_nil, List.nil_append,
      List.append_nil, observePath] at good ⊢
    have last := List.all_eq_true.mp good _ (List.mem_append_right _ List.mem_cons_self)
    refine ⟨_, List.mem_append_right _ List.mem_cons_self, ?_⟩
    have backed : (w.bind fun z => σ.measurePath ty z "len").isSome = true :=
      (Bool.and_eq_true_iff.mp last).2
    change (w.bind fun z => σ.measurePath ty z "len").isNone = false
    obtain ⟨_, eq⟩ := Option.isSome_iff_exists.mp backed
    rw [eq]
    rfl

private theorem anchor_place {row : RowRegion} {ty : σ.Ty} {idx : String → Option Int}
    {w : Option Owned} {p : Place} {ks ps : List Place}
    (kind : row = wholeRow ∨ row = lengthRow)
    (resolved : row.places σ idx ty (.ref p ks) w = some ps) : ∃ z, z ∈ ps := by
  unfold RowRegion.places at resolved
  dsimp only at resolved
  obtain ⟨_, guardOk, mapped⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨part, mem, terminal⟩ := terminal_part kind (of_guard_some guardOk)
  obtain ⟨z, hz, _⟩ := (ExitProof.mapM_mem _ _ _ mapped).1 part
    (List.mem_filter.mpr ⟨mem, by simp [terminal]⟩)
  exact ⟨z, hz⟩

/-- The classification at the declaration is by parameter name,
independently of the caller's spelling for its actual reference. -/
def WindowParameters (info : CallInfo σ) (op : WinOp) : Prop :=
  σ.rowWrites info.callee = windowWrites op ∧
  ∀ name r, (name, r) ∈ info.refs → ∃ i, (name, i) ∈ windowRefs op

/-- Read the reference positions from the typed call context. The
index is in the full argument list, including intervening values. -/
theorem WindowParameters.of_context (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params)
    (writes : σ.rowWrites info.callee = windowWrites op)
    (positions : info.ctx.params.zipIdx.filterMap (fun p =>
      if (σ.referent p.1.2).isSome then some (p.1.1, p.2) else none) = windowRefs op) :
    WindowParameters info op := by
  refine ⟨writes, ?_⟩
  intro name r mem
  have ref := CallReads.lookup_of_mem (CallReads.nodup_right (CallReads.formed_of formed).keys) mem
  obtain ⟨e, he, eq, ty, refers, _⟩ := reference_entry formed args ref
  have param : (name, e.ty) ∈ info.ctx.params := by
    rw [← args.1]
    exact List.mem_map.mpr ⟨e, he, Prod.ext eq rfl⟩
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp param
  rw [← positions]
  exact ⟨i, List.mem_filterMap.mpr ⟨((name, e.ty), i), List.mk_mem_zipIdx_iff_getElem?.mpr atIndex,
    by simp [refers]⟩⟩

private theorem WindowParameters.anchor (rows : WindowParameters info op)
    {name r : String} (mem : (name, r) ∈ info.refs) :
    ∃ row, (name, row) ∈ σ.rowWrites info.callee ∧ (row = wholeRow ∨ row = lengthRow) := by
  obtain ⟨_, ref⟩ := rows.2 name r mem
  rw [rows.1]
  rcases window_write ref with h | h
  · exact ⟨_, h, .inl rfl⟩
  · exact ⟨_, h, .inr rfl⟩

/-- For these rows even a reference whose slot group is empty has a
resolved write. No premise about saved temporaries is needed. -/
theorem retained_bounds (laws : StateLaws σ) (rows : WindowParameters info op)
    (well : st.WellFormed = true) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params)
    (initial : ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → σ.referent e.ty = some ty →
      SelectedSource σ st v a.store r e.held ty ∧ TargetKept σ st v r)
    (one : ∀ x ∈ callWrites σ info st.canon, ∃ t qs, chosenTargets st v x = [t] ∧
      rowPlaces σ st v a.store x.1 t x.2 = some qs)
    {id : String} {k : Nat} {t : TableTarget} (member : (k, t) ∈ (tableCall st info id).windows)
    (selected : t.target.selected v (evalAll σ v st) = true) :
    t.src.within σ (v.place t.src.root) (t.src.projection.bind (contentIn (evalAll σ v st)))
      (contentIn (evalAll σ v st) t.src.ref) (st.tyOf t.src.ref) (st.tyOf t.before)
      (contentValue (evalAll σ v st) t.before) = true := by
  refine table_bounds laws well formed args initial one ?_ id k t member selected
  intro e _ r _ lookup _ _ _ _ _ _ _ unwritten
  obtain ⟨row, mem, _⟩ := rows.anchor (mem_of_lookup _ lookup)
  obtain ⟨s, region, ref, actual, _⟩ := written_places well formed args one mem
  have same : s = r := Option.some.inj (ref.symm.trans lookup)
  subst s
  exact (unwritten ⟨region, List.mem_filterMap.mpr ⟨_, mem, actual⟩⟩).elim

theorem retained_root (laws : StateLaws σ) (cov : CoversUnder σ st a v)
    (rooted : st.formalsRooted = true) (rows : WindowParameters info op)
    (well : st.WellFormed = true) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params)
    (one : ∀ x ∈ callWrites σ info st.canon, ∃ t qs, chosenTargets st v x = [t] ∧
      rowPlaces σ st v a.store x.1 t x.2 = some qs)
    {id : String} {k : Nat} {t : TableTarget} (member : (k, t) ∈ (tableCall st info id).windows)
    {p : Place} {q : Path} (place : t.place v (evalAll σ v st) = some (p, q)) :
    WindowRoot st a (callPlaces σ st info v a.store) t.src.root := by
  obtain ⟨name, r, _, mem, target, _, eq⟩ := tableTarget_spec (windows_targets member)
  obtain ⟨row, inRow, kind⟩ := rows.anchor mem
  obtain ⟨s, region, lookup, actual, e, he, ename, _, u, ps, _, only, resolved, listed⟩ :=
    written_places well formed args one inRow
  have ref := CallReads.lookup_of_mem (CallReads.nodup_right (CallReads.formed_of formed).keys) mem
  have sameRef : s = r := Option.some.inj (lookup.symm.trans ref)
  subst s
  have shape : SuppliedRegion (σ.rowOp info.callee) row := by
    rcases kind with rfl | rfl
    · exact .whole
    · exact .measure "len"
  have same := shape.actual actual
  subst region
  obtain ⟨e', he', name', _, _, typed, read⟩ := reference_entry formed args ref
  have equal := eq_of_name (·.name) (List.nodup_cons.1 args.2.1).2 he he' (ename.trans name'.symm)
  subst e'
  have canon := Growing.canon_of_has well (has_of_tyOf typed)
  have src : t.src.ref = st.canon r := by
    rw [eq]
    exact canon
  unfold TableTarget.place at place
  split at place
  · next selected =>
    rw [src, read] at place
    have hit : t.target ∈ chosenTargets st v (st.canon r, row) := List.mem_filter.mpr ⟨target, selected⟩
    rw [only, List.mem_singleton] at hit
    subst u
    have single : ∃ z ks, e.held = .ref z ks := by
      cases held : e.held <;> rw [held] at place
      · contradiction
      · exact ⟨_, _, rfl⟩
      · contradiction
    obtain ⟨_, _, held⟩ := single
    rw [held] at resolved
    obtain ⟨z, hz⟩ := anchor_place kind resolved
    have root : t.src.root = t.target.root := congrArg (fun t : TableTarget => t.src.root) eq
    apply window_root laws cov rooted member (p := z)
    rw [root]
    exact listed z hz
  · contradiction

/-- Only the subvalue at the argument path needs to agree when the
caller observes less than the enclosing formal. -/
def PartialSelection (st : State σ) (v : SValuation) (a : ArrivalAt σ) (t : TableTarget) : Prop :=
  ∀ d, st.formal? t.src.root = some d →
    (d.mode.isSome = false → [] ∉ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false) →
    ∀ p ks q old value, contentIn (evalAll σ v st) t.src.ref = some (.ref p ks) →
      t.src.versionPath (v.place t.src.root) (t.src.projection.bind (contentIn (evalAll σ v st))) p =
        some q →
      contentValue (evalAll σ v st) t.before = some old →
      old.at? q = some value → ownedAt a.store p = some value

/-- A write on this argument supplies the version lookup even when the
actual window is a subvalue of an element in a range capture. -/
theorem retained_selection (laws : StateLaws σ) (cov : CoversUnder σ st a v)
    (rooted : st.formalsRooted = true) (rows : WindowParameters info op)
    (well : st.WellFormed = true) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params)
    (one : ∀ x ∈ callWrites σ info st.canon, ∃ t qs, chosenTargets st v x = [t] ∧
      rowPlaces σ st v a.store x.1 t x.2 = some qs)
    {id : String} {t : TableTarget} (member : t ∈ (tableCall st info id).targets)
    (selected : t.target.selected v (evalAll σ v st) = true)
    (partialRead : PartialSelection st v a t) : WholeSelection σ st v a.store t := by
  obtain ⟨name, r, ver, mem, target, version, eq⟩ := tableTarget_spec member
  obtain ⟨row, inRow, _⟩ := rows.anchor mem
  obtain ⟨s, region, lookup, actual, _⟩ := written_places well formed args one inRow
  have ref := CallReads.lookup_of_mem (CallReads.nodup_right (CallReads.formed_of formed).keys) mem
  have same : s = r := Option.some.inj (lookup.symm.trans ref)
  subst s
  have listed : (st.canon r, region) ∈ callWrites σ info st.canon :=
    List.mem_filterMap.mpr ⟨_, inRow, actual⟩
  obtain ⟨u, ps, only, places⟩ := one _ listed
  have hit : t.target ∈ chosenTargets st v (st.canon r, region) :=
    List.mem_filter.mpr ⟨target, selected⟩
  rw [only, List.mem_singleton] at hit
  subst u
  obtain ⟨h, _, old, _, value, held, _, before, _, picked, _⟩ := rowPlaces_spec places
  rw [version, Option.bind_some] at before
  unfold PartialSelection at partialRead
  unfold WholeSelection
  rw [eq] at partialRead ⊢
  intro p ks read
  have sameHeld : h = .ref p ks := Option.some.inj (held.symm.trans read)
  subst h
  simp only [RangeSource.selected] at picked
  obtain ⟨q, path, part⟩ := Option.bind_eq_some_iff.mp picked
  refine ⟨q, old, path, before, ?_⟩
  have root : (t.target.root, ver) ∈ st.roots := mem_of_lookup _ version
  obtain ⟨base, atBase, agreement⟩ := cov.2.2.2.1 _ root
  have placed : v.place t.target.root = some base := by rw [cov.2.1]; exact atBase
  have project : ∀ c, Captured st v a a t.target.root c →
      contentValue (evalAll σ v st) ver = captureContents a.store c →
      old.at? q = ownedAt a.store p := by
    intro c capture sameValue
    have atPlace := content_placeOf a.store (capture.path (st.canon r) p q path)
    rw [← sameValue, before, Option.bind_some] at atPlace
    exact atPlace
  unfold RootAgreement at agreement
  cases formal : st.formal? t.target.root with
  | none =>
    rw [formal] at agreement
    apply project _ (captured_ordinary formal placed atBase)
    change contentValue (evalAll σ v st) ver = ownedAt a.store base
    unfold contentValue ownedAt
    rw [agreement.1]
  | some d =>
    rw [formal] at agreement
    obtain ⟨c, ty, parts⟩ := Iterations.formalParts_of laws agreement
    by_cases whole : d.mode.isSome = false ∧
        [] ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false
    · exact project c (captured_formal formal placed parts (formal_frame cov rooted root formal parts).1)
        (whole_observed parts whole.1 whole.2)
    · exact part.trans (partialRead d formal (fun plain all => whole ⟨plain, all⟩)
        p ks q old value read path before part).symm

end Kernel.DescribeProof.Returns
