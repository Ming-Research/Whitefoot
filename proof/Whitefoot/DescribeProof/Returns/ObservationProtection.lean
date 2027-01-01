module

public import Whitefoot.DescribeProof.Returns.ObservationRoute
public import Whitefoot.DescribeProof.Returns.ObservationPassage

/-!
# Protecting a window's auxiliary subtree during ordinary acts

Both parameters use the types of the same entry stack. Only the
ancestors within the writing parameter's saved target are compared.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof DescribeProof DescribeProof.FormalsApart

structure EntryTypes {T : Type} [DecidableEq T] (tc : TypeCells T) (s : Store)
    (body : Body T) (act : ActId) : Prop where
  law : LawfulCells tc
  types : ∃ rt, entriesTyped tc s rt body act = true
  fit : entryTargetsFit tc s body act [] = true
  mutableRoot : ∀ q ∈ writeEntryPlaces s body act, ∀ x, q.root ≠ .constant x
  ordinary : ∀ q ∈ writeEntryPlaces s body act, q.root.isFrozen = false

/-- Shapes accessible from a saved capture through the protected parent. -/
def ParentsAt (known : List (String × FormalReads)) (s now : Store) (act : ActId) (c : Place) : Prop :=
  ∀ r d, known.lookup r = some d → ∀ p ks, s.root? (.binding act (entryName d.parameter)) = some (.ref p ks) →
    ∀ q : Place, p.covers q = true → q.covers c = true →
      (ownedAt now q).map Owned.shape = (ownedAt s q).map Owned.shape

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {s now : Store} {body : Body T}
  {act : ActId} {base c dest : Place} {j : Nat}

theorem SupportSite.formal_off (site : SupportSite tc s act body base c j)
    (types : EntryTypes tc s body act) (apart : ParameterWritesApart s body act)
    {e : RowEntry} (mem : e ∈ body.row) (writes : e.cat = .writes) (under : UnderEntry s act e dest)
    {t : T} (param : (e.path.param, t, BindMode.ref) ∈ body.params)
    {cap : Held} (held : s.root? (.binding act (entryName e.path.param)) = some cap)
    (active : ∀ p ks, cap = .ref p ks → ActiveSteps now p e.path.steps ∧
      ∃ suffix, RegionReads.PathTyped tc t ((e.path.place (Ty := T)).steps ++ suffix))
    (same : ∀ p ks, cap = .ref p ks → ∀ q : Place, p.covers q = true → q.covers c = true →
      (ownedAt now q).map Owned.shape = (ownedAt s q).map Owned.shape) :
    dest.overlaps (c.below [j]) = false := by
  obtain ⟨rt, typed⟩ := types.types
  obtain ⟨ks, root⟩ := site.saved
  obtain ⟨w, hw, name, cat⟩ := site.written
  obtain ⟨bt, fit⟩ := written_binding typed types.fit site.param hw name cat
  have outside : base.root.isFrozen = false :=
    types.ordinary (base.below w.path.below) (WriteSource.entry_place hw cat (by
      rw [name, root, heldRowPlaces_ref]
      exact List.mem_singleton_self _))
  have here : typedAt tc s rt site.t base = true := by simpa only [bindingTyped, root] using bt
  have address : RowEdit.addressTy tc s rt base = some site.t :=
    CallFill.address_of_typed site.fixed (RowEdit.typedAt_some site.fixed outside here) here
  have below := fits_below_address types.law (by simpa only [rootSel, root, selFitsExcept] using fit) address
  obtain ⟨b, u, window, elem⟩ := site.address rt address below
  obtain ⟨read, hr, i, measured, other, ho, ne, y, foreign, hit⟩ := site.selected
  obtain ⟨q, selected, over⟩ := under
  have off := parent_spared apart hr measured ho ne foreign hit mem writes
    (p := q) ⟨q, selected, ov_covers_refl q⟩
  apply ov_apart_of_covers _ over (ov_covers_refl _)
  by_cases eq : q.root = c.root
  case neg => exact ov_overlaps_of_root eq
  have fixed : ∀ x, q.root ≠ .constant x := by
    rw [eq, (ov_covers_iff.mp site.below).1]
    exact site.fixed
  obtain ⟨binding, fits⟩ := written_binding typed types.fit param mem rfl writes
  have nf : q.root.isFrozen = false := types.ordinary q (WriteSource.entry_place mem writes selected)
  rw [held] at selected
  cases cap with
  | owned => rw [heldRowPlaces_owned] at selected; cases selected
  | range run es keys =>
    rw [heldRowPlaces_range] at selected
    split at selected
    · simp only [bindingTyped, held] at binding
      cases ht : tc.elem t with
      | none => rw [ht] at binding; cases binding
      | some a =>
        rw [ht] at binding
        have here := List.all_eq_true.mp binding q selected
        have addr := CallFill.address_of_typed fixed (RowEdit.typedAt_some fixed nf here) here
        exact typed_spares_support window elem site.slot off addr
    · cases selected
  | ref p keys =>
    rw [heldRowPlaces_ref, List.mem_singleton] at selected
    subst q
    obtain ⟨steps, suffix, route⟩ := active p keys rfl
    have here : typedAt tc s rt t p = true := by simpa only [bindingTyped, held] using binding
    have fixed : ∀ x, p.root ≠ .constant x := fixed
    have addr : RowEdit.addressTy tc s rt p = some t :=
      CallFill.address_of_typed fixed (RowEdit.typedAt_some fixed nf here) here
    have valid := fits_below_address types.law (by simpa only [rootSel, held, selFitsExcept] using fits) addr
    exact steps.spares route addr valid window elem site.slot (same p keys rfl) off

open StateProof.Writes StateProof.Growing

section
variable {σ : StateSetting} {st next : State σ} {a b : ArrivalAt σ} {out v : SValuation}
  {wk : WriteKind} {root r ver : String} {value : Option Held} {d : FormalReads} {ks : List Place}
  {known : List (String × FormalReads)}

omit [DecidableEq T] in
theorem Edit.off_capture (edit : Edit st next a b out wk root dest value)
    (laws : StateLaws σ) (S : RowStart known body act st a) (rooted : st.formalsRooted = true)
    (cover : CoversUnder σ st a v) (formal : st.formal? r = some d) (version : st.rootVer r = some ver)
    (cap : a.capture d = some (.ref base ks)) (destRoot : st.formal? root = none) :
    dest.overlaps base = false := by
  obtain ⟨old, t, p, path, W⟩ := edit.wrote
  have lands := W.lands
  unfold Lands at lands
  rw [show st.projectionOf root = none by simp [State.projectionOf, destRoot]] at lands
  have under : p.covers dest = true := by
    dsimp only at lands
    rw [lands]
    exact covers_append p path
  have off := S.separate.beside laws S.wf.wellFormed cover rooted root old (mem_of_lookup _ W.rootVer)
    destRoot p W.place (r, ver) (mem_of_lookup _ version) d formal _ cap base List.mem_cons_self
  exact ov_apart_of_covers off under (ov_covers_refl base)

omit [DecidableEq T] in
theorem Edit.parents (edit : Edit st next a b out wk root dest value)
    (laws : StateLaws σ) (S : RowStart known body act st a) (rooted : st.formalsRooted = true)
    (cover : CoversUnder σ st a v) (formal : st.formal? r = some d) (version : st.rootVer r = some ver)
    (cap : a.capture d = some (.ref base ks)) (below : base.covers c = true)
    (safe : ParentSafe a.entry act body c) (rows : CutRows st a a.entry body act)
    (parents : ParentsAt known a.entry a.store act c) : ParentsAt known a.entry b.store act c := by
  have clear : dest.covers c = false := by
    cases destRoot : st.formal? root with
    | none =>
      have off := edit.off_capture laws S rooted cover formal version cap destRoot
      exact (Bool.or_eq_false_iff.mp (ov_apart_of_covers off (ov_covers_refl dest) below)).1
    | some target =>
      obtain ⟨old, _, _, _, W⟩ := edit.wrote
      obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (root, old) (mem_of_lookup _ W.rootVer)
      dsimp only at agree
      unfold RootAgreement at agree
      rw [destRoot] at agree
      obtain ⟨_, _, parts⟩ := Iterations.formalParts_of laws agree
      have held := captured laws cover destRoot W.rootVer (parameter_root rooted destRoot W.rootVer) parts.capture
      obtain ⟨e, mem, cat, _, under⟩ :=
        rows.attributed destRoot held W.rootVer parts.verTy edit.attributed
      exact safe e mem cat dest under
  intro x desc lookup p keys saved q over ancestor
  refine (store_shape_off edit.put ?_).trans (parents x desc lookup p keys saved q over ancestor)
  exact Bool.eq_false_iff.mpr fun hit => Bool.eq_false_iff.mp clear (ov_covers_trans hit ancestor)

end

theorem Edit.support_off {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn} {body : Body R.BodyTy}
    {point : SPt} {st next : State (R.setting src)} {pre post : List (Act (R.setting src))}
    {a b : ArrivalAt (R.setting src)} {out v : SValuation} {wk : WriteKind} {root : String} {value : Option Held}
    (edit : Edit (st.applyAll pre) next a b out wk root dest value)
    (row : FnRow R w src g body) (h : DescribePremises w permits src env start received)
    (hg : g ∈ (R.source src).fns)
    (listed : (point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (name : point.fn = g.name) (S : RowStart (knownOf R src g) body act (st.applyAll pre) a)
    (site : SupportSite (R.cells src) a.entry act body base c j)
    (types : EntryTypes (R.cells src) a.entry body act)
    (parents : ParentsAt (knownOf R src g) a.entry a.store act c)
    (rooted : (st.applyAll pre).formalsRooted = true) (cover : CoversUnder (R.setting src) (st.applyAll pre) a v)
    {r ver : String} {d : FormalReads} {ks : List Place}
    (formal : (st.applyAll pre).formal? r = some d) (version : (st.applyAll pre).rootVer r = some ver)
    (cap : a.capture d = some (.ref base ks)) : dest.overlaps (c.below [j]) = false := by
  obtain ⟨old, t, p, path, W⟩ := edit.wrote
  cases destRoot : (st.applyAll pre).formal? root with
  | none =>
    have off := edit.off_capture h.laws S rooted cover formal version cap destRoot
    exact ov_apart_of_covers off (ov_covers_refl dest) (ov_covers_trans site.below (ov_covers_below c _))
  | some target =>
    obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (root, old) (mem_of_lookup _ W.rootVer)
    dsimp only at agree
    unfold RootAgreement at agree
    rw [destRoot] at agree
    obtain ⟨held, _, parts⟩ := Iterations.formalParts_of h.laws agree
    have capture := captured h.laws cover destRoot W.rootVer (parameter_root rooted destRoot W.rootVer) parts.capture
    have saved := (S.saved root target (S.formal destRoot)).trans capture
    obtain ⟨e, mem, writes, param, under, ty, decl, active⟩ :=
      row.edit_route h hg listed name destRoot W.rootVer parts.verTy capture parts.held saved edit.attributed
    refine site.formal_off types S.apart mem writes under (t := ty) (by rw [param]; exact decl)
      (cap := held) (by rw [param]; exact saved) active ?_
    intro q keys eq
    exact parents root target (S.formal destRoot) q keys (saved.trans (congrArg some eq))

theorem ParentsAt.change {known : List (String × FormalReads)} {later : Store} {W : Place → Prop}
    (parents : ParentsAt known s now act c) (change : StateProof.CallWrites.Changed W now later)
    (off : ∀ y, W y → y.covers c = false) : ParentsAt known s later act c := by
  intro r d lookup p keys saved q over ancestor
  refine (change.shape ?_).trans (parents r d lookup p keys saved q over ancestor)
  intro y write
  exact Bool.eq_false_iff.mpr fun hit => Bool.eq_false_iff.mp (off y write) (ov_covers_trans hit ancestor)

theorem traced_entry_types {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn} {body : Body R.BodyTy}
    {m : Machine SourcePt} {prior ms : List (Machine SourcePt)} {s : StrandId}
    {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (trace : R.Traced src s act ms p a inputs) (within : ms <:+ m :: prior)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) (row : FnRow R w src g body) :
    EntryTypes (R.cells src) a.entry body act := by
  letI := R.bodyTypes src
  have know := runsKnown covered acceptedCodeFormed h.static
  obtain ⟨⟨m0, _, f, _, began⟩, _⟩ := traced_places know h.accepts so.execution trace within
  obtain ⟨point, own, reach, i, j, b, fn, view, n, o, K, _⟩ := began_row h covered free so began hg name
  obtain ⟨_, _, same⟩ := frame_rows h free reach began.ready K
  have node : w.nodeOf.node (entryOf g) = some (i, j) := by rw [← point]; exact K.node
  have eq := row.unique (other := b) ⟨i, j, fn, view, n, o, node, K.code, K.view, same⟩
  subst b
  obtain ⟨live, st, found, _, pend, mode, rest, frames⟩ := began.ready
  have running : RunningFrame (R.started src start received) env m0 s st f :=
    ⟨reach, live, found, pend, mode, rest, frames⟩
  have runs := h.runsAt free reach
  have running := (Realized.run_running (R := w.realized src env start received)).mpr running
  obtain ⟨i', j', b, _, _, loc, code, state, _⟩ :=
    stateAt_running (R := (w.realized src env start received).run) runs.source.1 running
      (fun _ => .inr ⟨trivial, rfl⟩)
  have atNode : w.nodeOf f.point = some (i', j') := loc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (K.node.symm.trans atNode))
  have atBody : (R.bodies src)[i]? = some b := code
  obtain rfl := Option.some.inj (K.code.symm.trans atBody)
  have top := (SharesKept.agrees_top runs.owned.2.agree running frames loc code state).1
  rw [own] at top
  simp only [frameAgrees, refsTyped, fitsIn, Bool.and_eq_true] at top
  rw [began.entry]
  refine ⟨CountRows.cells_lawful runs.source, ⟨_, top.1.2.1.2.1⟩, top.1.1.1.2, ?_, ?_⟩
  all_goals
    have below := runs.source.stack live found
    rw [frames] at below
    rw [← own]
  · exact writesNotConstant rest [] f _ (OpenStates.running_agrees runs.run running frames).2 below i j _ loc code
  · exact writesNotFrozen rest [] f _ (OpenStates.running_agrees runs.run running frames).2 below i j _ loc code

end Kernel.ReferentVersions
