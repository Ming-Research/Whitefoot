import Whitefoot.DescribeProof.Returns.ObservationRoute
import Whitefoot.DescribeProof.Returns.ObservationPassage

/-!
# Protecting a window's auxiliary subtree during ordinary acts

Both parameters use the types of the same entry stack. Only the
ancestors within the writing parameter's saved target are compared.
-/

namespace Kernel.ReferentVersions

open StateProof DescribeProof DescribeProof.FormalsApart

structure EntryTypes {T : Type} [DecidableEq T] (tc : TypeCells T) (s : Store)
    (body : Body T) (act : ActId) : Prop where
  law : LawfulCells tc
  types : ∃ rt, entriesTyped tc s rt body act = true
  fit : entryTargetsFit tc s body act [] = true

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
  have address : RowEdit.addressTy tc s rt base = some site.t :=
    CallFill.address_of_typed site.fixed (by simpa only [bindingTyped, root] using bt)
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
        have addr := CallFill.address_of_typed fixed (List.all_eq_true.mp binding q selected)
        exact typed_spares_support window elem site.slot off addr
    · cases selected
  | ref p keys =>
    rw [heldRowPlaces_ref, List.mem_singleton] at selected
    subst q
    obtain ⟨steps, suffix, route⟩ := active p keys rfl
    have addr : RowEdit.addressTy tc s rt p = some t :=
      CallFill.address_of_typed fixed (by simpa only [bindingTyped, held] using binding)
    have valid := fits_below_address types.law (by simpa only [rootSel, held, selFitsExcept] using fits) addr
    exact steps.spares route addr valid window elem site.slot (same p keys rfl) off

open StateProof.Writes StateProof.Growing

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
    have lands := W.lands
    unfold Lands at lands
    rw [show (st.applyAll pre).projectionOf root = none by simp [State.projectionOf, destRoot]] at lands
    have under : p.covers dest = true := by
      dsimp only at lands
      rw [lands]
      exact covers_append p path
    have off := S.separate.beside h.laws S.wf.wellFormed cover rooted root old (mem_of_lookup _ W.rootVer)
      destRoot p W.place (r, ver) (mem_of_lookup _ version) d formal _ cap base List.mem_cons_self
    exact ov_apart_of_covers off under (ov_covers_trans site.below (ov_covers_below c _))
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

end Kernel.ReferentVersions
