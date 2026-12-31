module

public import Whitefoot.DescribeProof.RootTypes.Slots

/-!
# An assignment writes a value of its place's type (part L8, #2025)

The source types an assigned value as its target [TYPE-5]
(`passedEquations`), the acts of the value's expression leave a value of that
type (`walk_typed`), and the acts of the target find a place whose path reaches
it (`target_written`). So the act that writes is one of the type of its place
(`assigned_typed`), as what takes a write asks (`Act.WritesTyped`). The source gives
the value a type, since it gives one to each place the acts find (`assigned_given`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open _root_.Kernel.DescribeProof.Formed (expr_rootless)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pos : SPos} {phase : Nat} {st : State σ}
  {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}

/-- The last write depends only on the type of the value at the start
of the target walk. A call starts this walk in its continuation. -/
theorem assigned_value (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) (w : WF st)
    (rooted : Rooted (scopeReads prm sp src f pos) (nameTy sp f pos noMove rootTy) st)
    {p : Tree} (is : p.prod = "place") (place : (pos, placeExpr p) ∈ typedExprs f)
    {v tag : String} {fuel : Nat} {ws pre before : List (Act σ)} {act : Act σ}
    (writes : targetActs (scopeReads prm sp src f pos) fuel tag v p = some ws)
    (formed : st.actsFormed ws = true) (last : before ++ [act] = pre ++ ws)
    (value : ∀ ty, sp.exprTy f pos (placeExpr p) = some ty → valueTy st v = some ty) :
    ∃ more, before = pre ++ more ∧ act.WritesTyped (st.applyAll more) := by
  have walks : WalkReads prm sp src f pos noMove (scopeReads prm sp src f pos) := scope_walks
  unfold targetActs at writes
  obtain ⟨⟨as, q⟩, found, h⟩ := Option.bind_eq_some_iff.1 writes
  dsimp only at h
  obtain ⟨act', gives, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  rw [← List.append_assoc] at last
  obtain ⟨rfl, same⟩ := List.append_inj' last rfl
  cases same
  refine ⟨as, rfl, target_written laws found gives w formed rooted
    (written_place reads laws hf map walks.types (written_none rfl) rfl is place) ?_⟩
  exact fun ty h => (keeps_acts laws w (formed_append formed).1).value (value ty h)

theorem assigned_typed (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) (here : pos ∈ fnPositions f) (w : WF st)
    (typed : Typed (Want prm sp src f pos phase) st) {p e : Tree} (is : p.prod = "place")
    (place : (pos, placeExpr p) ∈ typedExprs f) (expr : (pos, e) ∈ typedExprs f)
    (passes : ∀ ty, sp.exprTy f pos (placeExpr p) = some ty → sp.exprTy f pos e = some ty) {fuel : Nat}
    {tag tag' v : String} {acts ws : List (Act σ)}
    (value : exprActs prm sp src (scopeReads prm sp src f pos) σ.truth fuel tag e = some (acts, v))
    (writes : targetActs (scopeReads prm sp src f pos) fuel tag' v p = some ws)
    (formed : st.actsFormed (acts ++ ws) = true) {before : List (Act σ)} {act : Act σ}
    (last : before ++ [act] = acts ++ ws) : act.WritesTyped (st.applyAll before) := by
  have rooted := scope_rooted reads hf map here w typed
  have walks : WalkReads prm sp src f pos noMove (scopeReads prm sp src f pos) := scope_walks
  obtain ⟨f1, f2⟩ := formed_append formed
  obtain ⟨t, given, own⟩ :=
    walk_typed (m := noMove) reads laws hf map walks.types (by rw [written_none rfl]; exact expr) value w f1 rooted
  obtain ⟨more, eq, fits⟩ := assigned_value reads laws hf map (applyAll_wf laws w f1)
    (rooted.along laws w f1 (expr_rootless value)) is place writes f2 last (by
      intro ty h
      have same : t = ty := Option.some.inj (given.symm.trans (passes ty h))
      subst t
      exact own)
  rw [eq, applyAll_append]
  exact fits

/-- Where the acts of a target find its place, the source gives the value a type. -/
theorem assigned_given (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) {p e : Tree} (is : p.prod = "place")
    (place : (pos, placeExpr p) ∈ typedExprs f)
    (passes : ∀ ty, sp.exprTy f pos (placeExpr p) = some ty → sp.exprTy f pos e = some ty) {fuel : Nat}
    {tag v : String} {ws : List (Act σ)} (writes : targetActs (scopeReads prm sp src f pos) fuel tag v p = some ws) :
    (sp.exprTy f pos e).isSome = true := by
  unfold targetActs at writes
  obtain ⟨⟨as, q⟩, found, _⟩ := Option.bind_eq_some_iff.1 writes
  have fit : Each Fit p := ((typed_fit reads hf _ place).kid (k := .node "atom" [p]) List.mem_cons_self).kid
    List.mem_cons_self
  obtain ⟨ty, typed⟩ : ∃ ty, sp.exprTy f pos (placeExpr p) = some ty := by
    cases p with
    | leaf _ => exact absurd (show "" = "place" from is) (by decide)
    | node pr ks =>
      have fixed := fixed_place (prm := prm) (sp := sp) (src := src) (rootTy := rootTy) (pageTy := pageTy) (f := f) pos
        pr ks
      by_cases measured : (measured? prm src (.node pr ks)).isSome = true
      · rw [ite_eq_left measured] at fixed
        obtain ⟨t, _, given⟩ := map.toMapGiven.expr place fixed
        exact ⟨t, given⟩
      · rw [ite_eq_right measured] at fixed
        cases chosen : entriesBorrow? (prm.key src) (.node pr ks) with
        | some _ =>
          obtain ⟨t, _, given⟩ := map.toMapGiven.expr place (fixed.trans (sourcePlaceTy_entries chosen))
          exact ⟨t, given⟩
        | none =>
          rw [sourcePlaceTy_plain chosen] at fixed
          obtain ⟨_, selected⟩ := acts_selected (sp := sp) (rootTy := rootTy) (pageTy := pageTy) (f := f) (pos := pos)
            (fun _ => rfl) fit found
          obtain ⟨t, _, given⟩ := map.toMapGiven.expr place (fixed.trans selected)
          exact ⟨t, given⟩
  rw [passes ty typed]
  rfl

end Kernel.DescribeProof.RootTypes
