import Whitefoot.DescribeProof.RootTypes.Slots

/-!
# An assignment writes a value of its place's type (part L8, #2025)

The source types an assigned value as its target [TYPE-5]
(`passedEquations`), the acts of the value's expression leave a value of that
type (`walk_typed`), and the acts of the target find a place whose path reaches
it (`target_written`). So the act that writes is one of the type of its place
(`assigned_typed`), as what takes a write asks (`Act.WritesTyped`).
-/

namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open _root_.Kernel.DescribeProof.Formed (expr_rootless)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pos : SPos} {phase : Nat} {st : State σ}
  {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}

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
  unfold targetActs at writes
  obtain ⟨⟨as, q⟩, found, h⟩ := Option.bind_eq_some_iff.1 writes
  dsimp only at h
  obtain ⟨act', gives, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  rw [← List.append_assoc] at last
  obtain ⟨rfl, same⟩ := List.append_inj' last rfl
  cases same
  obtain ⟨f1, f2⟩ := formed_append formed
  have w1 := applyAll_wf laws w f1
  rw [applyAll_append]
  refine target_written laws found gives w1 f2 (rooted.along laws w f1 (expr_rootless value))
    (written_place reads laws hf map walks.types (written_none rfl) rfl is place) fun ty h => ?_
  obtain ⟨t, given, own⟩ :=
    walk_typed (m := noMove) reads laws hf map walks.types (by rw [written_none rfl]; exact expr) value w f1 rooted
  have same : t = ty := Option.some.inj (given.symm.trans (passes ty h))
  subst t
  exact (keeps_acts laws w1 (formed_append f2).1).value own

end Kernel.DescribeProof.RootTypes
