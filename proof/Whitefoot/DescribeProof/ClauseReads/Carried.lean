module

public import Whitefoot.DescribeProof.ClauseReads.Entry
public import Whitefoot.DescribeProof.ClauseReads.FormedUses
public import Whitefoot.StateProof.CarriedOwed
public import Whitefoot.StateProof.JudgedViews
public import Whitefoot.StateProof.NamedClauses
public import Whitefoot.StateProof.ValueFrames

/-!
# A value a state judges meets its type's invariants (#2011)

Acceptance judges the type invariants of a value in the state it is bound in
(`judgeCarried`): each clause is formed over its binder and the constants it
reads, and is derived of the value under a name of its own. At an arrival the
state covers, the value then meets the invariants its type carries
(`carried_met`), in the store of the arrival.
-/

@[expose] public section


namespace Kernel

namespace ClauseReads

open StateProof ClauseRoots RelSubst ReadMapProof NamedClauses

variable {σ : StateSetting}

/-- Each clause a judged value's type carries is formed. -/
theorem carried_formed {ty : σ.Ty} (h : carriedUnformed σ ty = []) {k : σ.Carried} (hk : k ∈ σ.carries ty) :
    statedFailure σ.toRelSetting
      { consts := (σ.carriedClause k).2.names, binder := some ((σ.carriedClause k).1, ty) } .typeInvariant
      (σ.carriedClause k).2 = none := by
  unfold carriedUnformed at h
  have h1 := List.map_eq_nil_iff.1 h
  have h2 := Option.toList_eq_nil_iff.1 h1
  exact List.findSome?_eq_none_iff.1 h2 k hk

/-- Declaring a name adds that name alone to those in scope. -/
theorem declare_lookup {st : State σ} {x r v ver y : String} (other : y ≠ x) :
    (st.declare x r v ver).names.lookup y = st.names.lookup y := by
  have hb : (y == x) = false := by simpa using other
  unfold State.declare
  dsimp only
  split
  · simp only [List.lookup, hb]
  · rfl

/-- A name that is no made one names in an operand's view what it names in the
state. -/
theorem bound_lookup {st : State σ} {root ver v y : String} (made : MadeName root) (other : ¬ MadeName y) :
    (st.bindOperand root ver v).1.names.lookup y = st.names.lookup y := by
  unfold State.bindOperand
  split
  · refine declare_lookup fun e => other ?_
    rw [e]
    exact made.unused st _
  · rfl

/-- The point frame reads no name that is not in scope. -/
theorem point_none {st : State σ} {v : SValuation} {a : ArrivalAt σ} {y : String}
    (h : st.names.lookup y = none) : (pointFrame σ st v a).lookup y = none := by
  unfold RelFrame.lookup
  refine List.find?_eq_none.2 fun e he => ?_
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 he
  obtain ⟨name, r, -, -, found, -⟩ := pointEntry_spec hp
  intro same
  rw [name] at same
  rw [beq_iff_eq.1 same, h] at found
  cases found

/-- A value whose type's invariants a state judges as met meets them, at an
arrival the state covers. -/
theorem carried_met (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    (folds : StoresFold a)
    (stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true)
    (kept : ConstantsKept σ.toRelSetting a.entry a.store)
    (apart : ∀ x, (σ.constant x).isSome = true → st.names.lookup x = none)
    {ty : σ.Ty} {x : String} {w : Owned} (hx : OperandHolds σ st v x (.owned w))
    (ht : st.tyOf (st.canon x) = some ty)
    (carriers : σ.carries ty ≠ [] → σ.referent ty = none ∧ ∀ b s z, w ≠ .int b s z)
    (h : judgeCarried derives st ty x = []) (history : σ.History) (root : Root) :
    InvariantsMet σ history a.store root w ty := by
  intro k hk
  obtain ⟨noRef, noInt⟩ := carriers (List.ne_nil_of_mem hk)
  obtain ⟨bs, hV, read, holds⟩ := carried_holds laws sound hw hc folds hx (fun _ => root) h
  have formed := carried_formed (List.append_eq_nil_iff.1 (show carriedUnformed σ ty ++ _ = [] from h)).1 hk
  obtain ⟨cx, -, tx, htx, htx', -⟩ := holds_in_view hw hV hx
  have ety : tx = ty := Option.some.inj (htx'.symm.trans ht)
  rw [ety] at htx
  have holds := holds k hk
  dsimp only at holds
  generalize hb : (σ.carriedClause k).1 = binder at holds formed
  generalize hs : (σ.carriedClause k).2 = s at holds formed
  -- No constant is a name of the view.
  have hidden : ∀ y, (σ.constant y).isSome = true →
      (viewFrame σ st (st.bindOperand "the value" "the value's version" x).1 v a (fun _ => root) bs).lookup y =
        none := by
    intro y hy
    have none : (st.bindOperand "the value" "the value's version" x).1.names.lookup y = none := by
      rw [bound_lookup (madeName_of (by decide)) fun made => ?_]
      · exact apart y hy
      · rw [Option.isNone_iff_eq_none.1 (madeName_not_const laws made)] at hy
        cases hy
    have outside : y ∉ bs.map (·.1) := by
      intro mem
      obtain ⟨b, hb, e⟩ := List.mem_map.1 mem
      obtain ⟨r, _, _, bound, -⟩ := hV.bound b hb
      rw [e, none] at bound
      cases bound
    rw [OperandView.lookup_kept outside, point_none (apart y hy)]
  rcases read with ⟨n, is, hn⟩ | ⟨b, bits, z, u, -, lit⟩
  rotate_left
  · have e := lit_content hV lit cx
    cases e
    exact absurd rfl (noInt _ _ _)
  rw [is] at holds
  have found := hV.lookup_bound (a := a) (root := fun _ => root) hn cx htx
  have over : StatedOver (fun y => y = binder ∨ (σ.constant y).isSome = true) s :=
    statedOver_of_formed inv_ne_post (fun B y h => rootTy_binder (q0 := (binder, ty)) rfl h) _ formed
  have rooted : StatedRooted (fun y => y = binder ∨ (σ.constant y).isSome = true) (fun _ => False) s := by
    refine rooted_of_formed laws (fun y t hy => ?_) formed
    rcases rootTy_source hy with ⟨kd, hk, nc, hy⟩ | ⟨c, hc⟩
    · have bind : kd = .binder := by simpa [PlaceKind.row, nc] using hk
      subst kd
      have hq : (y, t) = (binder, ty) := by simpa [PlaceCtx.ofKind] using hy
      cases hq
      refine ⟨Or.inl rfl, fun href => ?_⟩
      rw [noRef] at href
      cases href
    · refine ⟨Or.inr (by rw [hc]; rfl), fun href => ?_⟩
      rw [plain y t c hc] at href
      cases href
  have imgB : img [(binder, Term.name n)] binder = .name n := img_some (by simp [List.lookup])
  have imgO : ∀ y, y ≠ binder → img [(binder, Term.name n)] y = .name y := by
    intro y hy
    refine img_none ?_
    have hb : (y == binder) = false := by simpa using hy
    simp [List.lookup, hb]
  have over' : StatedOver (fun y => y = n ∨ (σ.constant y).isSome = true) (s.substMany [(binder, .name n)]) := by
    refine CarriedOwed.statedOver_subst (fun y hy => ?_) s over
    by_cases e : y = binder
    · rw [e, imgB]
      exact ⟨trivial, fun w hw => Or.inl (List.mem_singleton.1 hw)⟩
    · rw [imgO y e]
      refine ⟨trivial, fun w hw => Or.inr ?_⟩
      rw [List.mem_singleton.1 hw]
      exact hy.resolve_left e
  have rooted' : StatedRooted (fun y => y = n ∨ (σ.constant y).isSome = true) (fun _ => False)
      (s.substMany [(binder, .name n)]) := by
    refine rooted_subst (fun y => ⟨fun hy => ?_, fun hd => hd.elim⟩) s rooted
    by_cases e : y = binder
    · rw [e, imgB]
      exact Or.inr (Or.inl rfl)
    · rw [imgO y e]
      exact Or.inr (Or.inr (hy.resolve_left e))
  have there : ∀ y, (y = n ∨ (σ.constant y).isSome = true) →
      readHolds σ.toRelSetting
        (viewFrame σ st (st.bindOperand "the value" "the value's version" x).1 v a (fun _ => root) bs) (.name y) =
          true := by
    intro y hy
    refine holds_root rfl ?_
    rcases hy with rfl | hy
    · exact Or.inl ⟨_, found⟩
    · obtain ⟨⟨t, c⟩, hc⟩ := Option.isSome_iff_exists.1 hy
      exact Or.inr ⟨t, c, hc, stand y hy⟩
  have held := holds
    (List.all_eq_true.2 fun r hr => by
      obtain ⟨u, hu, e⟩ := formed_reads over' rooted' r hr
      obtain ⟨named, through⟩ := stated_uses rooted' u hu
      rcases e with e | ⟨-, sel⟩
      · rw [e]
        exact there _ named
      · exact (through (by rw [sel]; rfl)).elim)
    ⟨hV.formals hc, fun u hu => by
      obtain ⟨named, through⟩ := stated_uses rooted' u hu
      have sel : u.selection = none := by
        cases h : u.selection with
        | none => rfl
        | some b => exact (through (by rw [h]; rfl)).elim
      refine ⟨?_, fun b h => by rw [sel] at h; cases h⟩
      unfold ReadUse.available
      rw [sel]
      refine ⟨there _ named, fun e he _ => ?_⟩
      rcases named with named | named
      · rw [named, found] at he
        cases he
        exact ⟨w, rfl⟩
      · rw [hidden _ named] at he
        cases he⟩
  let alone : RelFrame σ.toRelSetting :=
    { entry := a.entry, now := a.store, history := a.history, roots := [{ name := binder, root, held := .owned w, ty }] }
  have here : Holds σ.toRelSetting alone s := by
    refine holds_named (F1 := alone) (F2 := viewFrame σ st (st.bindOperand "the value" "the value's version" x).1 v a (fun _ => root) bs)
      (m := [(binder, .name n)]) ⟨rfl, rfl, rfl⟩ (fun y hy => ?_) s over held
    by_cases e : y = binder
    · rw [e]
      exact ⟨nrt_congr imgB (nrt_root rfl rfl (by simp [alone, RelFrame.lookup]) found), n, imgB⟩
    · have e' : (binder == y) = false := by simpa using Ne.symm e
      refine ⟨nrt_congr (imgO y e) (nrt_same (F1 := alone)
        (F2 := viewFrame σ st (st.bindOperand "the value" "the value's version" x).1 v a (fun _ => root) bs)
        ⟨rfl, rfl, rfl⟩ rfl ?_), y, imgO y e⟩
      rw [hidden y (hy.resolve_left e)]
      simp [alone, RelFrame.lookup, e']
  let later : RelFrame σ.toRelSetting :=
    { entry := a.store, now := a.store, history, roots := [{ name := binder, root, held := .owned w, ty }] }
  have same : StateProof.StableFrame alone later :=
    { roots := rfl, bound := rfl, entry := kept, now := fun _ _ _ _ => rfl }
  refine (ValueFrames.holds_values same (fun en mem => ?_) s).mp here
  rw [List.mem_singleton.1 mem]
  exact ⟨w, rfl⟩

end ClauseReads
end Kernel
