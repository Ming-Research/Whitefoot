import Whitefoot.DescribeProof.CreatedStates
import Whitefoot.DescribeProof.SuppliedEntry
import Whitefoot.DescribeProof.ClauseReads.RootedReads
import Whitefoot.StateProof.FramesAlike

/-! # The value installed by a supplied shared constructor -/

namespace Kernel.DescribeProof.SuppliedBirth

open StateProof ClauseRoots RelSubst ReadMapProof NamedClauses

variable {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ} {x : String} {ty : σ.Ty}

/-- Undo the substitution of the parameter name for the invariant binder.
An owned parameter has no reference through which the clause can observe
the change from a binding root to an object root. -/
theorem entry_invariants (laws : StateLaws σ)
    (plain : ∀ y t k, σ.constant y = some (t, k) → σ.referent t = none)
    (formed : sig.formed = true) (params : sig.params = [(x, ty, false)])
    (positions : ∀ c ∈ σ.carries ty, (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting sig.ctx)
    (met : EntryMeets σ sig a) (same : a.entry = a.store)
    {p : Place} {v : Owned} (place : a.place x = some p) (get : a.store.get? p = some (.owned v))
    (root : Root) : InvariantsMet σ a.history a.store root v ty := by
  have mem : (x, ty, false) ∈ sig.params := by simp [params]
  have fresh : (σ.constant x).isNone = true := ((params_apart formed).2.2 _ mem).1
  have owned : (σ.referent ty).isSome = false := ((params_apart formed).2.2 _ mem).2
  intro c hc
  have pos := positions c hc
  have holds := met.2.2.2 x c pos ty false mem
  unfold EntrySig.formed at formed
  simp only [Bool.and_eq_true, List.all_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨_, checked⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  have ok := checked (x, c, .requirement) pos
  simp [params, Option.any, carriedFormed] at ok
  have valid : statedFailure σ.toRelSetting
      { sig.ctx with params := [(x, ty)], binder := some ((σ.carriedClause c).1, ty) }
      .typeInvariant (σ.carriedClause c).2 = none := ok
  dsimp only at holds
  generalize hb : (σ.carriedClause c).1 = b at valid holds ⊢
  generalize hs : (σ.carriedClause c).2 = s at valid holds ⊢
  have over : StatedOver (fun y => y = b ∨ (σ.constant y).isSome = true) s :=
    statedOver_of_formed inv_ne_post (fun B y h => rootTy_binder (q0 := (b, ty)) rfl h) _ valid
  let before : RelFrame σ.toRelSetting :=
    { entry := a.store, now := a.store, history := a.history, roots := [⟨b, p.root, .owned v, ty⟩] }
  have here : Holds σ.toRelSetting before s := by
    refine holds_named (F1 := before) (F2 := entryFrame σ sig a) (m := [(b, .name x)])
      ⟨same.symm, rfl, rfl⟩ (fun y hy => ?_) s over holds
    by_cases eq : y = b
    · subst y
      have image : img [(b, Term.name x)] b = .name x := img_some (by simp [List.lookup])
      refine ⟨nrt_congr image (nrt_root (r := p.root) (h := .owned v) (ty := ty) rfl rfl ?_ ?_), x, image⟩
      · simp [before, RelFrame.lookup]
      · simp [entryFrame, params, place, get, RelFrame.lookup]
    · have image : img [(b, Term.name x)] y = .name y :=
        img_none (by simp [List.lookup, show (y == b) = false by simpa using eq])
      have ne : x ≠ y := by
        intro e
        have found := hy.resolve_left eq
        rw [← e, Option.isNone_iff_eq_none.1 fresh] at found
        cases found
      refine ⟨nrt_congr image (nrt_same (F1 := before) (F2 := entryFrame σ sig a)
        ⟨same.symm, rfl, rfl⟩ rfl ?_), y, image⟩
      simp [before, entryFrame, params, place, get, RelFrame.lookup, ne, Ne.symm eq]
  let after : RelFrame σ.toRelSetting :=
    { entry := a.store, now := a.store, history := a.history, roots := [⟨b, root, .owned v, ty⟩] }
  have alike : FramesAlike.Like before after (fun _ => True) (fun _ => False) := by
    refine ⟨rfl, fun y _ _ => ?_, fun _ h => h.elim⟩
    by_cases e : b = y
    · subst y
      exact .inl ⟨⟨b, p.root, .owned v, ty⟩, ⟨b, root, .owned v, ty⟩,
        by simp [before, RelFrame.lookup], by simp [after, RelFrame.lookup], rfl, rfl⟩
    · exact .inr ⟨by simp [before, RelFrame.lookup, e], by simp [after, RelFrame.lookup, e],
        fun _ => ⟨rfl, rfl⟩⟩
  refine FramesAlike.holds_like alike s (fun _ _ => trivial) (fun y through => ?_) here
  have ref := statedRooted_through s (ClauseReads.carried_rooted laws plain
    (ctx := { sig.ctx with params := [(x, ty)] }) (binder := b) (bt := ty) valid) through
  exact Bool.noConfusion (owned.symm.trans ref.2)

/-- Transport the entry's one owned argument to the state root after both
writes. The parameter may have been consumed in the meantime. -/
theorem installed_argument (laws : StateLaws σ)
    (plain : ∀ y t k, σ.constant y = some (t, k) → σ.referent t = none)
    (formed : sig.formed = true) (params : sig.params = [(x, ty, false)])
    (positions : ∀ c ∈ σ.carries ty, (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting sig.ctx)
    (met : EntryMeets σ sig a) (same : a.entry = a.store)
    {p : Place} {v : Owned} (place : a.place x = some p) (get : a.store.get? p = some (.owned v))
    {after : Store} (kept : ConstantsKept σ.toRelSetting a.store after) (history : σ.History) (o : ObjId) :
    typedHeld σ (.owned v) ty = true ∧ InvariantsMet σ history after (.state o) v ty := by
  have mem : (x, ty, false) ∈ sig.params := by simp [params]
  obtain ⟨q, h, atQ, held, typed, _⟩ := met.1 _ _ _ mem
  cases Option.some.inj (atQ.symm.trans place)
  cases Option.some.inj (held.symm.trans get)
  exact ⟨typed, invariantsMet_store kept
    (entry_invariants laws plain formed params positions met same place get (.state o))⟩

end Kernel.DescribeProof.SuppliedBirth
