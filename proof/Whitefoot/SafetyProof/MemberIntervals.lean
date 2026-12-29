import Whitefoot.StateReadingProof
import Whitefoot.ChapterSettingProof.Values
import Whitefoot.ObligationProblem.DerivesProof
import Whitefoot.SiteStates
import Whitefoot.StateProof.JudgedViews
import Whitefoot.StateProof.Bounds

/-! # Operand intervals in the independent state of a member -/

namespace Kernel

open StateProof

variable {σ : StateSetting} {s : State σ} {a : ArrivalAt σ} {v : SValuation}

/-- Both bounds come from the same interpretation as the integer. A missing
theory bound leaves just the bound of the integer type. -/
theorem basisInterval_mem (laws : StateLaws σ) (wf : s.WellFormed = true)
    (cover : CoversUnder σ s a v) (fold : StoresFold a)
    {x : String} {t : IntTy} {z : Int} {I : Itv} (value : s.isVal (s.canon x) = true)
    (held : OperandHolds σ s v x (.owned (t.val z))) (typed : t.mem z = true)
    (read : basisInterval s x t = some I) : I.mem z = true := by
  let fr := frameOf σ s (evalAll σ v s) a.entry a.store a.history
  let fs := s.plainRels ++ rangeRels σ s [s.canon x]
  obtain ⟨n, hn, name, sv, kind⟩ := isVal_mem value
  have truth : ∀ r ∈ fs, evalRel σ.toRelSetting fr r = some true := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨fact, hfact, e⟩ := List.mem_filterMap.mp hr
      obtain ⟨member, plain⟩ := List.mem_filter.mp hfact
      obtain ⟨cond, route⟩ := Bool.and_eq_true_iff.mp plain
      have yes := (cover.2.2.2.2 fact member (by rw [List.isEmpty_iff.mp cond]; rfl)).1
        (by unfold Fact.Selected; rw [Option.isNone_iff_eq_none.mp route]; trivial)
      cases q : fact.stated <;> rw [q] at e yes
      · cases e
        exact yes
      · cases e
    · obtain ⟨y, hy, hr⟩ := List.mem_flatMap.mp hr
      rw [List.mem_singleton.mp hy, ← name, tyOf_of_mem (wf_parts wf).1 hn] at hr
      obtain ⟨g, hg, e⟩ := List.mem_filterMap.mp hr
      have yes := typeFacts_hold laws wf v a.entry a.store a.history hn kind g hg
      cases g with
      | rel r' => cases e; exact yes
      | range _ => cases e
  have operand : evalVal σ.toRelSetting fr (.name (s.canon x)) = some (.int z) := by
    have content := held.1
    rw [← name] at content ⊢
    obtain ⟨en, he, hv⟩ := Bounds.frame_entry v wf a.entry a.store a.history hn kind content
    rw [Bounds.evalVal_name (f := fr) rfl he, hv]
    rfl
  have bound : ∀ e w k, evalVal σ.toRelSetting fr e = some (.int w) →
      σ.theorySup fs e = some k → w ≤ k := by
    intro e w k ev sup
    have le := laws.sup_holds fs e k fr (Bounds.constants_read wf fold) sup truth
    simpa [evalRel, ev, evalVal, Cmp.eval] using le
  have neg := evalVal_sub_int (a := tK 0) (x := 0) rfl operand
  unfold basisInterval at read
  split at read
  · cases read
  cases read
  obtain ⟨lo, hi⟩ := IntTy.mem_iff.mp typed
  apply Itv.mem_iff.mpr
  constructor
  · change ((σ.theorySup fs (.sub (tK 0) (.name (s.canon x)))).map (- ·)).getD t.lo ≤ z
    cases eq : σ.theorySup fs (.sub (tK 0) (.name (s.canon x))) with
    | none => exact lo
    | some k =>
      have h := bound _ _ _ neg eq
      change -k ≤ z
      omega
  · change z ≤ (σ.theorySup fs (.name (s.canon x))).getD t.hi
    cases eq : σ.theorySup fs (.name (s.canon x)) with
    | none => exact hi
    | some k => exact bound _ _ _ operand eq


variable {src : Source}

private theorem siteInt (laws : StateLaws (siteStateSetting src)) (ty : MT) (b : Nat) (sign : Bool)
    (w : Owned) (shape : ty.ownedTy? = some (.int b sign))
    (typed : (siteStateSetting src).typed w ty = true) : ∃ z, w = .int b sign z := by
  cases ownedTy_some shape
  change (if (SiteTypes.read src).signatures.isEmpty then secondCaseTyped else
    (SiteTypes.read src).cellsOf.typed) w (.owned (.int b sign)) = true at typed
  split at typed
  · exact mtTyped_int typed
  · rename_i nonempty
    have h : (siteStateSetting src).typed w (.owned (.int b sign)) = true := by
      change (if (SiteTypes.read src).signatures.isEmpty then secondCaseTyped else
        (SiteTypes.read src).cellsOf.typed) w _ = true
      rw [if_neg nonempty]
      exact typed
    obtain ⟨lo, hi, hr⟩ : ∃ lo hi, MT.range (.owned (.int b sign)) = some (lo, hi) := by
      cases sign <;> exact ⟨_, _, rfl⟩
    obtain ⟨b', sign', z, rfl, _⟩ := laws.ranges _ _ _ _ h hr
    have fit : (Ty.int b sign == Ty.int b' sign' && inRange b' sign' z) = true :=
      ChapterInput.proper_of_typed typed
    have eq : (b == b' && sign == sign') = true := (Bool.and_eq_true_iff.mp fit).1
    simp only [Bool.and_eq_true, beq_iff_eq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨z, rfl⟩

/-- A zipped interval belongs to the argument at the same index. Existing
literal intervals survive the refinement unchanged. -/
theorem memberIntervals {st : State (siteStateSetting src)} {a : ArrivalAt (siteStateSetting src)}
    {args : List String} {raw : Occurrence} {ws : List Owned}
    (laws : StateLaws (siteStateSetting src)) (wf : st.WellFormed = true)
    (cover : CoversUnder _ st a v) (fold : StoresFold a)
    (nodes : ∀ u ∈ args, st.isVal (st.canon u) = true)
    (len : args.length = ws.length)
    (held : ∀ u w, (u, w) ∈ args.zip ws → OperandHolds _ st v u (.owned w))
    (types : args.mapM (fun x => (st.tyOf (st.canon x)).bind MT.ownedTy?) = some raw.tys)
    (literal : SingletonIntervals raw ws) : IntervalsRead (allIntervals st args raw) ws := by
  intro i I hi
  unfold allIntervals at hi
  dsimp only at hi
  rw [List.getElem?_map] at hi
  obtain ⟨⟨⟨x, ty⟩, known⟩, hz, he⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨hp, hk⟩ := List.getElem?_zip_eq_some.mp hz
  obtain ⟨hx, ht⟩ := List.getElem?_zip_eq_some.mp hp
  cases known with
  | some J =>
    cases he
    exact literal.mem i _ hk
  | none =>
    cases ty with
    | int b sign =>
      obtain ⟨t, shape, bound⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨rfl, rfl⟩ := IntTy.ofShape?_some shape
      obtain ⟨y, hy, hty⟩ := mapM_get types ht
      rw [hx] at hy
      cases hy
      obtain ⟨w, hw⟩ := get_of_length len hx
      have holds := held x w (zip_mem hx hw)
      obtain ⟨u, hu, typed⟩ := holds.2
      rw [hu] at hty
      have own : MT.ownedTy? u = some (.int t.bits t.signed) := hty
      obtain ⟨z, rfl⟩ := siteInt laws u _ _ w own (typedHeld_owned typed)
      have range : (siteStateSetting src).range u = some (t.lo, t.hi) := by
        rw [ownedTy_some own]
        cases t <;> rfl
      obtain ⟨_, _, _, eq, lo, hi⟩ := laws.ranges _ _ _ _ (typedHeld_owned typed) range
      cases eq
      exact ⟨_, _, z, hw, basisInterval_mem laws wf cover fold (nodes x (List.mem_of_getElem? hx))
        holds (IntTy.mem_iff.mpr ⟨lo, hi⟩) bound⟩
    | _ => cases he

/-- Keep the actual OP-17 route, including a constant or the corner test
of a product. Only the interval evidence changes from the raw reading. -/
theorem siteOccurrence_domain {st : State (siteStateSetting src)} {a : ArrivalAt (siteStateSetting src)}
    {prm : RowParams} {r : String} {args : List String} {raw : Occurrence} {ws : List Owned}
    (laws : StateLaws (siteStateSetting src)) (queries : QueriesRead (siteStateSetting src).toRelSetting MT.ownedTy?)
    (wf : st.WellFormed = true) (cover : CoversUnder _ st a v) (fold : StoresFold a)
    (read : readOccurrence MT.ownedTy? st r args = some raw)
    (reading : (siteStateParams src prm).rowReading st r args =
      some (.occurrence (Inventory.of []) [] (withIntervals st args raw)))
    (nodes : ∀ u ∈ args, st.isVal (st.canon u) = true)
    (len : args.length = ws.length)
    (held : ∀ u w, (u, w) ∈ args.zip ws → OperandHolds _ st v u (.owned w))
    (judged : judgeRowAct (siteStateParams src prm) ObligationProblem.derives st r args = []) :
    raw.op.domainAt raw.targs ws ≠ some false := by
  have safe := judged_occurrence_with laws (ObligationProblem.derives_sound laws) (siteInt laws) queries
    wf cover fold reading read len held (by
      intro f ops R
      unfold withIntervals
      split
      · exact ⟨R.tys, R.targs, R.numeric, R.shape, R.consts, R.length, R.itvs.mem, R.vals⟩
      · exact ⟨R.tys, R.targs, R.numeric, R.shape, R.consts, R.length,
          memberIntervals laws wf cover fold nodes len held (readOccurrence_spec read).2.2.1 R.itvs, R.vals⟩)
    judged
  unfold withIntervals at safe
  split at safe <;> exact safe

end Kernel
