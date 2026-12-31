module



@[expose] public section
<<<<<<< 481deb9673f332e4a4d4d96b4e1fe184a40b11e7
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
=======
import Whitefoot.StateProof.JudgedViews
import Whitefoot.StateProof.Bounds
import Whitefoot.OpProof.AccumulateOperands

/-! # Product intervals at an operand prefix

The state may hold the operand as a version. Give it a root in the
interpretation used for the bound. Every old fact reads only values and
constants, so the extra root either repeats the existing entry or is fresh.
-/

namespace Kernel
open StateProof StateProof.Growing StateProof.Iterations

variable {σ : StateSetting} {s : State σ} {a : ArrivalAt σ} {v : SValuation}

theorem basisInterval_mem (laws : StateLaws σ) (wf : s.WellFormed = true)
    (cover : CoversUnder σ s a v) (fold : StoresFold a)
    {x : String} {t : IntTy} {z : Int} {I : Itv}
    (held : OperandHolds σ s v x (.owned (t.val z))) (typed : t.mem z = true)
    (read : basisInterval s x t = some I) : I.mem z = true := by
  let old := frameOf σ s (evalAll σ v s) a.entry a.store a.history
  let fs := s.plainRels ++ rangeRels σ s [s.canon x]
  obtain ⟨ty, hty, fit⟩ := held.2
  let e : RootEntry σ.toRelSetting :=
    { name := s.canon x, root := .binding ([], 0) (s.canon x), held := .owned (t.val z), ty }
  let fr := { old with roots := e :: old.roots }
  have here : fr.lookup (s.canon x) = some e := by simp [fr, RelFrame.lookup, e]
  have has := has_of_content held.1
  have same (y : String) (hy : Bounds.OldName s y) : old.lookup y = fr.lookup y := by
    by_cases eq : s.canon x = y
    · subst y
      rw [here]
      rcases hy with hv | hc
      · obtain ⟨n, hn, name, sv, kind⟩ := isVal_mem hv
        have lookup := node?_of_mem (wf_parts wf).1 hn
        rw [name] at lookup
        rw [State.tyOf, lookup, Option.map_some] at hty
        change (frameOf σ s _ _ _ _).lookup _ = _
        rw [frame_lookup _ _ _ _ (wf_parts wf).1, lookup]
        have value := held.1
        simp only [Option.bind_some, frameEntry, kind, frameHeld, name, value, Option.map_some, e,
          Option.some.inj hty]
      · rw [Bounds.no_const wf hc] at has
        contradiction
    · simp [fr, RelFrame.lookup, e, eq]
  have constants : ConstantsRead σ.toRelSetting fr := by
    refine ⟨fold, fun y hy => ⟨rfl, ?_⟩⟩
    rw [← same y (.inr hy)]
    exact ((Bounds.constants_read (v := v) wf fold).2 y hy).2
  have truth : ∀ r ∈ fs, evalRel σ.toRelSetting fr r = some true := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨fact, hfact, he⟩ := List.mem_filterMap.mp hr
>>>>>>> de7dcff8b2
      obtain ⟨member, plain⟩ := List.mem_filter.mp hfact
      obtain ⟨cond, route⟩ := Bool.and_eq_true_iff.mp plain
      have yes := (cover.2.2.2.2 fact member (by rw [List.isEmpty_iff.mp cond]; rfl)).1
        (by unfold Fact.Selected; rw [Option.isNone_iff_eq_none.mp route]; trivial)
<<<<<<< 481deb9673f332e4a4d4d96b4e1fe184a40b11e7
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
=======
      cases q : fact.stated <;> rw [q] at he yes
      · cases he
        exact (evalRel_roots old fr.roots _ (fun y hy _ =>
          same y (Bounds.old_of_reads (Bounds.fact_reads wf member q) y
            (RelSubst.relNames_names _ _ hy)))).symm.trans yes
      · cases he
    · obtain ⟨y, hy, hr⟩ := List.mem_flatMap.mp hr
      rw [List.mem_singleton.mp hy, hty] at hr
      obtain ⟨g, hg, he⟩ := List.mem_filterMap.mp hr
      have yes := typeFacts_of_inTypeRange laws (f := fr) rfl here (inTypeRange_of_typedHeld fit) g hg
      cases g with
      | rel r' => cases he; exact yes
      | range _ => cases he
  have operand : evalVal σ.toRelSetting fr (.name (s.canon x)) = some (.int z) := by
    rw [Bounds.evalVal_name (f := fr) rfl here]
>>>>>>> de7dcff8b2
    rfl
  have bound : ∀ e w k, evalVal σ.toRelSetting fr e = some (.int w) →
      σ.theorySup fs e = some k → w ≤ k := by
    intro e w k ev sup
<<<<<<< 481deb9673f332e4a4d4d96b4e1fe184a40b11e7
    have le := laws.sup_holds fs e k fr (Bounds.constants_read wf fold) sup truth
=======
    have le := laws.sup_holds fs e k fr constants sup truth
>>>>>>> de7dcff8b2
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


<<<<<<< 481deb9673f332e4a4d4d96b4e1fe184a40b11e7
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
      rw [ite_eq_right nonempty]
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
=======

private theorem decodedRange {ts : List Ty} {ws : List Owned}
    (bad : Op.mul.domainAt ts ws = some false) (t : IntTy) (z : Int)
    (mem : t.val z ∈ ws) : t.mem z = true := by
  rw [Op.domainAt_single (row := rowMul) (by rfl)] at bad
  change ((int2? ws).map fun d => exactDomain .mul d.1 d.2.1 d.2.2) = some false at bad
  obtain ⟨⟨u, x, y⟩, h, _⟩ := Option.map_eq_some_iff.mp bad
  obtain ⟨rfl, hx, hy⟩ := int2?_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with eq | eq
  · cases Accumulate.val_type eq
    have : z = x := (Owned.int.inj eq).2.2
    exact this.symm ▸ hx
  · cases Accumulate.val_type eq
    have : z = y := (Owned.int.inj eq).2.2
    exact this.symm ▸ hy
>>>>>>> de7dcff8b2

/-- A zipped interval belongs to the argument at the same index. Existing
literal intervals survive the refinement unchanged. -/
theorem memberIntervals {st : State σ} {a : ArrivalAt σ} {ownTy : σ.Ty → Option Ty}
    {args : List String} {raw : Occurrence} {ws : List Owned}
    (laws : StateLaws σ)
    (ints : ∀ ty b sign w, ownTy ty = some (.int b sign) → σ.typed w ty = true → ∃ z, w = .int b sign z)
<<<<<<< 481deb9673f332e4a4d4d96b4e1fe184a40b11e7
    (ranges : ∀ ty (t : IntTy), ownTy ty = some (.int t.bits t.signed) → σ.range ty = some (t.lo, t.hi))
    (wf : st.WellFormed = true)
    (cover : CoversUnder _ st a v) (fold : StoresFold a)
    (nodes : ∀ u ∈ args, st.isVal (st.canon u) = true)
    (len : args.length = ws.length)
    (held : ∀ u w, (u, w) ∈ args.zip ws → OperandHolds _ st v u (.owned w))
    (types : args.mapM (fun x => (st.tyOf (st.canon x)).bind ownTy) = some raw.tys)
=======
    (wf : st.WellFormed = true)
    (cover : CoversUnder _ st a v) (fold : StoresFold a)
    (len : args.length = ws.length)
    (held : ∀ u w, (u, w) ∈ args.zip ws → OperandHolds _ st v u (.owned w))
    (types : args.mapM (fun x => (st.tyOf (st.canon x)).bind ownTy) = some raw.tys)
    (range : ∀ t : IntTy, ∀ z, t.val z ∈ ws → t.mem z = true)
>>>>>>> de7dcff8b2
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
      have own : ownTy u = some (.int t.bits t.signed) := hty
      obtain ⟨z, rfl⟩ := ints u _ _ w own (typedHeld_owned typed)
<<<<<<< 481deb9673f332e4a4d4d96b4e1fe184a40b11e7
      have range := ranges u t own
      obtain ⟨_, _, _, eq, lo, hi⟩ := laws.ranges _ _ _ _ (typedHeld_owned typed) range
      cases eq
      exact ⟨_, _, z, hw, basisInterval_mem laws wf cover fold (nodes x (List.mem_of_getElem? hx))
        holds (IntTy.mem_iff.mpr ⟨lo, hi⟩) bound⟩
=======
      exact ⟨_, _, z, hw, basisInterval_mem laws wf cover fold holds
        (range t z (List.mem_of_getElem? hw)) bound⟩
>>>>>>> de7dcff8b2
    | _ => cases he

/-- Keep the actual OP-17 route, including a constant or the corner test
of a product. Only the interval evidence changes from the raw reading. -/
theorem intervalOccurrence_domain {st : State σ} {a : ArrivalAt σ}
    {sp : SourceStateParams σ} {ownTy : σ.Ty → Option Ty} {inv : Inventory} {bounds : List Bound} {r : String} {args : List String} {raw : Occurrence} {ws : List Owned}
    (laws : StateLaws σ)
    (ints : ∀ ty b sign w, ownTy ty = some (.int b sign) → σ.typed w ty = true → ∃ z, w = .int b sign z)
<<<<<<< 481deb9673f332e4a4d4d96b4e1fe184a40b11e7
    (ranges : ∀ ty (t : IntTy), ownTy ty = some (.int t.bits t.signed) → σ.range ty = some (t.lo, t.hi))
=======
>>>>>>> de7dcff8b2
    (queries : QueriesRead σ.toRelSetting ownTy)
    (wf : st.WellFormed = true) (cover : CoversUnder _ st a v) (fold : StoresFold a)
    (read : readOccurrence ownTy st r args = some raw)
    (reading : sp.rowReading st r args =
      some (.occurrence inv bounds (withIntervals st args raw)))
<<<<<<< 481deb9673f332e4a4d4d96b4e1fe184a40b11e7
    (nodes : ∀ u ∈ args, st.isVal (st.canon u) = true)
    (len : args.length = ws.length)
    (held : ∀ u w, (u, w) ∈ args.zip ws → OperandHolds _ st v u (.owned w))
    (judged : judgeRowAct sp ObligationProblem.derives st r args = []) :
    raw.op.domainAt raw.targs ws ≠ some false := by
  have safe := judged_occurrence_with laws (ObligationProblem.derives_sound laws) ints queries
=======
    (len : args.length = ws.length)
    (held : ∀ u w, (u, w) ∈ args.zip ws → OperandHolds _ st v u (.owned w))
    {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    (judged : judgeRowAct sp derives st r args = []) :
    raw.op.domainAt raw.targs ws ≠ some false := by
  intro bad
  have safe := judged_occurrence_with laws sound ints queries
>>>>>>> de7dcff8b2
    wf cover fold reading read len held (by
      intro f ops R
      unfold withIntervals
      split
      · exact ⟨R.tys, R.targs, R.numeric, R.shape, R.consts, R.length, R.itvs.mem, R.vals⟩
<<<<<<< 481deb9673f332e4a4d4d96b4e1fe184a40b11e7
      · exact ⟨R.tys, R.targs, R.numeric, R.shape, R.consts, R.length,
          memberIntervals laws ints ranges wf cover fold nodes len held (readOccurrence_spec read).2.2.1 R.itvs, R.vals⟩)
    judged
  unfold withIntervals at safe
  split at safe <;> exact safe

/-- Specialization to the member reading with the source's integer shapes. -/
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
    raw.op.domainAt raw.targs ws ≠ some false :=
  intervalOccurrence_domain laws (siteInt laws) (by
    intro ty t h
    rw [ownedTy_some h]
    cases t <;> rfl) queries wf cover fold read reading nodes len held judged

/-- The typed selection and the decoder identify the same row. Its domain
then suffices for execution and the result has the selected type. -/
theorem selectedValue {own : List (String × Decl)} {o : Op} {targs tys : List Ty}
    {row : ScalarRow} {rt : Ty} {ws : List Owned} {d : row.In}
    (sel : o.select? (Inventory.of own) [] targs tys = some (row, rt))
    (typed : OperandsTyped (Inventory.of own) tys ws)
    (picked : o.rows.find? (fun r => (r.decode o targs ws).isSome) = some row)
    (decode : row.decode o targs ws = some d)
    (safe : o.domainAt targs ws ≠ some false) :
    o.apply targs ws = some (row.value o d) ∧ HasType (Inventory.of own) rt (row.value o d) := by
  have admitted : row.domain o d = true := by
    unfold Op.domainAt at safe
    rw [picked] at safe
    cases h : row.domain o d with
    | true => rfl
    | false =>
      apply False.elim
      apply safe
      change row.domainAt o targs ws = some false
      rw [ScalarRow.domainAt, decode, Option.map_some, h]
  have eval := ((rowsDefinedOnDomain row (Op.select?_some sel).1 o targs ws).1 d decode).1 admitted
  refine ⟨?_, resultsInResultType own o targs tys row rt ws _ sel typed eval⟩
  unfold Op.apply
  rw [picked]
  exact eval
=======
      · rename_i mul
        have eq : raw.op = .mul := by simpa using mul
        rw [eq] at bad
        exact ⟨R.tys, R.targs, R.numeric, R.shape, R.consts, R.length,
          memberIntervals laws ints wf cover fold len held (readOccurrence_spec read).2.2.1
            (decodedRange bad) R.itvs, R.vals⟩)
    judged
  unfold withIntervals at safe
  split at safe <;> exact safe bad
>>>>>>> de7dcff8b2

end Kernel
