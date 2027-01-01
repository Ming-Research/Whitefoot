module

public import Whitefoot.DescribeProof.HeldReferences.NumberTracking

/-! # Which acts can supply a keyed range -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect ClauseReads StateProof.ValueActs

variable {σ : StateSetting} {S : State σ} {act : Act σ} {a b : ArrivalAt σ} {u w : SValuation}
  {A : Place → σ.Ty → Prop} {name : String} {t : σ.Ty}

theorem selection_unkeyed {tc : TypeCells σ.Ty} {s : Store} {p : Place} {ty : σ.Ty} {get : String → Option Held}
    {c : Capture} {base : RunBase} {es ks keys : List Place}
    (h : selectionAt tc s p ty get c keys = some (.range base es ks)) : base.keyed = false := by
  unfold selectionAt at h
  split at h
  case h_2 => cases h
  next b xs sel =>
    cases Option.some.inj h
    cases c <;> simp only [selectorPlaces] at sel <;> try cases sel
    · obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨src, _, sel⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.mp sel
      cases hsrc : src.1 <;> simp only [hsrc, selStep] at sel
      · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp sel
        cases eq
        rfl
      · split at sel
        · cases sel
        next no => cases Option.some.inj sel; exact (RunBase.advance_keyed _ _).trans (Bool.eq_false_iff.mpr no)
    · obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp sel
      cases eq
      rfl
    · obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.mp sel
      simp only [selStep] at sel
      split at sel
      · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp sel
        cases eq
        rfl
      · cases sel
    · obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp sel
      cases eq
      rfl

theorem made_runs (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : act.formedIn S = true) (quiet : act.quiet = true)
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b act) (output : ActOutput S act u w)
    (after : CoversUnder σ (S.perform act) b w) {ts : List RefTarget}
    (node : (⟨name, .val (.ref ts), t⟩ : SNode σ) ∈ (S.perform act).nodes)
    (ok : ∀ x ∈ ts, TargetOk S x)
    (follows : Follows σ (S.perform act) w a.store (Reached σ a.store A) ((S.perform act).canon name))
    (source : ∀ tg ∈ ts, tg.selected u (evalAll σ u S) = true → tg.capture.isRun = true →
      ∀ m es ks ty, tg.given σ u (evalAll σ u S) S.tyOf name = some (.range ⟨m, none⟩ es ks) →
      σ.referent t = some ty → KeyedRoot S u tg m ∧ MapSafe σ a.store A m) :
    TracksRun (S.perform act) w a.store (Reached σ a.store A) ((S.perform act).canon name) := by
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.mp wf) _ formed quiet
  have wt := well.wellFormed
  have same := quiet_same quiet taken
  subst b
  have took : w.took = u.took := by rw [after.1, cover.1]
  have place : w.place = u.place := by rw [after.2.1, cover.2.1]
  rw [canon_of_has wt (has_of_mem node)] at follows ⊢
  intro m es ks t' ty value typed ref known tg mem
  obtain ⟨y, one, settled⟩ := follows.2 _ _ _ value typed ref known
  rw [one, List.mem_singleton] at mem
  subst y
  obtain rfl := Option.some.inj ((tyOf_of_mem (wf_parts wt).1 node).symm.trans typed)
  have active : ts.filter (RefTarget.selected u (evalAll σ u S)) = [tg] := by
    rw [ReadKey.targetsOf_node wt node] at one
    exact (List.filter_congr fun x hx => selected_alike wf wf wt (fun _ h => h) q.adds.nodes
      output.1 took (ok x hx)).symm.trans one
  obtain ⟨listed, chosen⟩ := List.mem_filter.mp (show tg ∈ ts.filter (RefTarget.selected u (evalAll σ u S)) by
    rw [active]; exact List.mem_cons_self)
  have isVal := isVal_iff.mpr ⟨_, _, node?_of_mem (wf_parts wt).1 node, rfl⟩
  have given := given_of_node wf wt q.adds.nodes node (output.2 name isVal).symm ok active value
  obtain ⟨⟨nil, addr, c, xs, zs, proj, parent, slots⟩, safe⟩ :=
    source tg listed chosen (run_place settled.at_) m es ks ty given ref
  have has : S.has c = true := by
    cases e : S.has c with
    | true => rfl
    | false => rw [contentIn_of_not_has e] at parent; cases parent
  refine ⟨⟨nil, (congrFun place _).trans addr, c, xs, zs, ?_,
    (content_kept wf wt q.adds.nodes output.1 has).trans parent, slots⟩, safe.reached laws⟩
  unfold State.projectionOf
  rw [q.formal?]
  exact proj

theorem TracksEither.run {x : String} (old : TracksEither S u a.store A x) :
    TracksRun S u a.store A x := by
  rcases old with ⟨_, runs⟩ | ⟨_, _, value, _⟩
  · exact runs
  intro _ _ _ _ _ held
  cases Option.some.inj (value.symm.trans held)

theorem slice_runs (laws : StateLaws σ) (wf : S.WellFormed = true) {len ref lo hi : String}
    {mode : RangeMode} {e : Term} (formed : (Act.slice name len ref mode lo hi t e : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b (.slice name len ref mode lo hi t e))
    (output : ActOutput S (.slice name len ref mode lo hi t e) u w)
    (after : CoversUnder σ (S.perform (.slice name len ref mode lo hi t e)) b w)
    (old : TracksEither S u a.store A (S.canon ref))
    (follows : Follows σ (S.perform (.slice name len ref mode lo hi t e)) w a.store (Reached σ a.store A)
      ((S.perform (.slice name len ref mode lo hi t e)).canon name)) :
    TracksRun (S.perform (.slice name len ref mode lo hi t e)) w a.store (Reached σ a.store A)
      ((S.perform (.slice name len ref mode lo hi t e)).canon name) := by
  have parts := formed
  simp only [Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, isRef⟩, ends⟩, _⟩, _⟩, known⟩, each⟩ := parts
  have isLo : S.readsVal lo = true := List.all_eq_true.1 ends lo List.mem_cons_self
  have isHi : S.readsVal hi = true := List.all_eq_true.1 ends hi (List.mem_cons_of_mem _ List.mem_cons_self)
  have node : (S.perform (.slice name len ref mode lo hi t e)).node? name = some ⟨name, .val (.ref
      ((S.targetsOf S.nodes.length ref).filterMap (S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi)))), t⟩ :=
    RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  refine made_runs laws wf formed rfl cover taken output after (node?_mem node).1
    (sliceTarget_ok (wellFormed_iff.mp wf) isRef isLo isHi) follows ?_
  intro tg mem chosen run m es ks ty given refers
  obtain ⟨parent, listed, made⟩ := List.mem_filterMap.mp mem
  unfold State.sliceTarget at made
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
  have sliced := taken.2.2.1
  unfold sliceAt at sliced
  dsimp only at sliced
  split at sliced
  case h_2 => cases sliced
  next target base xs keys _ result =>
    obtain ⟨tc, _, result⟩ := Option.bind_eq_some_iff.mp result
    simp only [Bool.and_eq_true] at sliced
    obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj (given_run run (sameHeld_eq sliced.1.2) given)
    unfold runPartOf at result
    obtain ⟨g, content, result⟩ := Option.bind_eq_some_iff.mp result
    cases g with
    | owned => cases result
    | ref p zs =>
      dsimp only at result
      obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp result
      split at result
      case h_2 => cases result
      next sel =>
        cases Option.some.inj result
        cases selection_unkeyed sel
    | range b ys zs =>
      dsimp only at result
      split at result
      case h_2 => cases result
      split at result
      case h_2 => cases result
      obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨same, rfl, rfl⟩ := Held.range.inj (Option.some.inj result)
      obtain ⟨p, start⟩ := b
      have unkeyed : start = none := by
        cases start with
        | none => rfl
        | some n => exact absurd (congrArg RunBase.start same) (by simp [RunBase.advance])
      subst unkeyed
      obtain rfl : p = m := congrArg RunBase.toPlace same
      have canon := canon_of_has wf (has_of_isVal isRef)
      have known' : S.placesKnown (S.canon ref) = true := by
        unfold State.placesKnown
        rw [known_canon S _ canon]
        exact known
      have active : parent ∈ (S.targetsOf S.nodes.length (S.canon ref)).filter
          (RefTarget.selected u (evalAll σ u S)) := by
        rw [targetsOf_canon _ canon]
        exact List.mem_filter.mpr ⟨listed, chosen⟩
      have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each parent listed)).1
      unfold State.sliceFormed at ok
      have type : ∃ tr el, S.tyOf (S.canon ref) = some tr ∧ σ.referent tr = some el := by
        split at ok
        · exact ⟨_, _, sameTy_some laws (Bool.and_eq_true_iff.mp ok).2, refers⟩
        · obtain ⟨el, type, _⟩ := (Option.any_eq_true _ _).mp ok
          obtain ⟨tr, type, ref⟩ := Option.bind_eq_some_iff.mp type
          exact ⟨_, _, type, ref⟩
      obtain ⟨tr, el, type, ref⟩ := type
      exact old.run (a := a) _ _ _ _ _ content type ref known' parent active

end Kernel.DescribeProof.HeldReferences
