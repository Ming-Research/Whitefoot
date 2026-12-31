module

public import Whitefoot.DescribeProof.ReferentVersions.OperandSelection
public import Whitefoot.DescribeProof.HeldReferences.Named
public import Whitefoot.DescribeProof.ReferentVersions.Entry

/-! # References formed while evaluating arguments (#2263)

A reference used to make another reference supplies its selected target.
Only the selection and its offsets are needed. The store may subsequently
change before the call. -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs ClauseReads
  DescribeProof.HeldReferences DescribeProof.ReferencesSelect

variable {σ : StateSetting} {S : State σ} {u w : SValuation} {a b : ArrivalAt σ}
  {name root ref len lo hi : String} {path : SPath} {t : σ.Ty} {e : Term}

/-- A new reference has exactly one selected alternative whenever present. -/
def ChosenOperand (S : State σ) (u : SValuation) (x : String) : Prop :=
  ∀ h, contentIn (evalAll σ u S) x = some h →
    ∃ tg, (S.targetsOf S.nodes.length x).filter (RefTarget.selected u (evalAll σ u S)) = [tg] ∧
      OperandTarget S u tg h

theorem ChosenOperand.atName (chosen : ChosenOperand S u name) : OperandAt S u name :=
  fun h content => .inr (chosen h content)

theorem OperandAt.source (chosen : OperandAt S u (S.canon ref)) (wf : WF S)
    (reads : S.readsVal ref = true) {h : Held} (content : contentIn (evalAll σ u S) (S.canon ref) = some h) :
    ((S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll σ u S)) ≠ []) →
    ∃ tg ∈ S.targetsOf S.nodes.length ref,
      (S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll σ u S)) = [tg] ∧
      OperandTarget S u tg h := by
  intro live
  have result := chosen h content
  dsimp only at result
  rw [targetsOf_canon _ (canon_of_has wf.wellFormed (has_of_isVal reads))] at result
  obtain ⟨tg, one, target⟩ := result.resolve_left live
  refine ⟨tg, ?_, one, target⟩
  exact (List.mem_filter.mp (by rw [one]; exact List.mem_cons_self :
    tg ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll σ u S)))).1

theorem OperandTarget.of_given {tg : RefTarget} {h : Held} (laws : StateLaws σ)
    (cover : CoversUnder σ S a u) (hr : S.rootVer tg.root = some tg.ver)
    (ordinary : ∀ m, tg.capture ≠ .formal m)
    (value : tg.given σ u (evalAll σ u S) S.tyOf name = some h)
    (before : ∀ d, S.formal? tg.root = some d → d.mode = none →
      tg.projection = none ∧ ∀ base ty, u.place tg.root = some base →
        S.tyOf (entryVerName tg.root) = some ty → ParentFields σ ty tg base (evalAll σ u S)) :
    OperandTarget S u tg h := by
  refine ⟨?_, ?_⟩
  · rintro p ks rfl
    exact given_not_run value
  intro d formal mode
  obtain ⟨plain, parents⟩ := before d formal mode
  refine ⟨plain, ?_⟩
  intro base ty atBase type
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 _ (mem_of_lookup _ hr)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨_, _, parts⟩ := Iterations.formalParts_of laws agree
  cases Option.some.inj (parts.entryTy.symm.trans type)
  have parent := parents _ _ atBase parts.entryTy
  exact ⟨parent.captured laws plain ordinary atBase parts.verTy value, fun _ => parent⟩

theorem ChosenOperand.made (laws : StateLaws σ) (wf : WF S) {act : Act σ}
    (formed : act.formedIn S = true) (quiet : act.quiet = true)
    (output : ActOutput S act u w) (took : w.took = u.took) (place : w.place = u.place)
    {ts : List RefTarget} (node : (⟨name, .val (.ref ts), t⟩ : SNode σ) ∈ (S.perform act).nodes)
    (ok : ∀ x ∈ ts, TargetOk S x) {tg : RefTarget}
    (one : ts.filter (RefTarget.selected u (evalAll σ u S)) = [tg])
    (target : ∀ h, tg.given σ u (evalAll σ u S) S.tyOf name = some h → OperandTarget S u tg h) :
    (S.perform act).has name = true ∧
    ChosenOperand (S.perform act) w name := by
  obtain ⟨q, wt⟩ := perform_quiet laws wf act formed quiet
  have isVal : (S.perform act).isVal name = true :=
    isVal_iff.2 ⟨_, _, node?_of_mem (wf_parts wt.wellFormed).1 node, rfl⟩
  refine ⟨has_of_isVal isVal, ?_⟩
  intro h content
  have given := given_of_node wf.wellFormed wt.wellFormed q.adds.nodes node (output.2 name isVal).symm ok one content
  have okt := ok tg (List.mem_filter.mp (by rw [one]; exact List.mem_cons_self : tg ∈ ts.filter _)).1
  refine ⟨tg, ?_, (target h given).move wf wf wt (fun _ mem => mem) q.adds.nodes rfl q.known
    output.1 okt (fun _ _ => congrFun place _)⟩
  have targets : (S.perform act).targetsOf (S.perform act).nodes.length name = ts :=
    ReadKey.targetsOf_node wt.wellFormed node
  rw [targets]
  exact (List.filter_congr fun x hx => selected_alike wf.wellFormed wf.wellFormed wt.wellFormed
    (fun _ mem => mem) q.adds.nodes output.1 took (ok x hx)).trans one

theorem ChosenOperand.form (laws : StateLaws σ) (wf : WF S) {extent : Option Term}
    (formed : (Act.form name root path t extent : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (output : ActOutput S (.form name root path t extent) u w)
    (took : w.took = u.took) (place : w.place = u.place) :
    (S.perform (.form name root path t extent)).has name = true ∧
    ChosenOperand (S.perform (.form name root path t extent)) w name := by
  have tests := formed
  simp only [Act.formedIn, Bool.and_eq_true] at tests
  obtain ⟨⟨fresh, pathOk⟩, reads, _⟩ := tests
  obtain ⟨sub, ver, _, _, _, _, _, hr, _⟩ := referencePath_spec pathOk
  have added := formRef_added laws wf (fresh_name fresh) pathOk (extent := extent) (fun e eq => by
    subst eq
    exact termReads_ok reads) hr
  have node := added.2.1.adds.nodes _ (by
    rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
    exact List.mem_cons_self : (⟨name, .val (.ref [⟨[], root, ver, path.canonical S.canon, .plain,
      S.projectionOf root, none, false, false⟩]), t⟩ : SNode σ) ∈ _)
  refine made laws wf formed rfl output took place node (fun x hx => ?_)
    (tg := ⟨[], root, ver, path.canonical S.canon, .plain, S.projectionOf root, none, false, false⟩)
    rfl fun h value => OperandTarget.of_given laws cover hr (fun _ => nofun) value ?_
  · rw [List.mem_singleton.mp hx]
    exact rootTarget_ok (selector := .plain) wf hr sub rfl
  intro d formal mode
  change S.formal? root = some d at formal
  exact ⟨by simp [State.projectionOf, formal, mode, guard], fun _ _ _ _ _ => nofun⟩


private theorem projection_none {d : FormalReads} (formal : S.formal? root = some d)
    (mode : d.mode = none) : S.projectionOf root = none := by
  simp [State.projectionOf, formal, mode, guard]

/-- The names of the parameters are distinct from the synthetic roots
in the entry list. This property only depends on the list of formals. -/
def PlainParameters (S : State σ) : Prop :=
  ∀ r d, S.formal? r = some d → S.formal? d.parameter = none

theorem PlainParameters.move {T : State σ} (plain : PlainParameters S) (wf : WF S) (wt : WF T)
    (known : T.known = S.known) : PlainParameters T := by
  intro r d formal
  rw [JoinCovered.formal_same wf.wellFormed wt.wellFormed known] at formal ⊢
  exact plain r d formal

private theorem range_fields (laws : StateLaws σ) (plain : PlainParameters S)
    (cover : CoversUnder σ S a u) {tg : RefTarget} {source g : Held} {p z : Place}
    (hr : S.rootVer tg.root = some tg.ver) (kept : S.passedKept tg.root = true)
    (atRoot : a.place tg.root = some p) (hs : rootSource S a tg.root = some source)
    (hb : runBase σ S u a tg.ver p source tg.path = some z)
    (capturedAt : captureTyped σ t tg.capture.mode? a.store z g = true)
    (run : tg.capture.isRun = true) (proj : tg.projection = S.projectionOf tg.root) :
    OperandTarget S u tg g := by
  obtain ⟨b, es, keys, rfl⟩ : ∃ b es keys, g = .range b es keys := by
    cases g with
    | owned => cases capturedAt
    | range => exact ⟨_, _, _, rfl⟩
    | ref =>
      simp only [captureTyped, Bool.and_eq_true] at capturedAt
      unfold Capture.isRun at run
      rw [Option.isNone_iff_eq_none.mp capturedAt.1.1] at run
      cases run
  simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at capturedAt
  obtain ⟨⟨⟨⟨_, eq⟩, _⟩, _⟩, all⟩ := capturedAt
  subst z
  obtain ⟨_, _, each⟩ := (Option.any_eq_true _ _).mp all
  refine ⟨fun _ _ => nofun, ?_⟩
  intro d formal mode
  have noProj := proj.trans (projection_none formal mode)
  refine ⟨noProj, ?_⟩
  intro base ty atBase type
  refine ⟨?_, fun single => by rw [single] at run; cases run⟩
  have baseEq := Option.some.inj (atRoot.symm.trans ((congrFun cover.2.1 _).symm.trans atBase))
  subst base
  obtain ⟨p0, placed, agree⟩ := cover.2.2.2.1 _ (mem_of_lookup _ hr)
  dsimp only at placed agree
  have placeEq := Option.some.inj (placed.symm.trans atRoot)
  subst p
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c, entryType, parts⟩ := Iterations.formalParts_of laws agree
  have typeEq := Option.some.inj (parts.entryTy.symm.trans type)
  subst ty
  simp only [State.passedKept, formal, Option.all_some, beq_iff_eq] at kept
  have saved := captured laws cover formal hr ⟨⟨_, mem_of_lookup _ kept⟩, plain _ _ formal⟩ parts.capture
  unfold rootSource at hs
  rw [formal] at hs
  obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hs
  have sourceEq := Option.some.inj (saved.symm.trans hs)
  subst source
  have typed := parts.held
  obtain ⟨ks, rfl⟩ : ∃ ks, c = .ref p0 ks := by
    cases c with
    | owned => cases typed
    | range => simp [captureTyped, mode] at typed
    | ref q ks =>
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
      exact ⟨ks, by rw [typed.1.2]⟩
  have fields : FieldsAt σ entryType tg.path p0 b.toPlace := by
    unfold runBase at hb
    rw [parts.verTy] at hb
    split at hb
    · next empty =>
      rw [List.isEmpty_iff.mp empty, ← Option.some.inj hb]
      exact ⟨ov_covers_refl _, .nil⟩
    · obtain ⟨_, _, past⟩ := selected_past laws (t := tg) (parent := none) (p := p0) (ty := entryType) (S := a.store)
        (idx := contentIndex (evalAll σ u S)) (b := b.toPlace) (source := .ref p0 ks)
        (.inl ⟨noProj, ks, rfl⟩) (by simpa only [Option.bind_some] using hb)
      have found := past []
      rw [List.append_nil] at found
      exact FieldsAt.past noProj found
  intro h same y mem
  cases Option.some.inj same
  exact fields.below (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each y mem)).1

theorem ChosenOperand.formRange (laws : StateLaws σ) (wf : WF S) {sel : Capture}
    (formed : (Act.formRange name len root path t sel e : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b (.formRange name len root path t sel e))
    (output : ActOutput S (.formRange name len root path t sel e) u w)
    (took : w.took = u.took) (place : w.place = u.place)
    (plain : PlainParameters S) :
    (S.perform (.formRange name len root path t sel e)).has name = true ∧
    ChosenOperand (S.perform (.formRange name len root path t sel e)) w name := by
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, rangeOk⟩, ops⟩, _⟩, kept, selOk⟩ := formed'
  have sub : path.subscripts.all S.readsVal = true := by
    unfold State.referenceRange at rangeOk
    rw [Bool.and_eq_true] at rangeOk
    exact rangeOk.1
  obtain ⟨_, _, ranged, slots, counted⟩ := id taken
  obtain ⟨tc, ver, bt, p, source, b0, g, cells, hr, hbt, at_, hs, hb, selection, own, target, el, refers, _, captured⟩ :=
    rangeAt_parts ranged
  have node : (S.perform (.formRange name len root path t sel e)).node? name = some ⟨name, .val (.ref
      [⟨[], root, ver, path.canonical S.canon, sel.canonical S.canon, S.projectionOf root, none, false, false⟩]), t⟩ := by
    show (S.formRange name len root path t sel (S.canonTerm e)).node? name = _
    unfold State.formRange
    rw [hr]
    exact DescribeProof.RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  refine made laws wf formed rfl output took place (node?_mem node).1 (fun x hx => ?_)
    (tg := ⟨[], root, ver, path.canonical S.canon, sel.canonical S.canon, S.projectionOf root, none, false, false⟩)
    rfl fun h value => ?_
  · rw [List.mem_singleton.mp hx]
    exact rootTarget_ok wf hr sub ops
  have run : (sel.canonical S.canon).isRun = true := by
    cases sel <;> first | (cases selOk; done) | rfl
  obtain rfl := given_run run own value
  exact range_fields laws plain cover hr kept at_ hs hb captured run rfl

/-- The map supplies the selected target. The key set contributes
support, but does not replace the map as the root of the entries. -/
theorem ChosenOperand.entries (laws : StateLaws σ) (wf : WF S) {map set : String}
    (formed : (Act.entries name len map set t e : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b (.entries name len map set t e))
    (output : ActOutput S (.entries name len map set t e) u w)
    (took : w.took = u.took) (place : w.place = u.place) (parent : S.readsVal map = true →
      S.placesKnown map = true → ((S.tyOf (S.canon map)).bind σ.referent).isSome = true →
      OperandAt S u (S.canon map)) :
    (S.perform (.entries name len map set t e)).has name = true ∧
    ChosenOperand (S.perform (.entries name len map set t e)) w name := by
  have form := formed
  simp only [Act.formedIn, Bool.and_eq_true] at form
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, hmap⟩, hset⟩, _⟩, _⟩, known⟩, _, types⟩, each⟩ := form
  unfold State.entriesFormed at types
  obtain ⟨_, _, types⟩ := (Option.any_eq_true _ _).mp types
  obtain ⟨_, eq, _⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp types).2
  have parent := parent hmap known (by rw [eq]; rfl)
  obtain ⟨_, _, _, _, _, _, _, content, _⟩ := mapEntriesAt_parts taken.2.2
  have changed : ∀ x ∈ S.targetsOf S.nodes.length map, ∀ y,
      S.entriesTarget (S.canon map) (S.canon set) x = some y →
      y.selected u (evalAll σ u S) = x.selected u (evalAll σ u S) := by
    intro x _ y eq
    unfold State.entriesTarget at eq
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    rfl
  have node : (S.perform (.entries name len map set t e)).node? name = some ⟨name, .val (.ref
      ((S.targetsOf S.nodes.length map).filterMap (S.entriesTarget (S.canon map) (S.canon set)))), t⟩ :=
    DescribeProof.RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  have ok : ∀ x ∈ (S.targetsOf S.nodes.length map).filterMap
      (S.entriesTarget (S.canon map) (S.canon set)), TargetOk S x := by
    intro x hu
    obtain ⟨t, ht, hm⟩ := List.mem_filterMap.1 hu
    unfold State.entriesTarget at hm
    obtain ⟨ver, hv, rfl⟩ := Option.map_eq_some_iff.1 hm
    have ho := targetsOf_ok wf S.nodes.length map t ht
    refine ⟨has_of_isVer (root_isVer wf hv), ho.path, fun y hy => ?_⟩
    have hy' : y ∈ (([S.canon set] ++ [S.canon map]) ++ (S.projectionOf t.root).toList) ++ choiceReads t.choice := hy
    rcases List.mem_append.1 hy' with hy' | hy'
    · rcases List.mem_append.1 hy' with ys | proj
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ys
        rcases ys with rfl | rfl
        · exact has_of_isVal hset
        · exact has_of_isVal hmap
      · exact has_of_isVal (projectionOf_isVal wf (Option.mem_toList.1 proj))
    · exact ho.operands y (List.mem_append_right _ hy')
  have live : (S.targetsOf S.nodes.length map).filter (RefTarget.selected u (evalAll σ u S)) ≠ [] := by
    intro empty
    have member := (node?_mem node).1
    obtain ⟨q, wt⟩ := perform_quiet laws wf _ formed rfl
    obtain ⟨value, present⟩ := Option.isSome_iff_exists.mp (taken.2.1 _ member (fresh_name fresh).new).1
    have given := val_content wt.wellFormed member rfl present
    unfold nodeContent at given
    dsimp only at given
    rw [← List.head?_filter, List.filter_congr fun x hx =>
      selected_alike (u := u) (w := u) wf.wellFormed wf.wellFormed wt.wellFormed (fun _ h => h) q.adds.nodes
        (fun _ _ => rfl) rfl (ok x hx), filter_changed changed, empty] at given
    cases given
  obtain ⟨tg, mem, one, old⟩ := parent.source wf hmap content live
  obtain ⟨ver, hr⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each tg mem)).2
  have part : S.entriesTarget (S.canon map) (S.canon set) tg = some { tg with
      ver, capture := .entries (S.canon map) (S.canon set), projection := S.projectionOf tg.root } := by
    unfold State.entriesTarget
    rw [hr]
    rfl
  refine made laws wf formed rfl output took place (node?_mem node).1 ok
    (tg := { tg with ver, capture := .entries (S.canon map) (S.canon set), projection := S.projectionOf tg.root }) ?_
    fun h value => OperandTarget.of_given laws cover hr (fun _ => nofun) value ?_
  · rw [filter_changed changed, one, List.filterMap_cons_some part]
    rfl
  intro d formal ordinary
  refine ⟨projection_none formal ordinary, ?_⟩
  intro base ty atBase type x cap
  cases Option.some.inj cap
  rw [content]
  exact ((old.fields d formal ordinary).2 base ty atBase type).1

theorem ChosenOperand.slice (laws : StateLaws σ) (wf : WF S) {mode : RangeMode}
    (formed : (Act.slice name len ref mode lo hi t e : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b (.slice name len ref mode lo hi t e))
    (output : ActOutput S (.slice name len ref mode lo hi t e) u w)
    (took : w.took = u.took) (place : w.place = u.place) (parent : S.readsVal ref = true →
      S.placesKnown ref = true → ((S.tyOf (S.canon ref)).bind σ.referent).isSome = true →
      OperandAt S u (S.canon ref)) :
    (S.perform (.slice name len ref mode lo hi t e)).has name = true ∧
    ChosenOperand (S.perform (.slice name len ref mode lo hi t e)) w name := by
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, isRef⟩, ends⟩, _⟩, some_⟩, known⟩, each⟩ := formed'
  have isLo : S.readsVal lo = true := List.all_eq_true.1 ends lo List.mem_cons_self
  have isHi : S.readsVal hi = true := List.all_eq_true.1 ends hi (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_, _, sliced, slots⟩ := id taken
  obtain ⟨target, tc, b0, es, ks, refers, cells, run, apart, own⟩ : ∃ target tc b0 es ks, σ.referent t = some target ∧
      σ.rangeCells = some tc ∧ runPartOf tc a.store ((S.tyOf (S.canon ref)).bind σ.referent) mode
        (contentIn (evalAll σ u S)) (S.canon ref) (S.canon lo) (S.canon hi) = some (.range b0 es ks) ∧
      placesApart es = true ∧ u.own name = some (.range b0 es ks) := by
    unfold sliceAt at sliced
    dsimp only at sliced
    split at sliced
    · next target b0 es ks refers run =>
      obtain ⟨tc, cells, run⟩ := Option.bind_eq_some_iff.1 run
      simp only [Bool.and_eq_true] at sliced
      have captured := sliced.1.1.2
      simp only [captureTyped, Bool.and_eq_true] at captured
      exact ⟨target, tc, b0, es, ks, refers, cells, run, captured.1.1.2, sameHeld_eq sliced.1.2⟩
    · cases sliced
  obtain ⟨b1, es1, ks1, l, h1, eqRun, _, _, _, _, from_⟩ := runPartOf_parts laws cells run
  obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj eqRun
  obtain ⟨g, content⟩ : ∃ g, contentIn (evalAll σ u S) (S.canon ref) = some g := by
    rcases from_ with ⟨_, content, _⟩ | ⟨content, _⟩ <;> exact ⟨_, content⟩
  have changed : ∀ x ∈ S.targetsOf S.nodes.length ref, ∀ y,
      S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi) x = some y →
      y.selected u (evalAll σ u S) = x.selected u (evalAll σ u S) := by
    intro x _ y e
    unfold State.sliceTarget at e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    rfl
  have node : (S.perform (.slice name len ref mode lo hi t e)).node? name = some ⟨name, .val (.ref
      ((S.targetsOf S.nodes.length ref).filterMap (S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi)))), t⟩ :=
    DescribeProof.RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  have live : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll σ u S)) ≠ [] := by
    intro empty
    have member := (node?_mem node).1
    obtain ⟨q, wt⟩ := perform_quiet laws wf _ formed (by rfl)
    obtain ⟨value, present⟩ := Option.isSome_iff_exists.mp (taken.2.1 _ member (fresh_name fresh).new).1
    have given := val_content wt.wellFormed member rfl present
    unfold nodeContent at given
    dsimp only at given
    have ok := sliceTarget_ok (mode := mode) wf isRef isLo isHi
    rw [← List.head?_filter, List.filter_congr fun x hx =>
      selected_alike (u := u) (w := u) wf.wellFormed wf.wellFormed wt.wellFormed (fun _ h => h) q.adds.nodes
        (fun _ _ => rfl) rfl (ok x hx), filter_changed changed, empty] at given
    cases given
  have parent := parent isRef known (by
    cases list : S.targetsOf S.nodes.length ref with
    | nil => rw [list] at some_; cases some_
    | cons x rest =>
      have mem : x ∈ S.targetsOf S.nodes.length ref := by rw [list]; exact List.mem_cons_self
      have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each x mem)).1
      unfold State.sliceFormed at ok
      split at ok
      · rw [sameTy_some laws (Bool.and_eq_true_iff.mp ok).2, Option.bind_some, refers]
        rfl
      · obtain ⟨_, eq, _⟩ := (Option.any_eq_true _ _).mp ok
        rw [eq]
        rfl)
  obtain ⟨tg, mem, one, old⟩ := parent.source wf isRef content live
  obtain ⟨ver, hr⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each tg mem)).2
  have isSlice : S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi) tg = some { tg with
      ver, capture := .interval mode (S.canon lo) (S.canon hi) (some (S.canon ref)), projection := S.projectionOf tg.root } := by
    unfold State.sliceTarget
    rw [hr]
    rfl
  refine made laws wf formed rfl output took place (node?_mem node).1 (sliceTarget_ok wf isRef isLo isHi)
    (tg := { tg with
      ver, capture := .interval mode (S.canon lo) (S.canon hi) (some (S.canon ref)),
      projection := S.projectionOf tg.root }) ?_
    fun h value => OperandTarget.of_given laws cover hr (fun _ => nofun) value ?_
  · rw [filter_changed changed, one, List.filterMap_cons_some isSlice]
    rfl
  intro d formal ordinary
  refine ⟨projection_none formal ordinary, ?_⟩
  intro base ty atBase type x cap
  cases Option.some.inj cap
  rw [content]
  exact ((old.fields d formal ordinary).2 base ty atBase type).1

theorem OperandTarget.part {tg part : RefTarget} {h g : Held}
    (old : OperandTarget S u tg g) (laws : StateLaws σ) (cover : CoversUnder σ S a u)
    (content : contentIn (evalAll σ u S) ref = some g) (isPart : S.partTarget ref path tg = some part)
    (value : part.given σ u (evalAll σ u S) S.tyOf name = some h) : OperandTarget S u part h := by
  unfold State.partTarget at isPart
  obtain ⟨ver, hr, rfl⟩ := Option.map_eq_some_iff.mp isPart
  revert value
  split
  · next eq =>
    intro value
    refine OperandTarget.of_given laws cover hr ?_ value ?_
    · intro m
      change tg.capture ≠ .formal m
      rw [eq]
      nofun
    intro d formal mode
    refine ⟨(old.fields d formal mode).1, ?_⟩
    intro base ty atBase type x cap
    change tg.capture.parent? = some x at cap
    rw [eq] at cap
    cases cap
  · next parent below eq =>
    intro value
    refine OperandTarget.of_given laws cover hr (fun _ => nofun) value ?_
    intro d formal mode
    refine ⟨(old.fields d formal mode).1, ?_⟩
    intro base ty atBase type x cap
    exact ((old.fields d formal mode).2 base ty atBase type).2 (by rw [eq]; rfl) x (by rw [eq]; exact cap)
  · intro value
    refine OperandTarget.of_given laws cover hr (fun _ => nofun) value ?_
    intro d formal mode
    refine ⟨projection_none formal mode, ?_⟩
    intro base ty atBase type x cap
    cases Option.some.inj cap
    rw [content]
    exact ((old.fields d formal mode).2 base ty atBase type).1

theorem ChosenOperand.refPart (laws : StateLaws σ) (wf : WF S)
    (formed : (Act.refPart name ref path t : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b (.refPart name ref path t))
    (output : ActOutput S (.refPart name ref path t) u w)
    (took : w.took = u.took) (place : w.place = u.place) (parent : S.readsVal ref = true →
      S.placesKnown ref = true → ((S.tyOf (S.canon ref)).bind σ.referent).isSome = true →
      OperandAt S u (S.canon ref)) :
    (S.perform (.refPart name ref path t)).has name = true ∧
    ChosenOperand (S.perform (.refPart name ref path t)) w name := by
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨fresh, isRef⟩, sub⟩, _⟩, known⟩, each⟩ := formed'
  have node : (⟨name, .val (.ref ((S.targetsOf S.nodes.length ref).filterMap
      (S.partTarget (S.canon ref) (path.canonical S.canon)))), t⟩ : SNode σ) ∈ (S.perform (.refPart name ref path t)).nodes := by
    show _ ∈ (S.addValue name (.ref ((S.targetsOf S.nodes.length ref).filterMap
      (S.partTarget (S.canon ref) (path.canonical S.canon)))) t).nodes
    rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
    exact List.mem_cons_self
  obtain ⟨_, nodes, _, _, _, selected, found, selectors, _⟩ := id taken
  obtain ⟨new, present⟩ := Option.isSome_iff_exists.mp (nodes _ node (fresh_name fresh).new).1
  change contentIn (evalAll σ u (S.perform (.refPart name ref path t))) name = some new at present
  rw [present, Option.map_some] at selectors
  obtain ⟨g, content, _⟩ := Option.map_eq_some_iff.mp selectors.symm
  have parent := parent isRef known (by
    unfold throughReadPlace at found
    rcases orElse_cases found with eq | eq
    · obtain ⟨_, _, _, _, typed, refers, _⟩ := through_parts eq
      rw [typed, Option.bind_some, refers]
      rfl
    · dsimp only at eq
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨_, typed, _⟩ := Option.bind_eq_some_iff.mp eq
      rw [typed]
      rfl)
  obtain ⟨tg, mem, one, old⟩ := parent.source wf isRef content (by rw [selected]; simp)
  have formedOne := List.all_eq_true.mp each tg mem
  rw [Bool.and_eq_true] at formedOne
  -- The part is formed of the path as written, and the state keeps the path's canonical names.
  obtain ⟨raw, isRaw, placed⟩ := (Option.any_eq_true _ _).1 formedOne.2
  unfold State.partTarget at isRaw
  obtain ⟨_, hrRaw, eqRaw⟩ := Option.map_eq_some_iff.1 isRaw
  obtain ⟨part, isPart⟩ : ∃ part, S.partTarget (S.canon ref) (path.canonical S.canon) tg = some part := by
    unfold State.partTarget
    rw [hrRaw]
    exact ⟨_, rfl⟩
  have changed : ∀ x ∈ S.targetsOf S.nodes.length ref, ∀ y, S.partTarget (S.canon ref) (path.canonical S.canon) x = some y →
      y.selected u (evalAll σ u S) = x.selected u (evalAll σ u S) := by
    intro x _ y e
    unfold State.partTarget at e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    split <;> rfl
  refine made laws wf formed rfl output took place node (partTarget_ok wf isRef sub) (tg := part) ?_
    fun _ value => old.part laws cover content isPart value
  rw [filter_changed changed, one, List.filterMap_cons_some isPart]
  rfl

end Kernel.ReferentVersions
