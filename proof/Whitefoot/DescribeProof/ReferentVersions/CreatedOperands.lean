import Whitefoot.DescribeProof.ReferentVersions.OperandSelection
import Whitefoot.DescribeProof.HeldReferences.Named

/-! # References formed while evaluating arguments (#2263)

A reference used to make another reference supplies its selected target.
Only the selection and its offsets are needed. The store may subsequently
change before the call. -/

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

theorem ChosenOperand.source (chosen : ChosenOperand S u (S.canon ref)) (wf : WF S)
    (reads : S.readsVal ref = true) {h : Held} (content : contentIn (evalAll σ u S) (S.canon ref) = some h) :
    ∃ tg ∈ S.targetsOf S.nodes.length ref,
      (S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll σ u S)) = [tg] ∧
      OperandTarget S u tg h := by
  obtain ⟨tg, one, target⟩ := chosen h content
  rw [targetsOf_canon _ (canon_of_has wf.wellFormed (has_of_isVal reads))] at one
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
  exact ⟨parent.captured laws plain ordinary atBase parts.verTy value, parent⟩

theorem ChosenOperand.made (laws : StateLaws σ) (wf : WF S) {act : Act σ}
    (formed : act.formedIn S = true) (quiet : act.quiet = true)
    (output : ActOutput S act u w) (took : w.took = u.took) (place : w.place = u.place)
    {ts : List RefTarget} (node : (⟨name, .val (.ref ts), t⟩ : SNode σ) ∈ (S.perform act).nodes)
    (ok : ∀ x ∈ ts, TargetOk S x) {tg : RefTarget}
    (one : ts.filter (RefTarget.selected u (evalAll σ u S)) = [tg])
    (target : ∀ h, tg.given σ u (evalAll σ u S) S.tyOf name = some h → OperandTarget S u tg h) :
    ChosenOperand (S.perform act) w name := by
  obtain ⟨q, wt⟩ := perform_quiet laws wf act formed quiet
  have isVal : (S.perform act).isVal name = true :=
    isVal_iff.2 ⟨_, _, node?_of_mem (wf_parts wt.wellFormed).1 node, rfl⟩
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

theorem ChosenOperand.formRange (laws : StateLaws σ) (wf : WF S) {sel : Capture}
    (formed : (Act.formRange name len root path t sel e : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b (.formRange name len root path t sel e))
    (output : ActOutput S (.formRange name len root path t sel e) u w)
    (took : w.took = u.took) (place : w.place = u.place)
    (parent : ∀ mode l r x, sel = .interval mode l r (some x) → ChosenOperand S u (S.canon x)) :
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
    rfl fun h value => OperandTarget.of_given laws cover hr ?_ value ?_
  · rw [List.mem_singleton.mp hx]
    exact rootTarget_ok wf hr sub ops
  · intro m
    cases sel <;> first | (cases selOk; done) | (intro eq; cases eq)
  intro d formal mode
  change S.formal? root = some d at formal
  refine ⟨projection_none formal mode, ?_⟩
  intro base ty atBase type x cap
  change (sel.canonical S.canon).parent? = some x at cap
  cases sel with
  | interval m l r par =>
    cases par with
    | none => cases cap
    | some y =>
      cases Option.some.inj cap
      dsimp only at selOk
      simp only [Bool.and_eq_true] at selOk
      have isRef : S.readsVal y = true := List.all_eq_true.mp ops y (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨_, _, _, _, _, _, _, _, content, _⟩ :=
        selectionAt_run (memo := evalAll σ u S) laws cells (fun none_ => by cases none_) selection
      obtain ⟨tg, mem, _, old⟩ := (parent m l r y rfl).source wf isRef content
      have listed := List.all_eq_true.mp selOk.2 tg mem
      simp only [Bool.and_eq_true, beq_iff_eq] at listed
      obtain ⟨⟨sameRoot, samePath⟩, _⟩ := listed
      have fields := ((old.fields d (by rw [sameRoot]; exact formal) mode).2 base ty
        (by rw [sameRoot]; exact atBase) (by rw [sameRoot]; exact type)).1
      rw [samePath, ← content] at fields
      exact fields
  | element => cases selOk
  | _ => cases cap

theorem ChosenOperand.slice (laws : StateLaws σ) (wf : WF S) {mode : RangeMode}
    (formed : (Act.slice name len ref mode lo hi t e : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b (.slice name len ref mode lo hi t e))
    (output : ActOutput S (.slice name len ref mode lo hi t e) u w)
    (took : w.took = u.took) (place : w.place = u.place) (parent : ChosenOperand S u (S.canon ref)) :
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
  obtain ⟨tg, mem, one, old⟩ := parent.source wf isRef content
  obtain ⟨ver, hr⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each tg mem)).2
  have changed : ∀ x ∈ S.targetsOf S.nodes.length ref, ∀ y,
      S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi) x = some y →
      y.selected u (evalAll σ u S) = x.selected u (evalAll σ u S) := by
    intro x _ y e
    unfold State.sliceTarget at e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    rfl
  have isSlice : S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi) tg = some { tg with
      ver, capture := .interval mode (S.canon lo) (S.canon hi) (some (S.canon ref)), projection := S.projectionOf tg.root } := by
    unfold State.sliceTarget
    rw [hr]
    rfl
  have node : (S.perform (.slice name len ref mode lo hi t e)).node? name = some ⟨name, .val (.ref
      ((S.targetsOf S.nodes.length ref).filterMap (S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi)))), t⟩ :=
    DescribeProof.RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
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
    exact ((old.fields d formal mode).2 base ty atBase type).2 x (by rw [eq]; exact cap)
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
    (took : w.took = u.took) (place : w.place = u.place) (parent : ChosenOperand S u (S.canon ref)) :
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
  obtain ⟨_, nodes, _, _, _, _, _, selectors, _⟩ := id taken
  obtain ⟨new, present⟩ := Option.isSome_iff_exists.mp (nodes _ node (fresh_name fresh).new).1
  change contentIn (evalAll σ u (S.perform (.refPart name ref path t))) name = some new at present
  rw [present, Option.map_some] at selectors
  obtain ⟨g, content, _⟩ := Option.map_eq_some_iff.mp selectors.symm
  obtain ⟨tg, mem, one, old⟩ := parent.source wf isRef content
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
