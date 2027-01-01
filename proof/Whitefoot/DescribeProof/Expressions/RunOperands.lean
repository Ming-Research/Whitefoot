module

public import Whitefoot.DescribeProof.HeldReferences.Named
public import Whitefoot.DescribeProof.Expressions.RunOrigins
public import Whitefoot.DescribeProof.Expressions.PlacePremises
public import Whitefoot.DescribeProof.PassedParents
public import Whitefoot.DescribeProof.ReferentVersions.RunOperands

/-! # Parent operands at the formation cut (#2272)

A divided reference either has a valid holder at this cut or needs
paths from its earlier producer. Only the latter case needs a walk
back over the intervening acts.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend HeldReferences ReferentVersions

section Sources

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
  {ref : String} {t : RefTarget} {h : Held} {tr ty : σ.Ty}

/-- For a held source the holder itself is a spot. A different binding
with equal content cannot supply the target or the validity guard. -/
theorem RunOrigins.held (laws : StateLaws σ) (wf : st.WellFormed = true)
    (plain : PlainBindings st) (valid : PassedLive.ParentValid st a v ref)
    (holders : st.holdersOf ref ≠ []) (known : st.placesKnown ref = true)
    (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (typed : st.tyOf (st.canon ref) = some tr) (refers : σ.referent tr = some ty)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    {version : String} (current : st.rootVer t.root = some version) :
    RunOrigins st v a t.root h ty := by
  have canon := canon_of_has wf (has_of_tyOf typed)
  obtain ⟨⟨r, ver⟩, mem, p, place, live, _⟩ :=
    heldReferenceValid_source (PassedLive.holder_valid_of valid canon holders) holders
  obtain ⟨root, targets, places, types⟩ := holder_link_of_plain laws wf plain mem
  have value : contentIn (evalAll σ v st) ver = some h := by
    rcases (holder_kind mem).2 with ⟨n, node, kind⟩ | ⟨n, node, kind | ⟨old, kind⟩⟩
    · obtain ⟨among, named⟩ := node?_mem node
      rw [← named] at content
      have read := val_content wf among kind content
      unfold nodeContent at read
      rw [kind] at read
      exact read
    · obtain ⟨among, named⟩ := node?_mem node
      have read := node_content wf v among
      unfold evalNode nodeContent at read
      rw [kind] at read
      rw [← named]
      exact read.trans content
    · exact absurd kind (plain r ver n old _ root node)
  have selected := one
  rw [← targetsOf_canon _ canon, targets] at selected
  have knownVer : st.placesKnown ver = true := by
    rw [← places]
    unfold State.placesKnown
    rw [known_canon st _ canon]
    exact known
  have typeVer := types.symm.trans typed
  obtain ⟨base, type⟩ := tyOf_of_has (has_of_isVer (wf_rootVer wf _ (mem_of_lookup _ current)))
  refine ⟨version, base, current, type, ?_⟩
  intro x hx
  refine ⟨x, ?_, ledFrom_self _ _ _⟩
  unfold rootSpots
  apply List.mem_append_right
  refine List.mem_flatMap.2 ⟨(r, ver), root, ?_⟩
  change a.place r = some p at place
  simp [value, typeVer, refers, selected, place, live, knownVer, hx]

/-- Even when its input is a range, a part node returns a single
reference. In particular it cannot supply the subrange case of slice. -/
theorem RunOrigins.part_not_range (laws : StateLaws σ) (wf : st.WellFormed = true)
    {name : String} {path : SPath} {b es ks}
    (formed : (Act.refPart name ref path tr).formedIn st = true)
    (value : let T := st.perform (.refPart name ref path tr)
             contentIn (evalAll σ v T) (T.canon name) = some (.range b es ks)) : False := by
  have source := (KnownReferents.FixedSource.part formed).1
  have well := (RootTypes.perform_wf laws (wellFormed_iff.mp wf) formed).wellFormed
  dsimp only at value
  rw [source.canon] at value
  have result := val_content well (node?_mem source.node).1 rfl value
  unfold nodeContent at result
  dsimp only at result
  split at result
  · next t found =>
    refine KnownReferents.projection_not_range (st := st.perform (.refPart name ref path tr)) ?_ result
    obtain ⟨parent, _, made⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some found)
    unfold State.partTarget at made
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
    cases cap : parent.capture with
    | plain => exact .inl rfl
    | _ => exact .inr ⟨_, _, rfl⟩
  · cases result

open StateProof.ValueActs in
theorem RunOrigins.projected_part (laws : StateLaws σ) (wf : st.WellFormed = true)
    {name : String} {path : SPath}
    (formed : (Act.refPart name ref path tr).formedIn st = true)
    (ordinary : PartOrdinary st ref path)
    {c : ArrivalAt σ} {inputs : SValuation → Prop} {w : SValuation}
    (fits : SelectedAt (st.perform (.refPart name ref path tr)) w ref (PartSourceFits st ref path tr))
    (made : FromAct st (.refPart name ref path tr) a c inputs w)
    (covered : CoversUnder σ (st.perform (.refPart name ref path tr)) c w)
    (content : let T := st.perform (.refPart name ref path tr)
               contentIn (evalAll σ w T) (T.canon name) = some h)
    (refers : σ.referent tr = some ty)
    (one : let T := st.perform (.refPart name ref path tr)
           (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll σ w T)) = [t])
    (earlier : ∀ u, inputs u → CoversUnder σ st a u → PassedLive.ParentValid st a u ref →
      st.placesKnown ref = true → ∀ parent : RefTarget, ∀ ver, st.rootVer parent.root = some ver →
      ∀ g rt base, contentIn (evalAll σ u st) (st.canon ref) = some g →
      st.tyOf (st.canon ref) = some rt → σ.referent rt = some base →
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected u (evalAll σ u st)) = [parent] →
      RunOrigins st u a parent.root g base) :
    RunOrigins (st.perform (.refPart name ref path tr)) w c t.root h ty := by
  let T := st.perform (.refPart name ref path tr)
  obtain ⟨u, batch, admitted, before, fresh, taken, output⟩ := made
  have sameArrival := HeldReferences.quiet_same rfl taken
  subst c
  let z := u.supply batch
  have supplied := coversUnder_supply batch fresh before
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl
  have after : Later st T z w := by
    refine ⟨wf, wellFormed_iff.2 well, q, ?_, output.1,
      covered.1.trans supplied.1.symm, covered.2.1.trans supplied.2.1.symm⟩
    intro y known
    unfold State.canon
    rw [FormsProof.act_names laws wf formed rfl known]
  have source := (KnownReferents.FixedSource.part formed).1
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨_, read⟩, sub⟩, _⟩, known⟩, each⟩ := formed
  have valid : PassedLive.ParentValid st a u ref :=
    PassedLive.parent_valid List.mem_cons_self fresh taken
  obtain ⟨_, _, _, parent, p, selected, found, _⟩ := id taken
  have mem : parent ∈ st.targetsOf st.nodes.length ref :=
    (List.mem_filter.1 (show parent ∈ (st.targetsOf st.nodes.length ref).filter
      (RefTarget.selected z (evalAll σ z st)) by rw [selected]; exact List.mem_cons_self)).1
  obtain ⟨writable, noLength⟩ := ordinary parent mem
  have canon := canon_of_has wf (has_of_isVal read)
  have through := readPlace_through canon writable noLength (fun isRun empty => by
    have starts := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 each parent mem)).1
    subst empty
    rw [isRun] at starts
    cases ty_ : (st.tyOf (st.canon ref)).bind σ.referent <;>
      simp [ty_, State.offsetHeld, State.startsAtOffset, StateSetting.entriesLength] at starts) found
  obtain ⟨g, rt, base, value, typed, refer, sel⟩ := HeldReferences.through_parts through
  have src : (st.tyOf (st.canon ref)).bind σ.referent = some base := by rw [typed, Option.bind_some, refer]
  obtain ⟨raw, isRaw, placed⟩ := (Option.any_eq_true _ _).1
    (Bool.and_eq_true_iff.1 (List.all_eq_true.1 each parent mem)).2
  unfold State.partTarget at isRaw
  obtain ⟨ver, current, eqRaw⟩ := Option.map_eq_some_iff.1 isRaw
  -- The producer walk ends before the fresh projection inputs are supplied.
  have prior : Later st st u z := .supply wf fresh
  have k : Known st ref := RootTypes.known_of_ty (st := st) (x := ref) typed
  have origin := (earlier u admitted before valid known parent ver current g rt base
    ((prior.content (has_of_isVal read)).symm.trans value) typed refer
    ((filter_later prior k (has_of_isVal read)).symm.trans selected)).later prior
  -- The same parent must supply the actual value and the output root.
  let f := st.partTarget (st.canon ref) (path.canonical st.canon)
  let ts := st.targetsOf st.nodes.length ref
  obtain ⟨part, isPart⟩ : ∃ part, f parent = some part := by
    unfold f State.partTarget
    rw [current]
    exact ⟨_, rfl⟩
  have filtered : ∀ v memo, ts.filter (RefTarget.selected v memo) = [parent] →
      (ts.filterMap f).filter (RefTarget.selected v memo) = [part] := by
    intro v memo eq
    have same : ∀ x ∈ ts, ∀ y, f x = some y →
        RefTarget.selected v memo y = RefTarget.selected v memo x := by
      intro x _ y hy
      unfold f State.partTarget at hy
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hy
      split <;> rfl
    rw [filter_changed same, eq, List.filterMap_cons_some isPart]
    rfl
  have kept := filter_later after k (has_of_isVal read)
  have fit := fits parent (kept.trans selected)
  unfold PartSourceFits at fit
  rw [targets_later after k (has_of_isVal read), selected] at kept
  change (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll σ w T)) = [t] at one
  rw [produced_targets after.after source.node, filtered w _ kept] at one
  have same : t = part := (List.cons.inj one).1.symm
  subst t
  change contentIn (evalAll σ w T) (T.canon name) = some h at content
  rw [source.canon] at content
  have val : T.isVal name = true := isVal_iff.2 ⟨_, _, source.node, rfl⟩
  have given := given_of_node wf after.after q.adds.nodes (node?_mem source.node).1
    (output.2 name val).symm (partTarget_ok (wellFormed_iff.mp wf) read sub) (filtered z _ selected) content
  have at_ := Writes.throughPlace_at through
  unfold f State.partTarget at isPart
  obtain ⟨ver', hr, eq⟩ := Option.map_eq_some_iff.1 isPart
  have sameVer : ver' = ver := Option.some.inj (hr.symm.trans current)
  subst ver'
  cases cap : parent.capture with
  | plain =>
    obtain ⟨own, suffix⟩ := fit.resolve_left (by rw [cap]; intro bad; cases bad)
    rw [cap] at eq
    dsimp only at eq
    subst eq
    have addr : placeAtPath σ st z parent.root (parent.path ++ path.canonical st.canon) = some p := by
      rcases at_ with ⟨_, addr⟩ | ⟨bad, _⟩
      · exact addr
      · rw [cap] at bad
        cases bad
    obtain ⟨ks, rfl⟩ := given_place
      (t := { parent with ver, path := parent.path ++ path.canonical st.canon, capture := .plain })
      wf rfl own current addr given
    have pathType : pathTy σ base (path.canonical st.canon) = some ty := by
      rw [pathTy_canonical]
      exact suffix base ty src refers
    exact (RunOrigins.select laws origin sel pathType).later after
  | element par below =>
    obtain ⟨own, suffix⟩ := fit.resolve_left (by rw [cap]; intro bad; cases bad)
    rw [cap] at eq
    dsimp only at eq
    subst eq
    obtain ⟨r, addr⟩ : ∃ r, rangeAddress σ st z (st.rangeSource parent.root par)
        (below ++ path.canonical st.canon) = some (p, r) := by
      rcases at_ with ⟨bad, _⟩ | ⟨_, _, r, addr⟩
      · rw [cap] at bad
        cases bad
      · rw [cap] at addr
        exact ⟨r, addr⟩
    have hasPar : st.has par = true :=
      (targetsOf_ok (wellFormed_iff.mp wf) st.nodes.length ref parent mem).operands par (by
        unfold RefTarget.operands
        rw [cap]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
    obtain ⟨ks, rfl⟩ := given_part
      (t := { parent with ver, capture := .element par (below ++ path.canonical st.canon) })
      rfl own current (canon_of_has wf hasPar) addr given
    have pathType : pathTy σ base (path.canonical st.canon) = some ty := by
      rw [pathTy_canonical]
      exact suffix base ty src refers
    exact (RunOrigins.select laws origin sel pathType).later after
  | _ =>
    rw [cap] at eq eqRaw
    dsimp only at eq eqRaw
    subst eq eqRaw
    obtain ⟨r, address⟩ : ∃ r, rangeAddress σ st z (st.rangeSource parent.root (st.canon ref))
        (path.canonical st.canon) = some (p, r) := by
      rcases at_ with ⟨bad, _⟩ | ⟨_, _, r, addr⟩
      · rw [cap] at bad
        simp at bad
      · rw [cap] at addr
        exact ⟨r, addr⟩
    have pathType : pathTy σ base (path.canonical st.canon) = some ty := by
      rw [pathTy_canonical]
      unfold State.placeFormed at placed
      dsimp only at placed
      rw [Bool.and_eq_true] at placed
      exact any_typed laws (element_typed placed.2 rfl src (selected_written laws sel)) refers
    obtain ⟨ks, rfl⟩ := given_part
      (t := { parent with
        ver
        capture := .element (st.canon ref) (path.canonical st.canon)
        projection := st.projectionOf parent.root
        entriesLength := _ }) rfl rfl current canon address given
    exact (RunOrigins.select laws origin sel pathType).later after

/-- Every target of a parented root interval is unconditional. The
operand invariant bounds the filtered list by one, and formation
excludes an empty list. -/
theorem RunOrigins.interval_parent (laws : StateLaws σ) (wf : st.WellFormed = true)
    {name len root lo hi : String} {path : SPath} {mode : RangeMode} {e : Term}
    {names : List String} {tail : List (Act σ)}
    (ready : ReadyOperands st v names)
    (kept : st.temporariesKept names (.formRange name len root path tr (.interval mode lo hi (some ref)) e :: tail) = true)
    (formed : (Act.formRange name len root path tr (.interval mode lo hi (some ref)) e).formedIn st = true)
    (refers : σ.referent tr = some ty)
    (content : contentIn (evalAll σ v st) (st.canon ref) = some h) :
    st.placesKnown ref = true ∧ st.tyOf (st.canon ref) = some tr ∧
    ∃ target, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [target] ∧
      target.root = root ∧ ∃ ver, st.rootVer target.root = some ver := by
  obtain ⟨ver, current, _⟩ := KnownReferents.FixedSource.interval formed
  have checks := formed
  simp only [Act.formedIn, Bool.and_eq_true] at checks
  have selector := checks.2.2
  obtain ⟨⟨⟨some_, known⟩, same⟩, each⟩ := selector
  have type := sameTy_some laws same
  have reads : st.readsVal ref = true :=
    List.all_eq_true.1 checks.1.1.2 ref (List.mem_append_right _ List.mem_cons_self)
  have atRef := ready.divided laws (wellFormed_iff.mp wf) kept
    (ref := ref) List.mem_cons_self reads known (by rw [type, Option.bind_some, refers]; rfl)
  have canon := canon_of_has wf (has_of_tyOf type)
  have selected := atRef h content
  dsimp only at selected
  rw [targetsOf_canon _ canon] at selected
  have all : ∀ x ∈ st.targetsOf st.nodes.length ref,
      x.root = root ∧ x.selected v (evalAll σ v st) = true := by
    intro x mem
    have ok := List.all_eq_true.1 each x mem
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    refine ⟨ok.1.1.1.1, ?_⟩
    unfold RefTarget.selected
    rw [List.isEmpty_iff.1 ok.1.2, Option.isNone_iff_eq_none.1 ok.2]
    rfl
  rcases selected with empty | ⟨target, one, _⟩
  · rw [List.filter_eq_self.mpr (fun x mem => (all x mem).2)] at empty
    rw [empty] at some_
    cases some_
  have mem : target ∈ st.targetsOf st.nodes.length ref :=
    (List.mem_filter.1 (by rw [one]; exact List.mem_cons_self :
      target ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)))).1
  have eq := (all target mem).1
  rw [← eq] at current
  exact ⟨known, type, target, one, eq, ver, current⟩

/-- A saved place without a range mode can only return a single reference.
For a projected or plain target, the address calculation excludes a range. -/
private theorem range_given_run {x : String} {b es ks}
    (got : t.given σ v (evalAll σ v st) st.tyOf x = some (.range b es ks)) :
    t.capture.isRun = true := by
  cases cap : t.capture with
  | plain => exact False.elim (KnownReferents.projection_not_range (st := st) (.inl cap) got)
  | element par below =>
    exact False.elim (KnownReferents.projection_not_range (st := st) (.inr ⟨par, below, cap⟩) got)
  | saved loc =>
    by_cases run : t.capture.isRun = true
    · rw [cap] at run
      exact run
    · have saved : t.capture.isSaved = true := by rw [cap]; rfl
      unfold RefTarget.given at got
      rw [ite_eq_right run, ite_eq_left saved] at got
      cases own : v.own x with
      | none => rw [own] at got; cases got
      | some g =>
        rw [own] at got
        cases g with
        | ref p keys =>
          dsimp only at got
          split at got <;> cases got
        | _ => cases got
  | _ => rfl

/-- Follow the same selected target back through whole copies and
the actual input of a join. The decreasing depth is the one already
checked by targetsKnown. A summary's fallback value cannot be used
because a singleton selection makes its target lookup succeed. -/
private theorem selected_range_aux (wf : st.WellFormed = true) {x : String} {b es ks}
    (n : Nat) (depth : st.targetsKnown n x = true) (known : st.placesKnown x = true)
    (present : st.has x = true)
    (content : contentIn (evalAll σ v st) x = some (.range b es ks))
    (one : (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)) = [t]) :
    t.capture.isRun = true := by
  induction n generalizing x t with
  | zero => cases depth
  | succ n ih =>
    obtain ⟨⟨nm, kind, ty⟩, mem, eq⟩ := node_of_has present
    change nm = x at eq
    subst nm
    have well := wellFormed_iff.1 wf
    have self := canon_of_has wf present
    have node := node?_of_mem well.nodup mem
    rw [State.targetsKnown, self, node] at depth
    have copy : ∀ y, (kind = .val (.read y []) ∨ kind = .ver (.value y) ∨
        ∃ old, kind = .ver (.write old [] (.value y))) →
        st.targetsKnown n y = true → t.capture.isRun = true := by
      intro y is d
      obtain ⟨targets, places⟩ := passes_on wf mem is
      rw [targets] at one
      rw [places] at known
      refine ih (x := y) (t := t) d known (well.reads mem y ?_) ?_ one
      · rcases is with rfl | rfl | ⟨_, rfl⟩
        · exact List.mem_cons_self
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      · rcases is with rfl | rfl | ⟨_, rfl⟩
        · exact val_content wf mem rfl content
        · exact (node_content wf v mem).symm.trans content
        · exact (node_content wf v mem).symm.trans content
    cases kind with
    | val k =>
      cases k with
      | ref ts =>
        rw [produced_targets wf node] at one
        have got := val_content wf mem rfl content
        unfold nodeContent at got
        dsimp only at got
        rw [← List.head?_filter, one] at got
        exact range_given_run (st := st) (v := v) (t := t) (x := x) got
      | summary ts =>
        have targets : st.targetsOf st.nodes.length x = ts := by
          cases list : st.nodes with
          | nil => rw [list] at mem; cases mem
          | cons head rest =>
            change st.targetsVia (fun _ => true) (rest.length + 1) x = _
            rw [State.targetsVia, self, node]
            rfl
        rw [targets] at one
        have got := val_content wf mem rfl content
        unfold nodeContent at got
        dsimp only at got
        rw [← List.head?_filter, one] at got
        change (if activeChoice v (evalAll σ v st) ts &&
            sameHeld (v.own x) (t.given σ v (evalAll σ v st) st.tyOf x)
          then v.own x else none) = some (.range b es ks) at got
        split at got
        · next ok =>
          exact range_given_run (st := st) (v := v) (t := t) (x := x)
            ((sameHeld_eq (Bool.and_eq_true_iff.1 ok).2).symm.trans got)
        · cases got
      | read y path =>
        cases path with
        | nil => exact copy y (.inl rfl) depth
        | cons => cases depth
      | _ => cases depth
    | ver k =>
      cases k with
      | value y => exact copy y (.inr (.inl rfl)) depth
      | write old path put =>
        cases path with
        | nil =>
          cases put with
          | value y => exact copy y (.inr (.inr ⟨old, rfl⟩)) depth
          | _ => cases depth
        | cons => cases depth
      | joined j ins =>
        have got := (node_content wf v mem).symm.trans content
        simp only [evalNode, nodeContent] at got
        cases took : v.took j with
        | none => rw [took] at got; cases got
        | some i =>
          rw [took] at got
          dsimp only at got
          cases input : ins[i]? with
          | none => rw [input] at got; cases got
          | some y =>
            rw [input] at got
            obtain ⟨places, selected⟩ := joined_selected wf mem input took (evalAll σ v st) known
            rw [selected] at one
            obtain ⟨u, picked, rfl⟩ := List.map_eq_singleton_iff.mp one
            have member := List.mem_of_getElem? input
            change (!ins.isEmpty && ins.all (st.targetsKnown n)) = true at depth
            have d := List.all_eq_true.1 (Bool.and_eq_true_iff.1 depth).2 y member
            exact ih (x := y) (t := u) d places (well.reads mem y member) got picked
      | _ => cases depth

theorem selected_range_run (wf : st.WellFormed = true) (known : st.placesKnown ref = true)
    (present : st.has (st.canon ref) = true) {b es ks}
    (content : contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks))
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) :
    t.capture.isRun = true := by
  have self := canon_of_has wf present
  have depth := (known_canon st st.nodes.length self).trans known
  exact selected_range_aux wf st.nodes.length depth depth present content
    (by rw [targets_canon _ self]; exact one)

/-- The selected target supplies the version. Only the type equality
for a range may use another target from the same list. -/
theorem RunOrigins.slice_input (laws : StateLaws σ)
    {name len lo hi : String} {mode : RangeMode} {e : Term}
    (formed : (Act.slice name len ref mode lo hi tr e).formedIn st = true)
    (runs : ∀ b es ks, contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks) →
      ∃ other ∈ st.targetsOf st.nodes.length ref, other.capture.isRun = true)
    (selected : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) :
    st.placesKnown ref = true ∧ (∃ ver, st.rootVer t.root = some ver) ∧
      ∀ b es ks, contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks) →
        st.tyOf (st.canon ref) = some tr := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have member := (List.mem_filter.1 (show t ∈ (st.targetsOf st.nodes.length ref).filter
    (RefTarget.selected v (evalAll σ v st)) by rw [selected]; exact List.mem_cons_self)).1
  refine ⟨formed.1.2, Option.isSome_iff_exists.1
    (Bool.and_eq_true_iff.1 (List.all_eq_true.1 formed.2 t member)).2, ?_⟩
  intro b es ks value
  obtain ⟨other, mem, run⟩ := runs b es ks value
  have ok := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 formed.2 other mem)).1
  unfold Capture.isRun at run
  obtain ⟨_, capture⟩ := Option.isSome_iff_exists.1 run
  unfold State.sliceFormed at ok
  rw [capture] at ok
  dsimp only at ok
  exact sameTy_some laws (Bool.and_eq_true_iff.1 ok).2

/-- The earlier operand is asked for at its original covered valuation.
The fresh inputs supplied for the slice cannot select another parent. -/
theorem RunOrigins.slice_output (laws : StateLaws σ) (wf : st.WellFormed = true)
    {name len ref lo hi : String} {mode : RangeMode} {tr : σ.Ty} {e : Term}
    {c : ArrivalAt σ} {inputs : SValuation → Prop} {w : SValuation} {t : RefTarget}
    (formed : (Act.slice name len ref mode lo hi tr e).formedIn st = true)
    (made : FromAct st (.slice name len ref mode lo hi tr e) a c inputs w)
    (covered : CoversUnder σ (st.perform (.slice name len ref mode lo hi tr e)) c w)
    (content : let T := st.perform (.slice name len ref mode lo hi tr e);
      contentIn (evalAll σ w T) (T.canon name) = some h)
    (refers : σ.referent tr = some ty)
    (one : let T := st.perform (.slice name len ref mode lo hi tr e);
      (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll σ w T)) = [t])
    (earlier : ∀ v, inputs v → CoversUnder σ st a v →
      (∀ source, st.has (st.canon source) = true →
        ∀ {P : RefTarget → Prop}, SelectedAt (st.perform (.slice name len ref mode lo hi tr e)) w source P →
        SelectedAt st v source P) →
      PassedLive.ParentValid st a v ref → ∀ parent,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [parent] →
      (∀ b es ks, contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks) →
        RunOrigins st v a parent.root (.range b es ks) ty) ∧
      (∀ p ks base, contentIn (evalAll σ v st) (st.canon ref) = some (.ref p ks) →
        (st.tyOf (st.canon ref)).bind σ.referent = some base →
        RunOrigins st v a parent.root (.ref p ks) base)) :
    let T := st.perform (.slice name len ref mode lo hi tr e)
    T.rootVer t.root = some t.ver ∧ RunOrigins T w c t.root h ty := by
  obtain ⟨same, v, batch, admitted, before, fresh, taken, after, value⟩ :=
    IntervalInput.slice laws wf formed made covered content
  subst c
  obtain ⟨parent, selected, _, _⟩ := RunOrigins.slice_parent formed after one
  have supplied : Later st st v (v.supply batch) := .supply wf fresh
  have read := formed
  simp only [Act.formedIn, Bool.and_eq_true] at read
  have has_ : st.has (st.canon ref) = true := has_of_isVal read.1.1.1.1.1.2
  obtain ⟨_, type⟩ := tyOf_of_has has_
  have known : Known st ref := RootTypes.known_of_ty (st := st) (x := ref) type
  have back : ∀ source, st.has (st.canon source) = true →
      ∀ {P : RefTarget → Prop}, SelectedAt (st.perform (.slice name len ref mode lo hi tr e)) w source P →
        SelectedAt st v source P := by
    intro source present P fits target picked
    obtain ⟨_, typed⟩ := tyOf_of_has present
    have k : Known st source := RootTypes.known_of_ty (st := st) (x := source) typed
    exact fits target ((filter_later after k present).trans ((filter_later supplied k present).trans picked))
  obtain ⟨range, storage⟩ := earlier v admitted before back
    (PassedLive.parent_valid List.mem_cons_self fresh taken) parent
    ((filter_later supplied known has_).symm.trans selected)
  obtain ⟨target, unique, _, _, current, origin⟩ := RunOrigins.slice_taken laws formed taken after value refers selected
    (fun b es ks held => (range b es ks ((supplied.content has_).symm.trans held)).later supplied)
    (fun p ks base held typed => (storage p ks base ((supplied.content has_).symm.trans held) typed).later supplied)
  have eq : target = t := (List.cons.inj (unique.symm.trans one)).1
  subst target
  exact ⟨current, origin⟩

end Sources

section Edge

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

theorem OperandPremises.run_operands_at (given : OperandPremises env start received m prior s f K fn rd q written)
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    {act : Act (R.setting src)} {rest : List (Act (R.setting src))} {v : SValuation}
    (edge : OnEdge R src m prior s f (act :: rest) st a inputs) (holds : inputs v)
    (cover : CoversUnder (R.setting src) st a v) :
    ∃ names tail, ReadyOperands st v names ∧ st.temporariesKept names (act :: (rest ++ tail)) = true := by
  obtain ⟨_, _, h⟩ := given.premises
  have hg : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  have name : (SPt.of f.point).fn = fn.name := (RootTypes.named_fn given.fn_).symm
  obtain ⟨S, b, pre, tail, priorVals, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc, List.cons_append] at listed
  have was : OperandsAt S b priorVals := by
    cases origin with
    | point _ _ state stands => exact ReferentVersions.run_operands h hg (standing_run stands) name _ state
    | called _ before _ info initial _ _ _ _ _ _ into state stands first _ _ _ =>
      obtain ⟨call, transfer⟩ := CallWriteApart.call_formed h.accepts h.reads into state
      have well := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
      have ok := transfers_formed R src h.accepts h.reads _ initial before transfer
      have grown := (Identities.acts_ok h.laws before initial well ok).2
      have point := ReferentVersions.run_operands h hg (standing_run stands) name _ state
      intro w from_ took place _
      obtain ⟨u, hu, cov, keeps⟩ := from_.1
      have old := (transfer_operands h hg name transfer first point u hu cov.1 cov.2.1 cov.2.2.1).1
      exact (old.returned h.laws (wellFormed_iff.mp grown) call keeps
        (took.trans cov.1.symm) (place.trans cov.2.1.symm)).restart
  obtain ⟨names, ready, kept⟩ :=
    (prefix_operands h hg name listed taken was v holds cover.1 cover.2.1 cover.2.2.1).1
  exact ⟨names, tail, ready, kept⟩

/-- A known parent without a holder comes from a strictly earlier act
on this edge. The initial temporary of a call continuation is excluded
because extending the nodes cannot give that result a known target. -/
theorem OperandPremises.temporary_parent (given : OperandPremises env start received m prior s f K fn rd q written)
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    {act : Act (R.setting src)} {rest : List (Act (R.setting src))} {ref : String}
    (edge : OnEdge R src m prior s f (act :: rest) st a inputs)
    (parent : ref ∈ act.divides) (empty : st.holdersOf ref = [])
    (typed : ((st.tyOf (st.canon ref)).bind (R.setting src).referent).isSome = true)
    (known : st.placesKnown ref = true) :
    ∃ earlier producer since name b c priorVals after,
      OnEdge R src m prior s f (producer :: (since ++ act :: rest)) earlier b priorVals ∧
      ActsTaken (R.setting src) earlier [producer] b c priorVals after ∧
      ActsTaken (R.setting src) (earlier.perform producer) since c a after inputs ∧
      st = (earlier.perform producer).applyAll since ∧ producer.makesReference? = some name ∧
      (earlier.perform producer).canon name = st.canon ref ∧
      ∀ step ∈ since, step.mayEnd = false := by
  obtain ⟨_, _, h⟩ := given.premises
  have hg : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  have fnName : (SPt.of f.point).fn = fn.name := (RootTypes.named_fn given.fn_).symm
  obtain ⟨S, a0, pre, tail, vals, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc, List.cons_append] at listed
  obtain ⟨formed, begins⟩ := transfers_start R src h.accepts h.reads _ _ _ listed
  have wf := wellFormed_iff.mpr (known_along_static (pre := []) (post := pre ++ act :: (rest ++ tail))
    h hg listed fnName).1
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨sub, wf'⟩ := Identities.acts_ok h.laws pre S wf formed.1
  obtain ⟨made, kept, initial⟩ : ∃ made, S.temporariesKept made (pre ++ act :: (rest ++ tail)) = true ∧
      ∀ x ∈ made, S.has x = true ∧ S.placesKnown x = false := by
    rcases begins with ⟨_, ok⟩ | ⟨T, before, info, state, ok, call, rfl, kept⟩
    · exact ⟨[], ok, by simp⟩
    have well := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
    refine ⟨_, kept, ?_⟩
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact result_unknown h.laws (Identities.acts_ok h.laws before T well ok).2 call
  obtain ⟨now, keptNow, each⟩ := PassedLive.kept_split pre kept
  simp only [State.temporariesKept, Bool.and_eq_true] at keptNow
  have divided := List.all_eq_true.1 keptNow.1.1.2 ref parent
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at divided
  simp [typed, empty] at divided
  rcases each _ divided with ⟨mem, _⟩ | ⟨before, producer, since, name, rfl, makes, safe, eq⟩
  · obtain ⟨has, unknown⟩ := initial _ mem
    have cannot := (HeldReferences.known_in wf wf' sub has).trans unknown
    have ok := (RootTypes.formed_cons formed.2).1
    unfold State.placesKnown at cannot
    rw [known_canon _ _ (canon_of_has wf' (PassedLive.parent_known ok parent))] at cannot
    exact absurd (known.symm.trans cannot) (by decide)
  obtain ⟨b, priorVals, first, later⟩ := FormsProof.taken_split before taken
  obtain ⟨c, after, one, remaining⟩ := FormsProof.taken_split [producer] (ys := since) later
  refine ⟨S.applyAll before, producer, since, name, b, c, priorVals, after,
    ⟨S, a0, before, tail, vals, ?_, rfl, origin, first⟩, one, remaining,
    RootTypes.applyAll_append S before (producer :: since), makes, eq, safe⟩
  simpa only [List.append_assoc, List.cons_append] using listed

/-- Operand steps that cannot end a reference keep the whole arrival.
This uses the actual output witness, including at a constrained step. -/
private theorem unended_arrival {σ : StateSetting} {S : State σ} {steps : List (Act σ)}
    {a b : ArrivalAt σ} {inputs out : SValuation → Prop}
    (taken : ActsTaken σ S steps a b inputs out) (evals : Formed.ArgumentActs steps)
    (safe : ∀ step ∈ steps, step.mayEnd = false) (some_ : ∃ w, out w) :
    b = a ∧ ∀ step ∈ steps, steady step = true := by
  induction steps generalizing S a inputs with
  | nil => cases taken; exact ⟨rfl, by simp⟩
  | cons step steps ih =>
    obtain ⟨c, mid, first, rest⟩ := taken_split [step] (ys := steps) taken
    obtain ⟨same, still⟩ := ih rest (fun x mem => evals x (List.mem_cons_of_mem _ mem))
      (fun x mem => safe x (List.mem_cons_of_mem _ mem))
    obtain ⟨_, _, _, _, _, one⟩ := PassedLive.one_covered first (PassedLive.taken_from rest some_)
    have arg := evals step List.mem_cons_self
    rcases PassedLive.argument_act_cases arg with ⟨_, _, rfl⟩ | ⟨quiet, unchanged⟩
    · cases safe _ List.mem_cons_self
    refine ⟨same.trans ((unchanged _ _ _ _).2 one), ?_⟩
    intro x mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact Bool.and_eq_true_iff.2 ⟨quiet, PassedLive.argument_naming arg⟩
    · exact still x mem

/-- Locate a live production inside this expression. If the
canonical value predates the expression, every step since entry was
safe and the actual spelling still has its own producing act. -/
private theorem parent_in_prefix {σ : StateSetting} {S : State σ} {init tail : List (Act σ)}
    {act : Act σ} {names : List String} {ref : String}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (formed : S.actsFormed init = true)
    (evals : Formed.ArgumentActs init) (made : ActsMake init ref)
    (kept : S.temporariesKept names (init ++ act :: tail) = true)
    (parent : ref ∈ act.divides) (empty : (S.applyAll init).holdersOf ref = [])
    (typed : (((S.applyAll init).tyOf ((S.applyAll init).canon ref)).bind σ.referent).isSome = true) :
    ∃ pre producer since name, init = pre ++ producer :: since ∧ mainName producer = some name ∧
      ((S.applyAll pre).perform producer).canon name = (S.applyAll init).canon ref ∧
      (name = ref ∨ producer.makesReference? = some name) ∧
      ∀ step ∈ since, step.mayEnd = false := by
  obtain ⟨_, atCut, each⟩ := PassedLive.kept_split init kept
  simp only [State.temporariesKept, Bool.and_eq_true] at atCut
  have asked := List.all_eq_true.1 atCut.1.1.2 ref parent
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at asked
  simp [typed, empty] at asked
  rcases each _ asked with ⟨_, safe⟩ | ⟨pre, producer, since, name, eq, makes, safe, same⟩
  · obtain ⟨producer, mem, main⟩ := made
    obtain ⟨pre, since, rfl⟩ := List.append_of_mem mem
    obtain ⟨first, rest⟩ := RootTypes.formed_append formed
    obtain ⟨one, more⟩ := RootTypes.formed_cons rest
    have well := acts_wellFormed laws wf first
    have next := (RootTypes.perform_wf laws (wellFormed_iff.mp well) one).wellFormed
    refine ⟨pre, producer, since, ref, rfl, main, ?_, .inl rfl, fun x hx => safe x (by simp [hx])⟩
    rw [RootTypes.applyAll_append]
    exact ((keepsNames_acts laws since next more).canon (main_known laws well main one)).symm
  · refine ⟨pre, producer, since, name, eq, ?_, same, .inr makes, safe⟩
    have arg := evals producer (by rw [eq]; simp)
    cases producer with
    | form n root path ty extent =>
      cases extent with
      | none => exact makes
      | some _ => cases arg
    | _ => first | exact makes | cases makes

/-- An ordinary whole read has its binding as a holder, including
when the read reuses the value named by the binding's version. -/
private theorem unheld_not_read {σ : StateSetting} {S : State σ} {act : Act σ} {name : String}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (formed : act.formedIn S = true)
    (empty : (S.perform act).holdersOf name = []) :
    ∀ root, S.formal? root = none → act ≠ .read name root [] := by
  intro root plain eq
  subst act
  have w := wellFormed_iff.mp wf
  obtain ⟨ver, _, atRoot, _⟩ := PassedLive.read_version formed
  have held := PassedLive.read_heldBy laws w formed plain atRoot
  have after := (RootTypes.perform_wf laws w formed).wellFormed
  have same := (perform_quiet laws w _ formed rfl).1.rootVer root
  have member := PassedLive.heldBy_holder after held (StateProof.mem_of_lookup _ (same.trans atRoot))
  rw [empty] at member
  cases member

/-- A later producer of the same canonical reference cannot be
unheld. A fresh name differs from the old one and a read that aliases
an old name has a holder. -/
private theorem unheld_fresh {σ : StateSetting} {S : State σ} {act : Act σ} {name : String}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (formed : act.formedIn S = true)
    (arg : Formed.argumentAct act = true) (makes : act.makesReference? = some name)
    (empty : (S.perform act).holdersOf name = []) {tr ty : σ.Ty}
    (typed : (S.perform act).tyOf ((S.perform act).canon name) = some tr) (refers : σ.referent tr = some ty) :
    S.has ((S.perform act).canon name) = false := by
  have w := wellFormed_iff.mp wf
  have whole : ∀ root path, act = .read name root path → path = [] := by
    intro root path eq
    subst act
    obtain ⟨_, _, _, reached, value⟩ := RootTypes.value_read laws w formed
    unfold RootTypes.valueTy at value
    cases value.symm.trans typed
    exact Classical.byContradiction fun ne => by
      rw [PassedLive.path_plain laws reached (.inl ne)] at refers
      cases refers
  obtain ⟨_, fresh, how⟩ := PassedLive.makes_new formed arg makes whole
  have after := RootTypes.perform_wf laws w formed
  suffices has : (S.perform act).has name = true by rw [after.canon has, fresh]
  apply Classical.byContradiction
  intro missing
  obtain ⟨root, rfl⟩ := how.resolve_right missing
  obtain ⟨ver, verAt, held⟩ := (PassedLive.read_names laws w formed).resolve_left missing
  have same := (perform_quiet laws w _ formed rfl).1.rootVer root
  have member := PassedLive.heldBy_holder after.wellFormed held (StateProof.mem_of_lookup _ (same.trans verAt))
  rw [empty] at member
  cases member

/-- Recover the selected target, content, type and producing valuation
for a temporary parent. The path proof at production suffices for the
division, with the same selected root, even for an empty result. -/
theorem OperandPremises.parent_paths (given : OperandPremises env start received m prior s f K fn rd q written)
    {S : State (R.setting src)} {init rest : List (Act (R.setting src))} {act : Act (R.setting src)}
    {a c : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop} {w : SValuation}
    {ref : String} {tr ty : (R.setting src).Ty} {h : Held} {t : RefTarget}
    (edge : OnEdge R src m prior s f (init ++ act :: rest) S a inputs)
    (taken : ActsTaken (R.setting src) S init a c inputs out)
    (evals : Formed.ArgumentActs init) (made : ActsMake init ref)
    (parent : ref ∈ act.divides) (empty : (S.applyAll init).holdersOf ref = [])
    (holds : out w) (covered : CoversUnder (R.setting src) (S.applyAll init) c w)
    (value : contentIn (evalAll (R.setting src) w (S.applyAll init)) ((S.applyAll init).canon ref) = some h)
    (typed : (S.applyAll init).tyOf ((S.applyAll init).canon ref) = some tr)
    (refers : (R.setting src).referent tr = some ty)
    (one : ((S.applyAll init).targetsOf (S.applyAll init).nodes.length ref).filter
      (RefTarget.selected w (evalAll (R.setting src) w (S.applyAll init))) = [t]) :
    ¬ PendingParent S init a c inputs ref → RunOrigins (S.applyAll init) w c t.root h ty := by
  obtain ⟨n, size⟩ : ∃ n, init.length = n := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing init rest act c out w ref tr ty h t
  rename_i n ih
  intro resolved
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  obtain ⟨ok, next⟩ := RootTypes.formed_append formed
  obtain ⟨u, admitted, before⟩ := (acts_back taken ⟨w, holds, covered⟩).1
  have kept : ∃ names tail, S.temporariesKept names (init ++ act :: tail) = true := by
    have nonempty : init ++ act :: rest ≠ [] := by simp
    obtain ⟨head, more, eq⟩ := List.exists_cons_of_ne_nil nonempty
    rw [eq] at edge
    obtain ⟨names, tail, _, kept⟩ := given.run_operands_at edge admitted before
    refine ⟨names, rest ++ tail, ?_⟩
    rw [← List.cons_append, ← List.append_assoc, eq]
    exact kept
  obtain ⟨_, _, kept⟩ := kept
  obtain ⟨pre, producer, since, name, rfl, main, same, how, safe⟩ :=
    parent_in_prefix prem.laws wf ok evals made kept parent empty (by rw [typed, Option.bind_some, refers]; rfl)
  obtain ⟨b, mid, first, next_⟩ := taken_split pre taken
  obtain ⟨d, after, step, remaining⟩ := taken_split [producer] (ys := since) next_
  obtain ⟨sameArrival, still⟩ := unended_arrival remaining (fun x mem => evals x (by simp [mem])) safe ⟨w, holds⟩
  subst d
  obtain ⟨firstOk, tailOk⟩ := RootTypes.formed_append ok
  obtain ⟨stepOk, restOk⟩ := RootTypes.formed_cons tailOk
  have well := acts_wellFormed prem.laws wf firstOk
  have well' := (RootTypes.perform_wf prem.laws (wellFormed_iff.mp well) stepOk).wellFormed
  have split : S.applyAll (pre ++ producer :: since) = ((S.applyAll pre).perform producer).applyAll since :=
    RootTypes.applyAll_append S pre (producer :: since)
  rw [split] at covered
  obtain ⟨v, hv, cv, later⟩ := later_of_acts prem.laws remaining well' restOk still w holds covered
  change CoversUnder (R.setting src) ((S.applyAll pre).perform producer) c v at cv
  change Later ((S.applyAll pre).perform producer) (((S.applyAll pre).perform producer).applyAll since) v w at later
  have canonical := same
  rw [split] at same value typed one
  obtain ⟨_, typeAt⟩ := main_typed prem.laws well main stepOk
  unfold RootTypes.valueTy at typeAt
  have has_ := has_of_tyOf typeAt
  have known := main_known prem.laws well main stepOk
  rw [← same, later.content has_] at value
  rw [← same, later.type has_] at typed
  have current := PassedLive.parent_known (RootTypes.formed_cons next).1 parent
  rw [split] at current
  have present := has_of_sub later.quiet.adds.nodes has_
  rw [← later.names name known] at present
  rw [← targets_canon _ (canon_of_has later.after current), ← same,
    ← later.names name known, targets_canon _ (canon_of_has later.after present),
    filter_later later known has_] at one
  have produced := from_one step v hv
  have unheld : ((S.applyAll pre).perform producer).holdersOf name = [] := by
    rw [← holders_later later known has_]
    rw [split] at empty
    unfold State.holdersOf at empty ⊢
    rw [later.names name known, same]
    exact empty
  have atCut : ParentProducer S (pre ++ producer :: since) a c inputs ref pre producer name b v :=
    ⟨since, mid, rfl, main, canonical, first, produced, cv, unheld, by
      intro root rest plain starts
      cases pre with
      | nil =>
        have is := (List.cons.inj starts).1
        subst producer
        have eqName : ref = name := Option.some.inj main
        subst name
        exact unheld_not_read prem.laws well stepOk unheld root plain rfl
      | cons head tail =>
        have is := (List.cons.inj starts).1
        subst head
        obtain ⟨read, more⟩ := RootTypes.formed_cons firstOk
        have atRead := main_known prem.laws wf (x := ref) rfl read
        have nextW := (RootTypes.perform_wf prem.laws (wellFormed_iff.mp wf) read).wellFormed
        have keeps := keepsNames_acts prem.laws tail nextW more
        have old := keeps.known atRead
        rcases how with rfl | makes
        · exact gives_fresh stepOk (main_gives main) old
        have fresh := unheld_fresh prem.laws well stepOk (evals producer (by simp)) makes unheld typed refers
        obtain ⟨_, readTy⟩ := main_typed prem.laws wf (x := ref) rfl read
        have has := keeps.has _ (has_of_tyOf readTy)
        rw [same, later.names ref ((keepsNames_act prem.laws well stepOk).known old),
          (keepsNames_act prem.laws well stepOk).canon old, keeps.canon atRead] at fresh
        cases fresh.symm.trans has⟩
  rw [List.append_assoc] at edge
  have earlier := onEdge_after edge first
  have sourcePaths : ∀ {source : String}, source ∈ producer.divides →
      ∀ {z}, mid z → CoversUnder (R.setting src) (S.applyAll pre) b z →
      PassedLive.ParentValid (S.applyAll pre) b z source →
      (S.applyAll pre).placesKnown source = true →
      ∀ {g rt base target ver}, contentIn (evalAll (R.setting src) z (S.applyAll pre))
        ((S.applyAll pre).canon source) = some g →
      (S.applyAll pre).tyOf ((S.applyAll pre).canon source) = some rt →
      (R.setting src).referent rt = some base →
      ((S.applyAll pre).targetsOf (S.applyAll pre).nodes.length source).filter
        (RefTarget.selected z (evalAll (R.setting src) z (S.applyAll pre))) = [target] →
      (S.applyAll pre).rootVer target.root = some ver →
      RunOrigins (S.applyAll pre) z b target.root g base := by
    intro source member z input cover valid places g rt base target ver content type refer picked currentVer
    by_cases holders : (S.applyAll pre).holdersOf source ≠ []
    · obtain ⟨_, _, ready, _⟩ := given.run_operands_at earlier input cover
      exact RunOrigins.held prem.laws well ready.plain valid holders places content type refer picked currentVer
    have noHolder : (S.applyAll pre).holdersOf source = [] := Classical.byContradiction holders
    have makes : ActsMake pre source := Classical.byContradiction fun absent =>
      resolved (.missing atCut member noHolder absent)
    have shorter : pre.length < n := by
      rw [List.length_append, List.length_cons] at size
      omega
    have args : Formed.ArgumentActs pre := fun x mem => evals x (List.mem_append_left _ mem)
    exact ih pre.length shorter (init := pre) (rest := since ++ act :: rest) (act := producer)
      (c := b) (out := mid) (w := z) (ref := source) (tr := rt) (ty := base) (h := g) (t := target)
      (size := rfl) edge first args makes member noHolder input cover content type refer picked
      (fun pending => resolved (.earlier atCut member noHolder pending))
  by_cases rooted : IntervalSourceAct producer name
  · rw [split]
    obtain ⟨len, root, path, result, mode, lo, hi, parentRef, e, rfl⟩ := rooted
    obtain ⟨_, _, source⟩ := KnownReferents.FixedSource.interval stepOk
    unfold State.tyOf at typed
    rw [source.canon, source.node] at typed
    have sameTy : result = tr := Option.some.inj typed
    subst result
    cases parentRef with
    | none =>
      have entry : HasEntry (S.applyAll pre) := by
        obtain ⟨initial, _, prefixActs, tail, _, listed, state, _⟩ := earlier
        rw [List.append_assoc] at listed
        rw [state]
        exact transfer_entry (FormalsApart.runsKnown given.covered given.formed prem) prem.accepts listed
      obtain ⟨target, selected, _, _, _, origin⟩ :=
        RunOrigins.direct_taken prem.laws entry stepOk produced cv value refers
      obtain rfl : target = t := (List.cons.inj (selected.symm.trans one)).1
      exact origin.later later
    | some parentRef =>
      obtain ⟨sameCut, priorVal, batch, input, cover, fresh, took, afterAct, own⟩ :=
        IntervalInput.formRange prem.laws well stepOk produced cv value
      subst c
      obtain ⟨_, _, ready, keptAt⟩ := given.run_operands_at earlier input cover
      have valid : PassedLive.ParentValid (S.applyAll pre) b priorVal parentRef :=
        PassedLive.parent_valid List.mem_cons_self fresh took
      have supplied : Later (S.applyAll pre) (S.applyAll pre) priorVal (priorVal.supply batch) :=
        .supply well fresh
      obtain ⟨target, selected, _, _, _, origin⟩ :=
        RunOrigins.parent_taken prem.laws stepOk took afterAct own (ty := ty) (fun base es ks held => by
          rw [evalAll_supply priorVal _ batch fresh] at held
          obtain ⟨places, parentTy, picked, unique, sameRoot, _, currentVer⟩ :=
            RunOrigins.interval_parent prem.laws well ready keptAt stepOk refers held
          rw [← sameRoot]
          exact (sourcePaths (source := parentRef) List.mem_cons_self input cover valid
            places held parentTy refers unique currentVer).later supplied)
      obtain rfl : target = t := (List.cons.inj (selected.symm.trans one)).1
      exact origin.later later
  · by_cases projected : RunPartSource (S.applyAll pre) producer v
    · rw [split]
      obtain ⟨x, ref', path, result, rfl, ordinary, fits⟩ := projected
      have sameName : x = name := Option.some.inj main
      subst x
      have source := (KnownReferents.FixedSource.part stepOk).1
      unfold State.tyOf at typed
      rw [source.canon, source.node] at typed
      have sameTy : result = tr := Option.some.inj typed
      subst result
      refine RunOrigins.later ?_ later
      refine RunOrigins.projected_part prem.laws well stepOk ordinary fits produced cv value refers one ?_
      intro u input cover valid places target _ rootVer g rt base held parentTy reference picked
      exact sourcePaths (source := ref') List.mem_cons_self input cover valid places held parentTy reference picked rootVer
    · by_cases slice : SliceSourceAct producer name
      · rw [split]
        obtain ⟨len, parentRef, mode, lo, hi, result, e, rfl⟩ := slice
        have source := KnownReferents.FixedSource.slice stepOk
        unfold State.tyOf at typed
        rw [source.canon, source.node] at typed
        have sameTy : result = tr := Option.some.inj typed
        subst result
        refine RunOrigins.later ?_ later
        refine (RunOrigins.slice_output prem.laws well stepOk produced cv value refers one ?_).2
        intro u input cover _ valid target picked
        obtain ⟨places, ⟨_, rootVer⟩, rangeType⟩ :=
          RunOrigins.slice_input prem.laws stepOk (fun _ _ _ content => by
            have checks := stepOk
            simp only [Act.formedIn, Bool.and_eq_true] at checks
            have present := has_of_isVal checks.1.1.1.1.1.2
            have member := (List.mem_filter.1 (show target ∈
              ((S.applyAll pre).targetsOf (S.applyAll pre).nodes.length parentRef).filter
                (RefTarget.selected u (evalAll (R.setting src) u (S.applyAll pre))) by
                  rw [picked]; exact List.mem_cons_self)).1
            exact ⟨target, member, selected_range_run well checks.1.2 present content picked⟩) picked
        constructor
        · intro base es keys held
          exact sourcePaths (source := parentRef) List.mem_cons_self input cover valid places held
            (rangeType base es keys held) refers picked rootVer
        · intro base keys storage held type
          obtain ⟨_, parentTy, reference⟩ := Option.bind_eq_some_iff.1 type
          exact sourcePaths (source := parentRef) List.mem_cons_self input cover valid places held
            parentTy reference picked rootVer
      · exact False.elim (resolved (.unsupported atCut rooted slice projected))

/-- Both kinds of division use the same holder or earlier producer.
The selected target supplies the root even for an empty parent. -/
theorem OperandPremises.divided_paths (given : OperandPremises env start received m prior s f K fn rd q written)
    {S : State (R.setting src)} {init rest : List (Act (R.setting src))} {act : Act (R.setting src)}
    {a c : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop} {w : SValuation}
    {ref : String} {tr ty : (R.setting src).Ty} {h : Held} {t : RefTarget}
    (edge : OnEdge R src m prior s f (init ++ act :: rest) S a inputs)
    (taken : ActsTaken (R.setting src) S init a c inputs out)
    (evals : Formed.ArgumentActs init) (made : ActsMake init ref)
    (parent : ref ∈ act.divides) (available : (S.applyAll init).holdersOf ref ≠ [] ∨
      ¬ PendingParent S init a c inputs ref)
    (laws : StateLaws (R.setting src)) (wf : (S.applyAll init).WellFormed = true)
    (plain : PlainBindings (S.applyAll init)) (valid : PassedLive.ParentValid (S.applyAll init) c w ref)
    (known : (S.applyAll init).placesKnown ref = true)
    {ver : String} (current : (S.applyAll init).rootVer t.root = some ver)
    (holds : out w) (covered : CoversUnder (R.setting src) (S.applyAll init) c w)
    (value : contentIn (evalAll (R.setting src) w (S.applyAll init)) ((S.applyAll init).canon ref) = some h)
    (typed : (S.applyAll init).tyOf ((S.applyAll init).canon ref) = some tr)
    (refers : (R.setting src).referent tr = some ty)
    (one : ((S.applyAll init).targetsOf (S.applyAll init).nodes.length ref).filter
      (RefTarget.selected w (evalAll (R.setting src) w (S.applyAll init))) = [t]) :
    RunOrigins (S.applyAll init) w c t.root h ty := by
  by_cases holders : (S.applyAll init).holdersOf ref ≠ []
  · exact RunOrigins.held laws wf plain valid holders known value typed refers one current
  have pending := available.resolve_left holders
  exact given.parent_paths edge taken evals made parent (Classical.byContradiction holders)
    holds covered value typed refers one pending

end Edge

end Kernel.DescribeProof
