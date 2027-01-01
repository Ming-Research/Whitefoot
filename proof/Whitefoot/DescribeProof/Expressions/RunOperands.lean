module

public import Whitefoot.DescribeProof.HeldReferences.Named
public import Whitefoot.DescribeProof.HeldReferences.NumberAlias
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.Expressions.RunOrigins
public import Whitefoot.DescribeProof.Expressions.PlacePremises
public import Whitefoot.DescribeProof.PassedParents
public import Whitefoot.DescribeProof.ReferentVersions.RunOperands

/-! # Parent operands at the formation cut (#2272)

The first read of a divided binding still has a holder at division.
A projection immediately before the slice uses its own input cut.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend HeldReferences ReferentVersions

section Sources

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
  {ref : String} {t : RefTarget} {h : Held} {tr ty : σ.Ty}

/-- A whole read or the value assigned to a binding has the
content of that binding's current version. -/
theorem holder_value (wf : st.WellFormed = true) (plain : PlainBindings st)
    {r ver : String} (mem : (r, ver) ∈ st.holdersOf ref)
    (content : contentIn (evalAll σ v st) (st.canon ref) = some h) :
    contentIn (evalAll σ v st) ver = some h := by
  have root := (holder_kind mem).1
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
  have value := holder_value wf plain mem content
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
theorem range_given_run {x : String} {b es ks}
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

/-- The projection immediately consumed by a slice cannot be a count.
The check uses the selected projected target, even for an empty slice. -/
theorem RunOrigins.slice_not_count (laws : StateLaws σ) {name len lo hi : String}
    {mode : RangeMode} {e : Term}
    (formed : (Act.slice name len ref mode lo hi tr e).formedIn st = true)
    (mem : t ∈ st.targetsOf st.nodes.length ref) (single : t.capture.isRun = false)
    (typed : (st.tyOf (st.canon ref)).bind σ.referent = some ty) : ty ≠ σ.int 64 false := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have ok := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 formed.2 t mem)).1
  unfold State.sliceFormed at ok
  cases modeEq : t.capture.mode? with
  | some m => simp [Capture.isRun, modeEq] at single
  | none =>
    rw [modeEq, typed] at ok
    dsimp only [Option.any_some] at ok
    obtain ⟨tc, cells, kind⟩ := (Option.any_eq_true _ _).1 ok
    have kind := eq_of_beq (Bool.and_eq_true_iff.1 kind).1
    intro eq
    rw [eq, laws.int_no_range tc 64 false cells] at kind
    cases kind

/-- A nonempty projection that is about to be sliced cannot use the
special read of a map's entry count. That read either has no steps,
or selects the count itself, whose type is u64. -/
private theorem slice_through (laws : StateLaws σ) (wf : st.WellFormed = true)
    {path : SPath} {p : Place} {raw : RefTarget}
    (nonempty : path ≠ []) (notCount : ty ≠ σ.int 64 false) (refers : σ.referent tr = some ty)
    (present : st.has (st.canon ref) = true) (known : st.placesKnown ref = true)
    (selected : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (part : st.partTarget (st.canon ref) path t = some raw) (placed : st.placeFormed raw tr = true)
    (found : throughReadPlace σ st v a.store ref t path = some p) :
    throughPlace σ st v a.store ref t path = some p := by
  unfold throughReadPlace at found
  rcases orElse_cases found with through | hit
  · exact through
  exfalso
  dsimp only at hit
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨word, number, _⟩ := Option.bind_eq_some_iff.mp hit
  rcases (number_shape laws number).2 with ⟨nil, _⟩ | ⟨len, es, u, value, typed, entries⟩
  · exact nonempty (StateProof.canonical_nil (List.append_eq_nil_iff.mp nil).2)
  have below : t.capture.below = [] := by
    cases eq : t.capture.below with
    | nil => rfl
    | cons hd tail =>
      rw [eq, List.cons_append] at len
      exact False.elim (nonempty (StateProof.canonical_nil (List.append_eq_nil_iff.mp (List.cons.inj len).2).2))
  rw [below, List.nil_append] at len entries
  have original : path = [.field "len"] := by
    obtain ⟨step, rfl, eq⟩ := List.map_eq_singleton_iff.mp len
    cases step <;> cases eq <;> rfl
  rw [len, ← original] at entries
  let par := t.capture.source (st.canon ref)
  have canon : st.canon par = par := by
    unfold par
    cases cap : t.capture with
    | element parent suffix =>
      have mem := (List.mem_filter.1 (show t ∈ (st.targetsOf st.nodes.length ref).filter
        (RefTarget.selected v (evalAll σ v st)) by rw [selected]; exact List.mem_cons_self)).1
      exact canon_of_has wf ((targetsOf_ok (wellFormed_iff.mp wf) st.nodes.length ref t mem).operands parent (by
        unfold RefTarget.operands
        rw [cap]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))))
    | _ => exact canon_of_has wf present
  change (st.tyOf (st.canon par)).bind σ.referent = some u at typed
  rw [canon] at typed
  have elem : raw.capture = .element par path := by
    unfold State.partTarget at part
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp part
    unfold par
    cases cap : t.capture with
    | plain =>
      change contentIn (evalAll σ v st) (st.canon (t.capture.source (st.canon ref))) = _ at value
      rw [cap] at value
      change contentIn (evalAll σ v st) (st.canon (st.canon ref)) = _ at value
      rw [canon_of_has wf present] at value
      have run := selected_range_run wf known present value selected
      rw [cap] at run
      cases run
    | element parent suffix =>
      rw [cap, Capture.below] at below
      rw [below]
      rfl
    | _ => rfl
  unfold State.placeFormed at placed
  rw [elem] at placed
  dsimp only at placed
  have result := any_typed laws (Bool.and_eq_true_iff.1 placed).2 refers
  unfold State.placeTy at result
  rw [elem] at result
  dsimp only at result
  rw [typed, Option.bind_some, ite_eq_left entries] at result
  exact notCount (Option.some.inj result.symm)

/-- A resolved single-place target supplies the prefix type independently
of the path about to be appended. -/
theorem PartSourceTyped.of_target (laws : StateLaws σ) {s : Store}
    (src : (st.tyOf (st.canon ref)).bind σ.referent = some ty)
    (at_ : targetAt σ st v s t h ty = true)
    {idx : String → Option Int} {path : SPath} {p : Place}
    (nonempty : path ≠ []) (sel : selectedPlace σ s idx ty h path = some p) :
    PartSourceTyped st ref t := by
  intro base eq
  cases Option.some.inj (src.symm.trans eq)
  obtain ⟨_, ver, rootTy, _, current, _, typed, way⟩ :=
    sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st) (tyOf := st.tyOf)
      at_ (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  cases h with
  | owned => exact False.elim way
  | range =>
    have run := way.1
    cases cap : t.capture <;> first | trivial | (rw [cap] at run; cases run)
  | ref =>
    rcases way with ⟨plain, ⟨_, prefixTy, same⟩, _⟩ | ⟨saved, _⟩ | ⟨_, _, _, word, _⟩ |
      ⟨par, below, _, parentTy, elem, _, _, source, ⟨_, prefixTy, same⟩, _⟩
    · rw [plain]
      exact ⟨ver, rootTy, current, typed, prefixTy.trans (congrArg some (laws.same_ty _ _ same).symm)⟩
    · cases cap : t.capture <;> first | trivial | (rw [cap] at saved; cases saved)
    · rw [laws.same_ty _ _ word, SavedPaths.selected_one, SavedPaths.placeBelow] at sel
      obtain ⟨step, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
      rw [ite_eq_right (show (step :: rest).isEmpty ≠ true by simp)] at sel
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨⟨_, _⟩, walk, _⟩ := Option.map_eq_some_iff.mp found
      have bad := Writes.walk_type walk
      cases step with
      | field => rw [pathTy, laws.int_no_field] at bad; cases bad
      | payload => rw [pathTy, laws.int_no_payload] at bad; cases bad
      | index => rw [pathTy, laws.int_no_element] at bad; cases bad
    · rw [elem]
      exact ⟨parentTy, source, prefixTy.trans (congrArg some (laws.same_ty _ _ same).symm)⟩

/-- A plain parent and the projection select the concatenation of
their paths. The selected place comes from the store at the projection. -/
private theorem plain_projected (laws : StateLaws σ) {s : Store} {g : Held}
    {base : σ.Ty} {path : SPath} {p : Place} {keys : List Place} {ver : String}
    (plain : t.capture = .plain) (at_ : targetAt σ st v s t g base = true)
    (sel : selectedPlace σ s (contentIndex (evalAll σ v st)) base g path = some p)
    (typed : pathTy σ base path = some ty) :
    targetAt σ st v s {t with ver, path := t.path ++ path, capture := .plain} (.ref p keys) ty = true := by
  obtain ⟨q, ks, rfl⟩ := HeldReferences.one_place at_ (by rw [plain]; rfl)
  obtain ⟨r, k, rootTy, place, root, version, type, source⟩ :=
    sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st) (tyOf := st.tyOf)
      at_ (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  rcases source with ⟨_, ⟨_, prefixTy, same⟩, parent, from_, first⟩ | ⟨saved, _⟩ |
    ⟨_, other, _⟩ | ⟨_, _, _, _, elem, _⟩
  · have parentType := prefixTy.trans (congrArg some (laws.same_ty _ _ same).symm)
    have full := HeldReferences.selected_append laws first parentType sel
    have result : pathTy σ rootTy (t.path ++ path) = some ty := by
      rw [RootTypes.pathTy_append, parentType]
      exact typed
    simp [targetAt, place, root, version, type, from_, result, full, laws.same_ty_refl]
  · rw [plain] at saved
    cases saved
  · exact (other plain).elim
  · rw [plain] at elem
    cases elem

/-- A projection below an already selected element extends its suffix.
The backing run still has the same base, distinct from the deeper place. -/
private theorem element_projected (laws : StateLaws σ) {s : Store} {g : Held}
    {base : σ.Ty} {path below : SPath} {p : Place} {keys : List Place} {ver par : String}
    (cap : t.capture = .element par below) (ordinary : t.entriesLength = false)
    (at_ : targetAt σ st v s t g base = true)
    (sel : selectedPlace σ s (contentIndex (evalAll σ v st)) base g path = some p)
    (typed : pathTy σ base path = some ty) :
    targetAt σ st v s {t with ver, capture := .element par (below ++ path)} (.ref p keys) ty = true := by
  obtain ⟨q, ks, rfl⟩ := HeldReferences.one_place at_ (by rw [cap]; rfl)
  obtain ⟨r, k, rootTy, parent, place, root, version, type, from_, way⟩ := targetAt_open at_ ordinary
  rcases way with ⟨plain, _⟩ | ⟨saved, _⟩ | ⟨par', way', sourceTy, source, elem, src, value, before, first, rest⟩
  · rw [cap] at plain
    cases plain
  · rw [cap] at saved
    cases saved
  rw [cap] at elem
  obtain ⟨rfl, rfl⟩ := Capture.element.inj elem
  have parentType := sameTy_some laws before
  have full := selected_append laws first parentType sel
  have result : pathTy σ sourceTy (below ++ path) = some ty := by
    rw [RootTypes.pathTy_append, parentType]
    exact typed
  let part := {t with ver, capture := Capture.element par (below ++ path)}
  refine (targetAt_iff (tg := part) place root version type from_ ordinary).2
    (.inr (.inr ⟨par, below ++ path, sourceTy, source, rfl, src, value, ?_, full, ?_⟩))
  · rw [result]
    exact laws.same_ty_refl ty
  rcases rest with ⟨b, es, keys', eq, run, ne⟩ | ⟨y, keys', eq, over, inside⟩
  · refine .inl ⟨b, es, keys', eq,
      runThere_alike (t := t) (t' := part) rfl rfl (fun _ h => h) run, fun e => ne ?_⟩
    obtain ⟨x, mem, above⟩ := source_covers first
    subst source
    exact below_self (covers_through (run_covers (fun y h => (run.each y h).1) mem) above) (selected_covers sel) e
  · exact .inr ⟨y, keys', eq, over, inside⟩

/-- A projection starting a new element capture keeps the parent's
root path. Only a range needs the strict descent to an element. -/
private theorem captured_projected (laws : StateLaws σ) {s : Store} {g : Held}
    {base : σ.Ty} {path : SPath} {p : Place} {keys : List Place} {par : String} {part : RefTarget}
    (root : part.root = t.root) (same : part.path = t.path)
    (cap : part.capture = .element par path) (short : part.entriesLength = false)
    (plain : t.capture ≠ .plain) (elem : ∀ x y, t.capture ≠ .element x y)
    (ordinary : t.entriesLength = false) (at_ : targetAt σ st v s t g base = true)
    (src : (st.tyOf par).bind σ.referent = some base) (value : contentIn (evalAll σ v st) par = some g)
    (sel : selectedPlace σ s (contentIndex (evalAll σ v st)) base g path = some p)
    (typed : pathTy σ base path = some ty)
    (proper : ∀ i, path = [.index i] → ∀ b es ks, g = .range b es ks → p ∈ es → b.toPlace ≠ p) :
    targetAt σ st v s part (.ref p keys) ty = true := by
  obtain ⟨r, k, rootTy, parent, place, ver, version, type, from_, way⟩ := targetAt_open at_ ordinary
  have place' : v.place part.root = some r := by rw [root]; exact place
  have ver' : st.rootVer part.root = some k := by rw [root]; exact ver
  have from' : parentIn (evalAll σ v st) (st.projectionOf part.root) r = some parent := by
    rw [root]; exact from_
  refine (targetAt_iff place' ver' version type from' short).2
    (.inr (.inr ⟨par, path, base, g, cap, src, value, ?_, sel, ?_⟩))
  · rw [typed]
    exact laws.same_ty_refl ty
  cases g with
  | owned => exact way.elim
  | ref q ks =>
    rcases way with ⟨bad, _⟩ | ⟨_, _, ⟨y, known, over⟩, inside⟩ | ⟨_, _, _, _, bad, _⟩
    · exact absurd bad plain
    · exact .inr ⟨q, ks, rfl, ⟨y, (pathPlace_alike same).trans known, over⟩, (inside_alike root).2 inside⟩
    · exact absurd bad (elem _ _)
  | range b es ks =>
    refine .inl ⟨b, es, ks, rfl, runThere_alike root same (fun x h => by rw [cap]; exact h) way.2, fun eq => ?_⟩
    obtain ⟨i, rest, z, el, e, pathEq, _, _, _, atIndex, tail⟩ := HeldReferences.selected_run.1 sel
    have mem := List.mem_of_getElem? atIndex
    have sameBase := below_self (way.2.each e mem).1 (selected_covers tail) eq
    rcases HeldReferences.selected_one.1 tail with ⟨empty, samePlace⟩ | ⟨ne, w, r, _, _, walk, endEq⟩
    · rw [empty] at pathEq
      exact proper i pathEq b es ks rfl (samePlace ▸ mem) eq
    · have loop := endEq.trans (eq.symm.trans sameBase)
      have paths : e.path ++ r = e.path := congrArg Place.path loop
      exact Writes.walk_ne_nil ne walk (by simpa using paths)

/-- Only a single subscript can stop exactly at a range element.
A nonempty suffix descends strictly in the physical path. -/
def ExtendsSelection (memo : List (String × Option Held)) (parent : String) (path : SPath) (h : Held) : Prop :=
  ∀ i, path = [.index i] → ∀ b es ks, contentIn memo parent = some (.range b es ks) →
    ∀ p keys, h = .ref p keys → p ∈ es → b.toPlace ≠ p

/-- Canonical names cannot turn a field or a longer projection into
the single subscript for which the base still needs checking. -/
theorem ExtendsSelection.canonical {memo : List (String × Option Held)} {parent : String}
    {path : SPath} (f : String → String) (proper : ExtendsSelection memo parent path h) :
    ExtendsSelection memo parent (path.canonical f) h := by
  intro i eq
  cases path with
  | nil => cases eq
  | cons step rest =>
    unfold SPath.canonical at eq
    rw [List.map_cons] at eq
    obtain ⟨first, tail⟩ := List.cons.inj eq
    obtain rfl := StateProof.canonical_nil (path := rest) (f := f) tail
    cases step with
    | index x => exact proper x rfl
    | _ => cases first

/-- Check strict descent on the selected parent before refPart supplies
its fresh inputs. The valuation belongs to the actual prefix. -/
def ParentDescent (S : State σ) (c : ArrivalAt σ) (inputs : SValuation → Prop)
    (parent : String) (path : SPath) (result : Held) : Prop :=
  ∀ u, inputs u → CoversUnder σ S c u → PassedLive.ParentValid S c u parent →
    ∀ g rt base, contentIn (evalAll σ u S) (S.canon parent) = some g →
      S.tyOf (S.canon parent) = some rt → σ.referent rt = some base →
      SelectedSource σ S u c.store parent g base →
      ExtendsSelection (evalAll σ u S) (S.canon parent) path result

/-- Only the range actually read at this cut can supply the element. -/
theorem ParentDescent.of_strict {inputs : SValuation → Prop} {path : SPath}
    (strict : ∀ u, inputs u → CoversUnder σ st a u → PassedLive.ParentValid st a u ref →
      ∀ g rt base, contentIn (evalAll σ u st) (st.canon ref) = some g →
        st.tyOf (st.canon ref) = some rt → σ.referent rt = some base →
        SelectedSource σ st u a.store ref g base → StrictRun g) :
    ParentDescent st a inputs ref path h := by
  intro u hu cu valid g rt base content typed refers selected _ _ b es ks found p _ _ mem
  exact strict u hu cu valid g rt base content typed refers selected b es ks
    (Option.some.inj (content.symm.trans found)) p mem

theorem ParentDescent.canonical {inputs : SValuation → Prop} {path : SPath}
    (proper : ParentDescent st a inputs ref path h) :
    ParentDescent st a inputs ref (path.canonical st.canon) h := by
  intro u hu cu valid g rt base content typed refers selected
  exact (proper u hu cu valid g rt base content typed refers selected).canonical st.canon

/-- The projected target names the endpoint already reached through
the parent. This uses the output valuation of the projection. -/
def ProjectedAddress (S : State σ) (w : SValuation) (name : String) (part : RefTarget) (h : Held) : Prop :=
  ∀ p ks, h = .ref p ks →
    (if part.capture == .plain then placeAtPath σ S w part.root part.path
     else (rangeAddress σ S w (S.rangeSource part.root (part.capture.source (S.canon name)))
       part.capture.below).map Prod.fst) = some p

open StateProof.ValueActs in
theorem RunOrigins.projected_part (laws : StateLaws σ) (wf : st.WellFormed = true)
    {name : String} {path : SPath}
    (formed : (Act.refPart name ref path tr).formedIn st = true)
    (nonempty : path ≠ []) (notCount : ty ≠ σ.int 64 false)
    (projects : ∀ t ∈ st.targetsOf st.nodes.length ref, t.capture.isRun = false →
      t.projection = st.projectionOf t.root)
    {c : ArrivalAt σ} {inputs : SValuation → Prop} {w : SValuation}
    (selects : BindingSelects st a inputs ref)
    (made : FromAct st (.refPart name ref path tr) a c inputs w)
    (covered : CoversUnder σ (st.perform (.refPart name ref path tr)) c w)
    (content : let T := st.perform (.refPart name ref path tr)
               contentIn (evalAll σ w T) (T.canon name) = some h)
    (refers : σ.referent tr = some ty)
    (earlier : ∀ u, inputs u → CoversUnder σ st a u → PassedLive.ParentValid st a u ref →
      st.placesKnown ref = true → ∀ parent : RefTarget, ∀ ver, st.rootVer parent.root = some ver →
      ∀ g rt base, contentIn (evalAll σ u st) (st.canon ref) = some g →
      st.tyOf (st.canon ref) = some rt → σ.referent rt = some base →
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected u (evalAll σ u st)) = [parent] →
      (∃ e, e ∈ heldPlaces g) →
      RunOrigins st u a parent.root g base ∧
        (st.holdersOf ref ≠ [] ∨ SelectedSource σ st u a.store ref g base ∧ TargetKept σ st u ref)) :
    let T := st.perform (.refPart name ref path tr)
    ∃ t, (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll σ w T)) = [t] ∧
      InputsKept T t.cond ∧ (ParentDescent st a inputs ref (path.canonical st.canon) h →
        targetAt σ T w c.store t h ty = true) ∧
      (t.capture ≠ .plain → heldWithin σ T w t (t.capture.source (T.canon name)) = true) ∧
      ProjectedAddress T w name t h ∧ RunOrigins T w c t.root h ty := by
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
  have canon := canon_of_has wf (has_of_isVal read)
  obtain ⟨raw, isRaw, placed⟩ := (Option.any_eq_true _ _).1
    (Bool.and_eq_true_iff.1 (List.all_eq_true.1 each parent mem)).2
  have through := slice_through (a := a) laws wf nonempty notCount refers (has_of_isVal read)
    known selected isRaw placed found
  obtain ⟨g, rt, base, value, typed, refer, sel⟩ := HeldReferences.through_parts through
  have src : (st.tyOf (st.canon ref)).bind σ.referent = some base := by rw [typed, Option.bind_some, refer]
  unfold State.partTarget at isRaw
  obtain ⟨ver, current, eqRaw⟩ := Option.map_eq_some_iff.1 isRaw
  -- The producer walk ends before the fresh projection inputs are supplied.
  have prior : Later st st u z := .supply wf fresh
  have k : Known st ref := RootTypes.known_of_ty (st := st) (x := ref) typed
  have inputValue := (prior.content (has_of_isVal read)).symm.trans value
  have inputOne := (filter_later prior k (has_of_isVal read)).symm.trans selected
  have occupied : ∃ e, e ∈ heldPlaces g := by
    rcases SavedPaths.selected_covers sel with ⟨e, _, rfl, _⟩ | ⟨_, _, _, e, rfl, inside, _⟩
    · exact ⟨e, List.mem_singleton_self _⟩
    · exact ⟨e, inside⟩
  obtain ⟨paths, selection⟩ :=
    earlier u admitted before valid known parent ver current g rt base inputValue typed refer inputOne occupied
  have origin := paths.later prior
  have selectedInput : SelectedSource σ st u a.store ref g base ∧ TargetKept σ st u ref := by
    rcases selection with holders | picked
    · exact selects u admitted before g rt base inputValue typed refer known
        (PassedLive.holder_valid_of valid canon holders) holders
    · exact picked
  obtain ⟨⟨actual, picked, resolved⟩, inputsKept⟩ := selectedInput
  have sameParent : actual = parent := (List.cons.inj (picked.symm.trans inputOne)).1
  subst actual
  have fit := PartSourceTyped.of_target (path := path.canonical st.canon) laws src resolved
    (fun nil => nonempty (StateProof.canonical_nil nil)) sel base src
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
  rw [targets_later after k (has_of_isVal read), selected] at kept
  have move : targetAt σ st z a.store part h ty = true → targetAt σ T w a.store part h ty = true := by
    intro hit
    have ok := partTarget_ok (wellFormed_iff.mp wf) read sub part (List.mem_filterMap.2 ⟨parent, mem, isPart⟩)
    have alike := ClauseReads.target_alike wf wf after.after (fun _ h => h) q.adds.nodes
      (fun _ => rfl) q.formal? after.inputs ok (fun _ => by rw [after.place])
      (fun ver' b hv hb => ⟨ver', by rw [q.rootVer]; exact hv, by rw [after.type (after.version hv)]; exact hb⟩) hit
    exact (alike.at_ _ _ _).trans hit
  refine ⟨part, ?_, ?_, ?_⟩
  · rw [produced_targets after.after source.node, filtered w _ kept]
  · have condition : part.cond = parent.cond := by
      unfold f State.partTarget at isPart
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 isPart
      split <;> rfl
    rw [condition]
    exact inputs_later after (inputsKept parent inputOne)
  change contentIn (evalAll σ w T) (T.canon name) = some h at content
  rw [source.canon] at content
  have val : T.isVal name = true := isVal_iff.2 ⟨_, _, source.node, rfl⟩
  have given := given_of_node wf after.after q.adds.nodes (node?_mem source.node).1
    (output.2 name val).symm (partTarget_ok (wellFormed_iff.mp wf) read sub) (filtered z _ selected) content
  have at_ := Writes.throughPlace_at through
  have post := Writes.throughPlace_at (throughPlace_later after
    (targetsOf_ok (wellFormed_iff.mp wf) st.nodes.length ref parent mem) through)
  have names := canonical_later after (known_subscripts (selectedPlace_indexed sel)).1
  rw [names, after.names ref k] at post
  unfold f State.partTarget at isPart
  obtain ⟨ver', hr, eq⟩ := Option.map_eq_some_iff.1 isPart
  have sameVer : ver' = ver := Option.some.inj (hr.symm.trans current)
  subst ver'
  obtain ⟨other, oneSource, hit⟩ := source_later prior k (has_of_isVal read)
    (s := a.store) (held := g) (ty := base) ⟨parent, inputOne, resolved⟩
  have same : other = parent := (List.cons.inj (oneSource.symm.trans selected)).1
  subst other
  cases cap : parent.capture with
  | plain =>
    have own := projects parent mem (by rw [cap]; rfl)
    rw [cap] at fit eq eqRaw
    dsimp only at eq eqRaw
    subst eq eqRaw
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
      obtain ⟨v0, rootTy, root, rootType, prefixTy⟩ := fit
      have ok : st.referencePath parent.root (parent.path ++ path) tr = true := placed
      obtain ⟨_, v1, _, _, _, _, _, root1, node, full, target, same⟩ := referencePath_spec ok
      obtain rfl := Option.some.inj (root.symm.trans root1)
      obtain rfl := Option.some.inj (rootType.symm.trans (tyOf_of_node? node))
      obtain rfl := laws.same_ty _ _ same
      obtain rfl := Option.some.inj (target.symm.trans refers)
      rw [RootTypes.pathTy_append, prefixTy] at full
      exact full
    refine ⟨fun _ => move ?_, fun bad => (bad rfl).elim, ?_, (RunOrigins.select laws origin sel pathType).later after⟩
    · exact plain_projected laws cap hit sel pathType
    intro q' keys eq
    cases eq
    rcases post with ⟨_, address⟩ | ⟨bad, _⟩
    · exact address
    · rw [cap] at bad
      cases bad
  | element par below =>
    have own := projects parent mem (by rw [cap]; rfl)
    rw [cap] at fit eq eqRaw
    dsimp only at eq eqRaw
    subst eq eqRaw
    obtain ⟨inside, r, addr⟩ : heldWithin σ st z parent par = true ∧
        ∃ r, rangeAddress σ st z (st.rangeSource parent.root par)
          (below ++ path.canonical st.canon) = some (p, r) := by
      rcases at_ with ⟨bad, _⟩ | ⟨_, within_, r, addr⟩
      · rw [cap] at bad
        cases bad
      · rw [cap] at addr within_
        exact ⟨within_, r, addr⟩
    have ordinary := heldWithin_ordinary inside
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
      obtain ⟨parentTy, sourceTy, prefixTy⟩ := fit
      unfold State.placeFormed at placed
      dsimp only at placed
      have full := any_typed laws (Bool.and_eq_true_iff.mp placed).2 refers
      unfold State.placeTy at full
      dsimp only at full
      rw [sourceTy, Option.bind_some] at full
      split at full
      · exact False.elim (notCount (Option.some.inj full.symm))
      · rw [RootTypes.pathTy_append, prefixTy] at full
        exact full
    have keptInside := (heldWithin_later after hasPar parent).trans inside
    refine ⟨fun _ => move (element_projected laws cap ordinary hit sel pathType), fun _ => keptInside,
      ?_, (RunOrigins.select laws origin sel pathType).later after⟩
    intro q' keys eq
    cases eq
    rcases post with ⟨bad, _⟩ | ⟨_, _, tail, address⟩
    · rw [cap] at bad
      cases bad
    rw [cap] at address
    exact congrArg (Option.map Prod.fst) address
  | _ =>
    rw [cap] at eq eqRaw
    dsimp only at eq eqRaw
    subst eq eqRaw
    obtain ⟨inside, r, address⟩ : heldWithin σ st z parent (st.canon ref) = true ∧
        ∃ r, rangeAddress σ st z (st.rangeSource parent.root (st.canon ref))
        (path.canonical st.canon) = some (p, r) := by
      rcases at_ with ⟨bad, _⟩ | ⟨_, within_, r, addr⟩
      · rw [cap] at bad
        simp at bad
      · rw [cap] at addr within_
        exact ⟨within_, r, addr⟩
    have ordinary := heldWithin_ordinary inside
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
    -- locationsOf compares only the choice and conditions. Neither changes
    -- when the new element capture takes its source from the operand.
    have keptInside := (heldWithin_later after (has_of_tyOf typed) parent).trans inside
    have reached : ∃ tail, rangeAddress σ T w (T.rangeSource parent.root (st.canon ref))
        (path.canonical st.canon) = some (p, tail) := by
      rcases post with ⟨bad, _⟩ | ⟨_, _, tail, atPath⟩
      · rw [cap] at bad
        simp at bad
      rw [cap] at atPath
      exact ⟨tail, atPath⟩
    refine ⟨?_, fun _ => by
      unfold heldWithin
      rw [Bool.and_eq_true]
      exact ⟨by simp [ordinary, src, selected_ordinary laws sel], (Bool.and_eq_true_iff.1 keptInside).2⟩,
      by
        intro q' keys eq
        cases eq
        obtain ⟨tail, atPath⟩ := reached
        exact congrArg (Option.map Prod.fst) atPath,
      (RunOrigins.select laws origin sel pathType).later after⟩
    intro proper
    apply move
    refine captured_projected (t := parent) (par := st.canon ref) (path := path.canonical st.canon)
      laws rfl rfl rfl ?_ (by intro bad; rw [cap] at bad; cases bad)
      (fun x y => by intro bad; rw [cap] at bad; cases bad) ordinary hit src value sel pathType ?_
    · simp [ordinary, src, selected_ordinary laws sel]
    intro i pathEq b es keys eq
    exact proper u admitted before valid g rt base inputValue typed refer ⟨parent, inputOne, resolved⟩
      i pathEq b es keys (inputValue.trans (congrArg some eq)) p ks rfl

open StateProof.ValueActs in
/-- A projection of an element of a run another step of the place formed. The run's own
targets name the storage of the element, so no selection of the run is asked for. -/
theorem RunOrigins.run_element (laws : StateLaws σ) (wf : st.WellFormed = true)
    {name : String} {path : SPath}
    (formed : (Act.refPart name ref path tr).formedIn st = true)
    (nonempty : path ≠ []) (notCount : ty ≠ σ.int 64 false)
    {c : ArrivalAt σ} {inputs : SValuation → Prop} {w : SValuation}
    (made : FromAct st (.refPart name ref path tr) a c inputs w)
    (covered : CoversUnder σ (st.perform (.refPart name ref path tr)) c w)
    (content : let T := st.perform (.refPart name ref path tr)
               contentIn (evalAll σ w T) (T.canon name) = some h)
    (refers : σ.referent tr = some ty)
    (runs : ∀ t ∈ st.targetsOf st.nodes.length ref, t.capture.isRun = true)
    (earlier : ∀ u, inputs u → CoversUnder σ st a u → PassedLive.ParentValid st a u ref →
      st.placesKnown ref = true → ∀ parent : RefTarget, ∀ ver, st.rootVer parent.root = some ver →
      ∀ g rt base, contentIn (evalAll σ u st) (st.canon ref) = some g →
      st.tyOf (st.canon ref) = some rt → σ.referent rt = some base →
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected u (evalAll σ u st)) = [parent] →
      RunOrigins st u a parent.root g base) :
    let T := st.perform (.refPart name ref path tr)
    ∃ t, (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll σ w T)) = [t] ∧
      RunOrigins T w c t.root h ty := by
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
  have run := runs parent mem
  have canon := canon_of_has wf (has_of_isVal read)
  obtain ⟨raw, isRaw, placed⟩ := (Option.any_eq_true _ _).1
    (Bool.and_eq_true_iff.1 (List.all_eq_true.1 each parent mem)).2
  have through := slice_through (a := a) laws wf nonempty notCount refers (has_of_isVal read)
    known selected isRaw placed found
  obtain ⟨g, rt, base, value, typed, refer, sel⟩ := HeldReferences.through_parts through
  have src : (st.tyOf (st.canon ref)).bind σ.referent = some base := by rw [typed, Option.bind_some, refer]
  unfold State.partTarget at isRaw
  obtain ⟨ver, current, eqRaw⟩ := Option.map_eq_some_iff.1 isRaw
  have prior : Later st st u z := .supply wf fresh
  have k : Known st ref := RootTypes.known_of_ty (st := st) (x := ref) typed
  have origin := (earlier u admitted before valid known parent ver current g rt base
    ((prior.content (has_of_isVal read)).symm.trans value) typed refer
    ((filter_later prior k (has_of_isVal read)).symm.trans selected)).later prior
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
  rw [targets_later after k (has_of_isVal read), selected] at kept
  refine ⟨part, ?_, ?_⟩
  · rw [produced_targets after.after source.node, filtered w _ kept]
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
  | plain => rw [cap] at run; cases run
  | element => rw [cap] at run; cases run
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
  obtain ⟨range, storage⟩ := earlier v admitted before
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

open KnownReferents in
theorem OperandPremises.projects_at (given : OperandPremises env start received m prior s f K fn rd q written)
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    {acts : List (Act (R.setting src))} (edge : OnEdge R src m prior s f acts st a inputs)
    (ref : String) : ∀ t ∈ st.targetsOf st.nodes.length ref, t.capture.isRun = false →
      t.projection = st.projectionOf t.root := by
  obtain ⟨_, _, h⟩ := given.premises
  obtain ⟨S, _, pre, post, _, transfer, rfl, _⟩ := edge
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨wf, good⟩ := good_along (G := sourceFixes (R.params src) (R.source src) (R.stateParams src))
    h.accepts h.reads h.laws (source_sound h.accepts h.reads h.laws)
    (source_walks R src h.accepts h.reads h.laws) hf _ S _ pre (acts ++ post) transfer
    (RootTypes.named_fn given.fn_).symm (List.append_assoc _ _ _)
  exact fun _ mem => good.projection wf mem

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

/-- Operand steps that cannot end a reference keep the whole arrival.
This uses the actual output witness, including at a constrained step. -/
theorem unended_arrival {σ : StateSetting} {S : State σ} {steps : List (Act σ)}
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

/-- An unheld reference given by the first action can only be the
original production. An aliasing read would have a holder, and a
fresh production cannot reuse its canonical name. Consequently no
action after the first can end a reference before division. -/
theorem OperandPremises.divided_unheld (given : OperandPremises env start received m prior s f K fn rd q written)
    {S : State (R.setting src)} {init rest : List (Act (R.setting src))} {act : Act (R.setting src)}
    {a c : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop} {w : SValuation}
    {ref : String} {tr ty : (R.setting src).Ty}
    (edge : OnEdge R src m prior s f (init ++ act :: rest) S a inputs)
    (taken : ActsTaken (R.setting src) S init a c inputs out)
    (evals : Formed.ArgumentActs init) {first : Act (R.setting src)} {suffix : List (Act (R.setting src))}
    (starts : init = first :: suffix) (initial : mainName first = some ref)
    (parent : ref ∈ act.divides)
    (holds : out w) (covered : CoversUnder (R.setting src) (S.applyAll init) c w)
    (typed : (S.applyAll init).tyOf ((S.applyAll init).canon ref) = some tr)
    (refers : (R.setting src).referent tr = some ty)
    (empty : (S.applyAll init).holdersOf ref = []) :
    (∀ step ∈ suffix, step.mayEnd = false) ∧
      ∀ root, S.formal? root = none → first ≠ .read ref root [] := by
  have made : ActsMake init ref := by rw [starts]; exact ⟨_, List.mem_cons_self, initial⟩
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  obtain ⟨ok, _⟩ := RootTypes.formed_append formed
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
  obtain ⟨_, _, _, next_⟩ := taken_split pre taken
  obtain ⟨d, _, _, remaining⟩ := taken_split [producer] (ys := since) next_
  obtain ⟨sameArrival, still⟩ := unended_arrival remaining (fun x mem => evals x (by simp [mem])) safe ⟨w, holds⟩
  subst d
  obtain ⟨firstOk, tailOk⟩ := RootTypes.formed_append ok
  obtain ⟨stepOk, restOk⟩ := RootTypes.formed_cons tailOk
  have well := acts_wellFormed prem.laws wf firstOk
  have well' := (RootTypes.perform_wf prem.laws (wellFormed_iff.mp well) stepOk).wellFormed
  have split : S.applyAll (pre ++ producer :: since) = ((S.applyAll pre).perform producer).applyAll since :=
    RootTypes.applyAll_append S pre (producer :: since)
  rw [split] at covered
  obtain ⟨v, _, _, later⟩ := later_of_acts prem.laws remaining well' restOk still w holds covered
  change Later ((S.applyAll pre).perform producer) (((S.applyAll pre).perform producer).applyAll since) v w at later
  rw [split] at same typed
  obtain ⟨_, typeAt⟩ := main_typed prem.laws well main stepOk
  unfold RootTypes.valueTy at typeAt
  have has_ := has_of_tyOf typeAt
  have known := main_known prem.laws well main stepOk
  rw [← same, later.type has_] at typed
  have unheld : ((S.applyAll pre).perform producer).holdersOf name = [] := by
    rw [← holders_later later known has_]
    rw [split] at empty
    unfold State.holdersOf at empty ⊢
    rw [later.names name known, same]
    exact empty
  cases pre with
  | nil =>
    have is := (List.cons.inj starts).1
    subst producer
    have eqName : ref = name := Option.some.inj (initial.symm.trans main)
    subst name
    exact ⟨(List.cons.inj starts).2 ▸ safe, unheld_not_read prem.laws well stepOk unheld⟩
  | cons head tail =>
    have is := (List.cons.inj starts).1
    subst head
    obtain ⟨read, more⟩ := RootTypes.formed_cons firstOk
    have atRead := main_known prem.laws wf initial read
    have nextW := (RootTypes.perform_wf prem.laws (wellFormed_iff.mp wf) read).wellFormed
    have keeps := keepsNames_acts prem.laws tail nextW more
    have old := keeps.known atRead
    rcases how with rfl | makes
    · exact (gives_fresh stepOk (main_gives main) old).elim
    have fresh := unheld_fresh prem.laws well stepOk (evals producer (by simp)) makes unheld typed refers
    obtain ⟨_, readTy⟩ := main_typed prem.laws wf initial read
    have has := keeps.has _ (has_of_tyOf readTy)
    rw [same, later.names ref ((keepsNames_act prem.laws well stepOk).known old),
      (keepsNames_act prem.laws well stepOk).canon old] at fresh
    have existing := (congrArg ((S.applyAll (first :: tail)).has) (keeps.canon atRead)).trans has
    cases fresh.symm.trans existing

/-- A division of the reference read at the start must still have a
holder. An unheld operand would need a live production of its canonical
name. The first read has a holder, and no later unheld act can reuse it. -/
theorem OperandPremises.divided_held (given : OperandPremises env start received m prior s f K fn rd q written)
    {S : State (R.setting src)} {init rest : List (Act (R.setting src))} {act : Act (R.setting src)}
    {a c : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop} {w : SValuation}
    {ref : String} {tr ty : (R.setting src).Ty}
    (edge : OnEdge R src m prior s f (init ++ act :: rest) S a inputs)
    (taken : ActsTaken (R.setting src) S init a c inputs out)
    (evals : Formed.ArgumentActs init) (bindingRead : FirstRead S init ref)
    (parent : ref ∈ act.divides)
    (holds : out w) (covered : CoversUnder (R.setting src) (S.applyAll init) c w)
    (typed : (S.applyAll init).tyOf ((S.applyAll init).canon ref) = some tr)
    (refers : (R.setting src).referent tr = some ty) : (S.applyAll init).holdersOf ref ≠ [] := by
  intro empty
  obtain ⟨root, tail, plain, starts⟩ := bindingRead
  have result := given.divided_unheld edge taken evals starts rfl parent holds covered typed refers empty
  exact result.2 root plain rfl

/-- With a holder established at division, start the paths at its
selected root in the state after all the operands. -/
theorem OperandPremises.divided_paths (given : OperandPremises env start received m prior s f K fn rd q written)
    {S : State (R.setting src)} {init rest : List (Act (R.setting src))} {act : Act (R.setting src)}
    {a c : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop} {w : SValuation}
    {ref : String} {tr ty : (R.setting src).Ty} {h : Held} {t : RefTarget}
    (edge : OnEdge R src m prior s f (init ++ act :: rest) S a inputs)
    (taken : ActsTaken (R.setting src) S init a c inputs out)
    (evals : Formed.ArgumentActs init) (bindingRead : FirstRead S init ref)
    (parent : ref ∈ act.divides)
    (laws : StateLaws (R.setting src)) (wellAtDivision : (S.applyAll init).WellFormed = true)
    (plain : PlainBindings (S.applyAll init)) (valid : PassedLive.ParentValid (S.applyAll init) c w ref)
    (places : (S.applyAll init).placesKnown ref = true)
    {ver : String} (current : (S.applyAll init).rootVer t.root = some ver)
    (holds : out w) (covered : CoversUnder (R.setting src) (S.applyAll init) c w)
    (value : contentIn (evalAll (R.setting src) w (S.applyAll init)) ((S.applyAll init).canon ref) = some h)
    (typed : (S.applyAll init).tyOf ((S.applyAll init).canon ref) = some tr)
    (refers : (R.setting src).referent tr = some ty)
    (one : ((S.applyAll init).targetsOf (S.applyAll init).nodes.length ref).filter
      (RefTarget.selected w (evalAll (R.setting src) w (S.applyAll init))) = [t]) :
    RunOrigins (S.applyAll init) w c t.root h ty ∧ (S.applyAll init).holdersOf ref ≠ [] := by
  have holders := given.divided_held edge taken evals bindingRead parent holds covered typed refers
  exact ⟨RunOrigins.held laws wellAtDivision plain valid holders places value typed refers one current, holders⟩

end Edge
end Kernel.DescribeProof
