module

public import Whitefoot.DescribeProof.SavedPlaces.Direct

/-!
# A run of a root's path or of a referent [REF-4]

The store has the slots of a new run (`physical_slots`), and so has the version of an
ordinary root. The version of a parameter's referent can be an older one, with fewer
slots (`Fixtures/OlderVersionRuns.lean`), so the act asks that it has those of the run
(`runInVersion`). A run taken of a run needs no such condition: its elements are named
already. Its target there inherits neither the parent's join inputs nor its header
choice, and `Act.formedIn` asks that the parent has none.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs
open StateProof.NamedPlaces StateProof.SavedInput HeldReferences ReferencesSelect

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a : ArrivalAt σ}

/-- The version of a parameter's referent has each of these places among its slots. -/
def RunInVersion (S : State σ) (v : SValuation) (root : String) (es : List Place) : Prop :=
  ∀ d, S.formal? root = some d → ∀ e ∈ es, ∃ x y q k s, S.rootVer root = some x ∧
    contentValue (evalAll σ v S) x = some y ∧
    RangeSource.versionPath ⟨root, "", S.projectionOf root, []⟩ (v.place root)
      ((S.projectionOf root).bind (contentIn (evalAll σ v S))) e = some (q ++ [k]) ∧
    y.unmapped (q ++ [k]) = true ∧ y.at? q = some s ∧ k < s.partCount

theorem run_in_version {root : String} {b : RunBase} {es ks : List Place}
    (h : runInVersion σ S v a root (some (.range b es ks)) = true) :
    RunInVersion S v root es ∧ tagsAlike σ S v a root (some (.range b es ks)) = true := by
  unfold runInVersion at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  refine ⟨?_, h.2⟩
  have h := h.1
  intro d formal e mem
  rw [formal] at h
  simp only [Option.isNone_some, Bool.false_or] at h
  have h := List.all_eq_true.1 h e (List.mem_flatMap.2 ⟨_, List.mem_cons_self, mem⟩)
  obtain ⟨y, found, h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨x, ver, value⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨q, path, h⟩ := (Option.any_eq_true _ _).1 h
  rw [Bool.and_eq_true] at h
  obtain ⟨s, at_, h'⟩ := (Option.any_eq_true _ _).1 h.2
  obtain ⟨k, last, lt⟩ := (Option.any_eq_true _ _).1 h'
  have eq : q.dropLast ++ [k] = q := by
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 last
    rw [List.dropLast_concat]
  exact ⟨x, y, q.dropLast, k, s, ver, value, by rw [eq]; exact path, by rw [eq]; exact h.1, at_, of_decide_eq_true lt⟩

/-- What a quiet act leaves as it was of a root of the state before it. -/
theorem quiet_root (wf : S.WellFormed = true) (wt : T.WellFormed = true) (q : Quiet S T)
    (keeps : KeepsInputs S v w) {root x : String} (ver : S.rootVer root = some x) :
    contentValue (evalAll σ w T) x = contentValue (evalAll σ v S) x ∧
      T.projectionOf root = S.projectionOf root ∧
      (S.projectionOf root).bind (contentIn (evalAll σ w T)) =
        (S.projectionOf root).bind (contentIn (evalAll σ v S)) ∧
      rootContent T a root = rootContent S a root := by
  have content : ∀ {z}, S.has z = true → contentIn (evalAll σ w T) z = contentIn (evalAll σ v S) z :=
    fun h => content_kept wf wt q.adds.nodes keeps h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold contentValue
    rw [content (has_of_isVer (wf_rootVer wf (root, x) (mem_of_lookup _ ver)))]
  · unfold State.projectionOf
    rw [q.formal?]
  · cases hp : S.projectionOf root with
    | none => rfl
    | some c =>
      obtain ⟨d, found, _, rfl⟩ := projection_formal hp
      exact content (has_of_isVal (wf_known wf (root, d) (known_of_formal found)).2)
  · unfold rootContent
    rw [q.formal?]

theorem SlotsPresent.quiet (wf : S.WellFormed = true) (wt : T.WellFormed = true) (q : Quiet S T)
    (keeps : KeepsInputs S v w) (place : w.place = v.place) {root : String} {base : RunBase} {es : List Place} {ty : σ.Ty}
    (was : SlotsPresent S v a root base es ty) : SlotsPresent T w a root base es ty := by
  intro x ver p lands k mem
  have old : S.rootVer root = some x := (q.rootVer root).symm.trans ver
  obtain ⟨value, proj, parent, store⟩ := quiet_root (a := a) wf wt q keeps old
  rw [proj, parent, congrFun place root] at lands
  rw [value, store]
  exact was x old p lands k mem

/-- The contents of a root have the slots of a run whose capture is typed. -/
theorem run_present (laws : StateLaws σ) (cover : CoversUnder σ S a v) (caps : Captured S v a) {root : String}
    {base : RunBase} {es ks ks' : List Place} {u el target : σ.Ty} {mode : RangeMode}
    (typed : captureTyped σ target (some mode) a.store base.toPlace (.range base es ks) = true)
    (there : ReferentThere σ a.store u (.ref base.toPlace ks')) (element : σ.element u = some el)
    (inside : RunInVersion S v root es) (tags : tagsAlike σ S v a root (some (.range base es ks)) = true) :
    SlotsPresent S v a root base es u := by
  refine slotsPresent_of_store cover caps (physical_slots typed fun k _ x at_ => ?_) ?_
    fun x ver q lands k mem => tags_alike laws cover ver tags mem (lands.append (σ.toRelSetting.slotPath u k))
  · obtain ⟨x', at', ok⟩ := there
    obtain rfl := Option.some.inj (at_.symm.trans (show ownedAt a.store base.toPlace = some x' from at'))
    exact (laws.parts_unmapped u _ (Bool.and_eq_true_iff.1 ok).2).2 el k element
  · intro d formal x ver q lands k mem y hy
    obtain ⟨x', y', q', j, s, ver', hy', path, clear, at_, lt⟩ := inside d formal _ mem
    obtain rfl := Option.some.inj (ver.symm.trans ver')
    obtain rfl := Option.some.inj (hy.symm.trans hy')
    have apart := capture_apart laws cover ver
    have same := path_of_lands (src := ⟨root, "", S.projectionOf root, []⟩) apart
      (lands.append (σ.toRelSetting.slotPath u k))
    obtain same : q' ++ [j] = q ++ σ.toRelSetting.slotPath u k := Option.some.inj (path.symm.trans same)
    have stands : Stands (some y) (q' ++ [j]) := stands_at clear at_ fun _ => stands_part lt
    rw [same] at stands
    exact stands.below

theorem slice_names (laws : StateLaws σ) (name len ref : String) (mode : RangeMode) (lo hi : String) (ty : σ.Ty)
    (e : Term) : NamesAct S (.slice name len ref mode lo hi ty e) := by
  intro made wf formed _ kept a b v w cover lasts was taken output after _ _
  have same := quiet_same (by rfl) taken
  subst b
  refine was.named.slice laws wf formed kept cover lasts taken output after ?_
  intro base es ks u t content own type one
  obtain ⟨q, wt⟩ := perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl
  refine SlotsPresent.quiet wf wt.wellFormed q output.1 (after.2.1.trans cover.2.1.symm) ?_
  have valid := sliceAt_valid taken.2.2.1
  obtain ⟨tr, typed0, refers⟩ := Option.bind_eq_some_iff.1 type
  have ok := formed
  simp only [Act.formedIn, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨_, _⟩, known⟩, _⟩ := ok
  have known' : S.placesKnown (S.canon ref) = true := by
    unfold State.placesKnown
    rw [known_canon S _ (canon_of_has wf (has_of_tyOf typed0))]
    exact known
  have there : ReferentThere σ a.store u (.ref base.toPlace ks) := by
    obtain ⟨_, al, _⟩ := lasts
    rcases kept.divides ref List.mem_cons_self (by rw [type]; rfl) with held | mem
    · exact typed_holder laws wf cover al was.typed.1 (referenceValid_held valid held) held _ tr u content typed0
        refers known'
    · exact was.typed.2 _ mem _ tr u content typed0 refers known'
  obtain ⟨⟨baseTy, el, _, _, _, baseType, element, _⟩, within⟩ :=
    taken.2.2.2 fun _ _ _ eq => by rw [content] at eq; cases eq
  obtain rfl := Option.some.inj (type.symm.trans baseType)
  have sliced := taken.2.2.1
  unfold sliceAt at sliced
  dsimp only at sliced
  split at sliced
  · next target b0 slots keys _ _ =>
    simp only [Bool.and_eq_true] at sliced
    obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj (Option.some.inj (own.symm.trans (sameHeld_eq sliced.1.2)))
    have h := within t one
    rw [own] at h
    obtain ⟨inside, tags⟩ := run_in_version h
    exact run_present laws cover was.captured sliced.1.1.2 there element inside tags
  · cases sliced

/-- The value at a root's place, and its type, where the store has something there. -/
theorem ordinary_there (cover : CoversUnder σ S a v) {root ver : String} {p : Place} {ty : σ.Ty}
    (hr : S.rootVer root = some ver) (hty : S.tyOf ver = some ty) (formal : S.formal? root = none)
    (at_ : a.place root = some p) (some_ : (ownedAt a.store p).isSome = true) (ks : List Place) :
    ReferentThere σ a.store ty (.ref p ks) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 some_
  have get : a.store.get? p = some (.owned x) := by
    unfold ownedAt at hx
    split at hx
    · next eq => rw [eq, Option.some.inj hx]
    · cases hx
  exact ⟨x, hx, OwnWriteTyped.held_typed cover (mem_of_lookup _ hr) formal at_ hty _ get⟩

theorem formRange_names (laws : StateLaws σ) (params : FormalTypes S) (name len root : String) (path : SPath) (ty : σ.Ty)
    (sel : Capture) (e : Term) :
    NamesAct S (.formRange name len root path ty sel e) := by
  intro made wf formed _ kept a b v w cover lasts was taken output after _ _
  have same := quiet_same (by rfl) taken
  subst b
  have wf' := wellFormed_iff.1 wf
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, rangeOk⟩, ops⟩, _⟩, passed, selOk⟩ := formed'
  have sub : path.subscripts.all S.readsVal = true := by
    unfold State.referenceRange at rangeOk
    rw [Bool.and_eq_true] at rangeOk
    exact rangeOk.1
  obtain ⟨_, _, ranged, slots, _⟩ := id taken
  obtain ⟨tc, ver, bt, p, source, b0, g, cells, hr, hbt, at_, hs, hb, selection, own, target, el, refers, elem, captured⟩ :=
    rangeAt_parts ranged
  obtain ⟨baseTy, hty, typed⟩ := Option.bind_eq_some_iff.1 hbt
  obtain ⟨mode, isMode⟩ : ∃ mode, (sel.canonical S.canon).mode? = some mode := by
    cases sel <;> first
      | (cases selOk; done)
      | exact ⟨_, rfl⟩
  have isRun : (sel.canonical S.canon).isRun = true := by
    unfold Capture.isRun
    rw [isMode]
    rfl
  rw [isMode] at captured
  obtain ⟨b1, es, ks, rfl⟩ : ∃ b1 es ks, g = .range b1 es ks := by
    cases g with
    | owned _ => cases captured
    | range b1 es ks => exact ⟨b1, es, ks, rfl⟩
    | ref q ks => simp [captureTyped] at captured
  obtain rfl : b0 = b1.toPlace := by
    have h := captured
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.2
  let tg : RefTarget := ⟨[], root, ver, path.canonical S.canon, sel.canonical S.canon, S.projectionOf root, none, false, false, (S.formal? root).isNone⟩
  have node : (S.perform (.formRange name len root path ty sel e)).node? name =
      some ⟨name, .val (.ref [tg]), ty⟩ := by
    show (S.formRange name len root path ty sel (S.canonTerm e)).node? name = _
    unfold State.formRange
    rw [hr]
    exact RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  obtain ⟨q, wt⟩ := perform_quiet laws wf' _ formed rfl
  have wt := wt.wellFormed
  have mem := (node?_mem node).1
  have hasT := has_of_mem mem
  have member : tg ∈ (S.perform (.formRange name len root path ty sel e)).targetsOf
      (S.perform (.formRange name len root path ty sel e)).nodes.length name := by
    rw [ReadKey.targetsOf_node wt mem]
    exact List.mem_cons_self
  refine was.named.formed laws wf formed rfl cover lasts taken output after (name := name) rfl node (fun x hx => ?_) ?_
  · rw [List.mem_singleton.1 hx]
    exact rootTarget_ok wf' hr sub ops
  intro t ht _ g given
  obtain rfl : t = tg := List.mem_singleton.1 ht
  obtain rfl := given_run isRun own given
  have placeKept := after.2.1.trans cover.2.1.symm
  by_cases part : ∃ mode lo hi ref, sel = .interval mode lo hi (some ref)
  · -- Some of the elements of a run.
    obtain ⟨mode, lo, hi, ref, rfl⟩ := part
    dsimp only at selOk
    simp only [Bool.and_eq_true] at selOk
    obtain ⟨⟨⟨_, known⟩, sameTy⟩, each⟩ := selOk
    have typed0 := sameTy_some laws sameTy
    have has := has_of_tyOf typed0
    have canon := canon_of_has wf has
    obtain ⟨b2, es2, ks2, eq, _, es', ks', l, h1, content, _, _, _, _, _, _, some_⟩ :=
      selectionAt_run (memo := evalAll σ v S) laws cells (fun none_ => by cases none_) selection
    obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj eq
    have isRef : S.readsVal ref = true := by
      refine List.all_eq_true.1 ops ref ?_
      exact List.mem_append_right _ List.mem_cons_self
    have valid : S.holdersOf ref ≠ [] → heldReferenceValid S a v ref = true := fun held =>
      rangeAt_parent ranged rfl canon held
    obtain ⟨A, al, follows⟩ := lasts
    have known' : S.placesKnown (S.canon ref) = true := by
      unfold State.placesKnown
      rw [known_canon S _ canon]
      exact known
    have track := numbers_divided laws wf kept cover al (fun x hx => (follows x hx).2) (ref := ref) List.mem_cons_self valid
    have tracked : Tracked σ S v a.store A (S.canon ref) := by
      rcases track with ⟨ok, _⟩ | ⟨_, _, val, _⟩ | here
      · exact ok
      · rw [content] at val
        cases val
      · obtain ⟨_, _, was⟩ := here _ _ _ content typed0 refers known'
        obtain ⟨_, _, bad⟩ := was.ref
        cases bad
    obtain ⟨u, memU, one, _⟩ := tracked_target wf isRef known tracked content typed0 refers
    have alike := List.all_eq_true.1 each u memU
    simp only [Bool.and_eq_true, beq_iff_eq] at alike
    obtain ⟨⟨⟨⟨sameRoot, _⟩, _⟩, noCond⟩, noChoice, _⟩ := alike
    have refer : ((S.tyOf (S.canon ref)).bind σ.referent).isSome = true := by
      rw [typed0, Option.bind_some, refers]
      rfl
    have source : NamedValue S v a (S.canon ref) := by
      rcases kept.divides ref List.mem_cons_self refer with held | made
      · exact was.named.1.held laws wf al (valid held) held
      · exact was.named.2 _ made
    rw [← targetsOf_canon _ canon] at one
    rcases source known' refer u one _ content with named | ⟨_, _, _, word, eq, _⟩
    case inr => cases eq
    obtain ⟨⟨ev, rootVer, names⟩, level, _⟩ := named.quiet wf wt q output.1 placeKept has
    rw [sameRoot] at rootVer names level
    have cap : tg.capture = .interval mode (S.canon lo) (S.canon hi) (some (S.canon ref)) := rfl
    have fixedU : u.cond = [] ∧ u.choice = none :=
      ⟨List.isEmpty_iff.1 noCond, Option.isNone_iff_eq_none.1 noChoice⟩
    rw [some_]
    refine ⟨⟨ev, rootVer, ?_⟩, sourced_run rfl (Under.part level fun _ h => run_part h)⟩
    refine NamesHeld.sliced (y := S.canon ref) wt hasT member cap (names.weaken ?_ fun _ h => h) ?_ _ _
    · rw [Locations.locations_in u wf wt q.adds.nodes has, Locations.locations_in tg wf wt q.adds.nodes has]
      refine Locations.filtered_mono (f := State.onTargetPath u) (g := State.onTargetPath tg) wf has fun x ok => ?_
      simp only [State.onTargetPath, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
        fixedU.1, fixedU.2] at ok ⊢
      exact ok
    · rw [tyOf_of_mem (wf_parts wt).1 mem, tyOf_cases wf wt q.adds.nodes (.inl has), typed0]
  · have noParent : (sel.canonical S.canon).parent? = none := by
      cases sel with
      | interval mode lo hi par =>
        cases par with
        | none => rfl
        | some ref => exact absurd ⟨mode, lo, hi, ref, rfl⟩ part
      | element _ _ | entries _ _ => cases selOk
      | _ => rfl
    have whole : path = [] → S.projectionOf root = none := by
      intro empty
      have cond : ((S.formal? root).isNone || S.formalsRooted && ((S.projectionOf root).isNone || !path.isEmpty)) = true := by
        cases sel with
        | interval mode lo hi par =>
          cases par with
          | none => exact selOk
          | some ref => exact absurd ⟨mode, lo, hi, ref, rfl⟩ part
        | page _ => exact selOk
        | segment _ => exact selOk
        | all => exact selOk
        | _ => cases selOk
      subst empty
      rw [Bool.or_eq_true, Bool.and_eq_true] at cond
      rcases cond with none_ | ⟨_, none_⟩
      · unfold State.projectionOf
        rw [Option.isNone_iff_eq_none.1 none_]
        rfl
      · simpa using none_
    obtain ⟨_, al, _⟩ := lasts
    obtain ⟨p', parent, stand, at', _, leads⟩ := root_spots wf cover al hr hty (source_valid hs) passed
    obtain rfl := Option.some.inj (at'.symm.trans at_)
    have chosen := base_selected stand hr hty at_ hs whole leads hb
    have onStore := selection_there noParent selection
    obtain ⟨⟨ty1, el1, b2, es2, ks2, eq1, elem0, newType, own', below⟩, alike, fits⟩ := slots fun r _ _ _ some_ => by
      rw [noParent] at some_
      cases some_
    rw [own] at fits
    obtain ⟨fits, tags⟩ := run_in_version fits
    obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj (Option.some.inj (own.symm.trans own'))
    obtain ⟨ver', baseTy', hr', hty', typed'⟩ := versionType_spec eq1
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    obtain rfl := Option.some.inj (hty.symm.trans hty')
    have typed1 : pathTy σ baseTy (path.canonical S.canon) = some ty1 := by rw [pathTy_canonical]; exact typed'
    -- What the paths of the root start from, and the base the path selects there.
    obtain ⟨g1, starts, there, sel1⟩ : ∃ g1, Starts S v root g1 ∧ ReferentThere σ a.store baseTy g1 ∧
        selectedPlace σ a.store (contentIndex (evalAll σ v S)) baseTy g1 (path.canonical S.canon) = some b1.toPlace := by
      cases formal : S.formal? root with
      | none =>
        rcases stand.kind with ⟨proj, ks', rfl⟩ | ⟨c, _, _, _, some_, _⟩
        · refine ⟨_, .inl ⟨proj, _, ks', stand.place, rfl⟩, ordinary_there cover hr hty formal at_ ?_ ks', chosen⟩
          rcases HeldReferences.selected_one.1 chosen with ⟨_, same⟩ | ⟨_, x, _, _, held, _⟩
          · rw [same]
            exact onStore
          · rw [held]
            rfl
        · unfold State.projectionOf at some_
          rw [formal] at some_
          cases some_
      | some d =>
        obtain ⟨g1, captured, there⟩ := typed_capture wf cover al params was.typed.1 hr formal hty (source_valid hs) passed
        have form := (leads (by rw [formal]; rfl) path).trans chosen
        simp only [formalPlace, formal, hr, hty, captured, Option.bind_eq_bind, Option.bind_some] at form
        exact ⟨g1, formal_starts cover was.captured hr formal captured, there, form⟩
    have runs : tg.capture.mode?.isSome = true := by
      rw [show tg.capture.mode? = some mode from isMode]
      rfl
    have level : Sourced (S.perform (.formRange name len root path ty sel e)) w a tg (.range b1 es ks) :=
      sourced_run runs (under_run below)
    -- Nothing is to be named of an empty run, whose version may have no content.
    by_cases empty : es = []
    · subst empty
      refine ⟨⟨ver, (q.rootVer root).trans hr, ?_⟩, level⟩
      intro z hz
      cases (show z ∈ [] from hz)
    obtain ⟨e0, some0⟩ := List.exists_mem_of_ne_nil _ empty
    have named : contentValue (evalAll σ v S) ver = ownedOf (rootContent S a root) ∨
        placeAtPath σ S v root (path.canonical S.canon) = some b1.toPlace := by
      cases formal : S.formal? root with
      | none => exact .inl (ordinary_content cover hr formal)
      | some d =>
        refine .inr ?_
        unfold leadsAlike at alike
        rw [formal] at alike
        have alike : placeUnder σ S v root path = formalPlace σ S v a root path := by simpa using alike
        exact alike.trans ((leads (by rw [formal]; rfl) path).trans chosen)
    have value : S.projectionOf root = none → ∃ y, contentValue (evalAll σ v S) ver = some y := by
      intro proj
      cases formal : S.formal? root with
      | none =>
        obtain ⟨x, hx, _⟩ := there
        rcases starts with ⟨_, p1, _, place, rfl⟩ | ⟨_, _, _, _, some_, _⟩
        · refine ⟨x, ?_⟩
          rw [ordinary_content cover hr formal, root_storeView cover was.captured hr, proj]
          show (v.place root).bind (ownedAt a.store) = _
          rw [place]
          exact hx
        · rw [proj] at some_
          cases some_
      | some d =>
        obtain ⟨x, y, _, _, _, hx, hy, _⟩ := fits d formal e0 some0
        obtain rfl := Option.some.inj (hr.symm.trans hx)
        exact ⟨y, hy⟩
    obtain ⟨q1, lands, walk⟩ := direct_walk laws wf cover was.captured hr hty starts named sel1 there value typed1
    have present := run_present laws cover was.captured captured
      (typed_selection laws ks sel1 typed1 there) elem0 fits tags
    refine ⟨NamedReference.after wf wt q output.1 placeKept (root := root) hr ?_, level⟩
    rw [hty, tyOf_of_mem (wf_parts wt).1 mem]
    refine NamesHeld.direct_run (t := tg) (mode := mode) (steps := tg.capture.steps)
      (keyed := Locations.keyedRef (S.perform (.formRange name len root path ty sel e)) name) ?_ (capture_apart laws cover hr) lands
      walk elem0 newType below (fun k hk => (present ver hr q1 lands k hk).2) fun k hk => (present ver hr q1 lands k hk).1
    have loc := locations_direct wt hasT member noParent fun l eq => by
      rw [show sel.canonical S.canon = .saved l from eq] at isRun noParent
      cases sel <;> first
        | (cases selOk; done)
        | (cases eq; done)
    rw [show tg.capture.mode? = some mode from isMode] at loc
    exact loc

end Kernel.DescribeProof.SavedPlaces
