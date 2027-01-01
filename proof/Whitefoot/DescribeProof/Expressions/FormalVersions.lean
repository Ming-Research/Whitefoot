module

public import Whitefoot.DescribeProof.Expressions.RunBounds
public import Whitefoot.DescribeProof.Expressions.RunSnapshots
public import Whitefoot.DescribeProof.Expressions.RunVersions
public import Whitefoot.DescribeProof.Expressions.WalkTags
public import Whitefoot.DescribeProof.LedBounds

/-!
# A place below a parameter's referent, in the version and in the store (#2272)

A run formed below a parameter asks that the version has each of its elements, under the
tags that the store has above them (`runInVersion`). The version agrees with the store at
what the contract names alone, so it has neither the elements nor the length of what the
store has. Where one path leads to one place in both (`leadsAlike`):

- both have there a value of the path's type, under the same tags (`version_part`), since
  the version has each element the parameter captured (`SliceVersion`);
- the judgment of the act that forms the run bounds the length of the version's own value
  (`VersionPart.length`): the contract names the value or its length, which then is the
  store's, or neither, and then the judgment holds of every value of the type
  (`LedAlike.fresh_read`).

So the version has each element of the run (`VersionPart.run`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.NamedPlaces

variable {σ : StateSetting}

/-- A path below the element `z` of a captured run leads on from the element the version
has there. -/
theorem address_filled {src : RangeSource} {c : String} (projected : src.projection = some c)
    {idx : String → Option Int} {base : Option Place} {q q0 : Place} {b : RunBase} {es ks : List Place}
    {refTy : Option σ.Ty} {ty el : σ.Ty} {V part : Owned} {y : String} {rest : SPath} {z : Int} {k : Path}
    (apart : placesApart es = true) (refers : refTy.bind σ.referent = some ty) (element : σ.element ty = some el)
    (index : idx y = some z) (positive : 0 ≤ z) (slot : es[z.toNat]? = some q0) (here : V.at? [z.toNat] = some part)
    (address : src.address σ idx base (some (.range b es ks)) (some (.range b es ks)) refTy (some V) (.index y :: rest) =
      some (q, k)) :
    ∃ r t, walkPath σ idx part el rest = some (r, t) ∧ k = z.toNat :: r ∧ q = ⟨q0.root, q0.path ++ r⟩ := by
  have lands := versionPath_projected projected base (b := b) (ks := ks) apart slot
  cases rest with
  | nil =>
    have same : q0 = q ∧ [z.toNat] = k := by
      cases set_ : (V.setAt [z.toNat] none).isSome with
      | true =>
        simpa [RangeSource.address, RangeSource.elementAddress, index, positive, guard, derefStep, slot, lands, refers,
          element, set_] using address
      | false =>
        simp [RangeSource.address, RangeSource.elementAddress, index, positive, guard, derefStep, slot, lands, refers,
          element, set_, option_failure] at address
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨[], el, by simp only [walkPath], rfl, by rw [List.append_nil]⟩
  | cons s rest =>
    cases walk : walkPath σ idx part el (s :: rest) with
    | none =>
      simp [RangeSource.address, RangeSource.elementAddress, index, positive, guard, derefStep, slot, lands, refers,
        element, here, walk] at address
    | some e =>
      obtain ⟨r, t⟩ := e
      have same : (⟨q0.root, q0.path ++ r⟩ : Place) = q ∧ [z.toNat] ++ r = k := by
        simpa [RangeSource.address, RangeSource.elementAddress, index, positive, guard, derefStep, slot, lands, refers,
          element, here, walk] using address
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨r, t, rfl, rfl, rfl⟩

/-- What the version `V` of a parameter's referent and the stored value `W` have at the
place `q` that `path` leads to in both. -/
structure VersionPart (st : State σ) (a : ArrivalAt σ) (v : SValuation) (root ver : String) (path : SPath) (q : Place)
    (t : σ.Ty) (V W x u : Owned) (k : Path) : Prop where
  version : contentValue (evalAll σ v st) ver = some V
  stored : ownedOf (rootContent st a root) = some W
  lands : LandsFrom (st.projectionOf root) (v.place root)
    ((st.projectionOf root).bind (contentIn (evalAll σ v st))) q k
  there : V.at? k = some x
  here : W.at? k = some u
  typed : σ.typed x t = true
  held : σ.typed u t = true
  tags : TagsKept (some W) (some V) k
  stands : Stands (some V) k
  read : st.versionRead root path = true → x = u
  measured : st.measureKnown root path "len" = true → ∀ z, σ.measure t "len" u = some z → σ.measure t "len" x = some z

theorem version_part (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (covers : CoversUnder σ st a v) {root ver : String} {path : SPath} {base t : σ.Ty}
    {d : FormalReads} (formal : st.formal? root = some d) (at_ : st.rootVer root = some ver)
    (typeVer : st.tyOf ver = some base) (pathType : pathTy σ base path = some t) (slices : SliceVersion st v root d)
    (captured : a.capture d = contentIn (evalAll σ v st) d.capture)
    {u : Owned}
    (there : ∀ h, contentIn (evalAll σ v st) d.capture = some h →
      ReferentThere σ a.store base h ∨
        (d.mode.isSome = true ∧ ElementObserved st root (path.canonical st.canon) ∧ σ.typed u t = true))
    (subs : path.subscripts.all st.readsVal = true) {q : Place} (under : placeUnder σ st v root path = some q)
    (place : formalPlace σ st v a root path = some q) (got : ownedAt a.store q = some u) :
    ∃ V W x k, VersionPart st a v root ver path q t V W x u k := by
  obtain ⟨p, atP, agrees⟩ := covers.2.2.2.1 (root, ver) (StateProof.mem_of_lookup _ at_)
  dsimp only at atP agrees
  have placeV : v.place root = some p := by
    rw [covers.2.1]
    exact atP
  have holds := versionOf_of_agreement laws agrees
  obtain ⟨ver', base', V, at', type', version, fits⟩ := slices.content
  obtain rfl := Option.some.inj (at_.symm.trans at')
  obtain rfl := Option.some.inj (typeVer.symm.trans type')
  have value : contentIn (evalAll σ v st) ver = some (.owned V) := by
    have version := version
    unfold contentValue at version
    split at version
    · next w found =>
      cases version
      exact found
    · cases version
  -- The names the path's subscripts stand for are their own.
  have has_ := subscripts_has subs
  have fixed : ∀ y ∈ SPath.subscripts (path.canonical st.canon), st.canon y = y :=
    fun y inside => canon_of_has well (has_ y inside)
  have twice : ∀ y ∈ path.subscripts, st.canon (st.canon y) = st.canon y := fun y inside =>
    fixed (st.canon y) (by
      rw [subscripts_canonical]
      exact List.mem_map_of_mem inside)
  have reads : st.versionRead root path = true → st.versionRead root (path.canonical st.canon) = true := fun yes => by
    rw [← yes]
    exact versionRead_congr rfl fun y inside => positionMatches_congr (by rw [twice y inside])
  have knows : st.measureKnown root path "len" = true → st.measureKnown root (path.canonical st.canon) "len" = true :=
    fun yes => by
      rw [← yes]
      exact measureKnown_canonical twice
  have pathType := (pathTy_canonical st.canon path base).trans pathType
  obtain ⟨h, content, selected⟩ : ∃ h, contentIn (evalAll σ v st) d.capture = some h ∧
      selectedPlace σ a.store (contentIndex (evalAll σ v st)) base h (path.canonical st.canon) = some q := by
    unfold formalPlace at place
    obtain ⟨d', same, place⟩ := Option.bind_eq_some_iff.1 place
    cases formal.symm.trans same
    obtain ⟨ty', type, place⟩ := Option.bind_eq_some_iff.1 place
    rw [at_, Option.bind_some, typeVer] at type
    cases type
    obtain ⟨h, content, place⟩ := Option.bind_eq_some_iff.1 place
    exact ⟨h, captured.symm.trans content, place⟩
  have stored_ : ∀ W, captureContents a.store h = some W → ownedOf (rootContent st a root) = some W := by
    intro W is_
    unfold rootContent
    rw [formal]
    dsimp only
    rw [captured, content, Option.bind_some, is_]
    rfl
  have projection := projection_of_formal formal
  rw [placeUnder_eq, placeV, at_] at under
  dsimp only at under
  cases mode : d.mode with
  | none =>
    rw [mode] at projection
    have none_ : st.projectionOf root = none := projection
    obtain ⟨ks, rfl⟩ : ∃ ks, h = .ref p ks := by
      have parts := holds
      unfold VersionOf at parts
      rw [formal] at parts
      obtain ⟨h', ty', content', _, captureOf, _⟩ := parts
      rw [content] at content'
      cases content'
      unfold captureTyped at captureOf
      rw [mode] at captureOf
      cases h with
      | ref q' sel =>
        simp only [Bool.and_eq_true, beq_iff_eq] at captureOf
        exact ⟨sel, by rw [captureOf.1.2]⟩
      | range _ _ => simp at captureOf
      | owned _ => cases captureOf
    obtain ⟨W, isW, typedW⟩ := (there _ content).resolve_right (fun h => by
      have projected := h.1
      rw [mode] at projected
      cases projected)
    have typedW : typedHeld σ (.owned W) base = true := typedW
    have atW : ownedAt a.store p = some W := isW
    obtain ⟨W', k, t', atW', is_, walkW, partW⟩ := selected_ref selected got
    obtain rfl := Option.some.inj (atW.symm.trans atW')
    obtain rfl := Option.some.inj ((Writes.walk_type walkW).symm.trans pathType)
    have typedV : σ.typed V base = true := by
      rw [none_] at fits
      have fits : ReadBase σ base (some V) false := fits
      exact fits V rfl
    rw [none_] at under
    dsimp only at under
    have walkV : walkPath σ (contentIndex (evalAll σ v st)) V base (path.canonical st.canon) = some (k, t') := by
      by_cases bare : (path.canonical st.canon).isEmpty = true
      · rw [List.isEmpty_iff.1 bare] at walkW ⊢
        simp only [walkPath] at walkW ⊢
        exact walkW
      · rw [ite_eq_right bare, value, typeVer] at under
        dsimp only at under
        obtain ⟨⟨k', t2⟩, walk, under⟩ := Option.bind_eq_some_iff.1 under
        dsimp only at under
        split at under
        · have same := congrArg Place.path ((Option.some.inj under).trans is_)
          obtain rfl : k' = k := List.append_cancel_left same
          rw [intIn_eq] at walk
          obtain rfl := Option.some.inj ((Writes.walk_type walk).symm.trans pathType)
          exact walk
        · cases under
    obtain ⟨x, atX, typedX⟩ := LedAlike.walk_present laws typedV walkV
    obtain ⟨u', atU, typedU⟩ := LedAlike.walk_present laws (typedHeld_owned typedW) walkW
    obtain rfl := Option.some.inj (partW.symm.trans atU)
    refine ⟨V, W, x, k, version, stored_ W isW, ?_, atX, partW, typedX, typedU,
      LedAlike.walk_tags laws (typedHeld_owned typedW) typedV walkW walkV, ?_, fun yes => ?_, fun yes z long => ?_⟩
    · rw [none_]
      exact ⟨p, placeV, is_⟩
    · by_cases bare : path.canonical st.canon = []
      · have top : k = [] := by
          rw [bare] at walkV
          simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walkV
          exact walkV.1.symm
        rw [top]
        exact stands_nil _
      · refine SavedPlaces.stands_of_present (fun w same => ?_) ?_
        · cases same
          exact partAt_unmapped (LedAlike.walk_inside laws typedV bare walkV)
        · exact Option.isSome_iff_exists.2 ⟨x, atX⟩
    · obtain ⟨V', r, _, version', is', _, part⟩ := version_at (t := st) well holds typeVer none_ rfl (.inr (reads yes))
        (fun y inside => ⟨fixed y inside, rfl⟩) selected got
      obtain rfl := Option.some.inj (version.symm.trans version')
      have same := congrArg Place.path (is_.symm.trans is')
      obtain rfl : k = r := List.append_cancel_left same
      exact Option.some.inj (atX.symm.trans part)
    · obtain ⟨V', r, x', version', walk', part, _, same⟩ := measure_version_at laws well holds typeVer
        (by rw [version]; rw [none_] at fits; exact fits) none_ (knows yes) fixed selected got pathType long
      obtain rfl := Option.some.inj (version.symm.trans version')
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (walkV.symm.trans walk'))
      obtain rfl := Option.some.inj (atX.symm.trans part)
      exact same
  | some mode' =>
    rw [mode] at projection
    have some_ : st.projectionOf root = some d.capture := projection
    have isSome_ : d.mode.isSome = true := by rw [mode]; rfl
    obtain ⟨keyed, es, ks, el, _, content', _, element, _, _⟩ := versionOf_projected holds formal isSome_ typeVer
    obtain rfl := Option.some.inj (content.symm.trans content')
    have apart : placesApart es = true := versionOf_apart holds formal content
    obtain ⟨hasCapture, refers⟩ := StateProof.formal_base laws well agrees some_ typeVer
    have source : st.rangeSource root d.capture = ⟨root, d.capture, some d.capture, []⟩ := by
      unfold State.rangeSource
      rw [some_, canon_of_has well hasCapture]
    obtain ⟨y, rest, z, el2, q0, c, r0, t', isPath, index, positive, element2, slot, atC, walkC, partC, rfl⟩ :=
      selected_range selected got
    obtain rfl := Option.some.inj (element.symm.trans element2)
    have restType : pathTy σ el rest = some t := by
      have pathType := pathType
      rw [isPath] at pathType
      simpa only [pathTy, element, Option.bind_some] using pathType
    obtain rfl := Option.some.inj ((Writes.walk_type walkC).symm.trans restType)
    obtain ⟨tagV, slots⟩ := slices.filled ver at_ _ content _ es ks rfl V version
    obtain ⟨c', hereV⟩ := Option.isSome_iff_exists.1 (slots z.toNat q0 slot)
    have typedC' : σ.typed c' el = true := by
      rw [some_] at fits
      have fits : ReadBase σ base (some V) true := fits
      obtain ⟨el3, V', element3, same, each⟩ := fits
      obtain rfl := Option.some.inj (element.symm.trans element3)
      obtain rfl := Option.some.inj same
      exact each _ _ hereV
    -- Only the enclosing element is needed in the current store.
    -- A read of that element identifies it at its original ordinal.
    have typedC : σ.typed c el = true := by
      rcases there _ content with ⟨_, _, _, _, el', element', each⟩ | ⟨_, observed, typed⟩
      · obtain rfl := Option.some.inj (element.symm.trans element')
        obtain ⟨c0, atC0, typedC⟩ := each q0 (List.mem_of_getElem? slot)
        obtain rfl := Option.some.inj (atC.symm.trans atC0)
        exact typedHeld_owned typedC
      rcases observed y rest isPath with tail | allRead | oneRead
      · subst rest
        simp only [pathTy, Option.some.injEq] at restType
        rw [← restType] at typed
        have nilPath : r0 = [] := (Prod.mk.inj (Option.some.inj walkC)).1.symm
        subst r0
        simp only [Owned.at?, Option.some.injEq] at partC
        cases partC
        exact typed
      · have same := whole_slots (t := st) holds typeVer formal isSome_ rfl (.inr allRead)
          content version z.toNat q0 slot
        cases Option.some.inj (hereV.symm.trans (same.trans atC))
        exact typedC'
      · have selectedSlot : selectedPlace σ a.store (contentIndex (evalAll σ v st)) base
            (.range ⟨p, keyed⟩ es ks) [.index y] = some q0 := by
          simp [selectedPlace, index, positive, element, guard, derefStep, slot]
        obtain ⟨U, k0, valueU, addressU, partU⟩ := version_slot (t := st) (ref := d.capture)
          (base := v.place root) well holds typeVer formal isSome_ rfl (.inr oneRead)
          (fun i mem => ⟨fixed i (by
            rw [isPath]
            have same : i = y := List.mem_singleton.mp (show i ∈ [y] from mem)
            subst i
            exact List.mem_cons_self), rfl⟩) content refers selectedSlot atC
        obtain rfl := Option.some.inj (version.symm.trans valueU)
        obtain ⟨r, _, walk, rfl, _⟩ := address_filled rfl apart refers element index positive slot hereV addressU
        have empty : r = [] := (Prod.mk.inj (Option.some.inj walk)).1.symm
        subst r
        cases Option.some.inj (hereV.symm.trans partU)
        exact typedC'
    rw [some_] at under
    dsimp only at under
    obtain ⟨⟨q', k⟩, address, same⟩ := Option.map_eq_some_iff.1 under
    dsimp only at same
    obtain ⟨address, inside⟩ := rangeAddress_spec address
    rw [source] at address inside
    dsimp only at address inside
    rw [Option.bind_some, content, at_, Option.bind_some, version] at address
    rw [at_, Option.bind_some, version] at inside
    have inside : V.partAt k = true := inside
    rw [same] at address
    have address0 := address
    rw [isPath] at address
    obtain ⟨r, t2, walkV, rfl, lands⟩ := address_filled rfl apart refers element index positive slot hereV address
    obtain rfl : r0 = r := List.append_cancel_left (congrArg Place.path lands)
    obtain rfl := Option.some.inj ((Writes.walk_type walkV).symm.trans restType)
    obtain ⟨x, partX, typedX⟩ := LedAlike.walk_present laws typedC' walkV
    obtain ⟨u', partU, typedU⟩ := LedAlike.walk_present laws typedC walkC
    obtain rfl := Option.some.inj (partC.symm.trans partU)
    have atX : V.at? (z.toNat :: r0) = some x := by
      rw [at_cons, hereV]
      exact partX
    have atCapture : (projectRange a.store es).at? [z.toNat] = some c := by
      rw [projectRange_get, slot]
      exact atC
    have atU : (projectRange a.store es).at? (z.toNat :: r0) = some u := by
      rw [at_cons, atCapture]
      exact partC
    refine ⟨V, projectRange a.store es, x, z.toNat :: r0, version, stored_ _ rfl, ?_, atX, atU, typedX, typedU, ?_, ?_,
      fun yes => ?_, fun yes n long => ?_⟩
    · rw [some_]
      exact ⟨_, es, ks, z.toNat, q0, r0, content, slot, rfl, rfl⟩
    · refine LedAlike.tags_append (p := [z.toNat]) (q := r0) (LedAlike.tags_one tagV) ?_
      show TagsKept ((projectRange a.store es).at? [z.toNat]) (V.at? [z.toNat]) r0
      rw [atCapture, hereV]
      exact LedAlike.walk_tags laws typedC typedC' walkC walkV
    · refine SavedPlaces.stands_of_present (fun w same => ?_) ?_
      · cases same
        exact partAt_unmapped inside
      · exact Option.isSome_iff_exists.2 ⟨x, atX⟩
    · obtain ⟨V', r', version', address', part⟩ := version_slot (t := st) (ref := d.capture) (base := v.place root) well
        holds typeVer formal isSome_ rfl (.inr (reads yes)) (fun y inside => ⟨fixed y inside, rfl⟩) content refers selected
        got
      obtain rfl := Option.some.inj (version.symm.trans version')
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj (address0.symm.trans address'))
      exact Option.some.inj (atX.symm.trans part)
    · obtain ⟨V', r', x', version', address', part, _, same⟩ := measure_version_slot (at0 := v.place root) laws well holds
        typeVer (by rw [version]; rw [some_] at fits; exact fits) formal isSome_ (knows yes) fixed content refers selected
        got pathType long
      obtain rfl := Option.some.inj (version.symm.trans version')
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj (address0.symm.trans address'))
      obtain rfl := Option.some.inj (atX.symm.trans part)
      exact same

section Part

variable {st : State σ} {a : ArrivalAt σ} {v : SValuation} {root ver : String} {path : SPath} {q : Place} {t el : σ.Ty}
  {V W x u : Owned} {k : Path}

/-- The length a subscript below the place is judged against is the length of the version's
own value there. -/
theorem VersionPart.length (laws : StateLaws σ) (at_ : VersionPart st a v root ver path q t V W x u k)
    (well : st.WellFormed = true) (covers : CoversUnder σ st a v) (current : st.rootVer root = some ver) {base : σ.Ty}
    (typeVer : st.tyOf ver = some base) (pathType : pathTy σ base path = some t) (element : σ.element t = some el)
    (subs : path.subscripts.all st.readsVal = true)
    (based : ∀ n, σ.measure t "len" u = some n → LengthBased σ st a v ⟨.root root, path⟩ n t) {n : Int}
    (long : σ.measure t "len" x = some n) : LengthBased σ st a v ⟨.root root, path⟩ n t := by
  by_cases reads : st.versionRead root path = true
  · rw [at_.read reads] at long
    exact based n long
  by_cases known : st.measureKnown root path "len" = true
  · obtain ⟨z, measured, _⟩ := laws.measure_present t "len" u at_.held (laws.element_len t el element)
    obtain rfl := Option.some.inj ((at_.measured known z measured).symm.trans long)
    exact based z measured
  obtain ⟨w, S, node, wellS, coversS, mem, called, ofType, _, content, keeps, bound⟩ :=
    LedAlike.fresh_read laws well covers subs current typeVer pathType (Bool.eq_false_iff.2 reads) known at_.typed
  have type : S.tyOf (S.canon (st.unused "the base read")) = some t := by
    rw [← called, ← ofType]
    exact tyOf_of_mem (wf_parts wellS).1 mem
  rw [called] at content
  exact ⟨S, w, st.unused "the base read", x, wellS, coversS, content, type, keeps, at_.typed, long, bound⟩

/-- The version has each element of a run formed at the place, under the store's tags. -/
theorem VersionPart.run (laws : StateLaws σ) (at_ : VersionPart st a v root ver path q t V W x u k)
    (covers : CoversUnder σ st a v) (current : st.rootVer root = some ver) {tc : TypeCells σ.Ty}
    (cells : σ.rangeCells = some tc) (kind : tc.rangeKind t ≠ none) (element : σ.element t = some el) {z hi : Int}
    {keys : List Place} {run : Held} (made : RunMade (some (tc.subscript t)) a.store z hi (.ref q keys) run)
    (least : 0 ≤ hi) (within : ∀ n, σ.measure t "len" x = some n → hi ≤ n) :
    runInVersion σ st v a root (some run) = true := by
  refine made_run_version laws covers cells kind element made current at_.version at_.lands at_.stands at_.there at_.typed
    (fun n long => ?_) fun j _ => ?_
  · have most := within n long
    omega
  · rw [at_.stored]
    refine LedAlike.tags_append at_.tags ?_
    show TagsKept (W.at? k) (V.at? k) _
    rw [at_.here, at_.there]
    exact LedAlike.slot_tags laws at_.held at_.typed element j

end Part

end Kernel.DescribeProof
