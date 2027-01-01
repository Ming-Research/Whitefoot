module

public import Whitefoot.DescribeProof.Expressions.FormalVersions
public import Whitefoot.DescribeProof.Expressions.RunKnownRoots

/-!
# A run of the storage below a parameter's referent (#2272)

`RunActsOf.of_formal` is what the walk of a run asks of the act that forms it, where the run
is taken of a place that a reference leads to and the acts know the root the reference is to
as a parameter's referent. The act goes to the place by that root. The path leads to the
place from what the parameter captured, at the base's own cut (`formal_base`) and, as the
acts of the endpoints leave the captured places there, after them (`FormalAt`). Each length
the act is judged against is then the one of the storage, or of the version's own value
there, so the run lies in both (`version_part`, `VersionPart.run`). Its key sets are those
the parameter was passed with (`BindingKeys.of_binding`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend RootTypes

/-! ## Selection where the places of a reference are there -/

section Selected

variable {σ : StateSetting}

/-- What a path selects from a reference whose places hold values has a value. -/
theorem selected_present (laws : StateLaws σ) {S : Store} {idx : String → Option Int} {ty : σ.Ty} {h : Held}
    {path : SPath} {e : Place} (there : ReferentThere σ S ty h) (selected : selectedPlace σ S idx ty h path = some e) :
    ∃ u, ownedAt S e = some u := by
  have under : ∀ {p : Place} {w : Owned} {el : σ.Ty} {tail : SPath}, ownedAt S p = some w → σ.typed w el = true →
      SavedPaths.placeBelow σ S idx p el tail = some e → ∃ u, ownedAt S e = some u := by
    intro p w el tail here typed below
    unfold SavedPaths.placeBelow at below
    split at below
    · cases below
      exact ⟨w, here⟩
    · rw [here, Option.bind_some] at below
      obtain ⟨⟨r, t⟩, walk, is_⟩ := Option.map_eq_some_iff.1 below
      cases is_
      obtain ⟨u, part, _⟩ := LedAlike.walk_present laws typed walk
      exact ⟨u, owned_of_get (get_part (ownedAt_get here) part)⟩
  obtain ⟨w, is_, held⟩ := there
  cases h with
  | owned _ => cases selected
  | ref p ks =>
    have here : ownedAt S p = some w := is_
    rw [SavedPaths.selected_one] at selected
    exact under here (typedHeld_owned (show typedHeld σ (.owned w) ty = true from held)) selected
  | range b es ks =>
    obtain ⟨_, _, el, element, each⟩ := held
    cases path with
    | nil => cases selected
    | cons step tail =>
      cases step with
      | field _ => cases selected
      | payload _ _ => cases selected
      | index x =>
        obtain ⟨z, el', e0, _, _, element', slot, below⟩ := SavedPaths.selected_element S idx ty b es ks x tail selected
        obtain rfl := Option.some.inj (element.symm.trans element')
        obtain ⟨w0, here, typed⟩ := each e0 (List.mem_of_getElem? slot)
        exact under here (typedHeld_owned typed) below

/-- A store that has lost whole roots alone selects the same where those of the reference's
places are still there. -/
theorem selected_still {s u : Store} (left : Emptied s u) {idx : String → Option Int} {ty : σ.Ty} {h : Held}
    {path : SPath} {e : Place} (there : ReferentThere σ u ty h) (selected : selectedPlace σ s idx ty h path = some e) :
    selectedPlace σ u idx ty h path = some e := by
  have under : ∀ {p : Place} {w : Owned} {el : σ.Ty} {tail : SPath}, ownedAt u p = some w →
      SavedPaths.placeBelow σ s idx p el tail = some e → SavedPaths.placeBelow σ u idx p el tail = some e := by
    intro p w el tail here below
    unfold SavedPaths.placeBelow at below ⊢
    rw [owned_filled left here] at below
    rw [here]
    exact below
  obtain ⟨w, is_, held⟩ := there
  cases h with
  | owned _ => cases selected
  | ref p ks =>
    rw [SavedPaths.selected_one] at selected ⊢
    exact under (show ownedAt u p = some w from is_) selected
  | range b es ks =>
    obtain ⟨_, _, _, _, each⟩ := held
    cases path with
    | nil => cases selected
    | cons step tail =>
      cases step with
      | field _ => cases selected
      | payload _ _ => cases selected
      | index x =>
        obtain ⟨z, el, e0, index, low, element, slot, below⟩ :=
          SavedPaths.selected_element s idx ty b es ks x tail selected
        obtain ⟨w0, here, _⟩ := each e0 (List.mem_of_getElem? slot)
        exact SavedPaths.selected_element_of u b ks index low element slot (under here below)

/-- An offset typed before the acts of operands is typed after them. -/
theorem offset_kept {act : ActId} {S T : State σ} {a b : Store} {v w : SValuation} (A : AfterTaken act S T a b v w)
    {y : String} (typed : OffsetTyped S v y) : OffsetTyped T w y := by
  obtain ⟨z, content, valued⟩ := typed
  obtain ⟨_, type⟩ := tyOf_of_node (node_of_content content)
  have has_ := has_of_tyOf type
  have canon := A.carried.names y (RootTypes.known_of_ty type)
  refine ⟨z, ?_, fun h t content' type' => ?_⟩
  · rw [canon, A.carried.content has_]
    exact content
  · rw [canon, A.carried.content has_] at content'
    rw [canon, A.carried.type has_] at type'
    exact valued h t content' type'

/-- A path selects after the acts of operands what it selected before them, where the places
of the reference are still there. -/
theorem selected_kept {act : ActId} {S T : State σ} {a b : Store} {v w : SValuation} (A : AfterTaken act S T a b v w)
    {front : SPath} (known : ∀ y ∈ SPath.subscripts front, ∃ ty, S.tyOf (S.canon y) = some ty) {ty : σ.Ty} {h : Held}
    {e : Place} (there : ReferentThere σ b ty h)
    (selected : selectedPlace σ a (contentIndex (evalAll σ v S)) ty h (front.canonical S.canon) = some e) :
    selectedPlace σ b (contentIndex (evalAll σ w T)) ty h (front.canonical T.canon) = some e := by
  have canon : front.canonical T.canon = front.canonical S.canon := canonical_alike front fun y mem => by
    obtain ⟨_, typed⟩ := known y mem
    exact A.carried.names y (RootTypes.known_of_ty typed)
  rw [canon]
  refine (selectedPlace_congr fun x mem => ?_).trans (selected_still A.store there selected)
  rw [subscripts_canonical] at mem
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mem
  obtain ⟨_, typed⟩ := known y hy
  exact A.carried.index (has_of_tyOf typed)

end Selected

/-! ## The storage after the endpoints -/

/-- What the cut after a run's endpoints has of the storage at the end of `path` below the
parameter's referent `r`, where the walk found the base `h` of the run. -/
structure FormalAt {σ : StateSetting} (r : String) (path : SPath) (d : FormalReads) (T : State σ) (a : ArrivalAt σ)
    (v : SValuation) (h : Held) (e : Place) (source : Held) (ver : String) (base t : σ.Ty) (part : Owned) : Prop where
  found : h = .ref e source.selectors
  formal : T.formal? r = some d
  valid : formalValid T a r = true
  capture : a.capture d = some source
  captured : a.capture d = contentIn (evalAll σ v T) d.capture
  version : T.rootVer r = some ver
  type : T.tyOf ver = some base
  based : VersionTyped T v r
  there : ReferentThere σ a.store base source
  selected : selectedPlace σ a.store (contentIndex (evalAll σ v T)) base source (path.canonical T.canon) = some e
  under : placeUnder σ T v r path = some e
  here : ownedAt a.store e = some part
  pathType : pathTy σ base path = some t
  offsets : ∀ y ∈ SPath.subscripts path, OffsetTyped T v y

section At

variable {σ : StateSetting} {r : String} {path : SPath} {d : FormalReads} {T : State σ} {a : ArrivalAt σ} {v : SValuation}
  {h source : Held} {e : Place} {ver : String} {base t : σ.Ty} {part : Owned}

theorem FormalAt.leads (A : FormalAt r path d T a v h e source ver base t part) :
    formalPlace σ T v a r path = some e := by
  unfold formalPlace
  simp only [A.formal, A.version, A.type, A.capture, Option.bind_eq_bind, Option.bind_some]
  exact A.selected

theorem FormalAt.reads (laws : StateLaws σ) (covers : CoversUnder σ T a v)
    (A : FormalAt r path d T a v h e source ver base t part) : FormalReadAt σ T v a r path e part d := by
  refine formal_reads_at laws covers A.formal A.valid A.captured A.leads (fun h' ty capture type => ?_) (ownedAt_get A.here)
  obtain rfl := Option.some.inj (A.capture.symm.trans capture)
  rw [A.version, Option.bind_some, A.type] at type
  obtain rfl := Option.some.inj type
  exact A.there

/-- The root's own place is what the parameter captured, where that is one place, and then it
is no parameter of a type of runs. -/
theorem FormalAt.place (laws : StateLaws σ) (covers : CoversUnder σ T a v)
    (A : FormalAt r path d T a v h e source ver base t part) :
    ∃ p, a.place r = some p ∧ ∀ q ks, source = .ref q ks → q = p ∧ d.mode.isNone = true := by
  obtain ⟨p, at_, agrees⟩ := covers.2.2.2.1 (r, ver) (StateProof.mem_of_lookup _ A.version)
  dsimp only at at_ agrees
  refine ⟨p, at_, fun q ks is_ => ?_⟩
  have version := versionOf_of_agreement laws agrees
  unfold VersionOf at version
  rw [A.formal] at version
  obtain ⟨h2, ty2, content2, _, typed2, _⟩ := version
  rw [← A.captured, A.capture] at content2
  cases content2
  subst is_
  unfold captureTyped at typed2
  simp only [Bool.and_eq_true, beq_iff_eq] at typed2
  exact ⟨typed2.1.2.symm, typed2.1.1⟩

/-- A referent that is a run is reached by an offset. -/
theorem FormalAt.starts (laws : StateLaws σ) (covers : CoversUnder σ T a v)
    (A : FormalAt r path d T a v h e source ver base t part) :
    d.mode.isNone = true ∨ ∃ i tail, path = .index i :: tail := by
  have selected := A.selected
  cases source with
  | owned _ => cases selected
  | ref q ks =>
    obtain ⟨_, _, one⟩ := A.place laws covers
    exact .inl (one q ks rfl).2
  | range _ _ _ =>
    cases path with
    | nil => cases selected
    | cons step tail =>
      cases step with
      | index i => exact .inr ⟨i, tail, rfl⟩
      | field _ => cases selected
      | payload _ _ => cases selected

/-- The path leads to the storage from what the parameter captured. -/
theorem FormalAt.run_base (laws : StateLaws σ) (covers : CoversUnder σ T a v)
    (A : FormalAt r path d T a v h e source ver base t part) {p : Place} (at_ : a.place r = some p) :
    ∀ ver', T.rootVer r = some ver' → runBase σ T v a ver' p source (path.canonical T.canon) = some e := by
  intro ver' version
  obtain rfl := Option.some.inj (A.version.symm.trans version)
  unfold runBase
  by_cases bare : (path.canonical T.canon).isEmpty = true
  · rw [ite_eq_left bare]
    have selected := A.selected
    rw [List.isEmpty_iff.1 bare] at selected
    cases source with
    | owned _ => cases selected
    | range _ _ _ => cases selected
    | ref q ks =>
      obtain ⟨_, at', one⟩ := A.place laws covers
      obtain rfl := Option.some.inj (at_.symm.trans at')
      obtain ⟨rfl, _⟩ := one q ks rfl
      exact selected
  · rw [ite_eq_right bare, A.type, Option.bind_some]
    exact A.selected

end At

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The judgments of the act that forms the run read the length of what the store has. -/
theorem FormalAt.lengths (given : OperandPremises env start received m prior s f K fn rd q written) {act : Act (R.setting src)}
    {later : List (Act (R.setting src))} {r : String} {path : SPath} {d : FormalReads} {T : State (R.setting src)}
    {c : ArrivalAt (R.setting src)} {out : SValuation → Prop} (edge : Kernel.OnEdge R src m prior s f (act :: later) T c out)
    (uses : act.place? = some ⟨.root r, path⟩) {v : SValuation} (covers : CoversUnder (R.setting src) T c v)
    {h source : Held} {e : Place} {ver : String} {base t : (R.setting src).Ty} {part : Owned}
    (A : FormalAt r path d T c v h e source ver base t part) :
    path.subscripts.all T.readsVal = true ∧ (path ≠ [] ∨ T.startsInRun (.root r) = false) ∧
      (R.setting src).typed part t = true ∧ ∀ n, (R.setting src).measure t "len" part = some n →
        LengthBased (R.setting src) T c v ⟨.root r, path⟩ n t := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨well, _⟩ := edge.formed prem.accepts prem.reads prem.laws
  have type : T.versionType r path = some t := (versionType_at well A.version A.type path).trans A.pathType
  have read := A.reads prem.laws covers
  have typed := read.fits t type
  have starts := A.starts prem.laws covers
  have below : ∀ d', T.formal? r = some d' → FormalReadAt (R.setting src) T v c r path e part d' := fun d' formal => by
    rw [A.formal] at formal
    cases formal
    exact read
  obtain ⟨based, subs⟩ := root_based given (rest := []) (later := act :: later) edge covers (fun y mem => by
      obtain ⟨_, content, _⟩ := A.offsets y mem
      exact tyOf_of_node (node_of_content content)) ⟨[], act, later, [], rfl, by rw [List.append_nil]; exact uses⟩ A.under
    A.here type (fun d' formal => by
      rw [A.formal] at formal
      cases formal
      exact starts) below
  refine ⟨subs, ?_, typed, fun n long => length_root prem.laws well covers based typed long subs type
    (measure_held prem.laws well covers subs (ownedAt_get A.here) (fun ty' type' => by
      rw [type] at type'
      cases type'
      exact ⟨n, long⟩) below fun _ => A.based)⟩
  rcases starts with single | ⟨i, tail, rfl⟩
  · refine .inr ?_
    unfold State.startsInRun
    dsimp only
    have none_ : T.projectionOf r = none := by
      simp [projection_of_formal A.formal, Option.isNone_iff_eq_none.1 single]
    rw [none_]
    rfl
  · exact .inl (by simp)

/-- The storage that the path from what a parameter captured leads to at a cut is there after
the acts of operands, where the act after them goes to it. -/
theorem formal_kept (given : OperandPremises env start received m prior s f K fn rd q written)
    (P : ThroughPremises R src m prior s f fn rd q written) {act : Act (R.setting src)}
    {rest later : List (Act (R.setting src))} {S : State (R.setting src)} {c0 c : ArrivalAt (R.setting src)}
    {mid out : SValuation → Prop} (edge : Kernel.OnEdge R src m prior s f (rest ++ act :: later) S c0 mid)
    (taken : ActsTaken (R.setting src) S rest c0 c mid out) (empties : EmptiesAll rd.names rest)
    (placed : NamesPlaced rd.names f.readAct (S.applyAll rest) c out)
    (row : ∃ recorded, InRow R src m prior s f recorded (act :: later) (S.applyAll rest) c out) {root : String}
    {path : SPath} (uses : act.place? = some ⟨.root root, path⟩) {d : FormalReads}
    (formal : (S.applyAll rest).formal? root = some d) {t : (R.setting src).Ty}
    (type : (S.applyAll rest).versionType root path = some t) {h : Held}
    (before : ∀ u, mid u → CoversUnder (R.setting src) S c0 u → ∃ e,
      formalPlace (R.setting src) S u c0 root path = some e ∧ (∀ source, c0.capture d = some source → h = .ref e source.selectors) ∧
        ∀ y ∈ SPath.subscripts path, OffsetTyped S u y)
    {v : SValuation} (holds : out v) (covers : CoversUnder (R.setting src) (S.applyAll rest) c v) :
    ∃ e source ver base part, FormalAt root path d (S.applyAll rest) c v h e source ver base t part := by
  obtain ⟨_, _, prem⟩ := given.premises
  have edgeT := onEdge_after edge taken
  have wellT := (edgeT.formed prem.accepts prem.reads prem.laws).1
  obtain ⟨_, rowT⟩ := row
  have here_ : StandCut R src m prior s f rd [] (act :: later) (S.applyAll rest) c out :=
    ⟨edgeT, EmptiesAll.nil, c, out, _, .nil _ _ _, rowT⟩
  obtain ⟨_, _, _, formals, captures, u, hu, cu, _, after⟩ := operands_after given edge taken empties placed holds covers
  have formal0 : S.formal? root = some d := (formals root).symm.trans formal
  obtain ⟨e, leads0, found, offsets0⟩ := before u hu cu
  -- What the parameter captured, from which the path leads to the place.
  unfold formalPlace at leads0
  obtain ⟨d', same, leads0⟩ := Option.bind_eq_some_iff.1 leads0
  obtain rfl := Option.some.inj (formal0.symm.trans same)
  obtain ⟨base1, typeR, leads0⟩ := Option.bind_eq_some_iff.1 leads0
  obtain ⟨source, capture0, selected0⟩ := Option.bind_eq_some_iff.1 leads0
  obtain ⟨ver, version0, type0⟩ := Option.bind_eq_some_iff.1 typeR
  have versionT : (S.applyAll rest).rootVer root = some ver := by
    rcases after.roots root with same | ⟨_, own, _⟩
    · exact same.trans version0
    · rw [formal0] at own
      cases own
  have typeT : (S.applyAll rest).tyOf ver = some base1 :=
    (after.carried.type (after.carried.version version0)).trans type0
  have captureT : c.capture d = some source := (captures d).trans capture0
  have thereT : ReferentThere (R.setting src) c.store base1 source :=
    P.live.passed here_ List.mem_cons_self uses formal v holds covers source base1 captureT (by
      rw [versionT, Option.bind_some]
      exact typeT)
  have selectedT := selected_kept after (fun y mem => by
    obtain ⟨_, content, _⟩ := offsets0 y mem
    exact tyOf_of_node (node_of_content content)) thereT selected0
  obtain ⟨part, hereT⟩ := selected_present prem.laws thereT selectedT
  have offsetsT := fun y mem => offset_kept after (offsets0 y mem)
  have leadsT : formalPlace (R.setting src) (S.applyAll rest) v c root path = some e := by
    unfold formalPlace
    simp only [formal, versionT, typeT, captureT, Option.bind_eq_bind, Option.bind_some]
    exact selectedT
  obtain ⟨validT, basedT⟩ := P.parameters here_ List.mem_cons_self uses (by rw [formal]; rfl) v holds covers
  exact ⟨e, source, ver, base1, part, {
    found := found source capture0
    formal
    valid := validT
    capture := captureT
    captured := P.captures here_ v holds covers root d (by rw [versionT]; rfl) formal
    version := versionT
    type := typeT
    based := basedT
    there := thereT
    selected := selectedT
    under := P.alike.root (front := path) (more := []) here_ List.mem_cons_self (by rw [List.append_nil]; exact uses)
      formal v holds covers offsetsT e part leadsT hereT
    here := hereT
    pathType := (versionType_at wellT versionT typeT path).symm.trans type
    offsets := offsetsT }⟩

/-- The act that forms a run of the storage at the end of `path` below a parameter's referent
is taken, and forms the run the row makes, where the cut before it has that storage
(`FormalAt`), of the type the source gives the run's base (`based`). -/
theorem RunActsOf.of_captured (given : OperandPremises env start received m prior s f K fn rd q written)
    (versions : VersionsHeld R src m prior s f) {h : Held}
    {name lo hi root : String} {fuel : Nat} {run : RunBorrow} {e : Tree} {mode : RangeMode}
    {bs ls us later : List (Act (R.setting src))} {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource} {path : SPath}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made [.formRange name (name ++ " length") root path ty
      (.interval mode lo hi none) (.sub (.name hi) (.name lo))])
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run) (mem : (q, written e) ∈ typedExprs fn)
    {T : State (R.setting src)} {c : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (edgeT : Kernel.OnEdge R src m prior s f ([.formRange name (name ++ " length") root path ty
      (.interval mode lo hi none) (.sub (.name hi) (.name lo))] ++ later) T c out)
    {z u : Int} {tl tu : (R.setting src).Ty} (words : RunEnds T c out lo hi z u tl tu)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) T c v) {d : FormalReads} {t : (R.setting src).Ty}
    (type : T.versionType root path = some t)
    (at_ : ∀ v, out v → CoversUnder (R.setting src) T c v →
      ∃ e source ver base part, FormalAt root path d T c v h e source ver base t part)
    {baseTy : (R.setting src).Ty} {tc : TypeCells (R.setting src).Ty}
    (based : ∀ ver base t, T.rootVer root = some ver → T.tyOf ver = some base →
      pathTy (R.setting src) base path = some t →
        baseTy = t ∧ ∀ sub, (R.params src).subscript (R.source src) run.step = some sub → tc.subscript t = sub)
    (cells : (R.setting src).rangeCells = some tc) (kind : tc.rangeKind baseTy = some mode) :
    NamedOf T [.formRange name (name ++ " length") root path ty (.interval mode lo hi none)
        (.sub (.name hi) (.name lo))] lo hi c out h ∧
      ∀ r, z.toNat ≤ u.toNat → RunMade ((R.params src).subscript (R.source src) run.step) c.store z u h r →
        RunFormed T [.formRange name (name ++ " length") root path ty (.interval mode lo hi none)
          (.sub (.name hi) (.name lo))] name r c out := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨wellT, formedT⟩ := edgeT.formed prem.accepts prem.reads prem.laws
  have one := (RootTypes.formed_cons formedT).1
  obtain ⟨v0, holds0, covers0⟩ := input
  obtain ⟨e0, source, ver, base0, part, A⟩ := at_ v0 holds0 covers0
  refine ⟨⟨[], _, none, c, out, rfl, rfl, fun _ mem => (by cases mem), .nil _ _ _, fun rb es keys bad =>
    by cases A.found.symm.trans bad⟩, fun result order step => ?_⟩
  -- The types.
  obtain ⟨mv, atoms, back, types, _⟩ := reading_written prem.reads hf listed
  obtain ⟨target, el, refersRun, elements, ordinary⟩ := run_referent prem.reads hf atoms is borrowed
    (by rw [← back]; exact mem) ((types e).symm.trans parts.type)
  obtain ⟨t', type', element⟩ := formed_elements prem.laws one refersRun elements
  obtain rfl := Option.some.inj (type.symm.trans type')
  obtain ⟨sameTy, cell⟩ := based ver base0 t A.version A.type A.pathType
  subst sameTy
  -- The storage, with its length.
  obtain ⟨least, ordered, counted⟩ := words.count prem.reads prem.laws ⟨v0, holds0, covers0⟩ order step
  have judged := root_interval_judged prem.accepts edgeT
  have folds : ∀ v, out v → StoresFold c := fun v holds =>
    edgeT.folds given.covered prem.accepts prem.reads prem.laws prem.sound ⟨v, holds⟩
  have upper : ∀ v, out v → CoversUnder (R.setting src) T c v →
      OperandHolds (R.setting src) T v hi (.owned (.int 64 false u)) :=
    fun v holds covers => ⟨(words.values v holds covers).2.1, tu, words.upper, (words.values v holds covers).2.2⟩
  obtain ⟨_, whole0, typed0, long0⟩ := A.lengths given edgeT rfl covers0
  have storage : Storage tc c.store e0 baseTy el mode u part :=
    Storage.of_judged prem.laws prem.sound (folds v0 holds0) judged (upper v0 holds0 covers0) kind element
      (ownedAt_get A.here) typed0 rfl whole0 long0
  obtain ⟨p, placeC, _⟩ := A.place prem.laws covers0
  have from_ : rootSource T c root = some source :=
    (BindingKeys.source_at A.formal A.valid).trans A.capture
  have made' : RunMade (some (tc.subscript baseTy)) c.store z u (.ref e0 source.selectors) result := by
    rw [A.found] at step
    obtain ⟨sub, h', c', isSub, rest⟩ := step
    obtain rfl := cell sub isSub
    exact ⟨_, h', c', rfl, rest⟩
  -- Every valuation that covers the arrival has the same storage.
  have every : ∀ v, out v → CoversUnder (R.setting src) T c v →
      ∃ ver base1 part1, FormalAt root path d T c v h e0 source ver base1 baseTy
        part1 := by
    intro v holds covers
    obtain ⟨e1, source1, ver1, base1, part1, B⟩ := at_ v holds covers
    obtain rfl := Option.some.inj (A.capture.symm.trans B.capture)
    have same := A.found.symm.trans B.found
    injection same with same _
    subst same
    exact ⟨ver1, base1, part1, B⟩
  exact RunForm.finish parts.forms (pre := []) rfl (.nil _ _ _)
    (root_run prem.laws wellT cells one refersRun elements ordinary type storage placeC from_ least ordered made' counted
      (fun v holds covers => by
        obtain ⟨_, _, _, B⟩ := every v holds covers
        exact counted_offsets prem.laws prem.reads.lengths B.offsets)
      (fun v holds covers => by
        obtain ⟨ver1, base1, part1, B⟩ := every v holds covers
        obtain ⟨subs, whole, _, long⟩ := B.lengths given edgeT rfl covers
        obtain ⟨V, W, x1, k, C⟩ := version_part prem.laws wellT covers B.formal B.version B.type B.pathType
          (versions edgeT v holds covers root d B.formal) B.captured (fun h' content' => by
            obtain rfl := Option.some.inj ((B.capture.symm.trans B.captured).trans content')
            exact .inl B.there) subs B.under B.leads B.here
        refine ⟨?_, C.run prem.laws covers B.version cells (by rw [kind]; exact fun no => by cases no) element made'
          (Int.le_trans least ordered) fun n measured => upper_within prem.laws prem.sound (folds v holds) judged
            (upper v holds covers) rfl whole
              (C.length prem.laws wellT covers B.version B.type B.pathType element subs long measured)⟩
        unfold leadsAlike
        rw [B.under, B.leads, beq_self_eq_true, Bool.or_true])
      fun v holds covers => by
        obtain ⟨_, _, _, B⟩ := every v holds covers
        exact ⟨⟨(words.values v holds covers).1.1, (words.values v holds covers).2.1⟩, B.run_base prem.laws covers placeC⟩)

/-- The acts that form a run of a place through a reference to a parameter's referent they
know are taken, and form the run the row makes. -/
theorem RunActsOf.of_formal (given : OperandPremises env start received m prior s f K fn rd q written)
    (measured : MeasuredSteps (R.params src) (R.source src)) (settles : PayloadsSettled R src f rd)
    (runTargets : RunTargets R src m prior s f fn rd q written) (P : ThroughPremises R src m prior s f fn rd q written)
    (versions : VersionsHeld R src m prior s f) {h : Held}
    {name lo hi : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {bs ls us form later : List (Act (R.setting src))} {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {st : State (R.setting src)} {b c0 c : ArrivalAt (R.setting src)} {held out0 out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0) {above : List Tree}
    (of_ : above = run.base.kids.drop 1 ∨ above = reachedSteps (run.base.kids.drop 1))
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v h)
    (rowBase : ∃ recorded, InRow R src m prior s f recorded ((ls ++ us) ++ (form ++ later)) (st.applyAll bs) c0 out0)
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out)
    (row : ∃ recorded, InRow R src m prior s f recorded (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) c out)
    {z u : Int} (stand : EndsStand rd run lo hi z u ((st.applyAll bs).applyAll (ls ++ us)) c out)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v)
    (single : ∀ rb es ks, h ≠ .range rb es ks)
    (none_ : made.parent = none) {ref root : String} (goes : at1.through = some ref) (known : at1.root = some root)
    {d : FormalReads} (formal : ((st.applyAll bs).applyAll (ls ++ us)).formal? root = some d) :
    NamedOf ((st.applyAll bs).applyAll (ls ++ us)) form lo hi c out h ∧
      ∀ r, z.toNat ≤ u.toNat → RunMade ((R.params src).subscript (R.source src) run.step) c.store z u h r →
        RunFormed ((st.applyAll bs).applyAll (ls ++ us)) form name r c out := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have empties : EmptiesAll rd.names (ls ++ us) := fun act inside => (List.mem_append.1 inside).elim
    ((operands_empty rd fuel).atom _ _ _ parts.lower act) ((operands_empty rd fuel).atom _ _ _ parts.upper act)
  obtain ⟨x, r, s0, rest, baseTy, tc, mode, kids, scope, as_, steps, belowWhole, belowOwn, refers, exprTy, cells, kind,
    isForm⟩ := parts.rooted none_ goes known
  have below : belowSteps above = rest := by
    rcases of_ with rfl | rfl
    · exact belowWhole
    · exact belowOwn
  subst isForm
  obtain ⟨cut, use⟩ := parts.base_cut given is borrowed mem origin edge placed base rowBase goes known
    ⟨_, List.mem_singleton_self _, rfl⟩
  have thr := cut.through goes use
  have edge0 := onEdge_after edge base
  have edgeT := onEdge_after edge0 ends
  have rootless0 : Formed.Rootless bs := (Formed.walks_rootless rd fuel).place _ _ _ parts.base
  have placed0 := placed.after base rootless0
  have placedT := placed0.after ends fun act mem => (empties act mem).1
  obtain ⟨tl, tu, words⟩ := ends_at_cut given is borrowed mem parts.lower parts.upper edge stand
  have one := (RootTypes.formed_cons (edgeT.formed prem.accepts prem.reads prem.laws).2).1
  obtain ⟨t, type⟩ := Option.isSome_iff_exists.1 (place_captured rfl one).1
  have formal0 : (st.applyAll bs).formal? root = some d := by
    have formed := (RootTypes.formed_append (edge0.formed prem.accepts prem.reads prem.laws).2).1
    exact (BindingKeys.formal_after prem.laws root (edge0.formed prem.accepts prem.reads prem.laws).1 formed
      fun act mem => (empties act mem).1).symm.trans formal
  -- The path leads to the base from what the parameter captured, at the base's own cut.
  have before : ∀ u, out0 u → CoversUnder (R.setting src) (st.applyAll bs) c0 u → ∃ e,
      formalPlace (R.setting src) (st.applyAll bs) u c0 root at1.path = some e ∧
        (∀ source, c0.capture d = some source → h = .ref e source.selectors) ∧
          ∀ y ∈ SPath.subscripts at1.path, OffsetTyped (st.applyAll bs) u y := by
    intro u hu cu
    obtain ⟨kp, h1, is, reached, content⟩ := base_reached goes below (fun empty content => by
      obtain ⟨refTy, type⟩ := thr.typed given
      obtain ⟨ty1, refers1⟩ := P.live.refers thr empty u hu cu h refTy content type
      obtain ⟨_, _, there⟩ := P.live.typed thr u hu cu h refTy ty1 content type refers1
      cases h with
      | owned _ => exact there.elim
      | ref p0 ks => exact ⟨p0, ks, rfl⟩
      | range rb es ks => exact absurd rfl (single rb es ks)) (says u hu cu)
    rw [← steps] at reached
    obtain ⟨refTy, ty1, B⟩ := ref_base given runTargets measured settles P cut goes use hu cu (fun empty w n => by
      have unknown := (number_read_of P (cut.whole goes use empty) empty hu cu n).1.1
      rw [known] at unknown
      cases unknown) reached content
    obtain ⟨valid0, _, leads0, _⟩ := DescribeProof.formal_base P prem.laws cut goes use hu cu reached content B known formal0
      ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩
    refine ⟨kp.place, leads0, fun source capture0 => ?_, reached.offsets⟩
    -- The key sets of the reference are those of what the parameter was passed.
    have keys : source.selectors = kp.keys := by
      obtain ⟨wf, formed⟩ := edge.next.formed prem.accepts prem.reads prem.laws
      have formalS : st.formal? root = some d :=
        (BindingKeys.formal_after prem.laws root wf formed rootless0).symm.trans formal0
      have validS : formalValid st b root = true := by
        obtain ⟨recorded, row0⟩ := rowBase
        have standS : StandCut R src m prior s f rd bs ((ls ++ us) ++ ([.formRange name (name ++ " length") root at1.path ty
            (.interval mode lo hi none) (.sub (.name hi) (.name lo))] ++ later)) st b held :=
          ⟨edge, (operands_empty rd fuel).place _ _ _ parts.base, c0, out0, recorded, base, row0⟩
        obtain ⟨_, _, _, _, _, u0, hu0, cu0, _, _⟩ := operands_after given edge base
          ((operands_empty rd fuel).place _ _ _ parts.base) placed0 hu cu
        exact (P.parameters standS (List.mem_append_right _ List.mem_cons_self) rfl (by rw [formalS]; rfl) u0 hu0 cu0).1
      have selectors : h1.selectors = kp.keys ∧ h1.targets.isNone = false := by
        rcases reached with ⟨_, direct, _⟩ | ⟨ref', goes', ⟨_, _, content', says'⟩ | ⟨_, _, _, content', says'⟩⟩
        · rw [goes] at direct
          cases direct
        · rw [goes] at goes'
          cases goes'
          rw [content] at content'
          cases content'
          exact ⟨says'.1.symm, rfl⟩
        · rw [goes] at goes'
          cases goes'
          rw [content] at content'
          cases content'
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, says'⟩ := says'
          exact ⟨says'.1.symm, rfl⟩
      have same := BindingKeys.of_binding given parts.base edge.next placed base hu cu (keys := kp.keys)
        (fun ref' goes' value found => by
          rw [goes] at goes'
          cases goes'
          rw [content] at found
          cases found
          exact selectors.2)
        (by
          unfold PlaceAt.Keys
          rw [goes]
          show (contentIn (evalAll (R.setting src) u (st.applyAll bs)) ((st.applyAll bs).canon ref)).map Held.selectors = _
          rw [content, ← selectors.1]
          rfl)
        known validS valid0
      refine Eq.trans ?_ same
      unfold rootKeys
      rw [BindingKeys.source_at formal0 valid0, capture0]
      rfl
    rw [keys]
    exact is
  exact parts.of_captured given versions is borrowed mem edgeT words input type
    (fun _ holds covers => formal_kept given P edge0 ends empties placedT row rfl formal type before holds covers)
    (fun _ _ _ version type leads => edgeT.run_base_types prem.accepts prem.reads prem.laws given.fn_ listed is borrowed
      mem origin kids as_ (fun _ rooted => (rooted _ _ scope).2 _ refers _ (rootTyOf_some version type)) leads exprTy
      cells kind) cells kind

end Kernel.DescribeProof
