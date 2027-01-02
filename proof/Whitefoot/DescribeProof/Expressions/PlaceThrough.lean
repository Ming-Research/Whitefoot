module

public import Whitefoot.DescribeProof.Expressions.PlaceReferences

/-!
# What a place through a reference has where it is used (part L8, #2200)

`ref_base` puts together `RefBase` for the cut where a place was found: the source and the
acts type the reference and the steps after it (`OnEdge.ref_selects`), the premises about
references say what it refers to (`through_known`), and acceptance settled each step
(`ref_step`). `formal_base` gives what a later act that goes to a parameter's referent asks.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

section Single

variable {σ : StateSetting} {st : State σ} {v : SValuation} {ref : String}

/-- A reference to a run holds no one place. -/
theorem run_holds_run (wf : st.WellFormed = true) {refTy ty : σ.Ty} (run : RootTypes.HasRun st ref refTy) {S : Store}
    {p0 : Place} {ks : List Place} (source : SelectedSource σ st v S ref (.ref p0 ks) ty) : False := by
  obtain ⟨t, one, leads⟩ := source
  have among : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) := by
    rw [one]
    exact List.mem_singleton_self _
  have mem := (List.mem_filter.1 among).1
  obtain ⟨_, _, _, _, _, _, _, source⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st) (tyOf := st.tyOf)
    leads (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  have single := source.ref_kind
  obtain ⟨_, ts, _, node, _, all⟩ := run
  have targets : st.targetsOf st.nodes.length ref = ts := ReadKey.targetsOf_node wf (node?_mem node).1
  rw [targets] at mem
  rw [all t mem] at single
  cases single

end Single

section Base

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree} {p : Tree} {at_ : PlaceAt} {ref : String} {later : List (Act (R.setting src))}
  {T : State (R.setting src)} {c : ArrivalAt (R.setting src)} {out : SValuation → Prop} {v : SValuation} {h : Held}

/-- The offsets of a place the walk found through a reference are typed. -/
theorem Reached.offsets {prm : RowParams} {source : Source} {act : ActId} {steps : List Tree} {kp : KeyedPlace}
    (reached : Reached prm source act at_ steps T c v kp) : ∀ y ∈ SPath.subscripts at_.path, OffsetTyped T v y := by
  rcases reached with ⟨_, _, _, _, _, _, _, _, offsets⟩ | ⟨_, _, ⟨_, _, _, _, _, _, _, _, offsets⟩ |
    ⟨_, _, _, _, _, _, i, tail, z, _, _, path, offset, valued, _, _, _, _, _, _, offsets⟩⟩
  · exact offsets
  · exact offsets
  · intro y mem
    rw [path] at mem
    rcases List.mem_cons.1 (show y ∈ i :: SPath.subscripts tail from mem) with rfl | mem
    · exact ⟨z, offset, valued⟩
    · exact offsets y mem

/-- What a parameter captured leads to the place a reference to its referent does. -/
theorem formal_reaches (P : ThroughPremises R src m prior s f fn rd q written)
    (cut : ThroughCut R src m prior s f fn rd q written p at_ ref [] later T c out) {r : String}
    (root : at_.root = some r) {d : FormalReads} (formal : T.formal? r = some d) (holds : out v)
    (covers : CoversUnder (R.setting src) T c v) {refTy ty : (R.setting src).Ty}
    (content : contentIn (evalAll (R.setting src) v T) (T.canon ref) = some h)
    (type : T.tyOf (T.canon ref) = some refTy) (refers : (R.setting src).referent refTy = some ty) {e : Place}
    (selected : selectedPlace (R.setting src) c.store (contentIndex (evalAll (R.setting src) v T)) ty h
      (at_.path.canonical T.canon) = some e) : formalPlace (R.setting src) T v c r at_.path = some e := by
  obtain ⟨typeR, _, captured⟩ := P.known cut root v holds covers h refTy ty content type refers
  obtain ⟨h', capture, same⟩ := captured d formal
  rw [selected_same same] at selected
  unfold formalPlace
  simp only [formal, typeR, capture, Option.bind_eq_bind, Option.bind_some]
  exact selected

/-- What the cut where a place was found has of the reference it goes through, where a
later act uses the place and it is no number of selected entries. -/
theorem ref_base (given : OperandPremises env start received m prior s f K fn rd q written)
    (runTargets : RunTargets R src m prior s f fn rd q written)
    (measured : MeasuredSteps (R.params src) (R.source src)) (settles : PayloadsSettled R src f rd)
    (P : ThroughPremises R src m prior s f fn rd q written)
    (cut : FoundCut R src m prior s f fn rd q written p at_ later T c out) (goes : at_.through = some ref)
    (use : at_.InUse T later) (holds : out v) (covers : CoversUnder (R.setting src) T c v)
    (ordinary : at_.path = [] → ∀ w, ¬ NumberRef (R.setting src) T v c.store ref w) {kp : KeyedPlace}
    (reached : Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (p.kids.drop 1)) T c v kp)
    (content : contentIn (evalAll (R.setting src) v T) (T.canon ref) = some h) :
    ∃ refTy ty, RefBase (R.setting src) (R.params src) (R.source src) at_ ref (reachedSteps (p.kids.drop 1)) T c v h
      refTy ty := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have thr := cut.through goes use
  have offsets := reached.offsets
  obtain ⟨name, fuel, acts, st0, b, held, found, edge, placed, taken, is⟩ := cut.acts
  have wf := (thr.stands.edge.formed prem.accepts prem.reads prem.laws).1
  obtain ⟨next, onward⟩ := cut.walked.1
  obtain ⟨refTy, selects⟩ : ∃ refTy, RefSelects (R.params src) (R.source src) (R.setting src) T ref
      (reachedSteps (p.kids.drop 1)) (next.map written) at_.path refTy := by
    rw [is]
    exact edge.ref_selects prem.accepts prem.reads prem.laws given.fn_ listed onward cut.walked.2 found goes
  have type := selects.type
  obtain ⟨ty, refers⟩ : ∃ ty, (R.setting src).referent refTy = some ty := by
    rcases selects.refers with empty | some_
    · exact P.live.refers thr empty v holds covers h refTy content type
    · exact Option.isSome_iff_exists.1 some_
  have F : RefFound R src m prior s f fn rd q written p at_ ref name fuel acts later st0 T b c held out v h refTy ty :=
    { is := cut.is, walked := cut.walked, goes, found, edge, placed, taken, same := is, use, row := cut.row, holds, covers,
      content, type, refers }
  have there := P.live.typed thr v holds covers h refTy ty content type refers
  -- Each step below a value the reference leads to holds of the value there.
  have steps : ∀ {front0 path : SPath} {e : Place} {w : Owned} {t0 : (R.setting src).Ty}, at_.path = front0 ++ path →
      pathTy (R.setting src) ty front0 = some t0 → ownedAt c.store e = some w → (R.setting src).typed w t0 = true →
      (∀ front r t, walkPath (R.setting src) (offsetAt (R.setting src) T v) w t0 front = some (r, t) →
        selectedPlace (R.setting src) c.store (contentIndex (evalAll (R.setting src) v T)) ty h
          ((front0 ++ front).canonical T.canon) = some ⟨e.root, e.path ++ r⟩) →
      StepsHold (R.setting src) (offsetAt (R.setting src) T v) w t0 path := by
    intro front0 path e w t0 split0 leads0 here typed0 leads front step tail split_ r t C walk part
    have whole : at_.path = (front0 ++ front) ++ step :: tail := by rw [split0, split_, List.append_assoc]
    refine ref_step given runTargets settles P F offsets whole (leads front r t walk)
      (owned_of_get (get_part (ownedAt_get here) part)) ?_ (prem.laws.parts _ w t0 front r t C typed0 walk part)
    rw [RootTypes.pathTy_append, leads0, Option.bind_some]
    exact Writes.walk_type walk
  -- What a reference refers to is there, and the steps after it are the walk's.
  obtain ⟨still, leads, one, element⟩ : (∃ e ∈ heldPlaces h, (c.store.root? e.root).isSome = true) ∧
      (pathTy (R.setting src) ty at_.path).isSome = true ∧
      (∀ p0 ks w, h = .ref p0 ks → ownedAt c.store p0 = some w →
        StepsHold (R.setting src) (offsetAt (R.setting src) T v) w ty at_.path ∧
          ∀ _ : RefKnown (R.setting src) T c v ref h ty,
            StepsSelected (R.params src) (R.source src) (R.setting src) ty (reachedSteps (p.kids.drop 1))) ∧
      (∀ rb es ks el i tail z e w, h = .range rb es ks → (R.setting src).element ty = some el →
        at_.path = .index i :: tail → offsetAt (R.setting src) T v i = some z → es[z.toNat]? = some e →
        ownedAt c.store e = some w → 0 ≤ z ∧
          StepsSelected (R.params src) (R.source src) (R.setting src) el ((reachedSteps (p.kids.drop 1)).drop 1) ∧
            StepsHold (R.setting src) (offsetAt (R.setting src) T v) w el tail) := by
    rcases reached with ⟨_, none_, _⟩ | ⟨ref', goes', ⟨p0, ks, content', says⟩ | ⟨rb, es, ks, content', says⟩⟩
    · rw [goes] at none_
      cases none_
    · rw [goes] at goes'
      cases goes'
      rw [content] at content'
      cases content'
      obtain ⟨w, here, typed⟩ := there
      have here : ownedAt c.store p0 = some w := here
      have typed : (R.setting src).typed w ty = true :=
        typedHeld_owned (show typedHeld (R.setting src) (.owned w) ty = true from typed)
      have settled := steps (front0 := []) (path := at_.path) rfl rfl here typed fun front r t walk =>
        selected_of_walk here ((walk_renamed front w ty).trans walk)
      have still : ∃ e ∈ heldPlaces (.ref p0 ks), (c.store.root? e.root).isSome = true :=
        ⟨p0, List.mem_singleton_self _, owned_root here⟩
      have single : StepsSelected (R.params src) (R.source src) (R.setting src) ty (reachedSteps (p.kids.drop 1)) := by
        rcases selects.one with one | run
        · exact ⟨_, one ty refers⟩
        · exact (run_holds_run wf run (through_known given runTargets P thr holds covers content type refers still
              fun empty => ⟨rfl, cut.whole goes use empty, ordinary empty⟩).selected).elim
      obtain ⟨_, more, _, _, row, _⟩ := says
      refine ⟨still, single.leads prem.laws measured prem.laws.count_words.slotted typed
          (row w (ownedAt_get here)) settled,
        fun p1 ks1 w1 same here1 => ?_, fun _ _ _ _ _ _ _ _ _ no => by cases no⟩
      cases same
      rw [here] at here1
      cases here1
      exact ⟨settled, fun _ => single⟩
    · rw [goes] at goes'
      cases goes'
      rw [content] at content'
      cases content'
      obtain ⟨_, _, _, _, el, element, each⟩ := there
      obtain ⟨k, rest, i, tail, z, e, split_, path, offset, valued, at_e, says⟩ := says
      obtain ⟨w, here, typed⟩ := each e (List.mem_of_getElem? at_e)
      have typed := typedHeld_owned typed
      have index : offsetAt (R.setting src) T v i = some z := by
        unfold offsetAt contentIndex contentValue
        rw [offset]
      have low : 0 ≤ z := by
        obtain ⟨ti, typeI⟩ := tyOf_of_node (node_of_content offset)
        exact prem.laws.count_words.counts z ti (typedHeld_owned (valued _ _ offset typeI))
      have settled := steps (front0 := [.index i]) (path := tail) path
        (by simp only [pathTy, element, Option.bind_some]) here typed fun front r t walk => by
          show selectedPlace _ _ _ _ _ (.index (T.canon i) :: front.canonical T.canon) = _
          refine selected_element index low element at_e ?_
          exact selected_of_walk (ks := ks) here ((walk_renamed front w el).trans walk)
      have after : StepsSelected _ _ _ _ _ := ⟨_, selects.element ty el i tail refers element path⟩
      obtain ⟨_, more, _, _, row, _⟩ := says
      have leads : (pathTy (R.setting src) el tail).isSome = true := by
        rw [split_] at after
        exact StepsSelected.leads prem.laws measured prem.laws.count_words.slotted after typed
          (row w (ownedAt_get here)) settled
      refine ⟨⟨e, List.mem_of_getElem? at_e, owned_root here⟩, ?_, fun _ _ _ no => (by cases no),
        fun rb' es' ks' el' i' tail' z' e' w' same element' path' index' at_e' here' => ?_⟩
      · rw [path]
        simp only [pathTy, element, Option.bind_some]
        exact leads
      · cases same
        rw [element] at element'
        cases element'
        rw [path] at path'
        cases path'
        rw [index] at index'
        cases index'
        rw [at_e] at at_e'
        cases at_e'
        rw [here] at here'
        cases here'
        exact ⟨low, after, settled⟩
  have K0 := through_known given runTargets P thr holds covers content type refers still fun empty => ⟨rfl, cut.whole goes use empty, ordinary empty⟩
  have plain : at_.path = at_.path ++ [] := (List.append_nil _).symm
  exact ⟨refTy, ty, {
    type
    refers
    valid := K0.valid
    there
    selected := K0.selected
    kept := K0.kept
    paths := K0.paths
    leads
    one := fun p0 ks w is here => ⟨(one p0 ks w is here).2 K0, (one p0 ks w is here).1⟩
    element
    alike := fun t e u one selected got =>
      through_alike P thr plain holds covers content type refers K0 selected got one
    address := fun t e u one other selected got => by
      by_cases empty : at_.path = []
      · exact (whole_target P (cut.whole goes use empty) empty holds covers content type refers (ordinary empty) one other).2 e u
          selected got
      · exact P.alike.address thr plain v holds covers h refTy ty t e u content type refers one other
          (fun nowhere => absurd nowhere empty) selected got
    within := K0.within
    root := fun r e u root selected got => by
      cases formal : T.formal? r with
      | some d =>
        exact P.alike.known thr root formal v holds covers offsets e u
          (formal_reaches P thr root formal holds covers content type refers selected) got
      | none =>
        obtain ⟨typeR, own, _⟩ := P.known thr root v holds covers h refTy ty content type refers
        obtain ⟨p0, ks, rfl, at_place⟩ := own formal
        obtain ⟨ver, at_ver, type_ver⟩ := Option.bind_eq_some_iff.1 typeR
        exact own_placed prem.laws covers formal at_ver type_ver at_place selected got }⟩

/-- What a later act that goes to a parameter's referent asks of the parameter, where the
place was found through a reference to that referent. -/
theorem formal_base (P : ThroughPremises R src m prior s f fn rd q written)
    (laws : StateLaws (R.setting src)) (cut : FoundCut R src m prior s f fn rd q written p at_ later T c out)
    (goes : at_.through = some ref) (use : at_.InUse T later) (holds : out v)
    (covers : CoversUnder (R.setting src) T c v) {kp : KeyedPlace}
    (reached : Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (p.kids.drop 1)) T c v kp)
    (content : contentIn (evalAll (R.setting src) v T) (T.canon ref) = some h) {refTy ty : (R.setting src).Ty}
    (base : RefBase (R.setting src) (R.params src) (R.source src) at_ ref (reachedSteps (p.kids.drop 1)) T c v h refTy ty)
    {r : String} (root : at_.root = some r) {d : FormalReads} (formal : T.formal? r = some d)
    (goes_to : ∃ act ∈ later, act.place? = some ⟨.root r, at_.path⟩) :
    formalValid T c r = true ∧ c.capture d = contentIn (evalAll (R.setting src) v T) d.capture ∧
      formalPlace (R.setting src) T v c r at_.path = some kp.place ∧
        ∀ h ty, c.capture d = some h → (T.rootVer r).bind T.tyOf = some ty →
          ReferentThere (R.setting src) c.store ty h := by
  have thr := cut.through goes use
  obtain ⟨act, mem, place⟩ := goes_to
  obtain ⟨typeR, _⟩ := P.known thr root v holds covers h refTy ty content base.type base.refers
  obtain ⟨ver, at_ver, _⟩ := Option.bind_eq_some_iff.1 typeR
  obtain ⟨selected, _⟩ := base.found laws (kp := kp) (by
    rcases reached with ⟨_, none_, _⟩ | ⟨ref', goes', ⟨p0, ks, content', says⟩ | ⟨rb, es, ks, content', says⟩⟩
    · rw [goes] at none_
      cases none_
    · rw [goes] at goes'
      cases goes'
      rw [content] at content'
      cases content'
      exact .inl ⟨p0, ks, rfl, says⟩
    · rw [goes] at goes'
      cases goes'
      rw [content] at content'
      cases content'
      exact .inr ⟨rb, es, ks, rfl, says⟩)
  have captured := P.captures thr.stands v holds covers r d (by rw [at_ver]; rfl) formal
  exact ⟨(P.parameters thr.stands mem place (by rw [formal]; rfl) v holds covers).1, captured,
    formal_reaches P thr root formal holds covers content base.type base.refers selected,
    P.live.passed thr.stands mem place formal v holds covers⟩

end Base

end DescribeProof
end Kernel
