module

public import Whitefoot.DescribeProof.Expressions.Borrows
public import Whitefoot.DescribeProof.Expressions.FormedTargets
public import Whitefoot.DescribeProof.Expressions.PartReads

/-!
# The facts of a reference about to be formed (part L8, #2226)

`ReferencesForm` asks at the cut where a reference is formed for the validity of a
parameter, the content of a whole root, the place both the version and the store lead
to, the type of each subscript, and the key sets (`FormationFacts`). `formation_facts` gives them of one state
and one arrival from what is known there of its roots and of the targets its references
select (`FormationReady`), and from the validity, the content and the led paths of
the parameters at this use.

- A whole root that is no parameter's referent has the content the store holds, an
  owned value (`Store.borrowedThere`). That its version is typed does not say so,
  since a reference is a value of any type of references (`typedHeld`).
- A whole referent of a parameter has the content its version has. That is asked only
  of the referent the new reference is formed to, or that the reference it is formed
  through selects. A parameter that ended can have a version with no content.
- The key sets of a projected referent are those of what the parameter was passed.
- The subscripts are `u64`, and the version of a parameter's referent has the store's
  tags above the place. Both are asked only of the act that comes next, whose
  subscripts are read by then (#2195).

`references_form_of` takes the two cuts of a row's edge to it. The validity comes from
those cuts and not from the act that forms the reference.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.Formation

open FormsProof StateProof StateProof.Growing

section Facts

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}

/-- What a state that covers an arrival has of its roots and of the targets its valid
references select.

- `parameters`: a parameter's binding is a root of the state and no referent.
- `whole`: every other root is a whole binding or the whole state of an object.
- `targets`: a selected target records the projection of its root, but for a run a
  parameter was passed whole. -/
structure FormationReady (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Prop where
  parameters : ∀ r d, st.formal? r = some d →
    (∃ ver, (d.parameter, ver) ∈ st.roots) ∧ st.formal? d.parameter = none
  whole : ∀ r ver p, (r, ver) ∈ st.roots → st.formal? r = none → a.place r = some p → p.path = []
  targets : ∀ ref, referenceValid st a v ref = true → ∀ t ∈ st.targetsOf st.nodes.length ref,
    t.selected v (evalAll σ v st) = true →
      ((∃ m, t.capture = .formal m) ∧ t.path = [] ∧ (st.projectionOf t.root).isSome = true) ∨
        t.projection = st.projectionOf t.root

/-- The version of a root that is a parameter's referent has a content. -/
def ReferentFilled (st : State σ) (v : SValuation) (r : String) : Prop :=
  (st.formal? r).isSome = true → ∃ V, (st.rootVer r).bind (contentValue (evalAll σ v st)) = some V

/-! ## The content of a whole root -/

/-- Where a path with no step leads from a root with no projection. -/
theorem whole_at {r : String} {q : Place} (plain : st.projectionOf r = none)
    (at_ : placeAtPath σ st v r [] = some q) : v.place r = some q ∧ ∃ ver, st.rootVer r = some ver := by
  unfold placeAtPath at at_
  cases here : v.place r with
  | none =>
    rw [here] at at_
    cases at_
  | some p =>
    cases version : st.rootVer r with
    | none =>
      rw [here, version] at at_
      cases at_
    | some ver =>
      rw [here, version] at at_
      dsimp only at at_
      rw [plain] at at_
      exact ⟨at_, ver, rfl⟩

/-- A root whose whole place a reference can be formed to has a version with a content. -/
theorem root_has_content (covers : CoversUnder σ st a v) (ready : FormationReady st a v) {r : String} {p : Place}
    (plain : st.projectionOf r = none) (filled : ReferentFilled st v r) (at_ : placeAtPath σ st v r [] = some p)
    (there : a.store.borrowedThere p = true) :
    ∃ V, (st.rootVer r).bind (contentValue (evalAll σ v st)) = some V := by
  cases own : st.formal? r with
  | some d => exact filled (by rw [own]; rfl)
  | none =>
    obtain ⟨place, ver, version⟩ := whole_at plain at_
    have got := own_version covers own version place
    have empty := ready.whole r ver p (StateProof.mem_of_lookup _ version) own
      ((congrFun covers.2.1 r).symm.trans place)
    obtain ⟨root, path⟩ := p
    obtain rfl : path = [] := empty
    have owned : a.store.ownsValue ⟨root, []⟩ = true := (Bool.and_eq_true_iff.1 there).2
    unfold Store.ownsValue at owned
    rw [got] at owned
    cases content : contentIn (evalAll σ v st) ver with
    | none => simp [content] at owned
    | some x =>
      cases x with
      | owned V =>
        refine ⟨V, ?_⟩
        rw [version, Option.bind_some]
        unfold contentValue
        rw [content]
      | ref => simp [content] at owned
      | range => simp [content] at owned

/-- An address in a run's storage is one in a version with a content. -/
theorem address_content {src : RangeSource} {path : SPath} {q : Place}
    (at_ : (rangeAddress σ st v src path).map Prod.fst = some q) :
    ∃ V, (st.rootVer src.root).bind (contentValue (evalAll σ v st)) = some V := by
  obtain ⟨pair, found, _⟩ := Option.map_eq_some_iff.1 at_
  unfold rangeAddress at found
  dsimp only at found
  obtain ⟨_, _, inside⟩ := Option.bind_eq_some_iff.1 found
  cases content : (st.rootVer src.root).bind (contentValue (evalAll σ v st)) with
  | none => simp [content] at inside
  | some V => exact ⟨V, rfl⟩

/-! ## A parameter's referent -/

/-- The projection of a parameter's referent is the capture of what was passed. -/
theorem projection_named {r ref : String} {d : FormalReads} (formal : st.formal? r = some d)
    (projection : st.projectionOf r = some ref) : ref = d.capture := by
  unfold State.projectionOf at projection
  rw [formal] at projection
  obtain ⟨_, is_, projection⟩ := Option.bind_eq_some_iff.1 projection
  obtain rfl := Option.some.inj is_
  obtain ⟨_, _, projection⟩ := Option.bind_eq_some_iff.1 projection
  exact (Option.some.inj projection).symm

/-- What a state that covers an arrival has of a parameter's referent, with the capture
read from the parameter's binding at entry. -/
theorem parts_captured (laws : StateLaws σ) (covers : CoversUnder σ st a v) (ready : FormationReady st a v)
    {r ver : String} {d : FormalReads} (formal : st.formal? r = some d) (version : st.rootVer r = some ver) :
    ∃ p c ty, a.place r = some p ∧
      Iterations.FormalParts st d (evalAll σ v st) a.entry a.store r ver p c ty ∧ a.capture d = some c := by
  obtain ⟨p, place, agrees⟩ := covers.2.2.2.1 (r, ver) (StateProof.mem_of_lookup _ version)
  dsimp only at place agrees
  unfold RootAgreement at agrees
  rw [formal] at agrees
  obtain ⟨c, ty, parts⟩ := Iterations.formalParts_of laws agrees
  obtain ⟨⟨_, mem⟩, own⟩ := ready.parameters r d formal
  have held := Iterations.entry_held covers mem own (Iterations.has_of_content parts.parameter)
  exact ⟨p, c, ty, place, parts, held.symm.trans parts.parameter⟩

/-- The version of a parameter's referent and the store lead a formation to one place. The
whole referent is the place the parameter was passed; no whole run has a place. -/
theorem formal_leads (laws : StateLaws σ) (well : st.WellFormed = true) (covers : CoversUnder σ st a v)
    (ready : FormationReady st a v) {r : String} {path : SPath} {place : Place}
    (led : (st.formal? r).isSome = true → path ≠ [] →
      placeUnder σ st v r path = (formalPlace σ st v a r path).filter a.store.placeExists)
    (at_ : placeUnder σ st v r path = some place) : leadsAlike σ st v a r path = true := by
  unfold leadsAlike
  cases formal : st.formal? r with
  | none => rfl
  | some d =>
    have known : (st.formal? r).isSome = true := by rw [formal]; rfl
    have same : formalPlace σ st v a r path = some place := by
      by_cases steps : path = []
      · subst steps
        have here : placeAtPath σ st v r [] = some place := at_
        obtain ⟨p, ver, base, version⟩ : ∃ p ver, v.place r = some p ∧ st.rootVer r = some ver := by
          unfold placeAtPath at here
          split at here
          · next p ver base version => exact ⟨p, ver, base, version⟩
          · cases here
        obtain ⟨p', c, ty, base', parts, captured⟩ := parts_captured laws covers ready formal version
        obtain rfl : p' = p := Option.some.inj (base'.symm.trans ((congrFun covers.2.1 r).symm.trans base))
        have read : formalPlace σ st v a r [] =
            selectedPlace σ a.store (contentIndex (evalAll σ v st)) ty c [] := by
          unfold formalPlace
          rw [formal]
          show ((st.rootVer r).bind st.tyOf).bind (fun ty => (a.capture d).bind fun h =>
            selectedPlace σ a.store (contentIndex (evalAll σ v st)) ty h (SPath.canonical [] st.canon)) = _
          rw [version, Option.bind_some, parts.verTy, Option.bind_some, captured, Option.bind_some] <;> rfl
        have held := parts.held
        cases c with
        | owned => simp [captureTyped] at held
        | ref q ks =>
          simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at held
          have none_ : st.projectionOf r = none := by
            have mode := Iterations.projection_mode formal
            rw [Option.isNone_iff_eq_none.1 held.1.1] at mode
            simpa using mode
          rw [read]
          show some q = some place
          rw [← held.1.2]
          exact base.symm.trans (whole_at none_ here).1
        | range b es ks =>
          exfalso
          simp only [captureTyped, Bool.and_eq_true] at held
          have mode := Iterations.projection_mode formal
          rw [held.1.1.1.1] at mode
          obtain ⟨ref, projection⟩ := Option.isSome_iff_exists.1 mode
          obtain rfl := projection_named formal projection
          have content : contentIn (evalAll σ v st) (st.canon d.capture) = some (.range b es ks) := by
            rw [canon_of_has well (Iterations.has_of_content parts.capture)]
            exact parts.capture
          unfold placeAtPath at here
          rw [base, version] at here
          dsimp only at here
          rw [projection] at here
          obtain ⟨_, found, _⟩ := Option.map_eq_some_iff.1 here
          unfold rangeAddress at found
          dsimp only at found
          obtain ⟨_, address, _⟩ := Option.bind_eq_some_iff.1 found
          have source : (st.rangeSource r d.capture).ref = st.canon d.capture := rfl
          rw [source, content] at address
          simp [RangeSource.address, RangeSource.elementAddress] at address
      · have eq := (led known steps).symm.trans at_
        exact (Option.filter_eq_some_iff.1 eq).1
    simp [at_, same]

/-- The reference a projected referent is selected through has the key sets of what the
parameter was passed. -/
theorem projected_keys (laws : StateLaws σ) (covers : CoversUnder σ st a v) (ready : FormationReady st a v)
    {r ref ver : String} (projection : st.projectionOf r = some ref) (version : st.rootVer r = some ver)
    (valid : formalValid st a r = true) :
    ((contentIn (evalAll σ v st) ref).map Held.selectors).getD [] = rootKeys st a r := by
  cases formal : st.formal? r with
  | none =>
    rw [unprojected formal] at projection
    cases projection
  | some d =>
    obtain ⟨_, c, _, _, parts, captured⟩ := parts_captured laws covers ready formal version
    obtain rfl := projection_named formal projection
    unfold rootKeys
    rw [BindingKeys.source_at formal valid, captured, parts.capture]

/-! ## The formation -/

/-- Where the one target of a reference leads, by a path with no step, its root's version
has a content. -/
theorem through_content (covers : CoversUnder σ st a v) (ready : FormationReady st a v) {ref : String} {t : RefTarget}
    {path : SPath} {place : Place} (filled : ReferentFilled st v t.root)
    (at_ : throughPlace σ st v a.store ref t path = some place)
    (there : a.store.borrowedThere place = true) (empty : t.path ++ path = [])
    (plain : st.projectionOf t.root = none) :
    ∃ V, (st.rootVer t.root).bind (contentValue (evalAll σ v st)) = some V := by
  obtain ⟨above, below⟩ := List.append_eq_nil_iff.1 empty
  rcases Writes.throughPlace_at at_ with ⟨_, led⟩ | ⟨_, _, _, led⟩
  · subst below
    rw [above] at led
    exact root_has_content covers ready plain filled led there
  · have content := address_content (Option.map_eq_some_iff.2 ⟨_, led, rfl⟩)
    exact content

/-- The facts a formation at a place found asks for, from what is known at its cut. -/
theorem formation_facts (laws : StateLaws σ) (well : st.WellFormed = true) (covers : CoversUnder σ st a v)
    (ready : FormationReady st a v) {start : State σ} {b : ArrivalAt σ} {at_ : PlaceAt} {place : Place}
    {keys : List Place} (counted : PathCounted σ st v at_.path)
    (before : ∀ r, at_.root = some r → formalValid start b r = true)
    (after : ∀ r, at_.root = some r → formalValid st a r = true)
    (led : ∀ r, at_.root = some r → (st.formal? r).isSome = true → at_.path ≠ [] →
      placeUnder σ st v r at_.path = (formalPlace σ st v a r at_.path).filter a.store.placeExists)
    (filled : ∀ r, at_.root = some r → ReferentFilled st v r)
    (reached : ∀ ref, at_.root = none → at_.through = some ref → ∀ t ∈ st.targetsOf st.nodes.length ref,
      t.selected v (evalAll σ v st) = true → ReferentFilled st v t.root)
    (tags : ∀ r, at_.root = some r → tagsAlike σ st v a r ((placeUnder σ st v r at_.path).map (.ref · [])) = true)
    (partTags : ∀ ref, at_.root = none → at_.through = some ref → ∀ t ∈ st.targetsOf st.nodes.length ref,
      t.selected v (evalAll σ v st) = true → ∀ p, throughPlace σ st v a.store ref t at_.path = some p →
        tagsAlike σ st v a t.root (some (.ref p [])) = true)
    (there : a.store.borrowedThere place = true) (is_ : at_.Is st a v place) (has : at_.Keys st v keys) :
    FormationFacts start b st a v at_ keys := by
  refine ⟨counted, ?_, ?_⟩
  · intro r root
    have here := (is_.1 r root).1
    obtain ⟨ver, version⟩ : ∃ ver, st.rootVer r = some ver := by
      have found : placeAtPath σ st v r (at_.path.canonical st.canon) = some place := here
      unfold placeAtPath at found
      split at found
      · next _ ver _ version => exact ⟨ver, version⟩
      · cases found
    refine ⟨before r root, after r root, formal_leads laws well covers ready (led r root) here, ?_, ?_, tags r root⟩
    · intro empty plain
      rw [empty] at here
      exact root_has_content covers ready plain (filled r root) here there
    · intro ref projection
      exact projected_keys laws covers ready projection version (after r root)
  · intro root ref through t mem chosen
    obtain ⟨⟨u, one, found⟩, valid, _⟩ := is_.2 ref through
    obtain rfl : t = u := by
      have listed : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) :=
        List.mem_filter.2 ⟨mem, chosen⟩
      rw [one] at listed
      exact List.mem_singleton.1 listed
    have recorded : t.capture.isRun = false → t.capture.isSaved = false → t.projection = st.projectionOf t.root :=
      fun run _ => selected_projection (ready.targets ref valid t mem chosen) run
    refine ⟨recorded, fun empty plain =>
      through_content covers ready (reached ref root through t mem chosen) found there empty plain,
      fun own input => ?_, partTags ref root through t mem chosen⟩
    unfold PlaceAt.Keys at has
    rw [through] at has
    exact formed_part_keys well one recorded has input

end Facts

/-! ## On the edge of a row -/

section Edge

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt}

variable (R src m prior s f) in
/-- What `ReferencesForm` takes of a frame whose row, handle or guard is walked, at every
cut of its edge.

- `valid`: the parameter of each referent a later act goes to is valid there.
- `led`: the version and the store lead each later act to one place.
- `filled`: the referent each later act goes to has a content there.
- `reached`: so has the referent of a target that a later act goes to through a
  reference, whatever became of that referent's parameter.
- `counted`: where the next act forms a reference to a place, each subscript of the
  place is a `u64`.
- `ready`: what the state has of its roots and its references' targets.
- `tags`: when the next act forms a reference from a root, the version of the
  referent has the store's tags above the place.
- `partTags`: the same holds for a place reached through another reference
  when forming a reference. -/
structure FormationInputs : Prop where
  valid : ∀ {acc acts st a held}, InRow R src m prior s f acc acts st a held → ∀ v, held v →
    CoversUnder (R.setting src) st a v → ∀ act ∈ acts, ∀ r path, act.place? = some ⟨.root r, path⟩ →
      formalValid st a r = true
  led : ∀ {acts st a held}, OnEdge R src m prior s f acts st a held → ∀ v, held v →
    CoversUnder (R.setting src) st a v → ledAlike (R.setting src) st v a acts = true
  filled : ∀ {acc acts st a held}, InRow R src m prior s f acc acts st a held → ∀ v, held v →
    CoversUnder (R.setting src) st a v → ∀ act ∈ acts, ∀ r path, act.place? = some ⟨.root r, path⟩ →
      ReferentFilled st v r
  reached : ∀ {acts st a held}, OnEdge R src m prior s f acts st a held → ∀ v, held v →
    CoversUnder (R.setting src) st a v → ∀ act ∈ acts, ∀ ref path, act.place? = some ⟨.through ref, path⟩ →
      ∀ t ∈ st.targetsOf st.nodes.length ref, t.selected v (evalAll (R.setting src) v st) = true →
        ReferentFilled st v t.root
  counted : ∀ {act later st a held}, OnEdge R src m prior s f (act :: later) st a held → ∀ v, held v →
    CoversUnder (R.setting src) st a v → ∀ (at_ : PlaceAt) name ty, at_.forming name ty = some act →
      PathCounted (R.setting src) st v at_.path
  ready : ∀ {acts st a held}, OnEdge R src m prior s f acts st a held → ∀ v, held v →
    CoversUnder (R.setting src) st a v → FormationReady st a v
  tags : ∀ {act later st a held}, OnEdge R src m prior s f (act :: later) st a held → ∀ v, held v →
    CoversUnder (R.setting src) st a v → ∀ (at_ : PlaceAt) name ty, at_.forming name ty = some act →
      ∀ r, act.place? = some ⟨.root r, at_.path⟩ →
        tagsAlike (R.setting src) st v a r ((placeUnder (R.setting src) st v r at_.path).map (.ref · [])) = true
  partTags : ∀ {act later st a held}, OnEdge R src m prior s f (act :: later) st a held → ∀ v, held v →
    CoversUnder (R.setting src) st a v → ∀ (at_ : PlaceAt) name ty, at_.forming name ty = some act →
      ∀ ref, act.place? = some ⟨.through ref, at_.path⟩ →
        ∀ t ∈ st.targetsOf st.nodes.length ref, t.selected v (evalAll (R.setting src) v st) = true →
          ∀ p, throughPlace (R.setting src) st v a.store ref t at_.path = some p →
            tagsAlike (R.setting src) st v a t.root (some (.ref p [])) = true

/-- The formation facts of every walk come from these inputs at its frame. -/
theorem references_form_of
    (supplied : ∀ {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
      {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
      {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
      {written : Tree → Tree}, OperandPremises env start received m prior s f K fn rd q written →
        FormationInputs R src m prior s f) : ReferencesForm := by
  intro R src env start received m prior s f Q E K fn rd q written given p _ _ fuel name acts at_ found ty act later
    forming st b held edge _ c out taken acc events row row_ before after v holds covers place keys there is_ has
  obtain ⟨_, _, h⟩ := given.premises
  have inputs := supplied given
  have goes : ∀ r, at_.root = some r → act.place? = some ⟨.root r, at_.path⟩ := by
    intro r root
    simp only [PlaceAt.forming, PlaceAt.formationRoot, root, Option.some.injEq] at forming
    subst forming
    rfl
  have passes : ∀ ref, at_.root = none → at_.through = some ref → act.place? = some ⟨.through ref, at_.path⟩ := by
    intro ref root through
    simp only [PlaceAt.forming, PlaceAt.formationRoot, root, through, Option.map_some, Option.some.injEq] at forming
    subst forming
    rfl
  have next_ := K.edge_after (Formed.place_rootless found) (place_rowFree found) edge taken
  have here := given.edge next_
  have well := (here.formed h.accepts h.reads h.laws).1
  obtain ⟨_, initial⟩ := given.inRow edge before
  obtain ⟨_, final⟩ := given.inRow next_ after
  obtain ⟨⟨u, earlier, covered⟩, _⟩ := FormsProof.acts_back taken ⟨v, holds, covers⟩
  refine formation_facts h.laws well covers (inputs.ready here v holds covers)
    (inputs.counted here v holds covers _ _ _ forming)
    (fun r root => inputs.valid initial u earlier covered act (List.mem_append_right _ List.mem_cons_self) r _
      (goes r root))
    (fun r root => inputs.valid final v holds covers act List.mem_cons_self r _ (goes r root))
    (fun r root known steps => ?_)
    (fun r root => inputs.filled final v holds covers act List.mem_cons_self r _ (goes r root))
    (fun ref root through => inputs.reached here v holds covers act List.mem_cons_self ref _ (passes ref root through))
    (fun r root => inputs.tags here v holds covers at_ name ty forming r (goes r root))
    (fun ref root through => inputs.partTags here v holds covers at_ name ty forming ref (passes ref root through))
    there is_ has
  exact ledAlike.place (inputs.led here v holds covers) List.mem_cons_self (more := [])
    (by rw [List.append_nil]; exact goes r root) known steps

end Edge

end DescribeProof.Formation
end Kernel
