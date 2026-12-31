module

public import Whitefoot.DescribeProof.Expressions.DescriptorCuts
public import Whitefoot.DescribeProof.Expressions.MeasureTypes

/-!
# The measures of a place, and the step for places (part L8, #2200)

`stored_evaluated`, `count_evaluated` and `entries_evaluated` are the part `reads` of the
induction's step (`PlacesTo`) for an atom that is a measure, and `places_of_facts` puts the three
parts of the step together from what the cuts have (`CutFacts`, `MeasureFacts`).

The setting has the measure the row reads (`measure_selects`), and the source types the
borrow of a run whose length is read (`length_typed`). `MeasureFacts` is what a measure
takes besides:

- `present`: the base of a constant measure, which the row does not read, is there.
- `based`: the version a measure is read of holds a value of its type (`PlaceAt.Based`).
- `counted`: a reference whose length is read is valid, and its number of elements is a value
  of the type a length is read at; a map stores the number of the entries selected.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

/-- What the acts and the walks of measures take of the state and the arrival at their cuts. -/
structure MeasureFacts (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (fn : SourceFn) (rd : ActReads (R.setting src)) (q : SPos)
    (written : Tree → Tree) : Prop where
  present : ∀ {p b z at_ later st c out}, measured? (R.params src) (R.source src) p = some (b, .constant z) →
    (q, written (placeExpr p)) ∈ typedExprs fn → FoundCut R src m prior s f fn rd q written b at_ later st c out →
    at_.InUse st later → ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ kp : KeyedPlace,
      Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (b.kids.drop 1)) st c v kp →
      ∃ u, c.store.get? kp.place = some (.owned u)
  based : ∀ {p at_ name k act later st c out}, FoundCut R src m prior s f fn rd q written p at_ (act :: later) st c out →
    at_.measuring name k = some act → at_.InUse st (act :: later) →
    ∀ v, out v → CoversUnder (R.setting src) st c v → at_.Based st v
  counted : ∀ {recorded name ref later st c out}, InRow R src m prior s f recorded (.lengthOf name ref :: later) st c out →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ rb es ks,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.range rb es ks) →
      referenceValid st c v ref = true ∧
        (R.setting src).typed (.int 64 false (Int.ofNat es.length)) ((R.setting src).int 64 false) = true ∧
          ∀ p : Place, rb = ⟨p, true⟩ → ∀ u, c.store.get? (p.below [Layout.lengths, es.length]) = some u →
            u = .owned (.int 64 false (Int.ofNat es.length))

section Measures

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- At the cut where a measure's base has been found, the act that reads the measure is
taken and names what the row goes on with, where the base holds a value of that measure. -/
theorem stored_named (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written) (measures : MeasureFacts R src m prior s f fn rd q written)
    {bs : List Tree} {how : MeasureRead} {label name : String} {act : Act (R.setting src)} {fuel : Nat} {as : List (Act (R.setting src))} {at_ : PlaceAt}
    (walked : WalkedOn R src f fn rd q written (.node "place" bs))
    (found : placeActs rd name fuel (.node "place" bs) = some (as, at_)) (measuring : at_.measuring name label = some act)
    {later st b c held out} (edge : K.Edge (as ++ act :: later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (taken : ActsTaken (R.setting src) st as b c held out)
    (selects : FoundCut R src m prior s f fn rd q written (.node "place" bs) at_ (act :: later) (st.applyAll as) c out →
      ∀ ty, at_.TypeAt (st.applyAll as) ty → MeasureSelects (R.setting src) ty label how) {row : Row Q} {evs : List RowEvent}
    (beside : K.Stands row evs (st.applyAll as) c) {kp : KeyedPlace}
    (value : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll as) c v →
      Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps ((Tree.node "place" bs).kids.drop 1))
          (st.applyAll as) c v kp ∧
        (PlaceThere c.store kp.place → at_.InUse (st.applyAll as) (act :: later) →
          at_.Reads (st.applyAll as) c v kp) ∧ at_.Keys (st.applyAll as) v kp.keys)
    {e : Tree} (typed : TypedAfter rd (st.applyAll as) [act] e name) {h : Held}
    (has : FoundCut R src m prior s f fn rd q written (.node "place" bs) at_ (act :: later) (st.applyAll as) c out →
      at_.InUse (st.applyAll as) (act :: later) → ∀ v, out v → CoversUnder (R.setting src) (st.applyAll as) c v →
        ∃ u, c.store.get? kp.place = some (.owned u) ∧
          ∀ ty, (R.setting src).typed u ty = true → MeasureSelects (R.setting src) ty label how →
            (R.setting src).hasMeasure ty label = true ∧
              ∃ z, (R.setting src).measure ty label u = some z ∧ h = .owned (.int 64 false z)) :
    ((st.applyAll as).applyAll [act]).roots = (st.applyAll as).roots ∧
      ∃ last, ActsTaken (R.setting src) (st.applyAll as) [act] c c out last ∧
        ∀ w, last w → CoversUnder (R.setting src) ((st.applyAll as).applyAll [act]) c w →
          StandsFor rd ((st.applyAll as).applyAll [act]) e name w h := by
  obtain ⟨w, permits, prem⟩ := given.premises
  have rootless : Formed.Rootless as := (Formed.walks_rootless rd fuel).place _ _ _ found
  have edge1 := K.edge_after rootless edge taken
  obtain ⟨well, formed⟩ := (given.edge edge1).formed prem.accepts prem.reads prem.laws
  have formed : act.formedIn (st.applyAll as) = true := by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact formed.1
  have use : at_.InUse (st.applyAll as) (act :: later) := measuring_inUse measuring formed
  have cut := foundCut_of given rfl walked found edge placed taken beside
  have ordinary : at_.through = none → ∀ r, at_.root = some r → (st.applyAll as).formal? r = none :=
    fun none_ r root => (root_ordinary given found edge placed taken none_ root).1
  have goes : ∀ r, at_.root = some r → ∃ act' ∈ act :: later, act'.place? = some ⟨.root r, at_.path⟩ := fun r root =>
    ⟨act, List.mem_cons_self, measuring_root measuring root⟩
  obtain ⟨last', taken', named⟩ := measure_names (h := h) prem.laws
    (fun z inType => prem.laws.count_words.whole z (prem.laws.count_range z inType)) well
    ((given.edge edge1).runs_listed prem.accepts prem.reads prem.laws given.fn_) measuring formed
    (selects cut) fun v holds covers => by
      obtain ⟨u, got, says⟩ := has cut use v holds covers
      obtain ⟨reached, reads, _⟩ := value v holds covers
      rcases reads (.inr ⟨u, got⟩) use with is_ | ⟨w, at_w, _, number⟩
      · exact ⟨is_, fun u got => facts.reads prem.laws cut use goes ordinary holds covers reached is_ got,
          measures.based cut measuring use v holds covers, u, got, says⟩
      · -- A number of selected entries has no measure.
        obtain ⟨empty, ref, through, n⟩ := number.numberRef
        obtain ⟨_, _, fits⟩ := facts.number cut ref w through empty use v holds covers n
        have same := number_stored n.table
        rw [at_w, owned_of_get got] at same
        cases same
        obtain ⟨ty, type⟩ := measuring_typeAt measuring formed
        obtain ⟨ref', rty, through', refers, leads⟩ := type.2 number.1
        rw [through] at through'
        cases through'
        rw [empty] at leads
        have leads : some rty = some ty := leads
        injection leads with eqTy
        subst ty
        obtain ⟨_, _, value', _⟩ := says rty (fits rty refers) (selects cut _ type)
        have none_ : (R.setting src).measure rty label w.value = none :=
          prem.laws.count_words.unmeasured _ _ _ rty label (fits rty refers)
        rw [none_] at value'
        cases value'
  exact ⟨measuring_roots prem.laws well measuring formed, last', taken',
    fun w holds _ => stands_for typed (named w holds).1 (named w holds).2⟩

/-- An atom that is a constant or a stored measure is the number the row finds. -/
theorem stored_evaluated (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written) (measures : MeasureFacts R src m prior s f fn rd q written)
    {n : Nat} (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n + 1) {ps : List Tree}
    (mem : (q, written (placeExpr (.node "place" ps))) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written (.node "place" ps)) {base : Tree} {how : MeasureRead}
    (measure : measured? (R.params src) (R.source src) (.node "place" ps) = some (base, how))
    (stored : (∃ z, how = .constant z) ∨ ∃ path, how = .word path) {fuel' : Nat} {name x : String}
    {acts : List (Act (R.setting src))}
    (gives : atomActs rd name (fuel' + 1) (.node "atom" [.node "place" ps]) = some (acts, x)) {later st b held acc}
    {k : Held → Row Q} (edge : K.Edge (acts ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (stands : K.Stands (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
      (.node "atom" [.node "place" ps]) k) acc st b) :
    Evaluated K (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps])) k
      acts (fun st _ v h => StandsFor rd st (atomExpr (.node "atom" [.node "place" ps])) x v h) (Alike E) [] acc st b
      held := by
  obtain ⟨w, permits, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have typed : TypedAfter rd st acts (atomExpr (.node "atom" [.node "place" ps])) x :=
    (given.edge edge).next.typed prem.accepts prem.reads prem.laws given.fn_ listed (e := atomExpr
    (.node "atom" [.node "place" ps])) mem (exprActs_atom.trans gives)
  obtain ⟨rfl, made⟩ := atomActs_measured (by rw [reading_measure listed]; exact measure) gives
  have owns : how.owner base = base ∧ ∀ k, how.name k = k := by
    rcases stored with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨fl, t, as, at_, act, last, found, measuring, rfl⟩ := measureActs_stored
    (by rcases stored with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by simp, by simp⟩) made
  rw [owns.1] at found
  rw [owns.2] at measuring
  obtain ⟨bs, e, rfl, split_⟩ := measured_base measure
  have walked : WalkedOn R src f fn rd q written (.node "place" bs) := by
    rw [split_] at origin
    refine ⟨⟨[e], .inl ?_⟩, origin_prefix origin rfl (fun _ hk => List.mem_append_left _ hk)⟩
    rw [split_] at mem
    exact mem
  have edge_ : K.Edge (as ++ act :: later) st b held := by
    rw [show as ++ act :: later = as ++ [act] ++ later by simp]
    exact edge
  obtain ⟨goes, at_place, among⟩ := measuring_goes measuring
  rcases stored with ⟨z, rfl⟩ | ⟨path, rfl⟩
  · have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps]) :
        (Held → Row Q) → Row Q) = fun k => withPlace (R.params src) (R.source src) f.readAct rd.names fuel
          (.node "place" bs) fun _ => k (.owned (.int 64 false z)) := funext fun k => withAtom_constant measure k
    rw [walk] at stands ⊢
    refine (places_found given facts atoms le rfl walked found edge_ placed stands).bind_used
      (V := fun _ (k : Held → Row Q) => k (.owned (.int 64 false z))) (.inr ⟨act, [], goes, rfl, at_place, among⟩) ?_
    intro events y y' c out taken left value alike beside
    obtain ⟨roots, last', taken', named⟩ := stored_named given facts measures walked found measuring
      edge_ placed taken (fun cut _ type => measure_selects given measure mem last cut measuring type) beside value
      (TypedAfter.after typed) (h := .owned (.int 64 false z)) fun cut use v holds covers => by
        obtain ⟨u, got⟩ := measures.present measure mem cut use v holds covers y (value v holds covers).1
        refine ⟨u, got, fun ty fits selects => ?_⟩
        obtain ⟨measured, each⟩ := selects
        exact ⟨measured, z, each u fits, rfl⟩
    exact .here (x := Held.owned (.int 64 false z)) (y := Held.owned (.int 64 false z)) beside (Alike.refl _) taken' roots named
  · have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps]) :
        (Held → Row Q) → Row Q) = fun k => withPlace (R.params src) (R.source src) f.readAct rd.names fuel
          (.node "place" bs) fun y => .read (y.below path).place k := funext fun k => withAtom_word measure k
    rw [walk] at stands ⊢
    refine (places_found given facts atoms le rfl walked found edge_ placed stands).bind_used
      (V := fun y (k : Held → Row Q) => .read (y.below path).place k) (.inr ⟨act, [], goes, rfl, at_place, among⟩) ?_
    intro events y y' c out taken left value alike beside
    cases alike
    have named := fun (h : Held) => stored_named (h := h) given facts measures walked found measuring
      edge_ placed taken (fun cut _ type => measure_selects given measure mem last cut measuring type) beside value
      (TypedAfter.after typed)
    have rootless : Formed.Rootless as := (Formed.walks_rootless rd fl).place _ _ _ found
    obtain ⟨well, formed⟩ := (given.edge (K.edge_after rootless edge_ taken)).formed prem.accepts prem.reads prem.laws
    have formed : act.formedIn (st.applyAll as) = true := by
      simp only [State.actsFormed, Bool.and_eq_true] at formed
      exact formed.1
    show Evaluated K (fun k => .read (y.below path).place k) k [act] _ _ _ _ _ _ _
    refine .read_there beside (measuring_roots prem.laws well measuring formed) fun h got there _ => ?_
    rw [K.stays] at got there
    obtain ⟨ty, type⟩ := measuring_typeAt measuring formed
    have below : path ≠ [] := (measure_selects given measure mem last
      (foundCut_of given rfl walked found edge_ placed taken beside) measuring type).1
    obtain ⟨u, whole, _⟩ := exists_front (p := y.place) below there
    refine (named h fun _ _ _ _ _ => ⟨u, whole, fun ty fits selects => ?_⟩).2
    obtain ⟨_, measured, each⟩ := selects
    obtain ⟨z, at_z, value'⟩ := each u fits
    exact ⟨measured, z, value', Option.some.inj (got.symm.trans (get_part whole at_z))⟩

/-- An atom that is a page count is the number of pages of the length the row finds stored in the
container, the place before the page selector. -/
theorem pages_evaluated (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written) (measures : MeasureFacts R src m prior s f fn rd q written)
    {n : Nat} (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n + 1) {ps : List Tree}
    (mem : (q, written (placeExpr (.node "place" ps))) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written (.node "place" ps)) {base : Tree} {path : List Nat} {size : Nat}
    (measure : measured? (R.params src) (R.source src) (.node "place" ps) = some (base, .pages path size))
    {fuel' : Nat} {name x : String} {acts : List (Act (R.setting src))}
    (gives : atomActs rd name (fuel' + 1) (.node "atom" [.node "place" ps]) = some (acts, x)) {later st b held acc}
    {k : Held → Row Q} (edge : K.Edge (acts ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (stands : K.Stands (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
      (.node "atom" [.node "place" ps]) k) acc st b) :
    Evaluated K (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps])) k
      acts (fun st _ v h => StandsFor rd st (atomExpr (.node "atom" [.node "place" ps])) x v h) (Alike E) [] acc st b
      held := by
  obtain ⟨w, permits, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have typed : TypedAfter rd st acts (atomExpr (.node "atom" [.node "place" ps])) x :=
    (given.edge edge).next.typed prem.accepts prem.reads prem.laws given.fn_ listed (e := atomExpr
    (.node "atom" [.node "place" ps])) mem (exprActs_atom.trans gives)
  obtain ⟨rfl, made⟩ := atomActs_measured (by rw [reading_measure listed]; exact measure) gives
  cases paged : pagedOwner? base with
  | none =>
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps]) :
        (Held → Row Q) → Row Q) = fun _ => .outside "a page count of a place that selects no pages" :=
      funext fun k => (withAtom_pages measure k).trans (by rw [paged] <;> rfl)
    rw [walk]
    exact .outside (by decide +kernel)
  | some owner =>
  obtain ⟨fl, t, as, at_, act, _, found, measuring, rfl⟩ := measureActs_stored ⟨by simp, by simp⟩ made
  have owns : (MeasureRead.pages path size).owner base = owner := by simp only [MeasureRead.owner, paged, Option.getD_some]
  rw [owns] at found
  have measuring : at_.measuring name MeasureCell.pageCount.name = some act := measuring
  have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps]) :
      (Held → Row Q) → Row Q) = fun k => withPlace (R.params src) (R.source src) f.readAct rd.names fuel owner
        fun y => .read (y.below path).place (withPageCount size k) :=
    funext fun k => (withAtom_pages measure k).trans (by rw [paged] <;> rfl)
  rw [walk] at stands ⊢
  obtain ⟨last, o', g, parted, lastKids, reads⟩ := measured_parts measure
  obtain ⟨bs, _, rfl, _⟩ := measured_base measure
  obtain ⟨rfl, sel, o, d, final, selKids, dot, paging⟩ := paged_shape paged
  obtain ⟨front, whole⟩ := List.getLast?_eq_some_iff.1 final
  have whole : bs = front ++ [sel] := whole
  subst whole
  have owner_ : Tree.node (Tree.node "place" (front ++ [sel])).prod (Tree.node "place" (front ++ [sel])).kids.dropLast =
      .node "place" front := by
    show Tree.node "place" (front ++ [sel]).dropLast = _
    rw [List.dropLast_concat]
  rw [owner_] at found stands ⊢
  have parted : ps = front ++ [sel, last] := by
    have parted : ps = front ++ [sel] ++ [last] := parted
    rw [parted, List.append_assoc]
    rfl
  have mem_ : (q, written (placeExpr (.node "place" (front ++ [sel, last])))) ∈ typedExprs fn := by
    rw [← parted]
    exact mem
  have walked : WalkedOn R src f fn rd q written (.node "place" front) := by
    rw [parted] at origin
    exact ⟨⟨[sel, last], .inl mem_⟩, origin_prefix origin rfl (fun _ hk => List.mem_append_left _ hk)⟩
  have edge_ : K.Edge (as ++ act :: later) st b held := by
    rw [show as ++ act :: later = as ++ [act] ++ later by simp]
    exact edge
  obtain ⟨goes, at_place, among⟩ := measuring_goes measuring
  refine (places_found given facts atoms le rfl walked found edge_ placed stands).bind_used
    (V := fun y (k : Held → Row Q) => .read (y.below path).place (withPageCount size k))
    (.inr ⟨act, [], goes, rfl, at_place, among⟩) ?_
  intro events y y' c out taken left value alike beside
  cases alike
  have selects := fun (cut : FoundCut R src m prior s f fn rd q written (.node "place" front) at_ (act :: later)
      (st.applyAll as) c out) ty (type : at_.TypeAt (st.applyAll as) ty) =>
    pages_selects given (b := .node "place" front) selKids dot paging ⟨o', g, lastKids, reads⟩ mem_ cut measuring type
  have named := fun (h : Held) => stored_named (h := h) given facts measures walked found measuring
    edge_ placed taken selects beside value (TypedAfter.after typed)
  have rootless : Formed.Rootless as := (Formed.walks_rootless rd fl).place _ _ _ found
  obtain ⟨well, formed⟩ := (given.edge (K.edge_after rootless edge_ taken)).formed prem.accepts prem.reads prem.laws
  have formed : act.formedIn (st.applyAll as) = true := by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact formed.1
  show Evaluated K (fun k => .read (y.below path).place (withPageCount size k)) k [act] _ _ _ _ _ _ _
  refine .read_pages beside (measuring_roots prem.laws well measuring formed) fun h got there => ?_
  rw [K.stays] at got there
  obtain ⟨ty, type⟩ := measuring_typeAt measuring formed
  have below : path ≠ [] := (selects (foundCut_of given rfl walked found edge_ placed taken beside) ty type).1
  obtain ⟨u, whole, _⟩ := exists_front (p := y.place) below there
  refine (named _ fun _ _ _ _ _ => ⟨u, whole, fun ty fits selects => ?_⟩).2
  obtain ⟨_, measured, each⟩ := selects
  obtain ⟨z, at_z, value'⟩ := each u fits
  have same := Option.some.inj (got.symm.trans (get_part whole at_z))
  simp only [Held.owned.injEq, Owned.int.injEq, true_and, Int.natCast_inj] at same
  subst same
  exact ⟨measured, _, value', rfl⟩

/-- Where a reference's length is read next, the act is taken and names the number of
elements of the run it refers to. -/
theorem count_named (given : OperandPremises env start received m prior s f K fn rd q written)
    (measures : MeasureFacts R src m prior s f fn rd q written) {name ref : String} {e : Tree}
    {later : List (Act (R.setting src))} {st : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (edge : K.Edge ([.lengthOf name ref] ++ later) st c out)
    (typed : TypedAfter rd st [.lengthOf name ref] e name) {rb : RunBase} {es ks : List Place}
    (content : ∀ v, out v → CoversUnder (R.setting src) st c v →
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.range rb es ks)) {row : Row Q} {acc : List RowEvent}
    (stands : K.Stands row acc st c) {h : Held}
    (is : h = .owned (.int 64 false (Int.ofNat es.length)) ∨
      ∃ p : Place, rb = ⟨p, true⟩ ∧ c.store.get? (p.below [Layout.lengths, es.length]) = some h) :
    (st.applyAll [.lengthOf name ref]).roots = st.roots ∧
      ∃ last, ActsTaken (R.setting src) st [.lengthOf name ref] c c out last ∧
        ∀ w, last w → CoversUnder (R.setting src) (st.applyAll [.lengthOf name ref]) c w →
          StandsFor rd (st.applyAll [.lengthOf name ref]) e name w h := by
  obtain ⟨w, permits, prem⟩ := given.premises
  obtain ⟨well, formed⟩ := (given.edge edge).formed prem.accepts prem.reads prem.laws
  have formed : (Act.lengthOf (σ := R.setting src) name ref).formedIn st = true := by
    simp only [List.singleton_append, State.actsFormed, Bool.and_eq_true] at formed
    exact formed.1
  obtain ⟨recorded, inRow⟩ := given.inRow edge stands
  obtain ⟨last, taken, named⟩ := length_names (h := h) prem.laws well formed fun v holds covers => by
    obtain ⟨valid, fits, stored⟩ := measures.counted inRow v holds covers rb es ks (content v holds covers)
    refine ⟨valid, content v holds covers, fits, ?_⟩
    rcases is with is | ⟨p, base, got⟩
    · exact is
    · exact stored p base h got
  exact ⟨lengthOf_roots prem.laws well formed, last, taken,
    fun w holds _ => stands_for typed (named w holds).1 (named w holds).2⟩

/-- The number of elements of the run a reference is of. -/
theorem count_evaluated (given : OperandPremises env start received m prior s f K fn rd q written)
    (measures : MeasureFacts R src m prior s f fn rd q written) {name ref : String} {e : Tree}
    {later : List (Act (R.setting src))} {st : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (edge : K.Edge ([.lengthOf name ref] ++ later) st c out)
    (typed : TypedAfter rd st [.lengthOf name ref] e name) {x y : Held}
    (content : ∀ v, out v → CoversUnder (R.setting src) st c v →
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some x) (alike : Alike E x y) {k : Held → Row Q}
    {acc : List RowEvent} {target : List ActPath} (stands : K.Stands (withCount k y) acc st c) :
    Evaluated K (fun k => withCount k x) k [.lengthOf name ref] (fun st _ v h => StandsFor rd st e name v h) (Alike E)
      target acc st c out := by
  cases x with
  | owned o =>
    show Evaluated K (fun _ => .outside "a length of a value that is no range reference") k _ _ _ _ _ _ _ _
    exact .outside (by decide +kernel)
  | ref p ks =>
    show Evaluated K (fun _ => .outside "a length of a value that is no range reference") k _ _ _ _ _ _ _ _
    exact .outside (by decide +kernel)
  | range rb es ks =>
    have same := alike.leaf rfl
    subst same
    obtain ⟨roots, last, taken, named⟩ := count_named given measures edge typed content stands (.inl rfl)
    exact .here (x := Held.owned (.int 64 false (Int.ofNat es.length))) (y := Held.owned (.int 64 false (Int.ofNat es.length)))
      stands (Alike.refl _) taken roots named

/-- The number of the entries of a map a reference selects, which the map stores. -/
theorem entries_evaluated (given : OperandPremises env start received m prior s f K fn rd q written)
    (measures : MeasureFacts R src m prior s f fn rd q written) {name ref : String} {e : Tree}
    {later : List (Act (R.setting src))} {st : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (edge : K.Edge ([.lengthOf name ref] ++ later) st c out)
    (typed : TypedAfter rd st [.lengthOf name ref] e name) {x y : Held}
    (content : ∀ v, out v → CoversUnder (R.setting src) st c v →
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some x) (alike : Alike E x y) {k : Held → Row Q}
    {acc : List RowEvent} {target : List ActPath}
    (stands : K.Stands (withEntriesLength (fun p _ => .read p k) y) acc st c) :
    Evaluated K (fun k => withEntriesLength (fun p _ => .read p k) x) k [.lengthOf name ref]
      (fun st _ v h => StandsFor rd st e name v h) (Alike E) target acc st c out := by
  have other : (∀ p es ks, x ≠ .range ⟨p, true⟩ es ks) →
      (fun k : Held → Row Q => withEntriesLength (fun p _ => .read p k) x) =
        fun _ => .outside "a length of a value that is no reference to selected entries" := by
    intro no
    funext k
    unfold withEntriesLength
    split
    · next p es ks => exact absurd rfl (no p es ks)
    · rfl
  cases x with
  | owned o =>
    rw [other fun _ _ _ is => by cases is]
    exact .outside (by decide +kernel)
  | ref p ks =>
    rw [other fun _ _ _ is => by cases is]
    exact .outside (by decide +kernel)
  | range rb es ks =>
    obtain ⟨p, keyed⟩ := rb
    cases keyed with
    | false =>
      rw [other fun _ _ _ is => by cases is]
      exact .outside (by decide +kernel)
    | true =>
      have same := alike.leaf rfl
      subst same
      show Evaluated K (fun k => .read (p.below [Layout.lengths, es.length]) k) k _ _ _ _ _ _ _ _
      have stands : K.Stands (.read (p.below [Layout.lengths, es.length]) k) acc st c := stands
      obtain ⟨roots, _⟩ := count_named given measures edge typed content stands (.inl rfl)
      refine .read_there stands roots fun h got _ _ => ?_
      rw [K.stays] at got
      exact (count_named given measures edge typed content stands (.inr ⟨p, rfl, got⟩)).2

/-- An atom that is a length is the number of elements of the run its base forms or a selector
names, or of what its base's binding refers to. -/
theorem length_evaluated (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written) (measures : MeasureFacts R src m prior s f fn rd q written)
    {n : Nat} (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n) {ps : List Tree}
    (mem : (q, written (placeExpr (.node "place" ps))) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written (.node "place" ps)) {base : Tree} {how : MeasureRead}
    (measure : measured? (R.params src) (R.source src) (.node "place" ps) = some (base, how))
    (length : how = .elements ∨ how = .entries) {fuel' : Nat} {name x : String} {acts : List (Act (R.setting src))}
    (gives : atomActs rd name (fuel' + 1) (.node "atom" [.node "place" ps]) = some (acts, x)) {later st b held acc}
    {k : Held → Row Q} (edge : K.Edge (acts ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (stands : K.Stands (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
      (.node "atom" [.node "place" ps]) k) acc st b) :
    Evaluated K (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps])) k
      acts (fun st _ v h => StandsFor rd st (atomExpr (.node "atom" [.node "place" ps])) x v h) (Alike E) [] acc st b
      held := by
  obtain ⟨w, permits, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have typed : TypedAfter rd st acts (atomExpr (.node "atom" [.node "place" ps])) x :=
    (given.edge edge).next.typed prem.accepts prem.reads prem.laws given.fn_ listed (e := atomExpr
    (.node "atom" [.node "place" ps])) mem (exprActs_atom.trans gives)
  obtain ⟨rfl, made⟩ := atomActs_measured (by rw [reading_measure listed]; exact measure) gives
  cases borrow : runBorrow? base with
  | some run =>
    obtain ⟨fl, as, source, ran, rfl⟩ := measureActs_run length borrow made
    rw [List.append_assoc] at edge
    rcases length with rfl | rfl
    · have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps]) :
          (Held → Row Q) → Row Q) = fun k => withRunOf (R.params src) (R.source src) f.readAct rd.names fuel run
            fun h => withCount k h := funext fun k => (withAtom_elements measure k).trans (by rw [borrow] <;> rfl)
      rw [walk] at stands ⊢
      have baseOrigin : RowOrigin R src f fn rd q written base := by
        obtain ⟨bs, last, rfl, split_⟩ := measured_base measure
        rw [split_] at origin
        exact origin_prefix origin rfl (fun _ hk => List.mem_append_left _ hk)
      refine (runs_found given facts atoms (by omega) (e := borrowOf base) borrow (length_typed given measure mem borrow ran)
        baseOrigin.borrow ran edge
        placed stands).bind (V := fun h (k : Held → Row Q) => withCount k h) ?_
      intro events h h' c out taken left value alike beside
      exact count_evaluated given measures (K.edge_after ((Formed.walks_rootless rd fl).run _ _ _ _ ran) edge taken)
        (TypedAfter.after typed) (fun v holds covers => (value v holds covers).1) alike beside
    · have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps]) :
          (Held → Row Q) → Row Q) = fun _ => .outside "a length of a place that selects no entries" :=
        funext fun k => (withAtom_entryCount measure k).trans (by rw [run_unheld borrow] <;> rfl)
      rw [walk]
      exact .outside (by decide +kernel)
  | none =>
  cases selects : rd.descriptorFor base with
  | some d =>
    obtain ⟨fl, as, y, ran, rfl⟩ := measureActs_selected length borrow selects made
    have desc : descriptorBorrow? ((R.params src).storage (R.source src)) base = some d := by
      rw [← reading_storage listed]
      exact ActReads.descriptorFor_borrow selects
    have holder := descriptor_unheld desc
    rcases length with rfl | rfl
    · have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps]) :
          (Held → Row Q) → Row Q) = fun k => withAtom (R.params src) (R.source src) f.readAct rd.names fuel
            (borrowAtom base) fun h => withCount k h :=
        funext fun k => (withAtom_elements measure k).trans (by rw [borrow, holder, desc] <;> rfl)
      rw [walk] at stands ⊢
      have baseOrigin : RowOrigin R src f fn rd q written base := by
        obtain ⟨bs, last, rfl, split_⟩ := measured_base measure
        rw [split_] at origin
        exact origin_prefix origin rfl (fun _ hk => List.mem_append_left _ hk)
      obtain rfl : y = name ++ " run" := (RootTypes.atom_named ran (by
        intro w pl kids
        cases kids)).1
      rw [List.append_assoc] at edge
      rcases atoms fuel le (borrowAtom base) rfl
          ⟨selected_run_typed given measure mem desc (borrowed_begins ran borrow), baseOrigin.borrow.kid List.mem_cons_self⟩
          fl _ as _ ran _ st b held acc _ edge placed stands with ⟨_, t, events, p, ks, ends, _⟩ | first
      · exact .stops "a length of a value that is no range reference"
          (K.bind (V := fun h (k : Held → Row Q) => withCount k h) (e := .stops _) ends (K.outside _ _))
          fun operation => absurd operation (by decide +kernel)
      · refine first.bind (V := fun h (k : Held → Row Q) => withCount k h) ?_
        intro events h h' c out taken left value alike beside
        exact count_evaluated given measures (K.edge_after ((Formed.walks_rootless rd fl).atom _ _ _ ran) edge taken)
          (TypedAfter.after typed) (fun v holds covers => (value v holds covers).1) alike beside
    · have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps]) :
          (Held → Row Q) → Row Q) = fun _ => .outside "a length of a place that selects no entries" :=
        funext fun k => (withAtom_entryCount measure k).trans (by rw [holder] <;> rfl)
      rw [walk]
      exact .outside (by decide +kernel)
  | none =>
    obtain ⟨fl, as, at_, ref, found, empty, through, rfl⟩ := measureActs_held length borrow selects made
    obtain ⟨y, r, t, e, kids, one, scope, rfl, rfl⟩ := held_base found empty through borrow
    obtain ⟨bs, _, rfl, _⟩ := measured_base measure
    have kids : bs = [.node "pbase" [.leaf y], e] := kids
    subst kids
    have holder : referentHolder? (.node "place" [.node "pbase" [.leaf y], e]) =
        some (.node "place" [.node "pbase" [.leaf y]]) := by
      have ends : isReferentStep e = true := by
        unfold isReferentStep
        rw [one]
      show (if isReferentStep e = true then some (Tree.node "place" [.node "pbase" [.leaf y]]) else none) = _
      exact ite_eq_left ends
    rw [List.append_assoc] at edge
    have bound := withPlace_bound (prm := R.params src) (source := R.source src) (act := f.readAct) (pr := "place") (Q := Q)
      scope fuel
    rcases length with rfl | rfl
    · have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps]) :
          (Held → Row Q) → Row Q) = fun k => withPlace (R.params src) (R.source src) f.readAct rd.names fuel
            (.node "place" [.node "pbase" [.leaf y]]) fun q => .read q.place fun h => withCount k h :=
        funext fun k => (withAtom_elements measure k).trans (by rw [borrow, holder] <;> rfl)
      rw [walk] at stands ⊢
      rcases bound with bound | bound
      · rw [bound]
        exact .outside (by decide +kernel)
      · rw [bound] at stands ⊢
        refine (binding_read given scope edge placed stands).bind (V := fun h (k : Held → Row Q) => withCount k h) ?_
        intro events h h' c out taken left value alike beside
        exact count_evaluated given measures (K.edge_after (fun _ inside => by
          rw [List.mem_singleton.1 inside] <;> rfl) edge taken) (TypedAfter.after typed) value alike beside
    · have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps]) :
          (Held → Row Q) → Row Q) = fun k => withPlace (R.params src) (R.source src) f.readAct rd.names fuel
            (.node "place" [.node "pbase" [.leaf y]]) fun q => .read q.place
              fun h => withEntriesLength (fun p _ => .read p k) h :=
        funext fun k => (withAtom_entryCount measure k).trans (by rw [holder] <;> rfl)
      rw [walk] at stands ⊢
      rcases bound with bound | bound
      · rw [bound]
        exact .outside (by decide +kernel)
      · rw [bound] at stands ⊢
        refine (binding_read given scope edge placed stands).bind (V := fun h (k : Held → Row Q) => withEntriesLength (fun p _ => .read p k) h) ?_
        intro events h h' c out taken left value alike beside
        exact entries_evaluated given measures (K.edge_after (fun _ inside => by
          rw [List.mem_singleton.1 inside] <;> rfl) edge taken) (TypedAfter.after typed) value alike beside

/-- An atom that is a place is what the place or the measure it ends in gives. -/
theorem reads_found (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written) (measures : MeasureFacts R src m prior s f fn rd q written)
    {n : Nat} (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n + 1) {p : Tree} (is : p.prod = "place")
    (mem : (q, written (placeExpr p)) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written p) : AtomTaken K rd fuel (.node "atom" [p]) := by
  intro fuel' name acts x gives later st b held acc k edge placed stands
  refine .inr ?_
  cases fuel with
  | zero =>
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names 0 (.node "atom" [p]) : (Held → Row Q) → Row Q) =
        fun _ => .outside "an atom nested deeper than its tokens" := by
      funext k
      rw [withAtom]
    rw [walk]
    exact .outside (by decide +kernel)
  | succ fuel =>
  cases fuel' with
  | zero =>
    unfold atomActs at gives
    cases gives
  | succ fuel' =>
  cases p with
  | leaf t => exact absurd is (by simp [Tree.prod])
  | node pr ps =>
    have is : pr = "place" := is
    subst is
    cases measure : measured? (R.params src) (R.source src) (.node "place" ps) with
    | none => exact place_read_evaluated given facts atoms (by omega) mem origin measure gives edge placed stands
    | some made =>
      obtain ⟨base, how⟩ := made
      cases how with
      | constant z =>
        exact stored_evaluated given facts measures atoms (by omega) mem origin measure (.inl ⟨z, rfl⟩) gives edge
          placed stands
      | word path =>
        exact stored_evaluated given facts measures atoms (by omega) mem origin measure (.inr ⟨path, rfl⟩) gives
          edge placed stands
      | pages path size =>
        exact pages_evaluated given facts measures atoms (by omega) mem origin measure gives edge placed stands
      | elements =>
        exact length_evaluated given facts measures atoms (by omega) mem origin measure (.inl rfl) gives edge placed stands
      | entries =>
        exact length_evaluated given facts measures atoms (by omega) mem origin measure (.inr rfl) gives edge placed stands

/-- The step for places, from what the cuts of the edge have. -/
theorem places_of_facts (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written) (measures : MeasureFacts R src m prior s f fn rd q written)
    {n : Nat} (cuts : DescriptorCuts K fn rd q written (n+1)) (atoms : AtomsTo K fn rd q written n) : PlacesTo K fn rd q written (n + 1) where
  places := fun _ le _ is walked origin _ _ _ _ found _ _ _ _ _ _ edge placed stands =>
    Evaluated.map (g := fun h => h) (g' := fun h => h)
      (places_found given facts atoms le is (.of_selection is walked origin) found edge placed stands)
      (fun _ _ _ _ h => ⟨fun there => h.2.1 (.inl there), h.2.2⟩) fun _ _ same => same
  runs := fun _ le _ _ borrowed mem origin _ _ _ _ gives _ _ _ _ _ _ edge placed stands =>
    runs_found given facts atoms le borrowed mem origin gives edge placed stands
  descriptors := by
    intro fuel le o p d run one sel mem origin fuel' name as at_ ty root path base i found typed rooted selected
      later st b held acc k edge placed stands
    obtain ⟨says,first,named⟩ := cuts fuel le o p d run one sel mem origin fuel' name as at_ ty root path
      base i found typed rooted selected later st b held acc k edge placed stands
    refine first.bind_walk (V := descriptorSlots d) (.inl rfl) ?_
    intro events x y c out walk taken _ value same row
    subst y
    obtain ⟨_,_,prem⟩ := given.premises
    obtain ⟨well, formed⟩ := (given.edge (K.edge_first edge)).formed prem.accepts prem.reads prem.laws
    rw [actsFormed_append, Bool.and_eq_true] at formed
    have atCut := StateProof.Extend.wellFormed_iff.2 (RootTypes.applyAll_wf prem.laws (StateProof.Extend.wellFormed_iff.1 well) formed.1)
    exact descriptor_evaluated prem.laws (descriptor_refers formed.2) typed
      (descriptor_named prem.laws atCut formed.2 (named x c out events walk row taken value)) row
  reads := fun _ le _ is mem origin => reads_found given facts measures atoms le is mem origin

end Measures

end DescribeProof
end Kernel
