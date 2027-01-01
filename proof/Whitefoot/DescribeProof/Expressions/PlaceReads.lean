module

public import Whitefoot.DescribeProof.Expressions.ListedRuns
public import Whitefoot.DescribeProof.Expressions.PlacesJoined

/-!
# The read of a place in the induction (part L8, #2200)

`place_read_evaluated` is the part `reads` of the induction's step (`PlacesTo`) for an atom
that is a place and no measure of one: the walk finds the place, and the act that reads it
gives what the store has there. A number of selected entries is read by its own rule
(`number_place_read`), and which of the two a place is can differ between valuations
(`each_taken`).

A place that holds a value of its own is read as `ReadsAt` says, of the type its path leads
to (`read_fits`). One that holds a reference is a binding as a whole (`StepsSay.whole`), and
its read gives the reference (`whole_named`). What the read takes besides, the cut where the
place is found has (`CutFacts`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

section Reading

variable {σ : StateSetting} {at_ : PlaceAt} {st : State σ} {name : String} {act : Act σ}

/-- The act that reads a place uses it. -/
theorem reading_goes (reading : at_.reading name = some act) : ∃ p, act.place? = some p ∧ p ∈ at_.paths := by
  cases root : at_.root with
  | some r =>
    simp only [PlaceAt.reading, root, Option.some.injEq] at reading
    subst reading
    exact ⟨⟨.root r, at_.path⟩, rfl, by simp [PlaceAt.paths, root]⟩
  | none =>
    cases through : at_.through with
    | none => simp [PlaceAt.reading, root, through] at reading
    | some ref =>
      simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at reading
      subst reading
      exact ⟨⟨.through ref, at_.path⟩, rfl, by simp [PlaceAt.paths, through]⟩

/-- An act that reads a place whose root the acts know goes to that root. -/
theorem reading_root_place (reading : at_.reading name = some act) {r : String} (root : at_.root = some r) :
    act.place? = some ⟨.root r, at_.path⟩ := by
  simp only [PlaceAt.reading, root, Option.some.injEq] at reading
  subst reading
  rfl

/-- A place that the next act reads is in use. -/
theorem reading_inUse (reading : at_.reading name = some act) (formed : act.formedIn st = true)
    {later : List (Act σ)} : at_.InUse st (act :: later) := by
  obtain ⟨p, goes, mem⟩ := reading_goes reading
  refine ⟨fun _ r root => ?_, .inr ⟨act, List.mem_cons_self, p, mem, [], by rw [goes, List.append_nil]⟩,
    fun root ref through => ?_⟩
  · simp only [PlaceAt.reading, root, Option.some.injEq] at reading
    subst reading
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have capture := formed.1.2
    unfold State.capturePath at capture
    rw [Bool.and_eq_true] at capture
    obtain ⟨_, type⟩ := Option.isSome_iff_exists.1 capture.1
    obtain ⟨ver, _, version, _⟩ := versionType_spec type
    rw [version]
    rfl
  · simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at reading
    subst reading
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.2

/-- It gives no root a version. -/
theorem reading_roots (laws : StateLaws σ) (well : st.WellFormed = true) (reading : at_.reading name = some act)
    (formed : act.formedIn st = true) : (st.perform act).roots = st.roots := by
  have named : ∀ fresh : st.fresh name = true, st.has name = false ∧ st.aliases.lookup name = none ∧
      ∀ x, name ≠ entryVerName x := fun fresh =>
    ⟨(fresh_parts fresh).1, Option.isNone_iff_eq_none.1 (fresh_parts fresh).2.1, fresh_ne_entry fresh⟩
  cases root : at_.root with
  | some r =>
    simp only [PlaceAt.reading, root, Option.some.injEq] at reading
    subst reading
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨new, free, notEntry⟩ := named formed.1.1
    exact (readPlace_named laws (readable_of_wf well) new free notEntry r at_.path).spec.kept.roots
  | none =>
    cases through : at_.through with
    | none => simp [PlaceAt.reading, root, through] at reading
    | some ref =>
      simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at reading
      subst reading
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      obtain ⟨new, free, notEntry⟩ := named formed.1.1
      exact (readThrough_named laws (readable_of_wf well) new free notEntry ref at_.path).spec.kept.roots

/-- What the store holds where an ordinary root's version has a path lead is of the type
the path leads to. -/
theorem own_fits (laws : StateLaws σ) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {r : String}
    (own : st.formal? r = none) {path : SPath} {p : Place} (place : placeUnder σ st v r path = some p) {t : σ.Ty}
    (type : st.versionType r path = some t) {u : Owned} (got : a.store.get? p = some (.owned u)) :
    σ.typed u t = true := by
  obtain ⟨ver, base, at_ver, typed, leads⟩ := versionType_spec type
  obtain ⟨p0, here, selected⟩ := placed_selected covers own at_ver typed place
  obtain ⟨V, _, _, above, _, _, _⟩ := selected_ref selected (owned_of_get got)
  have content : contentIn (evalAll σ v st) ver = some (.owned V) :=
    (own_version covers own at_ver here).symm.trans (ownedAt_get above)
  have whole : σ.typed V base = true := own_read_base covers own at_ver typed V (contentValue_of content)
  have there : ReferentThere σ a.store base (.ref p0) := ⟨V, above, typedHeld_of_typed laws whole⟩
  exact selected_value_typed laws there selected
    (by rw [pathTy_canonical]; exact leads) got

/-- A value read at a place its acts name is of the type the read gives its name. -/
theorem read_fits (laws : StateLaws σ) (well : st.WellFormed = true) (reading : at_.reading name = some act)
    (formed : act.formedIn st = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {p : Place}
    {u : Owned} (names : at_.Names st a v p) (reads : ReadsAt st a v at_ p u)
    (got : a.store.get? p = some (.owned u)) : ∃ t,
      (st.perform act).tyOf ((st.perform act).canon name) = some t ∧ typedHeld σ (.owned u) t = true := by
  cases root : at_.root with
  | some r =>
    simp only [PlaceAt.reading, root, Option.some.injEq] at reading
    subst reading
    obtain ⟨t, t', rootType, leads, value⟩ := RootTypes.value_read laws (wellFormed_iff.1 well) formed
    have formed := formed
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have capture := formed.1.2
    unfold State.capturePath at capture
    rw [Bool.and_eq_true] at capture
    obtain ⟨s, type⟩ := Option.isSome_iff_exists.1 capture.1
    obtain ⟨ver, base, version, typed, leads'⟩ := versionType_spec type
    rw [RootTypes.rootTyOf_some version typed] at rootType
    cases rootType
    rw [leads] at leads'
    cases leads'
    refine ⟨t', value, typedHeld_of_typed laws ?_⟩
    cases formal : st.formal? r with
    | none => exact own_fits laws covers formal (names.1 r root) type got
    | some d => exact (reads.root r root d formal).fits t' type
  | none =>
    cases through : at_.through with
    | none => simp [PlaceAt.reading, root, through] at reading
    | some ref =>
      simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at reading
      subst reading
      obtain ⟨t, leads, value⟩ := RootTypes.value_readThrough laws (wellFormed_iff.1 well) formed
      obtain ⟨_, _, rty, _, refers, _, _, fits⟩ := reads.through root ref through
      have leads : ((st.tyOf (st.canon ref)).bind σ.referent).bind (fun t => pathTy σ t at_.path) = some t := leads
      rw [refers, Option.bind_some] at leads
      exact ⟨t, value, typedHeld_of_typed laws (fits t (by rw [pathTy_canonical]; exact leads))⟩

/-- The number of selected entries is of the type the read gives its name. -/
theorem number_fits (laws : StateLaws σ) (well : st.WellFormed = true) (reading : at_.reading name = some act)
    (formed : act.formedIn st = true) (root : at_.root = none) (empty : at_.path = []) {ref : String}
    (through : at_.through = some ref) {u : Owned}
    (fits : ∀ ty, (st.tyOf (st.canon ref)).bind σ.referent = some ty → σ.typed u ty = true) : ∃ t,
      (st.perform act).tyOf ((st.perform act).canon name) = some t ∧ typedHeld σ (.owned u) t = true := by
  simp only [PlaceAt.reading, root, through, empty, Option.map_some, Option.some.injEq] at reading
  subst reading
  obtain ⟨t, leads, value⟩ := RootTypes.value_readThrough laws (wellFormed_iff.1 well) formed
  have leads : ((st.tyOf (st.canon ref)).bind σ.referent).bind (fun t => pathTy σ t []) = some t := leads
  obtain ⟨rty, refers, is⟩ := Option.bind_eq_some_iff.1 leads
  have is : some rty = some t := is
  injection is with eqTy
  subst t
  exact ⟨rty, value, typedHeld_of_typed laws (fits rty refers)⟩

/-- The witness for a read may depend on the incoming valuation. Both ways
of reading establish the result for every output of that act. -/
theorem each_taken {a : ArrivalAt σ} {prior P : SValuation → Prop}
    (each : ∀ v, prior v → CoversUnder σ st a v →
      ActsTaken σ st [act] a a (fun u => u = v) (FromAct st act a a (fun u => u = v)) ∧
      ∀ w, FromAct st act a a (fun u => u = v) w → P w)
    (permit : ExchangeOrigin.Permit st act a a prior) :
    ∃ last, ActsTaken σ st [act] a a prior last ∧ ∀ w, last w → P w := by
  refine ⟨_, taken_one (fun v holds covers => prepare_one (each v holds covers).1 v rfl covers) permit, ?_⟩
  rintro w ⟨v, batch, holds, covers, more⟩
  exact (each v holds covers).2 w ⟨v, batch, rfl, covers, more⟩

end Reading

end FormsProof

namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

/-- A statement's walks read a measure as its rows do. -/
theorem reading_measure {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp src f pt) : rd.measure = measured? prm src := by
  unfold rowReads at listed
  split at listed
  · cases listed
  · dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      rfl
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, _, is⟩ := List.mem_map.1 listed
        cases is
        rfl
      · split at listed
        · cases List.mem_singleton.1 listed
          rfl
        · cases listed

section Cut

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

/-- What a read or a measure of a place found takes, where the store has a value there. -/
theorem CutFacts.reads (facts : CutFacts R src m prior s f fn rd q written) (laws : StateLaws (R.setting src)) {p : Tree}
    {at_ : PlaceAt} {later : List (Act (R.setting src))} {st : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (cut : FoundCut R src m prior s f fn rd q written p at_ later st c out)
    (use : at_.InUse st later) (goes : ∀ r, at_.root = some r → ∃ act ∈ later, act.place? = some ⟨.root r, at_.path⟩)
    (ordinary : at_.through = none → ∀ r, at_.root = some r → st.formal? r = none)
    {v : SValuation} (holds : out v) (covers : CoversUnder (R.setting src) st c v) {kp : KeyedPlace}
    (says : Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (p.kids.drop 1)) st c v kp)
    (is_ : at_.Is st c v kp.place) {u : Owned}
    (got : c.store.get? kp.place = some (.owned u)) : ReadsAt st c v at_ kp.place u := by
  refine reads_at laws covers is_ got (fun r d root formal => ?_) fun _ ref h t ty through content type refers => ?_
  · cases through : at_.through with
    | none =>
      rw [ordinary through r root] at formal
      cases formal
    | some ref => exact facts.formal cut ref r d through root formal (goes r root) use v holds covers kp says u got
  · obtain ⟨refTy, ty', base⟩ := facts.through cut ref h through use v holds covers
      (fun empty _ n => is_.ordinary through empty n) kp says content
    have same := base.type
    rw [type] at same
    cases same
    have same := base.refers
    rw [refers] at same
    cases same
    exact ⟨base.there, fun _ _ => ⟨base.selected, base.kept⟩⟩

/-- Where the store has at the place found no value of its own, that is a binding of the
activation as a whole. -/
theorem CutFacts.whole (facts : CutFacts R src m prior s f fn rd q written) (laws : StateLaws (R.setting src)) {p : Tree}
    {at_ : PlaceAt} {later : List (Act (R.setting src))} {st : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (cut : FoundCut R src m prior s f fn rd q written p at_ later st c out)
    (use : at_.InUse st later) {v : SValuation} (holds : out v) (covers : CoversUnder (R.setting src) st c v)
    {kp : KeyedPlace}
    (says : Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (p.kids.drop 1)) st c v kp)
    (there : c.store.placeExists kp.place = true) (empty : ownedAt c.store kp.place = none) :
    at_.through = none ∧ ∃ r, at_.root = some r ∧ at_.path = [] ∧ kp.place = Place.binding f.readAct r := by
  have by_ref : ∀ ref h, at_.through = some ref → contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h →
      ((∃ p' ks, h = .ref p' ks ∧ StepsSay (R.params src) (R.source src) { place := p', keys := ks }
          (reachedSteps (p.kids.drop 1)) at_.path st c v kp) ∨
        ∃ b es ks, h = .range b es ks ∧ ElementSays (R.params src) (R.source src) es ks
          (reachedSteps (p.kids.drop 1)) at_.path st c v kp) → False := by
    intro ref h goes content found
    obtain ⟨_, _, base⟩ := facts.through cut ref h goes use v holds covers (fun nowhere w n => by
      rw [(says.number goes nowhere n).1, number_stored n.table] at empty
      cases empty) kp says content
    obtain ⟨_, w, got⟩ := base.found laws found
    rw [got] at empty
    cases empty
  have all_ := says
  rcases all_ with ⟨r, none_, root, steps⟩ | ⟨ref, goes, ⟨p', ks, content, steps⟩ | ⟨b, es, ks, content, steps⟩⟩
  · cases whole : ownedAt c.store (Place.binding f.readAct r) with
    | none =>
      obtain ⟨path, place⟩ := steps.whole (.inl there) whole
      exact ⟨none_, r, root, path, place⟩
    | some w =>
      obtain ⟨ver, base, own⟩ := facts.own cut none_ r root use v holds covers kp says w whole
      obtain ⟨_, u, got⟩ := steps_select laws (ks := []) steps own.here own.typed own.selects own.leads own.holds
      rw [got] at empty
      cases empty
  · exact (by_ref ref _ goes content (.inl ⟨p', ks, rfl, steps⟩)).elim
  · exact (by_ref ref _ goes content (.inr ⟨b, es, ks, rfl, steps⟩)).elim

end Cut

section Reads

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- An atom that is a place, and no measure of one, is what the store has there. -/
theorem place_read_evaluated (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written)
    {n : Nat} (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n + 1) {ps : List Tree}
    (mem : (q, written (placeExpr (.node "place" ps))) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written (.node "place" ps))
    (plain : measured? (R.params src) (R.source src) (.node "place" ps) = none) {fuel' : Nat} {name x : String}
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
  have kids : (Tree.node "atom" [.node "place" ps]).kids = [.node "place" ps] := rfl
  have typedAfter := (given.edge edge).next.typed prem.accepts prem.reads prem.laws given.fn_ listed (e := atomExpr
    (.node "atom" [.node "place" ps])) mem (exprActs_atom.trans gives)
  obtain ⟨as, at_, act, found, reading, rfl, rfl⟩ := atomActs_place kids (by rw [reading_measure listed]; exact plain) gives
  have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [.node "place" ps]) :
      (Held → Row Q) → Row Q) =
      fun k => withPlace (R.params src) (R.source src) f.readAct rd.names fuel (.node "place" ps) fun y => .read y.place k :=
    funext fun k => withAtom_place kids plain k
  rw [walk] at stands ⊢
  have edge_ : K.Edge (as ++ act :: later) st b held := by
    rw [show as ++ act :: later = as ++ [act] ++ later by simp]
    exact edge
  have walked : WalkedOn R src f fn rd q written (.node "place" ps) := .of_walked rfl (.inl mem) origin
  have rootless : Formed.Rootless as := (Formed.walks_rootless rd fuel').place _ _ _ found
  obtain ⟨goes, at_place, among⟩ := reading_goes reading
  refine (places_found given facts atoms le rfl walked found edge_ placed stands).bind_used
    (V := fun y k => .read y.place k) (.inr ⟨act, [], goes, rfl, at_place, among⟩) ?_
  intro events y z c out taken left value alike beside
  cases alike
  have edge1 := K.edge_after rootless edge_ taken
  obtain ⟨well, formed⟩ := (given.edge edge1).formed prem.accepts prem.reads prem.laws
  have formed : act.formedIn (st.applyAll as) = true := by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact formed.1
  have use : at_.InUse (st.applyAll as) (act :: later) := reading_inUse reading formed
  have cut := foundCut_of given rfl walked found edge_ placed taken beside
  have goes_ : ∀ r, at_.root = some r → ∃ act' ∈ act :: later, act'.place? = some ⟨.root r, at_.path⟩ := fun r root =>
    ⟨act, List.mem_cons_self, reading_root_place reading root⟩
  have ordinary : at_.through = none → ∀ r, at_.root = some r → (st.applyAll as).formal? r = none :=
    fun none_ r root => (root_ordinary given found edge_ placed taken none_ root).1
  have typedAfter : TypedAfter rd (st.applyAll as) [act] (atomExpr (.node "atom" [.node "place" ps])) x := by
    intro t is
    have node := typedAfter t is
    rw [State.applyAll_append] at node
    exact node
  show Evaluated K (fun k => .read y.place k) k [act] _ _ _ _ _ _ _
  refine .read_there beside (reading_roots prem.laws well reading formed) fun h got there valid => ?_
  rw [K.stays] at got there
  cases value_ : ownedAt c.store y.place with
  | some u =>
    have same := ownedAt_get value_
    rw [got] at same
    cases same
    have ways : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll as) c v →
        (at_.Names (st.applyAll as) c v y.place ∧ ReadsAt (st.applyAll as) c v at_ y.place u) ∨
          ∃ w : EntriesWord, w.place = y.place ∧ w.value = u ∧ at_.IsNumber (st.applyAll as) c v w ∧
            ∀ ref, at_.through = some ref → TargetKept (R.setting src) (st.applyAll as) v ref ∧
              ∀ ty, ((st.applyAll as).tyOf ((st.applyAll as).canon ref)).bind (R.setting src).referent = some ty →
                (R.setting src).typed u ty = true := by
      intro v holds covers
      obtain ⟨reached, reads, _⟩ := value v holds covers
      rcases reads (.inl there) use with is_ | ⟨w, at_w, _, is_⟩
      · exact .inl ⟨is_.names, facts.reads prem.laws cut use goes_ ordinary holds covers reached is_ got⟩
      · obtain ⟨empty, ref, through, n⟩ := is_.numberRef
        have same := number_stored n.table
        rw [at_w, value_] at same
        cases same
        refine .inr ⟨w, at_w, rfl, is_, fun ref' through' => ?_⟩
        rw [through] at through'
        cases through'
        exact (facts.number cut ref w through empty use v holds covers n).2
    obtain ⟨last, taken', content⟩ := each_taken (act := act) (prior := out)
      (permit := .ordinary (ExchangeOrigin.reading_ordinary reading _ _ _))
      (P := fun w => contentIn (evalAll (R.setting src) w ((st.applyAll as).perform act))
        (((st.applyAll as).perform act).canon x) = some (.owned u)) fun v holds covers => by
        rcases ways v holds covers with named | number
        · exact place_read_from prem.laws well ((given.edge edge1).runs_listed prem.accepts prem.reads prem.laws given.fn_)
            reading formed got fun v' is _ => by
              cases is
              exact named
        · exact number_place_read_from prem.laws well reading formed got fun v' is _ => by
            cases is
            exact number
    refine ⟨last, taken', fun w holds covers => stands_for typedAfter (content w holds) ?_⟩
    obtain ⟨⟨v, holds, covers⟩, _⟩ := acts_back taken' ⟨w, holds, covers⟩
    rcases ways v holds covers with ⟨named, reads⟩ | ⟨w, _, _, ⟨root, empty, ref, through, _⟩, fits⟩
    · exact read_fits prem.laws well reading formed covers named reads got
    · exact FormsProof.number_fits prem.laws well reading formed root empty through (fits ref through).2
  | none =>
    obtain ⟨taken', named⟩ := named_after (st := st.applyAll as) (act := act) (name := x) (a := c) (prior := out)
      (h := h) (permit := .ordinary (ExchangeOrigin.reading_ordinary reading _ _ _)) fun v ⟨u, holds, before, _⟩ covers => by
        obtain ⟨none_, r, root, path, place⟩ :=
          facts.whole prem.laws cut use holds before (value u holds before).1 there value_
        obtain ⟨own, _, at_place⟩ := root_ordinary given found edge_ placed taken none_ root
        have at_place := at_place u holds before
        obtain ⟨ver, version⟩ := Option.isSome_iff_exists.1 (use.1 none_ r root)
        have is : act = .read x r [] := by
          simp only [PlaceAt.reading, root, path, Option.some.injEq] at reading
          exact reading.symm
        rw [is] at formed ⊢
        rw [place] at got
        exact whole_named prem.laws well formed own version covers at_place got
          (valid r [] (by rw [K.stays, place]; rfl) ⟨ver, StateProof.mem_of_lookup _ version⟩ at_place)
    exact ⟨_, taken', fun w holds _ => stands_for typedAfter (named w holds).1 (named w holds).2⟩

end Reads

end DescribeProof
end Kernel
