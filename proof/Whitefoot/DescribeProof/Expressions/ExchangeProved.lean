import Whitefoot.DescribeProof.Expressions.ExchangeApart
import Whitefoot.DescribeProof.Expressions.ExchangeKept
import Whitefoot.DescribeProof.Expressions.ExchangeTaken
import Whitefoot.DescribeProof.Expressions.ListedRuns
import Whitefoot.DescribeProof.HeldReferences.Known

/-!
# The exchange of a row, from its two located operands [OP-11]

`exchanges_of_found` proves `RowExchanges` from the statements about places
and references, and `values_of_found` supplies it to `values_of_exchange`.
Both take of the two operands what `ExchangeFound` lists: that the
first place is still the one found after the second operand is evaluated, and that a
reference leads the second write to its place after the first write. That each read finds
its value is `PlacesRead`, which is not of the exchange alone.
-/

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend

section Use

variable {σ : StateSetting}

private theorem reading_steady {q : PlaceAt} {name : String} {act : Act σ} (read : q.reading name = some act) :
    FormsProof.steady act = true := by
  unfold PlaceAt.reading at read
  split at read
  · cases read; rfl
  · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 read
    subst act
    rfl

/-- The second operand is in use where the two reads come next. Its own read is
formed after the first one, which gives no root a version. -/
theorem exchange_in_use (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {i j : Act σ}
    {l r : PlaceAt} {left right : String} (ri : l.reading left = some i) (rj : r.reading right = some j)
    (fi : i.formedIn st = true) (fj : j.formedIn (st.perform i) = true) {v : SValuation} {ks : List Place}
    (keys : r.Keys st v ks) {later : List (Act σ)} (inside : j ∈ later) : r.InUse st later := by
  have still := reading_steady ri
  unfold FormsProof.steady at still
  rw [Bool.and_eq_true] at still
  obtain ⟨quiet, wf⟩ := perform_quiet laws (wellFormed_iff.1 well) i fi still.1
  refine ⟨fun direct root at_ => ?_, .inr ⟨j, inside, ?_⟩, fun root ref through => ?_⟩
  · simp only [PlaceAt.reading, at_, Option.some.injEq] at rj
    subst rj
    simp only [Act.formedIn, Bool.and_eq_true] at fj
    have capture := fj.1.2
    unfold State.capturePath at capture
    obtain ⟨el, type⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.mp capture).1
    obtain ⟨ver, _, here, _⟩ := versionType_spec type
    rw [quiet.rootVer] at here
    rw [here]
    rfl
  · cases root : r.root with
    | some name =>
      simp only [PlaceAt.reading, root, Option.some.injEq] at rj
      subst rj
      exact ⟨⟨.root name, r.path⟩, by simp [PlaceAt.paths, root], [], by simp [Act.place?]⟩
    | none =>
      cases through : r.through with
      | none => simp [PlaceAt.reading, root, through] at rj
      | some ref =>
        simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at rj
        subst rj
        exact ⟨⟨.through ref, r.path⟩, by simp [PlaceAt.paths, through], [], by simp [Act.place?]⟩
  · have known := FormsProof.reading_known rj fj root ref through
    unfold PlaceAt.Keys at keys
    rw [through] at keys
    obtain ⟨h, content, _⟩ := Option.map_eq_some_iff.1 keys
    have has_ : st.has (st.canon ref) = true := by
      obtain ⟨n, mem, name⟩ := node_of_content content
      rw [← name]
      exact has_of_mem mem
    have same : (st.perform i).canon ref = st.canon ref := by
      unfold State.canon
      rw [FormsProof.act_names laws well fi still.2 (FormsProof.known_of_content content)]
    have before : st.placesKnown (st.canon ref) = st.placesKnown ref :=
      HeldReferences.known_canon st _ (canon_of_has well has_)
    have after : (st.perform i).placesKnown ((st.perform i).canon ref) = (st.perform i).placesKnown ref :=
      HeldReferences.known_canon _ _ (canon_of_has (wellFormed_iff.2 wf) (by
        rw [same]
        exact has_of_sub quiet.adds.nodes has_))
    rw [← before, ← HeldReferences.known_in well (wellFormed_iff.2 wf) quiet.adds.nodes has_, ← same, after]
    exact known

/-- The write may be separated from the walk by the other operand, the
two reads and a write. Its formation still checks every original target.
In particular the located operand cannot be the readonly number of entries. -/
theorem exchange_storage (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {a : ArrivalAt σ} {v : SValuation} {q : PlaceAt} {p : KeyedPlace} (reads : q.Reads st a v p)
    {x ver : String} {act : Act σ} (writes : q.writing x ver = some act)
    {before : List (Act σ)} (formed : st.actsFormed before = true)
    (write : act.formedIn (st.applyAll before) = true) : q.Is st a v p.place := by
  rcases reads with is | ⟨_, _, _, _, _, ref, through, t, _, number, found⟩
  · exact is
  obtain ⟨_, _, _, ty, _⟩ := found.number.physical
  obtain ⟨_, type, _⟩ := Option.bind_eq_some_iff.1 ty
  have has_ := has_of_tyOf type
  have kept := RootTypes.keeps_acts laws (wellFormed_iff.1 well) formed
  have names := kept.names.canon (RootTypes.known_of_ty type)
  have wf := FormsProof.acts_wellFormed laws well formed
  have sub : ∀ n ∈ st.nodes, n ∈ (st.applyAll before).nodes := fun n mem =>
    List.mem_of_find?_eq_some (kept.nodes _ _ (node?_of_mem (wf_parts well).1 mem))
  have same := ClauseReads.targets_in well wf sub has_
  have canon : (st.applyAll before).canon ((st.applyAll before).canon ref) =
      (st.applyAll before).canon ref := by
    rw [names]
    exact canon_of_has wf (has_of_sub sub has_)
  rw [FormsProof.targets_canon _ (canon_of_has well has_), ← names, FormsProof.targets_canon _ canon] at same
  simp only [PlaceAt.writing, through, Option.some.injEq] at writes
  subst act
  simp only [Act.formedIn, Bool.and_eq_true, List.all_eq_true] at write
  have mem : t ∈ (st.applyAll before).targetsOf (st.applyAll before).nodes.length ref := by
    rw [same]
    exact (List.mem_filter.1 (found.one.symm ▸ List.mem_singleton.2 rfl :
      t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)))).1
  have writable := (write.1.1.1.2 t mem).2.2
  rw [number] at writable
  cases writable

end Use

/-- A read that comes next on an edge, at a place the walk has found, finds there what
the store holds (`FormsProof.ReadsAt`). What it takes of a parameter's referent, and of
the one target of a reference whose root the code does not know, is true of each read of
a row. -/
def PlacesRead (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → ∀ (q : PlaceAt) name act, q.reading name = some act →
    ∀ acc rest st a held, InRow R src m prior s f acc (act :: rest) st a held →
    ∀ v, held v → CoversUnder (R.setting src) st a v → ∀ p u, q.Is st a v p →
      a.store.get? p = some (.owned u) → FormsProof.ReadsAt st a v q p u

/-- What the proof of an exchange takes of its two located operands.

- `kept`: evaluating the second operand preserves a first place reached through a reference.
- `through`: where a reference leads to the second place, it leads there after
  the first write too. -/
structure OperandsFound (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (l r : PlaceAt) (i j c d : Act (R.setting src)) (result : String)
    (ty : (R.setting src).Ty) (st : State (R.setting src)) (a : ArrivalAt (R.setting src)) (held : SValuation → Prop)
    (acc : List RowEvent) (p q : Place) (y : Owned) : Prop where
  kept : l.through ≠ none → ∀ v, held v → CoversUnder (R.setting src) st a v → l.Is st a v p
  through : ∀ mid out, a.store.put p (some (.owned y)) = some mid → ActsTaken (R.setting src) st [i, j] a a held out →
    (∀ z, out z → CoversUnder (R.setting src) ((st.perform i).perform j) a z →
      l.Is ((st.perform i).perform j) a z p ∧ r.Is ((st.perform i).perform j) a z q) →
    ExchangeThrough R src m prior s f
      (acc ++ [.access { kind := .read, place := p } none, .access { kind := .read, place := q } none])
      ((st.perform i).perform j) a out c d result ty p q r y mid

/-- `OperandsFound` of each exchange that a row stands at once its operands are
located. -/
def ExchangeFound (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f strand, Ready m s f → m.strand? s = some strand → strand.reach.redirect = [] →
    ∀ fn, (R.source src).fn? f.point.fn = some fn → ∀ tree rd fuel at_ written,
      (tree, rd, fuel, at_, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ depth first second left right fst snd result ty as bs l r i j c d,
      placeActs rd left depth first = some (as, l) → placeActs rd right depth second = some (bs, r) →
      l.reading left = some i → r.reading right = some j →
      l.writing right fst = some c → r.writing left snd = some d →
    ∀ st a b c' held mid out acc es es' p q ks ks' next x y,
      Located R src m prior s f strand l r as bs [i, j, c, d, .lit result .unit ty] st a b c' held mid out acc es es'
        p q ks ks' next →
      c'.store.placeExists p = true → c'.store.get? p = some (.owned x) → c'.store.get? q = some (.owned y) → (p.covers q = true → p = q) →
      OperandsFound R src m prior s f l r i j c d result ty ((st.applyAll as).applyAll bs) c' out (acc ++ es ++ es')
        p q y

/-- A row that exchanges two places and its acts take the exchange together. -/
theorem exchanges_of_found (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (others : OthersAndAtomic)
    (written_ : WrittenPlacesLed)
    (read : EveryDescribed PlacesRead) (found_ : EveryDescribed ExchangeFound) : EveryDescribed RowExchanges := by
  intro R w permits src env start received h free m prior so s f strand ready found plain fn fn_ tree rd fuel q written
    listed e inside origin ck kids swap _ _ _ gives st a held acc row k stands takes
  have reach := newest_reached so.execution
  have given := at_reading (s := s) (f := f) covered formed typed ways selects refs known led keys others h free so
    (cutting (rowWalking (h.runsAt free reach) (h.tries free) ready found plain takes False)) fn_ listed (.inl ready) (fun edge => edge)
    (fun ⟨_, stands, _⟩ => ⟨_, RowAt.valid stands⟩)
    (fun _ {_ _ _} ⟨_, stands, cut⟩ => by
      cases cut with
      | outside _ _ other => exact other rfl
      | same =>
        obtain ⟨u, path, _⟩ := RowAt.stands stands
        exact whole R w permits src env start received h free m prior so s f strand ready found u _ path)
  obtain ⟨_, _, _, _, _, _, args, left, right, made⟩ := exchange_arguments kids swap gives
  obtain ⟨as, bs, l, r, i, j, c, d, ty, firstActs, secondActs, unit, ri, rj, wc, wd, rfl, rfl⟩ := exchange_acts made
  have four : OnEdge R src m prior s f (as ++ bs ++ [i, j, c, d]) st a held :=
    OnEdge.next (later := [.lit _ .unit ty]) (by simpa using row.1)
  obtain ⟨_, _, tc, td⟩ := exchange_writes_on_edge h.accepts h.reads h.laws fn_ four listed inside kids swap args left
    right firstActs secondActs ri rj wc wd
  simp only [State.applyAll_append] at tc td
  have typedUnit := exchange_result_type h.accepts h.reads h.laws fn_ row.1 listed inside kids swap args unit
  have ordinary : OrdinaryExchangePaths R src m prior s f :=
    fun ref steps right ver st a held edge v hv cover valid resolves t only c ty hc hty _ =>
      (written_ covered formed ways selects R w permits src env start received h free m prior so s f ready ref steps (.value right) ver st a held edge
        v hv cover valid resolves t only c ty hc hty).2.1
  refine exchange_of_located places forms entries selections given listed inside origin kids swap args left right firstActs secondActs ri rj wc wd
    row stands fun b mid c' out es es' p p' ks ks' _ _ _ _ at_ po qo existsP there one two => ?_
  obtain ⟨x, y, rfl, rfl, safe⟩ := exchange_places_apart h free reach ready found plain at_.stands po qo
  have both := found_ R w permits src env start received h free m prior so s f strand ready found plain fn fn_ tree rd
    fuel q written listed _ _ _ _ _ _ _ _ _ as bs l r i j c d firstActs secondActs ri rj wc wd st a b c' held mid out
    acc es es' p p' ks ks' _ x y at_ existsP po qo safe
  have inRow : InRow R src m prior s f (acc ++ es ++ es') [i, j, c, d, .lit _ .unit ty]
      ((st.applyAll as).applyAll bs) c' out :=
    ⟨at_.last.on, by rw [List.append_assoc]; exact at_.valid.1, at_.last.placed⟩
  obtain ⟨well, formedLast⟩ := inRow.1.formed h.accepts h.reads h.laws
  have beforeD := RootTypes.formed_append (xs := [i, j, c]) (ys := [d, .lit _ .unit ty]) formedLast
  have fd := (Bool.and_eq_true_iff.mp beforeD.2).1
  simp only [State.actsFormed, Bool.and_eq_true] at formedLast
  obtain ⟨fi, fj, _⟩ := formedLast
  have reads := read R w permits src env start received h free m prior so s f ready
  have runs := OnEdge.runs_listed at_.last.on h.accepts h.reads h.laws fn_
  have found₂ : ∀ v, out v → CoversUnder (R.setting src) ((st.applyAll as).applyAll bs) c' v →
      l.Is ((st.applyAll as).applyAll bs) c' v p ∧ r.Is ((st.applyAll as).applyAll bs) c' v p' ∧
        FormsProof.ReadsAt ((st.applyAll as).applyAll bs) c' v l p x := by
    intro v hv cover
    obtain ⟨second, keys⟩ := at_.refersSecond v hv cover p' ks' rfl
    have used := fun later inside => exchange_in_use h.laws well ri rj fi fj keys (later := later) inside
    have here : l.Is ((st.applyAll as).applyAll bs) c' v p := by
      by_cases direct : l.through = none
      · exact exchange_direct given firstActs secondActs ri direct at_ (given.namesPlaced inRow) existsP po hv cover
      · exact both.kept direct v hv cover
    have storage := exchange_storage h.laws well
      (second there (used _ (List.mem_cons_of_mem _ List.mem_cons_self))) wd beforeD.1 fd
    exact ⟨here, storage,
      reads l _ i ri _ _ _ _ _ inRow v hv cover p x here po⟩
  exact exchange_completed (e := e) h free reach ready found plain takes ordinary inRow at_.stands ri rj wc wd po qo
    one two safe runs found₂
    (fun out' next z hz cover is_ => reads r _ j rj _ _ _ _ _ next z hz cover p' y is_ qo) tc td typedUnit
    fun out' taken named => both.through _ out' one taken named

/-- The value of each expression of a row and what its acts name are the same, with
the exchange supplied by the theorem above. -/
theorem values_of_found (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (writes : EveryDescribed WritesTake)
    (others : OthersAndAtomic) (written_ : WrittenPlacesLed)
    (read : EveryDescribed PlacesRead) (found_ : EveryDescribed ExchangeFound) :
    EveryDescribed ValuesTake :=
  values_of_exchange places forms entries selections whole covered formed typed ways selects refs known led keys writes others
    (exchanges_of_found places forms entries selections whole covered formed typed ways selects refs known led keys others written_ read found_)

end Kernel.DescribeProof
