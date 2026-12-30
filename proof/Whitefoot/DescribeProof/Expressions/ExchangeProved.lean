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

- `kept`: a consumption in the second operand preserves a first place reached through a reference.
- `through`: where a reference leads to the second place, it leads there after
  the first write too. -/
structure OperandsFound (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (l r : PlaceAt) (i j c d : Act (R.setting src)) (result : String)
    (ty : (R.setting src).Ty) (st : State (R.setting src)) (a : ArrivalAt (R.setting src)) (held : SValuation → Prop)
    (acc : List RowEvent) (p q : Place) (y : Owned) (offsets : List (Act (R.setting src)))
    (firstState : State (R.setting src)) (b : ArrivalAt (R.setting src)) (mid : SValuation → Prop) : Prop where
  kept : l.through ≠ none → (∃ root ver, Act.write root [] .consumed ver ∈ offsets) →
    ExchangeCuts l firstState b mid st a held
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
        p q y bs (st.applyAll as) b mid

/-- A row that exchanges two places and its acts take the exchange together. -/
theorem exchanges_of_found (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (others : OthersAndAtomic)
    (written_ : WrittenPlacesLed)
    (read : EveryDescribed PlacesRead) (found_ : EveryDescribed ExchangeFound) : EveryDescribed RowExchanges := by
  intro R w permits src env start received h free m prior so s f strand ready found plain fn fn_ tree rd fuel q written
    listed e inside origin ck kids swap name _ _ gives st a held acc row k stands takes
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
    OnEdge.next (later := [.lit name .unit ty]) (by simpa using row.1)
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
  have inRow : InRow R src m prior s f (acc ++ es ++ es') [i, j, c, d, .lit name .unit ty]
      ((st.applyAll as).applyAll bs) c' out :=
    ⟨at_.last.on, by rw [List.append_assoc]; exact at_.valid.1, at_.last.placed⟩
  obtain ⟨well, formedLast⟩ := inRow.1.formed h.accepts h.reads h.laws
  have beforeD := RootTypes.formed_append (xs := [i, j, c]) (ys := [d, .lit name .unit ty]) formedLast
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
    have used := exchange_in_use (later := [c, d, .lit name .unit ty]) h.laws well (before := [i])
      (Bool.and_eq_true_iff.mpr ⟨fi, rfl⟩)
      (Formed.rootless_one (Formed.reading_rootless _ _ _ ri)) rj fj keys
    have here : l.Is ((st.applyAll as).applyAll bs) c' v p := by
      by_cases direct : l.through = none
      · have cuts : ExchangeCuts l (st.applyAll as) b mid ((st.applyAll as).applyAll bs) c' out := by
          constructor <;> intro _ _ _ _ through <;> rw [direct] at through <;> cases through
        exact exchange_first given secondActs ri wc at_ cuts (given.namesPlaced inRow) existsP po hv cover
      · by_cases takes : ∃ root ver, Act.write root [] .consumed ver ∈ bs
        · exact exchange_first given secondActs ri wc at_ (both.kept direct takes) (given.namesPlaced inRow) existsP po hv cover
        · exact exchange_quiet h.laws (at_.edge.on.formed h.accepts h.reads h.laws) secondActs ri wc
            at_.second at_.refersFirst takes existsP hv cover
    have storage := exchange_storage h.laws well
      (second there used) wd beforeD.1 fd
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
