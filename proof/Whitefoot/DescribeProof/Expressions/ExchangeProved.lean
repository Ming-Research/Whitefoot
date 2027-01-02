module

public import Whitefoot.DescribeProof.Expressions.ExchangeApart
public import Whitefoot.DescribeProof.Expressions.ExchangeFinish
public import Whitefoot.DescribeProof.Expressions.ExchangeKept
public import Whitefoot.DescribeProof.Expressions.ExchangeOneType
public import Whitefoot.DescribeProof.Expressions.ExchangeTaken
public import Whitefoot.DescribeProof.Expressions.ListedRuns
public import Whitefoot.DescribeProof.Expressions.NoValuation
public import Whitefoot.DescribeProof.HeldReferences.Known

/-!
# The exchange of a row, from its two located operands [OP-11]

`exchanges_of_found` proves `RowExchanges` from the statements about places
and references, and `values_of_found` supplies it to `values_of_exchange`.
The two operand cuts supply local reference facts. Only the indirect
second write uses the open statement `ExchangeSecondTarget`.
-/

@[expose] public section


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

/-- Shared facts at the two operand cuts, only needed for a consumption. -/
def ExchangeInputs (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ u : ExchangeSite R src m prior, u.l.through ≠ none →
    (∃ root ver, Act.write root [] .consumed ver ∈ u.bs) →
    ExchangeCuts u.l (u.st.applyAll u.as) u.b u.mid ((u.st.applyAll u.as).applyAll u.bs) u.endWalk u.out

/-- The row and its acts take the exchange together where the second place is reached through
a reference. The reads found both places, and the second write uses what they found. -/
theorem exchange_indirect {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (u : ExchangeSite R src m prior) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (writes : WritesTake R src env start m prior) {ref : String} (via : u.r.through = some ref)
    (row : InRow R src m prior u.s u.f (u.acc ++ u.es ++ u.es') [u.i, u.j, u.c, u.d, .lit u.name .unit u.ty]
      ((u.st.applyAll u.as).applyAll u.bs) u.endWalk u.out)
    (runs : FormsProof.RunsListed (R.setting src) ((u.st.applyAll u.as).applyAll u.bs))
    (found : ∀ v, u.out v → CoversUnder (R.setting src) ((u.st.applyAll u.as).applyAll u.bs) u.endWalk v →
      u.l.Is ((u.st.applyAll u.as).applyAll u.bs) u.endWalk v u.p ∧
        u.r.Is ((u.st.applyAll u.as).applyAll u.bs) u.endWalk v u.q ∧
        FormsProof.ReadsAt ((u.st.applyAll u.as).applyAll u.bs) u.endWalk v u.l u.p u.x)
    (readRight : ∀ out, InRow R src m prior u.s u.f
        (u.acc ++ u.es ++ u.es' ++ [.access { kind := .read, place := u.p } none])
        [u.j, u.c, u.d, .lit u.name .unit u.ty] (((u.st.applyAll u.as).applyAll u.bs).perform u.i) u.endWalk out →
      ∀ z, out z → CoversUnder (R.setting src) (((u.st.applyAll u.as).applyAll u.bs).perform u.i) u.endWalk z →
        u.r.Is (((u.st.applyAll u.as).applyAll u.bs).perform u.i) u.endWalk z u.q →
        FormsProof.ReadsAt (((u.st.applyAll u.as).applyAll u.bs).perform u.i) u.endWalk z u.r u.q u.y)
    {ty : (R.setting src).Ty}
    (leftType : RootTypes.valueTy ((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j)
      (u.name ++ " operand 0") = some ty)
    (rightType : RootTypes.valueTy ((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j)
      (u.name ++ " operand 1") = some ty)
    (unit : u.rd.exprTy u.e = some u.ty ∧ (R.setting src).typed .unit u.ty = true)
    (firstTyped : u.c.WritesTyped ((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j))
    (lastTyped : u.d.WritesTyped (((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j).perform u.c))
    {middle store : Store} (one : u.endWalk.store.put u.p (some (.owned u.y)) = some middle)
    (two : middle.put u.q (some (.owned u.x)) = some store) (target : SecondTargetAt R src env start m prior) :
    let acts := [u.i, u.j, u.c, u.d, Act.lit u.name .unit u.ty]
    let events := [RowEvent.access { kind := .read, place := u.p } none, .access { kind := .read, place := u.q } none] ++
      changeRecords u.p (some (.owned u.y)) ++ changeRecords u.q (some (.owned u.x))
    WalkTaken ((u.st.applyAll u.as).applyAll u.bs) acts u.endWalk u.out
      (fun es b => ValidOn m u.s u.f.readAct (u.acc ++ u.es ++ u.es') es ((u.st.applyAll u.as).applyAll u.bs) u.endWalk
        (((u.st.applyAll u.as).applyAll u.bs).applyAll acts) b)
      (fun _ v value => StandsFor u.rd (((u.st.applyAll u.as).applyAll u.bs).applyAll acts) u.e u.name v value) []
      (.gives store events (.owned .unit)) := by
  obtain ⟨⟨machine, path, agrees, _⟩, _, ordinary⟩ := u.located.stands
  obtain ⟨well, formed⟩ := row.1.formed h.accepts h.reads h.laws
  have last : (u.indirectSite via ty machine path agrees).last = u.d := by
    have wd := u.wd
    simp only [PlaceAt.writing, via, Option.some.injEq] at wd
    exact wd
  have done := exchange_finish h free reach writes u.ready u.found (u.indirectSite via ty machine path agrees)
    (input := u.out) rfl rfl rfl ordinary (by rw [last]; exact row) well (by rw [last]; exact formed) runs found
    (by rw [last]; exact readRight) leftType rightType (typedHeld_of_typed h.laws unit.2) firstTyped one
    (by rw [last]; exact lastTyped)
    (fun right reads sx sy named mid out first same placed next z hz cz v hv cv memo places took root old t base steps
        write => by
      rw [last] at next
      exact target u middle right one reads sx sy named mid out first same placed next z hz cz v hv cv memo places took
        root old t base steps write ref via)
    two
  dsimp only at done
  rw [last] at done
  obtain ⟨b, final, taken, stored, _, _, valid, value⟩ := done
  refine ⟨b, final, taken, stored, ?_, fun z hz _ => ⟨(value z hz).1, fun t known => ?_⟩⟩
  · exact Eq.mpr (congrArg (fun es => ValidOn m u.s u.f.readAct (u.acc ++ u.es ++ u.es') es
      ((u.st.applyAll u.as).applyAll u.bs) u.endWalk _ b) (List.append_assoc ..)) valid
  · cases Option.some.inj (unit.1.symm.trans known)
    exact typedHeld_of_typed h.laws unit.2

/-- A row that exchanges two places and its acts take the exchange together. -/
theorem exchanges_at_cuts (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (others : OthersAndAtomic)
    (paths : EveryDescribed fun R src _ _ m prior =>
      ∀ s f, Ready m s f → OrdinaryExchangePaths R src m prior s f)
    (read : EveryDescribed PlacesRead) (inputs : EveryDescribed ExchangeInputs)
    (target : EveryDescribed SecondTargetAt) : EveryDescribed RowExchanges := by
  intro R w permits src env start received h free m prior so s f strand ready found plain fn fn_ tree rd fuel q written
    listed e inside origin ck kids swap name acts result gives st a held acc row k stands takes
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
  obtain ⟨firstSingle, secondSingle, as, bs, l, r, i, j, c, d, ty, firstActs, secondActs, unit, ri, rj, wc, wd, actEq, resultEq⟩ := exchange_acts made
  subst acts result
  have four : OnEdge R src m prior s f (as ++ bs ++ [i, j, c, d]) st a held :=
    OnEdge.next (later := [.lit name .unit ty]) (by simpa using row.1)
  obtain ⟨_, _, valueTypes, writesTyped⟩ := exchange_writes_on_edge h.accepts h.reads h.laws fn_ four listed inside kids args left
    right firstActs secondActs ri rj wc wd
  simp only [State.applyAll_append] at writesTyped valueTypes
  have typedUnit := exchange_result_type h.accepts h.reads h.laws fn_ row.1 listed inside kids swap unit
  have ordinary := paths R w permits src env start received h free m prior so s f ready
  refine exchange_of_located (h := h) (reach := reach) (free := free) places forms entries selections given listed inside origin kids swap args left right
    firstSingle secondSingle firstActs secondActs ri rj wc wd
    row stands fun b mid c' out es es' p p' ks ks' _ _ _ _ at_ firstBegins secondBegins po qo existsP there one two => ?_
  obtain ⟨x, y, rfl, rfl, safe⟩ := exchange_places_apart h free reach ready found plain at_.stands po qo
  let site : ExchangeSite R src m prior :=
    ⟨s, f, strand, ready, found, plain, fn, fn_, tree, rd, fuel, q, written, listed, e, inside, origin, ck, kids,
      swap, _, _, _, _, args, _, _, left, right, firstSingle, secondSingle, name, ty, unit, as, bs, l, r, i, j, c, d, firstActs, secondActs,
      ri, rj, wc, wd, st, a, b, c', held, mid, out, acc, es, es', p, p', ks, ks', _, row, at_, firstBegins, secondBegins, x, y, existsP,
      there, po, qo, safe⟩
  by_cases some_ : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll as).applyAll bs) c' v
  case neg => exact walk_without h.validity fun v hv cover => some_ ⟨v, hv, cover⟩
  have oneType := site.one_type places forms entries selections h free reach given some_
  obtain ⟨tc, td⟩ := writesTyped oneType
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
        · exact exchange_first given secondActs ri wc at_
            (inputs R w permits src env start received h free m prior so site direct takes)
            (given.namesPlaced inRow) existsP po hv cover
        · exact exchange_quiet h.laws (at_.edge.on.formed h.accepts h.reads h.laws) secondActs ri wc
            at_.second at_.refersFirst takes existsP hv cover
    have storage := exchange_storage h.laws well
      (second there used) wd beforeD.1 fd
    exact ⟨here, storage,
      reads l _ i ri _ _ _ _ _ inRow v hv cover p x here po⟩
  have readRight := fun out' next z hz cover is_ =>
    reads r _ j rj (acc ++ es ++ es' ++ [.access { kind := .read, place := p } none])
      [c, d, .lit name .unit ty] _ _ out' next z hz cover p' y is_ qo
  cases via : r.through with
  | none =>
    exact exchange_completed (e := e) h free reach ready found plain takes ordinary inRow at_.stands ri rj wc wd po qo
      one two safe runs found₂ readRight tc td typedUnit via
  | some ref =>
    obtain ⟨t, _, typeL, _⟩ := valueTypes
    exact exchange_indirect site h free reach takes via inRow runs found₂ readRight typeL (oneType.symm.trans typeL)
      typedUnit tc td one two (target R w permits src env start received h free m prior so)

/-- Conditional application when the caller has the general path theorem. -/
theorem exchanges_of_found (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (others : OthersAndAtomic)
    (written_ : WrittenPlacesLed)
    (read : EveryDescribed PlacesRead) (inputs : EveryDescribed ExchangeInputs)
    (target : ExchangeSecondTarget) : EveryDescribed RowExchanges := by
  refine exchanges_at_cuts places forms entries selections whole covered formed typed ways selects refs known led keys others
    ?_ read inputs (target covered formed typed ways selects refs known led keys written_)
  intro R w permits src env start received h free m prior so s f ready
  exact fun ref steps right ver st a held edge v hv cover valid resolves t only c ty hc hty _ =>
    (written_ covered formed ways selects R w permits src env start received h free m prior so s f ready
      ref steps (.value right) ver st a held edge v hv cover valid resolves t only c ty hc hty).2.1

/-- The value of each expression of a row and what its acts name are the same, with
the exchange supplied by the theorem above. -/
theorem values_of_found (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (writes : EveryDescribed WritesTake)
    (others : OthersAndAtomic) (written_ : WrittenPlacesLed)
    (read : EveryDescribed PlacesRead) (inputs : EveryDescribed ExchangeInputs)
    (target : ExchangeSecondTarget) :
    EveryDescribed ValuesTake :=
  values_of_exchange places forms entries selections whole covered formed typed ways selects refs known led keys writes others
    (exchanges_of_found places forms entries selections whole covered formed typed ways selects refs known led keys others written_ read inputs target)

end Kernel.DescribeProof
