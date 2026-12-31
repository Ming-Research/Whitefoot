module

public import Whitefoot.DescribeProof.Expressions.ExchangeApart
public import Whitefoot.DescribeProof.Expressions.ExchangeKept
public import Whitefoot.DescribeProof.Expressions.ExchangeTaken
public import Whitefoot.DescribeProof.Expressions.ListedRuns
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

/-- One actual exchange, up to the point where both old values are available.
The two requirements below use the same walks and written operands. -/
structure ExchangeSite (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) where
  s : StrandId
  f : Frame SourcePt
  strand : Strand SourcePt
  ready : Ready m s f
  found : m.strand? s = some strand
  plain : strand.reach.redirect = []
  fn : SourceFn
  lookup : (R.source src).fn? f.point.fn = some fn
  tree : Tree
  rd : ActReads (R.setting src)
  fuel : Nat
  pos : SPos
  written : Tree → Tree
  listed : (tree, rd, fuel, pos, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point
  e : Tree
  inside : (pos, written e) ∈ typedExprs fn
  origin : RowOrigin R src f fn rd pos written e
  ck : List Tree
  kids : e.kids = [.node "call" ck]
  swap : resolveCall (R.params src) (R.source src) (.node "call" ck) = .exchange
  n : Option String
  n' : Option String
  left : Tree
  right : Tree
  args : callArgs ck = [(n, left), (n', right)]
  first : Tree
  second : Tree
  arg₁ : referredPlace? left = some first
  arg₂ : referredPlace? right = some second
  name : String
  ty : (R.setting src).Ty
  unit : rd.litTy .unit = some ty
  as : List (Act (R.setting src))
  bs : List (Act (R.setting src))
  l : PlaceAt
  r : PlaceAt
  i : Act (R.setting src)
  j : Act (R.setting src)
  c : Act (R.setting src)
  d : Act (R.setting src)
  firstActs : placeActs rd (name ++ " operand 0") fuel first = some (as, l)
  secondActs : placeActs rd (name ++ " operand 1") fuel second = some (bs, r)
  ri : l.reading (name ++ " operand 0") = some i
  rj : r.reading (name ++ " operand 1") = some j
  wc : l.writing (name ++ " operand 1") (name ++ " first written") = some c
  wd : r.writing (name ++ " operand 0") (name ++ " second written") = some d
  st : State (R.setting src)
  a : ArrivalAt (R.setting src)
  b : ArrivalAt (R.setting src)
  endWalk : ArrivalAt (R.setting src)
  held : SValuation → Prop
  mid : SValuation → Prop
  out : SValuation → Prop
  acc : List RowEvent
  es : List RowEvent
  es' : List RowEvent
  p : Place
  q : Place
  ks : List Place
  ks' : List Place
  next : Row SourcePt
  row : InRow R src m prior s f acc (as ++ bs ++ [i, j, c, d, .lit name .unit ty]) st a held
  located : Located R src m prior s f strand l r as bs [i, j, c, d, .lit name .unit ty] st a b endWalk
    held mid out acc es es' p q ks ks' next
  secondWalk : Walks (Q := SourcePt) strand.reach b.store
    (withAtom (R.params src) (R.source src) f.readAct rd.names fuel right) (.gives endWalk.store es' (.ref q ks'))
  x : Owned
  y : Owned
  existsP : endWalk.store.placeExists p = true
  px : endWalk.store.get? p = some (.owned x)
  qy : endWalk.store.get? q = some (.owned y)
  safe : p.covers q = true → p = q

/-- Shared facts at the two operand cuts, only needed for a consumption. -/
def ExchangeInputs (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ u : ExchangeSite R src m prior, u.l.through ≠ none →
    (∃ root ver, Act.write root [] .consumed ver ∈ u.bs) →
    ExchangeCuts u.l (u.st.applyAll u.as) u.b u.mid ((u.st.applyAll u.as).applyAll u.bs) u.endWalk u.out

/-- The indirect destination at the cut between writes of this exchange.
The caller supplies the reads and the first write, including its input
valuation. Neither the second write nor its result is assumed. -/
def SecondTargetAt (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ u : ExchangeSite R src m prior,
    let st := (u.st.applyAll u.as).applyAll u.bs
    let read := (st.perform u.i).perform u.j
    ∀ mid out, u.endWalk.store.put u.p (some (.owned u.y)) = some mid →
      ActsTaken (R.setting src) st [u.i, u.j] u.endWalk u.endWalk u.out out →
      Saved read u.endWalk out (u.name ++ " operand 0") (.owned u.x) →
      Saved read u.endWalk out (u.name ++ " operand 1") (.owned u.y) →
      (∀ z, out z → CoversUnder (R.setting src) read u.endWalk z →
        u.l.Is read u.endWalk z u.p ∧ u.r.Is read u.endWalk z u.q) →
      ExchangeThrough R src m prior u.s u.f
        (u.acc ++ u.es ++ u.es' ++ [.access { kind := .read, place := u.p } none,
          .access { kind := .read, place := u.q } none])
        read u.endWalk out u.c u.d u.name u.ty u.p u.q u.r u.y mid

/-- The remaining second-target obligation for #2416. -/
def ExchangeSecondTarget : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays →
    ReferencesSelect → ReferentsTyped → ReferentsKnown → ReferentsLedAlike →
    EveryDescribed KeepsRootKeys → WrittenPlacesLed → EveryDescribed SecondTargetAt

/-- A row that exchanges two places and its acts take the exchange together. -/
theorem exchanges_of_found (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (others : OthersAndAtomic)
    (written_ : WrittenPlacesLed)
    (read : EveryDescribed PlacesRead) (inputs : EveryDescribed ExchangeInputs)
    (target : ExchangeSecondTarget) : EveryDescribed RowExchanges := by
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
    row stands fun b mid c' out es es' p p' ks ks' _ _ _ _ at_ secondWalk po qo existsP there one two => ?_
  obtain ⟨x, y, rfl, rfl, safe⟩ := exchange_places_apart h free reach ready found plain at_.stands po qo
  let site : ExchangeSite R src m prior :=
    ⟨s, f, strand, ready, found, plain, fn, fn_, tree, rd, fuel, q, written, listed, e, inside, origin, ck, kids,
      swap, _, _, _, _, args, _, _, left, right, name, ty, unit, as, bs, l, r, i, j, c, d, firstActs, secondActs,
      ri, rj, wc, wd, st, a, b, c', held, mid, out, acc, es, es', p, p', ks, ks', _, row, at_, secondWalk, x, y, existsP, po, qo, safe⟩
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
  exact exchange_completed (e := e) h free reach ready found plain takes ordinary inRow at_.stands ri rj wc wd po qo
    one two safe runs found₂
    (fun out' next z hz cover is_ => reads r _ j rj _ _ _ _ _ next z hz cover p' y is_ qo) tc td typedUnit
    fun out' taken sx sy named =>
      target covered formed typed ways selects refs known led keys written_
        R w permits src env start received h free m prior so site _ out' one taken sx sy named

/-- The value of each expression of a row and what its acts name are the same, with
the exchange supplied by the theorem above. -/
theorem values_of_found (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (writes : EveryDescribed WritesTake)
    (others : OthersAndAtomic) (written_ : WrittenPlacesLed)
    (read : EveryDescribed PlacesRead) (inputs : EveryDescribed ExchangeInputs)
    (target : ExchangeSecondTarget) :
    EveryDescribed ValuesTake :=
  values_of_exchange places forms entries selections whole covered formed typed ways selects refs known led keys writes others
    (exchanges_of_found places forms entries selections whole covered formed typed ways selects refs known led keys others written_ read inputs target)

end Kernel.DescribeProof
