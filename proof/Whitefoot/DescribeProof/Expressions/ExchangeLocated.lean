module

public import Whitefoot.DescribeProof.Expressions.CallRows
public import Whitefoot.DescribeProof.Expressions.ExchangeOperands
public import Whitefoot.DescribeProof.Expressions.ExchangeTypes

/-!
# An exchange from its two operands [OP-11]

The operands are located one after the other. A stop in either is the stop
of the exchange, whose acts are taken up to the undefined one, and an operand
that holds no reference ends the row. What is left is the case where both are
located and the row stands at the exchange itself (`Located`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof StateProof.Extend RootTypes

/-- Where both operands of the exchange are located: the acts that found the
first are taken to `b`, those that found the second from there to `c`, and
the row stands at the exchange of the two places. -/
structure Located (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (strand : Strand SourcePt) (l r : PlaceAt)
    (as bs later : List (Act (R.setting src))) (st : State (R.setting src)) (a b c : ArrivalAt (R.setting src))
    (held mid out : SValuation → Prop) (acc es es' : List RowEvent) (p q : Place) (ks ks' : List Place)
    (next : Row SourcePt) : Prop where
  first : ActsTaken (R.setting src) st as a b held mid
  second : ActsTaken (R.setting src) (st.applyAll as) bs b c mid out
  refersFirst : ∀ v, mid v → CoversUnder (R.setting src) (st.applyAll as) b v →
    Refers l (bs ++ later) (st.applyAll as) b v (.ref p ks)
  refersSecond : ∀ v, out v → CoversUnder (R.setting src) ((st.applyAll as).applyAll bs) c v →
    Refers r later ((st.applyAll as).applyAll bs) c v (.ref q ks')
  valid : ValidOn m s f.readAct acc (es ++ es') st a ((st.applyAll as).applyAll bs) c
  edge : EdgeOf R src m prior s f (bs ++ later) (st.applyAll as) b mid
  last : EdgeOf R src m prior s f later ((st.applyAll as).applyAll bs) c out
  stands : RowAt R src m s f strand False (Row.exchange p q next) (acc ++ es ++ es')
    ((st.applyAll as).applyAll bs) c

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

/-- The exchange is taken where its reads and writes are once both operands
are located (`finish`). -/
theorem exchange_of_located (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm)
    {h : DescribePremises w permits src env start received} {free : RaceFreeRuns (R.started src start received) env}
    {reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m}
    {ready : Ready m s f} {found : m.strand? s = some strand} {plain : strand.reach.redirect = []}
    {writes : WritesTake R src env start m prior}
    (given : OperandPremises env start received m prior s f
      (cutting (rowWalking (h.runsAt free reach) (h.tries free) ready found plain writes False)) fn rd q written)
    {tree : Tree} {fuel depth : Nat}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {e : Tree}
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e) {ck : List Tree} (kids : e.kids = [.node "call" ck])
    (swap : resolveCall (R.params src) (R.source src) (.node "call" ck) = .exchange)
    {n n' : Option String} {l r : Tree} (args : callArgs ck = [(n, l), (n', r)]) {tl tr : Tree}
    (left : referredPlace? l = some tl) (right : referredPlace? r = some tr)
    {x y fst snd result : String} {as bs : List (Act (R.setting src))} {lz rz : PlaceAt}
    {i j c d : Act (R.setting src)} {ty : (R.setting src).Ty}
    (firstActs : placeActs rd x depth tl = some (as, lz)) (secondActs : placeActs rd y depth tr = some (bs, rz))
    (ri : lz.reading x = some i) (rj : rz.reading y = some j)
    (wc : lz.writing y fst = some c) (wd : rz.writing x snd = some d)
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    {acc : List RowEvent} {k : Held → Row SourcePt}
    (row : InRow R src m prior s f acc (as ++ bs ++ [i, j, c, d, .lit result .unit ty]) st a held)
    (stands : RowAt R src m s f strand False
      (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) acc st a)
    (finish : ∀ b mid c' out es es' p q ks ks' o₁ o₂ t t',
      Located R src m prior s f strand lz rz as bs [i, j, c, d, .lit result .unit ty] st a b c' held mid out acc
        es es' p q ks ks' (k (.owned .unit)) →
      Walks (Q := SourcePt) strand.reach b.store
        (withAtom (R.params src) (R.source src) f.readAct rd.names fuel r) (.gives c'.store es' (.ref q ks')) →
      c'.store.get? p = some o₁ → c'.store.get? q = some o₂ → c'.store.placeExists p = true → c'.store.placeExists q = true →
      c'.store.put p (some o₂) = some t → t.put q (some o₁) = some t' →
      WalkTaken ((st.applyAll as).applyAll bs) [i, j, c, d, Act.lit result .unit ty] c' out
        (fun more a' => ValidOn m s f.readAct (acc ++ es ++ es') more ((st.applyAll as).applyAll bs) c'
          (((st.applyAll as).applyAll bs).applyAll [i, j, c, d, Act.lit result .unit ty]) a')
        (fun _ v value => StandsFor rd (((st.applyAll as).applyAll bs).applyAll [i, j, c, d, Act.lit result .unit ty])
          e result v value) []
        (.gives t' ([.access { kind := .read, place := p } none, .access { kind := .read, place := q } none] ++
          changeRecords p (some o₂) ++ changeRecords q (some o₁)) (.owned .unit))) :
    ∃ fin, Walks (Q := SourcePt) strand.reach a.store
        (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) fin ∧
      WalkTaken st (as ++ bs ++ [i, j, c, d, Act.lit result .unit ty]) a held
        (fun events a1 => ValidOn m s f.readAct acc events st a
          (st.applyAll (as ++ bs ++ [i, j, c, d, Act.lit result .unit ty])) a1)
        (fun _ v value => StandsFor rd (st.applyAll (as ++ bs ++ [i, j, c, d, Act.lit result .unit ty])) e result v value)
        [] fin := by
  let K := cutting (rowWalking (h.runsAt free reach) (h.tries free) ready found plain writes False)
  let five := [i, j, c, d, Act.lit (σ := R.setting src) result .unit ty]
  obtain ⟨_, _, mv, _, _, _, _, back, typed, _⟩ :=
    exchange_source h.accepts h.reads h.laws given.fn_ row.1 listed mem kids swap args
  have origins := Arguments.call_origins origin kids
  rw [args] at typed origins
  have typedL := typed l List.mem_cons_self
  have typedR := typed r (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [← back] at typedL typedR
  have four : OnEdge R src m prior s f (as ++ bs ++ [i, j, c, d]) st a held :=
    OnEdge.next (later := [.lit result .unit ty]) (by simpa using row.1)
  obtain ⟨singleL, singleR, _, _⟩ := exchange_writes_on_edge h.accepts h.reads h.laws given.fn_ four listed mem kids swap
    args left right firstActs secondActs ri rj wc wd
  obtain ⟨wf, formed⟩ := row.1.formed h.accepts h.reads h.laws
  have wf' := wellFormed_iff.1 wf
  -- the walk, one operand after the other
  let after : (Held → Row SourcePt) → Held → Held → Row SourcePt := fun k u v =>
    match u, v with
    | .ref p _, .ref q _ => Row.exchange p q (k (.owned .unit))
    | _, _ => .outside "the exchange takes two references"
  let V : Held → (Held → Row SourcePt) → Row SourcePt := fun u k =>
    withAtom (R.params src) (R.source src) f.readAct rd.names fuel r fun v => after k u v
  have form : (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e :
      (Held → Row SourcePt) → Row SourcePt) = fun k =>
      withAtom (R.params src) (R.source src) f.readAct rd.names fuel l fun u => V u k :=
    funext fun k => withExpr_exchange kids swap args k
  rw [form] at stands ⊢
  have edge : EdgeOf R src m prior s f (as ++ (bs ++ five)) st a held := by
    rw [← List.append_assoc]
    exact ⟨row.1, row.2.2⟩
  have placed : NamesPlaced rd.names f.readAct st a held := given.namesPlaced row
  have start_ : K.Stands (withAtom (R.params src) (R.source src) f.readAct rd.names fuel l fun u => V u k) acc st a :=
    ⟨_, stands, .same _⟩
  have rootlessL : Formed.Rootless as := Formed.place_rootless firstActs
  have rootlessR : Formed.Rootless bs := Formed.place_rootless secondActs
  have stopped := fun (why : String) stop =>
    exchange_places_stopped (st := st) (xs := as) (ys := bs) (post := [c, d, .lit result .unit ty]) (a := a)
      (held := held) (l := lz) (why := why) h.laws secondActs ri rj wf' formed stop
      (fun events a1 => ValidOn m s f.readAct acc events st a (st.applyAll (as ++ bs ++ five)) a1)
      (fun _ v value => StandsFor rd (st.applyAll (as ++ bs ++ five)) e result v value)
  have first := referred_evaluated places forms entries selections given typedL.1 typedL.2 (origins l List.mem_cons_self) left singleL firstActs
    (later := bs ++ five) (k := fun u => V u k) edge placed start_
  cases first with
  | stops why walk undefined =>
    exact ⟨.stops why, K.bind_stops (V := V) walk, stopped why (.inl undefined)⟩
  | gives es u u' b mid walk taken left_ value alike next =>
  have edge' : EdgeOf R src m prior s f (bs ++ five) (st.applyAll as) b mid := edge.after rootlessL taken
  have next' := referred_evaluated places forms entries selections given typedR.1 typedR.2 (origins r (List.mem_cons_of_mem _ List.mem_cons_self)) right singleR secondActs
    (later := five) (k := fun v => after k u' v) edge' (placed.after taken rootlessL) next
  cases next' with
  | stops why walk' undefined =>
    exact ⟨.stops why, K.bind (V := V) (e := .stops why) walk (K.bind_stops (V := fun v k => after k u v) walk'),
      stopped why (.inr ⟨b, mid, taken, undefined⟩)⟩
  | gives es' v v' c' out walk' taken' left' value' alike' last =>
  have both : ∀ {e : WalkEnd Held}, K.Ends c'.store (fun k => after k u v) e →
      Walks (Q := SourcePt) strand.reach a.store
        (fun k => withAtom (R.params src) (R.source src) f.readAct rd.names fuel l fun u => V u k)
        ((e.after es').after es) := by
    intro e ends
    have whole := K.bind (V := V) walk (K.bind (V := fun v k => after k u v) walk' ends)
    exact whole
  have no : ∀ {why : String}, stuckOwner why ≠ some .operations → ∀ {leaves says},
      WalkTaken (α := Held) st (as ++ bs ++ five) a held leaves says [] (.stops why) :=
    fun owner _ _ operation => absurd operation owner
  by_cases refs : (∃ p ks, u = .ref p ks) ∧ ∃ q ks, v = .ref q ks
  · obtain ⟨⟨p, ks, rfl⟩, q, ks', rfl⟩ := refs
    obtain rfl := alike.leaf rfl
    obtain rfl := alike'.leaf rfl
    obtain ⟨row₀, stands₀, cut⟩ := last
    obtain rfl := cut.at_exchange
    have at_ : Located R src m prior s f strand lz rz as bs five st a b c' held mid out acc es es' p q ks ks'
        (k (.owned .unit)) :=
      ⟨taken, taken', value, value', K.left_after left_ left', edge', edge'.after rootlessR taken', stands₀⟩
    have lift : ∀ {e : WalkEnd Held}, Walks (Q := SourcePt) strand.reach c'.store
        (fun k : Held → Row SourcePt => Row.exchange p q (k (.owned .unit))) e →
        K.Ends c'.store (fun k => after k (.ref p ks) (.ref q ks')) e := fun walk => walk
    rcases exchange_walk (Q := SourcePt) strand.reach plain c'.store p q with
      ⟨o₁, o₂, t, t', po, qo, here, there, one, two, ends⟩ | ⟨why, owner, ends⟩
    · refine ⟨_, both (e := .gives t' _ (Held.owned .unit)) (lift ends), ?_⟩
      have rest := finish b mid c' out es es' p q ks ks' o₁ o₂ t t' at_ walk' po qo here there one two
      have valid := at_.valid
      have whole : st.applyAll (as ++ bs ++ [i, j, c, d, Act.lit result .unit ty]) =
          ((st.applyAll as).applyAll bs).applyAll [i, j, c, d, Act.lit result .unit ty] := by
        rw [State.applyAll_append, State.applyAll_append]
      rw [whole, List.append_assoc]
      refine WalkTaken.after (e := WalkEnd.after es' (.gives t' _ (Held.owned .unit))) es taken ?_
      refine WalkTaken.after (e := .gives t' _ (Held.owned .unit)) es' taken' ?_
      obtain ⟨a', out', acts, store, leaves, says⟩ := rest
      refine ⟨a', out', acts, store, ?_, says⟩
      have all := validOn_after valid (by rw [← List.append_assoc]; exact leaves)
      rw [List.append_assoc] at all
      exact all
    · exact ⟨.stops why, both (e := .stops why) (lift ends), no (by rw [owner]; decide)⟩
  · have ends : K.Ends c'.store (fun k => after k u v) (.stops "the exchange takes two references") := by
      have form : (fun k => after k u v) = fun _ => Row.outside "the exchange takes two references" := by
        funext k
        cases u with
        | ref p ks =>
          cases v with
          | ref q ks' => exact absurd ⟨⟨p, ks, rfl⟩, q, ks', rfl⟩ refs
          | _ => rfl
        | _ => rfl
      rw [form]
      exact K.outside _ _
    exact ⟨.stops _, both (e := .stops _) ends, no (by decide +kernel)⟩

end Kernel.DescribeProof
