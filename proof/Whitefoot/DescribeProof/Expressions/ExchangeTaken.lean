module

public import Whitefoot.DescribeProof.Expressions.ExchangeReads
public import Whitefoot.DescribeProof.Expressions.ExchangeStore
public import Whitefoot.DescribeProof.Expressions.ExchangeTypes

/-!
# Taking an exchange after the two operands have been located [OP-11]
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof

/-- The row reads both old values before the first change. The arrival
does the same, and each write consumes its own row record. -/
theorem exchange_completed {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {prior : List (Machine SourcePt)} {acc : List RowEvent}
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    {i j c d : Act (R.setting src)} {ty : (R.setting src).Ty} {rd : ActReads (R.setting src)} {e : Tree}
    {l r : PlaceAt} {left right fst snd result : String} {p q : Place} {x y : Owned}
    {mid last : Store} {next : Row SourcePt}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    (writes : WritesTake R src env start m prior) (led : OrdinaryExchangePaths R src m prior s f)
    (row : InRow R src m prior s f acc [i, j, c, d, .lit result .unit ty] st a held)
    (actual : RowAt R src m s f strand False (Row.exchange p q next) acc st a)
    (ri : l.reading left = some i) (rj : r.reading right = some j)
    (wc : l.writing right fst = some c) (wd : r.writing left snd = some d)
    (px : a.store.get? p = some (.owned x)) (qy : a.store.get? q = some (.owned y))
    (one : a.store.put p (some (.owned y)) = some mid) (two : mid.put q (some (.owned x)) = some last)
    (safe : p.covers q = true → p = q)
    (runs : FormsProof.RunsListed (R.setting src) st)
    (first : ∀ v, held v → CoversUnder (R.setting src) st a v →
      l.Is st a v p ∧ r.Is st a v q ∧ FormsProof.ReadsAt st a v l p x)
    (second : ∀ out, InRow R src m prior s f (acc ++ [.access { kind := .read, place := p } none])
        [j, c, d, .lit result .unit ty] (st.perform i) a out →
      ∀ z, out z → CoversUnder (R.setting src) (st.perform i) a z →
        r.Is (st.perform i) a z q → FormsProof.ReadsAt (st.perform i) a z r q y)
    (tc : c.WritesTyped ((st.perform i).perform j))
    (td : d.WritesTyped (((st.perform i).perform j).perform c))
    (unit : rd.exprTy e = some ty ∧ (R.setting src).typed .unit ty = true)
    (through : ∀ out, ActsTaken (R.setting src) st [i, j] a a held out →
      Saved ((st.perform i).perform j) a out left (.owned x) →
      Saved ((st.perform i).perform j) a out right (.owned y) →
      (∀ z, out z → CoversUnder (R.setting src) ((st.perform i).perform j) a z →
        l.Is ((st.perform i).perform j) a z p ∧ r.Is ((st.perform i).perform j) a z q) →
      ExchangeThrough R src m prior s f
        (acc ++ [.access { kind := .read, place := p } none, .access { kind := .read, place := q } none])
        ((st.perform i).perform j) a out c d result ty p q r y mid) :
    let acts := [i, j, c, d, Act.lit result .unit ty]
    let events := [RowEvent.access { kind := .read, place := p } none, .access { kind := .read, place := q } none] ++
      changeRecords p (some (.owned y)) ++ changeRecords q (some (.owned x))
    WalkTaken st acts a held (fun es b => ValidOn m s f.readAct acc es st a (st.applyAll acts) b)
      (fun _ v value => StandsFor rd (st.applyAll acts) e result v value) [] (.gives last events (.owned .unit)) := by
  obtain ⟨u, v, made, kept, made', kept', _⟩ :=
    exchange_records h free reach ready found plain actual px qy one two
  have prefixEdge := onEdge_first (xs := [i, j]) (ys := [c, d, .lit result .unit ty]) row.1
  obtain ⟨wf, formed⟩ := prefixEdge.formed h.accepts h.reads h.laws
  obtain ⟨_, out, readLeft, readRight, sx, sy, valid, edge, both⟩ :=
    exchange_saved h.laws wf formed row ri rj px qy runs first second
  have reads := readLeft.append readRight
  obtain ⟨b, final, taken, store, _, after, value⟩ :=
    exchange_store h writes led ready found wc wd edge tc td unit.2 sx sy px one two made (kept _)
      made' (kept' _) (fun z hz cover => (both z hz cover).1) (fun z hz cover => (both z hz cover).2)
      safe (through out reads sx sy both)
  refine ⟨b, final, reads.append taken, store, ?_, ?_⟩
  · have all := validOn_after valid after
    simp only [List.append_assoc] at all ⊢
    exact all
  · intro z hz _
    refine ⟨(value z hz).1, fun t known => ?_⟩
    cases Option.some.inj (unit.1.symm.trans known)
    exact typedHeld_of_typed h.laws unit.2

end Kernel.DescribeProof
