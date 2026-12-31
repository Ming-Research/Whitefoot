module

public import Whitefoot.DescribeProof.Expressions.Exchange
public import Whitefoot.DescribeProof.Complete

/-!
# The records of both writes of an exchange [OP-11]

The row and arrival can disagree on incomplete aggregates. Each writes
its own saved values. They agree on the records of both writes and on
every reference the arrival holds after either write.
-/

@[expose] public section


namespace Kernel.DescribeProof

def SameReferences (row arrival : Store) : Prop :=
  ∀ r x, arrival.root? r = some x → x.targets.isNone = false → row.root? r = some x

private theorem alike_records {x y : Held} (alike : Alike False x y) (p : Place) :
    changeRecords p (some y) = changeRecords p (some x) := by
  by_cases same : x = y
  · rw [same]
  cases x with
  | ref | range => exact (same (alike.leaf rfl)).elim
  | owned v =>
    cases y with
    | ref | range => exact (same (alike.whole rfl)).elim
    | owned w => cases p with | mk root path => cases path <;> rfl

theorem SameReferences.put {s t s' t' : Store} {x y : Held} {p : Place}
    (kept : SameReferences s t) (alike : Alike False x y)
    (row : s.put p (some y) = some s') (arrival : t.put p (some x) = some t') :
    SameReferences s' t' := by
  intro r h there ref
  by_cases whole : p = ⟨r, []⟩
  · subst p
    rw [Store.put_root] at row arrival
    cases row
    cases arrival
    rw [Store.root?_setRoot_self] at there ⊢
    have leaf : x.isLeaf = true := by
      rw [Option.some.inj there]
      cases h <;> first | rfl | cases ref
    exact (congrArg some (alike.leaf leaf).symm).trans there
  · have before := (reference_before arrival there ref).resolve_right fun h => whole h.1
    exact (reference_apart row (kept r h before ref) ref).resolve_right whole

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {acc : List RowEvent} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}

private theorem crossed_record {r : StrandReach} {initial next : Row SourcePt} {u t v last : Store}
    {p : Place} {x y : Held} (plain : r.redirect = [])
    (path : RowPrefix r initial u (.write p y next) t acc)
    (goes : (Row.write p y next).StartsDefined r t)
    (kept : SameReferences t v) (alike : Alike False x y) (put : v.put p (some x) = some last) :
    ∃ final, RowMakes r initial u acc p (some x) final ∧ SameReferences final last ∧
      RowPrefix r initial u next final (acc ++ changeRecords p (some x)) := by
  obtain ⟨added, row, final, step⟩ : ∃ added row final, RowAdvance r (.write p y next) t
      { kind := .write, place := p.redirectBy r.redirect } added row final := goes
  have cut := RowPrefix.step path step
  have same : p.redirectBy r.redirect = p := by rw [plain]; rfl
  cases step with
  | write _ defined update =>
    rw [same] at update cut defined
    refine ⟨final, ?_, kept.put alike update put, ?_⟩
    · refine .inl ⟨_, _, { kind := .write, place := p }, next, path, ?_⟩
      rw [← alike_records alike p]
      exact .write (by rw [same]) defined update
    · rw [← alike_records alike p]
      exact cut

/-- Match the two writes to their exact positions in the row. The second
uses the first read even if the first write changed that same location. -/
theorem exchange_records (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {p q : Place} {next : Row SourcePt} (row : RowAt R src m s f strand False (Row.exchange p q next) acc st a)
    {x y : Held} {mid last : Store} (left : a.store.get? p = some x) (right : a.store.get? q = some y)
    (first : a.store.put p (some y) = some mid) (second : mid.put q (some x) = some last) :
    let before := acc ++ [.access { kind := .read, place := p } none, .access { kind := .read, place := q } none]
    let initial := Code.rowAt (R.code src) f.point f.act
    ∃ u v, RowMakes strand.reach initial m.store before p (some y) u ∧
      (∀ S : State (R.setting src), KeepsReferences S f.readAct u mid) ∧
      RowMakes strand.reach initial m.store (before ++ changeRecords p (some y)) q (some x) v ∧
      (∀ S : State (R.setting src), KeepsReferences S f.readAct v last) ∧
      RowPrefix strand.reach initial m.store next v
        (before ++ changeRecords p (some y) ++ changeRecords q (some x)) := by
  unfold Row.exchange at row
  obtain ⟨x', alike, row⟩ := RowAt.read (h.runsAt free reach) (h.tries free) ready found row
  obtain ⟨y', alike', row⟩ := RowAt.read (h.runsAt free reach) (h.tries free) ready found row
  obtain ⟨t, path, kept, _⟩ := row.stands
  have rp : p.redirectBy strand.reach.redirect = p := by rw [plain]; rfl
  have rq : q.redirectBy strand.reach.redirect = q := by rw [plain]; rfl
  rw [rp] at alike
  rw [rq] at alike'
  rw [rp, rq, List.append_assoc] at path
  obtain ⟨u, one, refs, cut⟩ := crossed_record plain path (row_goes (h.runsAt free reach) (h.tries free) ready found path)
    kept.references (alike' y right) first
  obtain ⟨v, two, refs', done⟩ := crossed_record plain cut (row_goes (h.runsAt free reach) (h.tries free) ready found cut)
    refs (alike x left) second
  exact ⟨u, v, one, fun _ _ _ => refs _, two, fun _ _ _ => refs' _, done⟩

/-- Consume one of the two records. Transport the placement of roots
through the write using its postcondition, without assuming equal stores. -/
theorem exchange_write {prior : List (Machine SourcePt)} (writes : WritesTake R src env start m prior)
    (ready : Ready m s f) (found : m.strand? s = some strand)
    {act : Act (R.setting src)} {rest : List (Act (R.setting src))} {held : SValuation → Prop}
    (edge : InRow R src m prior s f acc (act :: rest) st a held) (typed : act.WritesTyped st)
    {p : Place} {x : Held} {t u : Store}
    (written : ∀ v, held v → CoversUnder (R.setting src) st a v →
      WrittenAt st v a p (some x) act ∧ WriteStands st v a act)
    (made : RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p (some x) u)
    (kept : KeepsReferences (st.perform act) f.readAct u t) (put : a.store.put p (some x) = some t) :
    ∃ b out, ActsTaken (R.setting src) st [act] a b held out ∧ b.store = t ∧ b.place = a.place ∧
      ValidOn m s f.readAct acc (changeRecords p (some x)) st a (st.perform act) b ∧
      InRow R src m prior s f (acc ++ changeRecords p (some x)) rest (st.perform act) b out := by
  have on : OnEdge R src m prior s f ([act] ++ rest) st a held := edge.1
  obtain ⟨b, out, taken, store, places, valid⟩ := writes.takes s f strand ready found act st a held acc
    ⟨onEdge_first on, edge.2⟩ typed p (some x) t written (fun _ => ⟨u, made⟩) put
  have after := valid u made kept
  refine ⟨b, out, taken, store, places, after, onEdge_after on taken, after.1, ?_⟩
  intro v hv covers r
  obtain ⟨⟨w, hw, before⟩, _⟩ := FormsProof.acts_back taken ⟨v, hv, covers⟩
  rw [places]
  exact edge.2.2 w hw before r

end Kernel.DescribeProof
