module

public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.DescribeProof.Expressions.ActsRead
public import Whitefoot.DescribeProof.Expressions.ExchangeEdit
public import Whitefoot.DescribeProof.Expressions.Walking
public import Whitefoot.DescribeProof.Forms.MovedRead
public import Whitefoot.DescribeProof.Forms.Evaluating
public import Whitefoot.DescribeProof.Expressions.LaterReads
public import Whitefoot.DescribeProof.RootTypes.Values

/-!
# Saving an exchange operand before either write [OP-11]
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof StateProof.Extend StateProof.ValueActs RootTypes

private theorem exchange_read_type {σ : StateSetting} (laws : StateLaws σ)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation}
    {q : PlaceAt} {name : String} {act : Act σ} {p : Place} {u : Owned}
    (read : q.reading name = some act) (formed : act.formedIn st = true)
    (got : a.store.get? p = some (.owned u)) (covers : CoversUnder σ st a v)
    (is_ : q.Is st a v p) (reads : FormsProof.ReadsAt st a v q p u) :
    TypeHolds (st.perform act) name (.owned u) := by
  cases root : q.root with
  | some r =>
    simp only [PlaceAt.reading, root, Option.some.injEq] at read
    subst act
    obtain ⟨t, ty, base, path, value⟩ := value_read laws (wellFormed_iff.1 well) formed
    refine ⟨ty, value, typedHeld_of_typed laws ?_⟩
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have capture := formed.1.2
    unfold State.capturePath at capture
    obtain ⟨el, type⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.mp capture).1
    obtain ⟨ver, t', at_, typed, leads⟩ := versionType_spec type
    cases base.symm.trans (rootTyOf_some at_ typed)
    cases path.symm.trans leads
    cases formal : st.formal? r with
    | some d => exact (reads.root r root d formal).fits _ type
    | none =>
      exact (FormsProof.version_holds laws covers formal at_ typed
        (by rw [pathTy_canonical]; exact path) (is_.1 r root).1 got).2.1
  | none =>
    cases through : q.through with
    | none => simp [PlaceAt.reading, root, through] at read
    | some ref =>
      simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at read
      subst act
      obtain ⟨ty, path, value⟩ := value_readThrough laws (wellFormed_iff.1 well) formed
      obtain ⟨_, _, rty, _, refers, _, _, fits⟩ := reads.through root ref through
      unfold valueTy at path
      rw [refers, Option.bind_some] at path
      exact ⟨ty, value, typedHeld_of_typed laws (fits ty (by rw [pathTy_canonical]; exact path))⟩

private theorem read_steady {σ : StateSetting} {q : PlaceAt} {name : String} {act : Act σ}
    (read : q.reading name = some act) : FormsProof.steady act = true := by
  unfold PlaceAt.reading at read
  split at read
  · cases read; rfl
  · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 read
    subst act
    rfl

/-- Save the old content under the read's own name. Both addresses
remain available for the next act, including when they coincide. -/
theorem exchange_read {R : Reader} {src : SourceProgram}
    {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {acc : List RowEvent}
    {prior : List (Machine SourcePt)} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} {act : Act (R.setting src)} {rest : List (Act (R.setting src))}
    {q : PlaceAt} {name : String} {p : Place} {u : Owned}
    (laws : StateLaws (R.setting src)) (well : st.WellFormed = true) (one : act.formedIn st = true)
    (row : InRow R src m prior s f acc (act :: rest) st a held)
    (read : q.reading name = some act) (got : a.store.get? p = some (.owned u))
    (runs : FormsProof.RunsListed (R.setting src) st)
    (each : ∀ v, held v → CoversUnder (R.setting src) st a v →
      q.Is st a v p ∧ FormsProof.ReadsAt st a v q p u) :
    let events := [RowEvent.access { kind := .read, place := p } none]
    ∃ out, ActsTaken (R.setting src) st [act] a a held out ∧
      Saved (st.perform act) a out name (.owned u) ∧
      ValidOn m s f.readAct acc events st a (st.perform act) a ∧
      InRow R src m prior s f (acc ++ events) rest (st.perform act) a out ∧
      ∀ z, out z → CoversUnder (R.setting src) (st.perform act) a z →
        ∃ v, held v ∧ CoversUnder (R.setting src) st a v ∧ FormsProof.Later st (st.perform act) v z := by
  have steady := read_steady read
  obtain ⟨out, taken, content⟩ := FormsProof.place_read laws well runs (prior := held) read one got
    fun v hv c => ⟨(each v hv c).1.names, (each v hv c).2⟩
  have later := FormsProof.later_of_acts laws taken well (Bool.and_eq_true_iff.mpr ⟨one, rfl⟩)
    (by simp [steady])
  have roots := (perform_quiet laws (wellFormed_iff.1 well) act one (Bool.and_eq_true_iff.mp steady).1).1.roots
  have valid : ValidOn m s f.readAct acc [.access { kind := .read, place := p } none] st a (st.perform act) a :=
    validOn_reads (by intro e mem; cases List.mem_singleton.mp mem; rfl) row.2.1 roots rfl
  have edge : OnEdge R src m prior s f ([act] ++ rest) st a held := row.1
  refine ⟨out, taken, ?_, valid, ⟨onEdge_after edge taken, valid.1, ?_⟩, later⟩
  · intro z hz c
    obtain ⟨v, hv, cv, _⟩ := later z hz c
    obtain ⟨ty, type, fits⟩ := exchange_read_type laws well read one got cv (each v hv cv).1 (each v hv cv).2
    refine ⟨content z hz, ?_⟩
    intro x t value node
    cases (content z hz).symm.trans value
    cases type.symm.trans node
    exact fits
  · intro z hz c
    obtain ⟨v, hv, cv, _⟩ := later z hz c
    exact row.2.2 v hv cv

private theorem listed_after_read {σ : StateSetting} (laws : StateLaws σ)
    {st : State σ} (well : st.WellFormed = true) {q : PlaceAt} {name : String} {act : Act σ}
    (read : q.reading name = some act) (formed : act.formedIn st = true)
    (runs : FormsProof.RunsListed σ st) : FormsProof.RunsListed σ (st.perform act) := by
  obtain ⟨quiet, wf⟩ := perform_quiet laws (wellFormed_iff.1 well) act formed
    (Bool.and_eq_true_iff.mp (read_steady read)).1
  intro root ref ver ty projection at_ type
  rw [quiet.projectionOf] at projection
  rw [quiet.rootVer] at at_
  have known := has_of_isVer (root_isVer (wellFormed_iff.1 well) at_)
  rw [Growing.tyOf_cases well (wellFormed_iff.2 wf) quiet.adds.nodes (.inl known)] at type
  exact runs root ref ver ty projection at_ type

open _root_.Kernel.DescribeProof.Formed (reading_rootless rootless_one)

/-- Read both old values from one store. Only the read of the right
operand needs to be justified after the first event. -/
theorem exchange_saved {R : Reader} {src : SourceProgram}
    {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {acc : List RowEvent}
    {prior : List (Machine SourcePt)} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} {i j : Act (R.setting src)} {rest : List (Act (R.setting src))}
    {l r : PlaceAt} {left right : String} {p q : Place} {x y : Owned}
    (laws : StateLaws (R.setting src)) (well : st.WellFormed = true) (formed : st.actsFormed [i,j] = true)
    (row : InRow R src m prior s f acc (i :: j :: rest) st a held)
    (ri : l.reading left = some i) (rj : r.reading right = some j)
    (px : a.store.get? p = some (.owned x)) (qy : a.store.get? q = some (.owned y))
    (runs : FormsProof.RunsListed (R.setting src) st)
    (first : ∀ v, held v → CoversUnder (R.setting src) st a v →
      l.Is st a v p ∧ r.Is st a v q ∧ FormsProof.ReadsAt st a v l p x)
    (second : ∀ out, InRow R src m prior s f (acc ++ [.access { kind := .read, place := p } none])
        (j :: rest) (st.perform i) a out →
      ∀ z, out z → CoversUnder (R.setting src) (st.perform i) a z →
        r.Is (st.perform i) a z q → FormsProof.ReadsAt (st.perform i) a z r q y) :
    let events := [RowEvent.access { kind := .read, place := p } none, .access { kind := .read, place := q } none]
    let T := (st.perform i).perform j
    ∃ mid out, ActsTaken (R.setting src) st [i] a a held mid ∧
      ActsTaken (R.setting src) (st.perform i) [j] a a mid out ∧
      Saved T a out left (.owned x) ∧ Saved T a out right (.owned y) ∧
      ValidOn m s f.readAct acc events st a T a ∧ InRow R src m prior s f (acc ++ events) rest T a out ∧
      ∀ z, out z → CoversUnder (R.setting src) T a z → l.Is T a z p ∧ r.Is T a z q := by
  obtain ⟨fi, fj⟩ : i.formedIn st = true ∧ (st.perform i).actsFormed [j] = true := Bool.and_eq_true_iff.mp formed
  have wf : (st.perform i).WellFormed = true :=
    FormsProof.acts_wellFormed laws (acts := [i]) well (Bool.and_eq_true_iff.mpr ⟨fi, rfl⟩)
  have runs' := listed_after_read laws well ri fi runs
  obtain ⟨mid, one, sx, valid, next, later⟩ := exchange_read laws well fi row ri px runs fun v hv c =>
    ⟨(first v hv c).1, (first v hv c).2.2⟩
  have both : ∀ z, mid z → CoversUnder (R.setting src) (st.perform i) a z →
      l.Is (st.perform i) a z p ∧ r.Is (st.perform i) a z q := by
    intro z hz c
    obtain ⟨v, hv, cv, step⟩ := later z hz c
    obtain ⟨lp, rq, _⟩ := first v hv cv
    exact ⟨FormsProof.is_later step lp, FormsProof.is_later step rq⟩
  obtain ⟨out, two, sy, valid', done, later'⟩ :=
    exchange_read laws wf (Bool.and_eq_true_iff.mp fj).1 next rj qy runs' fun z hz c =>
      let rq := (both z hz c).2
      ⟨rq, second mid next z hz c rq⟩
  rw [List.append_assoc] at done
  have saved : Saved ((st.perform i).perform j) a out left (.owned x) :=
    FormsProof.valued_kept laws two wf fj (rootless_one (reading_rootless _ _ _ rj))
      (x := left) (h := .owned x) sx
  have reads := validOn_after valid valid'
  refine ⟨mid, out, one, two, saved, sy, reads, done, ?_⟩
  intro z hz c
  obtain ⟨v, hv, cv, step⟩ := later' z hz c
  obtain ⟨lp, rq⟩ := both v hv cv
  exact ⟨FormsProof.is_later step lp, FormsProof.is_later step rq⟩

end Kernel.DescribeProof
