import Whitefoot.DescribeProof.Expressions.HolderReads
import Whitefoot.DescribeProof.Forms.Walks

/-!
# A row and its acts go through a read together (part L8, #2033)

The acts of an expression name what the row reads at the arrival, and the row
reads it in a store of its own, from which it may have consumed what the acts
have not. `RowAt` says what ties the two before a part of the row: the
arrival has the row's complete values and its valid references. A read
changes neither store and ends no reference (`valid_emit_reads`), so the row
stands beside the arrival after it too (`RowAt.read`). The value it goes on
with is the one the arrival's walk finds, or one no later step of the walk
looks into (`Alike`).
-/

namespace Kernel
namespace DescribeProof

open Others OtherSteps

/-! ## Validity after reads -/

/-- An event that changes no store, binds nothing and completes no atomic
statement leaves each reference as valid as it was. -/
theorem valid_after_quiet {t : History} {r : Root} {e : Event} (none_ : invEvOf (fun _ => none) e = none)
    (quiet : Unbinding e) (stays : ∀ o, e.kind ≠ .atomicEnd o) : refValid (t.push e) r = refValid t r := by
  have same : lastBind (t.push e) r = lastBind t r := last_unbinding quiet
  rw [Bool.eq_iff_iff]
  constructor
  · exact valid_before same
  · intro valid
    obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
    refine Creation.valid_push last valid e same (fun ev h => ?_) (Creation.completes_none stays)
    rw [none_] at h
    cases h

/-- The record is that of a read. -/
def _root_.Kernel.RowEvent.IsRead : RowEvent → Prop
  | .access a _ => a.kind = .read
  | .refBind _ _ _ => False

theorem valid_after_reads (s o : StrandId) (r : Root) : ∀ (evs : List RowEvent) (t : History),
    (∀ e ∈ evs, e.IsRead) → refValid (Creation.appendEvents t s o (evs.map RowEvent.toEvKind)) r = refValid t r
  | [], t, _ => by rw [List.map_nil, Creation.append_nil]
  | .access a v :: rest, t, reads => by
    have kind : a.kind = .read := reads _ List.mem_cons_self
    rw [List.map_cons, Creation.append_cons,
      valid_after_reads s o r rest _ fun e h => reads e (List.mem_cons_of_mem _ h)]
    exact valid_after_quiet (by simp [RowEvent.toEvKind, invEvOf, kind]) (fun _ _ _ h => nomatch h)
      fun _ h => nomatch h
  | .refBind _ _ _ :: _, _, reads => (reads _ List.mem_cons_self).elim

section Emitted

variable {P : Type} {m : Machine P} {s : StrandId} {acc evs : List RowEvent}

/-- A row's reads leave each reference as valid as its records before them. -/
theorem valid_emit_reads (reads : ∀ e ∈ evs, e.IsRead) (r : Root) :
    refValid (m.emit s ((acc ++ evs).map RowEvent.toEvKind)).trace r =
      refValid (m.emit s (acc.map RowEvent.toEvKind)).trace r := by
  unfold Machine.emit
  split
  · rw [List.map_append]
    show refValid (Creation.appendEvents m.trace s (m.originOf s) (_ ++ _)) r =
      refValid (Creation.appendEvents m.trace s (m.originOf s) _) r
    rw [Creation.append_more, valid_after_reads s _ r evs _ reads]
  · rfl

variable {σ : StateSetting} {act : ActId} {st : State σ} {a : ArrivalAt σ}

theorem validWith_reads (reads : ∀ e ∈ evs, e.IsRead) :
    ValidWith m s act (acc ++ evs) st a ↔ ValidWith m s act acc st a := by
  unfold ValidWith keepsValid
  simp only [valid_emit_reads reads]

theorem validAs_reads (reads : ∀ e ∈ evs, e.IsRead) :
    ValidAs m s act (acc ++ evs) st a ↔ ValidAs m s act acc st a := by
  unfold ValidAs
  simp only [valid_emit_reads reads]

theorem entriesValidAs_reads (reads : ∀ e ∈ evs, e.IsRead) :
    EntriesValidAs m s act (acc ++ evs) st a ↔ EntriesValidAs m s act acc st a := by
  unfold EntriesValidAs
  simp only [valid_emit_reads reads]

/-- What a part of the row that only reads leaves of validity, where its acts
change neither the state's roots nor the history. -/
theorem validOn_reads (reads : ∀ e ∈ evs, e.IsRead) (valid : ValidWith m s act acc st a) {st1 : State σ}
    {a1 : ArrivalAt σ} (roots : st1.roots = st.roots) (history : a1.history = a.history) :
    ValidOn m s act acc evs st a st1 a1 := by
  refine ⟨(validWith_reads reads).mpr ?_, fun as => (validAs_reads reads).mpr ?_,
    fun as => (entriesValidAs_reads reads).mpr ?_⟩
  · unfold ValidWith keepsValid at valid ⊢
    rw [roots, history]
    exact valid
  · unfold ValidAs at as ⊢
    rw [roots, history]
    exact as
  · unfold EntriesValidAs at as ⊢
    rw [roots, history]
    exact as

end Emitted

/-! ## The walk of a read at the arrival -/

/-- The walk that reads a place gives the value there, or the place holds none
or does not admit the read, a fault of chapter 7's. -/
theorem walks_read {P : Type} (r : StrandReach) (t : Store) (p : Place) :
    (∃ held, t.get? (p.redirectBy r.redirect) = some held ∧ Walks (Q := P) r t (fun k => .read p k)
        (.gives t [.access { kind := .read, place := p.redirectBy r.redirect } none] held)) ∨
      ∃ why, stuckOwner why = some .ownership ∧ Walks (Q := P) r t (fun k => .read p k) (.stops why) := by
  cases defined : ({ kind := .read, place := p.redirectBy r.redirect } : Access).defined t r.holding with
  | true =>
    cases there : t.get? (p.redirectBy r.redirect) with
    | some held => exact .inl ⟨held, rfl, fun k acc => by simp [execRow, defined, there]⟩
    | none =>
      exact .inr ⟨"a read of a place that does not exist, holds no value or does not admit it", by decide +kernel,
        fun k acc => by simp [execRow, defined, there]⟩
  | false =>
    exact .inr ⟨"a read of a place that does not exist, holds no value or does not admit it", by decide +kernel,
      fun k acc => by simp [execRow, defined]⟩

/-- The walk that takes a place gives the value there and leaves none, or the
place holds none or does not admit it, a fault of chapter 7's. -/
theorem walks_consume {P : Type} (r : StrandReach) (t : Store) (p : Place) :
    (∃ held t', t.get? (p.redirectBy r.redirect) = some held ∧ t.put (p.redirectBy r.redirect) none = some t' ∧
        Walks (Q := P) r t (fun k => .consume p k)
          (.gives t' [.access { kind := .consume, place := p.redirectBy r.redirect } none] held)) ∨
      ∃ why, stuckOwner why = some .ownership ∧ Walks (Q := P) r t (fun k => .consume p k) (.stops why) := by
  cases defined : ({ kind := .consume, place := p.redirectBy r.redirect } : Access).defined t r.writeHolding with
  | true =>
    cases there : t.get? (p.redirectBy r.redirect) with
    | some held =>
      cases put : t.put (p.redirectBy r.redirect) none with
      | some t' => exact .inl ⟨held, t', rfl, rfl, fun k acc => by simp [execRow, defined, there, put]⟩
      | none =>
        exact .inr ⟨"a consumption of a place that does not exist, holds no value or does not admit it",
          by decide +kernel, fun k acc => by simp [execRow, defined, there, put]⟩
    | none =>
      exact .inr ⟨"a consumption of a place that does not exist, holds no value or does not admit it",
        by decide +kernel, fun k acc => by simp [execRow, defined, there]⟩
  | false =>
    exact .inr ⟨"a consumption of a place that does not exist, holds no value or does not admit it",
      by decide +kernel, fun k acc => by simp [execRow, defined]⟩

/-! ## The row beside the arrival -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {acc : List RowEvent} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {E : Prop}

/-- The strand's row came to stand before `row` with the records `acc`, and the
arrival `a` has the complete values it can read there and the references valid
after those records. `E` says whether the two stores are the same, as they are
at a call, whose row begins with its arguments. -/
structure RowAt (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
    (strand : Strand SourcePt) (E : Prop) (row : Row SourcePt) (acc : List RowEvent) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) : Prop where
  stands : ∃ u, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row u acc ∧
    KeepsComplete u a.store ∧ (E → a.store = u)
  valid : ValidWith m s f.readAct acc st a

/-- What the arrival's walk found, `x`, and what the row found at the same
place, `y`. The two are one where either says enough of the other, or the
stores are the same. A value the row left with a part missing, or a window with
an empty slot, may be another: what is done with it before the walk's end looks
at no part of it. -/
structure Alike (E : Prop) (x y : Held) : Prop where
  leaf : x.isLeaf = true → x = y
  whole : y.complete = true → x = y
  same : E → x = y

theorem Alike.refl (x : Held) : Alike E x x := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- What the two stores hold at a place is alike. -/
theorem alike_at {u t : Store} (keeps : KeepsComplete u t) (same : E → t = u) {q : Place} {x y : Held}
    (row : u.get? q = some y) (there : t.get? q = some x) : Alike E x y where
  leaf := fun leaf => (keeps.leaves q y x row there leaf).symm
  whole := fun whole => Option.some.inj (there.symm.trans (keeps.kept q y row whole))
  same := fun e => by rw [same e, row] at there; exact (Option.some.inj there).symm

/-- After a read the row goes on with a value like the one the arrival has. -/
theorem RowAt.read (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) (ready : Ready m s f)
    (found : m.strand? s = some strand) {p : Place} {k : Held → Row SourcePt}
    (at_ : RowAt R src m s f strand E (.read p k) acc st a) :
    ∃ y, (∀ x, a.store.get? (p.redirectBy strand.reach.redirect) = some x → Alike E x y) ∧
      RowAt R src m s f strand E (k y)
        (acc ++ [.access { kind := .read, place := p.redirectBy strand.reach.redirect } none]) st a := by
  obtain ⟨u, path, keeps, same⟩ := at_.stands
  obtain ⟨y, there, next⟩ := row_reads h free reach ready found path
  refine ⟨y, fun x here => alike_at keeps same there here, ⟨u, next, keeps, same⟩, ?_⟩
  refine (validWith_reads fun e mem => ?_).mpr at_.valid
  rw [List.mem_singleton] at mem
  subst mem
  rfl

/-! ## The edge the acts are on -/

/-- After the first acts of an edge the others follow on it. -/
theorem onEdge_after {prior : List (Machine SourcePt)} {xs ys : List (Act (R.setting src))}
    {held out : SValuation → Prop} {b : ArrivalAt (R.setting src)}
    (edge : OnEdge R src m prior s f (xs ++ ys) st a held)
    (taken : ActsTaken (R.setting src) st xs a b held out) : OnEdge R src m prior s f ys (st.applyAll xs) b out := by
  obtain ⟨st0, before, after, inputs, mem, state, rfl, stands, first⟩ := edge
  exact ⟨st0, before ++ xs, after, inputs, by simpa using mem, state, (State.applyAll_append _ _ _).symm, stands,
    first.append taken⟩

/-- The first acts of an edge are on it. -/
theorem onEdge_first {prior : List (Machine SourcePt)} {xs ys : List (Act (R.setting src))} {held : SValuation → Prop}
    (edge : OnEdge R src m prior s f (xs ++ ys) st a held) : OnEdge R src m prior s f xs st a held := by
  obtain ⟨st0, before, after, inputs, mem, state, same, stands, first⟩ := edge
  exact ⟨st0, before, ys ++ after, inputs, by simpa using mem, state, same, stands, first⟩

/-- A row and an act that take the same part leave the arrival each reference
the row has at a root. -/
theorem _root_.Kernel.KeepsComplete.references {u t : Store} (keeps : KeepsComplete u t) {σ : StateSetting}
    (st : State σ) (act : ActId) : KeepsReferences st act u t := by
  intro r _ held there is
  have whole : held.complete = true := by
    cases held with
    | owned v => cases is
    | _ => rfl
  have kept := keeps.kept ⟨.binding act r.1, []⟩ held (by rw [Store.get?_root]; exact there) whole
  rwa [Store.get?_root] at kept

end DescribeProof
end Kernel
