import Whitefoot.ConcurrencyProof.HeldRuns

/-! # The rows that assign over runs that differ at cells and temporaries

The row of an assignment takes a value (`Gives`) and then writes it. It copies the
value of one binding (`gives_copy`), computes one operation over a binding's value
and an operand that touches no place at which the runs differ (`gives_over`), or
computes such an operand alone (`gives_operand`). It writes the value to a binding
that displaces nothing (`Kept.toTemp`), or to a cell whose present value it keeps
until the statement's release (`Kept.toCell`).

Nothing here formalizes a sentence of the specification: it is proof machinery
for part L12.
-/

namespace Kernel
namespace Varied

open MoreHandles FrameStep Operand

variable {ι : Type}

section Rows

variable {Q : Type} {V W : Root → Bool} {r : StrandReach} {s s' : Store} {t : ι → Store} {evs : List RowEvent}
  {ctl C : Control Q} {k : Held → Row Q} {T O : Place} {act own : ActId} {x y : String} {b : Owned} {v : ι → Owned}

/-- The row `whole` goes on as `k` with the value `b` from the store `s` and with
`v i` from the store `t i`: the stores it reaches agree but at `V`, where each
holds what it held. -/
def Gives (r : StrandReach) (V : Root → Bool) (s : Store) (t : ι → Store) (whole : Row Q) (k : Held → Row Q)
    (b : Owned) (v : ι → Owned) (s' : Store) (evs : List RowEvent) (ctl : Control Q) : Prop :=
  ∀ i, ∃ (s₁ t₁ : Store) (before : List RowEvent), s₁.without V = t₁.without V ∧
    (∀ q, V q = true → s₁.root? q = s.root? q) ∧ (∀ q, V q = true → t₁.root? q = (t i).root? q) ∧
    execRow r (k (.owned b)) s₁ before = .ok s' evs ctl ∧
    execRow r whole (t i) [] = execRow r (k (.owned (v i))) t₁ before

/-- The value of one binding. -/
theorem gives_copy (alike : ∀ i, ∃ ks ls, Alike V ks ls s (t i)) (at_ : T.redirectBy r.redirect = .binding act x)
    (here : s.root? (.binding act x) = some (.owned b)) (each : ∀ i, (t i).root? (.binding act x) = some (.owned (v i)))
    (ok : execRow r (.read T k) s [] = .ok s' evs ctl) : Gives r V s t (.read T k) k b v s' evs ctl := by
  intro i
  obtain ⟨ks, ls, al⟩ := alike i
  obtain ⟨begun, h, held, rest⟩ := of_read at_ ok
  cases here.symm.trans held
  exact ⟨s, t i, _, al.same, fun _ _ => rfl, fun _ _ => rfl, rest,
    run_read at_ (by rw [al.acts]; exact begun) (each i)⟩

/-- The value of one operation over a binding's value and an operand. -/
theorem gives_over (base : ι) (alike : ∀ i, ∃ ks ls, Alike V ks ls s (t i)) {left : Bool}
    {eval : List Owned → Except String Owned} {E : Row Held} {combine : Owned → Owned → Owned} {Ty : Owned → Prop}
    (combines : Combines left eval combine Ty) (at_ : T.redirectBy r.redirect = .binding act x)
    (varied : V (.binding act x) = true) (here : s.root? (.binding act x) = some (.owned b)) (typed : Ty b)
    (each : ∀ i, Ty (v i) ∧ (t i).root? (.binding act x) = some (.owned (v i)))
    (still : ∀ s' evs ctl, execRow r E s [] = .ok s' evs ctl → ∀ a ∈ RowEvent.accesses evs, V a.place.root = false)
    (ok : execRow r (accRow left eval T E k) s [] = .ok s' evs ctl) :
    ∃ d, Ty d ∧ Gives r V s t (accRow left eval T E k) k (combine b d) (fun i => combine (v i) d) s' evs ctl := by
  obtain ⟨d, value, typed'⟩ : ∃ d, (∃ s₂ mid, execRow r E s [] = .ok s₂ mid (.goto (.owned d))) ∧ Ty d := by
    obtain ⟨ks, ls, al⟩ := alike base
    obtain ⟨d, w, _, _, _, _, _, got, _, value, _⟩ := of_accRow al at_ varied here still ok
    exact ⟨d, value, combines.operand _ _ _ typed got⟩
  refine ⟨d, typed', fun i => ?_⟩
  obtain ⟨ks, ls, al⟩ := alike i
  obtain ⟨d', w, s₁, t₁, more, al₁, _, got, rest, ⟨_, _, value'⟩, goes⟩ := of_accRow al at_ varied here still ok
  obtain ⟨_, _, value⟩ := value
  rw [value] at value'
  cases value'
  rw [combines.value _ _ typed typed'] at got
  cases got
  exact ⟨s₁, t₁, _, al₁.same, fun q hq => kept_left al al₁ hq, fun q hq => kept_right al al₁ hq, rest,
    goes _ _ (each i).2 (combines.value _ _ (each i).1 typed')⟩

/-- The value of an operand alone, one in every run. -/
theorem gives_operand (alike : ∀ i, ∃ ks ls, Alike V ks ls s (t i)) {E : Row Held}
    (owned : ∀ s' evs h, execRow r E s [] = .ok s' evs (.goto h) → ∃ d, h = .owned d)
    (still : ∀ s' evs ctl, execRow r E s [] = .ok s' evs ctl → ∀ a ∈ RowEvent.accesses evs, V a.place.root = false)
    (ok : execRow r (graft k E) s [] = .ok s' evs ctl) :
    ∃ d, Gives r V s t (graft k E) k d (fun _ => d) s' evs ctl := by
  obtain ⟨s₁, mid, h, run, rest⟩ := of_execRow_graft ok
  obtain ⟨d, rfl⟩ := owned _ _ _ run
  refine ⟨d, fun i => ?_⟩
  obtain ⟨ks, ls, al⟩ := alike i
  obtain ⟨t₁, run', al₁⟩ := al.row E run (still _ _ _ run)
  exact ⟨s₁, t₁, mid, al₁.same, fun q hq => kept_left al al₁ hq, fun q hq => kept_right al al₁ hq, rest,
    execRow_graft run'⟩

/-- A value written to a binding, which displaces nothing. The stores agree but
at `W`, which has every place at which they differed but the binding, and has that
one unless the value is the same in each. -/
theorem Gives.write {whole : Row Q} (gives : Gives r V s t whole (fun h => .write T h (.finish C)) b v s' evs ctl)
    (base : ι) (at_ : T.redirectBy r.redirect = .binding act x)
    (wider : ∀ q, V q = true → W q = true ∨ q = .binding act x)
    (apart : W (.binding act x) = true ∨ W (.binding act x) = false ∧ ∀ i, v i = b) :
    ctl = C ∧ ∃ stores : ι → Store, ∀ i, execRow r whole (t i) [] = .ok (stores i) evs ctl ∧
      s'.without W = (stores i).without W ∧ (stores i).root? (.binding act x) = some (.owned (v i)) ∧
      ∀ q, V q = true → q ≠ .binding act x → (stores i).root? q = (t i).root? q := by
  have each : ∀ i, ctl = C ∧ ∃ u : Store, execRow r whole (t i) [] = .ok u evs ctl ∧
      s'.without W = u.without W ∧ u.root? (.binding act x) = some (.owned (v i)) ∧
      ∀ q, V q = true → q ≠ .binding act x → u.root? q = (t i).root? q := by
    intro i
    obtain ⟨s₁, t₁, before, same, _, kept, ok, run⟩ := gives i
    obtain ⟨rfl, rfl, goes⟩ := written at_ ok
    refine ⟨rfl, _, run.trans (goes t₁ (v i) (congrArg Store.acts same).symm), ?_, Store.root?_setRoot_self _ _ _,
      fun q hq ne => (Store.root?_setRoot_other _ _ ne).trans (kept q hq)⟩
    rcases apart with varied | ⟨free, one⟩
    · exact setRoot_apart same wider varied _ _
    · rw [one i]
      exact setRoot_same same wider free _
  exact ⟨(each base).1, fun i => (each i).2.choose, fun i => (each i).2.choose_spec⟩

/-- A value written over the present one of a cell, which the row keeps at
another binding first. -/
theorem Gives.displace {whole : Row Q} {hold : Held → Held} (owned : ∀ w, hold (.owned w) = .owned w)
    (gives : Gives r V s t whole (displace hold T O C) b v s' evs ctl) (base : ι)
    (at_ : T.redirectBy r.redirect = .binding act x) (old : O.redirectBy r.redirect = .binding own y)
    (varied : V (.binding act x) = true) (free : V (.binding own y) = false) {u₀ : Owned} {u : ι → Owned}
    (here : s.root? (.binding act x) = some (.owned u₀)) (each : ∀ i, (t i).root? (.binding act x) = some (.owned (u i)))
    (wider : ∀ q, V q = true → W q = true) (keeps : W (.binding own y) = true) :
    ctl = C ∧ ∃ stores : ι → Store, ∀ i, execRow r whole (t i) [] = .ok (stores i) evs ctl ∧
      s'.without W = (stores i).without W ∧ (stores i).root? (.binding act x) = some (.owned (v i)) ∧
      (stores i).root? (.binding own y) = some (.owned (u i)) ∧
      ∀ q, V q = true → q ≠ .binding act x → (stores i).root? q = (t i).root? q := by
  have ne : (Root.binding own y) ≠ .binding act x := by
    intro e
    rw [e, varied] at free
    cases free
  have all : ∀ i, ctl = C ∧ ∃ z : Store, execRow r whole (t i) [] = .ok z evs ctl ∧
      s'.without W = z.without W ∧ z.root? (.binding act x) = some (.owned (v i)) ∧
      z.root? (.binding own y) = some (.owned (u i)) ∧
      ∀ q, V q = true → q ≠ .binding act x → z.root? q = (t i).root? q := by
    intro i
    obtain ⟨s₁, t₁, before, same, left, right, ok, run⟩ := gives i
    obtain ⟨rfl, rfl, goes⟩ := displaced owned at_ old ((left _ varied).trans here) ok
    refine ⟨rfl, _, run.trans (goes t₁ (u i) (v i) (congrArg Store.acts same).symm ((right _ varied).trans (each i))),
      ?_, Store.root?_setRoot_self _ _ _, ?_, fun q hq other => ?_⟩
    · have inCell : W (.binding act x) = true := wider _ varied
      rw [setRoot_varied _ inCell, setRoot_varied _ keeps, setRoot_varied _ inCell, setRoot_varied _ keeps]
      exact sameWider same wider
    · rw [Store.root?_setRoot_other _ _ ne, Store.root?_setRoot_self]
    · have other' : q ≠ .binding own y := by
        intro e
        rw [e, free] at hq
        cases hq
      rw [Store.root?_setRoot_other _ _ other, Store.root?_setRoot_other _ _ other']
      exact right q hq
  exact ⟨(all base).1, fun i => (all i).2.choose, fun i => (all i).2.choose_spec⟩

end Rows

/-! ## The steps -/

section Step

variable {C P : Type} [Code C P] {c : C} {env : Env} {cells : CellMap} {temps : Temps}
  {start : ι → Root → Option Held} {s : StrandId} {m m' : Machine P} {n : ι → Machine P} {es : List Effect}

/-- An assignment to a binding that is no cell, which displaces nothing: it holds
then what the value is said to be. -/
theorem Kept.toTemp (h : Kept cells temps start m n) {base : ι}
    (raw : stepStrand c env m s = .next m' es) {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    (found : m.strand? s = some st) (run : st.mode = .run) (idle : st.pending = []) (frames : st.frames = f :: fs)
    {T : Place} {ctl C' : Control P} {act : ActId} {x : String} {s₁ : Store} {evs : List RowEvent} {v : ι → Owned}
    (goes : Transfers C') (at_ : T.redirectBy st.reach.redirect = .binding act x) (free : cells (.binding act x) = none)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s₁ evs ctl)
    (gives : Gives st.reach (differs cells temps) m.store (fun i => (n i).store) (Code.rowAt c f.point f.act)
      (fun h => .write T h (.finish C')) (v base) v s₁ evs ctl) {kind : Option Temp}
    (value : Computes cells (fun i r => (n i).store.root? r) kind v) :
    ∃ n' : ι → Machine P, (∀ i, stepStrand c env (n i) s = .next (n' i) es) ∧
      Kept cells (temps.put (.binding act x) kind) start m' n' ∧
      ∃ q, m'.strand? s = some { st with
        steps := st.steps + 1, frames := { f with point := q } :: fs, pending := owes st ctl } := by
  have wider : ∀ q, differs cells temps q = true →
      differs cells (temps.put (.binding act x) kind) q = true ∨ q = .binding act x := by
    intro q hq
    by_cases e : q = .binding act x
    · exact .inr e
    · exact .inl (by simpa [differs, Temps.put, e] using hq)
  have apart : differs cells (temps.put (.binding act x) kind) (.binding act x) = true ∨
      differs cells (temps.put (.binding act x) kind) (.binding act x) = false ∧ ∀ i, v i = v base := by
    cases kind with
    | some k => exact .inl (by simp [differs, Temps.put])
    | none => exact .inr ⟨by simp [differs, Temps.put, free], fun i => value i base⟩
  obtain ⟨rfl, stores, each⟩ := gives.write base at_ wider apart
  exact h.assign base raw found run idle frames goes row (fun i => (each i).1) (fun i => (each i).2.1)
    (h.holds.toTemp free value (fun i => (each i).2.2.1) fun i q hq ne => (each i).2.2.2 q hq ne)

/-- An assignment to a cell of the result over its present value, which the row
keeps at `O` until its release. -/
theorem Kept.toCell (h : Kept cells temps start m n) (laws : cells.Lawful) {base : ι} (here : n base = m)
    (raw : stepStrand c env m s = .next m' es) {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    (found : m.strand? s = some st) (run : st.mode = .run) (idle : st.pending = []) (frames : st.frames = f :: fs)
    {T O : Place} {hold : Held → Held} {ctl C' : Control P} {act own : ActId} {x y : String} {s₁ : Store}
    {evs : List RowEvent} {v : ι → Owned} {identity : Owned} {combine : Owned → Owned → Owned} {Ty : Owned → Prop}
    (goes : Transfers C') (owned : ∀ w, hold (.owned w) = .owned w)
    (at_ : T.redirectBy st.reach.redirect = .binding act x) (old : O.redirectBy st.reach.redirect = .binding own y)
    (cell : cells (.binding act x) = some (.op identity combine, Ty))
    (free : differs cells temps (.binding own y) = false)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s₁ evs ctl)
    (gives : Gives st.reach (differs cells temps) m.store (fun i => (n i).store) (Code.rowAt c f.point f.act)
      (displace hold T O C') (v base) v s₁ evs ctl)
    (value : Computes cells (fun i r => (n i).store.root? r) (some ⟨.binding act x, .result⟩) v) :
    ∃ n' : ι → Machine P, (∀ i, stepStrand c env (n i) s = .next (n' i) es) ∧
      Kept cells ((temps.spoil (.binding act x)).put (.binding own y) (some ⟨.binding act x, .varied⟩)) start m' n' ∧
      ∃ q, m'.strand? s = some { st with
        steps := st.steps + 1, frames := { f with point := q } :: fs, pending := owes st ctl } := by
  have varied : differs cells temps (.binding act x) = true := by simp [differs, cell]
  have apart : cells (.binding own y) = none := by
    simp only [differs, Bool.or_eq_false_iff] at free
    exact Option.isNone_iff_eq_none.mp (by simpa using free.1)
  have present := h.holds.cellTyped laws cell
  have now : ∀ i, (n i).store.root? (.binding act x) = some (.owned (present i).choose) :=
    fun i => (present i).choose_spec.2
  have first : m.store.root? (.binding act x) = some (.owned (present base).choose) :=
    (congrArg (fun z : Machine P => z.store.root? (.binding act x)) here).symm.trans (now base)
  have wider : ∀ q, differs cells temps q = true →
      differs cells ((temps.spoil (.binding act x)).put (.binding own y) (some ⟨.binding act x, .varied⟩)) q = true := by
    intro q hq
    by_cases e : q = .binding own y
    · simp [differs, Temps.put, e]
    · simpa [differs, Temps.put, Temps.spoil, e] using hq
  obtain ⟨rfl, stores, each⟩ := gives.displace owned base at_ old varied free first now wider
    (by simp [differs, Temps.put])
  have written := h.holds.toCell laws cell value (h' := fun i r => (stores i).root? r) (fun i => (each i).2.2.1)
    fun i q hq ne => (each i).2.2.2.2 q hq ne
  refine h.assign base raw found run idle frames goes row (fun i => (each i).1) (fun i => (each i).2.1) ?_
  exact written.toTemp apart (v := fun i => (present i).choose)
    ⟨identity, combine, Ty, cell, fun i => ⟨_, (present i).choose_spec.1, rfl⟩⟩ (fun i => (each i).2.2.2.1)
    fun _ _ _ _ => rfl

end Step

end Varied
end Kernel
