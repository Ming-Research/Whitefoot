import Whitefoot.DescribeProof.Expressions.HolderReads
import Whitefoot.DescribeProof.Forms.Walks

/-!
# A row and its acts go through a read together (part L8, #2033)

The acts of an expression name what the row reads at the arrival, and the row
reads it in a store of its own, from which it may have consumed what the acts
have not. `RowAt` says what ties the two before a part of the row: the
arrival has the row's complete values and its valid references. A read
changes neither store and ends no reference (`valid_emit_reads`), so both go
on alike from a read of a complete value (`RowAt.read`), and the arrival's walk
finds the value the row reads.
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

/-- What a part of the row that only reads leaves of validity, where its acts
change neither the state's roots nor the history. -/
theorem validOn_reads (reads : ∀ e ∈ evs, e.IsRead) (valid : ValidWith m s act acc st a) {st1 : State σ}
    {a1 : ArrivalAt σ} (roots : st1.roots = st.roots) (history : a1.history = a.history) :
    ValidOn m s act acc evs st a st1 a1 := by
  refine ⟨(validWith_reads reads).mpr ?_, fun as => (validAs_reads reads).mpr ?_⟩
  · unfold ValidWith keepsValid at valid ⊢
    rw [roots, history]
    exact valid
  · unfold ValidAs at as ⊢
    rw [roots, history]
    exact as

end Emitted

/-! ## The walk of a read at the arrival -/

/-- The walk that reads a place which holds a value gives that value, or the
place does not admit the read, a fault of chapter 7's. -/
theorem walks_read {P : Type} (r : StrandReach) {t : Store} {p : Place} {held : Held}
    (there : t.get? (p.redirectBy r.redirect) = some held) :
    Walks (Q := P) r t (fun k => .read p k)
        (.gives t [.access { kind := .read, place := p.redirectBy r.redirect } none] held) ∨
      ∃ why, stuckOwner why = some .ownership ∧ Walks (Q := P) r t (fun k => .read p k) (.stops why) := by
  cases defined : ({ kind := .read, place := p.redirectBy r.redirect } : Access).defined t r.holding with
  | true => exact .inl fun k acc => by simp [execRow, defined, there]
  | false =>
    exact .inr ⟨"a read of a place that does not exist, holds no value or does not admit it", by decide +kernel,
      fun k acc => by simp [execRow, defined]⟩

/-! ## The row beside the arrival -/

variable {R : Reader} {src : SourceProgram} {env : Env} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {acc : List RowEvent} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}

/-- The strand's row came to stand before `row` with the records `acc`, and the
arrival `a` has the complete values it can read there and the references valid
after those records. -/
structure RowAt (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
    (strand : Strand SourcePt) (row : Row SourcePt) (acc : List RowEvent) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) : Prop where
  stands : ∃ u, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row u acc ∧
    KeepsComplete u a.store
  valid : ValidWith m s f.readAct acc st a

/-- From a read whose value is complete, the row and the arrival go on with one
value. -/
theorem RowAt.read (h : DescribePremises w permits src env) (free : RaceFreeRuns (R.code src) env)
    (reach : Reaches (R.code src) env (Machine.start (R.code src)) m) (ready : Ready m s f)
    (found : m.strand? s = some strand) {p : Place} {k : Held → Row SourcePt}
    (at_ : RowAt R src m s f strand (.read p k) acc st a)
    (whole : ∀ u held, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (.read p k) u acc →
      u.get? (p.redirectBy strand.reach.redirect) = some held → held.complete = true) :
    ∃ held, a.store.get? (p.redirectBy strand.reach.redirect) = some held ∧
      RowAt R src m s f strand (k held)
        (acc ++ [.access { kind := .read, place := p.redirectBy strand.reach.redirect } none]) st a := by
  obtain ⟨u, path, keeps⟩ := at_.stands
  obtain ⟨held, there, next⟩ := row_reads h free reach ready found path
  refine ⟨held, keeps.kept _ _ there (whole u held path there), ⟨u, next, keeps⟩, ?_⟩
  refine (validWith_reads fun e mem => ?_).mpr at_.valid
  rw [List.mem_singleton] at mem
  subst mem
  rfl

/-- A reference has no parts, so a read of one is of a complete value. -/
theorem complete_of_targets {held : Held} (refers : held.targets.isNone = false) : held.complete = true := by
  cases held with
  | owned v => cases refers
  | _ => rfl

end DescribeProof
end Kernel
