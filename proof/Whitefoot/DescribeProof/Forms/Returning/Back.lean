import Whitefoot.DescribeProof.Forms.Holes
import Whitefoot.DescribeProof.Forms.Returning.AtReturn
import Whitefoot.ReadRecords.Derived

/-!
# The last row after a join or release (part L8, #2124)

Every function declares a result [GRAM-2]. Its last row takes each result from
its slot and gives them back. A failed read or consumption on this row cannot
be an operation outside its domain.
-/

namespace Kernel.FormsProof

open DescribeProof

/-- Even a function that declares a list of results has a first result.
Its identifier is the first child, so `readFn` keeps it. -/
theorem results_present {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading source prm sp bound) {fn : SourceFn} (mem : fn ∈ source.fns) :
    fn.results ≠ [] := by
  obtain ⟨ks, rfl, shapes, tokens⟩ := fn_derived reads mem
  have decl : ReadRecords.Good (.node "fn_decl" ks) := ⟨shapes, tokens⟩
  obtain ⟨result, found⟩ := decl.has (q := "fn_decl") rfl "result_binding" (by decide +kernel)
  have binding := decl.child found
  have form := binding.good.rhs binding.prod
    (e := .seq [.term .ident, .term (.fixed ":"), .ref "rtype"]) (by decide +kernel)
  obtain ⟨tok, rest, kids, _⟩ := ReadRecords.seq_term form
  apply List.ne_nil_of_mem (a := tok.text)
  apply List.mem_filterMap.2
  refine ⟨result, List.mem_filter.2 ⟨binding.mem, beq_iff_eq.2 binding.prod⟩, ?_⟩
  rw [kids]
  rfl

private theorem taking_stuck {r : StrandReach} {why : String} :
    ∀ (ps : List (Place × Option Bool)) {k : List Held → Row SourcePt} {t : Store} {acc : List RowEvent},
      (∀ vs t' more, execRow r (k vs) t' more = .stuck why → stuckOwner why ≠ some .operations) →
      execRow r (takeHeld ps k) t acc = .stuck why → stuckOwner why ≠ some .operations
  | [], _, t, acc, rest, ran => rest [] t acc ran
  | (p, copy) :: ps, k, _, _, rest, ran => by
    have tail := fun (h : Held) (t : Store) (more : List RowEvent) =>
      taking_stuck (r := r) (why := why) ps (k := fun hs => k (h :: hs)) (t := t) (acc := more)
        (fun hs => rest (h :: hs))
    cases copy with
    | none =>
      simp only [takeHeld, takeOne, execRow, RowResult.stuck.injEq] at ran
      rw [← ran]
      decide +kernel
    | some copies =>
      cases copies <;> simp only [takeHeld, takeOne, execRow] at ran
      · split at ran
        · exact tail _ _ _ ran
        · rw [← RowResult.stuck.inj ran]
          exact consume_reason
      · split at ran
        · exact tail _ _ _ ran
        · rw [← RowResult.stuck.inj ran]
          exact read_reason

/-- Both ways to the last row give an exit at the current point. -/
theorem Here.back_takes {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart}
    {received : entryStart.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
    {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)}
    {inputs : SValuation → Prop} {w : Witness R} {permits : HostPermits}
    (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (ex : Execution (R.started src entryStart received) env (m :: prior))
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (last : GivesBack (R.params src) (R.source src) fn f.point pi.stmt) (jumps : PlainJump R src m f strand) :
    Does strand.reach
      (Reached R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  rcases h.row (by rcases last.phase with eq | eq <;> rw [eq] <;> decide) jumps with row | blocked
  rotate_left
  · exact blocked _ _
  constructor
  · intro t events c ran
    have plain := machine_plain premises free (newest_reached ex)
    refine .inr (gives_back h premises.laws premises.accepts premises.reads premises.validity read
      (h.listed premises.accepts premises.reads).1 last (results_present premises.reads h.mem) ?_ ?_ row ran)
    · intro i
      exact reserved_unreferred plain (Kept.reserved (pos := f.point.pos) (.inl ⟨i, rfl⟩))
    · intro start sig begins same x param p held place got refers q mem i
      let y := hiddenName s!"ret{i}" f.point.pos
      have apart := h.given_apart premises free ex (pos := f.point.pos) (aside := [y])
        (fun _ inside => .inl ⟨i, List.mem_singleton.1 inside⟩)
        start sig begins same x param p held place got refers q mem y List.mem_cons_self
      rw [h.own] at apart
      exact apart
  · intro why ran owner
    rw [row, read.row, back_row premises.reads.places.releases h.named last] at ran
    refine absurd owner (taking_stuck _ ?_ ran)
    intro vs t more stuck
    cases held : ownedAll vs with
    | none =>
      simp only [held, execRow, RowResult.stuck.injEq] at stuck
      rw [← stuck]
      exact reference_apart
    | some _ => simp [held, execRow] at stuck

end Kernel.FormsProof
