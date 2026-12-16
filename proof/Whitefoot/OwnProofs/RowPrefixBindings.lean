import Whitefoot.OwnProofs.RowPrefixPositions

/-!
# Part L4, block D, part 5c4c2. Binding records at row prefixes

A source binding is counted at the access that writes it. The reference
lookup follows the records at that cut, including bindings overwritten
later in the same row.
-/

namespace Kernel

section Records

variable {Ty : Type} [DecidableEq Ty]

/-- The source records are those not accounted for by the machine's
temporary and atomic-binding checks. -/
private def sourceRecord (other : Root → List Place → Option Place → Bool) : RowEvent → Bool
  | .refBind r ts base => !other r ts base
  | .access .. => false

/-- A matching capture fixes the entire selection, including the base
and element order when the reference denotes a range. -/
private theorem capture_of_match {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {act : ActId} {b : RefCapture Ty} {ts : List Place} {base : Option Place}
    (h : b.matchesRecord tc val st act ts base = true) :
    ∃ now sel reads, b.formed = some (now, sel, reads) ∧ recordSel ts base = some sel := by
  cases hf : b.formed with
  | none => simp [RefCapture.matchesRecord, hf] at h
  | some res =>
    obtain ⟨now, sel, reads⟩ := res
    refine ⟨now, sel, reads, rfl, ?_⟩
    cases sel with
    | one p =>
      simp only [RefCapture.matchesRecord, hf, Bool.and_eq_true] at h
      have hts := beq_iff_eq.mp h.2.1
      cases base <;> simp_all [recordSel]
    | elems q es =>
      simp only [RefCapture.matchesRecord, hf, Bool.and_eq_true] at h
      rw [beq_iff_eq.mp h.2.1, beq_iff_eq.mp h.2.2]
      rfl

/-- In a successful match there is exactly one source record for each
capture, in capture order. The consumer skips every access and each
non-source binding. -/
private theorem match_source_records
    {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
    {other : Root → List Place → Option Place → Bool} {bs : List (RefCapture Ty)}
    {rows : List RowEvent}
    (disjoint : ∀ b ∈ bs, ∀ ts base, other (.binding act b.name) ts base = false)
    (h : matchRefRecords tc val st act other bs rows = true) :
    let records := rows.filter (sourceRecord other)
    records.length = bs.length ∧
    ∀ i b, bs[i]? = some b →
      ∃ ts base, records[i]? = some (.refBind (.binding act b.name) ts base) ∧
        b.matchesRecord tc val st act ts base = true := by
  induction rows generalizing bs with
  | nil =>
    cases bs <;> simp [matchRefRecords] at h ⊢
  | cons ev rows ih =>
    cases ev with
    | access a value =>
      simpa [sourceRecord, matchRefRecords] using ih disjoint (by simpa [matchRefRecords] using h)
    | refBind r ts base =>
      cases bs with
      | nil =>
        simp only [matchRefRecords, Bool.and_eq_true] at h
        simpa [sourceRecord, h.1] using ih (bs := []) (by simp) h.2
      | cons b bs =>
        rw [matchRefRecords] at h
        split at h
        · rename_i hr
          obtain ⟨matched, rest⟩ := Bool.and_eq_true_iff.mp h
          have eq := beq_iff_eq.mp hr
          subst r
          have hd := disjoint b (List.mem_cons_self)
          obtain ⟨hlen, hget⟩ := ih
            (fun b hb => disjoint b (List.mem_cons_of_mem _ hb)) rest
          simp only [List.filter_cons, sourceRecord, hd, Bool.not_false, if_true, List.length_cons]
          refine ⟨congrArg Nat.succ hlen, ?_⟩
          intro i cap hi
          cases i with
          | zero =>
            have same : b = cap := by simpa using hi
            subst cap
            exact ⟨ts, base, rfl, matched⟩
          | succ i =>
            obtain ⟨ts', base', he, hm⟩ := hget i cap (by simpa using hi)
            exact ⟨ts', base', by simpa using he, hm⟩
        · obtain ⟨skip, rest⟩ := Bool.and_eq_true_iff.mp h
          simpa [sourceRecord, skip] using ih disjoint rest

end Records

end Kernel
