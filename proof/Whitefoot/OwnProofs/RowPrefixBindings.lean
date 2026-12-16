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
    ∀ (i : Nat) (b : RefCapture Ty), bs[i]? = some b →
      ∃ (ts : List Place) (base : Option Place),
        records[i]? = some (RowEvent.refBind (.binding act b.name) ts base) ∧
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
          simp only [List.filter_cons, sourceRecord, hd, Bool.not_false, ite_true, List.length_cons]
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

section Prefixes

private theorem binding_of_write {a : Access} {p : Place} {v : Held}
    {root : Root} {ts : List Place} {base : Option Place}
    (h : RowEvent.refBind root ts base ∈ RowEvent.ofWrite a p v) :
    p = ⟨root, []⟩ ∧ RowEvent.ofWrite a p v = [.access a none, .refBind root ts base] := by
  obtain ⟨r, path⟩ := p
  cases path with
  | cons k path => simp [RowEvent.ofWrite] at h
  | nil =>
    cases hv : v.targets with
    | none => simp [RowEvent.ofWrite, hv] at h
    | some places =>
      have he : root = r ∧ ts = places ∧ base = v.base := by
        simpa [RowEvent.ofWrite, hv] using h
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp [RowEvent.ofWrite, hv]

/-- A write's binding record belongs to that access, which writes the
whole root in the record. -/
private theorem RowAdvance.binding_write {P : Type} {r : StrandReach} {row next : Row P}
    {s t : Store} {a : Access} {added : List RowEvent}
    (step : RowAdvance r row s a added next t) {root : Root} {ts : List Place} {base : Option Place}
    (h : RowEvent.refBind root ts base ∈ added) :
    a.kind = .write ∧ a.place = ⟨root, []⟩ ∧ added = [.access a none, .refBind root ts base] := by
  cases step with
  | write ha hd hp =>
    have hw := binding_of_write h
    exact ⟨by rw [ha], hw.1, hw.2⟩
  | read | consume | claim => simp at h

private theorem boundSoFar_append (act : ActId) (prior added : List RowEvent) :
    boundSoFar act (prior ++ added) = boundSoFar act added ++ boundSoFar act prior := by
  unfold boundSoFar
  rw [List.foldl_append]
  let add := fun (acc : List (String × Option Sel)) (e : RowEvent) =>
    match e with
    | .refBind (.binding a x) ts base => if a == act then (x, recordSel ts base) :: acc else acc
    | _ => acc
  change added.foldl add (prior.foldl add []) = added.foldl add [] ++ prior.foldl add []
  have append (xs : List RowEvent) (xs' ys : List (String × Option Sel)) :
      xs.foldl add (xs' ++ ys) = xs.foldl add xs' ++ ys := by
    induction xs generalizing xs' with
    | nil => rfl
    | cons e es ih =>
      simp only [List.foldl_cons]
      have step : add (xs' ++ ys) e = add xs' e ++ ys := by
        cases e with
        | access => rfl
        | refBind root ts base =>
          cases root <;> simp only [add]
          split <;> rfl
      rw [step, ih]
  exact append added [] (prior.foldl add [])

variable {Ty : Type} [DecidableEq Ty]

private theorem captureEvent_names (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (s : CaptureState Ty) (e : Ev Ty) :
    (captureEvent c val act before s e).rev.map RefCapture.name =
      e.boundRefs.reverse ++ s.rev.map RefCapture.name := by
  simp [captureEvent, List.map_reverse, List.map_map, Function.comp_def]

private theorem captureFold_names (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (s : CaptureState Ty) (evs : List (Ev Ty)) :
    ((evs.foldl (captureEvent c val act before) s).rev.map RefCapture.name).reverse =
      (s.rev.map RefCapture.name).reverse ++ evs.flatMap Ev.boundRefs := by
  induction evs generalizing s with
  | nil => simp
  | cons e evs ih =>
    rw [List.foldl_cons, ih, captureEvent_names]
    simp [List.reverse_append, List.append_assoc]

private theorem nodeCaptures_names (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (a : AState Ty) (evs : List (Ev Ty)) :
    (nodeCaptures c val act before a evs).map RefCapture.name = evs.flatMap Ev.boundRefs := by
  simpa [nodeCaptures, capturesThrough, List.map_reverse] using
    captureFold_names c val act before ⟨a, 0, 0, []⟩ evs

end Prefixes

end Kernel
