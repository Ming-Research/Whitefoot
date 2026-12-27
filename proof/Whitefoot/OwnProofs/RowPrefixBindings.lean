import Whitefoot.OwnProofs.ReachRoots
import Whitefoot.OwnProofs.RowPrefixPositions
import Whitefoot.OwnProofs.RowCreate
import Whitefoot.CarriedProofs
import Whitefoot.CertProofs

/-!
# Part L4, block D, part 5c4c2. Binding records at row prefixes

A source binding is counted at the access that writes it. The reference
lookup follows the records at that cut, including bindings overwritten
later in the same row.
-/

namespace Kernel

variable {kw : ReadWidths}

section Records

variable {Ty : Type} [DecidableEq Ty]

/-- The source records are those not accounted for by the machine's
temporary and atomic-binding checks. -/
private def sourceRecord (other : Root → List Place → RefSupport → Bool) : RowEvent → Bool
  | .refBind r ts base => !other r ts base
  | .access .. => false

omit [DecidableEq Ty] in
/-- A matching capture fixes the entire selection, including the base
and element order when the reference denotes a range. -/
private theorem capture_of_match {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {act : ActId} {b : RefCapture Ty} {ts : List Place} {base : RefSupport}
    (h : b.matchesRecord tc val st act ts base = true) :
    ∃ now sel reads, b.formed = some (now, sel, reads) ∧ recordSel ts base.base = some sel := by
  cases hf : b.formed with
  | none => simp [RefCapture.matchesRecord, hf] at h
  | some res =>
    obtain ⟨now, sel, reads⟩ := res
    refine ⟨now, sel, reads, rfl, ?_⟩
    cases sel with
    | one p =>
      simp only [RefCapture.matchesRecord, hf, Bool.and_eq_true] at h
      have hts := beq_iff_eq.mp h.2.1
      obtain ⟨bp, _⟩ := base
      cases bp <;> simp_all [recordSel]
    | elems q es =>
      simp only [RefCapture.matchesRecord, hf, Bool.and_eq_true] at h
      rw [beq_iff_eq.mp h.2.1, beq_iff_eq.mp h.2.2]
      rfl

omit [DecidableEq Ty] in
/-- A matching capture also fixes the key sets the reference depends on. -/
private theorem selectors_of_match {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {act : ActId} {b : RefCapture Ty} {ts : List Place} {base : RefSupport}
    (h : b.matchesRecord tc val st act ts base = true) : base.selectors = b.selectors := by
  cases hf : b.formed with
  | none => simp [RefCapture.matchesRecord, hf] at h
  | some res =>
    obtain ⟨now, sel, reads⟩ := res
    cases sel <;>
      (simp only [RefCapture.matchesRecord, hf, Bool.and_eq_true] at h
       exact beq_iff_eq.mp h.1.2)

omit [DecidableEq Ty] in
/-- In a successful match there is exactly one source record for each
capture, in capture order. The consumer skips every access and each
non-source binding. -/
private theorem match_source_records
    {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
    {other : Root → List Place → RefSupport → Bool} {bs : List (RefCapture Ty)}
    {rows : List RowEvent}
    (disjoint : ∀ b ∈ bs, ∀ ts base, other (.binding act b.name) ts base = false)
    (h : matchRefRecords tc val st act other bs rows = true) :
    let records := rows.filter (sourceRecord other)
    records.length = bs.length ∧
    ∀ (i : Nat) (b : RefCapture Ty), bs[i]? = some b →
      ∃ (ts : List Place) (base : RefSupport),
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
    {root : Root} {ts : List Place} {base : RefSupport}
    (h : RowEvent.refBind root ts base ∈ RowEvent.ofWrite a p v) :
    p = ⟨root, []⟩ ∧ RowEvent.ofWrite a p v = [.access a none, .refBind root ts base] := by
  obtain ⟨r, path⟩ := p
  cases path with
  | cons k path => simp [RowEvent.ofWrite] at h
  | nil =>
    cases hv : v.targets with
    | none => simp [RowEvent.ofWrite, hv] at h
    | some places =>
      have he : root = r ∧ ts = places ∧ base = v.support := by
        simpa [RowEvent.ofWrite, hv] using h
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp [RowEvent.ofWrite, hv]

/-- A write's binding record belongs to that access, which writes the
whole root in the record. -/
theorem RowAdvance.binding_write {P : Type} {r : StrandReach} {row next : Row P}
    {s t : Store} {a : Access} {added : List RowEvent}
    (step : RowAdvance r row s a added next t) {root : Root} {ts : List Place} {base : RefSupport}
    (h : RowEvent.refBind root ts base ∈ added) :
    a.kind = .write ∧ a.place = ⟨root, []⟩ ∧ added = [.access a none, .refBind root ts base] := by
  cases step with
  | write ha hd hp =>
    have hw := binding_of_write h
    exact ⟨by rw [ha], hw.1, hw.2⟩
  | read | consume | claim => simp at h

theorem boundSoFar_append (act : ActId) (prior added : List RowEvent) :
    boundSoFar act (prior ++ added) = boundSoFar act added ++ boundSoFar act prior := by
  unfold boundSoFar
  rw [List.foldl_append]
  let add := fun (acc : List (String × Option Sel)) (e : RowEvent) =>
    match e with
    | .refBind (.binding a x) ts base => if a == act then (x, recordSel ts base.base) :: acc else acc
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

end Prefixes

section OtherBindings

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

private def RowRun.otherBinding (d : RowRun C P Ty)
    (r : Root) (ts : List Place) (base : RefSupport) : Bool :=
  transferBindMatches d.context (d.R.val d.m d.f) d.m.store d.store d.f.act d.input
    d.node.evs (RowEvent.accesses d.events) r ts base ||
  atomicBindMatches d.f.act d.node.evs r ts base

omit [DecidableEq Ty] in
private theorem Ev.boundRefs_named {e : Ev Ty} {x : String} (h : x ∈ e.boundRefs) : x ∈ e.names := by
  cases e <;> simp_all [Ev.boundRefs, Ev.names]

theorem RowRun.source_binding_written (d : RowRun C P Ty)
    {b : RefCapture Ty} (h : b ∈ nodeCaptures d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input d.node.evs) :
    machineName b.name = false := by
  have mem : b.name ∈ d.node.evs.flatMap Ev.boundRefs := by
    rw [← nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input]
    exact List.mem_map_of_mem (f := RefCapture.name) h
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp mem
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have body := List.all_eq_true.mp names d.b (List.mem_of_getElem? d.body)
  have named := (Bool.and_eq_true_iff.mp body).2
  have src : b.name ∈ d.b.nodes.flatMap (·.evs.flatMap Ev.names) :=
    List.mem_flatMap.mpr ⟨d.whole, List.mem_of_getElem? d.atWhole,
      List.mem_flatMap.mpr ⟨e, d.mem_whole he, Ev.boundRefs_named hx⟩⟩
  simpa using List.all_eq_true.mp named b.name (List.mem_append.mpr (.inr src))

/-- An ordinary node does not end with a transfer, so no record of its row is
a transfer's copy. -/
theorem RowRun.last_not_transfer (d : RowRun C P Ty) :
    (d.node.evs.getLast?.map Ev.isTransfer).getD false = false := by
  cases h : d.node.evs.getLast? with
  | none => rfl
  | some e =>
    have no := List.any_eq_false.mp d.ordinary e (Ev.mem_of_getLast? h)
    simpa using no

theorem RowRun.nonargument_not_transfer (d : RowRun C P Ty) {x : String}
    (excluded : ∀ i, x ≠ tempName "arg" i) (ts : List Place) (base : RefSupport) :
    transferBindMatches d.context (d.R.val d.m d.f) d.m.store d.store d.f.act d.input
      d.node.evs (RowEvent.accesses d.events) (.binding d.f.act x) ts base = false := by
  simp only [transferBindMatches, d.last_not_transfer, Bool.false_and, Bool.or_false]
  cases h : tailCallArgs d.context d.input d.node.evs with
  | none => simp
  | some p =>
    obtain ⟨_, args⟩ := p
    simp only [beq_self_eq_true, Bool.true_and]
    apply List.any_eq_false.mpr
    intro i _
    simp [excluded i]

theorem RowRun.source_not_transfer (d : RowRun C P Ty) {x : String}
    (hx : machineName x = false) (ts : List Place) (base : RefSupport) :
    transferBindMatches d.context (d.R.val d.m d.f) d.m.store d.store d.f.act d.input
      d.node.evs (RowEvent.accesses d.events) (.binding d.f.act x) ts base = false := by
  apply d.nonargument_not_transfer _ ts base
  intro i he
  rw [he, Creation.argument_machine] at hx
  contradiction

private theorem RowRun.source_not_atomic (d : RowRun C P Ty) {x : String}
    (hx : x ∈ d.node.evs.flatMap Ev.boundRefs) (r : Root) (ts : List Place) (base : RefSupport) :
    atomicBindMatches d.f.act d.node.evs r ts base = false := by
  unfold atomicBindMatches
  cases last : d.node.evs.getLast? with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    case atomicBegin binder p guard =>
      have alone : d.node.evs.any Ev.standsAlone = true :=
        List.any_eq_true.mpr ⟨_, Ev.mem_of_getLast? last, rfl⟩
      have formed := d.binding_formed
      simp only [nodeFormed, Bool.and_eq_true, alone, Bool.not_true, Bool.false_or, beq_iff_eq] at formed
      obtain ⟨ev, only⟩ := List.length_eq_one_iff.mp formed.1.1.2
      have eq : ev = .atomicBegin binder p guard := by simpa [only] using last
      simp [only, eq, Ev.boundRefs] at hx

private theorem RowRun.source_of_match (d : RowRun C P Ty) :
    let bs := nodeCaptures d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input d.node.evs
    let records := d.events.filter (sourceRecord d.otherBinding)
    records.length = bs.length ∧
    ∀ (i : Nat) (b : RefCapture Ty), bs[i]? = some b →
      ∃ (ts : List Place) (base : RefSupport),
        records[i]? = some (RowEvent.refBind (.binding d.f.act b.name) ts base) ∧
        b.matchesRecord d.R.tc (d.R.val d.m d.f) d.m.store d.f.act ts base = true := by
  have h := d.records
  apply match_source_records (other := d.otherBinding) _ h.2
  intro b hb ts base
  have hx := d.source_binding_written hb
  have hm : b.name ∈ d.node.evs.flatMap Ev.boundRefs := by
    rw [← nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input]
    exact List.mem_map_of_mem (f := RefCapture.name) hb
  simp [RowRun.otherBinding, d.source_not_transfer hx, d.source_not_atomic hm]

end OtherBindings

section StaticPositions

variable {Ty : Type} [DecidableEq Ty]

private def bindingWrite (x : String) : SAccess Ty :=
  ⟨.write, [bindingLoc x], false, none, none⟩

private theorem event_binding_batch {c : Ctx Ty} {a : AState Ty} {k : Nat} {e : Ev Ty}
    (typed : ∀ base lo hi name, e = .formRange name base lo hi →
      (c.body.placeTy c.tc base).isSome = true) :
    ∃ lead : List (SAccess Ty),
      evAccesses kw c a k e = lead ++ e.boundRefs.map bindingWrite := by
  cases e with
  | formRef x p =>
    exact ⟨resolveAccesses kw c a p, rfl⟩
  | formRange name base lo hi =>
    have ht := typed base lo hi name rfl
    cases h : c.body.placeTy c.tc base with
    | none => simp [h] at ht
    | some t =>
      exact ⟨resolveAccesses kw c a (base.extend [.range t lo hi]), by simp [evAccesses, h, Ev.boundRefs, bindingWrite]⟩
  | selectRef p _ bs =>
    exact ⟨resolveAccesses kw c a p, by simp [evAccesses, Ev.boundRefs, List.map_map, Function.comp_def, bindingWrite]⟩
  | formEntries x m keys i =>
    exact ⟨resolveAccesses kw c a m ++ resolveAccesses kw c a keys ++ [⟨.read, resolve a keys, false, some keys, none⟩],
      by simp [evAccesses, Ev.boundRefs, bindingWrite]⟩
  | _ => exact ⟨_, (List.append_nil _).symm⟩

variable {C P : Type} [Code C P]

private theorem RowRun.binding_batch (d : RowRun C P Ty) {pre post : List (Ev Ty)}
    {e : Ev Ty} (he : d.node.evs = pre ++ e :: post) :
    let a := d.captures pre
    ∃ lead : List (SAccess Ty),
      evAccesses d.widths d.context a.input a.index e = lead ++ e.boundRefs.map bindingWrite := by
  have hct := d.reached.1.2.2.2.1
  have hmem : e ∈ d.node.evs := by simp [he]
  have ht := (callsTyped_at hct d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole hmem)).1
  apply event_binding_batch
  rintro base lo hi name rfl
  change evTyped d.R.tc d.R.prog d.fn d.b (.formRange name base lo hi) = true at ht
  change (d.b.placeTy d.R.tc base).isSome = true
  cases h : d.b.placeTy d.R.tc base with
  | none => simp [evTyped, h] at ht
  | some => rfl

private def RowRun.designatedBindings (d : RowRun C P Ty) :
    List (Ev Ty) → List (Ev Ty) → List (String × Nat)
  | _, [] => []
  | pre, e :: tail =>
    let next := pre ++ [e]
    let stop := (d.captures next).accesses
    e.boundRefs.zipIdx (stop - e.boundRefs.length) ++ d.designatedBindings next tail

private theorem RowRun.designated_names (d : RowRun C P Ty) (pre tail : List (Ev Ty)) :
    (d.designatedBindings pre tail).map Prod.fst = tail.flatMap Ev.boundRefs := by
  induction tail generalizing pre with
  | nil => rfl
  | cons e tail ih => simp [RowRun.designatedBindings, ih]

private theorem RowRun.binding_start_le (d : RowRun C P Ty) {pre post : List (Ev Ty)}
    {e : Ev Ty} (he : d.node.evs = pre ++ e :: post) :
    (d.captures pre).accesses + e.boundRefs.length ≤ (d.captures (pre ++ [e])).accesses := by
  obtain ⟨lead, batch⟩ := d.binding_batch he
  have count : (d.captures (pre ++ [e])).accesses =
      (d.captures pre).accesses + (evAccesses d.widths d.context (d.captures pre).input (d.captures pre).index e).length := by
    simp [RowRun.captures, capturesThrough, List.foldl_append, captureEvent]
  rw [count, batch, List.length_append, List.length_map]
  omega

private theorem RowRun.designated_order (d : RowRun C P Ty) (pre tail : List (Ev Ty))
    (he : d.node.evs = pre ++ tail) :
    (d.designatedBindings pre tail).Pairwise (fun p q => p.2 < q.2) ∧
      ∀ p ∈ d.designatedBindings pre tail, (d.captures pre).accesses ≤ p.2 := by
  induction tail generalizing pre with
  | nil => simp [RowRun.designatedBindings]
  | cons e tail ih =>
    let stop := (d.captures (pre ++ [e])).accesses
    have start := d.binding_start_le he
    have start' : (d.captures pre).accesses + e.boundRefs.length ≤ stop := start
    have later := ih (pre ++ [e]) (by simpa [List.append_assoc] using he)
    have here (p : String × Nat) (hp : p ∈ e.boundRefs.zipIdx (stop - e.boundRefs.length)) :
        (d.captures pre).accesses ≤ p.2 ∧ p.2 < stop := by
      obtain ⟨x, i⟩ := p
      obtain ⟨hn, hx⟩ := (Carry.mem_zipIdx_iff _ _ _ _).mp hp
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      change (d.captures pre).accesses ≤ i ∧ i < stop
      omega
    change
      (e.boundRefs.zipIdx (stop - e.boundRefs.length) ++ d.designatedBindings (pre ++ [e]) tail).Pairwise
          (fun p q => p.2 < q.2) ∧
        ∀ p ∈ e.boundRefs.zipIdx (stop - e.boundRefs.length) ++ d.designatedBindings (pre ++ [e]) tail,
          (d.captures pre).accesses ≤ p.2
    refine ⟨List.pairwise_append.mpr ⟨Carry.zipIdx_pairwise _ _, later.1, ?_⟩, ?_⟩
    · intro p hp q hq
      exact Nat.lt_of_lt_of_le (here p hp).2 (later.2 q hq)
    · intro p hp
      rcases List.mem_append.mp hp with hh | hl
      · exact (here p hh).1
      · exact Nat.le_trans (by omega) (later.2 p hl)

end StaticPositions

section Occurrences

/-- Number the reference records by the write that produced them. The
counter counts accesses and the record follows its write. -/
private def bindingOccurrences (other : Root → List Place → RefSupport → Bool) :
    Nat → List RowEvent → List (Nat × RowEvent)
  | _, [] => []
  | n, .access _ _ :: rest => bindingOccurrences other (n + 1) rest
  | n, .refBind r ts base :: rest =>
    if other r ts base then bindingOccurrences other n rest
    else (n - 1, .refBind r ts base) :: bindingOccurrences other n rest

private theorem occurrences_records (other : Root → List Place → RefSupport → Bool)
    (n : Nat) (rows : List RowEvent) :
    (bindingOccurrences other n rows).map Prod.snd = rows.filter (sourceRecord other) := by
  induction rows generalizing n with
  | nil => rfl
  | cons ev rows ih =>
    cases ev with
    | access => simp [bindingOccurrences, sourceRecord, ih]
    | refBind r ts base =>
      cases ho : other r ts base <;> simp [bindingOccurrences, sourceRecord, ho, ih]

private theorem occurrences_append (other : Root → List Place → RefSupport → Bool)
    (n : Nat) (prior rest : List RowEvent) :
    bindingOccurrences other n (prior ++ rest) =
      bindingOccurrences other n prior ++ bindingOccurrences other (n + (RowEvent.accesses prior).length) rest := by
  induction prior generalizing n with
  | nil => simp [RowEvent.accesses, bindingOccurrences]
  | cons ev prior ih =>
    cases ev with
    | access a value =>
      have count : (RowEvent.accesses (.access a value :: prior)).length =
          (RowEvent.accesses prior).length + 1 := by rfl
      simp only [List.cons_append, bindingOccurrences, count]
      rw [ih]
      congr 2
      omega
    | refBind r ts base =>
      cases ho : other r ts base <;>
        simp [bindingOccurrences, ho, ih, RowEvent.accesses]

variable {P : Type}

/-- At most one binding record is produced by any one access. -/
private theorem RowAdvance.binding_occurrences {r : StrandReach} {row next : Row P} {s t : Store}
    {a : Access} {added : List RowEvent}
    (step : RowAdvance r row s a added next t)
    (other : Root → List Place → RefSupport → Bool) (n : Nat) :
    bindingOccurrences other n added = [] ∨
      ∃ root ts base, RowEvent.refBind root ts base ∈ added ∧
        bindingOccurrences other n added = [(n, .refBind root ts base)] := by
  cases step with
  | @write p v next s a t ha hd hp =>
    generalize he : a.place = q
    obtain ⟨root, path⟩ := q
    cases path with
    | cons k path => exact .inl (by simp [RowEvent.ofWrite, bindingOccurrences])
    | nil =>
      cases ht : v.targets with
      | none => exact .inl (by simp [RowEvent.ofWrite, bindingOccurrences, ht])
      | some ts =>
        cases ho : other root ts v.support
        · exact .inr ⟨root, ts, v.support, by simp [RowEvent.ofWrite, ht],
            by simp [RowEvent.ofWrite, bindingOccurrences, ht, ho]⟩
        · exact .inl (by simp [RowEvent.ofWrite, bindingOccurrences, ht, ho])
  | read | consume | claim => exact .inl rfl

variable {C Ty : Type} [Code C P] [DecidableEq Ty]

private theorem RowRun.source_occurrence (d : RowRun C P Ty) {i : Nat} {ev : RowEvent}
    (h : (i, ev) ∈ bindingOccurrences d.otherBinding 0 d.events) :
    ∃ x : RowAccess d, (RowEvent.accesses x.prior).length = i ∧ ev ∈ x.added := by
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result
    (fun _ es => (i, ev) ∈ bindingOccurrences d.otherBinding 0 es →
      ∃ x : RowAccess d, (RowEvent.accesses x.prior).length = i ∧ ev ∈ x.added) ?_ ?_ h
  · simp [bindingOccurrences]
  · intro row s prior a added next t path step rest ih hm
    rw [occurrences_append, Nat.zero_add] at hm
    rcases List.mem_append.mp hm with old | here
    · exact ih old
    · rcases step.binding_occurrences d.otherBinding (RowEvent.accesses prior).length with none | ⟨rt, ts, base, bind, eq⟩
      · rw [none] at here
        simp at here
      · rw [eq, List.mem_singleton] at here
        cases here
        exact ⟨⟨row, s, prior, a, added, next, t, path, step, rest⟩, rfl, bind⟩

private theorem RowRun.ordered_source_occurrences (d : RowRun C P Ty) :
    (bindingOccurrences d.otherBinding 0 d.events).Pairwise (fun a b => a.1 < b.1) := by
  refine (execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result
    (fun _ es =>
      (bindingOccurrences d.otherBinding 0 es).Pairwise (fun a b => a.1 < b.1) ∧
      ∀ a ∈ bindingOccurrences d.otherBinding 0 es, a.1 < (RowEvent.accesses es).length)
    (by simp [bindingOccurrences]) ?_).1
  intro row s prior a added next t path step rest ih
  have count : (RowEvent.accesses (prior ++ added)).length =
      (RowEvent.accesses prior).length + 1 := by
    simp only [RowEvent.accesses, List.filterMap_append, List.length_append]
    change (RowEvent.accesses prior).length + (RowEvent.accesses added).length = _
    rw [step.one_access]
    rfl
  rw [occurrences_append, Nat.zero_add, count]
  rcases step.binding_occurrences d.otherBinding (RowEvent.accesses prior).length with none | ⟨_, _, _, _, one⟩
  · rw [none, List.append_nil]
    exact ⟨ih.1, fun b hb => Nat.lt_succ_of_lt (ih.2 b hb)⟩
  · rw [one, List.pairwise_append]
    refine ⟨⟨ih.1, by simp, ?_⟩, ?_⟩
    · intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact ih.2 x hx
    · intro b hb
      rcases List.mem_append.mp hb with old | last
      · exact Nat.lt_succ_of_lt (ih.2 b old)
      · rw [List.mem_singleton.mp last]
        exact Nat.lt_succ_self _

end Occurrences

section OrderedLists

/-- In two increasing lists of ordinals, membership determines the
order. This is used on positions, so repeated binder names are immaterial. -/
private theorem sublist_from_positions {xs ys : List Nat}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (inside : ∀ x ∈ xs, x ∈ ys) : xs.Sublist ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .slnil
    | cons a xs => exact (by simpa using inside a (List.mem_cons_self) : False).elim
  | cons b ys ih =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons a xs =>
      obtain ⟨hle, hxs⟩ := List.pairwise_cons.mp hx
      obtain ⟨hgt, hys⟩ := List.pairwise_cons.mp hy
      by_cases eq : a = b
      · subst a
        refine .cons_cons _ (ih hxs hys fun x h => ?_)
        rcases List.mem_cons.mp (inside x (List.mem_cons_of_mem _ h)) with he | ht
        · exact (Nat.ne_of_gt (hle x h) he).elim
        · exact ht
      · have ha : a ∈ ys := (List.mem_cons.mp (inside a List.mem_cons_self)).resolve_left eq
        refine .cons _ (ih hx hys fun x h => ?_)
        rcases List.mem_cons.mp (inside x h) with he | ht
        · subst x
          rcases List.mem_cons.mp h with hba | hb
          · exact (eq hba.symm).elim
          · exact (Nat.lt_asymm (hgt a ha) (hle b hb)).elim
        · exact ht

end OrderedLists

section Alignment

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

private theorem RowRun.designated_case (d : RowRun C P Ty) {evs start tail : List (Ev Ty)}
    (he : evs = start ++ tail) {x : String} {n : Nat} (h : (x, n) ∈ d.designatedBindings start tail) :
    ∃ (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (i : Nat),
      evs = pre ++ e :: post ∧ e.boundRefs[i]? = some x ∧
      n = (d.captures (pre ++ [e])).accesses - e.boundRefs.length + i := by
  induction tail generalizing start with
  | nil => simp [RowRun.designatedBindings] at h
  | cons e tail ih =>
    rw [RowRun.designatedBindings] at h
    rcases List.mem_append.mp h with here | rest
    · obtain ⟨le, get⟩ := (Carry.mem_zipIdx_iff _ _ _ _).mp here
      refine ⟨start, e, tail, _, he, get, ?_⟩
      omega
    · exact ih (by simpa [List.append_assoc] using he) rest

private theorem RowRun.source_alignment (d : RowRun C P Ty)
    (allowed : ∀ i ev, (i, ev) ∈ bindingOccurrences d.otherBinding 0 d.events →
      ∃ x, (x, i) ∈ d.designatedBindings [] d.node.evs) :
    (bindingOccurrences d.otherBinding 0 d.events).map Prod.fst =
      (d.designatedBindings [] d.node.evs).map Prod.snd := by
  have sorted := List.pairwise_map.mpr (d.ordered_source_occurrences)
  have static := List.pairwise_map.mpr (d.designated_order [] d.node.evs (by simp)).1
  have sub := sublist_from_positions sorted static fun i hm => by
    obtain ⟨⟨n, ev⟩, mem, eq⟩ := List.mem_map.mp hm
    subst i
    obtain ⟨x, h⟩ := allowed n ev mem
    exact List.mem_map.mpr ⟨(x, n), h, rfl⟩
  have names := congrArg List.length (d.designated_names [] d.node.evs)
  have captures := congrArg List.length
    (nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input d.node.evs)
  have count := congrArg List.length (occurrences_records d.otherBinding 0 d.events)
  simp only [List.length_map] at names captures count
  exact sub.eq_of_length (by simpa only [List.length_map] using count.trans (d.source_of_match.1.trans
    (captures.trans names.symm)))

end Alignment

section StoreOrigin

/-- A reference surviving a write came from the untouched root, or was
itself the value written to that whole root. -/
theorem reference_after_put {s t : Store} {p : Place} {w : Option Held} {r : Root}
    {held : Held} {ts : List Place} (put : s.put p w = some t)
    (root : t.root? r = some held) (targets : held.targets = some ts) :
    s.root? r = some held ∨ p = ⟨r, []⟩ ∧ w = some held := by
  obtain ⟨dest, steps⟩ := p
  cases steps with
  | nil =>
    rw [Store.put_root] at put
    have eq := Option.some.inj put
    subst t
    by_cases same : r = dest
    · subst r
      rw [Store.root?_setRoot_self] at root
      exact .inr ⟨rfl, root⟩
    · rw [Store.root?_setRoot_other _ _ same] at root
      exact .inl root
  | cons step steps =>
    simp only [Store.put] at put
    split at put
    next =>
      obtain ⟨v, _, eq⟩ := Option.map_eq_some_iff.mp put
      subst t
      by_cases same : r = dest
      · subst r
        rw [Store.root?_setRoot_self] at root
        cases Option.some.inj root
        simp [Held.targets] at targets
      · rw [Store.root?_setRoot_other _ _ same] at root
        exact .inl root
    next =>
      obtain ⟨v, _, eq⟩ := Option.map_eq_some_iff.mp put
      subst t
      by_cases same : r = dest
      · subst r
        rw [Store.root?_setRoot_self] at root
        cases Option.some.inj root
        simp [Held.targets] at targets
      · rw [Store.root?_setRoot_other _ _ same] at root
        exact .inl root
    next => contradiction

variable {P : Type}

theorem RowAdvance.reference_origin {reach : StrandReach} {row next : Row P} {s t : Store}
    {a : Access} {added : List RowEvent}
    (step : RowAdvance reach row s a added next t)
    (claims : ∀ a value, RowEvent.access a value ∈ added → a.claim = true →
      (value.bind Held.targets).isNone = true)
    {r : Root} {held : Held} {ts : List Place} (hr : t.root? r = some held)
    (ht : held.targets = some ts) :
    s.root? r = some held ∨ RowEvent.refBind r ts held.support ∈ added := by
  cases step with
  | read => exact .inl hr
  | consume _ _ _ put =>
    rcases reference_after_put put hr ht with prior | ⟨_, eq⟩
    · exact .inl prior
    · cases eq
  | write _ _ put =>
    rcases reference_after_put put hr ht with prior | ⟨place, eq⟩
    · exact .inl prior
    · cases eq
      exact .inr (by simp [RowEvent.ofWrite, place, ht])
  | @claim p u k s a old value t ha hd hg hu hp =>
    cases value with
    | none =>
      cases hp
      exact .inl hr
    | some new =>
      rcases reference_after_put hp hr ht with prior | ⟨_, eq⟩
      · exact .inl prior
      · cases eq
        have hclaim : a.claim = true := by rw [ha]
        have hnone := claims a (some held) List.mem_cons_self hclaim
        simp [ht] at hnone

theorem RowPrefix.reference_origin {reach : StrandReach} {start row : Row P} {initial s : Store}
    {prior : List RowEvent} (path : RowPrefix reach start initial row s prior)
    (claims : ∀ a value, RowEvent.access a value ∈ prior → a.claim = true →
      (value.bind Held.targets).isNone = true)
    {r : Root} {held : Held} {ts : List Place} (hr : s.root? r = some held)
    (ht : held.targets = some ts) :
    initial.root? r = some held ∨ RowEvent.refBind r ts held.support ∈ prior := by
  induction path with
  | entry => exact .inl hr
  | step prev step ih =>
    rcases step.reference_origin (fun a value h => claims a value (List.mem_append.mpr (.inr h))) hr ht with before | here
    · rcases ih (fun a value h => claims a value (List.mem_append.mpr (.inl h))) before with entry | early
      · exact .inl entry
      · exact .inr (List.mem_append.mpr (.inl early))
    · exact .inr (List.mem_append.mpr (.inr here))

end StoreOrigin

section CapturePositions

variable {Ty : Type} [DecidableEq Ty]

/-- A capture batch runs every selection against the same incoming
capture state. The batch is appended in write order when read forward. -/
private theorem captureEvent_batch (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (s : CaptureState Ty) (e : Ev Ty) :
    ∃ batch : List (RefCapture Ty),
      (captureEvent c val act before s e).rev.reverse = s.rev.reverse ++ batch ∧
      batch.length = e.boundRefs.length ∧
      ∀ (i : Nat) (x : String), e.boundRefs[i]? = some x →
        ∃ b, batch[i]? = some b ∧ b.name = x ∧
          b.formed = captureSelection c val act s
            (if e.boundRefs.isEmpty then none else before s.accesses) e x ∧
          b.selectors = captureSelectors c val act s
            (if e.boundRefs.isEmpty then none else before s.accesses) e x := by
  let after := (evStep c s.input e).1
  let snapshot := if e.boundRefs.isEmpty then none else before s.accesses
  let batch := e.boundRefs.map fun x =>
    (⟨x, ((after.holders.find? (·.name == x)).map (·.targets)).getD [],
      captureSelection c val act s snapshot e x, captureSelectors c val act s snapshot e x⟩ : RefCapture Ty)
  refine ⟨batch, by simp [captureEvent, batch, after, snapshot, List.reverse_append], by simp [batch], ?_⟩
  intro i x hi
  simp [batch, snapshot, hi]

private theorem captureFold_extends (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (s : CaptureState Ty) (es : List (Ev Ty)) :
    s.rev.reverse <+: (es.foldl (captureEvent c val act before) s).rev.reverse := by
  induction es generalizing s with
  | nil => exact ⟨[], by simp⟩
  | cons e es ih =>
    obtain ⟨batch, he, _⟩ := captureEvent_batch c val act before s e
    obtain ⟨extras, later⟩ := ih (captureEvent c val act before s e)
    exact ⟨batch ++ extras, by simpa only [List.foldl_cons, he, List.append_assoc] using later⟩

variable {C P : Type} [Code C P]

private theorem RowRun.capture_at_binding (d : RowRun C P Ty) {pre post : List (Ev Ty)}
    {e : Ev Ty} {i : Nat} {name : String}
    (he : d.node.evs = pre ++ e :: post) (hi : e.boundRefs[i]? = some name) :
    ∃ (b : RefCapture Ty), (nodeCaptures d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input d.node.evs)[(pre.flatMap Ev.boundRefs).length + i]? = some b ∧
      b.name = name ∧ b.formed = captureSelection d.context (d.R.val d.m d.f) d.f.act
        (d.captures pre) (d.snapshot (d.captures pre).accesses) e name ∧
      b.selectors = captureSelectors d.context (d.R.val d.m d.f) d.f.act
        (d.captures pre) (d.snapshot (d.captures pre).accesses) e name := by
  let val := d.R.val d.m d.f
  let incoming := d.captures pre
  let captured := captureEvent d.context val d.f.act d.snapshot incoming e
  obtain ⟨batch, happend, _, get⟩ := captureEvent_batch d.context val d.f.act d.snapshot incoming e
  obtain ⟨b, hb, hn, hf, hk⟩ := get i name hi
  obtain ⟨extra, hrest⟩ := captureFold_extends d.context val d.f.act d.snapshot captured post
  have haveBinder : e.boundRefs.isEmpty = false := by
    cases h : e.boundRefs with
    | nil => simp [h] at hi
    | cons => rfl
  have beforeCount : incoming.rev.reverse.length = (pre.flatMap Ev.boundRefs).length := by
    simpa [incoming, RowRun.captures, nodeCaptures] using
      congrArg List.length (nodeCaptures_names d.context val d.f.act d.snapshot d.input pre)
  refine ⟨b, ?_, hn, by simpa [haveBinder, val, incoming] using hf,
    by simpa [haveBinder, val, incoming] using hk⟩
  rw [he]
  simp only [nodeCaptures, capturesThrough, List.foldl_append, List.foldl_cons]
  change ((post.foldl (captureEvent d.context val d.f.act d.snapshot) captured).rev.reverse)[(pre.flatMap Ev.boundRefs).length + i]? = some b
  rw [← hrest, happend, List.append_assoc, ← beforeCount, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hb).1)]
  exact hb

end CapturePositions

section SourcePositions

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

private theorem RowRun.designated_append (d : RowRun C P Ty)
    (start first rest : List (Ev Ty)) :
    d.designatedBindings start (first ++ rest) =
      d.designatedBindings start first ++ d.designatedBindings (start ++ first) rest := by
  induction first generalizing start with
  | nil => simp [RowRun.designatedBindings]
  | cons e first ih =>
    simp only [List.cons_append, RowRun.designatedBindings]
    rw [ih, List.append_assoc]
    simp [List.append_assoc]

private theorem zipIdx_at {α : Type} {xs : List α} {i n : Nat} {x : α}
    (h : xs[i]? = some x) : (xs.zipIdx n)[i]? = some (x, n + i) := by
  induction xs generalizing n i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      have eq : y = x := by simpa using h
      simp [List.zipIdx_cons, eq]
    | succ i =>
      simpa [List.zipIdx_cons, Nat.add_assoc, Nat.add_comm 1 i] using
        ih (n := n + 1) (i := i) (by simpa using h)

private theorem RowRun.designated_at (d : RowRun C P Ty) {pre post : List (Ev Ty)}
    {e : Ev Ty} {i : Nat} {x : String}
    (he : d.node.evs = pre ++ e :: post) (hi : e.boundRefs[i]? = some x) :
    (d.designatedBindings [] d.node.evs)[(pre.flatMap Ev.boundRefs).length + i]? =
      some (x, (d.captures (pre ++ [e])).accesses - e.boundRefs.length + i) := by
  have len := congrArg List.length (d.designated_names [] pre)
  simp only [List.length_map] at len
  rw [he, d.designated_append, List.nil_append, ← len, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, RowRun.designatedBindings,
    List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp hi).1)]
  exact zipIdx_at hi

omit [DecidableEq Ty] in
private theorem capture_snapshot {c : Ctx Ty} {val : Valuation} {act : ActId} {s : CaptureState Ty}
    {snap : Option Store} {e : Ev Ty} {x : String} {now : Store} {sel : Sel}
    {reads : List (Nat × Place)}
    (h : captureSelection c val act s snap e x = some (now, sel, reads)) : snap = some now := by
  unfold captureSelection at h
  cases snap with
  | none => simp at h
  | some entry =>
    change (do
      let p ← e.formedPlace c x
      let v ← resolveFormation c val entry act s.refs p
      let r ← formationReads c val act s entry e p
      pure (entry, v, r)) = some (now, sel, reads) at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact congrArg (fun p : Store × Sel × List (Nat × Place) => some p.1) (Option.some.inj h)

private theorem RowRun.source_at_designated (d : RowRun C P Ty)
    (aligned : (bindingOccurrences d.otherBinding 0 d.events).map Prod.fst =
      (d.designatedBindings [] d.node.evs).map Prod.snd)
    {pre post : List (Ev Ty)} {e : Ev Ty} {i : Nat} {x : String}
    (he : d.node.evs = pre ++ e :: post) (hi : e.boundRefs[i]? = some x) :
    ∃ (w : RowAccess d) (ts : List Place) (base : RefSupport), w.sourceAt pre e i x ts base := by
  obtain ⟨b, atCapture, name, formed, selectors⟩ := d.capture_at_binding he hi
  let k := (pre.flatMap Ev.boundRefs).length + i
  obtain ⟨ts, base, atRecord, matched⟩ := d.source_of_match.2 k b atCapture
  obtain ⟨s, sel, reads, hf, selection⟩ := capture_of_match matched
  rw [← occurrences_records d.otherBinding 0 d.events, name, List.getElem?_map] at atRecord
  obtain ⟨pair, get, eq⟩ := Option.map_eq_some_iff.mp atRecord
  have index : pair.1 = (d.captures (pre ++ [e])).accesses - e.boundRefs.length + i := by
    have equal := congrArg (fun xs : List Nat => xs[k]?) aligned
    have atDesignated := d.designated_at he hi
    change (d.designatedBindings [] d.node.evs)[k]? = _ at atDesignated
    simp only [List.getElem?_map, get, atDesignated, Option.map_some, Option.some.injEq] at equal
    exact equal
  have mem := List.mem_of_getElem? get
  have hp : (pair.1, pair.2) = pair := by cases pair <;> rfl
  rw [← hp, eq] at mem
  obtain ⟨w, hw, record⟩ := d.source_occurrence mem
  have capture := formed.symm.trans hf
  exact ⟨w, ts, base, d.binding_start_le he, hw.trans index, record, s, sel, reads,
    capture_snapshot capture, by simpa [capture_snapshot capture] using capture, selection,
    (selectors_of_match matched).trans (selectors.trans (by rw [capture_snapshot capture]))⟩

end SourcePositions

section DirectWrites

variable {Ty : Type}

private def directWrites (xs : List (SAccess Ty)) : List (SAccess Ty) :=
  xs.filter fun sa => sa.kind == .write && sa.place.isNone

private theorem direct_append (xs ys : List (SAccess Ty)) :
    directWrites (xs ++ ys) = directWrites xs ++ directWrites ys := List.filter_append _ _

private theorem direct_flatMap {α : Type} (xs : List α) (f : α → List (SAccess Ty)) :
    directWrites (xs.flatMap f) = xs.flatMap (fun x => directWrites (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, direct_append, ih, List.flatMap_cons]

private theorem direct_batch (xs : List String) :
    directWrites (xs.map (bindingWrite (Ty := Ty))) = xs.map bindingWrite := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [directWrites, bindingWrite] at ih ⊢

private theorem direct_resolve (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    directWrites (resolveAccesses kw c a p) = [] :=
  List.filter_eq_nil_iff.mpr fun _ h => by rw [resolveAccesses_read h]; simp

private theorem direct_valueRead (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : directWrites (valueRead kw c a p) = [] :=
  List.filter_eq_nil_iff.mpr fun _ h => by rw [valueRead_read h]; simp

private theorem direct_leaf (c : Ctx Ty) (a : AState Ty) (l : Leaf Ty) :
    directWrites (leafAccesses kw c a l) = [] := by
  cases l with
  | lit => rfl
  | use p mode =>
    cases mode <;> simp only [leafAccesses, direct_append, direct_resolve, direct_valueRead, List.nil_append] <;> rfl

private theorem direct_leaves (c : Ctx Ty) (a : AState Ty) (ls : List (Leaf Ty)) :
    directWrites (ls.flatMap (leafAccesses kw c a)) = [] := by
  rw [direct_flatMap]
  exact List.flatMap_eq_nil_iff.mpr fun l _ => direct_leaf c a l

private theorem direct_args (c : Ctx Ty) (a : AState Ty) (args : List (Arg Ty)) :
    directWrites (args.flatMap fun
      | .own l => leafAccesses kw c a l
      | .ref p => resolveAccesses kw c a p) = [] := by
  rw [direct_flatMap]
  apply List.flatMap_eq_nil_iff.mpr
  rintro (l | p) _
  · exact direct_leaf c a l
  · exact direct_resolve c a p

private inductive DirectName (e : Ev Ty) (k : Nat) : String → Prop where
  | value {x} : x ∈ e.valueWrites → DirectName e k x
  | source {x} : x ∈ e.boundRefs → DirectName e k x
  | old : DirectName e k (tempName "old" k)
  | argument (i : Nat) : DirectName e k (tempName "arg" i)
  | cover (i : Nat) : DirectName e k (coverName k i)
  | atomic {x p g} : e = .atomicBegin x p g → DirectName e k x

private theorem direct_bindings {e : Ev Ty} {k : Nat} (names : List String)
    (allowed : ∀ x ∈ names, DirectName e k x)
    {sa : SAccess Ty} (h : sa ∈ names.map bindingWrite) :
    ∃ x, sa = bindingWrite x ∧ DirectName e k x := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨x, rfl, allowed x hx⟩

variable [DecidableEq Ty]

private theorem event_direct_name (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty)
    (ordinary : e.isTransfer = false) {sa : SAccess Ty}
    (h : sa ∈ directWrites (evAccesses kw c a k e)) :
    ∃ x, sa = bindingWrite x ∧ DirectName e k x := by
  cases e with
  | init x src =>
    rw [evAccesses, direct_append, direct_leaves, List.nil_append] at h
    exact ⟨x, List.mem_singleton.mp h, .value (by simp [Ev.valueWrites])⟩
  | assign p src =>
    simp only [evAccesses, direct_append, direct_leaves, direct_resolve, List.nil_append,
      show directWrites [⟨.write, _, false, some p, none⟩] = [] from rfl, List.append_nil] at h
    split at h
    · simp [directWrites] at h
      exact ⟨_, h, .old⟩
    · simp [directWrites] at h
  | formRef x p =>
    rw [evAccesses, direct_append, direct_resolve, List.nil_append] at h
    exact ⟨x, List.mem_singleton.mp h, .source (by simp [Ev.boundRefs])⟩
  | formRange x p lo hi =>
    simp only [evAccesses] at h
    split at h
    · rw [direct_append, direct_resolve, List.nil_append] at h
      exact ⟨x, List.mem_singleton.mp h, .source (by simp [Ev.boundRefs])⟩
    · simp [directWrites] at h
  | formEntries x m keys i =>
    have eq : directWrites (evAccesses kw c a k (.formEntries x m keys i)) = [bindingWrite x] := by
      rw [evAccesses, direct_append, direct_append, direct_resolve, direct_resolve]
      rfl
    rw [eq] at h
    exact ⟨x, List.mem_singleton.mp h, .source (by simp [Ev.boundRefs])⟩
  | selectRef p v bs =>
    have eq : directWrites (evAccesses kw c a k (.selectRef p v bs)) = (bs.map Prod.fst).map bindingWrite := by
      simp only [evAccesses, direct_append, direct_resolve, List.nil_append]
      rw [← direct_batch (bs.map Prod.fst)]
      simp [List.map_map, Function.comp_def, bindingWrite]
    rw [eq] at h
    exact direct_bindings _ (fun x hx => .source (by simpa [Ev.boundRefs] using hx)) h
  | select l v bs cov | destructure l bs cov =>
    simp only [evAccesses, direct_append, direct_leaf, List.nil_append] at h
    rcases List.mem_append.mp h with bind | rest
    · have eq : (bs.map Prod.fst).map (bindingWrite (Ty := Ty)) =
          bs.map (fun (x, _) => ⟨.write, [bindingLoc x], false, none, none⟩) := by
        simp [List.map_map, Function.comp_def, bindingWrite]
      rw [← eq, direct_batch] at bind
      have hbs := bind
      exact direct_bindings _ (fun x hx => .value (by simpa [Ev.valueWrites] using hx)) hbs
    · split at rest
      · have eq : (cov.map (coverName k)).map (bindingWrite (Ty := Ty)) =
            cov.map (fun i => ⟨.write, [bindingLoc (coverName k i)], false, none, none⟩) := by
          simp [List.map_map, Function.comp_def, bindingWrite]
        rw [← eq, direct_batch] at rest
        have hcov := rest
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hcov
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact ⟨_, rfl, .cover i⟩
      · simp [directWrites] at rest
  | call f args writes dest tail =>
    rw [evAccesses, direct_append] at h
    erw [direct_args c a args, List.nil_append] at h
    split at h
    · have eq : ((List.range args.length).map (tempName "arg")).map (bindingWrite (Ty := Ty)) =
          (List.range args.length).map (fun i => ⟨.write, [bindingLoc (tempName "arg" i)], false, none, none⟩) := by
        simp [List.map_map, Function.comp_def, bindingWrite]
      rw [← eq, direct_batch] at h
      have hargs := h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hargs
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨_, rfl, .argument i⟩
    · simp [directWrites] at h
  | pop p x =>
    rw [evAccesses, direct_append, direct_resolve, List.nil_append] at h
    simp [directWrites, wordRead] at h
    exact ⟨x, h, .value (by simp [Ev.valueWrites])⟩
  | atomicBegin x p g =>
    rw [evAccesses, direct_append, direct_resolve, List.nil_append] at h
    exact ⟨x, List.mem_singleton.mp h, .atomic rfl⟩
  | update p f args writes =>
    rw [evAccesses, direct_append, direct_append, direct_resolve, List.nil_append] at h
    erw [direct_args c a args, List.append_nil] at h
    simp [directWrites] at h
  | transfer => simp [Ev.isTransfer] at ordinary
  | close x y => exact ⟨x, List.mem_singleton.mp h, .value (by simp [Ev.valueWrites])⟩
  | _ =>
    simp only [evAccesses, direct_append, direct_resolve, direct_valueRead, direct_leaves,
      List.nil_append] at h
    simp [directWrites] at h
    all_goals first | contradiction | split at h <;> simp [directWrites] at h

end DirectWrites

section WrittenPlaces

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

private theorem RowRun.source_decl (d : RowRun C P Ty) {x : String}
    (hx : x ∈ d.node.evs.flatMap Ev.boundRefs) : ∃ t, d.b.decl? x = some (t, .ref) := by
  obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hx
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole he)).1
  cases e with
  | formRef y p =>
    have eq : x = y := by simpa [Ev.boundRefs] using hm
    subst y
    simp only [evTyped] at typed
    split at typed
    · exact ⟨_, ‹_›⟩
    · contradiction
  | formRange y p lo hi =>
    have eq : x = y := by simpa [Ev.boundRefs] using hm
    subst y
    simp only [evTyped] at typed
    split at typed
    · exact ⟨_, ‹_›⟩
    · contradiction
  | selectRef p v bs =>
    obtain ⟨⟨y, i⟩, hb, eq⟩ := List.mem_map.mp hm
    change y = x at eq
    subst y
    simp only [evTyped, Bool.and_eq_true] at typed
    have picks := typed.2
    split at picks
    · try simp only [Bool.and_eq_true] at picks
      have hit := List.all_eq_true.mp picks.2 (x, i) hb
      split at hit
      · exact ⟨_, ‹_›⟩
      · contradiction
    · contradiction
  | formEntries y m keys i =>
    have eq : x = y := by simpa [Ev.boundRefs] using hm
    subst y
    simp only [evTyped] at typed
    split at typed
    · exact ⟨_, ‹_›⟩
    · contradiction
  | _ => simp [Ev.boundRefs] at hm

private theorem RowRun.source_untyped_root (d : RowRun C P Ty) {s : Store} {x : String}
    (hx : x ∈ d.node.evs.flatMap Ev.boundRefs) :
    d.R.rootTy d.st.frames s (.binding d.f.act x) = none := by
  obtain ⟨t, hd⟩ := d.source_decl hx
  obtain ⟨rest, frames⟩ := d.running.2.2.2.2.2
  simp [Realized.rootTy, stackRootTy, frames, d.point, d.body, hd]

private theorem fold_measure_deep {tc : TypeCells Ty} {val : Valuation} {s : Store}
    {rt : Root → Option Ty} {ss : List (StepR Ty)} {n : Nat} {start : Option Sel} {sel : Sel}
    (last : ss.getLast? = some (.measure n))
    (run : ss.foldl (fun o a => o.bind fun z => RowEdit.freshStep tc val s rt z a) start = some sel) :
    ∀ q ∈ sel.places, q.path ≠ [] := by
  induction ss generalizing start with
  | nil => simp at last
  | cons a ss ih =>
    cases ss with
    | nil =>
      have eq : a = .measure n := by simpa using last
      subst a
      cases start with
      | none => simp at run
      | some z =>
        change RowEdit.freshStep tc val s rt z (.measure n) = some sel at run
        unfold RowEdit.freshStep formationStep at run
        split at run <;> try contradiction
        split at run <;> try contradiction
        cases z with
        | elems b es =>
          simp only [selStep] at run
          split at run
          · obtain rfl := Option.some.inj run
            simp [Sel.places, Place.below]
          · cases run
        | one p =>
          obtain rfl : .one (p.below [n]) = sel := by simpa [selStep] using run
          simp [Sel.places, Place.below]
    | cons b ss =>
      exact ih (by simpa using last) run

private theorem fresh_measure_deep {c : Ctx Ty} {val : Valuation} {entry now : Store}
    {rt : Root → Option Ty} {act : ActId} {refs : List (String × Option Sel)}
    {p : RPlace Ty} {sel : Sel} {n : Nat}
    (last : p.steps.getLast? = some (.measure n))
    (run : RowEdit.fresh c val entry now rt act refs p = some sel) :
    ∀ q ∈ sel.places, q.path ≠ [] := by
  unfold RowEdit.fresh resolvePlaceWith at run
  split at run
  · rename_i name rest hr hs
    split at run
    · have ht : rest.getLast? = some (.measure n) := by
        cases rest <;> simp_all
      exact fold_measure_deep ht run
    · exact fold_measure_deep last run
  · exact fold_measure_deep last run

private theorem RowAccess.no_untyped_place_write {d : RowRun C P Ty} (w : RowAccess d)
    {sa : SAccess Ty} {p : RPlace Ty} {x : String} (hs : w.operandAt sa)
    (hp : sa.place = some p) (kind : w.access.kind = .write)
    (root : d.R.rootTy d.st.frames w.before (.binding d.f.act x) = none) :
    w.access.place ≠ Place.binding d.f.act x := by
  rintro eq
  obtain ⟨sel, _, mem, run, typed⟩ := hs p hp
  have notRead : (w.access.kind == .read) = false := by rw [kind]; rfl
  simp only [RowEdit.editTyped, notRead, Bool.false_eq_true, ite_false] at typed
  split at typed
  · rename_i i last
    have deep := fresh_measure_deep last run w.access.place mem
    simp [eq, Place.binding] at deep
  · have none_ : d.typesAfter w.before w.prior p (.binding d.f.act x) = none :=
      (d.typesAfter_of (r := .binding d.f.act x) rfl).trans root
    simp [RowEdit.addressTy, eq, Place.binding, none_] at typed

end WrittenPlaces

section ActualPositions

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

private theorem RowRun.source_name_of_occurrence (d : RowRun C P Ty)
    {n : Nat} {ev : RowEvent} (hm : (n, ev) ∈ bindingOccurrences d.otherBinding 0 d.events) :
    ∃ x ts base, ev = .refBind (.binding d.f.act x) ts base ∧ x ∈ d.node.evs.flatMap Ev.boundRefs := by
  have mr := List.mem_map_of_mem (f := Prod.snd) hm
  rw [occurrences_records] at mr
  obtain ⟨mem, source⟩ := List.mem_filter.mp mr
  cases ev with
  | access => simp [sourceRecord] at source
  | refBind root ts base =>
    have h := d.records
    rcases matchRefRecords_origin (transfer := d.otherBinding) h.2 mem with hit | other
    · obtain ⟨b, hb, eq, _⟩ := hit
      refine ⟨b.name, ts, base, by rw [eq], ?_⟩
      rw [← nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input]
      exact List.mem_map_of_mem (f := RefCapture.name) hb
    · simp [sourceRecord, other] at source

theorem RowRun.source_name_written (d : RowRun C P Ty) {x : String}
    (hx : x ∈ d.node.evs.flatMap Ev.boundRefs) : machineName x = false := by
  rw [← nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input] at hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  exact d.source_binding_written hb

theorem RowRun.atomic_only (d : RowRun C P Ty) {x : String}
    {p : RPlace Ty} {g : List (RPlace Ty)} (h : Ev.atomicBegin x p g ∈ d.node.evs) :
    d.node.evs = [.atomicBegin x p g] := by
  have alone : d.node.evs.any Ev.standsAlone = true := List.any_eq_true.mpr ⟨_, h, rfl⟩
  have hf := d.binding_formed
  simp only [nodeFormed, Bool.and_eq_true, alone, Bool.not_true, Bool.false_or, beq_iff_eq] at hf
  obtain ⟨ev, he⟩ := List.length_eq_one_iff.mp hf.1.1.2
  have eq : Ev.atomicBegin x p g = ev := by simpa [he] using h
  exact he.trans (congrArg (fun e => [e]) eq.symm)

/-- Every source formation and every atomic begin records its binding,
including a binding whose target is unchanged [REF-1, SHARE-2]. -/
theorem RowRun.binds_of_refWrites (d : RowRun C P Ty) {x : String}
    (hx : x ∈ d.node.evs.flatMap refWrites) : BindsRoot (.binding d.f.act x) d.events := by
  obtain ⟨e, he, write⟩ := List.mem_flatMap.mp hx
  unfold refWrites at write
  rcases List.mem_append.mp write with source | atomic
  · have name : x ∈ d.node.evs.flatMap Ev.boundRefs := List.mem_flatMap.mpr ⟨e, he, source⟩
    rw [← nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input] at name
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp name
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
    obtain ⟨ts, base, hit, _⟩ := d.source_of_match.2 i b hi
    exact ⟨ts, base, (List.mem_filter.mp (List.mem_of_getElem? hit)).1⟩
  · cases e
    case atomicBegin y p g =>
      have eq : x = y := List.mem_singleton.mp atomic
      subst y
      have recorded := d.records.1
      simp only [d.atomic_only he, atomicBindingRecorded] at recorded
      obtain ⟨ev, mem, hit⟩ := List.any_eq_true.mp recorded
      cases ev with
      | access => contradiction
      | refBind r ts base =>
        change atomicBindMatches d.f.act [.atomicBegin x p g] r ts base = true at hit
        obtain ⟨z, q, gs, last, root⟩ := atomicBindMatches_root hit
        change some (Ev.atomicBegin x p g) = some (.atomicBegin z q gs) at last
        cases last
        subst r
        exact ⟨ts, base, mem⟩
    all_goals simp at atomic

private theorem temp_machine (kind : String) (i : Nat) : machineName (tempName kind i) = true := by
  apply Bool.or_eq_true_iff.mpr
  left
  rw [String.startsWith_string_iff]
  refine ⟨(kind ++ toString i).toList, ?_⟩
  change "$".toList ++ (kind ++ toString i).toList = (("$" ++ kind) ++ toString i).toList
  simp [String.toList_append]

private theorem RowRun.direct_source (d : RowRun C P Ty) {e : Ev Ty} {k : Nat} {x : String}
    (he : e ∈ d.node.evs) (hx : x ∈ d.node.evs.flatMap Ev.boundRefs) (direct : DirectName e k x) :
    x ∈ e.boundRefs := by
  have written := d.source_name_written hx
  cases direct with
  | source hm => exact hm
  | value hv =>
    have hf := d.binding_formed
    simp only [nodeFormed, Bool.and_eq_true] at hf
    have own := List.all_eq_true.mp (List.all_eq_true.mp hf.1.1.1.2 e he) x hv
    obtain ⟨t, ht⟩ := d.source_decl hx
    simp [RowRun.context, ctxAt, Body.isOwn, ht] at own
  | old => simp [temp_machine] at written
  | argument => simp [temp_machine] at written
  | cover => simp [coverName, temp_machine] at written
  | atomic eq =>
    rw [eq] at he
    simp [d.atomic_only he, Ev.boundRefs] at hx

private theorem RowAccess.direct_write_name {d : RowRun C P Ty} (w : RowAccess d)
    {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} {x : String}
    (h : w.atEvent pre e sa) (kind : w.access.kind = .write)
    (root : w.access.place = Place.binding d.f.act x) (none : sa.place = none)
    (source : x ∈ d.node.evs.flatMap Ev.boundRefs) :
    sa = bindingWrite x ∧ x ∈ e.boundRefs := by
  obtain ⟨post, left, right, he, access, ordinal⟩ := h
  have here : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e := by simp [access]
  have event : e ∈ d.node.evs := by simp [he]
  have ord : e.isTransfer = false := by
    have no := List.any_eq_false.mp d.ordinary e event
    simpa using no
  have matched : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store w.before d.f.act
      d.ctl.pendingDest w.access sa = true := (w.positions.2 pre e sa ⟨post, left, right, he, access, ordinal⟩).2.1
  have write : sa.kind = .write := by
    simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matched
    exact matched.1.1.1.symm.trans kind
  have mem : sa ∈ directWrites (evAccesses d.widths d.context (d.captures pre).input pre.length e) :=
    List.mem_filter.mpr ⟨here, by simp [write, none]⟩
  obtain ⟨y, rfl, direct⟩ := event_direct_name d.context (d.captures pre).input pre.length e ord mem
  have eq : x = y := by
    simp [accessMatches, bindingWrite, bindingLoc, concretizesB, concretize, rootSel,
      formationStore, Sel.places, root, Place.binding] at matched
    exact matched.2.1
  subst y
  exact ⟨rfl, d.direct_source event source direct⟩

private theorem bound_batch_after_reads (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty)
    {name : String} (hne : name ∈ e.boundRefs)
    (typed : ∀ base lo hi x, e = .formRange x base lo hi →
      (c.body.placeTy c.tc base).isSome = true) :
    ∃ lead : List (SAccess Ty),
      evAccesses kw c a k e = lead ++ e.boundRefs.map bindingWrite ∧ directWrites lead = [] := by
  cases e with
  | formRef x p => exact ⟨_, rfl, direct_resolve c a p⟩
  | formRange x p lo hi =>
    have ht := typed p lo hi x rfl
    cases h : c.body.placeTy c.tc p with
    | none => simp [h] at ht
    | some t =>
      exact ⟨_, by simp [evAccesses, h, Ev.boundRefs, bindingWrite],
        direct_resolve (kw := kw) c a (p.extend [.range t lo hi])⟩
  | selectRef p v bs =>
    exact ⟨_, by simp [evAccesses, Ev.boundRefs, List.map_map, Function.comp_def, bindingWrite],
      direct_resolve (kw := kw) c a p⟩
  | formEntries x m keys i =>
    refine ⟨resolveAccesses kw c a m ++ resolveAccesses kw c a keys ++ [⟨.read, resolve a keys, false, some keys, none⟩],
      by simp [evAccesses, Ev.boundRefs, bindingWrite], ?_⟩
    rw [direct_append, direct_append, direct_resolve, direct_resolve]
    rfl
  | _ => simp [Ev.boundRefs] at hne

omit [DecidableEq Ty] in
private theorem binding_write_inj {x y : String} :
    bindingWrite (Ty := Ty) x = bindingWrite y → x = y := by
  simp [bindingWrite, bindingLoc, Loc.path.injEq, RPlace.mk.injEq]

private theorem RowRun.source_ordinal (d : RowRun C P Ty)
    {n : Nat} {ev : RowEvent} (hm : (n, ev) ∈ bindingOccurrences d.otherBinding 0 d.events) :
    ∃ x, (x, n) ∈ d.designatedBindings [] d.node.evs := by
  obtain ⟨x, ts, base, rfl, source⟩ := d.source_name_of_occurrence hm
  obtain ⟨w, ordinal, hw⟩ := d.source_occurrence hm
  obtain ⟨write, root, _⟩ := w.advance.binding_write hw
  have place : w.access.place = Place.binding d.f.act x := root
  obtain ⟨pre, e, sa, atEvent⟩ := w.positions.1
  have absent : sa.place = none := by
    cases h : sa.place with
    | none => rfl
    | some p =>
      exact (w.no_untyped_place_write (w.positions.2 pre e sa atEvent).2.2.2 h write
        (d.source_untyped_root source) place).elim
  obtain ⟨kind, binder⟩ := w.direct_write_name atEvent write place absent source
  obtain ⟨post, left, right, he, atWrite, count⟩ := atEvent
  have em : e ∈ d.node.evs := by simp [he]
  have ht := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole em)).1
  obtain ⟨lead, hb, clean⟩ := bound_batch_after_reads
    d.context (d.captures pre).input pre.length e binder (by
      rintro p lo hi y rfl
      change (d.b.placeTy d.R.tc p).isSome = true
      cases h : d.b.placeTy d.R.tc p with
      | none => simp [evTyped, h] at ht
      | some => rfl)
  have get : (lead ++ e.boundRefs.map bindingWrite)[left.length]? = some sa := by
    rw [← hb, atWrite, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have afterLead : lead.length ≤ left.length := by
    by_cases le : lead.length ≤ left.length
    · exact le
    · have lt := Nat.lt_of_not_ge le
      rw [List.getElem?_append_left lt] at get
      have mem : sa ∈ directWrites lead := List.mem_filter.mpr
        ⟨List.mem_of_getElem? get, by simp [kind, bindingWrite]⟩
      simp [clean] at mem
  rw [List.getElem?_append_right afterLead, List.getElem?_map] at get
  obtain ⟨y, hy, eq⟩ := Option.map_eq_some_iff.mp get
  have eqName := binding_write_inj (Ty := Ty) (eq.trans kind)
  subst y
  let i := left.length - lead.length
  have stop : (d.captures (pre ++ [e])).accesses =
      (d.captures pre).accesses + lead.length + e.boundRefs.length := by
    have hi := (d.capturePositions pre).1
    have append : d.captures (pre ++ [e]) =
        captureEvent d.context (d.R.val d.m d.f) d.f.act d.snapshot (d.captures pre) e := by
      simp [RowRun.captures, capturesThrough, List.foldl_append]
    rw [append]
    change (d.captures pre).accesses +
      (evAccesses d.widths d.context (d.captures pre).input (d.captures pre).index e).length = _
    rw [hi, hb, List.length_append, List.length_map]
    omega
  refine ⟨x, ?_⟩
  have loc := List.mem_of_getElem? (d.designated_at he (i := i) hy)
  have equal : (d.captures (pre ++ [e])).accesses - e.boundRefs.length + i = n := by
    dsimp only [i]
    omega
  rwa [equal] at loc

theorem RowAccess.same_records {d : RowRun C P Ty} (x y : RowAccess d)
    (ordinal : (RowEvent.accesses x.prior).length = (RowEvent.accesses y.prior).length) :
    x.prior = y.prior ∧ x.added = y.added := by
  have prior := (RowPrefix.same_cut d.f.point x.path y.path ordinal).2
  have count : ∀ w : RowAccess d,
      (RowEvent.accesses (w.prior ++ w.added)).length = (RowEvent.accesses w.prior).length + 1 := by
    intro w
    simp only [RowEvent.accesses, List.filterMap_append, List.length_append]
    change (RowEvent.accesses w.prior).length + (RowEvent.accesses w.added).length = _
    rw [w.advance.one_access]
    rfl
  have after := (RowPrefix.same_cut d.f.point (.step x.path x.advance) (.step y.path y.advance)
    (by rw [count x, count y, ordinal])).2
  exact ⟨prior, List.append_cancel_left (prior ▸ after)⟩

/-- Each source binder of the row has its write, and every other binding record
is a transfer's or an atomic statement's (`RowRun.sourceRecords`). -/
theorem RowRun.source_records (d : RowRun C P Ty) : d.sourceRecords := by
  have aligned := d.source_alignment (fun _ _ hm => d.source_ordinal hm)
  refine ⟨fun pre e post he i x hi => d.source_at_designated aligned he hi, ?_⟩
  intro w r ts base record
  cases other : d.otherBinding r ts base with
  | true =>
    rcases Bool.or_eq_true_iff.mp other with ht | ha
    · exact .inl ht
    · exact .inr (.inl ha)
  | false =>
    have added := (w.advance.binding_write record).2.2
    obtain ⟨tail, all⟩ := own_execRow_extends _ _ _ _ _ _ _ w.rest
    let n := (RowEvent.accesses w.prior).length
    have mem : (n, RowEvent.refBind r ts base) ∈ bindingOccurrences d.otherBinding 0 d.events := by
      rw [all, occurrences_append, occurrences_append, Nat.zero_add, added]
      simp [bindingOccurrences, n, other]
    obtain ⟨x, designated⟩ := d.source_ordinal mem
    obtain ⟨pre, e, post, i, he, hi, hn⟩ := d.designated_case (evs := d.node.evs) (by simp) designated
    obtain ⟨v, ts', base', src⟩ := d.source_at_designated aligned he hi
    have same := w.same_records v (hn.trans src.2.1.symm)
    have recorded := src.2.2.1
    rw [← same.2, added] at recorded
    have eq : Root.binding d.f.act x = r ∧ ts' = ts ∧ base' = base := by simpa using recorded
    obtain ⟨eq, rfl, rfl⟩ := eq
    refine .inr (.inr ⟨pre, e, post, i, x, he, hi, eq.symm,
      src.1, hn, ?_, src.2.2.2⟩)
    rw [eq]
    exact record

end ActualPositions

section CutRecords

variable {P : Type}

/-- A continuation starts at an instruction boundary. Its contribution
to the records is empty, or starts with the new instruction's access. -/
theorem remaining_records (reach : StrandReach) (row : Row P)
    {s final : Store} {prior events : List RowEvent} {ctl : Control P}
    (h : execRow reach row s prior = .ok final events ctl) :
    (events = prior ∧ final = s) ∨ ∃ a value tail, events = prior ++ .access a value :: tail := by
  cases row with
  | finish ctl' =>
    simp only [execRow, RowResult.ok.injEq] at h
    exact .inl ⟨h.2.1.symm, h.1.symm⟩
  | outside => simp [execRow] at h
  | read p k =>
    simp only [execRow] at h
    split at h
    · obtain ⟨tail, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ h
      exact .inr ⟨_, none, tail, by simpa [List.append_assoc] using eq⟩
    · contradiction
  | consume p k mark =>
    simp only [execRow] at h
    split at h
    · obtain ⟨tail, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ h
      exact .inr ⟨_, _, tail, by simpa [List.append_assoc] using eq⟩
    · contradiction
  | write p v next =>
    simp only [execRow] at h
    split at h
    · rename_i t hd put
      obtain ⟨tail, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ h
      have step : RowAdvance reach (.write p v next) s _ _ next t := .write rfl hd put
      obtain ⟨value, rest, starts⟩ := step.starts
      exact .inr ⟨_, value, rest ++ tail, by simpa [starts, List.append_assoc] using eq⟩
    · contradiction
  | claim p u k =>
    simp only [execRow] at h
    split at h <;> (try split at h) <;> (try split at h) <;> first
      | obtain ⟨tail, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ h
        exact .inr ⟨_, _, tail, by simpa [List.append_assoc] using eq⟩
      | contradiction

private theorem occurrence_lower (other : Root → List Place → RefSupport → Bool)
    (rows : List RowEvent) {n : Nat} {p : Nat × RowEvent} (h : p ∈ bindingOccurrences other n rows) :
    n ≤ p.1 + 1 := by
  induction rows generalizing n with
  | nil => simp [bindingOccurrences] at h
  | cons row rows ih =>
    cases row with
    | access => exact Nat.le_trans (Nat.le_succ _) (ih h)
    | refBind r ts base =>
      unfold bindingOccurrences at h
      split at h
      · exact ih h
      · rcases List.mem_cons.mp h with rfl | hm
        · simp only
          omega
        · exact ih hm

private theorem RowPrefix.occurrences_lt {reach : StrandReach} {start row : Row P} {initial s : Store}
    {prior : List RowEvent} (path : RowPrefix reach start initial row s prior)
    (other : Root → List Place → RefSupport → Bool) :
    ∀ p ∈ bindingOccurrences other 0 prior, p.1 < (RowEvent.accesses prior).length := by
  induction path with
  | entry => simp [bindingOccurrences]
  | @step row s acc a added next t path step ih =>
    intro p hp
    rw [occurrences_append, Nat.zero_add] at hp
    have count : (RowEvent.accesses (acc ++ added)).length = (RowEvent.accesses acc).length + 1 := by
      simp only [RowEvent.accesses, List.filterMap_append, List.length_append]
      change (RowEvent.accesses acc).length + (RowEvent.accesses added).length = _
      rw [step.one_access]
      rfl
    rw [count]
    rcases List.mem_append.mp hp with earlier | last
    · exact Nat.lt_succ_of_lt (ih p earlier)
    · rcases step.binding_occurrences other (RowEvent.accesses acc).length with none | ⟨_, _, _, _, one⟩
      · rw [none] at last
        simp at last
      · rw [one, List.mem_singleton] at last
        rw [last]
        exact Nat.lt_succ_self _

variable {C Ty : Type} [Code C P] [DecidableEq Ty]

private theorem RowRun.cut_occurrences (d : RowRun C P Ty) {s : Store} {prior : List RowEvent}
    {row : Row P}
    (path : RowPrefix d.st.reach d.start d.m.store row s prior)
    (rest : execRow d.st.reach row s prior = .ok d.store d.events d.ctl) :
    let n := (RowEvent.accesses prior).length
    (bindingOccurrences d.otherBinding 0 d.events).filter (fun p => p.1 < n) =
      bindingOccurrences d.otherBinding 0 prior := by
  let n := (RowEvent.accesses prior).length
  have keep : (bindingOccurrences d.otherBinding 0 prior).filter (fun p => p.1 < n) =
      bindingOccurrences d.otherBinding 0 prior :=
    List.filter_eq_self.mpr (fun p h => decide_eq_true (path.occurrences_lt d.otherBinding p h))
  rcases remaining_records _ _ rest with ⟨none, _⟩ | ⟨a, value, tail, more⟩
  · simpa [none] using keep
  · have out : (bindingOccurrences d.otherBinding n (.access a value :: tail)).filter
        (fun p => p.1 < n) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      have hl := occurrence_lower d.otherBinding tail (n := n + 1) hp
      have le : n ≤ p.1 := Nat.le_of_succ_le_succ hl
      simp [Nat.not_lt.mpr le]
    change (bindingOccurrences d.otherBinding 0 d.events).filter (fun p => p.1 < n) = _
    rw [more, occurrences_append, Nat.zero_add, List.filter_append, keep, out, List.append_nil]

end CutRecords

section CutLookup

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

private theorem RowRun.designated_cut (d : RowRun C P Ty) {pre tail : List (Ev Ty)}
    (he : d.node.evs = pre ++ tail) :
    (d.designatedBindings [] d.node.evs).filter (fun p => p.2 < (d.captures pre).accesses) =
      d.designatedBindings [] pre := by
  have keep : (d.designatedBindings [] pre).filter (fun p => p.2 < (d.captures pre).accesses) =
      d.designatedBindings [] pre := by
    apply List.filter_eq_self.mpr
    rintro ⟨x, n⟩ hm
    obtain ⟨start, e, rest, i, splitAt, index, ordinal⟩ := d.designated_case (by simp : pre = [] ++ pre) hm
    have he' : d.node.evs = start ++ e :: (rest ++ tail) := by rw [he, splitAt, List.append_assoc, List.cons_append]
    have low := d.binding_start_le he'
    have hi := (List.getElem?_eq_some_iff.mp index).1
    have longer : (d.captures (start ++ [e])).accesses ≤ (d.captures pre).accesses := by
      rw [splitAt, show start ++ e :: rest = (start ++ [e]) ++ rest by simp [List.append_assoc],
        (d.capturePositions ((start ++ [e]) ++ rest)).2.1, (d.capturePositions (start ++ [e])).2.2.2 rest,
        List.length_append, ← (d.capturePositions (start ++ [e])).2.1]
      omega
    exact decide_eq_true (show n < (d.captures pre).accesses by omega)
  have skip : (d.designatedBindings pre tail).filter (fun p => p.2 < (d.captures pre).accesses) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp [Nat.not_lt.mpr ((d.designated_order pre tail he).2 p hp)]
  rw [he, d.designated_append, List.nil_append, List.filter_append, keep, skip, List.append_nil]

private theorem RowRun.source_count_at_cut (d : RowRun C P Ty) {pre : List (Ev Ty)}
    {s : Store} {prior : List RowEvent} (boundary : d.boundary pre s prior) :
    (prior.filter (sourceRecord d.otherBinding)).length = (pre.flatMap Ev.boundRefs).length := by
  obtain ⟨⟨tail, he⟩, count, row, path, rest⟩ := boundary
  have aligned := d.source_alignment (fun _ _ hm => d.source_ordinal hm)
  let n := (RowEvent.accesses prior).length
  have stat : n = (d.captures pre).accesses := count.trans (d.capturePositions pre).2.1.symm
  have cutStatic := d.designated_cut (pre := pre) (tail := tail) he.symm
  rw [← stat] at cutStatic
  have cutActual := d.cut_occurrences path rest
  have eq := congrArg (fun (xs : List Nat) => xs.filter (fun i => i < n)) aligned
  simp only [List.filter_map, Function.comp_def] at eq
  rw [cutActual, cutStatic] at eq
  have records := congrArg List.length (occurrences_records d.otherBinding 0 prior)
  have names := congrArg List.length (d.designated_names [] pre)
  have sizes := congrArg List.length eq
  simp only [List.length_map] at records names sizes
  exact records.symm.trans (sizes.trans names)

variable {α : Type}

omit [DecidableEq Ty] in
/-- What a record of a reference of activation `act` says of it, by `f`. -/
private def recordedEntry (f : List Place → RefSupport → α) (act : ActId) : RowEvent → Option (String × α)
  | .refBind (.binding a x) ts base => if a == act then some (x, f ts base) else none
  | _ => none

/-- The selection a record gives. -/
private def recordedSel (ts : List Place) (base : RefSupport) : Option Sel := recordSel ts base.base

/-- What a record says the reference depends on. -/
private def recordedSelectors (_ : List Place) (base : RefSupport) : List Place := base.selectors

private theorem boundSoFar_entries (act : ActId) (es : List RowEvent) :
    boundSoFar act es = (es.filterMap (recordedEntry recordedSel act)).reverse := by
  induction es with
  | nil => rfl
  | cons ev es ih =>
    change boundSoFar act ([ev] ++ es) = _
    rw [boundSoFar_append, ih]
    have entry : boundSoFar act [ev] = (recordedEntry recordedSel act ev).toList := by
      cases ev with
      | access => rfl
      | refBind r ts base =>
        cases r <;> try rfl
        simp only [boundSoFar, List.foldl_cons, List.foldl_nil, recordedEntry]
        split <;> rfl
    rw [entry]
    cases hr : recordedEntry recordedSel act ev <;> simp [hr]

private theorem boundSelectors_entries (act : ActId) (r : String) (es : List RowEvent) :
    boundSelectors act es r = ((es.filterMap (recordedEntry recordedSelectors act)).reverse).lookup r := by
  induction es with
  | nil => rfl
  | cons ev es ih =>
    have head : boundSelectors act (ev :: es) r = (boundSelectors act es r).or (boundSelectors act [ev] r) := by
      unfold boundSelectors
      rw [List.reverse_cons, List.findSome?_append]
      rfl
    rw [head, ih, List.filterMap_cons]
    cases hr : recordedEntry recordedSelectors act ev with
    | none =>
      have none_ : boundSelectors act [ev] r = none := by
        cases ev with
        | access => rfl
        | refBind q ts base =>
          cases q with
          | binding a x =>
            simp only [recordedEntry] at hr
            split at hr
            · cases hr
            · rename_i other
              simp [boundSelectors, show a ≠ act from fun e => other (beq_iff_eq.mpr e)]
          | _ => rfl
      simp [none_]
    | some e =>
      simp only [List.reverse_cons]
      cases h : ((es.filterMap (recordedEntry recordedSelectors act)).reverse).lookup r with
      | some v =>
        rw [cert_lookup_append_some h]
        exact Option.some_or
      | none =>
        rw [cert_lookup_append_none h, Option.none_or]
        cases ev with
        | access => cases hr
        | refBind q ts base =>
          cases q with
          | binding a x =>
            simp only [recordedEntry] at hr
            split at hr
            · rename_i same
              cases hr
              by_cases hx : x = r
              · subst hx
                simp [boundSelectors, List.lookup, recordedSelectors, beq_iff_eq.mp same]
              · have away : (r == x) = false := by simpa using Ne.symm hx
                simp [boundSelectors, List.lookup, hx, away]
            · cases hr
          | _ => cases hr

private def capturedEntry (g : RefCapture Ty → α) (b : RefCapture Ty) : String × α := (b.name, g b)

/-- The selection a capture resolved. -/
private def capturedSel (b : RefCapture Ty) : Option Sel := b.formed.map fun (_, sel, _) => sel

omit [DecidableEq Ty] in
private theorem selectors_entries (r : String) :
    ∀ l : List (RefCapture Ty),
      (l.find? (·.name == r)).map (·.selectors) = (l.map (capturedEntry RefCapture.selectors)).lookup r
  | [] => rfl
  | b :: l => by
    show Option.map (·.selectors) (match b.name == r with
        | true => some b
        | false => l.find? (·.name == r)) =
      match r == b.name with
      | true => some b.selectors
      | false => (l.map (capturedEntry RefCapture.selectors)).lookup r
    by_cases eq : b.name = r
    · have here : (b.name == r) = true := by simpa using eq
      have there : (r == b.name) = true := by simpa using eq.symm
      rw [here, there] <;> rfl
    · have here : (b.name == r) = false := by simpa using eq
      have there : (r == b.name) = false := by simpa using Ne.symm eq
      rw [here, there] <;> exact selectors_entries r l

/-- What `f` reads of a record is what `g` reads of the capture it matches. -/
private def Agrees (d : RowRun C P Ty) (f : List Place → RefSupport → α) (g : RefCapture Ty → α) : Prop :=
  ∀ (b : RefCapture Ty) (ts : List Place) (base : RefSupport),
    b.matchesRecord d.R.tc (d.R.val d.m d.f) d.m.store d.f.act ts base = true → f ts base = g b

private theorem agrees_sel (d : RowRun C P Ty) : Agrees d recordedSel capturedSel := by
  intro b ts base matched
  obtain ⟨s, sel, reads, hf, hs⟩ := capture_of_match matched
  simp [recordedSel, capturedSel, hf, hs]

private theorem agrees_selectors (d : RowRun C P Ty) : Agrees d recordedSelectors RefCapture.selectors :=
  fun _ _ _ matched => selectors_of_match matched

private theorem RowRun.source_entries (d : RowRun C P Ty) {f : List Place → RefSupport → α}
    {g : RefCapture Ty → α} (agree : Agrees d f g) :
    (d.events.filter (sourceRecord d.otherBinding)).map (recordedEntry f d.f.act) =
      (nodeCaptures d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input d.node.evs).map
        (fun b => some (capturedEntry g b)) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  let bs := nodeCaptures d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input d.node.evs
  change _ = bs[i]?.map _
  cases hb : bs[i]? with
  | none =>
    have hlen := List.getElem?_eq_none_iff.mp hb
    have hnone : (d.events.filter (sourceRecord d.otherBinding))[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [d.source_of_match.1]; exact hlen)
    simp [hnone]
  | some b =>
    obtain ⟨ts, base, hr, matched⟩ := d.source_of_match.2 i b hb
    simp [hr, capturedEntry, recordedEntry, agree b ts base matched]

private theorem RowRun.prefix_source_entries (d : RowRun C P Ty) {pre : List (Ev Ty)}
    {s : Store} {prior : List RowEvent} (boundary : d.boundary pre s prior)
    {f : List Place → RefSupport → α} {g : RefCapture Ty → α} (agree : Agrees d f g) :
    (prior.filter (sourceRecord d.otherBinding)).filterMap (recordedEntry f d.f.act) =
      (nodeCaptures d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input pre).map (capturedEntry g) := by
  have count := d.source_count_at_cut boundary
  obtain ⟨⟨tail, he⟩, _, row, path, rest⟩ := boundary
  obtain ⟨more, hm⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  let val := d.R.val d.m d.f
  let init := d.captures pre
  obtain ⟨extra, hc⟩ := captureFold_extends d.context val d.f.act d.snapshot init tail
  have capture : nodeCaptures d.context val d.f.act d.snapshot d.input d.node.evs =
      nodeCaptures d.context val d.f.act d.snapshot d.input pre ++ extra := by
    rw [← he]
    simpa [nodeCaptures, capturesThrough, List.foldl_append, init, RowRun.captures] using hc.symm
  have nc := congrArg List.length (nodeCaptures_names d.context val d.f.act d.snapshot d.input pre)
  simp only [List.length_map] at nc
  have eq := d.source_entries agree
  rw [capture, hm, List.filter_append, List.map_append, List.map_append] at eq
  have head := congrArg (fun xs => xs.take (pre.flatMap Ev.boundRefs).length) eq
  have lengths : (pre.flatMap Ev.boundRefs).length =
      ((prior.filter (sourceRecord d.otherBinding)).map (recordedEntry f d.f.act)).length := by
    simp [count]
  have lengths' : (pre.flatMap Ev.boundRefs).length =
      ((nodeCaptures d.context val d.f.act d.snapshot d.input pre).map (fun b => some (capturedEntry g b))).length := by
    simp [nc]
  rw [List.take_append_of_le_length (Nat.le_of_eq lengths),
    List.take_append_of_le_length (Nat.le_of_eq lengths')] at head
  have left : ((prior.filter (sourceRecord d.otherBinding)).map (recordedEntry f d.f.act)).take
        (pre.flatMap Ev.boundRefs).length =
      (prior.filter (sourceRecord d.otherBinding)).map (recordedEntry f d.f.act) := by
    rw [lengths, List.take_length]
  have right : ((nodeCaptures d.context val d.f.act d.snapshot d.input pre).map
        (fun b => some (capturedEntry g b))).take (pre.flatMap Ev.boundRefs).length =
      (nodeCaptures d.context val d.f.act d.snapshot d.input pre).map (fun b => some (capturedEntry g b)) := by
    rw [lengths', List.take_length]
  rw [left, right] at head
  have out := congrArg (List.filterMap id) head
  simpa [List.filterMap_map, Function.comp_def] using out

private theorem lookup_filtered_entries (f : List Place → RefSupport → α) (act : ActId) (x : String)
    (other : Root → List Place → RefSupport → Bool)
    (keep : ∀ ts base, other (.binding act x) ts base = false) (prior : List RowEvent) :
    ((prior.filterMap (recordedEntry f act)).reverse).lookup x =
      ((prior.filter (sourceRecord other)).filterMap (recordedEntry f act)).reverse.lookup x := by
  induction prior with
  | nil => rfl
  | cons ev prior ih =>
    have appendEntries (es : List (String × α)) (o : Option (String × α))
        (h : ∀ y, o = some y → x ≠ y.1) :
        List.lookup x (es ++ o.toList) = List.lookup x es := by
      induction es with
      | nil =>
        cases o with
        | none => rfl
        | some y =>
          obtain ⟨name, sel⟩ := y
          have ne : x ≠ name := h (name, sel) rfl
          have miss : (x == name) = false := by simp [ne]
          simp only [Option.toList_some, List.nil_append, List.lookup, miss]
      | cons y es ih =>
        obtain ⟨name, sel⟩ := y
        by_cases eq : x = name <;> simp [List.lookup, eq, ih]
    cases kept : sourceRecord other ev
    · have skip : ∀ y, recordedEntry f act ev = some y → x ≠ y.1 := by
        intro y eq same
        cases ev with
        | access => simp [recordedEntry] at eq
        | refBind r ts base =>
          cases r <;> simp only [recordedEntry] at eq <;> try contradiction
          split at eq
          · rename_i yes
            have aa := beq_iff_eq.mp yes
            subst_vars
            cases eq
            subst_vars
            simp [sourceRecord, keep] at kept
          · contradiction
      simp only [List.filter_cons, kept, Bool.false_eq_true, ite_false]
      cases entry : recordedEntry f act ev with
      | none => simpa [entry] using ih
      | some y =>
        simp only [List.filterMap_cons, entry, List.reverse_cons]
        exact (appendEntries (prior.filterMap (recordedEntry f act)).reverse (some y)
          (by intro z hz; exact skip z (entry.trans hz))).trans ih
    · simp only [List.filter_cons, kept, ite_true]
      cases entry : recordedEntry f act ev with
      | none => simpa [entry] using ih
      | some y =>
        simp only [List.filterMap_cons, entry, List.reverse_cons]
        cases h : ((prior.filterMap (recordedEntry f act)).reverse).lookup x with
        | none => rw [cert_lookup_append_none h, cert_lookup_append_none (ih.symm.trans h)]
        | some sel => rw [cert_lookup_append_some h, cert_lookup_append_some (ih.symm.trans h)]

private theorem RowRun.lookup_captured (d : RowRun C P Ty) {pre : List (Ev Ty)} {s : Store}
    {prior : List RowEvent} (h : d.boundary pre s prior) {x : String}
    (notAtomic : ∀ r ts base, atomicBindMatches d.f.act d.node.evs r ts base = false) (hx : machineName x = false) :
    (boundSoFar d.f.act prior).lookup x = (d.captures pre).refs.lookup x := by
  have keep (ts : List Place) (base : RefSupport) : d.otherBinding (.binding d.f.act x) ts base = false := by
    simp [RowRun.otherBinding, d.source_not_transfer hx, notAtomic]
  rw [boundSoFar_entries, lookup_filtered_entries _ _ _ _ keep, d.prefix_source_entries h (agrees_sel d)]
  simp only [List.map_reverse, List.reverse_reverse, nodeCaptures, RowRun.captures, CaptureState.refs]
  rfl

private theorem RowRun.selectors_captured (d : RowRun C P Ty) {pre : List (Ev Ty)} {s : Store}
    {prior : List RowEvent} (h : d.boundary pre s prior) {x : String}
    (notAtomic : ∀ r ts base, atomicBindMatches d.f.act d.node.evs r ts base = false) (hx : machineName x = false) :
    boundSelectors d.f.act prior x = (d.captures pre).selectors x := by
  have keep (ts : List Place) (base : RefSupport) : d.otherBinding (.binding d.f.act x) ts base = false := by
    simp [RowRun.otherBinding, d.source_not_transfer hx, notAtomic]
  rw [boundSelectors_entries, lookup_filtered_entries _ _ _ _ keep, d.prefix_source_entries h (agrees_selectors d),
    CaptureState.selectors, selectors_entries]
  simp only [List.map_reverse, List.reverse_reverse, nodeCaptures, RowRun.captures]

theorem RowRun.written_lookup (d : RowRun C P Ty) {pre : List (Ev Ty)} {s : Store}
    {prior : List RowEvent} (h : d.boundary pre s prior) {x source : String}
    (hs : source ∈ d.node.evs.flatMap Ev.boundRefs) (hx : machineName x = false) :
    (boundSoFar d.f.act prior).lookup x = (d.captures pre).refs.lookup x :=
  d.lookup_captured h (d.source_not_atomic hs) hx

theorem RowRun.written_selectors (d : RowRun C P Ty) {pre : List (Ev Ty)} {s : Store}
    {prior : List RowEvent} (h : d.boundary pre s prior) {x source : String}
    (hs : source ∈ d.node.evs.flatMap Ev.boundRefs) (hx : machineName x = false) :
    boundSelectors d.f.act prior x = (d.captures pre).selectors x :=
  d.selectors_captured h (d.source_not_atomic hs) hx

end CutLookup

section FormationSources

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

theorem RowRun.source_checks (d : RowRun C P Ty) :
    rowSources d.context d.R.prog (d.R.val d.m d.f) d.m.store
      (d.R.rootTy d.st.frames) d.f.act d.snapshot (d.captures []) d.node.evs = true := by
  have checked := d.compared
  simp only [rowCompared, Bool.and_eq_true] at checked
  exact checked.1.2

/-- The source checks of an event use the captures of the exact prefix
that precedes it, including the access count for its first operand. -/
theorem RowRun.event_source_checks (d : RowRun C P Ty) {pre post : List (Ev Ty)}
    {e : Ev Ty} (he : d.node.evs = pre ++ e :: post) :
    eventSources d.context d.R.prog (d.R.val d.m d.f) d.m.store
      (d.R.rootTy d.st.frames) d.f.act d.snapshot (d.captures pre) e = true := by
  have all := d.source_checks
  rw [he] at all
  let cap := captureEvent d.context (d.R.val d.m d.f) d.f.act d.snapshot
  have suffix (es : List (Ev Ty)) (s : CaptureState Ty)
      (h : rowSources d.context d.R.prog (d.R.val d.m d.f) d.m.store
        (d.R.rootTy d.st.frames) d.f.act d.snapshot s (es ++ e :: post) = true) :
      eventSources d.context d.R.prog (d.R.val d.m d.f) d.m.store
        (d.R.rootTy d.st.frames) d.f.act d.snapshot (es.foldl cap s) e = true := by
    induction es generalizing s with
    | nil => exact (Bool.and_eq_true_iff.mp h).1
    | cons hd tl ih =>
      exact ih (cap s hd) (Bool.and_eq_true_iff.mp h).2
  exact suffix pre (d.captures []) all

omit [DecidableEq Ty] in
private theorem formed_name {c : Ctx Ty} {e : Ev Ty} {x : String} {p : RPlace Ty}
    (hp : e.formedPlace c x = some p) {name : String} (root : p.root = .binding name) :
    name ∈ e.names := by
  cases e with
  | formRef x' q =>
    simp only [Ev.formedPlace] at hp
    split at hp
    · cases hp
      simp [Ev.names, root, SRoot.name?]
    · contradiction
  | formRange x' q lo hi =>
    simp only [Ev.formedPlace] at hp
    split at hp
    · obtain ⟨t, _, eq⟩ := Option.map_eq_some_iff.mp hp
      subst p
      simp [RPlace.extend] at root
      simp [Ev.names, root, SRoot.name?]
    · contradiction
  | selectRef q v bs =>
    obtain ⟨y, _, eq⟩ := Option.map_eq_some_iff.mp hp
    subst p
    simp [RPlace.extend] at root
    simp [Ev.names, root, SRoot.name?]
  | formEntries x' q keys i =>
    simp only [Ev.formedPlace] at hp
    split at hp
    · cases hp
      simp [RPlace.extend] at root
      simp [Ev.names, root, SRoot.name?]
    · contradiction
  | _ => cases hp

/-- No name an event of the node writes is the machine's. -/
private theorem RowRun.name_written (d : RowRun C P Ty) {e : Ev Ty} (he : e ∈ d.node.evs)
    {name : String} (mem : name ∈ e.names) : machineName name = false := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have body := List.all_eq_true.mp names d.b (List.mem_of_getElem? d.body)
  have named := (Bool.and_eq_true_iff.mp body).2
  have src : name ∈ d.b.nodes.flatMap (·.evs.flatMap Ev.names) :=
    List.mem_flatMap.mpr ⟨d.whole, List.mem_of_getElem? d.atWhole,
      List.mem_flatMap.mpr ⟨e, d.mem_whole he, mem⟩⟩
  simpa using List.all_eq_true.mp named name (List.mem_append.mpr (.inr src))

theorem RowRun.formed_root_written (d : RowRun C P Ty) {e : Ev Ty} (he : e ∈ d.node.evs)
    {x : String} {p : RPlace Ty} (hp : e.formedPlace d.context x = some p)
    {name : String} (root : p.root = .binding name) :
    machineName name = false :=
  d.name_written he (formed_name hp root)

theorem entry_ne_argument (name : String) (i : Nat) : entryName name ≠ tempName "arg" i := by
  intro eq
  have c := congrArg (fun s : String => s.toList[1]?) eq
  change ("$in" ++ name).toList[1]? = ("$arg" ++ toString i).toList[1]? at c
  simp only [String.toList_append, show "$in".toList = ['$', 'i', 'n'] by decide,
    show "$arg".toList = ['$', 'a', 'r', 'g'] by decide] at c
  cases c

private theorem RowRun.no_entry_binding (d : RowRun C P Ty) {source : String}
    (hs : source ∈ d.node.evs.flatMap Ev.boundRefs) (name : String) (ts : List Place) (base : RefSupport) :
    RowEvent.refBind (.binding d.f.act (entryName name)) ts base ∉ d.events := by
  intro mem
  have h := d.records
  rcases matchRefRecords_origin (transfer := d.otherBinding) h.2 mem with origin | other
  · obtain ⟨b, hb, eq, _⟩ := origin
    have nameEq := (Root.binding.inj eq).2
    have written := d.source_binding_written hb
    rw [← nameEq, Creation.entry_machine] at written
    contradiction
  · simp [RowRun.otherBinding, d.nonargument_not_transfer (entry_ne_argument name),
      d.source_not_atomic hs] at other

/-- Every claim access among the records before a cut records a value
with no targets. -/
theorem RowRun.cut_claims (d : RowRun C P Ty) {pre : List (Ev Ty)} {s : Store}
    {prior : List RowEvent} (boundary : d.boundary pre s prior) :
    ∀ a value, RowEvent.access a value ∈ prior → a.claim = true →
      (value.bind Held.targets).isNone = true := by
  obtain ⟨_, _, row, path, rest⟩ := boundary
  obtain ⟨tail, hm⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  exact fun a value mem => d.claims a value (hm ▸ List.mem_append.mpr (.inl mem))

/-- An entry target's reference at an event boundary of a node that binds a
reference is the one the row started with. -/
theorem RowRun.cut_entry_reference (d : RowRun C P Ty) {pre : List (Ev Ty)} {s : Store}
    {prior : List RowEvent} (boundary : d.boundary pre s prior)
    {source : String} (hs : source ∈ d.node.evs.flatMap Ev.boundRefs)
    {name : String} {held : Held} {ts : List Place}
    (root : s.root? (.binding d.f.act (entryName name)) = some held) (targets : held.targets = some ts) :
    d.m.store.root? (.binding d.f.act (entryName name)) = some held := by
  obtain ⟨_, _, row, path, rest⟩ := boundary
  obtain ⟨tail, hm⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  rcases path.reference_origin (fun a value mem => d.claims a value (hm ▸ List.mem_append.mpr (.inl mem))) root targets with before | bind
  · exact before
  · exact (d.no_entry_binding hs name ts held.support (hm ▸ List.mem_append.mpr (.inl bind))).elim

/-- A reference parameter's entry binding that still holds a reference at a
cut is the one the row started with. -/
theorem RowRun.entry_root_agrees (d : RowRun C P Ty) {pre : List (Ev Ty)} {s : Store}
    {prior : List RowEvent} (boundary : d.boundary pre s prior)
    {source : String} (hs : source ∈ d.node.evs.flatMap Ev.boundRefs) {name : String}
    (present : rootSel s d.f.act (.refParam name) ≠ none) :
    rootSel d.m.store d.f.act (.refParam name) = rootSel s d.f.act (.refParam name) := by
  cases saved : s.root? (.binding d.f.act (entryName name)) with
  | none => simp [rootSel, saved] at present
  | some held =>
    cases held with
    | owned => simp [rootSel, saved] at present
    | ref q ks =>
      have before := d.cut_entry_reference boundary hs saved (show (Held.ref q ks).targets = some [q] from rfl)
      simp [rootSel, before, saved]
    | range b es ks =>
      have before := d.cut_entry_reference boundary hs saved (show (Held.range b es ks).targets = some es from rfl)
      simp [rootSel, before, saved]

private theorem RowRun.formation_entry_agrees (d : RowRun C P Ty)
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} (boundary : d.boundary pre s prior)
    {source : String} (hs : source ∈ d.node.evs.flatMap Ev.boundRefs)
    {p : RPlace Ty} {sel : Sel} {refs : List (String × Option Sel)}
    (formed : resolveFormation d.context (d.R.val d.m d.f) s d.f.act refs p = some sel) :
    resolvePlaceWith (formationStep d.R.tc (d.R.val d.m d.f) s) d.b
      (formationStore d.m.store s d.f.act p.root) d.f.act refs p = some sel := by
  rcases p with ⟨r, steps⟩
  cases r with
  | refParam name =>
    let walk := fun (o : Option Sel) step =>
      o.bind fun z => formationStep d.R.tc (d.R.val d.m d.f) s z step
    change steps.foldl walk (rootSel s d.f.act (.refParam name)) = some sel at formed
    change steps.foldl walk
      (rootSel (formationStore d.m.store s d.f.act (.refParam name)) d.f.act (.refParam name)) = some sel
    have root : rootSel s d.f.act (.refParam name) ≠ none := by
      intro empty
      rw [empty] at formed
      have none (ss : List (StepR Ty)) : ss.foldl walk none = none := by
        induction ss with
        | nil => rfl
        | cons a ss ih => exact ih
      rw [none steps] at formed
      contradiction
    cases saved : s.root? (.binding d.f.act (entryName name)) with
    | none => simp [rootSel, saved] at root
    | some held =>
      cases held with
      | owned => simp [rootSel, saved] at root
      | ref q ks =>
        have before := d.cut_entry_reference boundary hs saved (show (Held.ref q ks).targets = some [q] from rfl)
        simpa [formationStore, rootSel, Store.root?_setRoot_self, before, saved] using formed
      | range b es ks =>
        have before := d.cut_entry_reference boundary hs saved (show (Held.range b es ks).targets = some es from rfl)
        simpa [formationStore, rootSel, Store.root?_setRoot_self, before, saved] using formed
  | _ => exact formed

omit [DecidableEq Ty] in
private theorem resolve_lookup_congr {step : Sel → StepR Ty → Option Sel} {b : Body Ty} {s : Store}
    {act : ActId} {p : RPlace Ty} {xs ys : List (String × Option Sel)}
    (same : ∀ x, p.root = .binding x → xs.lookup x = ys.lookup x) :
    resolvePlaceWith step b s act xs p = resolvePlaceWith step b s act ys p := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding x =>
    cases steps with
    | nil => rfl
    | cons step rest =>
      cases step <;> try rfl
      simp only [resolvePlaceWith, same x rfl]
  | _ => rfl

/-- The types of roots a place is judged at read the bindings made before only
at the variable it starts from. -/
theorem RowRun.types_agree (d : RowRun C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (boundary : d.boundary pre s prior) {source : String} (hs : source ∈ d.node.evs.flatMap Ev.boundRefs)
    {p : RPlace Ty} (user : ∀ x, p.root = .binding x → machineName x = false) :
    d.typesAfter s prior p = d.typesIn s (d.captures pre) p := by
  have paths : ∀ st, pathSelectors st d.f.act (boundSelectors d.f.act prior) p =
      pathSelectors st d.f.act (d.captures pre).selectors p := by
    intro st
    unfold pathSelectors
    split
    · rename_i r _ root _
      rw [d.written_selectors boundary hs (user r root)]
    · rfl
    · rfl
  have crossed : ∀ st, crossedHandle d.context.tc d.context.body (d.R.val d.m d.f) st s d.f.act
        (boundSoFar d.f.act prior) p =
      crossedHandle d.context.tc d.context.body (d.R.val d.m d.f) st s d.f.act (d.captures pre).refs p := by
    intro st
    unfold crossedHandle
    cases beforeContent p.steps with
    | none => rfl
    | some ss =>
      simp only [Option.bind_some]
      rw [resolve_lookup_congr (p := ⟨p.root, ss⟩) (ys := (d.captures pre).refs)
        fun x root => d.written_lookup boundary hs (user x root)]
  unfold RowRun.typesAfter RowRun.typesIn RowEdit.writtenTy
  simp only [paths, crossed]

/-- A location of a take's operand holds the window it takes from, where a
write may reach it. -/
theorem RowRun.take_window (d : RowRun C P Ty) {pre post : List (Ev Ty)} {p : RPlace Ty} {dest : String}
    (events : d.node.evs = pre ++ .pop p dest :: post) {s : Store} {prior : List RowEvent}
    (boundary : d.boundary pre s prior) {q : Place}
    (resolves : resolvePlaceWith (formationStep d.R.tc (d.R.val d.m d.f) s) d.b
      (formationStore d.m.store s d.f.act p.root) d.f.act (boundSoFar d.f.act prior) p = some (.one q)) :
    ∃ l ∈ resolve (d.captures pre).input p, l.stored d.R.tc (d.R.val d.m d.f) s d.f.act q = true := by
  have here : Ev.pop p dest ∈ d.node.evs := by simp [events]
  have notAtomic (r : Root) (ts : List Place) (base : RefSupport) :
      atomicBindMatches d.f.act d.node.evs r ts base = false := by
    unfold atomicBindMatches
    cases last : d.node.evs.getLast? with
    | none => rfl
    | some e =>
      cases e <;> try rfl
      case atomicBegin binder p' guard =>
        have only := d.atomic_only (Ev.mem_of_getLast? last)
        rw [only] at here
        simp at here
  have lookup (x : String) (root : p.root = .binding x) :
      (boundSoFar d.f.act prior).lookup x = (d.captures pre).refs.lookup x :=
    d.lookup_captured boundary notAtomic (d.name_written here (by simp [Ev.names, root, SRoot.name?]))
  have same := (resolve_lookup_congr lookup).symm.trans resolves
  have snapshot : d.snapshot (d.captures pre).accesses = some s :=
    (d.position_of_boundary pre s prior boundary).2.2.2.1
  have source := d.event_source_checks events
  simp only [eventSources, snapshot, Option.any_some] at source
  split at source
  · rename_i z formed
    obtain rfl : z = q := Sel.one.inj (Option.some.inj (formed.symm.trans same))
    exact List.any_eq_true.mp source
  · cases source

omit [DecidableEq Ty] in
theorem capture_selection_place {c : Ctx Ty} {val : Valuation} {act : ActId} {s : CaptureState Ty}
    {now : Store} {e : Ev Ty} {x : String} {sel : Sel} {reads : List (Nat × Place)}
    (h : captureSelection c val act s (some now) e x = some (now, sel, reads)) :
    ∃ p, e.formedPlace c x = some p ∧ resolveFormation c val now act s.refs p = some sel := by
  change (do
    let p ← e.formedPlace c x
    let v ← resolveFormation c val now act s.refs p
    let r ← formationReads c val act s now e p
    pure (now, v, r)) = some (now, sel, reads) at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.mp h
  have eq : v = sel := congrArg (fun p : Store × Sel × List (Nat × Place) => p.2.1) (Option.some.inj h)
  exact ⟨p, hp, hv.trans (congrArg some eq)⟩

private theorem lookup_map_capture {α : Type} (f : String → α) (xs : List String)
    {name : String} (h : name ∈ xs) :
    (xs.map fun x => (x, f x)).lookup name = some (f name) := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases eq : name = x
    · subst x
      simp
    · have mem := (List.mem_cons.mp h).resolve_left eq
      have miss : (name == x) = false := by simp [eq]
      simpa only [List.map_cons, List.lookup, miss] using ih mem

private theorem RowRun.new_capture_lookup (d : RowRun C P Ty) {pre : List (Ev Ty)}
    {e : Ev Ty} {x : String} {s : Store} {sel : Sel} {reads : List (Nat × Place)}
    (hb : x ∈ e.boundRefs) (hs : d.snapshot (d.captures pre).accesses = some s)
    (capture : captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e x =
      some (s, sel, reads)) :
    (d.captures (pre ++ [e])).refs.lookup x = some (some sel) := by
  let f := fun name => (captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e name).map
    fun (_, sel, _) => sel
  have nonempty : e.boundRefs.isEmpty = false := by
    cases he : e.boundRefs <;> simp_all
  have append : d.captures (pre ++ [e]) =
      captureEvent d.context (d.R.val d.m d.f) d.f.act d.snapshot (d.captures pre) e := by
    simp [RowRun.captures, capturesThrough, List.foldl_append]
  rw [append]
  simp only [CaptureState.refs, captureEvent, List.map_append, List.map_reverse, List.map_map,
    Function.comp_def, nonempty, Bool.false_eq_true, ite_false, hs]
  rw [← List.map_reverse]
  change (((e.boundRefs.reverse).map fun name => (name, f name)) ++ _).lookup x = _
  have head := lookup_map_capture f e.boundRefs.reverse (by simpa using hb)
  rw [cert_lookup_append_some head]
  simp [f, capture]

private theorem RowRun.formation_checked (d : RowRun C P Ty) {pre post : List (Ev Ty)}
    {s : Store} {prior : List RowEvent} {e : Ev Ty} (he : d.node.evs = pre ++ e :: post)
    (boundary : d.boundary pre s prior) :
    d.formations pre e s prior := by
  intro name hb
  have event : e ∈ d.node.evs := by simp [he]
  have hs : name ∈ d.node.evs.flatMap Ev.boundRefs :=
    List.mem_flatMap.mpr ⟨e, event, hb⟩
  have snapshot := (d.position_of_boundary pre s prior boundary).2.2.2.1
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨w, ts, base, _, _, _, s', sel, reads, seen, captured, _⟩ :=
    d.source_records.1 pre e post he i name hi
  have same : s' = s := Option.some.inj (seen.symm.trans snapshot)
  subst s'
  obtain ⟨p, hp, resolved⟩ := capture_selection_place captured
  have source := d.event_source_checks he
  have all : e.boundRefs.all (fun x =>
      match d.snapshot (d.captures pre).accesses, e.formedPlace d.context x, d.b.decl? x with
      | some now, some q, some (t, .ref) =>
        let typed := sourceTyped d.context (d.R.val d.m d.f) d.m.store now (d.R.rootTy d.st.frames now) d.f.act
          (d.captures pre).refs (d.captures pre).selectors
        typed q t &&
          match e with
          | .formEntries _ _ keys _ =>
            (d.b.placeTy d.R.tc keys).any fun tk => d.R.tc.keySet tk && typed keys tk
          | _ => true
      | _, _, _ => false) = true := by
    cases e <;> first | exact source | simp [Ev.boundRefs] at hb
  obtain ⟨t, ty⟩ := d.source_decl hs
  have checked := List.all_eq_true.mp all name hb
  simp only [snapshot, hp, ty] at checked
  have typed := (Bool.and_eq_true_iff.mp checked).1
  unfold sourceTyped at typed
  obtain ⟨selected, fresh, typed⟩ := any_witness typed
  have sameSel := Option.some.inj
    ((RowEdit.fresh_resolves fresh).symm.trans (d.formation_entry_agrees boundary hs resolved))
  subst selected
  have lookup (x : String) (root : p.root = .binding x) :
      (boundSoFar d.f.act prior).lookup x = (d.captures pre).refs.lookup x :=
    d.written_lookup boundary hs (d.formed_root_written event hp root)
  refine ⟨p, sel, reads, hp, captured, ?_, d.new_capture_lookup hb snapshot captured, ⟨t, ty, typed⟩, fresh, ?_⟩
  · unfold resolveFormation at resolved ⊢
    exact (resolve_lookup_congr lookup).trans resolved
  · unfold RowEdit.fresh at fresh ⊢
    exact (resolve_lookup_congr lookup).trans fresh

/-- The selecting set of an entries formation is typed where the event reads
it, and its checked steps select what the capture resolves [PRE-1]. -/
theorem RowRun.keys_checked (d : RowRun C P Ty) {pre post : List (Ev Ty)}
    {s : Store} {prior : List RowEvent} {y : String} {m keys : RPlace Ty} {i : Sym} {sel : Sel}
    (he : d.node.evs = pre ++ .formEntries y m keys i :: post) (boundary : d.boundary pre s prior)
    (resolved : resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs keys = some sel) :
    ∃ t, d.b.placeTy d.R.tc keys = some t ∧ d.R.tc.keySet t = true ∧
      RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesIn s (d.captures pre) keys) d.f.act
        (d.captures pre).refs keys = some sel ∧
      RowEdit.selectionTyped d.R.tc s (d.typesIn s (d.captures pre) keys) t sel = true := by
  have event : .formEntries y m keys i ∈ d.node.evs := by simp [he]
  have hb : y ∈ (Ev.formEntries y m keys i).boundRefs := by simp [Ev.boundRefs]
  have hs : y ∈ d.node.evs.flatMap Ev.boundRefs := List.mem_flatMap.mpr ⟨_, event, hb⟩
  have snapshot := (d.position_of_boundary pre s prior boundary).2.2.2.1
  obtain ⟨t, ty⟩ := d.source_decl hs
  have place : (Ev.formEntries y m keys i).formedPlace d.context y = some (m.extend [.keys i]) := by
    simp [Ev.formedPlace]
  have all : (Ev.formEntries y m keys i).boundRefs.all (fun x =>
      match d.snapshot (d.captures pre).accesses, (Ev.formEntries y m keys i).formedPlace d.context x,
          d.b.decl? x with
      | some now, some q, some (t, .ref) =>
        let typed := sourceTyped d.context (d.R.val d.m d.f) d.m.store now (d.R.rootTy d.st.frames now) d.f.act
          (d.captures pre).refs (d.captures pre).selectors
        typed q t && (d.b.placeTy d.R.tc keys).any fun tk => d.R.tc.keySet tk && typed keys tk
      | _, _, _ => false) = true := d.event_source_checks he
  have checked := List.all_eq_true.mp all y hb
  simp only [snapshot, place, ty] at checked
  obtain ⟨tk, placed, checked⟩ := any_witness (Bool.and_eq_true_iff.mp checked).2
  obtain ⟨isSet, typed⟩ := Bool.and_eq_true_iff.mp checked
  unfold sourceTyped at typed
  obtain ⟨selected, fresh, typed⟩ := any_witness typed
  have sameSel := Option.some.inj
    ((RowEdit.fresh_resolves fresh).symm.trans (d.formation_entry_agrees boundary hs resolved))
  subst selected
  replace typed := placed_of_source typed
  refine ⟨tk, placed, isSet, fresh, ?_⟩
  -- A key set is no descriptor word: a word's type is primitive.
  cases sel with
  | elems b es => rwa [selectionPlaced_elems] at typed
  | one q =>
    rcases selectionPlaced_one.mp typed with address | ⟨rfl, _⟩
    · exact beq_iff_eq.mpr address
    · have law : LawfulCells d.R.tc := by
        have all := d.reached.1
        unfold RealizesProgram at all
        exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have no : d.R.tc.keySet d.R.tc.word = false := law.primitive_not_keySet _ law.word_primitive
      exact absurd (no.symm.trans isSet) Bool.false_ne_true

end FormationSources

theorem rowPrefixBindings : RowPrefixBindings := by
  intro C P Ty _ _ d
  refine ⟨d.source_records, ?_⟩
  intro pre s prior h
  exact ⟨fun name hn => d.written_lookup h hn (d.source_name_written hn),
    fun e post he => d.formation_checked he h⟩

end Kernel
