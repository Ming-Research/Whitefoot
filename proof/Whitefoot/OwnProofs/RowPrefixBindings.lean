import Whitefoot.OwnProofs.RowPrefixPositions
import Whitefoot.OwnProofs.RowCreate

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

section OtherBindings

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

private def RowContext.otherBinding (d : RowContext C P Ty)
    (r : Root) (ts : List Place) (base : Option Place) : Bool :=
  transferBindMatches d.context (d.R.val d.m d.f) d.m.store d.store d.f.act d.input
    d.node.evs (RowEvent.accesses d.events) r ts base ||
  atomicBindMatches d.f.act d.node.evs r ts base

private theorem RowContext.binding_nodeAt (d : RowContext C P Ty) :
    nodeAt? d.R.tc d.R.prog d.R.pr d.fn d.j = some (d.context, d.input, d.node) := by
  simp [nodeAt?, d.body, Realized.ins_of_stateAt d.body d.state, d.atNode, RowContext.context, ctxAt]

private theorem RowContext.binding_formed (d : RowContext C P Ty) :
    nodeFormed d.context d.input d.node.evs = true :=
  nodeFormed_of_programFormed d.reached.1.2.1 d.binding_nodeAt

omit [DecidableEq Ty] in
private theorem Ev.boundRefs_named {e : Ev Ty} {x : String} (h : x ∈ e.boundRefs) : x ∈ e.names := by
  cases e <;> simp_all [Ev.boundRefs, Ev.names]

private theorem RowContext.source_binding_written (d : RowContext C P Ty)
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
    List.mem_flatMap.mpr ⟨d.node, List.mem_of_getElem? d.atNode,
      List.mem_flatMap.mpr ⟨e, he, Ev.boundRefs_named hx⟩⟩
  simpa using List.all_eq_true.mp named b.name (List.mem_append.mpr (.inr src))

private theorem RowContext.last_not_transfer (d : RowContext C P Ty) :
    (d.node.evs.getLast?.map Ev.isTransfer).getD false = false := by
  cases h : d.node.evs.getLast? with
  | none => rfl
  | some e =>
    have no := List.any_eq_false.mp d.ordinary e (Ev.mem_of_getLast? h)
    simpa using no

private theorem RowContext.source_not_transfer (d : RowContext C P Ty) {x : String}
    (hx : machineName x = false) (ts : List Place) (base : Option Place) :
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
    have hne : x ≠ tempName "arg" i := by
      intro he
      rw [he, Creation.argument_machine] at hx
      contradiction
    simp [hne]

private theorem RowContext.source_not_atomic (d : RowContext C P Ty) {x : String}
    (hx : x ∈ d.node.evs.flatMap Ev.boundRefs) (ts : List Place) (base : Option Place) :
    atomicBindMatches d.f.act d.node.evs (.binding d.f.act x) ts base = false := by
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

private theorem RowContext.source_of_match (d : RowContext C P Ty) :
    let bs := nodeCaptures d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input d.node.evs
    let records := d.events.filter (sourceRecord d.otherBinding)
    records.length = bs.length ∧
    ∀ (i : Nat) (b : RefCapture Ty), bs[i]? = some b →
      ∃ (ts : List Place) (base : Option Place),
        records[i]? = some (RowEvent.refBind (.binding d.f.act b.name) ts base) ∧
        b.matchesRecord d.R.tc (d.R.val d.m d.f) d.m.store d.f.act ts base = true := by
  have h := (stepLeaves_parts d.stepChecks.2).1
  simp only [refBindsMatch, Bool.and_eq_true] at h
  apply match_source_records (other := d.otherBinding) _ h.2
  intro b hb ts base
  have hx := d.source_binding_written hb
  have hm : b.name ∈ d.node.evs.flatMap Ev.boundRefs := by
    rw [← nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input]
    exact List.mem_map_of_mem (f := RefCapture.name) hb
  simp [RowContext.otherBinding, d.source_not_transfer hx, d.source_not_atomic hm]

end OtherBindings

section StaticPositions

variable {Ty : Type} [DecidableEq Ty]

private def bindingWrite (x : String) : SAccess Ty :=
  ⟨.write, [bindingLoc x], false, none⟩

private theorem binding_batch {c : Ctx Ty} {a : AState Ty} {k : Nat} {e : Ev Ty}
    (typed : ∀ base lo hi name, e = .formRange name base lo hi →
      (c.body.placeTy c.tc base).isSome = true) :
    ∃ lead : List (SAccess Ty),
      evAccesses c a k e = lead ++ e.boundRefs.map bindingWrite := by
  cases e with
  | formRef x p =>
    exact ⟨resolveAccesses c a p, rfl⟩
  | formRange name base lo hi =>
    have ht := typed base lo hi name rfl
    cases h : c.body.placeTy c.tc base with
    | none => simp [h] at ht
    | some t =>
      exact ⟨resolveAccesses c a (base.extend [.range t lo hi]), by simp [evAccesses, h, Ev.boundRefs, bindingWrite]⟩
  | selectRef p _ bs =>
    exact ⟨resolveAccesses c a p, by simp [evAccesses, Ev.boundRefs, List.map_map, Function.comp_def, bindingWrite]⟩
  | _ => exact ⟨evAccesses c a k _, by simp [Ev.boundRefs]⟩

variable {C P : Type} [Code C P]

private theorem RowContext.binding_batch (d : RowContext C P Ty) {pre post : List (Ev Ty)}
    {e : Ev Ty} (he : d.node.evs = pre ++ e :: post) :
    let a := d.captures pre
    ∃ lead : List (SAccess Ty),
      evAccesses d.context a.input a.index e = lead ++ e.boundRefs.map bindingWrite := by
  have hct := d.reached.1.2.2.2.1
  have hmem : e ∈ d.node.evs := by simp [he]
  have ht := (callsTyped_at hct d.body (List.mem_of_getElem? d.atNode) hmem).1
  apply binding_batch
  rintro base lo hi name rfl
  change evTyped d.R.tc d.R.prog d.fn d.b (.formRange name base lo hi) = true at ht
  cases h : d.b.placeTy d.R.tc base with
  | none => simp [evTyped, h] at ht
  | some => rfl

private theorem RowContext.binding_position (d : RowContext C P Ty) {pre post : List (Ev Ty)}
    {e : Ev Ty} {i : Nat} {x : String}
    (he : d.node.evs = pre ++ e :: post) (hi : e.boundRefs[i]? = some x) :
    let a := d.captures pre
    let stop := (d.captures (pre ++ [e])).accesses
    a.accesses + e.boundRefs.length ≤ stop ∧
    (nodeAccesses d.context d.input d.node.evs)[stop - e.boundRefs.length + i]? = some (bindingWrite x) := by
  dsimp only
  have append : d.captures (pre ++ [e]) =
      captureEvent d.context (d.R.val d.m d.f) d.f.act d.snapshot (d.captures pre) e := by
    simp [RowContext.captures, capturesThrough, List.foldl_append]
  obtain ⟨lead, batch⟩ := d.binding_batch he
  rw [append]
  simp only [captureEvent, batch, List.length_append, List.length_map]
  have cut : (d.captures pre).accesses + (lead.length + e.boundRefs.length) - e.boundRefs.length + i =
      (d.captures pre).accesses + lead.length + i := by omega
  have prefixLength : (nodeAccesses d.context d.input pre ++ lead).length =
      (d.captures pre).accesses + lead.length := by
    rw [List.length_append, (d.capturePositions pre).2.1]
  have split : nodeAccesses d.context d.input d.node.evs =
      (nodeAccesses d.context d.input pre ++ lead) ++
        (e.boundRefs.map bindingWrite ++ nodeAccessesFrom d.context
          ((d.captures pre).index + 1) (evStep d.context (d.captures pre).input e).1 post) := by
    rw [he, (d.capturePositions pre).2.2.2 (e :: post), nodeAccessesFrom, batch]
    simp [List.append_assoc]
  refine ⟨by omega, ?_⟩
  rw [cut, split, List.getElem?_append_right (by rw [prefixLength]; omega), prefixLength,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp hi).1)]
  simp [hi]

end StaticPositions

section Occurrences

/-- Number the reference records by the write that produced them. The
counter counts accesses and the record follows its write. -/
private def bindingOccurrences (other : Root → List Place → Option Place → Bool) :
    Nat → List RowEvent → List (Nat × RowEvent)
  | _, [] => []
  | n, .access _ _ :: rest => bindingOccurrences other (n + 1) rest
  | n, .refBind r ts base :: rest =>
    if other r ts base then bindingOccurrences other n rest
    else (n - 1, .refBind r ts base) :: bindingOccurrences other n rest

private theorem occurrences_records (other : Root → List Place → Option Place → Bool)
    (n : Nat) (rows : List RowEvent) :
    (bindingOccurrences other n rows).map Prod.snd = rows.filter (sourceRecord other) := by
  induction rows generalizing n with
  | nil => rfl
  | cons ev rows ih =>
    cases ev with
    | access => simp [bindingOccurrences, sourceRecord, ih]
    | refBind r ts base =>
      cases ho : other r ts base <;> simp [bindingOccurrences, sourceRecord, ho, ih]

private theorem occurrences_append (other : Root → List Place → Option Place → Bool)
    (n : Nat) (prior rest : List RowEvent) :
    bindingOccurrences other n (prior ++ rest) =
      bindingOccurrences other n prior ++ bindingOccurrences other (n + (RowEvent.accesses prior).length) rest := by
  induction prior generalizing n with
  | nil => simp [RowEvent.accesses, bindingOccurrences]
  | cons ev prior ih =>
    cases ev with
    | access =>
      simp only [List.cons_append, bindingOccurrences, RowEvent.accesses, List.filterMap_cons,
        List.length_cons]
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
    (other : Root → List Place → Option Place → Bool) (n : Nat) :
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
        cases ho : other root ts v.base
        · exact .inr ⟨root, ts, v.base, by simp [RowEvent.ofWrite, ht],
            by simp [RowEvent.ofWrite, bindingOccurrences, ht, ho]⟩
        · exact .inl (by simp [RowEvent.ofWrite, bindingOccurrences, ht, ho])
  | read | consume | claim => exact .inl rfl

variable {C Ty : Type} [Code C P] [DecidableEq Ty]

private theorem RowContext.source_occurrence (d : RowContext C P Ty) {i : Nat} {ev : RowEvent}
    (h : (i, ev) ∈ bindingOccurrences d.otherBinding 0 d.events) :
    ∃ x : RowAccess d, (RowEvent.accesses x.prior).length = i ∧ ev ∈ x.added := by
  refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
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

end Occurrences

end Kernel
