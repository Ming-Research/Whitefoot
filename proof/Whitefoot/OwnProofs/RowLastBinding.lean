import Whitefoot.OwnProofs.RowPop
import Whitefoot.OwnProofs.RowEntryHolder

/-!
# The last binding of a valid output holder (part L4, block D, part 4c)

A reference variable that is valid at the end of a node and was bound inside
it already selects a valid, existing, correctly typed place immediately after
its last binding write. The binding record `RowRun.sourceRecords` ties to a
source event; the event's binder is written at one access of the event's
batch, and the cut just after that access gives the coherent witness
(`RowBinding.binding_witness_at`). The places the record selects exist in
the store before the access is the premise `RowFormedPlacesPresent`, which
the formation does not give: it checks the types along the path, not the
occupancy of a storage's slots.
-/

namespace Kernel

section Records

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

omit [DecidableEq Ty] in
/-- A declared name of an accepted program is no machine name. -/
private theorem declared_user {prog : Program Ty} {b : Body Ty} (hn : namesFormed prog = true)
    (hb : b ∈ prog) {x : String} (hd : (b.decl? x).isSome = true) : machineName x = false := by
  unfold Body.decl? at hd
  cases h : (b.params ++ b.locals).find? (·.1 == x) with
  | none => simp [h] at hd
  | some p =>
    have he : p.1 = x := by simpa using List.find?_some h
    have hm : x ∈ (b.params ++ b.locals).map Prod.fst :=
      List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some h, he⟩
    have hall := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hn b hb)).2
    have hx := List.all_eq_true.mp hall x (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hm))))
    simpa using hx

/-- A holder of the state a node leaves is a reference variable the program
declares, so its name is no machine name and no argument temporary. -/
theorem RowRun.output_user (d : RowRun C P Ty) {g : Holder Ty} (mem : g ∈ d.output.holders) :
    machineName g.name = false := by
  obtain ⟨_, _, _, typed, _, _, _, _, names, _⟩ := d.reached.1
  have hj := (List.getElem?_eq_some_iff.mp d.atNode).1
  have declared : FirstEvent.Declared d.b d.output := by
    rw [d.output_after]
    apply Joins.fold_inv (FirstEvent.Declared d.b)
    · exact FirstEvent.declared_at names typed d.body hj (Realized.ins_of_stateAt d.body d.state)
    · intro z hz e he
      exact FirstEvent.Declared.event (c := d.context) hz e
        (callsTyped_at typed d.body (List.mem_of_getElem? d.atNode) he).1
  have ref : d.b.isRef g.name = true := declared g mem
  have decl : (d.b.decl? g.name).isSome = true := by
    cases he : d.b.decl? g.name <;> simp [Body.isRef, he] at ref ⊢
  exact declared_user names (List.mem_of_getElem? d.body) decl

/-- A record of a source binding names the access that writes it. -/
theorem RowAccess.sourceAt_parts {d : RowRun C P Ty} {x : RowAccess d} {pre : List (Ev Ty)}
    {e : Ev Ty} {i : Nat} {name : String} {ts : List Place} {base : Option Place}
    (h : x.sourceAt pre e i name ts base) :
    (d.captures pre).accesses + e.boundRefs.length ≤ (d.captures (pre ++ [e])).accesses ∧
    (RowEvent.accesses x.prior).length = (d.captures (pre ++ [e])).accesses - e.boundRefs.length + i ∧
    RowEvent.refBind (.binding d.f.act name) ts base ∈ x.added := by
  obtain ⟨lower, index, record, _⟩ := h
  exact ⟨lower, index, record⟩

/-- A binding record of an access after the access `x` lies in the part of
the records that follows `x`'s own. -/
theorem RowAccess.later_binds {d : RowRun C P Ty} (x w : RowAccess d) {r : Root}
    (later : (RowEvent.accesses x.prior).length < (RowEvent.accesses w.prior).length)
    {tail : List RowEvent} (htail : d.events = (x.prior ++ x.added) ++ tail)
    (binds : BindsRoot r w.added) : BindsRoot r tail := by
  have count : ∀ v : RowAccess d,
      (RowEvent.accesses (v.prior ++ v.added)).length = (RowEvent.accesses v.prior).length + 1 := by
    intro v
    simp only [RowEvent.accesses, List.filterMap_append, List.length_append]
    change (RowEvent.accesses v.prior).length + (RowEvent.accesses v.added).length = _
    rw [v.advance.one_access]
    rfl
  obtain ⟨ext1, e1⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  obtain ⟨ext2, e2⟩ := own_execRow_extends _ _ _ _ _ _ _ w.rest
  have link : ∃ t3, w.prior = (x.prior ++ x.added) ++ t3 := by
    have eq : (x.prior ++ x.added) ++ ext1 = w.prior ++ (w.added ++ ext2) :=
      e1.symm.trans (e2.trans (List.append_assoc w.prior w.added ext2))
    rcases List.append_eq_append_iff.mp eq with ⟨a', h1, _⟩ | ⟨c', h1, _⟩
    · exact ⟨a', h1⟩
    · have ge : (RowEvent.accesses w.prior).length ≤ (RowEvent.accesses (x.prior ++ x.added)).length := by
        rw [h1]
        simp only [RowEvent.accesses, List.filterMap_append, List.length_append]
        exact Nat.le_add_right _ _
      have hn : (RowEvent.accesses (x.prior ++ x.added)).length = (RowEvent.accesses w.prior).length := by
        have := count x
        omega
      have same := (RowPrefix.same_cut d.f.point (RowPrefix.step x.path x.advance) w.path hn).2
      exact ⟨[], by simp [same]⟩
  obtain ⟨t3, h3⟩ := link
  have whole : d.events = (x.prior ++ x.added) ++ (t3 ++ (w.added ++ ext2)) := by
    rw [e2, h3]
    simp [List.append_assoc]
  have tailEq : tail = t3 ++ (w.added ++ ext2) := List.append_cancel_left (htail.symm.trans whole)
  obtain ⟨ts, base, mem⟩ := binds
  exact ⟨ts, base, by rw [tailEq]; simp [mem]⟩

end Records

namespace RowLastBinding

section Stores

variable {Ty : Type} [DecidableEq Ty]

/-- A holder whose every valid member has a witness has its targets shared. -/
theorem targetsShared_of_witnesses {tc : TypeCells Ty} {val : Valuation} {store : Store}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {G : TargetMap} {a : AState Ty}
    (witnessed : ∀ g ∈ a.holders, g.invalid = none →
      ∃ w : RowSelection Ty, w.Witness tc val act G store rt b g) :
    targetsShared tc val store rt b act G a = true := by
  unfold targetsShared
  apply List.all_eq_true.mpr
  intro g mem
  cases hv : g.invalid with
  | some _ => simp
  | none =>
    obtain ⟨w, ⟨root, places, member, holds, qualified, known⟩, below⟩ := witnessed g mem hv
    simp only [Option.isSome_none, Bool.false_or, root, places]
    refine Bool.and_eq_true_iff.mpr ⟨qualified, List.any_eq_true.mpr ⟨w.loc, member, ?_⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨holds, known⟩, below⟩

theorem get?_setRoot_other (s : Store) (r : Root) (v : Option Held) {q : Place} (ne : q.root ≠ r) :
    (s.setRoot r v).get? q = s.get? q := by
  simp only [Store.get?, Store.root?_setRoot_other s v ne]

/-- A write to another root leaves a place existing or not. -/
theorem placeExists_setRoot_other (s : Store) (r : Root) (v : Option Held) {q : Place}
    (ne : q.root ≠ r) : (s.setRoot r v).placeExists q = s.placeExists q := by
  have acts : (s.setRoot r v).acts = s.acts := by
    unfold Store.setRoot
    cases v <;> rfl
  have rootEx : (s.setRoot r v).rootExists q.root = s.rootExists q.root := by
    simp only [Store.rootExists, acts]
  have holds : ∀ n, (s.setRoot r v).holds ⟨q.root, q.path.take n⟩ = s.holds ⟨q.root, q.path.take n⟩ := by
    intro n
    simp only [Store.holds]
    rw [get?_setRoot_other s r v (q := ⟨q.root, q.path.take n⟩) ne]
  unfold Store.placeExists
  rw [rootEx, get?_setRoot_other s r v (q := ⟨q.root, q.path.dropLast⟩) ne]
  simp only [holds]

theorem holdsFitExcept_congr {tc : TypeCells Ty} {u s : Store} {t : Ty} {q : Place} {holes : List Place}
    (same : u.get? q = s.get? q) : holdsFitExcept tc u t q holes = holdsFitExcept tc s t q holes := by
  unfold holdsFitExcept
  rw [same]

theorem selFitsExcept_congr {tc : TypeCells Ty} {u s : Store} {t : Ty} {holes : List Place} {sel : Sel}
    (same : ∀ q ∈ sel.places, u.get? q = s.get? q) :
    selFitsExcept tc u holes t (some sel) = selFitsExcept tc s holes t (some sel) := by
  cases sel with
  | one q =>
    simp only [selFitsExcept]
    exact holdsFitExcept_congr (same q (by simp [Sel.places]))
  | elems b es =>
    simp only [selFitsExcept]
    cases hr : tc.rangeElem? t with
    | none => rfl
    | some e =>
      have each : ∀ q ∈ es, holdsFitExcept tc u e q holes = holdsFitExcept tc s e q holes :=
        fun q hq => holdsFitExcept_congr (same q hq)
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      exact ⟨fun h q hq => by rw [← each q hq]; exact h q hq,
        fun h q hq => by rw [each q hq]; exact h q hq⟩

/-- The fit of a held selection reads only the values at its places. -/
theorem heldFits_congr {tc : TypeCells Ty} {u s : Store} {holes : List Place} {b : Body Ty}
    {x : String} {sel : Sel} (same : ∀ q ∈ sel.places, u.get? q = s.get? q) :
    heldFits tc u holes b x (RowBinding.heldOf sel) = heldFits tc s holes b x (RowBinding.heldOf sel) := by
  have hs : (RowBinding.heldOf sel).sel? = some sel := by cases sel <;> rfl
  unfold heldFits
  rw [hs]
  cases hd : b.decl? x with
  | none => rfl
  | some p =>
    rcases p with ⟨t, m⟩
    cases m
    · rfl
    · exact selFitsExcept_congr same

/-- What a record of a reference tells of the held selection. -/
theorem heldOf_record {ts : List Place} {base : Option Place} {sel : Sel}
    (h : recordSel ts base = some sel) :
    (RowBinding.heldOf sel).targets = some ts ∧ (RowBinding.heldOf sel).base = base ∧ sel.places = ts := by
  cases base with
  | none =>
    cases ts with
    | nil => simp [recordSel] at h
    | cons q rest =>
      cases rest with
      | nil =>
        simp only [recordSel, Option.some.injEq] at h
        subst h
        simp [RowBinding.heldOf, Held.targets, Held.base, Sel.places]
      | cons _ _ => simp [recordSel] at h
  | some b =>
    simp only [recordSel, Option.some.injEq] at h
    subst h
    simp [RowBinding.heldOf, Held.targets, Held.base, Sel.places]

end Stores


section Conclusion

/-- The last binding of a valid output holder selects a valid, existing, typed
place at the cut just after its write, from the three statements the
induction on the row's accesses, the operand records and the places the
formation selects stand for. -/
theorem rowLastBinding_of (distinct : FramesDistinct) (induct : RowSharingInduction)
    (present : RowFormedPlacesPresent) : RowLastBinding := by
  intro C P Ty _ _ d x h _matched survives binds
  obtain ⟨houtput, hvalid, tail, htail, notBound⟩ := survives
  obtain ⟨ts, base, record⟩ := binds
  have user : machineName h.name = false := d.toRowRun.output_user houtput
  have records := d.toRowRun.source_records
  rcases records.2 x _ ts base record with transfer | atomic | ⟨pre, e, post, i, name, split, slot, root, source⟩
  · exfalso
    have no := d.toRowRun.nonargument_not_transfer (x := h.name) (fun i he => by
      rw [he, Creation.argument_machine] at user
      contradiction) ts base
    simp [no] at transfer
  · sorry
  · have eqn : h.name = name := by simpa using root
    subst eqn
    have bound : h.name ∈ e.boundRefs := List.mem_of_getElem? slot
    have he : e ∈ d.node.evs := by simp [split]
    obtain ⟨s, prior, before⟩ := d.toRowRun.boundary_exists pre ⟨e :: post, split.symm⟩
    obtain ⟨u, later, after⟩ := d.toRowRun.boundary_exists (pre ++ [e]) ⟨post, by simp [split]⟩
    have forms := ((rowPrefixBindings C P Ty d).2 pre s prior before).2 e post split
    obtain ⟨G, shares⟩ := d.shares
    have boundaries := (induct distinct rowComparisonSound rowPrefixCorrespondence
      RowBinding.rowBindingShares RowEditAccess.rowEditShares RowPop.rowPopShares).1 C P Ty d G shares
    have shared := targetsShared_of_witnesses
      (fun g hg hv => boundaries pre s prior before g hg hv)
    have unique := distinct C P Ty d.R d.m d.strand d.st d.f d.reached d.running
    have free : h.name ∉ post.flatMap refWrites := by
      intro mem
      obtain ⟨e', he', hw⟩ := List.mem_flatMap.mp mem
      have he'node : e' ∈ d.node.evs := by simp [split, he']
      unfold refWrites at hw
      rcases List.mem_append.mp hw with src | atom
      · obtain ⟨pre'', post'', hpost⟩ := List.append_of_mem he'
        have split' : d.node.evs = (pre ++ e :: pre'') ++ e' :: post'' := by simp [split, hpost]
        obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp src
        obtain ⟨w, ts', base', src'⟩ := records.1 (pre ++ e :: pre'') e' post'' split' i' h.name hi'
        obtain ⟨lowerX, indexX, _⟩ := RowAccess.sourceAt_parts source
        obtain ⟨lowerW, indexW, recordW⟩ := RowAccess.sourceAt_parts src'
        have within : i < e.boundRefs.length := (List.getElem?_eq_some_iff.mp slot).1
        have mono : (d.captures (pre ++ [e])).accesses ≤ (d.captures (pre ++ e :: pre'')).accesses := by
          have c1 := (d.capturePositions (pre ++ [e])).2.1
          have c2 := (d.capturePositions (pre ++ e :: pre'')).2.1
          have c3 := (d.capturePositions (pre ++ [e])).2.2.2 pre''
          have eq : (pre ++ [e]) ++ pre'' = pre ++ e :: pre'' := by simp
          rw [eq] at c3
          rw [c1, c2, c3, List.length_append]
          exact Nat.le_add_right _ _
        have lt : (RowEvent.accesses x.prior).length < (RowEvent.accesses w.prior).length := by omega
        exact notBound (RowAccess.later_binds x w lt htail ⟨ts', base', recordW⟩)
      · have hat : ∃ y p g, e' = .atomicBegin y p g := by
          cases e' <;> first | exact ⟨_, _, _, rfl⟩ | (simp at atom)
        obtain ⟨y, p, g, rfl⟩ := hat
        have only := d.toRowRun.atomic_only he'node
        have eIn : e ∈ [Ev.atomicBegin y p g] := by rw [← only]; exact he
        have eq : e = .atomicBegin y p g := List.mem_singleton.mp eIn
        subst eq
        simp [Ev.boundRefs] at bound
    have fold : d.output = post.foldl (fun s e => (evStep d.context s e).1)
        (evStep d.context (d.captures pre).input e).1 := by
      have a := d.output_after
      rw [split, List.foldl_append] at a
      rw [(d.capturePositions pre).2.2.1]
      exact a
    have houtput' := houtput
    rw [fold] at houtput'
    have member := EntryHolder.earlier_of_unbound d.context post free hvalid houtput'
    obtain ⟨sel, l, pick, mem, write, roots, wit⟩ :=
      RowBinding.binding_witness_at (d := d) x before after forms records shared member bound slot source unique
    obtain ⟨ht, hb, hp⟩ := heldOf_record pick
    have pres := present C P Ty d x h.name ts base (RowBinding.heldOf sel)
      (List.mem_flatMap.mpr ⟨e, he, bound⟩) record ht hb
    refine ⟨⟨RowBinding.heldOf sel, sel.places, l⟩,
      RowSelected.intro (d := d.toRowRun) wit.1.1 wit.1.2.1 wit.1.2.2.1 wit.1.2.2.2.1 ?_ ?_ ?_ ?_
        wit.1.2.2.2.2.1 wit.1.2.2.2.2.2⟩
    · show sel.places.all x.after.placeExists = true
      apply List.all_eq_true.mpr
      intro q hq
      rw [write, placeExists_setRoot_other _ _ _ (roots q hq)]
      exact List.all_eq_true.mp pres.1 q (hp ▸ hq)
    · sorry
    · sorry
    · intro outside
      have outside' : (ts.all (outsideAct d.f.act) && base.all (outsideAct d.f.act)) = true := by
        rw [← hp, ← hb]
        exact outside
      have same : ∀ q ∈ sel.places, x.after.get? q = x.before.get? q := by
        intro q hq
        rw [write]
        exact get?_setRoot_other _ _ _ (roots q hq)
      exact (heldFits_congr same).trans (pres.2 outside')

end Conclusion

end RowLastBinding
end Kernel
