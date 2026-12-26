import Whitefoot.OwnProofs.RowPop
import Whitefoot.OwnProofs.RowEntryHolder
import Whitefoot.OwnProofs.ExitTrace
import Whitefoot.OwnProofs.RowEntries

/-!
# The last binding of a holder valid at a later boundary (part L4, block D, part 4c)

A reference variable that is valid at an event boundary of a node and was
bound inside it before that boundary already selects a valid, existing, correctly typed place immediately after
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
private theorem declared_user {prog : OwnProgram Ty} {b : Body Ty} (hn : namesFormed prog = true)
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

/-- A holder of the state at an event boundary of the node is a reference
variable the program declares. -/
theorem RowRun.prefix_ref (d : RowRun C P Ty) {pre : List (Ev Ty)} (hp : pre <+: d.node.evs)
    {g : Holder Ty} (mem : g ∈ (d.captures pre).input.holders) : d.b.isRef g.name = true := by
  obtain ⟨_, _, _, typed, _, _, _, _, names, _⟩ := d.reached.1
  have hj := (List.getElem?_eq_some_iff.mp d.atWhole).1
  have declared : FirstEvent.Declared d.b (d.captures pre).input := by
    rw [(d.capturePositions pre).2.2.1]
    apply Joins.fold_inv (FirstEvent.Declared d.b)
    · exact FirstEvent.declared_at names typed d.body hj (Realized.ins_of_stateAt d.body d.state)
    · intro z hz e he
      exact FirstEvent.Declared.event (c := d.context) hz e
        (callsTyped_at typed d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole (hp.subset he))).1
  exact declared g mem

/-- So its name is no machine name and no argument temporary. -/
theorem RowRun.prefix_user (d : RowRun C P Ty) {pre : List (Ev Ty)} (hp : pre <+: d.node.evs)
    {g : Holder Ty} (mem : g ∈ (d.captures pre).input.holders) : machineName g.name = false := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have ref := d.prefix_ref hp mem
  have decl : (d.b.decl? g.name).isSome = true := by
    cases he : d.b.decl? g.name <;> simp [Body.isRef, he] at ref ⊢
  exact declared_user names (List.mem_of_getElem? d.body) decl

/-- A holder of the state a node leaves is a reference variable the program
declares, so its name is no machine name and no argument temporary. -/
theorem RowRun.output_user (d : RowRun C P Ty) {g : Holder Ty} (mem : g ∈ d.output.holders) :
    machineName g.name = false :=
  d.prefix_user (List.prefix_refl d.node.evs) (by
    rw [(d.capturePositions d.node.evs).2.2.1, ← d.output_after]
    exact mem)

/-- Of two cuts of one row, the one with no more accesses is a prefix of the
other's records. -/
theorem RowPrefix.prefix_of_le {r : StrandReach} {start row row' : Row P}
    {initial s s' : Store} {es es' : List RowEvent} (point : P)
    (h : RowPrefix r start initial row s es) (h' : RowPrefix r start initial row' s' es')
    (le : (RowEvent.accesses es).length ≤ (RowEvent.accesses es').length) : es <+: es' := by
  revert le
  induction h' with
  | entry =>
    intro le
    have zero : (RowEvent.accesses es).length = (RowEvent.accesses ([] : List RowEvent)).length :=
      Nat.le_antisymm le (by simp [RowEvent.accesses])
    have same := (RowPrefix.same_cut point h .entry zero).2
    subst same
    exact List.prefix_refl _
  | @step row₁ s₁ acc a added next t path step ih =>
    intro le
    have count : (RowEvent.accesses (acc ++ added)).length = (RowEvent.accesses acc).length + 1 := by
      have one := step.one_access
      unfold RowEvent.accesses at one ⊢
      rw [List.filterMap_append, one, List.length_append, List.length_singleton]
    by_cases eq : (RowEvent.accesses es).length = (RowEvent.accesses (acc ++ added)).length
    · have same := (RowPrefix.same_cut point h (.step path step) eq).2
      subst same
      exact List.prefix_refl _
    · exact (ih (by omega)).trans (List.prefix_append acc added)

/-- A record of a source binding names the access that writes it. -/
theorem RowAccess.sourceAt_parts {d : RowRun C P Ty} {x : RowAccess d} {pre : List (Ev Ty)}
    {e : Ev Ty} {i : Nat} {name : String} {ts : List Place} {base : RefSupport}
    (h : x.sourceAt pre e i name ts base) :
    (d.captures pre).accesses + e.boundRefs.length ≤ (d.captures (pre ++ [e])).accesses ∧
    (RowEvent.accesses x.prior).length = (d.captures (pre ++ [e])).accesses - e.boundRefs.length + i ∧
    RowEvent.refBind (.binding d.f.act name) ts base ∈ x.added := by
  obtain ⟨lower, index, record, _⟩ := h
  exact ⟨lower, index, record⟩

/-- A binding record of an access after the access `x` and before the
boundary whose records are `prior` lies in the part of `prior` that follows
`x`'s own. -/
theorem RowAccess.later_binds_to {d : RowRun C P Ty} (x w : RowAccess d) {r : Root}
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} (cut : d.boundary pre s prior)
    (later : (RowEvent.accesses x.prior).length < (RowEvent.accesses w.prior).length)
    (before : (RowEvent.accesses w.prior).length < (RowEvent.accesses prior).length)
    {tail : List RowEvent} (htail : prior = (x.prior ++ x.added) ++ tail)
    (binds : BindsRoot r w.added) : BindsRoot r tail := by
  have count : ∀ v : RowAccess d,
      (RowEvent.accesses (v.prior ++ v.added)).length = (RowEvent.accesses v.prior).length + 1 := by
    intro v
    simp only [RowEvent.accesses, List.filterMap_append, List.length_append]
    change (RowEvent.accesses v.prior).length + (RowEvent.accesses v.added).length = _
    rw [v.advance.one_access]
    rfl
  obtain ⟨_, _, _, path, _⟩ := cut
  obtain ⟨t3, h3⟩ := RowPrefix.prefix_of_le d.f.point (RowPrefix.step x.path x.advance) w.path
    (by rw [count x]; omega)
  obtain ⟨t4, h4⟩ := RowPrefix.prefix_of_le d.f.point (RowPrefix.step w.path w.advance) path
    (by rw [count w]; omega)
  have whole : prior = (x.prior ++ x.added) ++ (t3 ++ (w.added ++ t4)) := by
    rw [← h4, ← h3]
    simp [List.append_assoc]
  have tailEq : tail = t3 ++ (w.added ++ t4) := List.append_cancel_left (htail.symm.trans whole)
  obtain ⟨ts, base, mem⟩ := binds
  exact ⟨ts, base, by rw [tailEq]; simp [mem]⟩

theorem accesses_length_append (xs ys : List RowEvent) :
    (RowEvent.accesses (xs ++ ys)).length =
      (RowEvent.accesses xs).length + (RowEvent.accesses ys).length := by
  simp [RowEvent.accesses, List.filterMap_append]

theorem accesses_length_cons (a : Access) (v : Option Held) (tail : List RowEvent) :
    (RowEvent.accesses (RowEvent.access a v :: tail)).length = (RowEvent.accesses tail).length + 1 := by
  simp [RowEvent.accesses]

/-- A reference the trace binds last is valid right after its binding. -/
theorem refValid_push_bind (t : History) (e : Event) {r : Root} {ts : List Place} {base : RefSupport}
    (kind : e.kind = .refBind r ts base) : refValid (t.push e) r = true := by
  have hl : lastBind (t.push e) r = some (t.size, ts, base) := by
    rw [Creation.last_push, kind]
    simp
  simp only [refValid, refValidWith, hl, List.all_eq_true, List.mem_filter, List.mem_range,
    Array.size_push]
  intro k hk
  have lt : t.size < k := by simpa using hk.2
  have le : k < t.size + 1 := hk.1
  exfalso
  omega

/-- The trace after the access that writes a binding's record holds the binding valid. -/
theorem RowAccess.valid_at_bind {d : RowRun C P Ty} (x : RowAccess d) {r : Root} {ts : List Place}
    {base : RefSupport} (record : RowEvent.refBind r ts base ∈ x.added) :
    refValid (d.m.afterRow d.strand x.after (x.prior ++ x.added)).trace r = true := by
  obtain ⟨_, _, form⟩ := x.advance.binding_write record
  rw [RowKept.trace_after _ (ExitHistory.recording d.reached), form, List.map_append,
    Creation.append_more]
  simp only [List.map_cons, List.map_nil, RowEvent.toEvKind, Creation.append_cons,
    Creation.append_nil]
  exact refValid_push_bind _ _ rfl

omit [DecidableEq Ty] in
/-- The access that writes the binder of an atomic begin is the last access of the row. -/
theorem atomic_right_nil {L : List (SAccess Ty)} {r w sa : SAccess Ty} {left right : List (SAccess Ty)}
    (inside : L ++ [r, w] = left ++ sa :: right)
    (reads : ∀ y ∈ L ++ [r], y.kind = .read) (_wk : w.kind = .write) (hs : sa.kind = .write) :
    right = [] := by
  cases right with
  | nil => rfl
  | cons y ys =>
    exfalso
    have eq : (L ++ [r]) ++ [w] = (left ++ [sa]) ++ (y :: ys) := by
      simpa [List.append_assoc] using inside
    have mem : sa ∈ L ++ [r] := by
      rcases List.append_eq_append_iff.mp eq with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · cases a' with
        | nil =>
          have : sa ∈ left ++ [sa] := by simp
          rw [h1] at this
          simpa using this
        | cons u us => simp at h2
      · rw [h1]
        simp
    have := reads sa mem
    rw [hs] at this
    cases this

theorem RowAccess.atomic_last {d : RowRun C P Ty} (x : RowAccess d) (matched : x.Matched)
    {z : String} {q : RPlace Ty} {g : List (RPlace Ty)} (only : d.node.evs = [.atomicBegin z q g])
    {ts : List Place} {base : RefSupport}
    (record : RowEvent.refBind (.binding d.f.act z) ts base ∈ x.added) :
    (RowEvent.accesses x.prior).length + 1 = (RowEvent.accesses d.events).length := by
  obtain ⟨pre, e, post, left, sa, right, hsplit, inside, count, matchedAcc, _⟩ := matched
  rw [only] at hsplit
  have hpre : pre = [] := by
    cases pre with
    | nil => rfl
    | cons p ps => simp at hsplit
  subst hpre
  simp only [List.nil_append] at hsplit
  have hse : Ev.atomicBegin z q g = e ∧ ([] : List (Ev Ty)) = post := List.cons.inj hsplit
  obtain ⟨rfl, rfl⟩ := hse
  have kind : sa.kind = .write := by
    simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matchedAcc
    exact matchedAcc.1.1.1.symm.trans (x.advance.binding_write record).1
  have inside2 : evAccesses d.widths d.context d.input 0 (.atomicBegin z q g) = left ++ sa :: right := inside
  have shape : evAccesses d.widths d.context d.input 0 (.atomicBegin z q g) =
      resolveAccesses d.widths d.context d.input q ++
        [⟨.read, resolve d.input q, false, some q, none⟩, ⟨.write, [bindingLoc z], false, none, none⟩] := rfl
  have hright : right = [] := by
    refine atomic_right_nil (shape.symm.trans inside2) ?_ rfl kind
    intro y hy
    rcases List.mem_append.mp hy with hh | hh
    · exact RowBinding.resolution_reads _ _ _ hh
    · rw [List.mem_singleton] at hh
      subst hh
      rfl
  subst hright
  have total := d.access_count
  rw [only] at total
  simp only [nodeAccesses, nodeAccessesFrom, List.append_nil] at total
  rw [inside2] at total
  simp [nodeAccesses, nodeAccessesFrom] at count
  simp at total
  omega

/-- After the last access of a row nothing more is stored. -/
theorem RowAccess.end_store {d : RowRun C P Ty} (x : RowAccess d)
    (last : (RowEvent.accesses x.prior).length + 1 = (RowEvent.accesses d.events).length) :
    x.after = d.store := by
  rcases remaining_records d.st.reach x.next x.rest with ⟨_, same⟩ | ⟨a, value, tail, more⟩
  · exact same.symm
  · exfalso
    have c2 : (RowEvent.accesses d.events).length =
        (RowEvent.accesses x.prior).length + (RowEvent.accesses x.added).length +
          ((RowEvent.accesses tail).length + 1) := by
      simp only [more, accesses_length_append, accesses_length_cons]
    have c3 : (RowEvent.accesses x.added).length = 1 := by
      rw [x.advance.one_access]
      rfl
    omega

/-- The control of an atomic begin names the state it waits for and the binder holds a
reference to it. -/
theorem atomic_control {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : P → Option (Nat × Nat)} {val : Valuation} {st0 : AState Ty} {node : Node Ty}
    {store : Store} {act : ActId} {ctl : Control P}
    (hc : controlMatches c fn prog nodeOf val st0 node.evs store act ctl = true) {x : String}
    {h : RPlace Ty} {g : List (RPlace Ty)} (hl : node.evs = [.atomicBegin x h g]) :
    ∃ o, ctl.waitingBinder node = some (x, ⟨.state o, []⟩) ∧
      store.root? (.binding act x) = some (.ref ⟨.state o, []⟩) := by
  have hl' : node.evs.getLast? = some (.atomicBegin x h g) := by rw [hl]; rfl
  unfold controlMatches at hc
  generalize nodeReleases c st0 node.evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  cases ctl
  case atomicBegin o _ n =>
    simp only [hl', Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨o, ?_, hc.2.1.1⟩
    simp [Control.waitingBinder, hl]
  case create k w v dest n =>
    cases k <;> simp [hl'] at hc
  all_goals simp [hl', Ev.goesOn, Ev.endsStep] at hc

end Records

namespace RowLastBinding

section Stores

variable {Ty : Type} [DecidableEq Ty]

/-- A state whose every valid holder has a witness or a reference into a frozen
value has its targets shared. -/
theorem targetsShared_of_witnesses {tc : TypeCells Ty} {val : Valuation} {store : Store}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {G : TargetMap} {a : AState Ty}
    (witnessed : ∀ g ∈ a.holders, g.invalid = none →
      HeldFrozen store act b g ∨ ∃ w : RowSelection Ty, w.Witness tc val act G store rt b g) :
    targetsShared tc val store rt b act G a = true := by
  unfold targetsShared
  apply List.all_eq_true.mpr
  intro g mem
  cases hv : g.invalid with
  | some _ => simp
  | none =>
    rcases witnessed g mem hv with ⟨held, stored, inside, ref⟩ | ⟨w, ⟨root, places, member, holds, qualified, known⟩, below⟩
    · cases held with
      | owned => cases inside
      | ref q ks => simp only [stored, Held.targets, inside, ref, Bool.and_self, Bool.true_or, Bool.or_true]
      | range q es ks => simp only [stored, Held.targets, inside, ref, Bool.and_self, Bool.true_or, Bool.or_true]
    simp only [Option.isSome_none, Bool.false_or, root, places]
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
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

/-- What a record of a reference tells of the reference it writes. -/
theorem capture_record {ts : List Place} {support : RefSupport} {sel : Sel}
    (h : recordSel ts support.base = some sel) :
    (sel.capture support.selectors).targets = some ts ∧ (sel.capture support.selectors).support = support ∧
      sel.places = ts := by
  obtain ⟨base, ks⟩ := support
  change recordSel ts base = some sel at h
  show (sel.capture ks).targets = some ts ∧ (sel.capture ks).support = ⟨base, ks⟩ ∧ sel.places = ts
  cases base with
  | none =>
    cases ts with
    | nil => simp [recordSel] at h
    | cons q rest =>
      cases rest with
      | nil =>
        simp only [recordSel, Option.some.injEq] at h
        subst h
        simp [Sel.capture, Held.targets, Held.support, Held.base, Held.selectors, Sel.places]
      | cons _ _ => simp [recordSel] at h
  | some b =>
    simp only [recordSel, Option.some.injEq] at h
    subst h
    simp [Sel.capture, Held.targets, Held.support, Held.base, Held.selectors, Sel.places]

theorem capture_targets_getD (sel : Sel) (ks : List Place) :
    (sel.capture ks).targets.getD [] = sel.places := by
  cases sel <;> rfl

theorem below_below (q : Place) (a b : List Nat) : (q.below a).below b = q.below (a ++ b) := by
  simp [Place.below, List.append_assoc]

theorem below_nil (q : Place) : q.below [] = q := by
  cases q
  simp [Place.below]

theorem get?_cons_isSome {s : Store} {r : Root} {i : Nat} {rest : Path}
    (h : (s.get? ⟨r, i :: rest⟩).isSome = true) :
    (∃ v, s.root? r = some (.owned v)) ∧ ∃ w, s.get? ⟨r, i :: rest⟩ = some (.owned w) := by
  cases hr : s.root? r with
  | none => simp [Store.get?, hr] at h
  | some hd =>
    cases hd with
    | owned v =>
      refine ⟨⟨v, rfl⟩, ?_⟩
      cases ha : v.at? (i :: rest) with
      | none => simp [Store.get?, hr, ha] at h
      | some w => exact ⟨w, by simp [Store.get?, hr, ha]⟩
    | ref p => simp [Store.get?, hr] at h
    | range b es => simp [Store.get?, hr] at h

/-- Every proper prefix of an existing place holds an owned value. -/
theorem owned_prefix {s : Store} {r : Root} {p : Path} (ex : s.placeExists ⟨r, p⟩ = true) :
    ∀ n < p.length, ∃ v, s.get? ⟨r, p.take n⟩ = some (.owned v) := by
  unfold Store.placeExists at ex
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at ex
  obtain ⟨⟨_, holds⟩, last⟩ := ex
  intro n hn
  cases n with
  | succ m =>
    cases p with
    | nil => simp at hn
    | cons i rest =>
      have hh : (s.get? ⟨r, (i :: rest).take (m + 1)⟩).isSome = true := by
        first
        | exact holds (m + 1) hn
        | simpa only [Store.holds] using holds (m + 1) hn
      simp only [List.take_succ_cons] at hh ⊢
      exact (get?_cons_isSome hh).2
  | zero =>
    cases p with
    | nil => simp at hn
    | cons i rest =>
      cases rest with
      | nil =>
        have hd : ([i] : List Nat).dropLast = [] := rfl
        simp only [List.getLast?_singleton, hd] at last
        cases hg : s.get? ⟨r, []⟩ with
        | none => simp [hg] at last
        | some x =>
          cases x with
          | owned v => exact ⟨v, by first | exact hg | simpa using hg⟩
          | ref q => simp [hg] at last
          | range b es => simp [hg] at last
      | cons j rest' =>
        have hh : (s.get? ⟨r, [i]⟩).isSome = true := by
          first
          | exact holds 1 (by simp only [List.length_cons]; omega)
          | simpa only [Store.holds] using holds 1 (by simp only [List.length_cons]; omega)
        obtain ⟨⟨v, hv⟩, _⟩ := get?_cons_isSome (rest := []) hh
        exact ⟨v, by first | exact hv | simpa [Store.get?] using hv⟩

omit [DecidableEq Ty] in
theorem route_field {tc : TypeCells Ty} {s : Store} {q : Place} {t : Ty} {i : Nat} {rest : Path}
    {v : Owned} (p1 : tc.primitive t = false) (p2 : tc.handle t = false) (he : tc.elem t = none)
    (hg : s.get? q = some (.owned v)) :
    RowEdit.route tc s q t (i :: rest) =
      (partTy tc t v i).bind fun a => RowEdit.route tc s (q.below [i]) a rest := by
  rw [RowEdit.route]
  simp [p1, p2, he, hg]

omit [DecidableEq Ty] in
theorem route_slot {tc : TypeCells Ty} {s : Store} {q : Place} {t e : Ty} {i j : Nat} {tail : Path}
    (p1 : tc.primitive t = false) (p2 : tc.handle t = false) (he : tc.elem t = some e) :
    RowEdit.route tc s q t (i :: j :: tail) =
      if i == Layout.slots then RowEdit.route tc s (q.below [i, j]) e tail else none := by
  rw [RowEdit.route]
  simp [p1, p2, he]

omit [DecidableEq Ty] in
/-- A route of a place through owned parents is the walk of its value. -/
theorem route_walk {tc : TypeCells Ty} {s : Store} :
    ∀ (n : Nat) (l : Path), l.length ≤ n → ∀ (q : Place) (t u : Ty),
      RowEdit.route tc s q t l = some u →
      (∀ k < l.length, ∃ v, s.get? (q.below (l.take k)) = some (.owned v)) →
      RowKept.walk tc s q t l = some u := by
  have nilc : ∀ (q : Place) (t u : Ty), RowEdit.route tc s q t [] = some u →
      RowKept.walk tc s q t [] = some u := by
    intro q t u h
    simp only [RowEdit.route, Option.some.injEq] at h
    subst h
    simp [RowKept.walk]
  intro n
  induction n with
  | zero =>
    intro l hl q t u h _
    cases l with
    | nil => exact nilc q t u h
    | cons i rest => simp at hl
  | succ n ih =>
    intro l hl q t u h own
    cases l with
    | nil => exact nilc q t u h
    | cons i rest =>
      have hrest : rest.length ≤ n := by simp only [List.length_cons] at hl; omega
      by_cases p1 : tc.primitive t = true
      · rw [RowEdit.route] at h
        simp [p1] at h
      by_cases p2 : tc.handle t = true
      · rw [RowEdit.route] at h
        simp [p2] at h
      have p1' : tc.primitive t = false := by simpa using p1
      have p2' : tc.handle t = false := by simpa using p2
      cases he : tc.elem t with
      | none =>
        cases hg : s.get? q with
        | none =>
          rw [RowEdit.route] at h
          simp [p1', p2', he, hg] at h
        | some x =>
          cases x with
          | owned v =>
            rw [route_field p1' p2' he hg] at h
            cases hp : partTy tc t v i with
            | none => simp [hp] at h
            | some a =>
              simp only [hp, Option.bind_some] at h
              have own' : ∀ k < rest.length,
                  ∃ v, s.get? ((q.below [i]).below (rest.take k)) = some (.owned v) := by
                intro k hk
                have := own (k + 1) (by simp only [List.length_cons]; omega)
                simpa [below_below] using this
              have fty : RowKept.fieldType tc s q t i = some a := by
                simp [RowKept.fieldType, hg, hp, p1', p2']
              rw [RowKept.walk_field he i rest, fty, Option.bind_some]
              exact ih rest hrest (q.below [i]) a u h own'
          | ref p =>
            rw [RowEdit.route] at h
            simp [p1', p2', he, hg] at h
          | range b es =>
            rw [RowEdit.route] at h
            simp [p1', p2', he, hg] at h
      | some e =>
        cases rest with
        | nil =>
          rw [RowEdit.route] at h
          simp [p1', p2', he] at h
        | cons j tail =>
          rw [route_slot p1' p2' he] at h
          by_cases hi : (i == Layout.slots) = true
          · rw [ite_eq_left hi] at h
            have hi' : i = Layout.slots := by simpa using hi
            obtain ⟨v, hv⟩ := own 0 (by simp)
            have hv' : s.get? q = some (.owned v) := by simpa [below_nil] using hv
            have own' : ∀ k < tail.length,
                ∃ v, s.get? ((q.below [i, j]).below (tail.take k)) = some (.owned v) := by
              intro k hk
              have := own (k + 2) (by simp only [List.length_cons]; omega)
              simpa [below_below] using this
            have htail : tail.length ≤ n := by simp only [List.length_cons] at hl; omega
            rw [RowKept.walk_slot he i j tail, ite_eq_left ⟨hi', by simp [p1', p2'], v, hv'⟩]
            exact ih tail htail (q.below [i, j]) e u h own'
          · rw [ite_eq_right hi] at h
            exact absurd h (by simp)

theorem typedAt_of_walk {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {r : Root}
    {p : Path} {t0 want : Ty} (h0 : rt r = some t0)
    (w : RowKept.walk tc s ⟨r, []⟩ t0 p = some want) : typedAt tc s rt want ⟨r, p⟩ = true := by
  have wr := RowKept.walk_root tc s ⟨r, p⟩ t0
  simp only at wr
  cases r <;> simp [typedAt, h0, wr, w]

/-- A place whose address has a type and which exists is of that type in its root. -/
theorem typedAt_of_address {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {q : Place}
    {t : Ty} (ty : RowEdit.addressTy tc s rt q = some t) (ex : s.placeExists q = true) :
    typedAt tc s rt t q = true := by
  obtain ⟨r, p⟩ := q
  unfold RowEdit.addressTy at ty
  cases h0 : rt r with
  | none => simp [h0] at ty
  | some t0 =>
    simp only [h0, Option.bind_some] at ty
    have owned := owned_prefix ex
    have w : RowKept.walk tc s ⟨r, []⟩ t0 p = some t :=
      route_walk p.length p (Nat.le_refl _) ⟨r, []⟩ t0 t ty
        (fun k hk => by simpa [below_nil, Place.below] using owned k hk)
    exact typedAt_of_walk h0 w

/-- A word position which exists is a word of its root. -/
theorem wordTyped_of_pos {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {q : Place}
    (word : RowEdit.wordPos tc s rt q = true) (ex : s.placeExists q = true) :
    wordTyped tc s rt tc.word q = true := by
  obtain ⟨⟨r, p⟩, ws, t, rfl, path, ty⟩ := wordPos_iff.mp word
  unfold RowEdit.addressTy at ty
  cases h0 : rt r with
  | none => simp [h0] at ty
  | some t0 =>
    simp only [h0, Option.bind_some] at ty
    have owned := owned_prefix (r := r) (p := p ++ ws) ex
    have w : RowKept.walk tc s ⟨r, []⟩ t0 p = some t :=
      route_walk p.length p (Nat.le_refl _) ⟨r, []⟩ t0 t ty (fun k hk => by
        have pos := List.length_pos_iff.mpr (wordPath_ne path)
        have here := owned k (by simp only [List.length_append]; omega)
        rw [List.take_append_of_le_length (Nat.le_of_lt hk)] at here
        simpa [below_nil, Place.below] using here)
    exact wordTyped_iff.mpr ⟨⟨r, p⟩, ws, t0, t, rfl, path, rfl, h0,
      (RowKept.walk_root tc s ⟨r, p⟩ t0).trans w⟩

/-- A reference to a placed selection which exists is typed there, as a part of its root's type
or as a word. -/
theorem bound_of_placed {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {act : ActId} {n : String} {t : Ty} {q : Place} {ks : List Place}
    (root : s.root? (.binding act n) = some (.ref q ks))
    (placed : RowEdit.selectionPlaced tc s rt t (.one q) = true) (ex : s.placeExists q = true) :
    bindingTyped tc s rt act t n = true ∨ bindingWord tc s rt act t n = true := by
  rcases selectionPlaced_one.mp placed with ty | ⟨rfl, word⟩
  · left
    simp only [bindingTyped, root]
    exact typedAt_of_address ty ex
  · right
    simp only [bindingWord, root]
    exact wordTyped_of_pos word ex

/-- A reference variable's reference into a frozen value is at a typed position:
its places are, and a range's elements fit the element type of its declared
type. -/
theorem holderTyped_frozen {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} (closed : RowEdit.ClosedTypes rt)
    {b : Body Ty} {act : ActId} {h : Holder Ty} {sel : Sel} {ks holes : List Place}
    (root : s.root? (.binding act h.name) = some (sel.capture ks)) (frozen : ∀ q ∈ sel.places, q.root.isFrozen = true)
    (fits : heldFits tc s holes b h.name (sel.capture ks) = true) : holderTyped tc s rt b act h = true := by
  unfold heldFits at fits
  split at fits
  · rename_i t decl
    rw [show holderTyped tc s rt b act h = (bindingTyped tc s rt act t h.name ||
      (h.targets.any (Loc.mayWord b) && bindingWord tc s rt act t h.name)) by
        unfold holderTyped
        rw [decl]]
    refine Bool.or_eq_true_iff.mpr (.inl ?_)
    cases sel with
    | one q =>
      have root : s.root? (.binding act h.name) = some (.ref q ks) := root
      simp only [bindingTyped, root]
      exact RowEdit.typedAt_frozen closed (frozen q (List.mem_singleton_self q))
    | elems c es =>
      have root : s.root? (.binding act h.name) = some (.range c es ks) := root
      have fits := (Bool.and_eq_true_iff.mp fits).1
      simp only [Sel.capture, Held.sel?, selFitsExcept] at fits
      split at fits
      · rename_i e ranged
        have elem : tc.elem t = some e := by
          unfold TypeCells.rangeElem? at ranged
          split at ranged
          · cases ranged
          · exact ranged
        simp only [bindingTyped, root, elem]
        exact List.all_eq_true.mpr fun q hq => RowEdit.typedAt_frozen closed (frozen q hq)
      · cases fits
  · cases fits

/-- A reference variable that holds a qualified selection of existing places has typed
positions. -/
theorem holderTyped_of_held {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {b : Body Ty} {act : ActId} {h : Holder Ty} {held : Held}
    (root : s.root? (.binding act h.name) = some held)
    (qualified : held.qualified tc s rt b h = true)
    (exist : (held.targets.getD []).all s.placeExists = true) :
    holderTyped tc s rt b act h = true := by
  obtain ⟨t, sel, decl, hsel, typed⟩ := qualified_iff.mp qualified
  simp only [holderTyped, decl]
  have ranged {c : RunBase} {es : List Place} (z : sel = .elems c es) :
      RowEdit.selectionTyped tc s rt t sel = true := by
    subst z
    rcases typed with typed | ⟨_, placed⟩
    · exact typed
    · rwa [selectionPlaced_elems] at placed
  cases held with
  | owned v => simp [Held.sel?] at hsel
  | ref q =>
    simp only [Held.sel?, Option.some.injEq] at hsel
    subst hsel
    simp [Held.targets] at exist
    rcases typed with typed | ⟨mark, placed⟩
    · simp only [RowEdit.selectionTyped, beq_iff_eq] at typed
      refine Bool.or_eq_true_iff.mpr (.inl ?_)
      simp only [bindingTyped, root]
      exact typedAt_of_address typed exist
    · refine Bool.or_eq_true_iff.mpr ((bound_of_placed root placed exist).imp id fun word => ?_)
      exact Bool.and_eq_true_iff.mpr ⟨mark, word⟩
  | range b' es =>
    simp only [Held.sel?, Option.some.injEq] at hsel
    have typed := ranged hsel.symm
    subst hsel
    obtain ⟨t', e, _, _, hre, _, addr⟩ := RowEdit.range_types typed
    have elem : tc.elem t = some e := by
      unfold TypeCells.rangeElem? at hre
      split at hre <;> first | contradiction | exact hre
    refine Bool.or_eq_true_iff.mpr (.inl ?_)
    simp only [bindingTyped, root, elem, List.all_eq_true]
    simp only [Held.targets, Option.getD_some, List.all_eq_true] at exist
    exact fun q hq => typedAt_of_address (addr q hq) (exist q hq)

end Stores


section Conclusion

/-- The last binding at the access `x` of a holder valid at a later event
boundary selects a valid, existing, typed place at the cut just after its
write, from the induction on the row's accesses and the places the formation
selects at that access (`FormedPlacesPresentAt`), which a boundary induction
supplies access by access. -/
theorem rowLastBinding_at {C P Ty : Type} [Code C P] [DecidableEq Ty] (induct : RowSharingInduction)
    (d : RowContext C P Ty) (x : RowAccess d.toRowRun) (h : Holder Ty)
    (present : FormedPlacesPresentAt d x) (matched : x.Matched) (survives : x.SurvivesTo h)
    (binds : BindsRoot (.binding d.f.act h.name) x.added) :
    (∃ w, RowSelected d.toRowRun h x.after (x.prior ++ x.added) w) ∨
      ∃ held, RowFrozen d.toRowRun h x.after (x.prior ++ x.added) held := by
  obtain ⟨pre', s', prior', cut', hmem', hvalid, tail, htail, notBound⟩ := survives
  obtain ⟨ts, base, record⟩ := binds
  have user : machineName h.name = false := d.toRowRun.prefix_user cut'.1 hmem'
  have reach : (RowEvent.accesses x.prior).length < (RowEvent.accesses prior').length := by
    have one : (RowEvent.accesses (x.prior ++ x.added)).length = (RowEvent.accesses x.prior).length + 1 := by
      simp only [RowEvent.accesses, List.filterMap_append, List.length_append]
      change (RowEvent.accesses x.prior).length + (RowEvent.accesses x.added).length = _
      rw [x.advance.one_access]
      rfl
    rw [htail, accesses_length_append, one]
    omega
  have grows : ∀ {a b : List (Ev Ty)}, a <+: b → (d.captures a).accesses ≤ (d.captures b).accesses := by
    intro a b ⟨t, ht⟩
    rw [(d.capturePositions a).2.1, (d.capturePositions b).2.1, ← ht, (d.capturePositions a).2.2.2 t,
      List.length_append]
    exact Nat.le_add_right _ _
  have atCut : (RowEvent.accesses prior').length = (d.captures pre').accesses := by
    rw [(d.capturePositions pre').2.1]
    exact cut'.2.1
  have records := d.toRowRun.source_records
  rcases records.2 x _ ts base record with transfer | atomic | ⟨pre, e, post, i, name, split, slot, root, source⟩
  · exfalso
    have no := d.toRowRun.nonargument_not_transfer (x := h.name) (fun i he => by
      rw [he, Creation.argument_machine] at user
      contradiction) ts base
    simp [no] at transfer
  · obtain ⟨z, q, g, last, rootEq⟩ := atomicBindMatches_root atomic
    have hname : h.name = z := by simpa using rootEq
    subst hname
    have he : Ev.atomicBegin h.name q g ∈ d.node.evs := Ev.mem_of_getLast? last
    have only := d.toRowRun.atomic_only he
    have lastAcc := x.atomic_last matched only record
    have xend : x.after = d.store := x.end_store lastAcc
    have hpre : pre' = [Ev.atomicBegin h.name q g] := by
      obtain ⟨t', ht'⟩ := cut'.1
      rw [only] at ht'
      cases pre' with
      | nil =>
        exfalso
        have zero : (d.captures ([] : List (Ev Ty))).accesses = 0 := by
          rw [(d.capturePositions []).2.1]
          rfl
        omega
      | cons a rest =>
        cases rest with
        | nil =>
          simp at ht'
          rw [ht'.1]
        | cons b rest' => simp at ht'
    subst hpre
    obtain ⟨G, shares⟩ := d.shares
    have boundaries := (induct framesDistinct rowComparisonSound rowPrefixCorrespondence
      RowBinding.rowBindingShares RowEditAccess.rowEditShares RowPop.rowPopShares).1 C P Ty d G shares
    have witnessed := boundaries [Ev.atomicBegin h.name q g] s' prior' cut' h hmem' hvalid
    have hs : s' = d.store := by
      obtain ⟨_, count, row, _, rest⟩ := cut'
      have total : (RowEvent.accesses d.events).length = (RowEvent.accesses prior').length := by
        rw [d.toRowRun.access_count, only]
        exact count.symm
      rcases remaining_records d.st.reach row rest with ⟨_, same⟩ | ⟨a', v', tail', more⟩
      · exact same.symm
      · exfalso
        have c2 : (RowEvent.accesses d.events).length =
            (RowEvent.accesses prior').length + ((RowEvent.accesses tail').length + 1) := by
          simp only [more, accesses_length_append, accesses_length_cons]
        omega
    have hsx : s' = x.after := hs.trans xend.symm
    subst hsx
    have begins : d.node.beginsAtomic = true := by simp [Node.beginsAtomic, only]
    have acts := (d.toRowRun.asWhole begins).stepChecks.1
    simp only [stepActs, Bool.and_eq_true] at acts
    obtain ⟨o, waiting, state⟩ := atomic_control acts.2 only
    rcases witnessed with ⟨held, stored, inside, _⟩ | ⟨w, wit⟩
    · rw [xend, state] at stored
      cases stored
      cases inside
    have wroot := wit.1.1
    rw [xend, state] at wroot
    have hheld : w.held = .ref ⟨.state o, []⟩ := (Option.some.inj wroot).symm
    have htargets : w.targets = [⟨.state o, []⟩] := by
      have hp := wit.1.2.1
      rw [hheld] at hp
      simp only [Held.targets, Option.some.injEq] at hp
      exact hp.symm
    have exist : w.targets.all x.after.placeExists = true := by
      rw [htargets]
      first
      | rfl
      | simp [Store.placeExists, Store.rootExists]
    have hqual := wit.1.2.2.2.2.1
    have typed : holderTyped d.R.tc x.after (d.R.rootTy d.st.frames x.after) d.b d.f.act h = true :=
      holderTyped_of_held wit.1.1 hqual (by rw [wit.1.2.1]; exact exist)
    refine .inl ⟨w, RowSelected.intro (d := d.toRowRun) wit.1.1 wit.1.2.1 wit.1.2.2.1 wit.1.2.2.2.1
      exist (x.valid_at_bind record) typed ?_ hqual wit.1.2.2.2.2.2⟩
    intro _
    obtain ⟨t, sel, decl, hsel, _⟩ := qualified_placed hqual
    have mem : (⟨.state o, []⟩ : Place) ∈
        selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name := by
      unfold selectionHoles
      rw [waiting]
      simp [referentHoles]
    have ex := RowKept.exempt (q := (⟨.state o, []⟩ : Place)) mem
      (ov_covers_iff.mpr ⟨rfl, [], rfl⟩)
    rw [hheld]
    have fit : holdsFitExcept d.R.tc x.after t ⟨.state o, []⟩
        (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) = true := by
      unfold holdsFitExcept
      first
      | simp only [ex, Bool.true_or]
      | simp [ex]
    simp only [heldFits, decl, Held.sel?, selFitsExcept, selectorRootsLive, Held.selectors, List.all_nil,
      Bool.and_true]
    exact fit
  · have eqn : h.name = name := by simpa using root
    subst eqn
    have bound : h.name ∈ e.boundRefs := List.mem_of_getElem? slot
    have he : e ∈ d.node.evs := by simp [split]
    obtain ⟨s, prior, before⟩ := d.toRowRun.boundary_exists pre ⟨e :: post, split.symm⟩
    obtain ⟨u, later, after⟩ := d.toRowRun.boundary_exists (pre ++ [e]) ⟨post, by simp [split]⟩
    have forms := ((rowPrefixBindings C P Ty d).2 pre s prior before).2 e post split
    obtain ⟨G, shares⟩ := d.shares
    have boundaries := (induct framesDistinct rowComparisonSound rowPrefixCorrespondence
      RowBinding.rowBindingShares RowEditAccess.rowEditShares RowPop.rowPopShares).1 C P Ty d G shares
    have shared := targetsShared_of_witnesses
      (fun g hg hv => boundaries pre s prior before g hg hv)
    have unique := framesDistinct C P Ty d.R d.m d.strand d.st d.f d.reached d.running
    obtain ⟨lowerX, indexX, _⟩ := RowAccess.sourceAt_parts source
    have within : i < e.boundRefs.length := (List.getElem?_eq_some_iff.mp slot).1
    -- The boundary the holder survives to lies after the binding event.
    obtain ⟨post', hpre', hpost'⟩ : ∃ post', pre' = pre ++ e :: post' ∧ post' <+: post := by
      have whole : pre ++ [e] <+: d.node.evs := ⟨post, by simp [split]⟩
      rcases Nat.lt_or_ge pre.length pre'.length with lt | ge
      · obtain ⟨post', hp⟩ := List.prefix_of_prefix_length_le whole cut'.1 (by simp; omega)
        refine ⟨post', by simp [← hp], ?_⟩
        have within' := cut'.1
        rw [← hp, split, show pre ++ e :: post = (pre ++ [e]) ++ post by simp] at within'
        exact (List.prefix_append_right_inj (pre ++ [e])).mp within'
      · exfalso
        have pp : pre' <+: pre := List.prefix_of_prefix_length_le cut'.1 ⟨e :: post, split.symm⟩ ge
        have := grows pp
        omega
    subst hpre'
    obtain ⟨rest, hrest⟩ := hpost'
    have free : h.name ∉ post'.flatMap refWrites := by
      intro mem
      obtain ⟨e', he', hw⟩ := List.mem_flatMap.mp mem
      have he'node : e' ∈ d.node.evs := by simp [split, ← hrest, he']
      unfold refWrites at hw
      rcases List.mem_append.mp hw with src | atom
      · obtain ⟨pre'', post'', hpost⟩ := List.append_of_mem he'
        have split' : d.node.evs = (pre ++ e :: pre'') ++ e' :: (post'' ++ rest) := by
          simp [split, ← hrest, hpost]
        obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp src
        obtain ⟨w, ts', base', src'⟩ :=
          records.1 (pre ++ e :: pre'') e' (post'' ++ rest) split' i' h.name hi'
        obtain ⟨lowerW, indexW, recordW⟩ := RowAccess.sourceAt_parts src'
        have withinW : i' < e'.boundRefs.length := (List.getElem?_eq_some_iff.mp hi').1
        have upto : (d.captures ((pre ++ e :: pre'') ++ [e'])).accesses ≤ (d.captures (pre ++ e :: post')).accesses :=
          grows ⟨post'', by simp [hpost]⟩
        have mono : (d.captures (pre ++ [e])).accesses ≤ (d.captures (pre ++ e :: pre'')).accesses := by
          have c1 := (d.capturePositions (pre ++ [e])).2.1
          have c2 := (d.capturePositions (pre ++ e :: pre'')).2.1
          have c3 := (d.capturePositions (pre ++ [e])).2.2.2 pre''
          have eq : (pre ++ [e]) ++ pre'' = pre ++ e :: pre'' := by simp
          rw [eq] at c3
          rw [c1, c2, c3, List.length_append]
          exact Nat.le_add_right _ _
        have lt : (RowEvent.accesses x.prior).length < (RowEvent.accesses w.prior).length := by omega
        have early : (RowEvent.accesses w.prior).length < (RowEvent.accesses prior').length := by omega
        exact notBound (RowAccess.later_binds_to x w cut' lt early htail ⟨ts', base', recordW⟩)
      · have hat : ∃ y p g, e' = .atomicBegin y p g := by
          cases e' <;> first | exact ⟨_, _, _, rfl⟩ | (simp at atom)
        obtain ⟨y, p, g, rfl⟩ := hat
        have only := d.toRowRun.atomic_only he'node
        have eIn : e ∈ [Ev.atomicBegin y p g] := by rw [← only]; exact he
        have eq : e = .atomicBegin y p g := List.mem_singleton.mp eIn
        subst eq
        simp [Ev.boundRefs] at bound
    have fold : (d.captures (pre ++ e :: post')).input = post'.foldl (fun s e => (evStep d.context s e).1)
        (evStep d.context (d.captures pre).input e).1 := by
      rw [(d.capturePositions (pre ++ e :: post')).2.2.1, (d.capturePositions pre).2.2.1, List.foldl_append]
      rfl
    rw [fold] at hmem'
    have member := EntryHolder.earlier_of_unbound d.context post' free hvalid hmem'
    obtain ⟨sel, pick, write, roots, sibs, wit⟩ :=
      RowBinding.binding_witness_at (d := d) x before after forms records shared member bound slot source unique
    obtain ⟨ht, hb, hp⟩ := capture_record pick
    have pres := present h.name ts base (sel.capture base.selectors)
      (List.mem_flatMap.mpr ⟨e, he, bound⟩) record ht hb
    have exist : sel.places.all x.after.placeExists = true := by
      apply List.all_eq_true.mpr
      intro q hq
      rw [write, placeExists_setRoot_other _ _ _ (roots q hq)]
      exact List.all_eq_true.mp pres.1 q (hp ▸ hq)
    have exist' : ((sel.capture base.selectors).targets.getD []).all x.after.placeExists = true := by
      rw [capture_targets_getD]
      exact exist
    have fit : (sel.places.all (outsideAct d.f.act) &&
        (sel.capture base.selectors).base.all (fun b => outsideAct d.f.act b.toPlace)) = true →
        heldFits d.R.tc x.after (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) d.b h.name
          (sel.capture base.selectors) = true := by
      intro outside
      have base' : (sel.capture base.selectors).base = base.base := congrArg RefSupport.base hb
      have outside' : (ts.all (outsideAct d.f.act) && base.base.all (fun b => outsideAct d.f.act b.toPlace)) = true := by
        rw [← hp, ← base']
        exact outside
      have same : ∀ q ∈ sel.places, x.after.get? q = x.before.get? q := by
        intro q hq
        rw [write]
        exact get?_setRoot_other _ _ _ (roots q hq)
      have sameKeys : ∀ q ∈ base.selectors, x.after.get? q = x.before.get? q := by
        intro q hq
        rw [write]
        exact get?_setRoot_other _ _ _ (pres.2.1 q hq)
      exact (heldFits_capture_same same sameKeys).trans (pres.2.2 outside')
    rcases wit with ⟨held, stored, inside, ref⟩ | ⟨l, mem, wit⟩
    · have root : x.after.root? (.binding d.f.act h.name) = some (sel.capture base.selectors) := by
        rw [write, Store.root?_setRoot_self]
      obtain rfl : sel.capture base.selectors = held := Option.some.inj (root.symm.trans stored)
      have frozen : ∀ q ∈ sel.places, q.root.isFrozen = true := fun q hq =>
        (ov_place_frozen sibs hq).trans ((RowBinding.capture_frozen sel _).symm.trans inside)
      have fit := fit (Bool.and_eq_true_iff.mpr
        ⟨List.all_eq_true.mpr fun q hq => RowEdit.outside_frozen (frozen q hq), by
          cases sel with
          | one => rfl
          | elems c es => exact RowEdit.outside_frozen (act := d.f.act) (q := c.toPlace) inside⟩)
      exact .inr ⟨_, stored, inside, ref, exist', x.valid_at_bind record, holderTyped_frozen (fun _ => rfl) stored frozen fit, fit⟩
    exact .inl ⟨⟨sel.capture base.selectors, sel.places, l⟩,
      RowSelected.intro (d := d.toRowRun) wit.1.1 wit.1.2.1 wit.1.2.2.1 wit.1.2.2.2.1 exist
        (x.valid_at_bind record) (holderTyped_of_held wit.1.1 wit.1.2.2.2.2.1 exist') fit
        wit.1.2.2.2.2.1 wit.1.2.2.2.2.2⟩

/-- The last binding of a holder valid at a later event boundary selects a
valid, existing, typed place at the cut just after its write, from the induction on the row's
accesses and the places the formation selects (`rowLastBinding_at`). -/
theorem rowLastBinding_of (induct : RowSharingInduction) (present : RowFormedPlacesPresent) :
    RowLastBinding := by
  intro C P Ty _ _ d x h matched survives binds
  exact rowLastBinding_at induct d.toRowContext x h (present C P Ty d x) matched survives binds

end Conclusion

end RowLastBinding
end Kernel
