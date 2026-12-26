import Whitefoot.OwnProofs.ExitFrames
import Whitefoot.OwnProofs.Narrowing

/-!
# Part L4, block F, part 4: the frames that wait on calls

The shared conditions (#1082) compare each write against a fixed view of
the waiting frame. `WaitingStackOrder` (#1146) separates earlier callers
from later activations. Two statements (#1144) carry the
frames that wait through a step. `WaitingDestApart` keeps a saved destination
strictly apart from what the callee may write, which only narrows
(`waitingDestApart`, here). `SuspendedFramesAgree` gives the frames below the
running one after a row (`Suspended.lean`). `createKeepsSuspended` (#1145, `WaitingCreate.lean`) removes
the exemption for a pending handle after the creation writes the object's
state and the handle, with no hypothesis.

See "Block F's parts" in `research/investigations/spec-redesign/LEAN-L4.md`.
-/

namespace Kernel

variable {p q : Place}

private theorem properPrefix_of_cover {t : Place} (h : p.covers q = true)
    (ht : machineRel.properPrefix q t = true) : machineRel.properPrefix p t = true := by
  obtain ⟨hr, hp⟩ := ov_covers_iff.mp h
  simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.isPrefixOf_iff_prefix] at ht ⊢
  exact ⟨⟨hr.symm.trans ht.1.1, Nat.lt_of_le_of_lt hp.length_le ht.1.2⟩, ov_prefix_trans hp ht.2⟩

theorem coverHeld_of_cover {act : ActId} {opened : Bool} {ws : List Place} (h : p.covers q = true)
    (hc : coverHeld act opened ws p = true) : coverHeld act opened ws q = true := by
  unfold coverHeld at hc ⊢
  rw [(ov_covers_iff.mp h).1]
  rcases Bool.or_eq_true_iff.mp hc with localRoot | covered
  · exact Bool.or_eq_true_iff.mpr (.inl localRoot)
  · obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp covered
    exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨x, hx, ov_covers_trans hxp h⟩))

theorem protectHeld_of_cover {refs : List Held} (h : p.covers q = true)
    (hc : protectHeld refs p = true) : protectHeld refs q = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨hs, hk⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc x hx)
  obtain ⟨ht, hb⟩ := Bool.and_eq_true_iff.mp hs
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · refine List.all_eq_true.mpr fun t mem => ?_
    have old := List.all_eq_true.mp ht t mem
    cases e : machineRel.properPrefix q t with
    | false => rfl
    | true => simp [properPrefix_of_cover h e] at old
  · cases e : x.base with
    | none => rfl
    | some b =>
      change (!q.covers b) = true
      cases eq : q.covers b with
      | false => rfl
      | true => simp [e, ov_covers_trans h eq] at hb
  · simp only [Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hk ⊢
    intro k mem
    cases eq : q.covers k with
    | false => rfl
    | true =>
      have old := hk k mem
      rw [ov_covers_trans h eq] at old
      cases old

theorem liveHeld_of_cover {act : ActId} {live : List String} (h : p.covers q = true)
    (hc : liveHeld act live p = true) : liveHeld act live q = true := by
  unfold liveHeld
  rw [(ov_covers_iff.mp h).1]
  exact hc

theorem apartFromDest_of_cover {d : List Place} (h : p.covers q = true)
    (hc : apartFromDest d p = true) : apartFromDest d q = true := by
  simp [apartFromDest] at hc ⊢
  intro x hx
  exact ov_apart_of_covers (hc x hx) (ov_covers_refl x) h

/-- Each conjunct can be used independently at a step. -/
theorem WaitingView.parts {v : WaitingView} (h : v.allows p = true) :
    coverHeld v.act v.opened v.writes p = true ∧ liveHeld v.act v.live p = true ∧
      apartFromDest v.dests p = true := by
  simpa only [WaitingView.allows, Bool.and_eq_true, and_assoc] using h

theorem WaitingView.allows_of_cover {v : WaitingView} (h : p.covers q = true)
    (hc : v.allows p = true) : v.allows q = true := by
  obtain ⟨cov, live, dest⟩ := WaitingView.parts hc
  simp only [WaitingView.allows, Bool.and_eq_true]
  exact ⟨⟨coverHeld_of_cover h cov, liveHeld_of_cover h live⟩, apartFromDest_of_cover h dest⟩

theorem WaitingView.allowsStructural_of_cover {v : WaitingView} (h : p.covers q = true)
    (hc : v.allowsStructural p = true) : v.allowsStructural q = true := by
  simp only [WaitingView.allowsStructural, Bool.and_eq_true] at hc ⊢
  exact ⟨coverHeld_of_cover h hc.1, protectHeld_of_cover h hc.2⟩

/-- Preparing arguments or handing them over may reorder or duplicate
writes. Each new place needs just one covering old place. -/
def WritesNarrow (old new : List Place) : Prop :=
  ∀ q ∈ new, ∃ p ∈ old, p.covers q = true

variable {old new : List Place}

theorem WritesNarrow.keeps (h : WritesNarrow old new) {v : WaitingView}
    (ok : old.all v.allows = true) : new.all v.allows = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨y, hy, cov⟩ := h x hx
  exact WaitingView.allows_of_cover cov (List.all_eq_true.mp ok y hy)

theorem WritesNarrow.keepsStructural (h : WritesNarrow old new) {v : WaitingView}
    (ok : old.all v.allowsStructural = true) : new.all v.allowsStructural = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨y, hy, cov⟩ := h x hx
  exact WaitingView.allowsStructural_of_cover cov (List.all_eq_true.mp ok y hy)

/-- Carry the actual destination unchanged, even for a whole primitive
binding for which the ordinary waiting check needs no separation. -/
theorem WritesNarrow.apart (h : WritesNarrow old new) {d : Place}
    (ok : old.all (apartFromDest [d]) = true) : new.all (apartFromDest [d]) = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨y, hy, cov⟩ := h x hx
  exact apartFromDest_of_cover cov (List.all_eq_true.mp ok y hy)

/-! ## Strict separation when an update enters its callee -/

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

/-- The argument and row comparisons at the last event both see the
state after all preceding events. -/
private theorem checkedLast {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {fn j : Nat} {c : Ctx Ty} {a : AState Ty} {node : Node Ty} {e : Ev Ty}
    {ok : Nat → Body Ty → Ctx Ty → AState Ty → Ev Ty → Bool}
    (args : programArgsApart tc pr prog = true)
    (all : programEvsAll tc pr prog ok = true) (lookup : nodeAt? tc prog pr fn j = some (c, a, node))
    (last : node.evs.getLast? = some e) :
    argumentsApart c (stateBeforeLast c a node.evs) e = true ∧
    ok fn c.body c (stateBeforeLast c a node.evs) e = true := by
  obtain ⟨b, hb, hi, hn, rfl⟩ := nodeAt?_some lookup
  obtain ⟨hfn, _⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨hjidx, _⟩ := List.getElem?_eq_some_iff.mp hn
  let c := ctxAt tc (pr fn) b j
  let step := fun (z : Bool × AState Ty) (d : Ev Ty) =>
    (z.1 && ok fn b c z.2 d, (evStep c z.2 d).1)
  have state (ds : List (Ev Ty)) (z : Bool × AState Ty) :
      (ds.foldl step z).2 = ds.foldl (fun s d => (evStep c s d).1) z.2 := by
    induction ds generalizing z with
    | nil => rfl
    | cons d ds ih => exact ih (step z d)
  unfold programArgsApart at args
  unfold programEvsAll at all
  have af := List.all_eq_true.mp args fn (List.mem_range.mpr hfn)
  have hf := List.all_eq_true.mp all fn (List.mem_range.mpr hfn)
  simp only [hb] at af hf
  have aj := List.all_eq_true.mp af j (List.mem_range.mpr hjidx)
  have hj := List.all_eq_true.mp hf j (List.mem_range.mpr hjidx)
  simp only [hi, hn, Option.bind_some, id] at aj hj
  change nodeArgsApart c a node.evs = true at aj
  change (node.evs.foldl step (true, a)).1 = true at hj
  have splitLast (xs : List (Ev Ty)) (h : xs.getLast? = some e) : xs = xs.dropLast ++ [e] := by
    induction xs with
    | nil => cases h
    | cons x xs ih =>
      cases xs with
      | nil => cases h; rfl
      | cons => exact congrArg (List.cons x) (ih h)
  have lastArgs (ds : List (Ev Ty)) (s : AState Ty) (h : nodeArgsApart c s (ds ++ [e]) = true) :
      argumentsApart c (ds.foldl (fun a d => (evStep c a d).1) s) e = true := by
    induction ds generalizing s with
    | nil => simpa [nodeArgsApart] using h
    | cons d ds ih =>
      simp only [List.cons_append, nodeArgsApart, Bool.and_eq_true] at h
      exact ih _ h.2
  rw [splitLast _ last] at aj
  rw [splitLast _ last, List.foldl_append, List.foldl_cons, List.foldl_nil] at hj
  have ht := (Bool.and_eq_true_iff.mp hj).2
  change ok fn b c (node.evs.dropLast.foldl step (true, a)).2 e = true at ht
  rw [state] at ht
  exact ⟨lastArgs _ a aj, ht⟩

/-- A consuming update compares its first argument with the original
reference argument. Locate the latter after filtering out literals. -/
private theorem consumedApart {c : Ctx Ty} {sa : AState Ty} {target q : RPlace Ty}
    {fa : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {l r : Loc Ty}
    (checked : argumentsApart c sa (.update target fa args ws) = true)
    (take : targetConsumed c target = true) (arg : Arg.ref q ∈ args)
    (hl : l ∈ resolve sa target) (hr : r ∈ resolve sa q) :
    overlapsLoc c.tc c.proves l r = false := by
  let places := (Ev.update target fa args ws).argPlaces c
  let sel := places.map fun (k, p) => (k, resolve sa p)
  have head : sel[0]? = some (true, resolve sa target) := by
    simp [sel, places, Ev.argPlaces, take]
  have mem : (false, resolve sa q) ∈ sel.tail := by
    simp only [sel, places, Ev.argPlaces, List.map_cons, List.tail_cons]
    refine List.mem_map.mpr ⟨(false, q), ?_, rfl⟩
    exact List.mem_filterMap.mpr ⟨.ref q, arg, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  have other : sel[i + 1]? = some (false, resolve sa q) := by
    simpa only [sel, places, Ev.argPlaces, List.map_cons, List.tail_cons,
      List.getElem?_cons_succ] using hi
  obtain ⟨h₀, _⟩ := List.getElem?_eq_some_iff.mp head
  obtain ⟨h₁, _⟩ := List.getElem?_eq_some_iff.mp other
  unfold argumentsApart at checked
  replace checked := (Bool.and_eq_true_iff.mp checked).1
  have pair := List.all_eq_true.mp (List.all_eq_true.mp checked 0 (List.mem_range.mpr h₀))
    (i + 1) (List.mem_range.mpr h₁)
  dsimp only [sel, places] at head other
  simp only [head, other, show (0 == i + 1) = false by simp, Bool.false_or] at pair
  simpa using List.all_eq_true.mp (List.all_eq_true.mp pair l hl) r hr

/-- The target used at entry is the one saved by the actual row, including
any earlier rebinding in this node. No store reached later is consulted. -/
theorem UpdatePush.selected (u : UpdatePush R) :
    resolvePlace u.ctx.tc u.ctx.body (R.val u.before u.caller) u.store u.caller.act u.target =
      some (.one u.dest) := by
  obtain ⟨_, _, hs⟩ := stepBy_next u.step.2.2.2.1
  have run : RunningFrame R.code R.env u.before u.strand u.st u.caller :=
    ⟨u.step.1.2.2.1, (stepStrand_next_shape hs).1, u.step.2.2.1, u.pending, u.mode, u.callers, u.frames⟩
  obtain ⟨fn, j, point, rz⟩ := realizes_at u.step.1.1 run
  rw [u.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  have res := u.result
  unfold Realized.result at res
  rw [res] at rz
  obtain ⟨c, a, node, here, _, leaves⟩ := stepRealizes_ok rz
  simp only [u.lookup, Option.some.injEq, Prod.mk.injEq] at here
  obtain ⟨rfl, rfl, rfl⟩ := here
  obtain ⟨_, d, hd, sel⟩ := callArgsMatch_update u.last (stepLeaves_parts leaves).callArgsMatch
  rw [(List.cons.inj hd).1]
  exact sel

/-- For a consumption the selected target of the reference argument
covers the write. For a copy the comparison reaches the substituted
write itself. In each case the call proof supplies soundness for the
two locations that the checker actually compares. -/
def updateWriteSelection {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (sa : AState Ty)
    (target : RPlace Ty) (body : Body Ty) (actuals : List (Arg Ty)) (dest w : Place) : Prop :=
  ∃ i path l, (i, RowCat.writes, path) ∈ substRow body actuals 1 ∧ l ∈ resolve sa target ∧
    if targetConsumed c target then
      ∃ q r x, actuals[i]? = some (.ref q) ∧ r ∈ resolve sa q ∧ Place.covers x w = true ∧
        (overlapsLoc c.tc c.proves l r = false → dest.overlaps x = false)
    else
      ∃ r ∈ resolve sa path, overlapsLoc c.tc c.proves l r = false → dest.overlaps w = false

/-- The call proof supplies the selections behind each entry write. -/
def UpdatePush.writeSelections (u : UpdatePush R) : Prop :=
  let sa := stateBeforeLast u.ctx u.input u.node.evs
  ∀ w ∈ writeEntryPlaces u.after.store u.body u.callee.act,
    updateWriteSelection u.ctx sa u.target u.body u.actuals u.dest w

/-- Strict separation at one update push, from the selections behind its
entry writes. The selection obligation belongs to the call proof and is
independent of the waiting-frame induction. -/
theorem updateEntryApart_of_push (u : UpdatePush R)
    (selections : resolvePlace u.ctx.tc u.ctx.body (R.val u.before u.caller) u.store u.caller.act
      u.target = some (.one u.dest) → u.writeSelections) :
    (writeEntryPlaces u.after.store u.body u.callee.act).all (apartFromDest [u.dest]) = true := by
  obtain ⟨_, _, args, _, _, _, _, compared, _⟩ := u.step.1.1
  unfold refArgsApart at compared
  obtain ⟨ha, checked⟩ := checkedLast args compared u.lookup u.last
  simp only [Ev.calledRow, u.declared, Option.map_some, Bool.and_eq_true] at checked
  refine List.all_eq_true.mpr fun w hw => ?_
  obtain ⟨i, path, l, entry, hl, sel⟩ := selections u.selected w hw
  suffices sep : u.dest.overlaps w = false by simpa [apartFromDest] using sep
  split at sel
  · rename_i take
    obtain ⟨q, r, x, arg, hr, cov, apart⟩ := sel
    have sep := consumedApart ha take (List.mem_of_getElem? arg) hl hr
    exact ov_apart_of_covers (apart sep) (ov_covers_refl _) cov
  · rename_i copy
    obtain ⟨r, hr, apart⟩ := sel
    have h := checked.1.2
    simp only [copyTargetApart, Bool.or_eq_true] at h
    have cmp := List.all_eq_true.mp (List.all_eq_true.mp (h.resolve_left copy) l hl)
      (i, .writes, path) entry
    simp only [show (RowCat.writes != .writes) = false from rfl, Bool.false_or] at cmp
    apply apart
    simpa using List.all_eq_true.mp cmp r hr

/-- The implication used at call entry, for every realization. -/
theorem updateEntryApart_of_selections
    (selections : ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (u : UpdatePush R),
      resolvePlace u.ctx.tc u.ctx.body (R.val u.before u.caller) u.store u.caller.act u.target =
        some (.one u.dest) → u.writeSelections) : UpdateEntryApart :=
  fun C P Ty _ _ R u => updateEntryApart_of_push u (selections C P Ty R u)

/-! ## The writes of one activation across a step -/

omit [DecidableEq Ty] in
/-- The bindings the entry writes read are those a transfer moves between:
the names a call binds are distinct, so a row's parameter has one position. -/
theorem slot_iff {tc : TypeCells Ty} {prog : OwnProgram Ty} {b part : Body Ty} (of : CallScope.Part tc b part)
    (rows : rowsOnRefParams prog = true) (hb : b ∈ prog)
    (names : b.boundNames.Nodup) {e : RowEntry} (he : e ∈ part.row) {x : String} :
    CallScope.Slot part e x ↔
      x ∈ entryName e.path.param :: ((part.params.findIdx? (·.1 == e.path.param)).map (tempName "arg")).toList := by
  have he := of.rows he
  unfold CallScope.Slot
  rw [of.params]
  have distinct : (b.params.map Prod.fst).Nodup := (List.nodup_append.mp names).1
  have same : ∀ {i k : Nat} {p q : String × Ty × BindMode}, b.params[i]? = some p → b.params[k]? = some q →
      p.1 = q.1 → i = k := by
    have less : ∀ {i k : Nat} {p q : String × Ty × BindMode}, b.params[i]? = some p → b.params[k]? = some q →
        p.1 = q.1 → ¬ i < k := by
      intro i k p q hp hq eq lt
      obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.mp hp
      obtain ⟨hk, ek⟩ := List.getElem?_eq_some_iff.mp hq
      have ne := List.pairwise_iff_getElem.mp distinct i k (by simpa using hi) (by simpa using hk) lt
      rw [List.getElem_map, List.getElem_map, ei, ek] at ne
      exact ne eq
    intro i k p q hp hq eq
    have := less hp hq eq
    have := less hq hp eq.symm
    omega
  obtain ⟨⟨y, t, mode⟩, hmem, hy⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp rows b hb) e he)
  simp only [Bool.and_eq_true, beq_iff_eq] at hy
  obtain ⟨rfl, rfl⟩ := hy
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  have found : b.params.findIdx? (·.1 == e.path.param) = some i := by
    cases hf : b.params.findIdx? (·.1 == e.path.param) with
    | none =>
      have no := List.findIdx?_eq_none_iff.mp hf _ hmem
      simp at no
    | some k =>
      obtain ⟨lt, hk, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      exact congrArg some (same (List.getElem?_eq_getElem lt) hi (beq_iff_eq.mp hk))
  rw [found]
  simp only [Option.map_some, Option.toList_some, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨k, u, hk, h⟩)
    · exact .inl h
    · obtain rfl := same hk hi rfl
      exact .inr h
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨i, t, hi, h⟩

omit [DecidableEq Ty] in
/-- An entry write is what a `writes` entry selects from one of the two
bindings of its parameter. -/
theorem writeEntry_iff {tc : TypeCells Ty} {prog : OwnProgram Ty} {b part : Body Ty}
    (of : CallScope.Part tc b part) (rows : rowsOnRefParams prog = true) (hb : b ∈ prog)
    (names : b.boundNames.Nodup) {s : Store} {act : ActId} {q : Place} :
    q ∈ writeEntryPlaces s part act ↔ ∃ e ∈ part.row, e.cat = .writes ∧ ∃ x, CallScope.Slot part e x ∧
      ∃ h, s.root? (.binding act x) = some h ∧ q ∈ ovPlaces (rowSels e.path.steps h.sel?) := by
  have places (e : RowEntry) (x : String) : q ∈ heldRowPlaces e.path (s.root? (.binding act x)) ↔
      ∃ h, s.root? (.binding act x) = some h ∧ q ∈ ovPlaces (rowSels e.path.steps h.sel?) := by
    cases hr : s.root? (.binding act x) with
    | none => simp
    | some v =>
      simp only [Option.some.injEq, exists_eq_left', heldRowPlaces, Option.bind_some]
      cases rowSels e.path.steps v.sel? <;> simp [ovPlaces]
  constructor
  · intro hq
    obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hq
    by_cases hw : e.cat = .writes
    · simp only [hw, beq_self_eq_true, ↓reduceIte] at hm
      obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp hm
      exact ⟨e, he, hw, x, (slot_iff of rows hb names he).mpr hx, (places e x).mp hp⟩
    · simp [hw] at hm
  · rintro ⟨e, he, hw, x, slot, found⟩
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    simp only [hw, beq_self_eq_true, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨x, (slot_iff of rows hb names he).mp slot, (places e x).mpr found⟩

omit [DecidableEq Ty] in
theorem narrow_of_within {tc : TypeCells Ty} {prog : OwnProgram Ty} {b part : Body Ty}
    (of : CallScope.Part tc b part) (rows : rowsOnRefParams prog = true) (hb : b ∈ prog)
    (names : b.boundNames.Nodup) {s : Store} {act : ActId} {old : List Place}
    (h : CallScope.Within (· ∈ old) part act s) : WritesNarrow old (writeEntryPlaces s part act) := by
  intro q hq
  obtain ⟨e, he, hw, x, slot, v, root, mem⟩ := (writeEntry_iff of rows hb names).mp hq
  exact h e he hw x slot v root q mem

omit [DecidableEq Ty] in
theorem within_writes {tc : TypeCells Ty} {prog : OwnProgram Ty} {b part : Body Ty}
    (of : CallScope.Part tc b part) (rows : rowsOnRefParams prog = true) (hb : b ∈ prog)
    (names : b.boundNames.Nodup) {s : Store} {act : ActId} :
    CallScope.Within (· ∈ writeEntryPlaces s part act) part act s :=
  fun e he hw x slot v root q mem =>
    ⟨q, (writeEntry_iff of rows hb names).mpr ⟨e, he, hw, x, slot, v, root, mem⟩, ov_covers_refl q⟩

theorem reached_rows {m : Machine P} (h : R.Reached m) : rowsOnRefParams R.prog = true := by
  have form := h.1.2.1
  simp only [programFormed, Bool.and_eq_true] at form
  exact form.2.1

theorem reached_names {m : Machine P} (h : R.Reached m) {b : Body Ty} (hb : b ∈ R.prog) :
    b.boundNames.Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := h.1
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp names b hb)).1

/-- What the entries, or the structural ones, of a frame of the running strand
select only narrows at the strand's row. -/
theorem row_narrow {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {u : Store} {es : List RowEvent} {ctl : Control P} {above : Frame P} {fa ja : Nat} {b part : Body Ty}
    (of : CallScope.Part R.tc b part) (reach : R.Reached m)
    (run : RunningFrame R.code R.env m s st f) (res : R.result m st f = .ok u es ctl)
    (mem : above ∈ st.frames) (point : R.nodeOf above.point = some (fa, ja)) (body : R.prog[fa]? = some b) :
    WritesNarrow (writeEntryPlaces m.store part above.act) (writeEntryPlaces u part above.act) := by
  have strand : st ∈ m.strands := List.mem_of_find?_eq_some run.2.2.1
  have top : f ∈ st.frames := by
    obtain ⟨_, _, _, _, _, callers, stack⟩ := run
    rw [stack]
    exact List.mem_cons_self
  have rows := reached_rows reach
  have hb := List.mem_of_getElem? body
  have names := reached_names reach hb
  refine narrow_of_within of rows hb names ((within_writes of rows hb names).row of body reach run ?_ res)
  intro act
  rw [(ExitActs.frames_unique reach strand strand top mem act).2]
  exact ⟨ja, point⟩

/-- What a waiting frame's callee may write only narrows at a step of any
strand of a reached machine. -/
theorem writes_narrow {m m' : Machine P} {s waiting : StrandId} {upper lower : ActId} {d : Place}
    {old new : List Place} (reach : R.Reached m) (step : stepBy R.code R.env m s = some m')
    (before : R.WaitingWrites m waiting upper lower d old)
    (after : R.WaitingWrites m' waiting upper lower d new) : WritesNarrow old new := by
  obtain ⟨st₀, younger, f, g, older, fn, j, b, hs, shape, fa, _, _, point, body, rfl⟩ := before
  obtain ⟨st₁, younger', f', g', older', fn', j', b', hs', shape', fa', _, _, point', body', rfl⟩ := after
  have mem : st₀ ∈ m.strands := List.mem_of_find?_eq_some hs
  have order := StackOrder.activationOrder reach mem
  rw [shape] at order
  obtain ⟨_, lower_order, across⟩ := List.pairwise_append.mp order
  have below := (List.pairwise_cons.mp lower_order).1
  have pos : 0 < upper.2 := by
    have lt := (below g List.mem_cons_self).2
    rw [fa] at lt
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) lt
  let w : CallScope.Call := ⟨waiting, (g :: older).length, upper, fn, pos⟩
  obtain ⟨u, effects, hu⟩ := stepBy_next step
  have live₀ := (stepStrand_next_shape hu).1
  have ids : ∀ {y : Strand P}, y ∈ m.strands → ∀ z ∈ y.frames, z.act.1 = y.id :=
    fun hy => ExitHistory.frame_ids reach live₀ hy
  have loc : CallScope.Located w R.nodeOf m.strands := by
    refine ⟨⟨st₀, hs, younger, f, g :: older, shape, rfl, ?_, ?_, fa, j, point⟩, ?_⟩
    · intro z hz same
      have lt := (across z hz f List.mem_cons_self).2
      rw [same, fa] at lt
      exact Nat.lt_irrefl _ lt
    · intro z hz same
      have lt := (below z hz).2
      rw [same, fa] at lt
      exact Nat.lt_irrefl _ lt
    · intro y hy ne z hz same
      have hid : st₀.id = waiting := (Strands.strandAt_some hs).2
      have one := ids hy z hz
      have two := ids mem f (by rw [shape]; simp)
      rw [same] at one
      rw [fa] at two
      exact ne (one.symm.trans (two.trans hid))
  have deep : CallScope.Deep w m'.strands := by
    intro y hy
    have eq : st₁ = y := Option.some.inj (hs'.symm.trans hy)
    subst eq
    exact .inr ⟨f', by rw [shape']; simp, fa'⟩
  have bodies := List.mem_of_getElem? body
  have rows := reached_rows reach
  have names := reached_names reach bodies
  have post : CallScope.Live w R (· ∈ writeEntryPlaces m.store b upper) b m' := by
    unfold stepBy at step
    simp only [hu] at step
    split at step
    · cases step
      exact CallScope.strandStep (u := u) reach ⟨within_writes (.whole (tc := R.tc)) rows bodies names, loc⟩ body hu deep
    · cases step
  obtain ⟨within, ⟨y, hy, above, a, rest, stack, _, away, tail, eq, k, here⟩, _⟩ := post
  have same : st₁ = y := Option.some.inj (hs'.symm.trans hy)
  subst same
  have found : f' ∈ above ++ a :: rest := by rw [← stack, shape']; simp
  have marked : f' = a := by
    rcases List.mem_append.mp found with h | h
    · exact (away f' h fa').elim
    rcases List.mem_cons.mp h with h | h
    · exact h
    · exact (tail f' h fa').elim
  subst marked
  rw [point'] at here
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj here)
  obtain rfl := Option.some.inj (body'.symm.trans body)
  exact narrow_of_within (.whole (tc := R.tc)) rows bodies names within

/-- Block F (#1144): a saved destination stays apart from what the callee
above it may write, since that only narrows. -/
theorem waitingDestApart : WaitingDestApart := by
  intro C P Ty _ _ R m m' s st waiting upper lower d old new from_ before after apart
  exact (writes_narrow from_.1 from_.2.2.2.1 before after).apart apart

end

end Kernel
