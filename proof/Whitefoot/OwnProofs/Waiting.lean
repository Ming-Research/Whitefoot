import Whitefoot.OwnProofs.Cover

/-!
# Part L4, block F, part 4: the frames that wait on calls

The shared conditions (#1082) compare each write against a fixed view of
the waiting frame. `WaitingStackOrder` (#1146) separates earlier callers
from later activations. `SuspendedFramesAgree` and `WaitingDestApart`
(#1144) cover the caller suffix after a row and strict separation through
the call. `CreateKeepsSuspended` (#1145) removes the exemption for a
pending handle after the creation writes the object's state and the
handle. Both proofs may use `writesUnderRow` and block B's overlap lemmas
and take block D's `RowEventsAgree` as a hypothesis. Neither assumes
`FramesAgree`.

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

theorem coverHeld_of_cover {act : ActId} {ws : List Place} (h : p.covers q = true)
    (hc : coverHeld act ws p = true) : coverHeld act ws q = true := by
  unfold coverHeld at hc ⊢
  rw [(ov_covers_iff.mp h).1]
  rcases Bool.or_eq_true_iff.mp hc with localRoot | covered
  · exact Bool.or_eq_true_iff.mpr (.inl localRoot)
  · obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp covered
    exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨x, hx, ov_covers_trans hxp h⟩))

theorem protectHeld_of_cover {refs : List Held} (h : p.covers q = true)
    (hc : protectHeld refs p = true) : protectHeld refs q = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨ht, hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc x hx)
  apply Bool.and_eq_true_iff.mpr
  constructor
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

theorem liveHeld_of_cover {act : ActId} {live : List String} (h : p.covers q = true)
    (hc : liveHeld act live p = true) : liveHeld act live q = true := by
  unfold liveHeld
  rw [(ov_covers_iff.mp h).1]
  exact hc

theorem apartFromDest_of_cover {d : Option Place} (h : p.covers q = true)
    (hc : apartFromDest d p = true) : apartFromDest d q = true := by
  cases d with
  | none => rfl
  | some x =>
    simp [apartFromDest] at hc ⊢
    exact ov_apart_of_covers hc (ov_covers_refl x) h

/-- Each conjunct can be used independently at a step. -/
theorem WaitingView.parts {v : WaitingView} (h : v.allows p = true) :
    coverHeld v.act v.writes p = true ∧ protectHeld v.refs p = true ∧
      liveHeld v.act v.live p = true ∧ apartFromDest v.dest p = true := by
  simpa only [WaitingView.allows, Bool.and_eq_true, and_assoc] using h

theorem WaitingView.allows_of_cover {v : WaitingView} (h : p.covers q = true)
    (hc : v.allows p = true) : v.allows q = true := by
  obtain ⟨cov, prot, live, dest⟩ := WaitingView.parts hc
  simp only [WaitingView.allows, Bool.and_eq_true]
  exact ⟨⟨⟨coverHeld_of_cover h cov, protectHeld_of_cover h prot⟩, liveHeld_of_cover h live⟩,
    apartFromDest_of_cover h dest⟩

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

/-- Carry the actual destination unchanged, even for a whole primitive
binding for which the ordinary waiting check needs no separation. -/
theorem WritesNarrow.apart (h : WritesNarrow old new) {d : Place}
    (ok : old.all (apartFromDest (some d)) = true) : new.all (apartFromDest (some d)) = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨y, hy, cov⟩ := h x hx
  exact apartFromDest_of_cover cov (List.all_eq_true.mp ok y hy)

/-! ## Strict separation when an update enters its callee -/

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

/-- The last event sees the state after all preceding events. -/
private theorem checkedLast {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : Program Ty} {fn j : Nat} {c : Ctx Ty} {a : AState Ty} {node : Node Ty} {e : Ev Ty}
    {ok : Nat → Body Ty → Ctx Ty → AState Ty → Ev Ty → Bool}
    (all : programEvsAll tc pr prog ok = true) (lookup : nodeAt? tc prog pr fn j = some (c, a, node))
    (last : node.evs.getLast? = some e) : ok fn c.body c (stateBeforeLast c a node.evs) e = true := by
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
  unfold programEvsAll at all
  have hf := List.all_eq_true.mp all fn (List.mem_range.mpr hfn)
  simp only [hb] at hf
  have hj := List.all_eq_true.mp hf j (List.mem_range.mpr hjidx)
  simp only [hi, hn, Option.bind_some, id] at hj
  change (node.evs.foldl step (true, a)).1 = true at hj
  have splitLast (xs : List (Ev Ty)) (h : xs.getLast? = some e) : xs = xs.dropLast ++ [e] := by
    induction xs with
    | nil => cases h
    | cons x xs ih =>
      cases xs with
      | nil => cases h; rfl
      | cons => exact congrArg (List.cons x) (ih h)
  rw [splitLast _ last, List.foldl_append, List.foldl_cons, List.foldl_nil] at hj
  have ht := (Bool.and_eq_true_iff.mp hj).2
  change ok fn b c (node.evs.dropLast.foldl step (true, a)).2 e = true at ht
  rw [state] at ht
  exact ht

/-- The target used at entry is the one saved by the actual row, including
any earlier rebinding in this node. No store reached later is consulted. -/
theorem UpdatePush.selected (u : UpdatePush R) :
    resolvePlace u.ctx.tc u.ctx.body (R.val u.before u.caller) u.store u.caller.act u.target =
      some (.one u.dest) := by
  obtain ⟨_, _, hs⟩ := stepBy_next u.step.2.2.2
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
  have args := (stepLeaves_parts leaves).2.2.1
  simp only [callArgsMatch, u.last, Bool.and_eq_true] at args
  have h := args.1
  split at h
  · have hm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    unfold updateMatches at hm
    split at hm
    · have hd := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hm).1
      rw [Option.some.inj hd]
      assumption
    · contradiction
  · contradiction

/-- The selection obligation for one concrete write at update entry. -/
def updateWriteSelection {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (sa : AState Ty)
    (target : RPlace Ty) (body : Body Ty) (actuals : List (Arg Ty)) (dest w : Place) : Prop :=
  ∃ i path l r, (i, RowCat.writes, path) ∈ substRow body actuals 1 ∧
    l ∈ resolve sa target ∧ r ∈ resolve sa path ∧
    (targetConsumed c target = true → overlapsLoc c.tc c.proves l r = false) ∧
    (overlapsLoc c.tc c.proves l r = false → dest.overlaps w = false)

/-- The call proof supplies the selections behind each entry write. -/
def UpdatePush.writeSelections (u : UpdatePush R) : Prop :=
  let sa := stateBeforeLast u.ctx u.input u.node.evs
  ∀ w ∈ writeEntryPlaces u.after.store u.body u.callee.act,
    updateWriteSelection u.ctx sa u.target u.body u.actuals u.dest w

/-- The implication used at call entry. The selection obligation belongs
to the call proof and is independent of the waiting-frame induction. -/
theorem updateEntryApart_of_selections
    (selections : ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (u : UpdatePush R),
      resolvePlace u.ctx.tc u.ctx.body (R.val u.before u.caller) u.store u.caller.act u.target =
        some (.one u.dest) → u.writeSelections) : UpdateEntryApart := by
  intro C P Ty _ _ R u
  obtain ⟨_, _, _, _, _, _, _, compared, _⟩ := u.step.1.1
  unfold refArgsApart at compared
  have checked := checkedLast compared u.lookup u.last
  simp only [Ev.calledRow, u.declared, Option.map_some, Bool.and_eq_true] at checked
  refine List.all_eq_true.mpr fun w hw => ?_
  obtain ⟨i, path, l, r, entry, hl, hr, consumes, apart⟩ := selections C P Ty R u u.selected w hw
  have separated : overlapsLoc u.ctx.tc u.ctx.proves l r = false := by
    have h := checked.1
    simp only [copyTargetApart, Bool.or_eq_true] at h
    rcases h with take | copy
    · exact consumes take
    · have cmp := List.all_eq_true.mp (List.all_eq_true.mp copy l hl) (i, .writes, path) entry
      simp only [show (RowCat.writes != .writes) = false from rfl, Bool.false_or] at cmp
      simpa using List.all_eq_true.mp cmp r hr
  simpa [apartFromDest] using apart separated

end

end Kernel
