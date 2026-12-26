import Whitefoot.DescribeProof.Expressions.HoldersKept

/-!
# A later operand reads nothing an earlier one took (part L8, #2033)

A row that evaluates the operands of an event takes the values of earlier ones
before it reads and takes the places of later ones. This file proves that no
place an operand's accesses name, those that resolve its place among them, is
at, above or under a place taken since the boundary before the event
(`operands_apart`). It is said of the access the row attempts, whether or not
the row completes.

An operand takes a place in a binding of its own, which is no longer live
after it (`Operands.dead`), and the judgment of a later operand finds each
root its accesses use live (`Usable.off_left`), so the two lie under two
roots. That a value is there to read would not be enough: a read is defined
where the place holds a value, though a part of the value was taken.
-/

namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

/-! ## The bytes of a key -/

section Bytes
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {sa : SAccess Ty}

/-- The read of a byte of a key the place `p` names is at the locations of the
reference that key is read through. -/
theorem byte_locs (mem : sa ∈ resolveAccesses kw c a p) (byte : KeyByte sa) {val : Valuation} {entry s : Store}
    {rt : Root → Option Ty} {act : ActId} {prior : List RowEvent} {acc : Access}
    (held : accessHeld c val entry s rt act prior acc sa = true) :
    ∃ k, KeyRef c p k ∧ sa.locs = resolve a (keyPlace k) := by
  obtain ⟨k₀, i₀, n₀, hk⟩ := byte
  have sym : ∀ i, sa ∈ symRead (Ty := Ty) c.body i → False := by
    intro i h
    unfold symRead at h
    split at h
    · rw [List.mem_singleton.mp h] at hk
      cases hk
    · cases h
  have word : ∀ (ls : List (Loc Ty)) (q : RPlace Ty) (w : Nat), sa = wordRead ls q w → False := by
    intro ls q w eq
    rw [eq] at hk
    cases hk
  have words : ∀ (q : Prop) [Decidable q] (ls : List (Loc Ty)) (r : RPlace Ty) (u v : Nat),
      sa ∈ (if q then [wordRead ls r u, wordRead ls r v] else []) → False := by
    intro q _ ls r u v h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact word _ _ _ h
    · cases h
  unfold resolveAccesses at mem
  rcases written : writtenSteps c p with ⟨m, below⟩
  simp only [written] at mem
  rcases List.mem_append.mp mem with head | later
  · exfalso
    split at head
    · rw [List.mem_singleton.mp head] at hk
      cases hk
    · rw [List.mem_singleton.mp head] at hk
      cases hk
    · cases head
  · obtain ⟨n, _, inside⟩ := List.mem_flatMap.mp later
    cases hs : below[n]? with
    | none => simp [hs] at inside
    | some e =>
      cases e with
      | index t i =>
        simp only [hs, List.mem_append] at inside
        exact (inside.elim (sym i) (words _ _ _ _ _)).elim
      | range t lo hi =>
        simp only [hs, List.mem_append] at inside
        exact (inside.elim (fun h => h.elim (sym lo) (sym hi)) (words _ _ _ _ _)).elim
      | page t i =>
        simp only [hs, List.mem_append, List.mem_singleton] at inside
        exact (inside.elim (fun h => h.elim (sym i) (word _ _ _)) (words _ _ _ _ _)).elim
      | segment t i =>
        simp only [hs, List.mem_append] at inside
        rcases inside with h | h
        · exact (sym i h).elim
        · split at h
          · exact (word _ _ _ (List.mem_singleton.mp h)).elim
          · cases h
      | segAll t =>
        simp only [hs] at inside
        split at inside
        · exact (word _ _ _ (List.mem_singleton.mp inside)).elim
        · cases inside
      | key i =>
        simp only [hs, keyAccesses, Body.keyVar?] at inside
        cases found : c.body.syms.find? (·.1 == i) with
        | none => simp [found] at inside
        | some y =>
          simp only [found, Option.map_some, List.mem_cons] at inside
          rcases inside with h | h
          · rw [h] at hk
            cases hk
          · obtain ⟨_, _, eq⟩ := List.mem_map.mp h
            have locs := congrArg SAccess.locs eq.symm
            rw [← eq] at held
            obtain ⟨_, _, ref, _⟩ := key_there (p := p) (by rw [written]; exact List.mem_of_getElem? hs)
              (by simp [Body.keyVar?, found]) held
            exact ⟨_, ref, locs⟩
      | part t w =>
        simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with h | h | h <;> exact (word _ _ _ h).elim
      | _ => simp [hs] at inside

end Bytes

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}

/-- An access of a place judged after some operands is in none of the bindings
they took. -/
theorem Usable.off_left {I : Inside d pre post e} {b : AState Ty} {gone left : List String} {K : List Place}
    {p : RPlace Ty} (U : Usable I b gone left K p) (own : ∀ y ∈ left, d.context.body.isOwn y = true) {sa : SAccess Ty}
    (at_ : sa ∈ resolveAccesses d.widths d.context (d.after pre) p ∨
      ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve (d.after pre) p, false, some p, none⟩)
    (inside : sa ∈ accs d pre e) {acc : Access} {value : Option Held} (T : Tries d acc value sa) :
    Off d left acc.place.root := by
  intro y hy root
  obtain ⟨_, l, hl, conc⟩ := RowOwners.match_loc T.matched
  have known := matched_root (d := d) (u := d.store) (I.under inside l hl) conc root
  have placed : Placed d.context left l := by
    rcases at_ with res | ⟨kind, _, rfl⟩
    · by_cases byte : KeyByte sa
      · obtain ⟨k, ref, locs⟩ := byte_locs res byte T.held
        exact U.key_placed ref (locs ▸ hl)
      · exact U.operands.reads_placed I.good U.dead U.ready U.no_state U.named.direct
          (fun x cap => (U.captured x cap).2.1) res byte hl
    · exact U.located hl (Usable.plain T.held)
  exact placed.1 y known (own y hy) hy

/-- An access made since a boundary that is no read lies in one of the bindings
`gone` that those accesses strike. -/
theorem struck_root (I : Inside d pre post e) {gone : List String}
    (strikes : ∀ i sa, (RowEvent.accesses I.acc₁).length ≤ i → i < d.made →
      (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some sa → sa.kind ≠ .read →
      sa.kind = .consume ∧ sa.updateTarget = false ∧ ∃ y ∈ gone, Strikes sa y) {i : Nat} {a : Access}
    (low : (RowEvent.accesses I.acc₁).length ≤ i) (at_ : (RowEvent.accesses d.events)[i]? = some a)
    (nonread : a.kind ≠ .read) : ∃ y ∈ gone, a.place.root = .binding d.f.act y := by
  have lt : i < d.made := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨row₂, s₂, acc₂, a', added, next, t, rest, path₂, move, size, eq⟩ := CutRow.cut_at d.path lt
  have same := (CutRow.access_made move eq).1
  rw [size, at_] at same
  obtain rfl := Option.some.inj same
  obtain ⟨_, sb, index, matched, _, kind, _⟩ := CutRow.access_at d path₂ move
  rw [size] at index
  obtain ⟨_, _, y, hy, q, locs, rooted, direct⟩ := strikes i sb low lt index (kind ▸ nonread)
  exact ⟨y, hy, RowShape.path_root matched locs rooted direct⟩

/-- No access of an event's operands is at, above or under a place that the row
took since the boundary before the event. -/
theorem operands_apart (I : Inside d pre post e) {xs : List (Arg Ty)} {rest : ReadWidths → Nat → List (SAccess Ty)}
    (made : ∀ kw k, evAccesses kw d.context (d.after pre) k e =
      xs.flatMap (RowTail.argAccesses kw d.context (d.after pre)) ++ rest kw k)
    (clean : (RowEditEvents.argsFrom d.context xs (d.after pre) []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) {left right right' : List (SAccess Ty)}
    {sa : SAccess Ty} (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (inside : xs.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) = left ++ sa :: right')
    {acc : Access} {value : Option Held} (T : Tries d acc value sa) {i : Nat} {a : Access}
    (low : (RowEvent.accesses I.acc₁).length ≤ i) (at_ : (RowEvent.accesses d.events)[i]? = some a)
    (nonread : a.kind ≠ .read) : a.place.overlaps acc.place = false := by
  obtain ⟨l, x, r, left', right'', hx, one, len⟩ := flatMap_at _ xs left.length sa (by
    rw [inside, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl)
  have before : left = l.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) ++ left' := by
    have whole := inside
    rw [hx, List.flatMap_append, List.flatMap_cons, one, List.append_assoc, ← List.append_assoc] at whole
    exact (List.append_inj_left whole (by rw [List.length_append]; omega)).symm
  obtain ⟨reads, p, hp, used⟩ := operand_access one
  obtain ⟨b, U⟩ := operand_usable I made clean places eq count hx before reads hp
  have mem : sa ∈ accs d pre e := by rw [eq]; simp
  have off := U.off_left (fun y hy => (U.operands.dead y hy).1) used mem T
  obtain ⟨y, hy, root⟩ := struck_root I (operands_strike I made clean places eq count hx before reads) low at_ nonread
  exact ov_overlaps_of_root fun same => off y hy (same ▸ root)

end EventCut
end Kernel
