module

public import Whitefoot.DescribeProof.Expressions.HoldersKept
public import Whitefoot.OwnProofs.UpdateEvents

/-!
# A later operand reads nothing an earlier one took (part L8, #2033)

A row that evaluates the operands of an event takes the values of earlier ones
before it reads and takes the places of later ones. This file proves that no
place an operand's accesses name, those that resolve its place among them, is
at, above or under a place taken since the boundary before the event
(`operands_apart`), nor at, above or under the target an in-place update took
(`update_apart`). It is said of the access the row attempts, whether or not the
row completes.

An operand takes a place in a binding of its own, which is no longer live
after it (`Operands.dead`), and the judgment of a later operand finds each
root its accesses use live (`Usable.off_left`), so the two lie under two
roots. That a value is there to read would not be enough: a read is defined
where the place holds a value, though a part of the value was taken.

An update's target may lie in the binding a later argument reads from, so there
the judgment's answers about the two places are used (`taken_left`).
-/

@[expose] public section


namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}

/-- An access of a place judged after some operands is in none of the bindings
they took. -/
theorem Usable.off_left {I : Inside d pre post e} {b : AState Ty} {gone left : List String} {K : List Place}
    {p : RPlace Ty} (U : Usable I b gone left K p)
    (inner : ∀ q ∈ p.innerPlaces d.b, Usable I b gone left K q) (own : ∀ y ∈ left, d.context.body.isOwn y = true) {sa : SAccess Ty}
    (at_ : sa ∈ resolveAccesses d.widths d.context (d.after pre) p ∨
      ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve (d.after pre) p, false, some p, none⟩)
    (inside : sa ∈ accs d pre e) {acc : Access} {value : Option Held} (T : Tries d acc value sa) :
    Off d left acc.place.root := by
  have names : Names d.widths d.context (d.after pre) p sa := by
    rcases at_ with res | ⟨kind, nw, eq⟩
    · exact .resolves res
    · exact .itself kind false nw eq
  obtain ⟨q, hq, direct, _⟩ := names.source
  have V : Usable I b gone left K q := by
    rcases List.mem_cons.mp hq with rfl | h
    · exact U
    · exact inner q h
  intro y hy root
  obtain ⟨_, l, hl, conc⟩ := RowOwners.match_loc T.matched (by
    rcases direct with ⟨res⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact OffWord.resolve sa (OffsetReads.direct res)
    · rfl
    · rfl)
  have known := matched_root (d := d) (u := d.store) (I.under inside l hl) conc root
  have placed : Placed d.context left l := by
    rcases direct with ⟨res⟩ | ⟨slot, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · by_cases byte : KeyByte sa
      · obtain ⟨k, _, _, ref, locs, _⟩ := byte_place res byte T.held
        exact V.key_placed ref (locs ▸ hl)
      · exact V.operands.reads_placed I.good V.dead V.ready V.no_state V.named.direct
          (fun x cap => (V.captured x cap).2.1) res byte hl
    · exact V.located hl (direct_plain slot T.held)
    · exact V.located hl (Usable.plain T.held)
  exact placed.1 y known (own y hy) hy

/-- An access made that is no read lies in the binding among `gone` that the
node's access strikes. -/
theorem struck_root {gone : List String}
    {i : Nat} (strikes : ∀ sa, i < d.made → (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some sa →
      sa.kind ≠ .read → ∃ y ∈ gone, Strikes sa y) {a : Access} (at_ : (RowEvent.accesses d.events)[i]? = some a)
    (nonread : a.kind ≠ .read) : ∃ y ∈ gone, a.place.root = .binding d.f.act y := by
  have lt : i < d.made := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨row₂, s₂, acc₂, a', added, next, t, rest, path₂, move, size, eq⟩ := CutRow.cut_at d.path lt
  have same := (CutRow.access_made move eq).1
  rw [size, at_] at same
  obtain rfl := Option.some.inj same
  obtain ⟨sb, _, index, matched, _, kind, _⟩ := CutRow.access_at d path₂ move
  rw [size] at index
  obtain ⟨y, hy, q, locs, rooted, direct⟩ := strikes sb lt index (kind ▸ nonread)
  exact ⟨y, hy, RowShape.path_root matched locs rooted direct⟩

/-- No access of an event's operands is at, above or under a place that the row
took since the boundary before the event. -/
theorem operands_apart (I : Inside d pre post e) {xs : List (Arg Ty)} {rest : ReadWidths → Nat → List (SAccess Ty)}
    (made : ∀ kw k, evAccesses kw d.context (d.after pre) k e =
      xs.flatMap (RowOperands.argAccesses kw d.context (d.after pre)) ++ rest kw k)
    (clean : (RowEditEvents.argsFrom d.context xs (d.after pre) []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) {left right right' : List (SAccess Ty)}
    {sa : SAccess Ty} (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (inside : xs.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) = left ++ sa :: right')
    {acc : Access} {value : Option Held} (T : Tries d acc value sa) {i : Nat} {a : Access}
    (low : (RowEvent.accesses I.acc₁).length ≤ i) (at_ : (RowEvent.accesses d.events)[i]? = some a)
    (nonread : a.kind ≠ .read) : a.place.overlaps acc.place = false := by
  obtain ⟨l, x, r, left', p, hx, before, reads, hp, used⟩ := attempted_operand inside
  obtain ⟨b, U, inner⟩ := operand_usable I made clean places eq count hx before reads hp
  have mem : sa ∈ accs d pre e := by rw [eq]; simp
  have off := U.off_left (U.nested inner) (fun y hy => (U.operands.dead y hy).1) used mem T
  obtain ⟨y, hy, root⟩ := struck_root (fun s high index nonread =>
    (operands_strike I clean places eq count hx before reads i s low high index nonread).2.2) at_ nonread
  exact ov_overlaps_of_root fun same => off y hy (same ▸ root)

/-- No access of an argument of an in-place update is at, above or under a place
the row took since the boundary before the update: its target, where the update
consumes that, or a place an argument before took. -/
theorem update_apart {p : RPlace Ty} {f : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    (I : Inside d pre post (.update p f args ws)) {left right l₁ : List (SAccess Ty)} {sa : SAccess Ty}
    (eq : accs d pre (.update p f args ws) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (before₁ : left = resolveAccesses d.widths d.context (d.after pre) p ++ targetAccess d.context (d.after pre) p :: l₁)
    (rest : args.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) = l₁ ++ sa :: right)
    {acc : Access} {value : Option Held} (T : Tries d acc value sa) {i : Nat} {a : Access}
    (low : (RowEvent.accesses I.acc₁).length ≤ i) (made : (RowEvent.accesses d.events)[i]? = some a)
    (nonread : a.kind ≠ .read) : a.place.overlaps acc.place = false := by
  obtain ⟨l, x, r, left', q, hx, before, reads, hq, at_⟩ := argument_split before₁ rest
  obtain ⟨_, _, struck, _⟩ := argument_state I.judged hx hq d.widths
  have mem : sa ∈ accs d pre (.update p f args ws) := by rw [eq]; simp
  rw [I.count₁] at low
  -- an access of an argument before is in a binding that this one is not in
  have others : ∀ {b : AState Ty} {K : List Place},
      Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) K q →
      (∀ u ∈ q.innerPlaces d.b, Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) K u) →
      (∀ s, i < d.made → (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some s → s.kind ≠ .read →
        s ∈ l.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre))) →
      a.place.overlaps acc.place = false := by
    intro b K U inner own
    obtain ⟨y, hy, root⟩ := struck_root (gone := l.flatMap (takes d.context))
      (fun s high index nonread => (struck s (own s high index nonread) nonread).2) made nonread
    exact ov_overlaps_of_root fun same =>
      U.off_left inner (fun y hy => (U.operands.dead y hy).1) at_ mem T y hy (same ▸ root)
  have where_ := fun s (high : i < d.made) index nonread =>
    update_index (s := s) I eq before reads low (by rw [← count]; exact high) index nonread
  by_cases take : targetConsumed d.context p = true
  · obtain ⟨b, a', U, inner, made', apart⟩ := taken_left I take eq count hx before reads hq at_ T
    by_cases here : i = (nodeAccesses d.widths d.context d.input pre).length +
        (resolveAccesses d.widths d.context (d.after pre) p).length
    · rw [here, made'] at made
      obtain rfl := Option.some.inj made
      exact apart
    · exact others U inner fun s high index nonread => (where_ s high index nonread).resolve_left fun h => here h.1
  · obtain ⟨b, U, inner⟩ := read_left I take eq count hx before reads hq
    refine others U (U.nested inner) fun s high index nonread => (where_ s high index nonread).resolve_left fun h => nonread ?_
    rw [h.2]
    simp [take]

end EventCut
end Kernel
