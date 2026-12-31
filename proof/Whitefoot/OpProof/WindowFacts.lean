module

public import Whitefoot.OpProof.Common
public import Whitefoot.Sparse

/-!
# The proofs of part L5: the facts of the window rows

The file of item 861. `windowRowFactsSound` proves `WindowRowFactsSound`:
each fact a window row publishes holds of the windows before and after an
application its Operand types cell admits, under a layout that gives a head
exactly to a ring and reads back each window it stores. It takes no other
piece's statement as a premise.

The machine's layout meets both premises (`machine_headsFollowShapes`,
`machine_readsBack`). Reading back is the round trip of a window through
`WindowLayout.store` and `WindowLayout.view`: the measures are read as they
were written, and the slots `View.slots` lays out from the head are read back
as the window's elements, with exactly the length's number of them filled,
since the rotation by the head maps the slots one to one onto the logical
indices (`viewCore_slots`, `count_rot`).
`research/investigations/spec-redesign/LEAN-L5.md`, "The pieces of the
proofs", records the piece.
-/

@[expose] public section


namespace Kernel

namespace WinFacts

/-! ## Options and lists -/

theorem bind_some {α β : Type} {x : Option α} {g : α → Option β} {b : β}
    (h : x.bind g = some b) : ∃ a, x = some a ∧ g a = some b := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

theorem map_some {α β : Type} {x : Option α} {g : α → β} {b : β}
    (h : x.map g = some b) : ∃ a, x = some a ∧ g a = b := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

theorem bind_of {α β : Type} {x : Option α} {g : α → Option β} {a : α} {b : β}
    (hx : x = some a) (hg : g a = some b) : x.bind g = some b := by
  subst hx
  exact hg

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    have ha : f a = g a := h a (by simp)
    have ih := filterMap_congr_mem l (fun x hx => h x (by simp [hx]))
    first
    | simp only [List.filterMap_cons, ha, ih]
    | simp only [List.filterMap, ha, ih]
    | simp [ha, ih]

theorem filter_congr_mem {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.filter p = l.filter q
  | [], _ => rfl
  | a :: l, h => by
    have ha : p a = q a := h a (by simp)
    have ih := filter_congr_mem l (fun x hx => h x (by simp [hx]))
    first
    | simp only [List.filter_cons, ha, ih]
    | simp only [List.filter, ha, ih]
    | simp [ha, ih]

theorem filterMap_range_take {α : Type} (l : List α) :
    ∀ n, (List.range n).filterMap (fun k => l[k]?) = l.take n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filterMap_append, filterMap_range_take l n]
    rw [List.take_add_one]
    cases h : l[n]? <;> simp [h]

theorem filterMap_range_getElem? {α : Type} (l : List α) :
    (List.range l.length).filterMap (fun k => l[k]?) = l := by
  rw [filterMap_range_take]
  simp

theorem isSome_getElem?_eq {α : Type} (l : List α) (i : Nat) :
    (l[i]?).isSome = decide (i < l.length) := by
  by_cases h : i < l.length
  · rw [List.getElem?_eq_getElem h]
    simp [h]
  · have hn : l[i]? = none := by
      first
      | exact List.getElem?_eq_none (by omega)
      | exact List.getElem?_eq_none_iff.mpr (by omega)
      | simp [h]
    rw [hn]
    simp [h]

theorem lt_of_getElem?_some {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) :
    k < l.length := by
  have e := isSome_getElem?_eq l k
  rw [h] at e
  exact of_decide_eq_true e.symm

theorem length_pos_of_getLast? {α : Type} {l : List α} {x : α} (h : l.getLast? = some x) :
    0 < l.length := by
  cases l with
  | nil => simp at h
  | cons a l => simp

theorem length_pos_of_head? {α : Type} {l : List α} {x : α} (h : l.head? = some x) :
    0 < l.length := by
  cases l with
  | nil => simp at h
  | cons a l => simp

/-! ## The parts of a value at a path of one step -/

theorem get?_set?_self : ∀ (ps : Parts) (i : Nat) (x : Option Owned) (ps' : Parts),
    ps.set? i x = some ps' → ps'.get? i = some x
  | .nil, _, _, _, h => by simp [Parts.set?] at h
  | .vacant _, 0, none, _, h => by
    simp only [Parts.set?, Option.some.injEq] at h
    subst h
    rfl
  | .vacant _, 0, some _, _, h => by
    simp only [Parts.set?, Option.some.injEq] at h
    subst h
    rfl
  | .full _ _, 0, none, _, h => by
    simp only [Parts.set?, Option.some.injEq] at h
    subst h
    rfl
  | .full _ _, 0, some _, _, h => by
    simp only [Parts.set?, Option.some.injEq] at h
    subst h
    rfl
  | .vacant r, n + 1, x, ps', h => by
    have h' : (r.set? n x).map Parts.vacant = some ps' := by
      first
      | exact h
      | simpa only [Parts.set?] using h
    obtain ⟨q, hq, rfl⟩ := map_some h'
    exact get?_set?_self r n x q hq
  | .full v r, n + 1, x, ps', h => by
    have h' : (r.set? n x).map (Parts.full v) = some ps' := by
      first
      | exact h
      | simpa only [Parts.set?] using h
    obtain ⟨q, hq, rfl⟩ := map_some h'
    exact get?_set?_self r n x q hq

theorem get?_set?_ne : ∀ (ps : Parts) (i : Nat) (x : Option Owned) (ps' : Parts) (j : Nat),
    ps.set? i x = some ps' → j ≠ i → ps'.get? j = ps.get? j
  | .nil, _, _, _, _, h, _ => by simp [Parts.set?] at h
  | .vacant _, 0, none, _, j, h, hj => by
    simp only [Parts.set?, Option.some.injEq] at h
    subst h
    cases j with
    | zero => exact absurd rfl hj
    | succ j => rfl
  | .vacant _, 0, some _, _, j, h, hj => by
    simp only [Parts.set?, Option.some.injEq] at h
    subst h
    cases j with
    | zero => exact absurd rfl hj
    | succ j => rfl
  | .full _ _, 0, none, _, j, h, hj => by
    simp only [Parts.set?, Option.some.injEq] at h
    subst h
    cases j with
    | zero => exact absurd rfl hj
    | succ j => rfl
  | .full _ _, 0, some _, _, j, h, hj => by
    simp only [Parts.set?, Option.some.injEq] at h
    subst h
    cases j with
    | zero => exact absurd rfl hj
    | succ j => rfl
  | .vacant r, n + 1, x, ps', j, h, hj => by
    have h' : (r.set? n x).map Parts.vacant = some ps' := by
      first
      | exact h
      | simpa only [Parts.set?] using h
    obtain ⟨q, hq, rfl⟩ := map_some h'
    cases j with
    | zero => rfl
    | succ j => exact get?_set?_ne r n x q j hq (by omega)
  | .full v r, n + 1, x, ps', j, h, hj => by
    have h' : (r.set? n x).map (Parts.full v) = some ps' := by
      first
      | exact h
      | simpa only [Parts.set?] using h
    obtain ⟨q, hq, rfl⟩ := map_some h'
    cases j with
    | zero => rfl
    | succ j => exact get?_set?_ne r n x q j hq (by omega)

/-- A path of one step sets that part of an aggregate. -/
theorem setAt_single (hp : Bool) (tg : Nat) (ps : Parts) (i : Nat) (x : Option Owned) :
    (Owned.agg hp tg ps).setAt [i] x = (ps.set? i x).map (Owned.agg hp tg) := by
  first
  | rfl
  | (simp only [Owned.setAt, List.isEmpty_nil, ↓reduceIte]; done)
  | (simp only [Owned.setAt]; done)
  | (rw [Owned.setAt]; done)

theorem setAt_one_agg {hp : Bool} {tg : Nat} {ps : Parts} {i : Nat} {x : Option Owned} {w' : Owned}
    (h : (Owned.agg hp tg ps).setAt [i] x = some w') :
    ∃ ps', ps.set? i x = some ps' ∧ w' = .agg hp tg ps' := by
  rw [setAt_single] at h
  obtain ⟨ps', hs, he⟩ := map_some h
  exact ⟨ps', hs, he.symm⟩

/-- A write of one part leaves its content there and every other part as it was. -/
theorem setAt_one {w w' : Owned} {i : Nat} {x : Option Owned} (h : w.setAt [i] x = some w') :
    w'.at? [i] = x ∧ ∀ j, j ≠ i → w'.at? [j] = w.at? [j] := by
  cases w
  case agg hp tg ps =>
    obtain ⟨ps', hs, rfl⟩ := setAt_one_agg h
    constructor
    · rw [Owned.at?, get?_set?_self ps i x ps' hs]
      cases x <;> rfl
    · intro j ne
      simp only [Owned.at?, get?_set?_ne ps i x ps' j hs ne]
  case keyed s =>
    obtain ⟨s', rfl, same⟩ := Sparse.set_spec (s := s) (i := i) (w := x) h
    constructor
    · rw [Owned.at?, same, ite_eq_left rfl]
      cases x <;> rfl
    · intro j ne
      simp only [Owned.at?, same, ite_eq_right ne]
  all_goals simp [Owned.setAt] at h

theorem at?_one_of {hp : Bool} {tg : Nat} {ps : Parts} {i : Nat} {x : Owned}
    (h : ps.get? i = some (some x)) : (Owned.agg hp tg ps).at? [i] = some x := by
  simp [Owned.at?, h]

theorem toList_ofList : ∀ (l : List (Option Owned)), (Parts.ofList l).toList = l
  | [] => rfl
  | none :: r => congrArg (List.cons none) (toList_ofList r)
  | some v :: r => congrArg (List.cons (some v)) (toList_ofList r)

/-! ## The rotation by the head -/

/-- The slot that holds logical index k, (h + k) mod c, holds the index k. -/
theorem rot_inv {h k c : Nat} (hh : h < c) (hk : k < c) : ((h + k) % c + c - h) % c = k := by
  by_cases hs : h + k < c
  · rw [Nat.mod_eq_of_lt hs]
    have e : h + k + c - h = k + c := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have e1 : (h + k) % c = h + k - c := by
      rw [Nat.mod_eq_sub_mod (show h + k ≥ c by omega), Nat.mod_eq_of_lt (show h + k - c < c by omega)]
    rw [e1]
    have e2 : h + k - c + c - h = k := by omega
    rw [e2, Nat.mod_eq_of_lt hk]

/-- The logical index slot j holds, (j - h) mod c, without the modulus. -/
theorem mod_back {h j c : Nat} (hh : h < c) (hj : j < c) :
    (j + c - h) % c = if h ≤ j then j - h else j + c - h := by
  split
  · have e : j + c - h = (j - h) + c := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (show j - h < c by omega)]
  · exact Nat.mod_eq_of_lt (show j + c - h < c by omega)

/-- The slots below m that hold one of the first n logical indices: those
from h up to h + n, and those that the rotation wraps round below h. -/
theorem count_two_runs (h n C : Nat) (hn : n ≤ C) : ∀ m,
    ((List.range m).filter fun j => decide ((h ≤ j ∧ j < h + n) ∨ j + C < h + n)).length =
      (min (h + n) m - min h m) + min m (h + n - C)
  | 0 => by simp <;> omega
  | m + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, count_two_runs h n C hn m]
    by_cases hp : (h ≤ m ∧ m < h + n) ∨ m + C < h + n
    · have hd : decide ((h ≤ m ∧ m < h + n) ∨ m + C < h + n) = true := decide_eq_true hp
      have e : ([m].filter fun j => decide ((h ≤ j ∧ j < h + n) ∨ j + C < h + n)).length = 1 := by
        first
        | (simp only [List.filter, hd, List.length_cons, List.length_nil, Nat.zero_add]; done)
        | (simp [List.filter_cons, hd]; done)
        | simp [hp]
      rw [e]
      omega
    · have hd : decide ((h ≤ m ∧ m < h + n) ∨ m + C < h + n) = false := decide_eq_false hp
      have e : ([m].filter fun j => decide ((h ≤ j ∧ j < h + n) ∨ j + C < h + n)).length = 0 := by
        first
        | (simp only [List.filter, hd, List.length_nil]; done)
        | (simp [List.filter_cons, hd]; done)
        | simp [hp]
      rw [e]
      omega

/-- Of the c slots, exactly n hold one of the first n logical indices: the
rotation by the head is one to one. -/
theorem count_rot {c h n : Nat} (hh : h < c) (hn : n ≤ c) :
    ((List.range c).filter fun j => decide ((j + c - h) % c < n)).length = n := by
  have e : (List.range c).filter (fun j => decide ((j + c - h) % c < n)) =
      (List.range c).filter (fun j => decide ((h ≤ j ∧ j < h + n) ∨ j + c < h + n)) := by
    apply filter_congr_mem
    intro j hj
    have hj' : j < c := List.mem_range.mp hj
    show decide ((j + c - h) % c < n) = decide ((h ≤ j ∧ j < h + n) ∨ j + c < h + n)
    rw [mod_back hh hj']
    by_cases hhj : h ≤ j
    · rw [ite_eq_left hhj]
      have e : (j - h < n) ↔ ((h ≤ j ∧ j < h + n) ∨ j + c < h + n) := by omega
      first
      | exact decide_eq_decide.mpr e
      | simp only [e]
    · rw [ite_eq_right hhj]
      have e : (j + c - h < n) ↔ ((h ≤ j ∧ j < h + n) ∨ j + c < h + n) := by omega
      first
      | exact decide_eq_decide.mpr e
      | simp only [e]
  rw [e, count_two_runs h n c hn c]
  omega

/-! ## Reading a window back -/

/-- What `WindowLayout.view` gives once it has read the length `n`, the
capacity `c`, the head `h` and the slots `ss`. -/
def viewCore (n c h : Nat) (ss : List (Option Owned)) : Option View :=
  if decide (n ≤ c) && ss.length == c && (h == 0 || decide (h < c)) then
    if ((List.range n).filterMap fun k => (ss[(h + k) % (max c 1)]?).join).length == n &&
        ((List.range c).filter fun j => (ss[j]?).join.isSome).length == n then
      some ⟨(List.range n).filterMap fun k => (ss[(h + k) % (max c 1)]?).join, c, h⟩
    else none
  else none

/-- The head `WindowLayout.view` reads. -/
def headAt (L : WindowLayout) (w : Owned) : Option Nat :=
  match L.head with
  | some p => natAt? w p
  | none => some 0

/-- The slots `WindowLayout.view` reads. -/
def slotsAt (L : WindowLayout) (w : Owned) : Option (List (Option Owned)) :=
  match w.at? L.slots with
  | some (.agg _ _ ps) => some ps.toList
  | _ => none

/-- `view` binds the head and the slots it reads by a `match` each, whose arms
its `do` block continues with the rest of the block, so the two sides agree
once both matches are decided. -/
theorem view_split (L : WindowLayout) (w : Owned) :
    L.view w = (natAt? w L.len).bind fun n => (L.capOf w).bind fun c => (headAt L w).bind fun h =>
      (slotsAt L w).bind fun ss => viewCore n c h ss := by
  unfold WindowLayout.view headAt slotsAt viewCore
  cases hh : L.head with
  | none =>
    cases hs : w.at? L.slots with
    | none => first | rfl | (dsimp only; rfl)
    | some x => cases x <;> first | rfl | (dsimp only; rfl)
  | some p =>
    cases hs : w.at? L.slots with
    | none => first | rfl | (dsimp only; rfl)
    | some x => cases x <;> first | rfl | (dsimp only; rfl)

theorem viewCore_wf {n c h : Nat} {ss : List (Option Owned)} {v : View} (hv : viewCore n c h ss = some v) :
    v.len ≤ v.cap ∧ (v.head = 0 ∨ v.head < v.cap) ∧ v.head = h := by
  unfold viewCore at hv
  split at hv
  next hc =>
    split at hv
    next hc2 =>
      have e := Option.some.inj hv
      subst e
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at hc hc2
      refine ⟨?_, hc.2, rfl⟩
      simp only [View.len]
      omega
    next => simp at hv
  next => simp at hv

/-- A window a layout reads has its length at most its capacity, its head
zero or below the capacity, and its head 0 where the layout has none. -/
theorem view_wf {L : WindowLayout} {w : Owned} {v : View} (h : L.view w = some v) :
    v.len ≤ v.cap ∧ (v.head = 0 ∨ v.head < v.cap) ∧ (L.head = none → v.head = 0) := by
  rw [view_split] at h
  obtain ⟨n, _, h⟩ := bind_some h
  obtain ⟨c, _, h⟩ := bind_some h
  obtain ⟨hd, hhd, h⟩ := bind_some h
  obtain ⟨ss, _, h⟩ := bind_some h
  obtain ⟨h1, h2, h3⟩ := viewCore_wf h
  refine ⟨h1, h2, fun hn => ?_⟩
  have e : headAt L w = some 0 := by simp [headAt, hn]
  rw [e] at hhd
  rw [h3]
  exact (Option.some.inj hhd).symm

/-- Slot j of the storage holds logical index (j - head) mod cap. -/
theorem slots_get {v : View} {j : Nat} (hh : v.head < v.cap) (hj : j < v.cap) :
    v.slots[j]? = some (v.elems[(j + v.cap - v.head) % v.cap]?) := by
  have hmax : max v.cap 1 = v.cap := by omega
  have hhm : v.head % v.cap = v.head := Nat.mod_eq_of_lt hh
  simp [View.slots, hmax, hhm, hj]

/-- A window whose length is at most its capacity and whose head is zero or
below the capacity is read back from its measures and its slots. -/
theorem viewCore_slots {v : View} (hle : v.len ≤ v.cap) (hcap : v.head = 0 ∨ v.head < v.cap) :
    viewCore v.len v.cap v.head v.slots = some v := by
  have hle' : v.elems.length ≤ v.cap := hle
  have hlen : v.slots.length = v.cap := by simp [View.slots]
  have helems : ((List.range v.len).filterMap fun k => (v.slots[(v.head + k) % (max v.cap 1)]?).join) =
      v.elems := by
    refine (filterMap_congr_mem (g := fun k => v.elems[k]?) _ ?_).trans (filterMap_range_getElem? v.elems)
    intro k hk
    have hk' : k < v.elems.length := List.mem_range.mp hk
    have hpos : 0 < v.cap := by omega
    have hh : v.head < v.cap := by rcases hcap with h0 | h0 <;> omega
    have hkc : k < v.cap := by omega
    have hmax : max v.cap 1 = v.cap := by omega
    show (v.slots[(v.head + k) % (max v.cap 1)]?).join = v.elems[k]?
    rw [hmax, slots_get hh (Nat.mod_lt (v.head + k) hpos), rot_inv hh hkc]
    all_goals rfl
  have hfilled : ((List.range v.cap).filter fun j => (v.slots[j]?).join.isSome).length = v.len := by
    show _ = v.elems.length
    rcases Nat.eq_zero_or_pos v.cap with hc0 | hpos
    · have h0 : v.elems.length = 0 := by omega
      rw [h0, hc0]
      all_goals rfl
    · have hh : v.head < v.cap := by rcases hcap with h0 | h0 <;> omega
      have e : (List.range v.cap).filter (fun j => (v.slots[j]?).join.isSome) =
          (List.range v.cap).filter (fun j => decide ((j + v.cap - v.head) % v.cap < v.elems.length)) := by
        apply filter_congr_mem
        intro j hj
        have hj' : j < v.cap := List.mem_range.mp hj
        show (v.slots[j]?).join.isSome = decide ((j + v.cap - v.head) % v.cap < v.elems.length)
        rw [slots_get hh hj']
        exact isSome_getElem?_eq _ _
      rw [e]
      exact count_rot hh hle'
  have hc1 : (decide (v.len ≤ v.cap) && v.slots.length == v.cap &&
      (v.head == 0 || decide (v.head < v.cap))) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true]
    exact ⟨⟨hle, hlen⟩, hcap⟩
  have hc2 : (((List.range v.len).filterMap fun k => (v.slots[(v.head + k) % (max v.cap 1)]?).join).length ==
      v.len && ((List.range v.cap).filter fun j => (v.slots[j]?).join.isSome).length == v.len) = true := by
    rw [helems, hfilled]
    simp [View.len]
  unfold viewCore
  rw [ite_eq_left hc1, ite_eq_left hc2, helems]
  all_goals rfl

/-! ## Storing a window -/

/-- The capacity `WindowLayout.store` writes. -/
def capSet (L : WindowLayout) (w : Owned) (v : View) : Option Owned :=
  match L.cap with
  | .path p => w.setAt p (some (u64V v.cap))
  | .const n => if n == v.cap then some w else none

/-- The head `WindowLayout.store` writes. -/
def headSet (L : WindowLayout) (w : Owned) (v : View) : Option Owned :=
  match L.head with
  | some p => w.setAt p (some (u64V v.head))
  | none => some w

/-- The slots `WindowLayout.store` writes. -/
def slotsSet (L : WindowLayout) (w : Owned) (v : View) : Option Owned :=
  match w.at? L.slots with
  | some (.agg heap tag _) =>
    if L.slots.isEmpty then some (.agg heap tag (Parts.ofList v.slots))
    else w.setAt L.slots (some (.agg heap tag (Parts.ofList v.slots)))
  | _ => none

/-- `store` binds the capacity and the head it writes by a `match` each, as
`view_split` says of `view`; a constant capacity's arm also tests the
capacity. -/
theorem store_split (L : WindowLayout) (w : Owned) (v : View) :
    L.store w v = (w.setAt L.len (some (u64V v.len))).bind fun w1 => (capSet L w1 v).bind fun w2 =>
      (headSet L w2 v).bind fun w3 => slotsSet L w3 v := by
  unfold WindowLayout.store capSet headSet slotsSet
  cases hc : L.cap with
  | path p =>
    cases hh : L.head with
    | none => first | rfl | (dsimp only; rfl)
    | some q => first | rfl | (dsimp only; rfl)
  | const k =>
    cases hh : L.head with
    | none =>
      try dsimp only
      cases hk : (k == v.cap) <;> rfl
    | some q =>
      try dsimp only
      cases hk : (k == v.cap) <;> rfl

/-- What the machine's layout stores: the length, the capacity and a ring's
head in their words, and the slots in the slot part. -/
theorem machine_store {ring : Bool} {w w' : Owned} {v : View}
    (h : (WindowLayout.machine ring).store w v = some w') :
    w'.at? [0] = some (u64V v.len) ∧ w'.at? [1] = some (u64V v.cap) ∧
      (ring = true → w'.at? [2] = some (u64V v.head)) ∧
      ∃ heap tag, w'.at? [3] = some (.agg heap tag (Parts.ofList v.slots)) := by
  rw [store_split] at h
  obtain ⟨w1, h1, h⟩ := bind_some h
  obtain ⟨w2, h2, h⟩ := bind_some h
  obtain ⟨w3, h3, h4⟩ := bind_some h
  have h1' : w.setAt [0] (some (u64V v.len)) = some w1 := h1
  have h2' : w1.setAt [1] (some (u64V v.cap)) = some w2 := h2
  have h4' : ∃ heap tag ps, w3.at? [3] = some (.agg heap tag ps) ∧
      w3.setAt [3] (some (.agg heap tag (Parts.ofList v.slots))) = some w' := by
    have h4'' : slotsSet (WindowLayout.machine ring) w3 v = some w' := h4
    simp only [slotsSet, WindowLayout.machine, Layout.slots] at h4''
    cases hs : w3.at? [3] with
    | none => simp [hs] at h4''
    | some x =>
      cases x
      case agg heap tag ps =>
        simp [hs] at h4''
        first
        | exact ⟨heap, tag, ps, rfl, h4''⟩
        | exact ⟨heap, tag, ps, hs, h4''⟩
      all_goals simp [hs] at h4''
  obtain ⟨a1, _⟩ := setAt_one h1'
  obtain ⟨a2, b2⟩ := setAt_one h2'
  obtain ⟨heap, tag, _, _, h5⟩ := h4'
  obtain ⟨a4, b4⟩ := setAt_one h5
  cases ring with
  | true =>
    have h3' : w2.setAt [2] (some (u64V v.head)) = some w3 := h3
    obtain ⟨a3, b3⟩ := setAt_one h3'
    refine ⟨?_, ?_, fun _ => ?_, heap, tag, a4⟩
    · rw [b4 0 (by decide), b3 0 (by decide), b2 0 (by decide), a1]
    · rw [b4 1 (by decide), b3 1 (by decide), a2]
    · rw [b4 2 (by decide), a3]
  | false =>
    have h3' : some w2 = some w3 := h3
    obtain rfl := Option.some.inj h3'
    refine ⟨?_, ?_, fun hr => absurd hr (by decide), heap, tag, a4⟩
    · rw [b4 0 (by decide), b2 0 (by decide), a1]
    · rw [b4 1 (by decide), a2]

end WinFacts

/-! ## The machine's layout -/

theorem machine_headsFollowShapes : Layouts.HeadsFollowShapes Layouts.machine := by
  intro t L h
  cases hs : shapeOf t with
  | none => simp [Layouts.machine, hs] at h
  | some s =>
    simp [Layouts.machine, hs] at h
    subst h
    cases s <;> simp [WindowLayout.machine, isRingTy, hs, WinShape.isRing]

theorem machine_readsBack : Layouts.ReadsBack Layouts.machine := by
  intro t L w w' v0 v hL _ hle hcap hhead hs
  obtain ⟨ring, rfl⟩ : ∃ ring, L = WindowLayout.machine ring := by
    cases hst : shapeOf t with
    | none => simp [Layouts.machine, hst] at hL
    | some s =>
      simp [Layouts.machine, hst] at hL
      first
      | exact ⟨s.isRing, hL.symm⟩
      | exact ⟨s.isRing, hL⟩
  obtain ⟨g0, g1, g2, heap, tag, g3⟩ := WinFacts.machine_store hs
  rw [WinFacts.view_split]
  refine WinFacts.bind_of (a := v.len) ?_ (WinFacts.bind_of (a := v.cap) ?_
    (WinFacts.bind_of (a := v.head) ?_ (WinFacts.bind_of (a := v.slots) ?_ (WinFacts.viewCore_slots hle hcap))))
  · show natAt? w' [0] = some v.len
    simp [natAt?, g0, u64V]
  · show natAt? w' [1] = some v.cap
    simp [natAt?, g1, u64V]
  · cases ring with
    | true =>
      show natAt? w' [2] = some v.head
      simp [natAt?, g2 rfl, u64V]
    | false =>
      show some 0 = some v.head
      rw [hhead rfl]
  · simp [WinFacts.slotsAt, WindowLayout.machine, Layout.slots, g3, WinFacts.toList_ofList]

namespace WinFacts

/-! ## What a window fact reads -/

section Meaning

variable {inv : Inventory} {ctx : List Bound} {lay : Layouts}

/-- A measure of a named window is the one its layout reads. -/
theorem evalVal_tM {env : FactEnv} {x m : String} {w : Owned} {t : Ty} {L : WindowLayout} {z : Int}
    (hx : List.lookup x env = some (w, t)) (hL : lay t = some L) (hm : L.measure w m = some z) :
    evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) (tM x m) = some (.int z) := by
  have hr := readAt_name_of (inv := inv) (ctx := ctx) (lay := lay) hx false
  have hc : Cursor.measure (factSetting inv ctx lay) (.held (.binding ([], 0) x) (.owned w)) t m =
      some z := by
    show measureValue lay t m w = some z
    rw [measureValue, hL]
    exact hm
  simp only [tM, evalVal, hr, hc]
  all_goals rfl

/-- A measure the layout reads no value of has none. -/
theorem evalVal_tM_none {env : FactEnv} {x m : String} {w : Owned} {t : Ty} {L : WindowLayout}
    (hx : List.lookup x env = some (w, t)) (hL : lay t = some L) (hm : L.measure w m = none) :
    evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) (tM x m) = none := by
  have hr := readAt_name_of (inv := inv) (ctx := ctx) (lay := lay) hx false
  have hc : Cursor.measure (factSetting inv ctx lay) (.held (.binding ([], 0) x) (.owned w)) t m =
      none := by
    show measureValue lay t m w = none
    rw [measureValue, hL]
    exact hm
  simp only [tM, evalVal, hr, hc]
  all_goals rfl

theorem evalVal_add_of {env : FactEnv} {a b : Term} {x y : Int}
    (ha : evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) a = some (.int x))
    (hb : evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) b = some (.int y)) :
    evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) (.add a b) = some (.int (x + y)) := by
  simp [evalVal, ha, hb, Val.asInt]

theorem evalVal_sub_of {env : FactEnv} {a b : Term} {x y : Int}
    (ha : evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) a = some (.int x))
    (hb : evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) b = some (.int y)) :
    evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) (.sub a b) = some (.int (x - y)) := by
  simp [evalVal, ha, hb, Val.asInt]

theorem evalVal_tK {env : FactEnv} (z : Int) :
    evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) (tK z) = some (.int z) := by
  first
  | rfl
  | simp [tK, evalVal]

theorem relHolds_eq_vals {env : FactEnv} {a b : Term} {x y : Int}
    (ha : evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) a = some (.int x))
    (hb : evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) b = some (.int y))
    (hxy : x = y) : relHolds inv ctx lay env (rEq a b) := by
  unfold relHolds rEq
  simp [evalRel, ha, hb, Cmp.eval, hxy]

theorem relHolds_le_vals {env : FactEnv} {a b : Term} {x y : Int}
    (ha : evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) a = some (.int x))
    (hb : evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) b = some (.int y))
    (hxy : x ≤ y) : relHolds inv ctx lay env (rLe a b) := by
  unfold relHolds rLe
  simp [evalRel, ha, hb, Cmp.eval, hxy]

theorem envInt_of {env : FactEnv} {x : String} {w : Owned} {t : Ty}
    (h : List.lookup x env = some (w, t)) : envInt env x = (Val.ofOwned w).asInt := by
  simp [envInt, h]

end Meaning

theorem measure_len {L : WindowLayout} {w : Owned} {v : View} (h : L.view w = some v) :
    L.measure w "len" = some (v.len : Int) := by
  first
  | (simp [WindowLayout.measure, h]; done)
  | (unfold WindowLayout.measure; rw [h]; rfl)
  | (unfold WindowLayout.measure; rw [h]; split <;> simp_all)

theorem measure_cap {L : WindowLayout} {w : Owned} {v : View} (h : L.view w = some v) :
    L.measure w "cap" = some (v.cap : Int) := by
  first
  | (simp [WindowLayout.measure, h]; done)
  | (unfold WindowLayout.measure; rw [h]; rfl)
  | (unfold WindowLayout.measure; rw [h]; split <;> simp_all)

theorem measure_head {L : WindowLayout} {w : Owned} {v : View} (h : L.view w = some v)
    (hh : L.head.isSome = true) : L.measure w "head" = some (v.head : Int) := by
  first
  | (simp [WindowLayout.measure, h, hh]; done)
  | (unfold WindowLayout.measure; rw [h]; simp [hh])
  | (unfold WindowLayout.measure; rw [h]; split <;> simp_all)

/-- A content a layout reads no window from has no measure. -/
theorem measure_none_of_view {L : WindowLayout} {w : Owned} (h : L.view w = none) (m : String) :
    L.measure w m = none := by
  first
  | (simp [WindowLayout.measure, h]; done)
  | (unfold WindowLayout.measure; rw [h])
  | (unfold WindowLayout.measure; rw [h]; rfl)

/-- A layout with no head reads no `head`. -/
theorem measure_head_none {L : WindowLayout} {w : Owned} (hh : L.head = none) :
    L.measure w "head" = none := by
  cases hv : L.view w with
  | none => exact measure_none_of_view hv "head"
  | some v =>
    first
    | (simp [WindowLayout.measure, hv, hh]; done)
    | (unfold WindowLayout.measure; rw [hv]; simp [hh])

/-- A comparison whose left side has no value has none. -/
theorem evalRel_cmp_none_left {σ : RelSetting} {f : RelFrame σ} {op : Cmp} {a b : Term}
    (ha : evalVal σ f a = none) : evalRel σ f (.cmp op a b) = none := by
  cases hb : evalVal σ f b with
  | none => simp [evalRel, ha, hb]
  | some y => simp [evalRel, ha, hb]

/-- A comparison whose right side has no value has none. -/
theorem evalRel_cmp_none_right {σ : RelSetting} {f : RelFrame σ} {op : Cmp} {a b : Term}
    (hb : evalVal σ f b = none) : evalRel σ f (.cmp op a b) = none := by
  cases ha : evalVal σ f a with
  | none => simp [evalRel, ha, hb]
  | some x => cases x <;> simp [evalRel, ha, hb]

/-- A sum whose left side has no value has none. -/
theorem evalVal_add_none_left {σ : RelSetting} {f : RelFrame σ} {a b : Term}
    (ha : evalVal σ f a = none) : evalVal σ f (.add a b) = none := by
  first
  | (simp [evalVal, ha]; done)
  | (cases hb : evalVal σ f b <;> simp [evalVal, ha, hb])

theorem lookup_self (x : String) (p : Owned × Ty) (env : FactEnv) :
    List.lookup x ((x, p) :: env) = some p := by
  simp [List.lookup]

theorem lookup_ne {x y : String} (p : Owned × Ty) (env : FactEnv) (h : x ≠ y) :
    List.lookup x ((y, p) :: env) = List.lookup x env := by
  have h2 : (x == y) = false := by simp [h]
  simp [List.lookup, h2]

/-! ## A row's operands and windows -/

theorem viewOf_some {lay : Layouts} {t : Ty} {w : Owned} {L : WindowLayout} {v : View}
    (h : viewOf lay t w = some (L, v)) : lay t = some L ∧ L.view w = some v := by
  unfold viewOf at h
  cases hL : lay t with
  | none => simp [hL] at h
  | some L' =>
    simp only [hL] at h
    obtain ⟨v', hv', he⟩ := map_some h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, hv'⟩

theorem head_zero {lay : Layouts} (hh : Layouts.HeadsFollowShapes lay) {t : Ty} {L : WindowLayout}
    {w : Owned} {v : View} (hL : lay t = some L) (hv : L.view w = some v) (hr : isRingTy t = false) :
    v.head = 0 := by
  apply (view_wf hv).2.2
  have h1 := hh t L hL
  rw [hr] at h1
  cases h2 : L.head with
  | none => rfl
  | some p => simp [h2] at h1

/-- A window a row stores is read back, under the layout's premises, when
it is well formed. -/
theorem stored_view {lay : Layouts} (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    {t : Ty} {L : WindowLayout} {w w' : Owned} {v v' : View}
    (hL : lay t = some L) (hv : L.view w = some v) (hle : v'.len ≤ v'.cap)
    (hcap : v'.head = 0 ∨ v'.head < v'.cap) (hhead : isRingTy t = false → v'.head = 0)
    (hs : L.store w v' = some w') : L.view w' = some v' := by
  refine hrb t L w w' v v' hL hv hle hcap (fun hn => hhead ?_) hs
  have h1 := hh t L hL
  rw [hn] at h1
  exact h1.symm

theorem winAdmits_shape {shapes : List WinShape} {t e : Ty} (h : winAdmits shapes t e = true) :
    ∃ s, shapeOf t = some s ∧ shapes.contains s = true := by
  unfold winAdmits at h
  cases hs : shapeOf t with
  | none => simp [hs] at h
  | some s =>
    cases he : winElem t with
    | none => simp [hs, he] at h
    | some e' =>
      simp only [hs, he, Bool.and_eq_true] at h
      first
      | exact ⟨s, rfl, h.1⟩
      | exact ⟨s, hs, h.1⟩

theorem isRing_of_ringShapes {s : WinShape} (h : ringShapes.contains s = true) : s.isRing = true := by
  cases s <;> first | rfl | exact absurd h (by decide) | (simp [ringShapes] at h; done)

theorem isRingTy_of {t : Ty} {s : WinShape} (hs : shapeOf t = some s) (hr : s.isRing = true) :
    isRingTy t = true := by
  unfold isRingTy
  rw [hs]
  exact hr

theorem runPair_shapes {x y : Ty} (h : runPair x y = true) :
    (∃ s, shapeOf x = some s) ∧ ∃ s, shapeOf y = some s := by
  unfold runPair at h
  cases he : winElem x with
  | none => simp [he] at h
  | some e =>
    simp only [he, Bool.and_eq_true] at h
    obtain ⟨s1, hs1, _⟩ := winAdmits_shape h.1
    obtain ⟨s2, hs2, _⟩ := winAdmits_shape h.2
    exact ⟨⟨s1, hs1⟩, ⟨s2, hs2⟩⟩

theorem eq_u64_of_beq {u : Ty} (h : (u == Ty.u64) = true) : u = Ty.u64 := by
  change Ty.beq u (Ty.int 64 false) = true at h
  cases u
  case int b s =>
    simp only [Ty.beq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  all_goals
    first
    | (simp [Ty.beq] at h; done)
    | exact absurd h (by decide)
    | (unfold Ty.beq at h; simp at h)

/-- A `u64` operand with a value is that value. -/
theorem u64Of?_some {x : Owned} {k : Nat} (h : u64Of? x = some k) : x = u64V k := by
  unfold u64Of? at h
  split at h
  · rename_i z
    split at h
    · rename_i hz
      have e : z.toNat = k := Option.some.inj h
      subst e
      simp [u64V, Int.toNat_of_nonneg hz]
    · simp at h
  · simp at h

/-! ## The environments of the rows -/

theorem env_w (row : WindowRow) (t : Ty) (w w' : Owned) (res : WinResult) {s : WinShape}
    (hb : row.boxed = false) (hn : row.op.names = ["w"]) (hs : shapeOf t = some s)
    (hr : res.windows = [w']) : winEnv row [t] [w] res = [("w", w, t), ("w'", w', t)] := by
  simp [winEnv, hb, hn, hs, hr]

theorem env_wv (row : WindowRow) (t e : Ty) (w x w' : Owned) (res : WinResult) {s : WinShape}
    (hb : row.boxed = false) (hn : row.op.names = ["w", "v"]) (hs : shapeOf t = some s)
    (hr : res.windows = [w']) :
    winEnv row [t, e] [w, x] res = [("w", w, t), ("v", x, e), ("w'", w', t)] := by
  simp [winEnv, hb, hn, hs, hr]

theorem env_wi (row : WindowRow) (t u : Ty) (w i w' : Owned) (res : WinResult) {s : WinShape}
    (hb : row.boxed = false) (hn : row.op.names = ["w", "i"]) (hs : shapeOf t = some s)
    (hr : res.windows = [w']) :
    winEnv row [t, u] [w, i] res = [("w", w, t), ("i", i, u), ("w'", w', t)] := by
  simp [winEnv, hb, hn, hs, hr]

theorem env_wiv (row : WindowRow) (t u e : Ty) (w i x w' : Owned) (res : WinResult) {s : WinShape}
    (hb : row.boxed = false) (hn : row.op.names = ["w", "i", "v"]) (hs : shapeOf t = some s)
    (hr : res.windows = [w']) :
    winEnv row [t, u, e] [w, i, x] res = [("w", w, t), ("i", i, u), ("v", x, e), ("w'", w', t)] := by
  simp [winEnv, hb, hn, hs, hr]

theorem env_append (row : WindowRow) (td ts : Ty) (d s d' s' : Owned) (res : WinResult)
    {sd ss : WinShape} (hb : row.boxed = false) (hn : row.op.names = ["dst", "src"])
    (hd : shapeOf td = some sd) (hs : shapeOf ts = some ss) (hr : res.windows = [d', s']) :
    winEnv row [td, ts] [d, s] res =
      [("dst", d, td), ("src", s, ts), ("dst'", d', td), ("src'", s', ts)] := by
  simp [winEnv, hb, hn, hd, hs, hr]

theorem env_split (row : WindowRow) (ts td : Ty) (s i d s' d' : Owned) (res : WinResult)
    {ss sd : WinShape} (hb : row.boxed = false) (hn : row.op.names = ["src", "i", "dst"])
    (hs : shapeOf ts = some ss) (hd : shapeOf td = some sd) (hr : res.windows = [s', d']) :
    winEnv row [ts, Ty.u64, td] [s, i, d] res =
      [("src", s, ts), ("i", i, Ty.u64), ("dst", d, td), ("src'", s', ts), ("dst'", d', td)] := by
  have h1 : (shapeOf Ty.u64).isSome = false := by first | rfl | decide
  have h2 : (boxContent Ty.u64).isSome = false := by first | rfl | decide
  simp [winEnv, hb, hn, hs, hd, hr, h1, h2]

theorem env_grow (row : WindowRow) (t u : Ty) (b c w w' : Owned) (inner : Ty) (res : WinResult)
    (hb : row.boxed = true) (hn : row.op.names = ["w", "c"]) (hbx : boxContent t = some inner)
    (hub : unbox b = some w) (huc : unbox c = none) (hr : res.windows = [rebox w']) :
    winEnv row [t, u] [b, c] res =
      [("w", w, inner), ("c", c, (boxContent u).getD u), ("w'", w', inner)] := by
  have hrb : unbox (rebox w') = some w' := by first | rfl | simp [unbox, rebox]
  simp [winEnv, hb, hn, hbx, hub, huc, hr, hrb]

/-! ## Each row's application -/

theorem placeBack_admits {tys : List Ty} (h : (winPlaceBack.admits tys).isSome = true) :
    ∃ t e s, tys = [t, e] ∧ shapeOf t = some s := by
  rcases tys with _ | ⟨t, _ | ⟨e, _ | ⟨e2, tys⟩⟩⟩
  · exact absurd h (by simp [winPlaceBack])
  · exact absurd h (by simp [winPlaceBack])
  · have h' : (if winAdmits backShapes t e then some Ty.unit else none).isSome = true := h
    split at h'
    next hw =>
      obtain ⟨s, hs, _⟩ := winAdmits_shape hw
      exact ⟨t, e, s, rfl, hs⟩
    next => simp at h'
  · exact absurd h (by simp [winPlaceBack])

theorem placeBack_eval {lay : Layouts} {t e : Ty} {vs : List Owned} {res : WinResult}
    (h : winPlaceBack.eval lay [t, e] vs = some res) :
    ∃ w x L v w', vs = [w, x] ∧ viewOf lay t w = some (L, v) ∧ v.len < v.cap ∧
      L.store w { v with elems := v.elems ++ [x] } = some w' ∧ res.windows = [w'] := by
  rcases vs with _ | ⟨w, _ | ⟨x, _ | ⟨x2, vs⟩⟩⟩
  all_goals first | (simp [winPlaceBack] at h; done) | skip
  simp only [winPlaceBack] at h
  try simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨L, v⟩, hv, h⟩ := bind_some h
  try dsimp only at h
  split at h
  next hlt =>
    obtain ⟨w', hs, h⟩ := bind_some h
    try simp only [Option.pure_def] at h
    have hres := Option.some.inj h
    subst hres
    exact ⟨w, x, L, v, w', rfl, hv, hlt, hs, rfl⟩
  next => simp at h

theorem takeBack_admits {tys : List Ty} (h : (winTakeBack.admits tys).isSome = true) :
    ∃ t s, tys = [t] ∧ shapeOf t = some s := by
  rcases tys with _ | ⟨t, _ | ⟨t2, tys⟩⟩
  · exact absurd h (by simp [winTakeBack])
  · cases he : winElem t with
    | none => simp [winTakeBack, he] at h
    | some e =>
      simp only [winTakeBack, he] at h
      split at h
      next hw =>
        obtain ⟨s, hs, _⟩ := winAdmits_shape hw
        exact ⟨t, s, rfl, hs⟩
      next => simp at h
  · exact absurd h (by simp [winTakeBack])

theorem takeBack_result {lay : Layouts} {t : Ty} {vs : List Owned} {res : WinResult}
    (h : winTakeBack.eval lay [t] vs = some res) :
    ∃ w L v x w', vs = [w] ∧ viewOf lay t w = some (L, v) ∧ v.elems.getLast? = some x ∧
      L.store w { v with elems := v.elems.dropLast } = some w' ∧ res.windows = [w'] ∧ res.result = x := by
  rcases vs with _ | ⟨w, _ | ⟨w2, vs⟩⟩
  all_goals first | (simp [winTakeBack] at h; done) | skip
  simp only [winTakeBack] at h
  try simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨L, v⟩, hv, h⟩ := bind_some h
  try dsimp only at h
  obtain ⟨x, hx, h⟩ := bind_some h
  obtain ⟨w', hs, h⟩ := bind_some h
  try simp only [Option.pure_def] at h
  have hres := Option.some.inj h
  subst hres
  exact ⟨w, L, v, x, w', rfl, hv, hx, hs, rfl, rfl⟩

theorem takeBack_eval {lay : Layouts} {t : Ty} {vs : List Owned} {res : WinResult}
    (h : winTakeBack.eval lay [t] vs = some res) :
    ∃ w L v x w', vs = [w] ∧ viewOf lay t w = some (L, v) ∧ v.elems.getLast? = some x ∧
      L.store w { v with elems := v.elems.dropLast } = some w' ∧ res.windows = [w'] := by
  obtain ⟨w, L, v, x, w', inputs, view, last, store, windows, _⟩ := takeBack_result h
  exact ⟨w, L, v, x, w', inputs, view, last, store, windows⟩

/-- The logical elements of a window, none where the content is no window of the type. -/
def viewElems (lay : Layouts) (t : Ty) (w : Owned) : List Owned :=
  ((viewOf lay t w).map (·.2.elems)).getD []

/-- A placement leaves the window's elements and then the placed one [OP-17]. No
assumption on the earlier elements or on the physical head is needed. -/
theorem placeBack_elems {lay : Layouts} (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    {t e : Ty} {before placed after : Owned} {put : WinResult}
    (write : winPlaceBack.eval lay [t, e] [before, placed] = some put) (window : put.windows = [after]) :
    viewElems lay t after = viewElems lay t before ++ [placed] := by
  obtain ⟨w, x, L, v, w', args, view, room, store, windows⟩ := placeBack_eval write
  have input : before = w := (List.cons.inj args).1
  have equal : placed = x := (List.cons.inj (List.cons.inj args).2).1
  have same : after = w' := (List.cons.inj (window.symm.trans windows)).1
  subst w
  subst x
  subst w'
  obtain ⟨layout, old⟩ := viewOf_some view
  obtain ⟨_, cap, _⟩ := view_wf old
  have lt : v.elems.length < v.cap := room
  have hz := head_zero hh layout old
  have next : L.view after = some { v with elems := v.elems ++ [placed] } :=
    stored_view hh hrb layout old (by
      show (v.elems ++ [placed]).length ≤ v.cap
      rw [List.length_append]
      exact lt) cap hz store
  have now : viewOf lay t after = some (L, { v with elems := v.elems ++ [placed] }) := by
    simp only [viewOf, layout, next, Option.map_some]
  rw [viewElems, viewElems, view, now]
  rfl

/-- A take hands over the last element and leaves those before it [OP-17]. -/
theorem takeBack_elems {lay : Layouts} (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    {t : Ty} {before after : Owned} {take : WinResult}
    (read : winTakeBack.eval lay [t] [before] = some take) (window : take.windows = [after]) :
    viewElems lay t before = viewElems lay t after ++ [take.result] := by
  obtain ⟨w, L, v, x, w', args, view, last, store, windows, result⟩ := takeBack_result read
  have input : before = w := (List.cons.inj args).1
  have same : after = w' := (List.cons.inj (window.symm.trans windows)).1
  subst w
  subst w'
  obtain ⟨layout, old⟩ := viewOf_some view
  obtain ⟨fits, cap, _⟩ := view_wf old
  have le : v.elems.length ≤ v.cap := fits
  have hz := head_zero hh layout old
  have next : L.view after = some { v with elems := v.elems.dropLast } :=
    stored_view hh hrb layout old (by
      show v.elems.dropLast.length ≤ v.cap
      rw [List.length_dropLast]
      omega) cap hz store
  have now : viewOf lay t after = some (L, { v with elems := v.elems.dropLast }) := by
    simp only [viewOf, layout, next, Option.map_some]
  rw [viewElems, viewElems, view, now, result]
  obtain ⟨ys, eq⟩ := List.getLast?_eq_some_iff.mp last
  show v.elems = v.elems.dropLast ++ [x]
  rw [eq, List.dropLast_concat]

theorem insertAt_admits {tys : List Ty} (h : (winInsertAt.admits tys).isSome = true) :
    ∃ t u e s, tys = [t, u, e] ∧ shapeOf t = some s := by
  rcases tys with _ | ⟨t, _ | ⟨u, _ | ⟨e, _ | ⟨e2, tys⟩⟩⟩⟩
  · exact absurd h (by simp [winInsertAt])
  · exact absurd h (by simp [winInsertAt])
  · exact absurd h (by simp [winInsertAt])
  · have h' : (if winAdmits indexShapes t e && u == Ty.u64 then some Ty.unit else none).isSome = true := h
    split at h'
    next hw =>
      simp only [Bool.and_eq_true] at hw
      obtain ⟨s, hs, _⟩ := winAdmits_shape hw.1
      exact ⟨t, u, e, s, rfl, hs⟩
    next => simp at h'
  · exact absurd h (by simp [winInsertAt])

theorem insertAt_eval {lay : Layouts} {t u e : Ty} {vs : List Owned} {res : WinResult}
    (h : winInsertAt.eval lay [t, u, e] vs = some res) :
    ∃ w i x L v k w', vs = [w, i, x] ∧ viewOf lay t w = some (L, v) ∧ u64Of? i = some k ∧
      k ≤ v.len ∧ v.len < v.cap ∧
      L.store w { v with elems := v.elems.take k ++ [x] ++ v.elems.drop k } = some w' ∧
      res.windows = [w'] := by
  rcases vs with _ | ⟨w, _ | ⟨i, _ | ⟨x, _ | ⟨x2, vs⟩⟩⟩⟩
  all_goals first | (simp [winInsertAt] at h; done) | skip
  simp only [winInsertAt] at h
  try simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨L, v⟩, hv, h⟩ := bind_some h
  try dsimp only at h
  obtain ⟨k, hk, h⟩ := bind_some h
  split at h
  next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨w', hs, h⟩ := bind_some h
    try simp only [Option.pure_def] at h
    have hres := Option.some.inj h
    subst hres
    exact ⟨w, i, x, L, v, k, w', rfl, hv, hk, hc.1, hc.2, hs, rfl⟩
  next => simp at h

theorem removeAt_admits {tys : List Ty} (h : (winRemoveAt.admits tys).isSome = true) :
    ∃ t u s, tys = [t, u] ∧ shapeOf t = some s := by
  rcases tys with _ | ⟨t, _ | ⟨u, _ | ⟨u2, tys⟩⟩⟩
  · exact absurd h (by simp [winRemoveAt])
  · exact absurd h (by simp [winRemoveAt])
  · cases he : winElem t with
    | none => simp [winRemoveAt, he] at h
    | some e =>
      simp only [winRemoveAt, he] at h
      split at h
      next hw =>
        simp only [Bool.and_eq_true] at hw
        obtain ⟨s, hs, _⟩ := winAdmits_shape hw.1
        exact ⟨t, u, s, rfl, hs⟩
      next => simp at h
  · exact absurd h (by simp [winRemoveAt])

theorem removeAt_eval {lay : Layouts} {t u : Ty} {vs : List Owned} {res : WinResult}
    (h : winRemoveAt.eval lay [t, u] vs = some res) :
    ∃ w i L v k x w', vs = [w, i] ∧ viewOf lay t w = some (L, v) ∧ u64Of? i = some k ∧
      v.elems[k]? = some x ∧ L.store w { v with elems := v.elems.take k ++ v.elems.drop (k + 1) } = some w' ∧
      res.windows = [w'] := by
  rcases vs with _ | ⟨w, _ | ⟨i, _ | ⟨i2, vs⟩⟩⟩
  all_goals first | (simp [winRemoveAt] at h; done) | skip
  simp only [winRemoveAt] at h
  try simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨L, v⟩, hv, h⟩ := bind_some h
  try dsimp only at h
  obtain ⟨k, hk, h⟩ := bind_some h
  obtain ⟨x, hx, h⟩ := bind_some h
  obtain ⟨w', hs, h⟩ := bind_some h
  try simp only [Option.pure_def] at h
  have hres := Option.some.inj h
  subst hres
  exact ⟨w, i, L, v, k, x, w', rfl, hv, hk, hx, hs, rfl⟩

theorem append_admits {tys : List Ty} (h : (winAppend.admits tys).isSome = true) :
    ∃ td ts sd ss, tys = [td, ts] ∧ shapeOf td = some sd ∧ shapeOf ts = some ss := by
  rcases tys with _ | ⟨td, _ | ⟨ts, _ | ⟨t3, tys⟩⟩⟩
  · exact absurd h (by simp [winAppend])
  · exact absurd h (by simp [winAppend])
  · have h' : (if runPair td ts then some Ty.unit else none).isSome = true := h
    split at h'
    next hw =>
      obtain ⟨⟨sd, hsd⟩, ⟨ss, hss⟩⟩ := runPair_shapes hw
      exact ⟨td, ts, sd, ss, rfl, hsd, hss⟩
    next => simp at h'
  · exact absurd h (by simp [winAppend])

theorem append_eval {lay : Layouts} {td ts : Ty} {vs : List Owned} {res : WinResult}
    (h : winAppend.eval lay [td, ts] vs = some res) :
    ∃ d s Ld vd Ls vsrc d' s', vs = [d, s] ∧ viewOf lay td d = some (Ld, vd) ∧
      viewOf lay ts s = some (Ls, vsrc) ∧ vsrc.len + vd.len ≤ vd.cap ∧
      Ld.store d { vd with elems := vd.elems ++ vsrc.elems } = some d' ∧
      Ls.store s { vsrc with elems := [] } = some s' ∧ res.windows = [d', s'] := by
  rcases vs with _ | ⟨d, _ | ⟨s, _ | ⟨s2, vs⟩⟩⟩
  all_goals first | (simp [winAppend] at h; done) | skip
  simp only [winAppend] at h
  try simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨Ld, vd⟩, hvd, h⟩ := bind_some h
  try dsimp only at h
  obtain ⟨⟨Ls, vsrc⟩, hvs, h⟩ := bind_some h
  try dsimp only at h
  split at h
  next hc =>
    obtain ⟨d', hd, h⟩ := bind_some h
    obtain ⟨s', hs, h⟩ := bind_some h
    try simp only [Option.pure_def] at h
    have hres := Option.some.inj h
    subst hres
    exact ⟨d, s, Ld, vd, Ls, vsrc, d', s', rfl, hvd, hvs, hc, hd, hs, rfl⟩
  next => simp at h

theorem splitOff_admits {tys : List Ty} (h : (winSplitOff.admits tys).isSome = true) :
    ∃ ts td ss sd, tys = [ts, Ty.u64, td] ∧ shapeOf ts = some ss ∧ shapeOf td = some sd := by
  rcases tys with _ | ⟨ts, _ | ⟨u, _ | ⟨td, _ | ⟨t4, tys⟩⟩⟩⟩
  · exact absurd h (by simp [winSplitOff])
  · exact absurd h (by simp [winSplitOff])
  · exact absurd h (by simp [winSplitOff])
  · have h' : (if runPair ts td && u == Ty.u64 then some Ty.unit else none).isSome = true := h
    split at h'
    next hw =>
      simp only [Bool.and_eq_true] at hw
      obtain ⟨⟨ss, hss⟩, ⟨sd, hsd⟩⟩ := runPair_shapes hw.1
      have hu := eq_u64_of_beq hw.2
      subst hu
      exact ⟨ts, td, ss, sd, rfl, hss, hsd⟩
    next => simp at h'
  · exact absurd h (by simp [winSplitOff])

theorem splitOff_eval {lay : Layouts} {ts td : Ty} {vs : List Owned} {res : WinResult}
    (h : winSplitOff.eval lay [ts, Ty.u64, td] vs = some res) :
    ∃ s i d Ls vsrc k Ld vd s' d', vs = [s, i, d] ∧ viewOf lay ts s = some (Ls, vsrc) ∧
      u64Of? i = some k ∧ viewOf lay td d = some (Ld, vd) ∧ k ≤ vsrc.len ∧
      vsrc.len - k + vd.len ≤ vd.cap ∧ Ls.store s { vsrc with elems := vsrc.elems.take k } = some s' ∧
      Ld.store d { vd with elems := vd.elems ++ vsrc.elems.drop k } = some d' ∧ res.windows = [s', d'] := by
  rcases vs with _ | ⟨s, _ | ⟨i, _ | ⟨d, _ | ⟨d2, vs⟩⟩⟩⟩
  all_goals first | (simp [winSplitOff] at h; done) | skip
  simp only [winSplitOff] at h
  try simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨Ls, vsrc⟩, hvs, h⟩ := bind_some h
  try dsimp only at h
  obtain ⟨k, hk, h⟩ := bind_some h
  obtain ⟨⟨Ld, vd⟩, hvd, h⟩ := bind_some h
  try dsimp only at h
  split at h
  next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨s', hs, h⟩ := bind_some h
    obtain ⟨d', hd, h⟩ := bind_some h
    try simp only [Option.pure_def] at h
    have hres := Option.some.inj h
    subst hres
    exact ⟨s, i, d, Ls, vsrc, k, Ld, vd, s', d', rfl, hvs, hk, hvd, hc.1, hc.2, hs, hd, rfl⟩
  next => simp at h

theorem grow_eval {lay : Layouts} {tys : List Ty} {vs : List Owned} {res : WinResult}
    (h : winGrow.eval lay tys vs = some res) :
    ∃ t u b c k, tys = [t, u] ∧ vs = [b, c] ∧ u64Of? c = some k ∧ growTo lay t b k = some res := by
  rcases tys with _ | ⟨t, _ | ⟨u, _ | ⟨u2, tys⟩⟩⟩ <;> rcases vs with _ | ⟨b, _ | ⟨c, _ | ⟨c2, vs⟩⟩⟩
  all_goals first | (simp [winGrow] at h; done) | skip
  simp only [winGrow] at h
  try simp only [Option.bind_eq_bind] at h
  obtain ⟨k, hk, h⟩ := bind_some h
  exact ⟨t, u, b, c, k, rfl, rfl, hk, h⟩

theorem growTo_some {lay : Layouts} {t : Ty} {b : Owned} {c : Nat} {res : WinResult}
    (h : growTo lay t b c = some res) :
    ∃ inner w L v w', boxContent t = some inner ∧ unbox b = some w ∧ viewOf lay inner w = some (L, v) ∧
      v.cap ≤ c ∧ L.store w { elems := v.elems, cap := c, head := 0 } = some w' ∧
      res.windows = [rebox w'] := by
  unfold growTo at h
  try simp only [Option.bind_eq_bind] at h
  obtain ⟨inner, hi, h⟩ := bind_some h
  obtain ⟨w, hw, h⟩ := bind_some h
  obtain ⟨⟨L, v⟩, hv, h⟩ := bind_some h
  try dsimp only at h
  split at h
  next hc =>
    obtain ⟨w', hs, h⟩ := bind_some h
    try simp only [Option.pure_def] at h
    have hres := Option.some.inj h
    subst hres
    exact ⟨inner, w, L, v, w', hi, hw, hv, hc, hs, rfl⟩
  next => simp at h

theorem placeFront_admits {tys : List Ty} (h : (winPlaceFront.admits tys).isSome = true) :
    ∃ t e s, tys = [t, e] ∧ shapeOf t = some s ∧ s.isRing = true := by
  rcases tys with _ | ⟨t, _ | ⟨e, _ | ⟨e2, tys⟩⟩⟩
  · exact absurd h (by simp [winPlaceFront])
  · exact absurd h (by simp [winPlaceFront])
  · have h' : (if winAdmits ringShapes t e then some Ty.unit else none).isSome = true := h
    split at h'
    next hw =>
      obtain ⟨s, hs, hc⟩ := winAdmits_shape hw
      exact ⟨t, e, s, rfl, hs, isRing_of_ringShapes hc⟩
    next => simp at h'
  · exact absurd h (by simp [winPlaceFront])

theorem placeFront_eval {lay : Layouts} {t e : Ty} {vs : List Owned} {res : WinResult}
    (h : winPlaceFront.eval lay [t, e] vs = some res) :
    ∃ w x L v w', vs = [w, x] ∧ viewOf lay t w = some (L, v) ∧ v.len < v.cap ∧
      L.store w { v with elems := x :: v.elems, head := (v.head + v.cap - 1) % v.cap } = some w' ∧
      res.windows = [w'] := by
  rcases vs with _ | ⟨w, _ | ⟨x, _ | ⟨x2, vs⟩⟩⟩
  all_goals first | (simp [winPlaceFront] at h; done) | skip
  simp only [winPlaceFront] at h
  try simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨L, v⟩, hv, h⟩ := bind_some h
  try dsimp only at h
  split at h
  next hlt =>
    obtain ⟨w', hs, h⟩ := bind_some h
    try simp only [Option.pure_def] at h
    have hres := Option.some.inj h
    subst hres
    exact ⟨w, x, L, v, w', rfl, hv, hlt, hs, rfl⟩
  next => simp at h

theorem takeFront_admits {tys : List Ty} (h : (winTakeFront.admits tys).isSome = true) :
    ∃ t s, tys = [t] ∧ shapeOf t = some s ∧ s.isRing = true := by
  rcases tys with _ | ⟨t, _ | ⟨t2, tys⟩⟩
  · exact absurd h (by simp [winTakeFront])
  · cases he : winElem t with
    | none => simp [winTakeFront, he] at h
    | some e =>
      simp only [winTakeFront, he] at h
      split at h
      next hw =>
        obtain ⟨s, hs, hc⟩ := winAdmits_shape hw
        exact ⟨t, s, rfl, hs, isRing_of_ringShapes hc⟩
      next => simp at h
  · exact absurd h (by simp [winTakeFront])

theorem takeFront_eval {lay : Layouts} {t : Ty} {vs : List Owned} {res : WinResult}
    (h : winTakeFront.eval lay [t] vs = some res) :
    ∃ w L v x w', vs = [w] ∧ viewOf lay t w = some (L, v) ∧ v.elems.head? = some x ∧
      L.store w { v with elems := v.elems.tail, head := (v.head + 1) % v.cap } = some w' ∧
      res.windows = [w'] := by
  rcases vs with _ | ⟨w, _ | ⟨w2, vs⟩⟩
  all_goals first | (simp [winTakeFront] at h; done) | skip
  simp only [winTakeFront] at h
  try simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨L, v⟩, hv, h⟩ := bind_some h
  try dsimp only at h
  obtain ⟨x, hx, h⟩ := bind_some h
  obtain ⟨w', hs, h⟩ := bind_some h
  try simp only [Option.pure_def] at h
  have hres := Option.some.inj h
  subst hres
  exact ⟨w, L, v, x, w', rfl, hv, hx, hs, rfl⟩

/-- A placement at the front leaves the placed element and then the window's [OP-17].
The head may move to any slot. -/
theorem placeFront_elems {lay : Layouts} (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    {t e : Ty} (ring : isRingTy t = true) {before placed after : Owned} {put : WinResult}
    (write : winPlaceFront.eval lay [t, e] [before, placed] = some put) (window : put.windows = [after]) :
    viewElems lay t after = placed :: viewElems lay t before := by
  obtain ⟨w, x, L, v, w', args, view, room, store, windows⟩ := placeFront_eval write
  have input : before = w := (List.cons.inj args).1
  have equal : placed = x := (List.cons.inj (List.cons.inj args).2).1
  have same : after = w' := (List.cons.inj (window.symm.trans windows)).1
  subst w
  subst x
  subst w'
  obtain ⟨layout, old⟩ := viewOf_some view
  have lt : v.elems.length < v.cap := room
  have next : L.view after =
      some { v with elems := placed :: v.elems, head := (v.head + v.cap - 1) % v.cap } :=
    stored_view hh hrb layout old (by
      show (placed :: v.elems).length ≤ v.cap
      rw [List.length_cons]
      exact lt) (.inr (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)))
      (fun linear => absurd (ring.symm.trans linear) (by decide)) store
  have now : viewOf lay t after =
      some (L, { v with elems := placed :: v.elems, head := (v.head + v.cap - 1) % v.cap }) := by
    simp only [viewOf, layout, next, Option.map_some]
  rw [viewElems, viewElems, view, now]
  rfl

theorem takeFront_result {lay : Layouts} {t : Ty} {vs : List Owned} {res : WinResult}
    (h : winTakeFront.eval lay [t] vs = some res) :
    ∃ w L v x w', vs = [w] ∧ viewOf lay t w = some (L, v) ∧ v.elems.head? = some x ∧
      L.store w { v with elems := v.elems.tail, head := (v.head + 1) % v.cap } = some w' ∧
      res.windows = [w'] ∧ res.result = x := by
  rcases vs with _ | ⟨w, _ | ⟨w2, vs⟩⟩
  all_goals first | (simp [winTakeFront] at h; done) | skip
  simp only [winTakeFront] at h
  try simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨L, v⟩, hv, h⟩ := bind_some h
  try dsimp only at h
  obtain ⟨x, hx, h⟩ := bind_some h
  obtain ⟨w', hs, h⟩ := bind_some h
  try simp only [Option.pure_def] at h
  have hres := Option.some.inj h
  subst hres
  exact ⟨w, L, v, x, w', rfl, hv, hx, hs, rfl, rfl⟩

/-- A take at the front hands over the first element and leaves those after it [OP-17]. -/
theorem takeFront_elems {lay : Layouts} (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    {t : Ty} (ring : isRingTy t = true) {before after : Owned} {take : WinResult}
    (read : winTakeFront.eval lay [t] [before] = some take) (window : take.windows = [after]) :
    viewElems lay t before = take.result :: viewElems lay t after := by
  obtain ⟨w, L, v, x, w', args, view, first, store, windows, result⟩ := takeFront_result read
  have input : before = w := (List.cons.inj args).1
  have same : after = w' := (List.cons.inj (window.symm.trans windows)).1
  subst w
  subst w'
  obtain ⟨layout, old⟩ := viewOf_some view
  have fits : v.elems.length ≤ v.cap := (view_wf old).1
  obtain ⟨rest, eq⟩ : ∃ rest, v.elems = x :: rest := by
    cases list : v.elems with
    | nil => rw [list] at first; cases first
    | cons y rest => rw [list] at first; cases first; exact ⟨rest, rfl⟩
  have pos : 0 < v.cap := by
    rw [eq, List.length_cons] at fits
    omega
  have next : L.view after = some { v with elems := v.elems.tail, head := (v.head + 1) % v.cap } :=
    stored_view hh hrb layout old (by
      show v.elems.tail.length ≤ v.cap
      rw [List.length_tail]
      omega) (.inr (Nat.mod_lt _ pos))
      (fun linear => absurd (ring.symm.trans linear) (by decide)) store
  have now : viewOf lay t after = some (L, { v with elems := v.elems.tail, head := (v.head + 1) % v.cap }) := by
    simp only [viewOf, layout, next, Option.map_some]
  rw [viewElems, viewElems, view, now, result]
  show v.elems = x :: v.elems.tail
  rw [eq, List.tail_cons]

theorem clear_admits {tys : List Ty} (h : (winClear.admits tys).isSome = true) :
    ∃ t s, tys = [t] ∧ shapeOf t = some s := by
  rcases tys with _ | ⟨t, _ | ⟨t2, tys⟩⟩
  · exact absurd h (by simp [winClear])
  · cases he : winElem t with
    | none => simp [winClear, he] at h
    | some e =>
      simp only [winClear, he] at h
      split at h
      next hw =>
        obtain ⟨s, hs, _⟩ := winAdmits_shape hw
        exact ⟨t, s, rfl, hs⟩
      next => simp at h
  · exact absurd h (by simp [winClear])

theorem clear_eval {lay : Layouts} {t : Ty} {vs : List Owned} {res : WinResult}
    (h : winClear.eval lay [t] vs = some res) :
    ∃ w L v w', vs = [w] ∧ viewOf lay t w = some (L, v) ∧
      L.store w { v with elems := [] } = some w' ∧ res.windows = [w'] := by
  rcases vs with _ | ⟨w, _ | ⟨w2, vs⟩⟩
  all_goals first | (simp [winClear] at h; done) | skip
  simp only [winClear] at h
  try simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨L, v⟩, hv, h⟩ := bind_some h
  try dsimp only at h
  obtain ⟨w', hs, h⟩ := bind_some h
  try simp only [Option.pure_def] at h
  have hres := Option.some.inj h
  subst hres
  exact ⟨w, L, v, w', rfl, hv, hs, rfl⟩

/-! ## Each row's facts -/

section Rows

variable {inv : Inventory} {ctx : List Bound} {lay : Layouts}

/-- A window's capacity, and a ring's head, unchanged. -/
theorem kept_holds {env : FactEnv} {x x' : String} {w w' : Owned} {t : Ty} {L : WindowLayout}
    {v v' : View} {ring : Bool}
    (hx : List.lookup x env = some (w, t)) (hx' : List.lookup x' env = some (w', t))
    (hL : lay t = some L) (hv : L.view w = some v) (hv' : L.view w' = some v')
    (hcap : v'.cap = v.cap) (hhead : ring = true → L.head.isSome = true ∧ v'.head = v.head) :
    ∀ r ∈ keptFacts ring [(x, x')], relHolds inv ctx lay env r := by
  intro r hr
  have hc : relHolds inv ctx lay env (rEq (tM x' "cap") (tM x "cap")) :=
    relHolds_eq_vals (evalVal_tM hx' hL (measure_cap hv')) (evalVal_tM hx hL (measure_cap hv))
      (by rw [hcap])
  cases ring with
  | false =>
    have e : r = rEq (tM x' "cap") (tM x "cap") := by simpa [keptFacts] using hr
    rw [e]
    exact hc
  | true =>
    obtain ⟨hhs, hhv⟩ := hhead rfl
    have e : r = rEq (tM x' "cap") (tM x "cap") ∨ r = rEq (tM x' "head") (tM x "head") := by
      simpa [keptFacts] using hr
    rcases e with e | e
    · rw [e]
      exact hc
    · rw [e]
      exact relHolds_eq_vals (evalVal_tM hx' hL (measure_head hv' hhs))
        (evalVal_tM hx hL (measure_head hv hhs)) (by rw [hhv])

end Rows

section Rows

variable {inv : Inventory} {lay : Layouts} {tys : List Ty} {vs : List Owned} {res : WinResult}

theorem placeBack_facts (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    (hadm : (winPlaceBack.admits tys).isSome = true) (hev : winPlaceBack.eval lay tys vs = some res) :
    ∀ r ∈ winPlaceBack.facts tys,
      relHolds inv [] lay (winEnv winPlaceBack tys vs res) r := by
  obtain ⟨t, e, s, rfl, hs⟩ := placeBack_admits hadm
  obtain ⟨w, x, L, v, w', rfl, hv, hlt, hst, hres⟩ := placeBack_eval hev
  obtain ⟨hL, hview⟩ := viewOf_some hv
  obtain ⟨_, hcap, _⟩ := view_wf hview
  have hlt' : v.elems.length < v.cap := hlt
  have hz : isRingTy t = false → v.head = 0 := fun hr => head_zero hh hL hview hr
  have hlen : (v.elems ++ [x]).length = v.elems.length + 1 := by
    first
    | (simp; done)
    | (rw [List.length_append]; rfl)
  have hview' : L.view w' = some { v with elems := v.elems ++ [x] } :=
    stored_view hh hrb hL hview (by show (v.elems ++ [x]).length ≤ v.cap; omega) hcap hz hst
  have henv := env_wv winPlaceBack t e w x w' res rfl rfl hs hres
  have lw : List.lookup "w" (winEnv winPlaceBack [t, e] [w, x] res) = some (w, t) := by
    rw [henv, lookup_self]
  have lw' : List.lookup "w'" (winEnv winPlaceBack [t, e] [w, x] res) = some (w', t) := by
    rw [henv, lookup_ne (x := "w'") (y := "w") _ _ (by first | decide | simp),
      lookup_ne (x := "w'") (y := "v") _ _ (by first | decide | simp), lookup_self]
  have e1 : ((({ v with elems := v.elems ++ [x] } : View).len : Nat) : Int) = ((v.len : Nat) : Int) + 1 := by
    show (((v.elems ++ [x]).length : Nat) : Int) = ((v.elems.length : Nat) : Int) + 1
    omega
  intro r hr
  have hr' : r ∈ [rEq (tM "w'" "len") (.add (tM "w" "len") (tK 1))] ++
      keptFacts (isRingTy t) [("w", "w'")] := hr
  rcases List.mem_append.mp hr' with hr' | hr'
  · rw [List.mem_singleton] at hr'
    subst hr'
    exact relHolds_eq_vals (evalVal_tM lw' hL (measure_len hview'))
      (evalVal_add_of (evalVal_tM lw hL (measure_len hview)) (evalVal_tK 1)) e1
  · exact kept_holds (ring := isRingTy t) lw lw' hL hview hview' rfl
      (fun hring => ⟨(hh t L hL).trans hring, rfl⟩) r hr'

theorem takeBack_facts (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    (hadm : (winTakeBack.admits tys).isSome = true) (hev : winTakeBack.eval lay tys vs = some res) :
    ∀ r ∈ winTakeBack.facts tys,
      relHolds inv [] lay (winEnv winTakeBack tys vs res) r := by
  obtain ⟨t, s, rfl, hs⟩ := takeBack_admits hadm
  obtain ⟨w, L, v, x, w', rfl, hv, hx, hst, hres⟩ := takeBack_eval hev
  obtain ⟨hL, hview⟩ := viewOf_some hv
  obtain ⟨hle, hcap, _⟩ := view_wf hview
  have hle' : v.elems.length ≤ v.cap := hle
  have hpos : 0 < v.elems.length := length_pos_of_getLast? hx
  have hz : isRingTy t = false → v.head = 0 := fun hr => head_zero hh hL hview hr
  have hlen : v.elems.dropLast.length = v.elems.length - 1 := by
    first
    | (simp; done)
    | exact List.length_dropLast _
    | exact List.length_dropLast
  have hview' : L.view w' = some { v with elems := v.elems.dropLast } :=
    stored_view hh hrb hL hview (by show v.elems.dropLast.length ≤ v.cap; omega) hcap hz hst
  have henv := env_w winTakeBack t w w' res rfl rfl hs hres
  have lw : List.lookup "w" (winEnv winTakeBack [t] [w] res) = some (w, t) := by
    rw [henv, lookup_self]
  have lw' : List.lookup "w'" (winEnv winTakeBack [t] [w] res) = some (w', t) := by
    rw [henv, lookup_ne (x := "w'") (y := "w") _ _ (by first | decide | simp), lookup_self]
  have e1 : ((({ v with elems := v.elems.dropLast } : View).len : Nat) : Int) + 1 = ((v.len : Nat) : Int) := by
    show ((v.elems.dropLast.length : Nat) : Int) + 1 = ((v.elems.length : Nat) : Int)
    omega
  intro r hr
  have hr' : r ∈ [rEq (.add (tM "w'" "len") (tK 1)) (tM "w" "len")] ++
      keptFacts (isRingTy t) [("w", "w'")] := hr
  rcases List.mem_append.mp hr' with hr' | hr'
  · rw [List.mem_singleton] at hr'
    subst hr'
    exact relHolds_eq_vals (evalVal_add_of (evalVal_tM lw' hL (measure_len hview')) (evalVal_tK 1))
      (evalVal_tM lw hL (measure_len hview)) e1
  · exact kept_holds (ring := isRingTy t) lw lw' hL hview hview' rfl
      (fun hring => ⟨(hh t L hL).trans hring, rfl⟩) r hr'

theorem insertAt_facts (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    (hadm : (winInsertAt.admits tys).isSome = true) (hev : winInsertAt.eval lay tys vs = some res) :
    ∀ r ∈ winInsertAt.facts tys,
      relHolds inv [] lay (winEnv winInsertAt tys vs res) r := by
  obtain ⟨t, u, e, s, rfl, hs⟩ := insertAt_admits hadm
  obtain ⟨w, i, x, L, v, k, w', rfl, hv, _, hk, hlt, hst, hres⟩ := insertAt_eval hev
  obtain ⟨hL, hview⟩ := viewOf_some hv
  obtain ⟨_, hcap, _⟩ := view_wf hview
  have hk' : k ≤ v.elems.length := hk
  have hlt' : v.elems.length < v.cap := hlt
  have hz : isRingTy t = false → v.head = 0 := fun hr => head_zero hh hL hview hr
  have hlen : (v.elems.take k ++ [x] ++ v.elems.drop k).length = v.elems.length + 1 := by
    first
    | (simp; done)
    | (simp; omega)
    | (rw [List.length_append, List.length_append, List.length_take, List.length_drop,
        List.length_singleton]; omega)
  have hview' : L.view w' = some { v with elems := v.elems.take k ++ [x] ++ v.elems.drop k } :=
    stored_view hh hrb hL hview
      (by show (v.elems.take k ++ [x] ++ v.elems.drop k).length ≤ v.cap; omega) hcap hz hst
  have henv := env_wiv winInsertAt t u e w i x w' res rfl rfl hs hres
  have lw : List.lookup "w" (winEnv winInsertAt [t, u, e] [w, i, x] res) = some (w, t) := by
    rw [henv, lookup_self]
  have lw' : List.lookup "w'" (winEnv winInsertAt [t, u, e] [w, i, x] res) = some (w', t) := by
    rw [henv, lookup_ne (x := "w'") (y := "w") _ _ (by first | decide | simp),
      lookup_ne (x := "w'") (y := "i") _ _ (by first | decide | simp),
      lookup_ne (x := "w'") (y := "v") _ _ (by first | decide | simp), lookup_self]
  have e1 : ((({ v with elems := v.elems.take k ++ [x] ++ v.elems.drop k } : View).len : Nat) : Int) =
      ((v.len : Nat) : Int) + 1 := by
    show (((v.elems.take k ++ [x] ++ v.elems.drop k).length : Nat) : Int) = ((v.elems.length : Nat) : Int) + 1
    omega
  intro r hr
  have hr' : r ∈ [rEq (tM "w'" "len") (.add (tM "w" "len") (tK 1))] ++
      keptFacts (isRingTy t) [("w", "w'")] := hr
  rcases List.mem_append.mp hr' with hr' | hr'
  · rw [List.mem_singleton] at hr'
    subst hr'
    exact relHolds_eq_vals (evalVal_tM lw' hL (measure_len hview'))
      (evalVal_add_of (evalVal_tM lw hL (measure_len hview)) (evalVal_tK 1)) e1
  · exact kept_holds (ring := isRingTy t) lw lw' hL hview hview' rfl
      (fun hring => ⟨(hh t L hL).trans hring, rfl⟩) r hr'

theorem removeAt_facts (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    (hadm : (winRemoveAt.admits tys).isSome = true) (hev : winRemoveAt.eval lay tys vs = some res) :
    ∀ r ∈ winRemoveAt.facts tys,
      relHolds inv [] lay (winEnv winRemoveAt tys vs res) r := by
  obtain ⟨t, u, s, rfl, hs⟩ := removeAt_admits hadm
  obtain ⟨w, i, L, v, k, x, w', rfl, hv, _, hx, hst, hres⟩ := removeAt_eval hev
  obtain ⟨hL, hview⟩ := viewOf_some hv
  obtain ⟨hle, hcap, _⟩ := view_wf hview
  have hle' : v.elems.length ≤ v.cap := hle
  have hk : k < v.elems.length := lt_of_getElem?_some hx
  have hz : isRingTy t = false → v.head = 0 := fun hr => head_zero hh hL hview hr
  have hlen : (v.elems.take k ++ v.elems.drop (k + 1)).length + 1 = v.elems.length := by
    first
    | (simp; omega)
    | (simp; done)
    | (rw [List.length_append, List.length_take, List.length_drop]; omega)
  have hview' : L.view w' = some { v with elems := v.elems.take k ++ v.elems.drop (k + 1) } :=
    stored_view hh hrb hL hview
      (by show (v.elems.take k ++ v.elems.drop (k + 1)).length ≤ v.cap; omega) hcap hz hst
  have henv := env_wi winRemoveAt t u w i w' res rfl rfl hs hres
  have lw : List.lookup "w" (winEnv winRemoveAt [t, u] [w, i] res) = some (w, t) := by
    rw [henv, lookup_self]
  have lw' : List.lookup "w'" (winEnv winRemoveAt [t, u] [w, i] res) = some (w', t) := by
    rw [henv, lookup_ne (x := "w'") (y := "w") _ _ (by first | decide | simp),
      lookup_ne (x := "w'") (y := "i") _ _ (by first | decide | simp), lookup_self]
  have e1 : ((({ v with elems := v.elems.take k ++ v.elems.drop (k + 1) } : View).len : Nat) : Int) + 1 =
      ((v.len : Nat) : Int) := by
    show (((v.elems.take k ++ v.elems.drop (k + 1)).length : Nat) : Int) + 1 = ((v.elems.length : Nat) : Int)
    omega
  intro r hr
  have hr' : r ∈ [rEq (.add (tM "w'" "len") (tK 1)) (tM "w" "len")] ++
      keptFacts (isRingTy t) [("w", "w'")] := hr
  rcases List.mem_append.mp hr' with hr' | hr'
  · rw [List.mem_singleton] at hr'
    subst hr'
    exact relHolds_eq_vals (evalVal_add_of (evalVal_tM lw' hL (measure_len hview')) (evalVal_tK 1))
      (evalVal_tM lw hL (measure_len hview)) e1
  · exact kept_holds (ring := isRingTy t) lw lw' hL hview hview' rfl
      (fun hring => ⟨(hh t L hL).trans hring, rfl⟩) r hr'

theorem append_facts (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    (hadm : (winAppend.admits tys).isSome = true) (hev : winAppend.eval lay tys vs = some res) :
    ∀ r ∈ winAppend.facts tys,
      relHolds inv [] lay (winEnv winAppend tys vs res) r := by
  obtain ⟨td, ts, sd, ss, rfl, hsd, hss⟩ := append_admits hadm
  obtain ⟨d, s, Ld, vd, Ls, vsrc, d', s', rfl, hvd, hvs, hc, hd, hs, hres⟩ := append_eval hev
  obtain ⟨hLd, hviewd⟩ := viewOf_some hvd
  obtain ⟨hLs, hviews⟩ := viewOf_some hvs
  obtain ⟨_, hcapd, _⟩ := view_wf hviewd
  obtain ⟨_, hcaps, _⟩ := view_wf hviews
  have hc' : vsrc.elems.length + vd.elems.length ≤ vd.cap := hc
  have hzd : isRingTy td = false → vd.head = 0 := fun hr => head_zero hh hLd hviewd hr
  have hzs : isRingTy ts = false → vsrc.head = 0 := fun hr => head_zero hh hLs hviews hr
  have hlen : (vd.elems ++ vsrc.elems).length = vd.elems.length + vsrc.elems.length := by
    first
    | (simp; done)
    | exact List.length_append _ _
    | exact List.length_append
  have hviewd' : Ld.view d' = some { vd with elems := vd.elems ++ vsrc.elems } :=
    stored_view hh hrb hLd hviewd (by show (vd.elems ++ vsrc.elems).length ≤ vd.cap; omega) hcapd hzd hd
  have hviews' : Ls.view s' = some { vsrc with elems := [] } :=
    stored_view hh hrb hLs hviews (by show ([] : List Owned).length ≤ vsrc.cap; exact Nat.zero_le _)
      hcaps hzs hs
  have henv := env_append winAppend td ts d s d' s' res rfl rfl hsd hss hres
  have ld : List.lookup "dst" (winEnv winAppend [td, ts] [d, s] res) = some (d, td) := by
    rw [henv, lookup_self]
  have ls : List.lookup "src" (winEnv winAppend [td, ts] [d, s] res) = some (s, ts) := by
    rw [henv, lookup_ne (x := "src") (y := "dst") _ _ (by first | decide | simp), lookup_self]
  have ld' : List.lookup "dst'" (winEnv winAppend [td, ts] [d, s] res) = some (d', td) := by
    rw [henv, lookup_ne (x := "dst'") (y := "dst") _ _ (by first | decide | simp),
      lookup_ne (x := "dst'") (y := "src") _ _ (by first | decide | simp), lookup_self]
  have ls' : List.lookup "src'" (winEnv winAppend [td, ts] [d, s] res) = some (s', ts) := by
    rw [henv, lookup_ne (x := "src'") (y := "dst") _ _ (by first | decide | simp),
      lookup_ne (x := "src'") (y := "src") _ _ (by first | decide | simp),
      lookup_ne (x := "src'") (y := "dst'") _ _ (by first | decide | simp), lookup_self]
  have e1 : ((({ vd with elems := vd.elems ++ vsrc.elems } : View).len : Nat) : Int) =
      ((vd.len : Nat) : Int) + ((vsrc.len : Nat) : Int) := by
    show (((vd.elems ++ vsrc.elems).length : Nat) : Int) =
      ((vd.elems.length : Nat) : Int) + ((vsrc.elems.length : Nat) : Int)
    omega
  have e2 : ((({ vsrc with elems := [] } : View).len : Nat) : Int) = 0 := by
    first
    | rfl
    | (show ((([] : List Owned).length : Nat) : Int) = 0; simp)
  intro r hr
  have hr' : r ∈ [rEq (tM "dst'" "len") (.add (tM "dst" "len") (tM "src" "len")),
      rEq (tM "src'" "len") (tK 0)] ++ keptFacts (isRingTy td) [("dst", "dst'")] ++
      keptFacts (isRingTy ts) [("src", "src'")] := hr
  rcases List.mem_append.mp hr' with hr' | hr'
  · rcases List.mem_append.mp hr' with hr' | hr'
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact relHolds_eq_vals (evalVal_tM ld' hLd (measure_len hviewd'))
          (evalVal_add_of (evalVal_tM ld hLd (measure_len hviewd)) (evalVal_tM ls hLs (measure_len hviews))) e1
      · rw [List.mem_singleton] at hr'
        subst hr'
        exact relHolds_eq_vals (evalVal_tM ls' hLs (measure_len hviews')) (evalVal_tK 0) e2
    · exact kept_holds (ring := isRingTy td) ld ld' hLd hviewd hviewd' rfl
        (fun hring => ⟨(hh td Ld hLd).trans hring, rfl⟩) r hr'
  · exact kept_holds (ring := isRingTy ts) ls ls' hLs hviews hviews' rfl
      (fun hring => ⟨(hh ts Ls hLs).trans hring, rfl⟩) r hr'

theorem splitOff_facts (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    (hadm : (winSplitOff.admits tys).isSome = true) (hev : winSplitOff.eval lay tys vs = some res) :
    ∀ r ∈ winSplitOff.facts tys,
      relHolds inv [] lay (winEnv winSplitOff tys vs res) r := by
  obtain ⟨ts, td, ss, sd, rfl, hss, hsd⟩ := splitOff_admits hadm
  obtain ⟨s, i, d, Ls, vsrc, k, Ld, vd, s', d', rfl, hvs, hk, hvd, hk1, hk2, hs, hd, hres⟩ :=
    splitOff_eval hev
  obtain ⟨hLs, hviews⟩ := viewOf_some hvs
  obtain ⟨hLd, hviewd⟩ := viewOf_some hvd
  obtain ⟨hles, hcaps, _⟩ := view_wf hviews
  obtain ⟨_, hcapd, _⟩ := view_wf hviewd
  have hles' : vsrc.elems.length ≤ vsrc.cap := hles
  have hk1' : k ≤ vsrc.elems.length := hk1
  have hk2' : vsrc.elems.length - k + vd.elems.length ≤ vd.cap := hk2
  have hzs : isRingTy ts = false → vsrc.head = 0 := fun hr => head_zero hh hLs hviews hr
  have hzd : isRingTy td = false → vd.head = 0 := fun hr => head_zero hh hLd hviewd hr
  have hi : i = u64V k := u64Of?_some hk
  subst hi
  have hlens : (vsrc.elems.take k).length = k := by
    first
    | (simp; omega)
    | (simp; done)
    | (rw [List.length_take]; omega)
  have hlend : (vd.elems ++ vsrc.elems.drop k).length = vd.elems.length + (vsrc.elems.length - k) := by
    first
    | (simp; done)
    | (simp; omega)
    | (rw [List.length_append, List.length_drop])
  have hviews' : Ls.view s' = some { vsrc with elems := vsrc.elems.take k } :=
    stored_view hh hrb hLs hviews (by show (vsrc.elems.take k).length ≤ vsrc.cap; omega) hcaps hzs hs
  have hviewd' : Ld.view d' = some { vd with elems := vd.elems ++ vsrc.elems.drop k } :=
    stored_view hh hrb hLd hviewd (by show (vd.elems ++ vsrc.elems.drop k).length ≤ vd.cap; omega) hcapd hzd hd
  have henv := env_split winSplitOff ts td s (u64V k) d s' d' res rfl rfl hss hsd hres
  have ls : List.lookup "src" (winEnv winSplitOff [ts, Ty.u64, td] [s, u64V k, d] res) = some (s, ts) := by
    rw [henv, lookup_self]
  have li : List.lookup "i" (winEnv winSplitOff [ts, Ty.u64, td] [s, u64V k, d] res) =
      some (u64V k, Ty.u64) := by
    rw [henv, lookup_ne (x := "i") (y := "src") _ _ (by first | decide | simp), lookup_self]
  have ld : List.lookup "dst" (winEnv winSplitOff [ts, Ty.u64, td] [s, u64V k, d] res) = some (d, td) := by
    rw [henv, lookup_ne (x := "dst") (y := "src") _ _ (by first | decide | simp),
      lookup_ne (x := "dst") (y := "i") _ _ (by first | decide | simp), lookup_self]
  have ls' : List.lookup "src'" (winEnv winSplitOff [ts, Ty.u64, td] [s, u64V k, d] res) =
      some (s', ts) := by
    rw [henv, lookup_ne (x := "src'") (y := "src") _ _ (by first | decide | simp),
      lookup_ne (x := "src'") (y := "i") _ _ (by first | decide | simp),
      lookup_ne (x := "src'") (y := "dst") _ _ (by first | decide | simp), lookup_self]
  have ld' : List.lookup "dst'" (winEnv winSplitOff [ts, Ty.u64, td] [s, u64V k, d] res) =
      some (d', td) := by
    rw [henv, lookup_ne (x := "dst'") (y := "src") _ _ (by first | decide | simp),
      lookup_ne (x := "dst'") (y := "i") _ _ (by first | decide | simp),
      lookup_ne (x := "dst'") (y := "dst") _ _ (by first | decide | simp),
      lookup_ne (x := "dst'") (y := "src'") _ _ (by first | decide | simp), lookup_self]
  have hiInt : envInt (winEnv winSplitOff [ts, Ty.u64, td] [s, u64V k, d] res) "i" = some (k : Int) := by
    rw [envInt_of li]
    first
    | rfl
    | simp [Val.ofOwned, Val.asInt, u64V]
  have e1 : ((({ vsrc with elems := vsrc.elems.take k } : View).len : Nat) : Int) = (k : Int) := by
    show (((vsrc.elems.take k).length : Nat) : Int) = (k : Int)
    omega
  have e2 : ((({ vd with elems := vd.elems ++ vsrc.elems.drop k } : View).len : Nat) : Int) =
      ((vd.len : Nat) : Int) + ((vsrc.len : Nat) : Int) - (k : Int) := by
    show (((vd.elems ++ vsrc.elems.drop k).length : Nat) : Int) =
      ((vd.elems.length : Nat) : Int) + ((vsrc.elems.length : Nat) : Int) - (k : Int)
    omega
  intro r hr
  have hr' : r ∈ [rEq (tM "src'" "len") (.name "i"),
      rEq (tM "dst'" "len") (.sub (.add (tM "dst" "len") (tM "src" "len")) (.name "i"))] ++
      keptFacts (isRingTy ts) [("src", "src'")] ++ keptFacts (isRingTy td) [("dst", "dst'")] := by
    first
    | exact hr
    | simpa [winSplitOff] using hr
  rcases List.mem_append.mp hr' with hr' | hr'
  · rcases List.mem_append.mp hr' with hr' | hr'
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact relHolds_eq_vals (evalVal_tM ls' hLs (measure_len hviews')) (evalVal_name_int hiInt) e1
      · rw [List.mem_singleton] at hr'
        subst hr'
        exact relHolds_eq_vals (evalVal_tM ld' hLd (measure_len hviewd'))
          (evalVal_sub_of (evalVal_add_of (evalVal_tM ld hLd (measure_len hviewd))
            (evalVal_tM ls hLs (measure_len hviews))) (evalVal_name_int hiInt)) e2
    · exact kept_holds (ring := isRingTy ts) ls ls' hLs hviews hviews' rfl
        (fun hring => ⟨(hh ts Ls hLs).trans hring, rfl⟩) r hr'
  · exact kept_holds (ring := isRingTy td) ld ld' hLd hviewd hviewd' rfl
      (fun hring => ⟨(hh td Ld hLd).trans hring, rfl⟩) r hr'

/-- `grow` and `grow_paged`, whose applications and facts are one. -/
theorem grow_facts {row : WindowRow} (he : row.eval = winGrow.eval) (hf : row.facts = winGrow.facts)
    (hb : row.boxed = true) (hn : row.op.names = ["w", "c"])
    (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    (hev : row.eval lay tys vs = some res) :
    ∀ r ∈ row.facts tys, relHolds inv [] lay (winEnv row tys vs res) r := by
  rw [he] at hev
  obtain ⟨t, u, b, c, k, rfl, rfl, hk, hg⟩ := grow_eval hev
  obtain ⟨inner, w, L, v, w', hbx, hub, hv, hck, hst, hres⟩ := growTo_some hg
  obtain ⟨hL, hview⟩ := viewOf_some hv
  obtain ⟨hle, _, _⟩ := view_wf hview
  have hle' : v.elems.length ≤ v.cap := hle
  have hc : c = u64V k := u64Of?_some hk
  subst hc
  have hview' : L.view w' = some { elems := v.elems, cap := k, head := 0 } :=
    stored_view hh hrb hL hview (by show v.elems.length ≤ k; omega) (Or.inl rfl)
      (fun _ => rfl) hst
  have henv := env_grow row t u b (u64V k) w w' inner res hb hn hbx hub rfl hres
  have lw : List.lookup "w" (winEnv row [t, u] [b, u64V k] res) = some (w, inner) := by
    rw [henv, lookup_self]
  have lc : List.lookup "c" (winEnv row [t, u] [b, u64V k] res) =
      some (u64V k, (boxContent u).getD u) := by
    rw [henv, lookup_ne (x := "c") (y := "w") _ _ (by first | decide | simp), lookup_self]
  have lw' : List.lookup "w'" (winEnv row [t, u] [b, u64V k] res) = some (w', inner) := by
    rw [henv, lookup_ne (x := "w'") (y := "w") _ _ (by first | decide | simp),
      lookup_ne (x := "w'") (y := "c") _ _ (by first | decide | simp), lookup_self]
  have hcInt : envInt (winEnv row [t, u] [b, u64V k] res) "c" = some (k : Int) := by
    rw [envInt_of lc]
    first
    | rfl
    | simp [Val.ofOwned, Val.asInt, u64V]
  have e1 : ((({ elems := v.elems, cap := k, head := 0 } : View).cap : Nat) : Int) = (k : Int) := rfl
  have e2 : ((({ elems := v.elems, cap := k, head := 0 } : View).len : Nat) : Int) = ((v.len : Nat) : Int) :=
    rfl
  rw [hf]
  intro r hr
  have hr' : r ∈ [rEq (tM "w'" "cap") (.name "c"), rEq (tM "w'" "len") (tM "w" "len")] := hr
  rcases List.mem_cons.mp hr' with rfl | hr'
  · exact relHolds_eq_vals (evalVal_tM lw' hL (measure_cap hview')) (evalVal_name_int hcInt) e1
  · rw [List.mem_singleton] at hr'
    subst hr'
    exact relHolds_eq_vals (evalVal_tM lw' hL (measure_len hview')) (evalVal_tM lw hL (measure_len hview)) e2

theorem placeFront_facts (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    (hadm : (winPlaceFront.admits tys).isSome = true) (hev : winPlaceFront.eval lay tys vs = some res) :
    ∀ r ∈ winPlaceFront.facts tys,
      relHolds inv [] lay (winEnv winPlaceFront tys vs res) r := by
  obtain ⟨t, e, s, rfl, hs, hring⟩ := placeFront_admits hadm
  obtain ⟨w, x, L, v, w', rfl, hv, hlt, hst, hres⟩ := placeFront_eval hev
  obtain ⟨hL, hview⟩ := viewOf_some hv
  have hlt' : v.elems.length < v.cap := hlt
  have hpos : 0 < v.cap := by omega
  have hrt : isRingTy t = true := isRingTy_of hs hring
  have hhs : L.head.isSome = true := (hh t L hL).trans hrt
  have hq : (v.head + v.cap - 1) % v.cap < v.cap := Nat.mod_lt _ hpos
  have hzf : isRingTy t = false → (v.head + v.cap - 1) % v.cap = 0 :=
    fun hr => absurd (hrt.symm.trans hr) (by decide)
  have hview' : L.view w' =
      some { v with elems := x :: v.elems, head := (v.head + v.cap - 1) % v.cap } :=
    stored_view hh hrb hL hview
      (by
        show (x :: v.elems).length ≤ v.cap
        first
        | exact hlt'
        | (simp; omega))
      (Or.inr hq) hzf hst
  have henv := env_wv winPlaceFront t e w x w' res rfl rfl hs hres
  have lw : List.lookup "w" (winEnv winPlaceFront [t, e] [w, x] res) = some (w, t) := by
    rw [henv, lookup_self]
  have lw' : List.lookup "w'" (winEnv winPlaceFront [t, e] [w, x] res) = some (w', t) := by
    rw [henv, lookup_ne (x := "w'") (y := "w") _ _ (by first | decide | simp),
      lookup_ne (x := "w'") (y := "v") _ _ (by first | decide | simp), lookup_self]
  have e1 : ((({ v with elems := x :: v.elems, head := (v.head + v.cap - 1) % v.cap } : View).len : Nat) :
      Int) = ((v.len : Nat) : Int) + 1 := by
    show ((v.elems.length + 1 : Nat) : Int) = ((v.elems.length : Nat) : Int) + 1
    omega
  have e2 : ((({ v with elems := x :: v.elems, head := (v.head + v.cap - 1) % v.cap } : View).cap : Nat) :
      Int) = ((v.cap : Nat) : Int) := rfl
  have e3 : (0 : Int) ≤
      ((({ v with elems := x :: v.elems, head := (v.head + v.cap - 1) % v.cap } : View).head : Nat) : Int) := by
    show (0 : Int) ≤ (((v.head + v.cap - 1) % v.cap : Nat) : Int)
    omega
  have e4 : ((({ v with elems := x :: v.elems, head := (v.head + v.cap - 1) % v.cap } : View).head : Nat) :
      Int) ≤ ((({ v with elems := x :: v.elems, head := (v.head + v.cap - 1) % v.cap } : View).cap : Nat) :
        Int) := by
    show (((v.head + v.cap - 1) % v.cap : Nat) : Int) ≤ ((v.cap : Nat) : Int)
    first
    | omega
    | exact_mod_cast Nat.le_of_lt hq
  intro r hr
  have hr' : r ∈ [rEq (tM "w'" "len") (.add (tM "w" "len") (tK 1)), rEq (tM "w'" "cap") (tM "w" "cap"),
      rLe (tK 0) (tM "w'" "head"), rLe (tM "w'" "head") (tM "w'" "cap")] := hr
  rcases List.mem_cons.mp hr' with rfl | hr'
  · exact relHolds_eq_vals (evalVal_tM lw' hL (measure_len hview'))
      (evalVal_add_of (evalVal_tM lw hL (measure_len hview)) (evalVal_tK 1)) e1
  rcases List.mem_cons.mp hr' with rfl | hr'
  · exact relHolds_eq_vals (evalVal_tM lw' hL (measure_cap hview')) (evalVal_tM lw hL (measure_cap hview)) e2
  rcases List.mem_cons.mp hr' with rfl | hr'
  · exact relHolds_le_vals (evalVal_tK 0) (evalVal_tM lw' hL (measure_head hview' hhs)) e3
  rw [List.mem_singleton] at hr'
  subst hr'
  exact relHolds_le_vals (evalVal_tM lw' hL (measure_head hview' hhs)) (evalVal_tM lw' hL (measure_cap hview'))
    e4

theorem takeFront_facts (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    (hadm : (winTakeFront.admits tys).isSome = true) (hev : winTakeFront.eval lay tys vs = some res) :
    ∀ r ∈ winTakeFront.facts tys,
      relHolds inv [] lay (winEnv winTakeFront tys vs res) r := by
  obtain ⟨t, s, rfl, hs, hring⟩ := takeFront_admits hadm
  obtain ⟨w, L, v, x, w', rfl, hv, hx, hst, hres⟩ := takeFront_eval hev
  obtain ⟨hL, hview⟩ := viewOf_some hv
  obtain ⟨hle, _, _⟩ := view_wf hview
  have hle' : v.elems.length ≤ v.cap := hle
  have hlpos : 0 < v.elems.length := length_pos_of_head? hx
  have hpos : 0 < v.cap := by omega
  have hrt : isRingTy t = true := isRingTy_of hs hring
  have hhs : L.head.isSome = true := (hh t L hL).trans hrt
  have hq : (v.head + 1) % v.cap < v.cap := Nat.mod_lt _ hpos
  have hzf : isRingTy t = false → (v.head + 1) % v.cap = 0 :=
    fun hr => absurd (hrt.symm.trans hr) (by decide)
  have hlen : v.elems.tail.length = v.elems.length - 1 := by
    first
    | (simp; done)
    | exact List.length_tail _
    | exact List.length_tail
  have hview' : L.view w' = some { v with elems := v.elems.tail, head := (v.head + 1) % v.cap } :=
    stored_view hh hrb hL hview (by show v.elems.tail.length ≤ v.cap; omega) (Or.inr hq) hzf hst
  have henv := env_w winTakeFront t w w' res rfl rfl hs hres
  have lw : List.lookup "w" (winEnv winTakeFront [t] [w] res) = some (w, t) := by
    rw [henv, lookup_self]
  have lw' : List.lookup "w'" (winEnv winTakeFront [t] [w] res) = some (w', t) := by
    rw [henv, lookup_ne (x := "w'") (y := "w") _ _ (by first | decide | simp), lookup_self]
  have e1 : ((({ v with elems := v.elems.tail, head := (v.head + 1) % v.cap } : View).len : Nat) : Int) + 1 =
      ((v.len : Nat) : Int) := by
    show ((v.elems.tail.length : Nat) : Int) + 1 = ((v.elems.length : Nat) : Int)
    omega
  have e2 : ((({ v with elems := v.elems.tail, head := (v.head + 1) % v.cap } : View).cap : Nat) : Int) =
      ((v.cap : Nat) : Int) := rfl
  have e3 : (0 : Int) ≤
      ((({ v with elems := v.elems.tail, head := (v.head + 1) % v.cap } : View).head : Nat) : Int) := by
    show (0 : Int) ≤ (((v.head + 1) % v.cap : Nat) : Int)
    omega
  have e4 : ((({ v with elems := v.elems.tail, head := (v.head + 1) % v.cap } : View).head : Nat) : Int) ≤
      ((({ v with elems := v.elems.tail, head := (v.head + 1) % v.cap } : View).cap : Nat) : Int) := by
    show (((v.head + 1) % v.cap : Nat) : Int) ≤ ((v.cap : Nat) : Int)
    first
    | omega
    | exact_mod_cast Nat.le_of_lt hq
  intro r hr
  have hr' : r ∈ [rEq (.add (tM "w'" "len") (tK 1)) (tM "w" "len"), rEq (tM "w'" "cap") (tM "w" "cap"),
      rLe (tK 0) (tM "w'" "head"), rLe (tM "w'" "head") (tM "w'" "cap")] := hr
  rcases List.mem_cons.mp hr' with rfl | hr'
  · exact relHolds_eq_vals (evalVal_add_of (evalVal_tM lw' hL (measure_len hview')) (evalVal_tK 1))
      (evalVal_tM lw hL (measure_len hview)) e1
  rcases List.mem_cons.mp hr' with rfl | hr'
  · exact relHolds_eq_vals (evalVal_tM lw' hL (measure_cap hview')) (evalVal_tM lw hL (measure_cap hview)) e2
  rcases List.mem_cons.mp hr' with rfl | hr'
  · exact relHolds_le_vals (evalVal_tK 0) (evalVal_tM lw' hL (measure_head hview' hhs)) e3
  rw [List.mem_singleton] at hr'
  subst hr'
  exact relHolds_le_vals (evalVal_tM lw' hL (measure_head hview' hhs)) (evalVal_tM lw' hL (measure_cap hview'))
    e4

theorem clear_facts (hh : Layouts.HeadsFollowShapes lay) (hrb : Layouts.ReadsBack lay)
    (hadm : (winClear.admits tys).isSome = true) (hev : winClear.eval lay tys vs = some res) :
    ∀ r ∈ winClear.facts tys,
      relHolds inv [] lay (winEnv winClear tys vs res) r := by
  obtain ⟨t, s, rfl, hs⟩ := clear_admits hadm
  obtain ⟨w, L, v, w', rfl, hv, hst, hres⟩ := clear_eval hev
  obtain ⟨hL, hview⟩ := viewOf_some hv
  obtain ⟨_, hcap, _⟩ := view_wf hview
  have hz : isRingTy t = false → v.head = 0 := fun hr => head_zero hh hL hview hr
  have hview' : L.view w' = some { v with elems := [] } :=
    stored_view hh hrb hL hview (by show ([] : List Owned).length ≤ v.cap; exact Nat.zero_le _) hcap hz hst
  have henv := env_w winClear t w w' res rfl rfl hs hres
  have lw : List.lookup "w" (winEnv winClear [t] [w] res) = some (w, t) := by
    rw [henv, lookup_self]
  have lw' : List.lookup "w'" (winEnv winClear [t] [w] res) = some (w', t) := by
    rw [henv, lookup_ne (x := "w'") (y := "w") _ _ (by first | decide | simp), lookup_self]
  have e1 : ((({ v with elems := [] } : View).len : Nat) : Int) = 0 := by
    first
    | rfl
    | (show ((([] : List Owned).length : Nat) : Int) = 0; simp)
  intro r hr
  have hr' : r ∈ [rEq (tM "w'" "len") (tK 0)] ++ keptFacts (isRingTy t) [("w", "w'")] := hr
  rcases List.mem_append.mp hr' with hr' | hr'
  · rw [List.mem_singleton] at hr'
    subst hr'
    exact relHolds_eq_vals (evalVal_tM lw' hL (measure_len hview')) (evalVal_tK 0) e1
  · exact kept_holds (ring := isRingTy t) lw lw' hL hview hview' rfl
      (fun hring => ⟨(hh t L hL).trans hring, rfl⟩) r hr'

end Rows

end WinFacts

open WinFacts in
theorem windowRowFactsSound : WindowRowFactsSound := by
  intro inv lay row tys vs res hh hrb hrow hadm hev r hr
  simp only [windowRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact placeBack_facts hh hrb hadm hev r hr
  · exact takeBack_facts hh hrb hadm hev r hr
  · exact insertAt_facts hh hrb hadm hev r hr
  · exact removeAt_facts hh hrb hadm hev r hr
  · exact append_facts hh hrb hadm hev r hr
  · exact splitOff_facts hh hrb hadm hev r hr
  · exact grow_facts (row := winGrow) rfl rfl rfl rfl hh hrb hev r hr
  · exact grow_facts (row := winGrowPaged) rfl rfl rfl rfl hh hrb hev r hr
  · exact placeFront_facts hh hrb hadm hev r hr
  · exact takeFront_facts hh hrb hadm hev r hr
  · exact clear_facts hh hrb hadm hev r hr
  · exact absurd hr (by simp [winFreeEmpty])

end Kernel
