module

public import Whitefoot.OpProof.WindowFacts
public import Whitefoot.StateProof.Header.Observed

/-!
# What a growth and a ring's front row change (STATE-3, OP-10, OP-17)

`changedPlaces` lists, for the operation table's growth rows and a ring's two
front rows, fewer places than their effect rows write, and a loop's header
keeps every other place [STATE-5]. This file proves that list against the
rows' Result values (part L5), under the machine's layout of a window: the
content a row stores is the content before it with the listed places taken
from the new one (`grow_changes`, `growPaged_changes`, `placeFront_changes`,
`takeFront_changes`). So a growth keeps the length and every element, and a
front row keeps the capacity.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace WindowChanges

open WinFacts

variable {σ : StateSetting}

/-! ## The slots of a window with its head at zero -/

theorem get?_toList : ∀ (ps : Parts) (i : Nat), ps.toList[i]? = ps.get? i
  | .nil, _ => by simp [Parts.toList, Parts.get?]
  | .vacant _, 0 | .full _ _, 0 => rfl
  | .vacant r, i + 1 | .full _ r, i + 1 => get?_toList r i

theorem length_toList : ∀ ps : Parts, ps.toList.length = ps.length
  | .nil => rfl
  | .vacant r | .full _ r => congrArg Nat.succ (length_toList r)

/-- A list of `n` values taken from `n` positions takes one from each. -/
theorem filterMap_full {α : Type} (f : Nat → Option α) : ∀ n, ((List.range n).filterMap f).length = n →
    ∀ k, k < n → ((List.range n).filterMap f)[k]? = f k
  | 0 => fun _ k hk => absurd hk (Nat.not_lt_zero k)
  | n + 1 => by
    intro h k hk
    have hle : ((List.range n).filterMap f).length ≤ n :=
      Nat.le_trans (List.length_filterMap_le f (List.range n)) (Nat.le_of_eq List.length_range)
    rw [List.range_succ, List.filterMap_append] at h ⊢
    cases hf : f n with
    | none =>
      have e : [n].filterMap f = [] := by simp [hf]
      rw [e, List.append_nil] at h
      omega
    | some a =>
      have e : [n].filterMap f = [a] := by simp [hf]
      rw [e, List.length_append, List.length_singleton] at h
      have hn : ((List.range n).filterMap f).length = n := by omega
      rw [e]
      by_cases hkn : k < n
      · rw [List.getElem?_append_left (by omega)]
        exact filterMap_full f n hn k hkn
      · have hk' : k = n := by omega
        rw [hk', List.getElem?_append_right (by omega), hn, hf]
        simp

theorem filter_count_ge {p : Nat → Bool} : ∀ c n : Nat, n ≤ c → (∀ k, k < n → p k = true) →
    n ≤ ((List.range c).filter p).length
  | 0, n, h, _ => Nat.le_trans h (Nat.zero_le _)
  | c + 1, n, h, hp => by
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hn : n = c + 1
    · have h1 := filter_count_ge c c (Nat.le_refl c) fun k hk => hp k (by omega)
      have e : [c].filter p = [c] := by simp [hp c (by omega)]
      rw [e, List.length_singleton]
      omega
    · have h1 := filter_count_ge c n (by omega) hp
      omega

/-- Where the first `n` positions meet a predicate and only `n` of them do,
no later one does. -/
theorem filter_rest {p : Nat → Bool} : ∀ c n : Nat, n ≤ c → (∀ k, k < n → p k = true) →
    ((List.range c).filter p).length = n → ∀ j, n ≤ j → j < c → p j = false
  | 0, _, _, _, _, j, _, hj => absurd hj (Nat.not_lt_zero j)
  | c + 1, n, _, hp, hl, j, hj, hjc => by
    have hn : n ≤ c := by omega
    have h1 := filter_count_ge c n hn hp
    rw [List.range_succ, List.filter_append, List.length_append] at hl
    by_cases hc : j = c
    · rw [hc]
      cases hpc : p c with
      | false => rfl
      | true =>
        have e : [c].filter p = [c] := by simp [hpc]
        rw [e, List.length_singleton] at hl
        omega
    · exact filter_rest c n hn hp (by omega) j hj (by omega)

/-- What a window the machine's layout reads holds: its length and capacity
in their words, one slot for each unit of capacity and, with its head at
zero, its element `i` in slot `i` and no value in a later slot. -/
theorem machine_view {ring : Bool} {w : Owned} {v : View} (h : (WindowLayout.machine ring).view w = some v) :
    natAt? w [Layout.len] = some v.len ∧ natAt? w [Layout.cap] = some v.cap ∧
      ∃ heap tag ps, w.at? [Layout.slots] = some (.agg heap tag ps) ∧ ps.length = v.cap ∧
        (ring = false → ∀ i, (ps.get? i).join = v.elems[i]?) := by
  rw [view_split] at h
  obtain ⟨n, hn, h⟩ := bind_some h
  obtain ⟨c, hc, h⟩ := bind_some h
  obtain ⟨hd, hhd, h⟩ := bind_some h
  obtain ⟨ss, hss, h⟩ := bind_some h
  obtain ⟨heap, tag, ps, hs, rfl⟩ : ∃ heap tag ps, w.at? [Layout.slots] = some (.agg heap tag ps) ∧
      ps.toList = ss := by
    unfold slotsAt at hss
    generalize hs : w.at? (WindowLayout.machine ring).slots = o at hss
    cases o with
    | none => simp at hss
    | some x =>
      cases x
      case agg heap tag ps => exact ⟨heap, tag, ps, hs, Option.some.inj hss⟩
      all_goals simp at hss
  unfold viewCore at h
  split at h
  next h1 =>
    split at h
    next h2 =>
      have e := Option.some.inj h
      subst e
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at h1 h2
      obtain ⟨⟨hnc, hlen⟩, _⟩ := h1
      obtain ⟨hfull, hcount⟩ := h2
      refine ⟨hn.trans (congrArg some hfull.symm), hc, heap, tag, ps, hs, (length_toList ps).symm.trans hlen, ?_⟩
      intro hr i
      subst hr
      have h0 : hd = 0 := (Option.some.inj (show some 0 = some hd from hhd)).symm
      have hslot : ∀ k, k < c → (hd + k) % (max c 1) = k := by
        intro k hk
        rw [h0, Nat.zero_add, show max c 1 = c by omega]
        exact Nat.mod_eq_of_lt hk
      have helem : ∀ k, k < n →
          ((List.range n).filterMap fun k => (ps.toList[(hd + k) % (max c 1)]?).join)[k]? = (ps.toList[k]?).join := by
        intro k hk
        refine (filterMap_full _ n hfull k hk).trans ?_
        show (ps.toList[(hd + k) % (max c 1)]?).join = _
        rw [hslot k (by omega)]
      show (ps.get? i).join = ((List.range n).filterMap fun k => (ps.toList[(hd + k) % (max c 1)]?).join)[i]?
      rw [← get?_toList]
      rcases Nat.lt_or_ge i n with hi | hi
      · exact (helem i hi).symm
      · refine Eq.trans ?_ (List.getElem?_eq_none (by rw [hfull]; exact hi)).symm
        rcases Nat.lt_or_ge i c with hic | hic
        · have hp := filter_rest (p := fun j => (ps.toList[j]?).join.isSome) c n hnc (fun k hk => by
            show (ps.toList[k]?).join.isSome = true
            rw [← helem k hk, isSome_getElem?_eq, hfull]
            exact decide_eq_true hk) hcount i hi hic
          have hp' : (ps.toList[i]?).join.isSome = false := hp
          generalize (ps.toList[i]?).join = x at hp' ⊢
          cases x with
          | none => rfl
          | some _ => cases hp'
        · rw [List.getElem?_eq_none (show ps.toList.length ≤ i by omega)]
          rfl
    next => simp at h
  next => simp at h

/-- Whether a window's length and capacity are stored as `u64` numbers, and the
window is no map, as every window of a type is [WIN-1]. A row reads the numbers
alone and stores them as `u64`. -/
def StoredWords (w : Owned) : Prop :=
  (∃ n, w.at? [Layout.len] = some (u64V n)) ∧ (∃ n, w.at? [Layout.cap] = some (u64V n)) ∧ ∀ m, w ≠ .keyed m

theorem word_at {w : Owned} {p : Path} {n : Nat} (h : natAt? w p = some n)
    (hu : ∃ k, w.at? p = some (u64V k)) : w.at? p = some (u64V n) := by
  obtain ⟨k, hk⟩ := hu
  have e : natAt? w p = some k := by simp [natAt?, hk, u64V]
  rw [e] at h
  cases h
  exact hk

/-! ## The parts a store sets -/

/-- The parts the machine's layout sets as it stores a window, in order. -/
theorem machine_steps {ring : Bool} {w w' : Owned} {v : View}
    (h : (WindowLayout.machine ring).store w v = some w') :
    ∃ w1 w2 w3 heap tag ps, w.setAt [Layout.len] (some (u64V v.len)) = some w1 ∧
      w1.setAt [Layout.cap] (some (u64V v.cap)) = some w2 ∧
      (ring = true → w2.setAt [Layout.head] (some (u64V v.head)) = some w3) ∧ (ring = false → w3 = w2) ∧
      w3.at? [Layout.slots] = some (.agg heap tag ps) ∧
      w3.setAt [Layout.slots] (some (.agg heap tag (Parts.ofList v.slots))) = some w' := by
  rw [store_split] at h
  obtain ⟨w1, h1, h⟩ := bind_some h
  obtain ⟨w2, h2, h⟩ := bind_some h
  obtain ⟨w3, h3, h4⟩ := bind_some h
  unfold slotsSet at h4
  generalize hs : w3.at? (WindowLayout.machine ring).slots = o at h4
  cases o with
  | none => simp at h4
  | some x =>
    cases x
    case agg heap tag ps =>
      refine ⟨w1, w2, w3, heap, tag, ps, h1, h2, ?_, ?_, hs, ?_⟩
      · intro hr
        subst hr
        exact h3
      · intro hr
        subst hr
        exact (Option.some.inj (show some w2 = some w3 from h3)).symm
      · first
        | exact h4
        | simpa [WindowLayout.machine] using h4
    all_goals simp at h4

theorem at_other {w w' : Owned} {i j : Nat} {x : Option Owned} (h : w.setAt [i] x = some w') (hj : j ≠ i) :
    w'.at? [j] = w.at? [j] := by
  exact (setAt_reads [] i w w' x h).2 [j] (fun p => hj (List.cons_prefix_cons.1 p).1.symm)
    fun p => hj (List.cons_prefix_cons.1 p).1

theorem at_set {w w' : Owned} {i : Nat} {x : Option Owned} (h : w.setAt [i] x = some w') : w'.at? [i] = x :=
  (setAt_reads [] i w w' x h).1

/-- No map comes of a part set in a value that is none. -/
theorem still_unkeyed {w w' : Owned} {i : Nat} {rest : Path} {x : Option Owned} (h : w.setAt (i :: rest) x = some w')
    (hw : ∀ m, w ≠ .keyed m) : ∀ m, w' ≠ .keyed m := by
  intro m e
  rcases setAt_tag h with ⟨t, _, ht⟩ | ⟨n, _, hn, _⟩
  · rw [e] at ht
    simp [Owned.tag?] at ht
  · exact hw n hn

theorem unmapped_one {w : Owned} (hw : ∀ m, w ≠ .keyed m) (i : Nat) : w.unmapped [i] = true := by
  refine unmapped_iff.2 fun x r e hr m => ?_
  cases x with
  | nil =>
    intro h
    rw [show w.at? [] = some w by simp [Owned.at?]] at h
    exact hw m (Option.some.inj h)
  | cons a x =>
    obtain ⟨_, e⟩ := List.cons.inj (e : i :: [] = a :: (x ++ r))
    exact absurd (List.append_eq_nil_iff.1 e.symm).2 hr

theorem set?_length {ps ps' : Parts} {i : Nat} {x : Option Owned} (h : ps.set? i x = some ps') :
    ps.length = ps'.length :=
  (setAt_shape (a := .agg false 0 ps) (b := .agg false 0 ps') (i := i) (rest := []) (x := x)
    (by rw [setAt_single, h]; rfl)).2

/-- A descriptor word and another part can be set in either order. -/
theorem setAt_comm {w w1 w2 : Owned} {i j n : Nat} {y : Option Owned} (hij : i ≠ j)
    (h1 : w.setAt [i] (some (u64V n)) = some w1) (h2 : w1.setAt [j] y = some w2) :
    ∃ u, w.setAt [j] y = some u ∧ u.setAt [i] (some (u64V n)) = some w2 := by
  cases w
  case agg hp tg ps =>
    generalize some (u64V n) = x at h1 ⊢
    obtain ⟨p1, s1, rfl⟩ := setAt_one_agg h1
    obtain ⟨p2, s2, rfl⟩ := setAt_one_agg h2
    have hj : j < p1.length := (set?_isSome p1 j y).1 (by rw [s2]; rfl)
    have hi : i < ps.length := (set?_isSome ps i x).1 (by rw [s1]; rfl)
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((set?_isSome ps j y).2 (by rw [set?_length s1]; exact hj))
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 ((set?_isSome q i x).2 (by rw [← set?_length hq]; exact hi))
    have he : r = p2 := by
      refine parts_ext r p2 ?_ fun k => congrArg Option.join ?_
      · rw [← set?_length hr, ← set?_length hq, ← set?_length s2, set?_length s1]
      · by_cases hki : k = i
        · rw [hki, get?_set?_self q i x r hr, get?_set?_ne p1 j y p2 i s2 hij, get?_set?_self ps i x p1 s1]
        · rw [get?_set?_ne q i x r k hr hki]
          by_cases hkj : k = j
          · rw [hkj, get?_set?_self ps j y q hq, get?_set?_self p1 j y p2 s2]
          · rw [get?_set?_ne ps j y q k hq hkj, get?_set?_ne p1 j y p2 k s2 hkj, get?_set?_ne ps i x p1 k s1 hki]
    refine ⟨.agg hp tg q, ?_, ?_⟩
    · rw [setAt_single, hq]
      rfl
    · rw [setAt_single, hr, he]
      rfl
  case keyed s =>
    obtain ⟨p1, k1, rfl⟩ := Option.map_eq_some_iff.mp
      (show (Sparse.pack s.numbers i (some (u64V n))).map (fun ps => Owned.keyed (s.put i ps)) = some w1 from h1)
    obtain ⟨p2, k2, rfl⟩ := Option.map_eq_some_iff.mp
      (show (Sparse.pack (s.put i p1).numbers j y).map (fun ps => Owned.keyed ((s.put i p1).put j ps)) =
        some w2 from h2)
    rw [Sparse.numbers_put] at k2
    refine ⟨.keyed (s.put j p2), ?_, ?_⟩
    · show (Sparse.pack s.numbers j y).map (fun ps => Owned.keyed (s.put j ps)) = _
      rw [k2]
      rfl
    · show (Sparse.pack (s.put j p2).numbers i (some (u64V n))).map
        (fun ps => Owned.keyed ((s.put j p2).put i ps)) = _
      rw [Sparse.numbers_put, k1]
      refine congrArg (fun z => some (Owned.keyed z))
        (Sparse.find_ext _ _ (by simp only [Sparse.numbers_put]) fun k => ?_)
      simp only [Sparse.find_put]
      by_cases a : k = i
      · have b : k ≠ j := fun b => hij (a.symm.trans b)
        rw [ite_eq_left a, ite_eq_right b, ite_eq_left a]
      · rw [ite_eq_right a, ite_eq_right a]
  all_goals simp [Owned.setAt] at h1

/-! ## The overlay of a window stored by the machine's layout -/

/-- What a setting gives of a window type the machine's layout stores: its
slots and measures lie where `WindowLayout.machine` puts them. -/
structure MachineWindow (σ : StateSetting) (t : σ.Ty) : Prop where
  slots : σ.slotsPath t = [Layout.slots]
  element : (σ.element t).isSome = true
  len : ∀ w, σ.measurePath t w "len" = some [Layout.len]
  cap : ∀ w, σ.measurePath t w "cap" = some [Layout.cap]

theorem takeFrom_of {o h z x : Owned} {i : Nat} (ho : ∀ m, o ≠ .keyed m) (hx : h.at? [i] = some x) (hz : o.setAt [i] (some x) = some z) :
    takeFrom h o [i] = z := by
  simp [takeFrom, Owned.takePart, Owned.at?, hx, hz, unmapped_one ho i]

theorem roomFrom_same {o h : Owned} {q : Path} {a c : Bool} {b d : Nat} {ps qs : Parts}
    (ho : o.at? q = some (.agg a b ps)) (hh : h.at? q = some (.agg c d qs)) (hl : ps.length = qs.length) :
    roomFrom h o q = o := by
  unfold roomFrom
  rw [ho, hh]
  exact ite_eq_right fun h => absurd h.2.1 (by omega)

/-- The overlay of a window's measure takes its word, the window's slot
sequence as long as the later one's. -/
theorem word_overlay {o h : Owned} {t : σ.Ty} {m : String} {s i : Nat} (hs : σ.slotsPath t = [s])
    (he : (σ.element t).isSome = true) (hm : ∀ w, σ.measurePath t w m = some [i]) :
    overlayPlace σ false o h t { path := [], word := some m } = takeFrom h (roomFrom h o [s]) [i] := by
  simp [overlayPlace, ChangedPlace.partsIn, ChangedPlace.roomsIn, ChangedPlace.fromEach, ChangedPlace.partsFrom,
    ChangedPlace.roomsFrom, wildParts, hs, he, hm, Owned.at?]

/-- The overlay of any element takes the slot sequence whole. -/
theorem slots_overlay {o h : Owned} {t : σ.Ty} {s : Nat} (hs : σ.slotsPath t = [s])
    (he : (σ.element t).isSome = true) :
    overlayPlace σ false o h t { path := [.index "*"] } = takeFrom h o [s] := by
  obtain ⟨el, hel⟩ := Option.isSome_iff_exists.1 he
  simp [overlayPlace, ChangedPlace.partsIn, ChangedPlace.roomsIn, ChangedPlace.fromEach, ChangedPlace.partsFrom,
    ChangedPlace.roomsFrom, wildParts, slotsBelow, hs, StateSetting.wild_of_element hel]

/-! A cell's window is its part 0, so an overlay below it is the window's. -/

theorem rebox_at (w : Owned) (q : Path) : (rebox w).at? (0 :: q) = w.at? q := by
  simp [rebox, Owned.at?, Parts.get?]

theorem rebox_set (w : Owned) (i : Nat) (q : Path) (x : Option Owned) :
    (rebox w).setAt (0 :: i :: q) x = (w.setAt (i :: q) x).map rebox := by
  simp only [rebox, Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Parts.get?]
  cases w.setAt (i :: q) x <;> rfl

theorem rebox_unmapped (w : Owned) (q : Path) : (rebox w).unmapped (0 :: q) = w.unmapped q := by
  rw [Bool.eq_iff_iff, unmapped_iff, unmapped_iff]
  constructor
  · intro h x r e hr m
    have one := h (0 :: x) r (by rw [e]; rfl) hr m
    rwa [rebox_at] at one
  · intro h x r e hr m
    cases x with
    | nil => simp [Owned.at?, rebox]
    | cons a x =>
      obtain ⟨rfl, e⟩ := List.cons.inj (e : 0 :: q = a :: (x ++ r))
      rw [rebox_at]
      exact h x r (List.cons.inj e).2 hr m

theorem rebox_room (h w : Owned) (i : Nat) (q : Path) :
    roomFrom (rebox h) (rebox w) (0 :: i :: q) = rebox (roomFrom h w (i :: q)) := by
  unfold roomFrom
  rw [rebox_at, rebox_at]
  cases w.at? (i :: q) with
  | none => rfl
  | some c =>
    cases h.at? (i :: q) with
    | none => cases c <;> rfl
    | some d =>
      cases c
      case agg hp t ps =>
        cases d
        case agg hp' t' qs =>
          dsimp only
          rw [rebox_unmapped]
          by_cases hc : t = t' ∧ ps.length < qs.length ∧ w.unmapped (i :: q) = true
          · rw [ite_eq_left hc, ite_eq_left hc, rebox_set]
            cases w.setAt (i :: q) (some (.agg hp t (ps.withRoom (qs.length - ps.length)))) <;> rfl
          · rw [ite_eq_right hc, ite_eq_right hc]
        all_goals rfl
      all_goals rfl

theorem rebox_take (h w : Owned) (i : Nat) (q : Path) :
    takeFrom (rebox h) (rebox w) (0 :: i :: q) = rebox (takeFrom h w (i :: q)) := by
  show (if (((rebox h).at? (0 :: (i :: q).dropLast)).isSome && (rebox w).unmapped (0 :: i :: q)) = true then
      ((rebox w).setAt (0 :: i :: q) ((rebox h).at? (0 :: i :: q))).getD (rebox w) else rebox w) =
    rebox (if ((h.at? (i :: q).dropLast).isSome && w.unmapped (i :: q)) = true then
      (w.setAt (i :: q) (h.at? (i :: q))).getD w else w)
  rw [rebox_at, rebox_at, rebox_unmapped, rebox_set]
  by_cases hc : ((h.at? (i :: q).dropLast).isSome && w.unmapped (i :: q)) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    cases w.setAt (i :: q) (h.at? (i :: q)) <;> rfl
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem box_overlay {tb tw : σ.Ty} (hinner : σ.field tb "inner" = some (0, tw)) {m : String} {s i : Nat}
    (hs : σ.slotsPath tw = [s]) (he : (σ.element tw).isSome = true) (hm : ∀ w, σ.measurePath tw w m = some [i])
    (w w' : Owned) :
    overlayPlace σ false (rebox w) (rebox w') tb { path := [.field "inner"], word := some m } =
      rebox (overlayPlace σ false w w' tw { path := [], word := some m }) := by
  rw [word_overlay hs he hm, ← rebox_take, ← rebox_room]
  simp [overlayPlace, ChangedPlace.partsIn, ChangedPlace.roomsIn, ChangedPlace.fromEach, ChangedPlace.partsFrom,
    ChangedPlace.roomsFrom, wildParts, hinner, hs, he, hm, rebox_at, Owned.at?]

theorem slots_length (v : View) : v.slots.length = v.cap := by simp [View.slots]

/-- The slot a growth's content gives each logical index is the index. -/
theorem slots_grown (es : List Owned) (c : Nat) (hle : es.length ≤ c) (i : Nat) :
    (((Parts.ofList (View.slots { elems := es, cap := c, head := 0 })).get? i).join) = es[i]? := by
  rw [get?_ofList]
  rcases Nat.lt_or_ge i c with hi | hi
  · rw [slots_get (v := { elems := es, cap := c, head := 0 }) (j := i) (show 0 < c by omega) hi]
    show es[(i + c - 0) % c]? = es[i]?
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have e1 : (View.slots { elems := es, cap := c, head := 0 })[i]? = none :=
      List.getElem?_eq_none (by rw [slots_length]; exact hi)
    have e2 : es[i]? = none := List.getElem?_eq_none (by omega)
    rw [e1, e2]
    rfl

/-- The window a growth stores is the window before it with the capacity
taken from the new one. -/
theorem grown_overlay {t : σ.Ty} (hσ : MachineWindow σ t) {w w' : Owned} {v : View} {c : Nat}
    (hv : (WindowLayout.machine false).view w = some v) (hw : StoredWords w) (hle : v.cap ≤ c)
    (hs : (WindowLayout.machine false).store w { elems := v.elems, cap := c, head := 0 } = some w') :
    overlayPlace σ false w w' t { path := [], word := some "cap" } = w' := by
  obtain ⟨hlen, _, heap0, tag0, ps0, h0, hlen0, hold⟩ := machine_view hv
  have hold := hold rfl
  have hfit : v.elems.length ≤ c := Nat.le_trans (view_wf hv).1 hle
  obtain ⟨w1, w2, w3, heap, tag, ps, h1, h2, _, h3, h4, h5⟩ := machine_steps hs
  have h3 := h3 rfl
  have hl0 : w.at? [Layout.len] = some (u64V (View.len { elems := v.elems, cap := c, head := 0 })) :=
    word_at hlen hw.1
  have hw1 : w1 = w := Option.some.inj (h1.symm.trans (Owned.setAt_of_at? [] w _ _ hl0))
  rw [hw1] at h2
  rw [h3] at h4 h5
  have s0 : w.at? [Layout.slots] = some (.agg heap tag ps) := (at_other h2 (by decide)).symm.trans h4
  have hps : ps = ps0 := by
    have e := s0.symm.trans h0
    cases e
    rfl
  have hjoin : ∀ i, (ps.get? i).join = v.elems[i]? := by
    rw [hps]
    exact hold
  have hnew := slots_grown v.elems c hfit
  have s' := at_set h5
  have c' : w'.at? [Layout.cap] = some (u64V c) := (at_other h5 (by decide)).trans (at_set h2)
  have hcount : ps.length ≤ (Parts.ofList (View.slots { elems := v.elems, cap := c, head := 0 })).length := by
    rw [ofList_length, slots_length, hps, hlen0]
    exact hle
  generalize Parts.ofList (View.slots { elems := v.elems, cap := c, head := 0 }) = qs at hnew s' h5 hcount
  rw [word_overlay hσ.slots hσ.element hσ.cap]
  by_cases hl : ps.length = qs.length
  · have hpq : ps = qs := parts_ext _ _ hl fun i => (hjoin i).trans (hnew i).symm
    have e : w2 = w' := by
      rw [hpq] at h4
      exact Option.some.inj ((Owned.setAt_of_at? [] w2 _ _ h4).symm.trans h5)
    rw [roomFrom_same s0 s' hl, takeFrom_of hw.2.2 c' h2, e]
  · have hlt : ps.length < qs.length := by omega
    have hm : ps.withRoom (qs.length - ps.length) = qs :=
      parts_ext _ _ (by rw [withRoom_length]; omega) fun i => by
        rw [withRoom_get, hjoin i, hnew i]
    obtain ⟨u, hu, hz⟩ := setAt_comm (by decide) h2 h5
    have e : roomFrom w' w [Layout.slots] = u := by
      unfold roomFrom
      rw [s0, s']
      simp [hlt, hm, hu, unmapped_one hw.2.2 Layout.slots]
    rw [e, takeFrom_of (still_unkeyed hu hw.2.2) c' hz]

/-- The ring a front row stores is the ring before it with the length, the
head and every slot taken from the new one: its capacity is the old one. -/
theorem front_overlay {t : σ.Ty} (hσ : MachineWindow σ t)
    (hhead : ∀ w, σ.measurePath t w "head" = some [Layout.head]) {w w' : Owned} {v v' : View}
    (hv : (WindowLayout.machine true).view w = some v) (hw : StoredWords w) (hcap : v'.cap = v.cap)
    (hs : (WindowLayout.machine true).store w v' = some w') :
    headerOverlay σ false w w' t
      [{ path := [], word := some "len" }, { path := [], word := some "head" }, { path := [.index "*"] }] = w' := by
  obtain ⟨_, hc0, heap0, tag0, ps0, h0, hlen0, _⟩ := machine_view hv
  obtain ⟨w1, w2, w3, heap, tag, ps, h1, h2, h3, _, h4, h5⟩ := machine_steps hs
  have h3 := h3 rfl
  have hw2 : w2 = w1 := by
    have e : w1.at? [Layout.cap] = some (u64V v'.cap) := by
      rw [at_other h1 (by decide), hcap]
      exact word_at hc0 hw.2.1
    exact Option.some.inj (h2.symm.trans (Owned.setAt_of_at? [] w1 _ _ e))
  rw [hw2] at h3
  have s1 : w1.at? [Layout.slots] = some (.agg heap tag ps) := (at_other h3 (by decide)).symm.trans h4
  have s0 : w.at? [Layout.slots] = some (.agg heap tag ps) := (at_other h1 (by decide)).symm.trans s1
  have hps : ps = ps0 := by
    have e := s0.symm.trans h0
    cases e
    rfl
  have hl : ps.length = (Parts.ofList v'.slots).length := by
    rw [ofList_length, slots_length, hcap, hps, hlen0]
  have s' := at_set h5
  have l' : w'.at? [Layout.len] = some (u64V v'.len) :=
    (at_other h5 (by decide)).trans ((at_other h3 (by decide)).trans (at_set h1))
  have d' : w'.at? [Layout.head] = some (u64V v'.head) := (at_other h5 (by decide)).trans (at_set h3)
  have a1 : overlayPlace σ false w w' t { path := [], word := some "len" } = w1 := by
    rw [word_overlay hσ.slots hσ.element hσ.len, roomFrom_same s0 s' hl, takeFrom_of hw.2.2 l' h1]
  have a2 : overlayPlace σ false w1 w' t { path := [], word := some "head" } = w3 := by
    rw [word_overlay hσ.slots hσ.element hhead, roomFrom_same s1 s' hl, takeFrom_of (still_unkeyed h1 hw.2.2) d' h3]
  show overlayPlace σ false (overlayPlace σ false (overlayPlace σ false w w' t { path := [], word := some "len" }) w' t
    { path := [], word := some "head" }) w' t { path := [.index "*"] } = w'
  rw [a1, a2, slots_overlay hσ.slots hσ.element, takeFrom_of (still_unkeyed h3 (still_unkeyed h1 hw.2.2)) s' h5]

/-! ## The rows -/

/-- The places below its argument that a row whose record writes the whole
argument changes. -/
def argumentChanges (op : String) : List ChangedPlace :=
  (changedPlaces op [("", { path := [] })]).filterMap fun w => w.2.changed []

theorem argumentChanges_grow : argumentChanges "grow" = [{ path := [.field "inner"], word := some "cap" }] := by
  decide +kernel

theorem argumentChanges_growPaged :
    argumentChanges "grow_paged" = [{ path := [.field "inner"], word := some "cap" }] := by
  decide +kernel

theorem argumentChanges_placeFront : argumentChanges "place_front" =
    [{ path := [], word := some "len" }, { path := [], word := some "head" }, { path := [.index "*"] }] := by
  decide +kernel

theorem argumentChanges_takeFront : argumentChanges "take_front" =
    [{ path := [], word := some "len" }, { path := [], word := some "head" }, { path := [.index "*"] }] := by
  decide +kernel

theorem layout_of {t : Ty} {s : WinShape} {L : WindowLayout} (h : Layouts.machine t = some L)
    (hs : shapeOf t = some s) : L = WindowLayout.machine s.isRing := by
  unfold Layouts.machine at h
  rw [hs] at h
  exact (Option.some.inj h).symm

theorem rebox_of_unbox {b w : Owned} (h : unbox b = some w) : b = rebox w := by
  unfold unbox at h
  split at h
  · cases h
    rfl
  · cases h

/-- The cell a growth leaves, for a window type that is no ring. -/
theorem growTo_changes {tb tw : σ.Ty} (hσ : MachineWindow σ tw) (hinner : σ.field tb "inner" = some (0, tw))
    {t : Ty} {b : Owned} {c : Nat} {res : WinResult} (h : growTo Layouts.machine t b c = some res)
    (hshape : ∀ inner, boxContent t = some inner → ∃ s, shapeOf inner = some s ∧ s.isRing = false)
    (hw : ∀ w, unbox b = some w → StoredWords w) :
    ∃ b', res.windows = [b'] ∧
      headerOverlay σ false b b' tb [{ path := [.field "inner"], word := some "cap" }] = b' := by
  obtain ⟨inner, w, L, v, w', hi, hb, hv, hle, hst, hres⟩ := growTo_some h
  obtain ⟨hL, hview⟩ := viewOf_some hv
  obtain ⟨s, hs, hr⟩ := hshape inner hi
  have eL := layout_of hL hs
  rw [hr] at eL
  subst eL
  refine ⟨rebox w', hres, ?_⟩
  rw [rebox_of_unbox hb]
  show overlayPlace σ false (rebox w) (rebox w') tb { path := [.field "inner"], word := some "cap" } = rebox w'
  rw [box_overlay hinner hσ.slots hσ.element hσ.cap, grown_overlay hσ hview (hw w hb) hle hst]

/-- `grow` changes the capacity of the window in its cell and nothing else:
the cell it leaves is the cell before it with the listed place taken from the
new one [STATE-3]. -/
theorem grow_changes {tb tw : σ.Ty} (hσ : MachineWindow σ tw) (hinner : σ.field tb "inner" = some (0, tw))
    {tys : List Ty} {vs : List Owned} {res : WinResult} (ha : (winGrow.admits tys).isSome = true)
    (h : winGrow.eval Layouts.machine tys vs = some res)
    (hw : ∀ b w, vs.head? = some b → unbox b = some w → StoredWords w) :
    ∃ b b', vs.head? = some b ∧ res.windows = [b'] ∧
      headerOverlay σ false b b' tb (argumentChanges "grow") = b' := by
  obtain ⟨t, u, b, c, k, rfl, rfl, _, hg⟩ := grow_eval h
  rw [argumentChanges_grow]
  obtain ⟨b', h1, h2⟩ := growTo_changes hσ hinner hg (fun inner hi => by
    simp only [winGrow, hi] at ha
    split at ha
    next hc =>
      rw [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨.slots, hc.1, rfl⟩
    next => simp at ha) (fun w => hw b w rfl)
  exact ⟨b, b', rfl, h1, h2⟩

/-- `grow_paged` changes what `grow` changes. -/
theorem growPaged_changes {tb tw : σ.Ty} (hσ : MachineWindow σ tw) (hinner : σ.field tb "inner" = some (0, tw))
    {tys : List Ty} {vs : List Owned} {res : WinResult} (ha : (winGrowPaged.admits tys).isSome = true)
    (h : winGrowPaged.eval Layouts.machine tys vs = some res)
    (hw : ∀ b w, vs.head? = some b → unbox b = some w → StoredWords w) :
    ∃ b b', vs.head? = some b ∧ res.windows = [b'] ∧
      headerOverlay σ false b b' tb (argumentChanges "grow_paged") = b' := by
  have h' : winGrow.eval Layouts.machine tys vs = some res := h
  obtain ⟨t, u, b, c, k, rfl, rfl, _, hg⟩ := grow_eval h'
  rw [argumentChanges_growPaged]
  obtain ⟨b', h1, h2⟩ := growTo_changes hσ hinner hg (fun inner hi => by
    simp only [winGrowPaged, hi] at ha
    split at ha
    next hc =>
      rw [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨.paged, hc.1, rfl⟩
    next => simp at ha) (fun w => hw b w rfl)
  exact ⟨b, b', rfl, h1, h2⟩

/-- `place_front` changes the length, the head and the elements of its ring,
and keeps the capacity. -/
theorem placeFront_changes {tw : σ.Ty} (hσ : MachineWindow σ tw)
    (hhead : ∀ w, σ.measurePath tw w "head" = some [Layout.head])
    {tys : List Ty} {vs : List Owned} {res : WinResult} (ha : (winPlaceFront.admits tys).isSome = true)
    (h : winPlaceFront.eval Layouts.machine tys vs = some res)
    (hw : ∀ w, vs.head? = some w → StoredWords w) :
    ∃ w w', vs.head? = some w ∧ res.windows = [w'] ∧
      headerOverlay σ false w w' tw (argumentChanges "place_front") = w' := by
  obtain ⟨t, e, s, rfl, hs, hr⟩ := placeFront_admits ha
  obtain ⟨w, x, L, v, w', rfl, hv, _, hst, hres⟩ := placeFront_eval h
  obtain ⟨hL, hview⟩ := viewOf_some hv
  have eL := layout_of hL hs
  rw [hr] at eL
  subst eL
  rw [argumentChanges_placeFront]
  exact ⟨w, w', rfl, hres, front_overlay hσ hhead hview (hw w rfl) (by rfl) hst⟩

/-- `take_front` changes what `place_front` changes. -/
theorem takeFront_changes {tw : σ.Ty} (hσ : MachineWindow σ tw)
    (hhead : ∀ w, σ.measurePath tw w "head" = some [Layout.head])
    {tys : List Ty} {vs : List Owned} {res : WinResult} (ha : (winTakeFront.admits tys).isSome = true)
    (h : winTakeFront.eval Layouts.machine tys vs = some res)
    (hw : ∀ w, vs.head? = some w → StoredWords w) :
    ∃ w w', vs.head? = some w ∧ res.windows = [w'] ∧
      headerOverlay σ false w w' tw (argumentChanges "take_front") = w' := by
  obtain ⟨t, s, rfl, hs, hr⟩ := takeFront_admits ha
  obtain ⟨w, L, v, x, w', rfl, hv, _, hst, hres⟩ := takeFront_eval h
  obtain ⟨hL, hview⟩ := viewOf_some hv
  have eL := layout_of hL hs
  rw [hr] at eL
  subst eL
  rw [argumentChanges_takeFront]
  exact ⟨w, w', rfl, hres, front_overlay hσ hhead hview (hw w rfl) (by rfl) hst⟩

end WindowChanges
end StateProof
end Kernel
