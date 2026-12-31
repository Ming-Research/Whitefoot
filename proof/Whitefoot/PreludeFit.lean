module

public import Whitefoot.OwnProofs.RowHeldFit
public import Whitefoot.OpProof.WindowFacts
public import Whitefoot.Prelude.Storage
public import Whitefoot.TypeProof.Segments

/-!
# The values the library builds are nodes of their types

Chapter 7's fit asks of an aggregate, beside its parts, that its flag and tag,
a storage's words and a run's boundaries are those of its type (`nodeFits`).
A program's own writes keep that by their source; this file shows it of the
values the library builds [PRE-1]: the constructions of OP-13, a new map, a key
set, and what each window row stores (`windowRow_nodes`).
-/

@[expose] public section


namespace Kernel
namespace PreludeFit

open L3 WinFacts

variable {inv : Inventory} {lengths : Owned → Option (List Nat)}

/-- Whether a value is an aggregate node of type `t` (`nodeFits`). -/
def nodeOf {T : Type} (tc : TypeCells T) (t : T) : Owned → Bool
  | .agg heap tag parts => nodeFits tc t heap tag parts
  | _ => false

/-! ## The nodes of the storage types -/

/-- A type whose row is no enum's has values. -/
private theorem has_value {d : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {r : TypeRow}
    (row : rowOf inv (.named d ts cs fs) = r) (h : (r.parts == .payloadFieldsOwned) = false) :
    rowNoValue inv (.named d ts cs fs) = false := by
  subst row
  simp only [rowNoValue, h, Bool.false_and]

/-- What the table says of a type whose slots hold elements. -/
private theorem storage_cells {d : DeclId} {e : Ty} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (h : (rowOf inv (.named d (e :: ts) cs fs)).parts = .elementsOwned) :
    let t := Ty.named d (e :: ts) cs fs
    (actualCells inv lengths).elem t = some e ∧ (actualCells inv lengths).keyed t = false ∧
      flagsFit (actualCells inv lengths) t false 0 = true := by
  have el : slotType inv (.named d (e :: ts) cs fs) = some e := by simp [slotType, elementType, h]
  have k : ((rowOf inv (.named d (e :: ts) cs fs)).parts == .entriesOwned) = false := by rw [h]; decide
  have n : rowNoValue inv (.named d (e :: ts) cs fs) = false := by
    have p : ((rowOf inv (.named d (e :: ts) cs fs)).parts == .payloadFieldsOwned) = false := by rw [h]; decide
    simp only [rowNoValue, p, Bool.false_and]
  exact ⟨el, k, by simp [flagsFit, actualCells, el, k, n]⟩

/-- The words of a storage with no part after its slots. -/
private theorem header_iff {T : Type} {tc : TypeCells T} {t : T} {b1 b2 b3 : Nat} {s1 s2 s3 sh : Bool}
    {len cap head : Int} {st : Nat} {xs : Parts} :
    headerFits tc t (.full (.int b1 s1 len) (.full (.int b2 s2 cap) (.full (.int b3 s3 head)
      (.full (.agg sh st xs) .nil)))) = true ↔
    (!sh && st == 0) = true ∧ (head = 0 ∨ (tc.subscript t).reads = true ∧ head < cap) ∧
      (tc.size t).all (fun n => cap == Int.ofNat n) = true := by
  have e : headerFits tc t (.full (.int b1 s1 len) (.full (.int b2 s2 cap) (.full (.int b3 s3 head)
      (.full (.agg sh st xs) .nil)))) =
    ((((!sh && st == 0) && (head == 0 || (tc.subscript t).reads && decide (head < cap))) &&
      (tc.size t).all (fun n => cap == Int.ofNat n)) && true) := rfl
  rw [e]
  simp only [Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

private theorem storage_node {d : DeclId} {e : Ty} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {parts : Parts}
    (h : (rowOf inv (.named d (e :: ts) cs fs)).parts = .elementsOwned)
    (words : headerFits (actualCells inv lengths) (.named d (e :: ts) cs fs) parts = true) :
    nodeOf (actualCells inv lengths) (.named d (e :: ts) cs fs) (.agg false 0 parts) = true := by
  simp only [nodeOf, nodeFits, (storage_cells h).2.2, words, Bool.or_true, Bool.and_self]

/-- A type without a const argument has no constant measure. -/
private theorem size_runtime (d : DeclId) (ts : List Ty) (fs : List FnTy) :
    constantSize inv (.named d ts [] fs) = none := by
  unfold constantSize
  split <;> rfl

/-- A const argument is the only constant measure a type can have. -/
private theorem size_const (d : DeclId) (ts : List Ty) (n : Nat) (fs : List FnTy) :
    (constantSize inv (.named d ts [.lit n] fs)).all (fun k => Int.ofNat n == Int.ofNat k) = true := by
  unfold constantSize
  split
  · simp
  · rfl

/-! ## Arrays, boxes, maps and key sets [OP-13, PRE-1] -/

private theorem array_parts (e : Ty) (cs : List CArg) :
    (rowOf inv (Ty.prelude "Array" [e] cs)).parts = .elementsOwned := by
  cases cs <;> first | rfl | simp [rowOf, namedRow, Ty.prelude, Rows.arrayRuntime, Rows.arrayConst]

/-- An array of `vs.length` elements, at its constant form and as a box's
content. -/
theorem fullArray_node (e : Ty) (vs : List Owned) :
    nodeOf (actualCells inv lengths) (Ty.prelude "Array" [e] [.lit vs.length]) (.fullArray vs) = true ∧
      nodeOf (actualCells inv lengths) (Ty.prelude "Array" [e]) (.fullArray vs) = true := by
  refine ⟨storage_node (array_parts e _) (header_iff.mpr ⟨rfl, .inl rfl, ?_⟩),
    storage_node (array_parts e _) (header_iff.mpr ⟨rfl, .inl rfl, ?_⟩)⟩
  · exact size_const (inv := inv) (.prelude "Array") [e] vs.length []
  · show (constantSize inv (Ty.prelude "Array" [e])).all _ = true
    rw [show constantSize inv (Ty.prelude "Array" [e]) = none from size_runtime _ _ _]
    rfl

theorem arrayFilled_node (e : Ty) (n : Nat) (v : Owned) :
    nodeOf (actualCells inv lengths) (Ty.prelude "Array" [e] [.lit n]) (Prelude.arrayFilled n v) = true ∧
      nodeOf (actualCells inv lengths) (Ty.prelude "Array" [e]) (Prelude.arrayFilled n v) = true := by
  have h := fullArray_node (inv := inv) (lengths := lengths) e (List.replicate n v)
  rw [List.length_replicate] at h
  exact h

private theorem box_row (x : Ty) (fs : List FnTy) : rowOf inv (.named (.prelude "Box") [x] [] fs) = Rows.box := by
  first | rfl | simp [rowOf, namedRow]

theorem rebox_node {t x : Ty} (h : boxContent t = some x) (c : Owned) :
    nodeOf (actualCells inv lengths) t (rebox c) = true := by
  unfold boxContent at h
  split at h
  · rename_i y fs
    have row := box_row (inv := inv) y fs
    have el : slotType inv (.named (.prelude "Box") [y] [] fs) = none := by
      simp [slotType, elementType, row, Rows.box]
    have n : rowNoValue inv (.named (.prelude "Box") [y] [] fs) = false := by
      simp [rowNoValue, row, Rows.box]
    simp [nodeOf, rebox, nodeFits, flagsFit, actualCells, el, n, isCell, row, Rows.box]
  · contradiction

/-- The map's allocation and tag are independent of its entries. The
capacity check in `fitsF` follows separately from the operand below. -/
theorem map_node (v : Ty) (parts : Parts) :
    nodeOf (actualCells inv lengths) (Ty.prelude "ConcurrentHashMap" [v]) (.agg true 0 parts) = true := by
  have row : rowOf inv (Ty.prelude "ConcurrentHashMap" [v]) = Rows.concurrentHashMap := by
    first | rfl | simp [rowOf, namedRow, Ty.prelude]
  have el : slotType inv (Ty.prelude "ConcurrentHashMap" [v]) = some (Ty.option v) := by
    unfold slotType
    rw [row]
    rfl
  have n : rowNoValue inv (Ty.prelude "ConcurrentHashMap" [v]) = false := has_value row (by decide)
  simp [nodeOf, nodeFits, flagsFit, actualCells, el, row, n, Rows.concurrentHashMap]

/-- `map_new` stores the u64 supplied by its operand unchanged. Its node and
the capacity test in the keyed branch of `fitsF` both hold [MAP-1]. -/
theorem emptyMap_node (v : Ty) (capacity : Nat)
    (operand : fitsTy (actualCells inv lengths) Ty.u64 (u64V capacity) = true) :
    nodeOf (actualCells inv lengths) (Ty.prelude "ConcurrentHashMap" [v]) (.emptyMap capacity) = true ∧
    (decide (0 ≤ (capacity : Int)) &&
      (actualCells inv lengths).scalar (actualCells inv lengths).word (.int 64 false capacity)) = true := by
  refine ⟨map_node v _, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Int.natCast_nonneg capacity), ?_⟩⟩
  change ((actualCells inv lengths).primitive Ty.u64 &&
    (actualCells inv lengths).scalar Ty.u64 (u64V capacity)) = true at operand
  exact (Bool.and_eq_true_iff.mp operand).2

theorem keySet_node (ks : Prelude.KeySet) :
    nodeOf (actualCells inv lengths) (Ty.prelude "KeySet") ks.owned = true := by
  have row : rowOf inv (Ty.prelude "KeySet") = Rows.keySet := by
    first | rfl | simp [rowOf, namedRow, Ty.prelude]
  have n : rowNoValue inv (Ty.prelude "KeySet") = false := has_value row (by decide)
  have el : slotType inv (Ty.prelude "KeySet") = none := by simp [slotType, elementType, Ty.prelude]
  simp [nodeOf, Prelude.KeySet.owned, nodeFits, flagsFit, actualCells, n, el, row, Rows.keySet]

/-! ## Runs of segments [OP-13] -/

private theorem word_scalar {n : Nat} (h : n < 2 ^ 64) :
    (actualCells inv lengths).scalar (actualCells inv lengths).word (.int 64 false n) = true := by
  have r : inRange 64 false (n : Int) = true := by
    simp only [inRange, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    omega
  have i : (Owned.int 64 false n).isInt 64 false = true := Owned.isInt_iff.mpr ⟨(n : Int), rfl, r⟩
  simp only [actualCells, Ty.u64, scalarOf]
  exact i

private theorem bounds_up {total : Nat} (small : total < 2 ^ 64) :
    ∀ (ns : List Nat) (k : Nat) (low : Int), low ≤ k → k + ns.sum = total →
      boundsUp (actualCells inv lengths) total low ns.length
        (Parts.ofList (((boundariesOf ns).map (k + ·)).map fun (b : Nat) => some (Owned.int 64 false b))) = true
  | [], k, low, hl, hk => by
    have e : k = total := by simpa using hk
    subst e
    have s := word_scalar (inv := inv) (lengths := lengths) small
    simp only [boundariesOf, List.map_cons, List.map_nil, Nat.add_zero, Parts.ofList, List.length_nil, boundsUp, s,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true, and_true]
    exact hl
  | n :: ns, k, low, hl, hk => by
    rw [List.sum_cons] at hk
    have s := word_scalar (inv := inv) (lengths := lengths) (show k < 2 ^ 64 by omega)
    have next := bounds_up small ns (k + n) k (by omega) (by omega)
    have e : ((boundariesOf ns).map (n + ·)).map (k + ·) = (boundariesOf ns).map (k + n + ·) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a _
      simp only [Function.comp]
      omega
    simp only [boundariesOf, List.map_cons, Nat.add_zero, e, Parts.ofList, List.length_cons, boundsUp, s, next,
      Bool.true_and, Bool.and_true, decide_eq_true_eq]
    exact hl

/-- The words of a run of segments at a type with no constant measure. -/
private theorem run_header {T : Type} {tc : TypeCells T} {t : T} {len cap : Int} {xs bs : Parts}
    (size : tc.size t = none) (bounds : boundsFit tc len cap bs = true) :
    headerFits tc t (.full (.int 64 false len) (.full (.int 64 false cap) (.full (.int 64 false 0)
      (.full (.agg false 0 xs) (.full (.agg false 0 bs) .nil))))) = true := by
  have e : headerFits tc t (.full (.int 64 false len) (.full (.int 64 false cap) (.full (.int 64 false 0)
      (.full (.agg false 0 xs) (.full (.agg false 0 bs) .nil))))) =
    (((!false && (0 : Nat) == 0) && ((0 : Int) == 0 || (tc.subscript t).reads && decide ((0 : Int) < cap)) &&
      (tc.size t).all (fun n => cap == Int.ofNat n)) && ((!false && (0 : Nat) == 0) && boundsFit tc len cap bs)) := rfl
  rw [e, size, bounds]
  simp

/-- Segments of the given lengths, empty ones and none at all included, whose
number and total are values of the word's type. -/
theorem segmentsMake_node (e : Ty) (ns : List Nat) (fill : Owned) (small : ns.sum < 2 ^ 64) :
    nodeOf (actualCells inv lengths) (Ty.prelude "Segments" [e]) (segmentsMake ns fill) = true := by
  have parts : (rowOf inv (Ty.prelude "Segments" [e])).parts = .elementsOwned := by rw [row_segments]; rfl
  refine storage_node parts ?_
  obtain ⟨tl, first⟩ := boundaries_cons ns
  have up := bounds_up (inv := inv) (lengths := lengths) small ns 0 0 (by omega) (by omega)
  have e0 : (boundariesOf ns).map (0 + ·) = boundariesOf ns := by simp
  rw [e0] at up
  have fit : boundsFit (actualCells inv lengths) ns.length ns.sum
      (Parts.ofList ((boundariesOf ns).map fun (b : Nat) => some (Owned.int 64 false b))) = true := by
    rw [first] at up ⊢
    simp only [List.map_cons, Parts.ofList, boundsFit, Int.toNat_natCast, Bool.and_eq_true]
    exact ⟨rfl, up⟩
  exact run_header (size_runtime (inv := inv) (.prelude "Segments") [e] []) fit

/-! ## Windows [WIN-1, OP-10] -/

/-- What the table says of a window type. -/
private theorem shape_cells {t : Ty} {s : WinShape} (h : shapeOf t = some s) :
    (∃ d e cs fs, t = .named d [e] cs fs) ∧ (rowOf inv t).parts = .elementsOwned ∧
      (rowOf inv t).measures.contains .headBounded = s.isRing ∧
      (rowOf inv t).subscript.contains .segmentOffset = false := by
  unfold shapeOf at h
  split at h <;> cases h
  all_goals
    refine ⟨⟨_, _, _, _, rfl⟩, ?_⟩
    first
    | exact ⟨rfl, rfl, rfl⟩
    | (simp only [rowOf, namedRow]; decide)

/-- A window's shape is a constant one where its type has a constant
capacity. -/
private theorem shape_size {t : Ty} {s : WinShape} (h : shapeOf t = some s) (runtime : s = .slots ∨ s = .ring ∨ s = .paged) :
    constantSize inv t = none := by
  unfold shapeOf at h
  split at h <;> cases h
  all_goals first | exact size_runtime _ _ _ | (rcases runtime with r | r | r <;> cases r)

private theorem machine_shape {t : Ty} {L : WindowLayout} (h : Layouts.machine t = some L) :
    ∃ s, shapeOf t = some s ∧ L = WindowLayout.machine s.isRing := by
  unfold Layouts.machine at h
  obtain ⟨s, hs, e⟩ := map_some h
  exact ⟨s, hs, e.symm⟩

private theorem view_cap {ring : Bool} {w : Owned} {v : View} (h : (WindowLayout.machine ring).view w = some v) :
    natAt? w [Layout.cap] = some v.cap := by
  rw [view_split] at h
  obtain ⟨n, _, h⟩ := bind_some h
  obtain ⟨c, hc, h⟩ := bind_some h
  obtain ⟨hd, _, h⟩ := bind_some h
  obtain ⟨ss, _, h⟩ := bind_some h
  have e : v.cap = c := by
    unfold viewCore at h
    split at h
    · split at h
      · cases h
        rfl
      · contradiction
    · contradiction
  rw [e]
  exact hc

private theorem store_form (ring heap : Bool) (tag : Nat) (a b c : Owned) (sh : Bool) (st : Nat) (xs rest : Parts)
    (v : View) :
    (WindowLayout.machine ring).store (.agg heap tag (.full a (.full b (.full c (.full (.agg sh st xs) rest))))) v =
      some (.agg heap tag (.full (u64V v.len) (.full (u64V v.cap) (.full (if ring then u64V v.head else c)
        (.full (.agg sh st (Parts.ofList v.slots)) rest))))) := by
  cases ring <;> rfl

/-- The node and the words of a window that fits its type, which has no part
after its slots. -/
private theorem window_words {t : Ty} {s : WinShape} (hs : shapeOf t = some s) {w : Owned} {m : Nat}
    (fit : fitsF (actualCells inv lengths) m t w [] = true) (agg : ∃ heap tag parts, w = .agg heap tag parts) :
    ∃ heap tag b1 s1 len b2 s2 cap b3 s3 head sh st xs,
      w = .agg heap tag (.full (.int b1 s1 len) (.full (.int b2 s2 cap) (.full (.int b3 s3 head)
        (.full (.agg sh st xs) .nil)))) ∧
      nodeOf (actualCells inv lengths) t w = true := by
  obtain ⟨heap, tag, parts, rfl⟩ := agg
  obtain ⟨⟨d, e, cs, fs, rfl⟩, own, -, seg⟩ := shape_cells (inv := inv) hs
  obtain ⟨el, keyed, -⟩ := storage_cells (lengths := lengths) own
  have seg' : (actualCells inv lengths).segmented (.named d [e] cs fs) = false := seg
  cases m with
  | zero => simp [fitsF] at fit
  | succ m =>
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte, el, keyed,
      Bool.and_eq_true] at fit
    obtain ⟨⟨-, -, node⟩, shaped, -⟩ := fit
    obtain ⟨hp, tg, b1, s1, len, b2, s2, cap, b3, s3, head, sh, st, xs, rest, hv⟩ := window_form shaped
    cases hv
    rw [window_iff] at shaped
    have after := shaped.1.2.2
    unfold afterSlots at after
    split at after
    · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, node⟩
    · simp [seg'] at after
    · contradiction

/-- A window row that stores a window of the same capacity, or of any where its
type fixes none, over a window of its type leaves one of its type. -/
theorem stored_node {t : Ty} {L : WindowLayout} {w w' : Owned} {v₀ v : View} {m : Nat}
    (fit : fitsF (actualCells inv lengths) m t w [] = true) (view : viewOf Layouts.machine t w = some (L, v₀))
    (stored : L.store w v = some w') (cap : v.cap = v₀.cap ∨ constantSize inv t = none)
    (head : v.head = 0 ∨ v.head < v.cap) : nodeOf (actualCells inv lengths) t w' = true := by
  obtain ⟨hL, hv⟩ := viewOf_some view
  obtain ⟨s, hs, rfl⟩ := machine_shape hL
  have capacity := view_cap hv
  have agg : ∃ heap tag parts, w = .agg heap tag parts := by
    cases w with
    | agg heap tag parts => exact ⟨_, _, _, rfl⟩
    | keyed entries => cases m <;> simp [fitsF] at fit
    | _ => simp [natAt?, Owned.at?] at capacity
  obtain ⟨heap, tag, b1, s1, len, b2, s2, c, b3, s3, h, sh, st, xs, rfl, node⟩ := window_words hs fit agg
  have was : (c = v₀.cap) := by
    simp only [natAt?, Owned.at?, Parts.get?, Layout.cap] at capacity
    split at capacity
    · have := Option.some.inj capacity
      omega
    · contradiction
  rw [store_form] at stored
  cases stored
  obtain ⟨⟨d, e, cs, fs, rfl⟩, own, ring, -⟩ := shape_cells (inv := inv) hs
  obtain ⟨el, keyed, -⟩ := storage_cells (lengths := lengths) own
  have reads : ((actualCells inv lengths).subscript (.named d [e] cs fs)).reads = s.isRing := ring
  simp only [nodeOf, nodeFits, el, keyed, Option.isNone_some, Bool.false_or, Bool.and_eq_true] at node ⊢
  refine ⟨node.1, ?_⟩
  obtain ⟨slots, first, size⟩ := header_iff.mp node.2
  have size' : ((actualCells inv lengths).size (.named d [e] cs fs)).all
      (fun n => ((v.cap : Nat) : Int) == Int.ofNat n) = true := by
    rcases cap with same | none
    · rw [same, ← was]
      exact size
    · show (constantSize inv _).all _ = true
      rw [none]
      rfl
  cases hr : s.isRing with
  | true =>
    refine header_iff.mpr ⟨slots, ?_, size'⟩
    rcases head with zero | below
    · exact .inl (by omega)
    · exact .inr ⟨reads.trans hr, by omega⟩
  | false =>
    refine header_iff.mpr ⟨slots, .inl ?_, size'⟩
    rcases first with zero | ⟨r, -⟩
    · exact zero
    · rw [reads, hr] at r
      contradiction

/-- An empty window of capacity `n` at a type whose capacity is `n` or no
constant [OP-13]. -/
theorem newWindow_node {t : Ty} {n : Nat} {res : WinResult}
    (h : construct Layouts.machine t (.fullArray []) n [] = some res)
    (size : (constantSize inv t).all (fun k => Int.ofNat n == Int.ofNat k) = true) :
    nodeOf (actualCells inv lengths) t res.result = true := by
  unfold construct at h
  try simp only [Option.bind_eq_bind] at h
  obtain ⟨L, hL, h⟩ := bind_some h
  obtain ⟨s, hs, rfl⟩ := machine_shape hL
  split at h
  · obtain ⟨w, stored, h⟩ := bind_some h
    try simp only [Option.pure_def] at h
    have e := Option.some.inj h
    subst e
    obtain ⟨⟨d, e, cs, fs, rfl⟩, own, -, -⟩ := shape_cells (inv := inv) hs
    simp only [Owned.fullArray, Owned.arrayParts] at stored
    rw [store_form] at stored
    cases stored
    refine storage_node own ?_
    cases s.isRing <;> exact header_iff.mpr ⟨rfl, .inl rfl, size⟩
  · contradiction

/-! ## What each construction gives its result type -/

/-- A failed guard gives no value. -/
private theorem failed {α : Type} : (failure : Option α) = none := rfl

/-- A conversion hands back the value it was given. -/
private theorem conversion_same {tc : TypeCells Ty} {name : String} {ts : List Ty} {n : Nat} {t : Ty} {a v : Owned}
    (is : name = "slots_from_array" ∨ name = "slots_into_array")
    (h : Prelude.constructionResult tc name ts [.lit n] t [a] = some v) : v = a := by
  by_cases small : n < 2 ^ 64
  · cases hv : (WindowLayout.machine false).view a with
    | none =>
      rcases is with rfl | rfl <;>
        simp [Prelude.constructionResult, Prelude.construction, guard, small, hv, Prelude.constructed] at h
    | some w =>
      cases hx : intoArray w with
      | none =>
        rcases is with rfl | rfl <;>
          simp [Prelude.constructionResult, Prelude.construction, guard, small, hv, hx, Prelude.constructed] at h
      | some xs =>
        by_cases len : xs.length = n
        · rcases is with rfl | rfl <;>
            simp [Prelude.constructionResult, Prelude.construction, guard, small, hv, hx, len, Prelude.constructed] at h <;>
            exact h.symm
        · rcases is with rfl | rfl <;>
            simp [Prelude.constructionResult, Prelude.construction, guard, small, hv, hx, len, failed,
              Prelude.constructed] at h
  · rcases is with rfl | rfl <;> simp [Prelude.constructionResult, Prelude.construction, guard, small, failed] at h

/-- `Slots<T, N>` and `Array<T, N>` have the same nodes. -/
private theorem slots_array_node (e : Ty) (n : Nat) (w : Owned) :
    nodeOf (actualCells inv lengths) (Ty.prelude "Slots" [e] [.lit n]) w =
      nodeOf (actualCells inv lengths) (Ty.prelude "Array" [e] [.lit n]) w := by
  have a : rowOf inv (Ty.prelude "Array" [e] [.lit n]) = Rows.arrayConst := by
    first | rfl | simp [rowOf, namedRow, Ty.prelude]
  have s : rowOf inv (Ty.prelude "Slots" [e] [.lit n]) = Rows.slotsConst := by
    first | rfl | simp [rowOf, namedRow, Ty.prelude]
  cases w with
  | agg heap tag parts =>
    have r : ((actualCells inv lengths).subscript (Ty.prelude "Slots" [e] [.lit n])).reads =
        ((actualCells inv lengths).subscript (Ty.prelude "Array" [e] [.lit n])).reads := by
      simp only [actualCells, slotCell, a, s]
      rfl
    have z : (actualCells inv lengths).size (Ty.prelude "Slots" [e] [.lit n]) =
        (actualCells inv lengths).size (Ty.prelude "Array" [e] [.lit n]) := by
      simp only [actualCells, constantSize, a, s]
      rfl
    have h : headerFits (actualCells inv lengths) (Ty.prelude "Slots" [e] [.lit n]) parts =
        headerFits (actualCells inv lengths) (Ty.prelude "Array" [e] [.lit n]) parts := by
      unfold headerFits
      rw [r, z]
    have pa : (rowOf inv (Ty.prelude "Array" [e] [.lit n])).parts = .elementsOwned := array_parts e _
    have ps : (rowOf inv (Ty.prelude "Slots" [e] [.lit n])).parts = .elementsOwned := by rw [s]; rfl
    have ca := storage_cells (inv := inv) (lengths := lengths) pa
    have cs := storage_cells (inv := inv) (lengths := lengths) ps
    have f : flagsFit (actualCells inv lengths) (Ty.prelude "Slots" [e] [.lit n]) heap tag =
        flagsFit (actualCells inv lengths) (Ty.prelude "Array" [e] [.lit n]) heap tag := by
      have na : (actualCells inv lengths).noValue (Ty.prelude "Array" [e] [.lit n]) = false :=
        (has_value a (by decide) : rowNoValue inv (Ty.prelude "Array" [e] [.lit n]) = false)
      have ns : (actualCells inv lengths).noValue (Ty.prelude "Slots" [e] [.lit n]) = false :=
        (has_value s (by decide) : rowNoValue inv (Ty.prelude "Slots" [e] [.lit n]) = false)
      have va : (actualCells inv lengths).variants (Ty.prelude "Array" [e] [.lit n]) = [] := by
        simp only [actualCells, payloadTypes, a, Rows.arrayConst]
      have vs : (actualCells inv lengths).variants (Ty.prelude "Slots" [e] [.lit n]) = [] := by
        simp only [actualCells, payloadTypes, s, Rows.slotsConst, Rows.arrayConst]
      have ea : (actualCells inv lengths).elem (Ty.prelude "Array" [e] [.lit n]) = some e := ca.1
      have es : (actualCells inv lengths).elem (Ty.prelude "Slots" [e] [.lit n]) = some e := cs.1
      have ka : (actualCells inv lengths).keyed (Ty.prelude "Array" [e] [.lit n]) = false := ca.2.1
      have ks : (actualCells inv lengths).keyed (Ty.prelude "Slots" [e] [.lit n]) = false := cs.2.1
      simp only [flagsFit, na, ns, va, vs, ea, es, ka, ks, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    have ea : (actualCells inv lengths).elem (Ty.prelude "Array" [e] [.lit n]) = some e := ca.1
    have es : (actualCells inv lengths).elem (Ty.prelude "Slots" [e] [.lit n]) = some e := cs.1
    have ka : (actualCells inv lengths).keyed (Ty.prelude "Array" [e] [.lit n]) = false := ca.2.1
    have ks : (actualCells inv lengths).keyed (Ty.prelude "Slots" [e] [.lit n]) = false := cs.2.1
    simp only [nodeOf, nodeFits, h, f, ea, es, ka, ks]
  | _ => rfl

/-- A value and, where its type is a box, its content are nodes of their
types. -/
def Stored (inv : Inventory) (lengths : Owned → Option (List Nat)) (t : Ty) (w : Owned) : Prop :=
  nodeOf (actualCells inv lengths) t w = true ∧
    ∀ c x, boxContent t = some c → unbox w = some x → nodeOf (actualCells inv lengths) c x = true

/-! Each construction gives a value whose nodes are its result type's, the type
its header declares [PRE-1, OP-13]. The segments' lengths are a range, so their
construction gives its value by `segmentsMake`; a page's length is a word. -/

section Constructions

variable {tc : TypeCells Ty} {ts : List Ty} {e : Ty} {n : Nat} {v : Owned}

theorem boxNew_node {c : Owned}
    (h : Prelude.constructionResult tc "box_new" ts [] (Ty.prelude "Box" [e]) [c] = some v) :
    nodeOf (actualCells inv lengths) (Ty.prelude "Box" [e]) v = true := by
  simp [Prelude.constructionResult, Prelude.construction, Prelude.constructed] at h
  subst h
  exact rebox_node (x := e) rfl _

theorem arrayFilled_result {c : Owned}
    (h : Prelude.constructionResult tc "array_filled" ts [.lit n] (Ty.prelude "Array" [e] [.lit n]) [c] = some v) :
    nodeOf (actualCells inv lengths) (Ty.prelude "Array" [e] [.lit n]) v = true := by
  by_cases small : n < 2 ^ 64
  · simp [Prelude.constructionResult, Prelude.construction, guard, small, Prelude.constructed] at h
    subst h
    exact (arrayFilled_node e n _).1
  · simp [Prelude.constructionResult, Prelude.construction, guard, small, failed] at h

theorem slotsFromArray_node {a : Owned}
    (h : Prelude.constructionResult tc "slots_from_array" ts [.lit n] (Ty.prelude "Slots" [e] [.lit n]) [a] = some v)
    (node : nodeOf (actualCells inv lengths) (Ty.prelude "Array" [e] [.lit n]) a = true) :
    nodeOf (actualCells inv lengths) (Ty.prelude "Slots" [e] [.lit n]) v = true := by
  rw [conversion_same (.inl rfl) h, slots_array_node]
  exact node

theorem slotsIntoArray_node {a : Owned}
    (h : Prelude.constructionResult tc "slots_into_array" ts [.lit n] (Ty.prelude "Array" [e] [.lit n]) [a] = some v)
    (node : nodeOf (actualCells inv lengths) (Ty.prelude "Slots" [e] [.lit n]) a = true) :
    nodeOf (actualCells inv lengths) (Ty.prelude "Array" [e] [.lit n]) v = true := by
  rw [conversion_same (.inr rfl) h, ← slots_array_node]
  exact node

/-- `slots_new` and `ring_new`. -/
theorem windowNew_node {name shape : String} (is : name = "slots_new" ∨ name = "ring_new")
    (h : Prelude.constructionResult tc name ts [.lit n] (Ty.prelude shape [e] [.lit n]) [] = some v) :
    nodeOf (actualCells inv lengths) (Ty.prelude shape [e] [.lit n]) v = true := by
  by_cases small : n < 2 ^ 64
  · cases hw : Prelude.emptyWindow (Ty.prelude shape [e] [.lit n]) n with
    | none =>
      rcases is with rfl | rfl <;>
        simp [Prelude.constructionResult, Prelude.construction, guard, small, hw, Prelude.constructed] at h
    | some w =>
      have same : w = v := by
        rcases is with rfl | rfl <;>
          simpa [Prelude.constructionResult, Prelude.construction, guard, small, hw, Prelude.constructed] using h
      subst same
      obtain ⟨res, made, rfl⟩ := map_some hw
      exact newWindow_node made (size_const _ _ _ _)
  · rcases is with rfl | rfl <;>
      simp [Prelude.constructionResult, Prelude.construction, guard, small, failed] at h

theorem boxArrayFilled_stored {count c : Owned}
    (h : Prelude.constructionResult tc "box_array_filled" ts [] (Ty.prelude "Box" [Ty.prelude "Array" [e]])
      [count, c] = some v) :
    Stored inv lengths (Ty.prelude "Box" [Ty.prelude "Array" [e]]) v := by
  cases hk : u64Of? count with
  | none => simp [Prelude.constructionResult, Prelude.construction, hk, Prelude.constructed] at h
  | some k =>
    have same : rebox (Prelude.arrayFilled k c) = v := by
      simpa [Prelude.constructionResult, Prelude.construction, hk, Prelude.constructed, Prelude.arrayFilled] using h
    subst same
    refine ⟨rebox_node (x := Ty.prelude "Array" [e]) rfl _, fun t x ht hx => ?_⟩
    cases ht
    cases hx
    exact (arrayFilled_node e k c).2

/-- `box_slots_new`, `box_ring_new` and `box_paged_new`. -/
theorem boxWindowNew_stored {name shape : String} {count : Owned}
    (is : name = "box_slots_new" ∨ name = "box_ring_new" ∨ name = "box_paged_new")
    (h : Prelude.constructionResult tc name ts [] (Ty.prelude "Box" [Ty.prelude shape [e]]) [count] = some v) :
    Stored inv lengths (Ty.prelude "Box" [Ty.prelude shape [e]]) v := by
  have inner : boxContent (Ty.prelude "Box" [Ty.prelude shape [e]]) = some (Ty.prelude shape [e]) := rfl
  cases hk : u64Of? count with
  | none =>
    rcases is with rfl | rfl | rfl <;>
      simp [Prelude.constructionResult, Prelude.construction, inner, hk, Prelude.constructed] at h
  | some k =>
    cases hw : Prelude.emptyWindow (Ty.prelude shape [e]) k with
    | none =>
      rcases is with rfl | rfl | rfl <;>
        simp [Prelude.constructionResult, Prelude.construction, inner, hk, hw, Prelude.constructed] at h
    | some w =>
      have same : rebox w = v := by
        rcases is with rfl | rfl | rfl <;>
          simpa [Prelude.constructionResult, Prelude.construction, inner, hk, hw, Prelude.constructed] using h
      subst same
      obtain ⟨res, made, rfl⟩ := map_some hw
      refine ⟨rebox_node inner _, fun t x ht hx => ?_⟩
      cases ht
      cases hx
      refine newWindow_node made ?_
      rw [show constantSize inv (Ty.prelude shape [e]) = none from size_runtime _ _ _]
      rfl

end Constructions

/-! ## What each window row stores -/

/-- The types of the windows a row leaves, in the order of its result. -/
def windowTypes : WinOp → List Ty → List Ty
  | .append, tys => tys
  | .splitOff, [src, _, dst] => [src, dst]
  | _, t :: _ => [t]
  | _, [] => []

private theorem window_stored {t : Ty} {w : Owned} {v : WindowLayout × View} {x : Owned}
    (h : viewOf Layouts.machine t x = some v) (node : nodeOf (actualCells inv lengths) t w = true) :
    Stored inv lengths t w := by
  refine ⟨node, fun c y hc _ => ?_⟩
  obtain ⟨s, hs, -⟩ := machine_shape (viewOf_some (L := v.1) (v := v.2) h).1
  unfold boxContent at hc
  split at hc
  · unfold shapeOf at hs
    split at hs <;> simp_all
  · contradiction

/-- The content of a box that fits its type fits the content's. -/
private theorem content_fits {t inner : Ty} {b w : Owned} (h : boxContent t = some inner) (hw : unbox b = some w)
    (fit : fitsTy (actualCells inv lengths) t b = true) :
    ∃ m, fitsF (actualCells inv lengths) m inner w [] = true := by
  unfold unbox at hw
  split at hw
  · cases hw
    unfold boxContent at h
    split at h
    · cases h
      rename_i fs
      have row := box_row (inv := inv) inner fs
      have el : (actualCells inv lengths).elem (.named (.prelude "Box") [inner] [] fs) = none := by
        simp [actualCells, slotType, elementType, row, Rows.box]
      have va : (actualCells inv lengths).variants (.named (.prelude "Box") [inner] [] fs) = [] := by
        simp only [actualCells, payloadTypes, row, Rows.box]
      have ks : (actualCells inv lengths).keySet (.named (.prelude "Box") [inner] [] fs) = false := by
        simp only [actualCells, row]
        rfl
      have fd : (actualCells inv lengths).fields (.named (.prelude "Box") [inner] [] fs) = [inner] := by
        simp only [actualCells, fieldTypes, row, Rows.box]
        rfl
      simp only [fitsTy, fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte, el,
        va, ks, fd, Bool.false_and, Bool.and_eq_true] at fit
      rcases partsFitF_at 0 _ _ 0 inner fit.2 rfl with e | ⟨x, hx, hf⟩
      · exact absurd e (by simp [pathsUnder])
      · cases hx
        exact ⟨_, hf⟩
    · contradiction
  · contradiction

private theorem grown_stored {t : Ty} {b : Owned} {k : Nat} {res : WinResult} {s : WinShape}
    (runtime : s = .slots ∨ s = .ring ∨ s = .paged) (shape : ∀ inner, boxContent t = some inner → shapeOf inner = some s)
    (fit : fitsTy (actualCells inv lengths) t b = true) (h : growTo Layouts.machine t b k = some res) :
    ∃ w, res.windows = [w] ∧ Stored inv lengths t w := by
  obtain ⟨inner, w, L, v, w', hi, hw, hv, _, stored, windows⟩ := growTo_some h
  obtain ⟨m, fits⟩ := content_fits hi hw fit
  have node := stored_node fits hv stored (.inr (shape_size (shape inner hi) runtime)) (.inl rfl)
  refine ⟨_, windows, rebox_node hi _, fun c x hc hx => ?_⟩
  rw [hi] at hc
  cases hc
  cases hx
  exact node

/-- Each window a data row leaves is a node of its operand's type, for operands
the row admits that fit their types [OP-10]. -/
theorem windowRow_nodes {row : WindowRow} (is : row ∈ windowRows) {tys : List Ty} {vs : List Owned} {res : WinResult}
    (admitted : (row.admits tys).isSome = true)
    (fits : ∀ (k : Nat) (t : Ty) (v : Owned), tys[k]? = some t → vs[k]? = some v → fitsTy (actualCells inv lengths) t v = true)
    (h : row.eval Layouts.machine tys vs = some res) :
    ∀ (k : Nat) (t : Ty) (w : Owned), (windowTypes row.op tys)[k]? = some t → res.windows[k]? = some w → Stored inv lengths t w := by
  have one : ∀ {t : Ty} {w : Owned} {k : Nat} {t' : Ty} {w' : Owned}, Stored inv lengths t w →
      [t][k]? = some t' → [w][k]? = some w' → Stored inv lengths t' w' := by
    intro t w k t' w' st ht hw
    cases k with
    | zero => cases ht; cases hw; exact st
    | succ k => simp at ht
  have two : ∀ {t u : Ty} {w x : Owned} {k : Nat} {t' : Ty} {w' : Owned}, Stored inv lengths t w →
      Stored inv lengths u x → [t, u][k]? = some t' → [w, x][k]? = some w' → Stored inv lengths t' w' := by
    intro t u w x k t' w' st su ht hw
    rcases k with _ | _ | k
    · cases ht; cases hw; exact st
    · cases ht; cases hw; exact su
    · simp at ht
  simp only [windowRows, List.mem_cons, List.not_mem_nil, or_false] at is
  intro k t' w₁ ht hw
  rcases is with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨t, e, s, rfl, _⟩ := placeBack_admits admitted
    obtain ⟨w, x, L, v, w', rfl, hv, _, stored, windows⟩ := placeBack_eval h
    rw [windows] at hw
    exact one (window_stored hv (stored_node (fits 0 _ _ rfl rfl) hv stored (.inl rfl)
      (view_wf (viewOf_some hv).2).2.1)) ht hw
  · obtain ⟨t, s, rfl, _⟩ := takeBack_admits admitted
    obtain ⟨w, L, v, x, w', rfl, hv, _, stored, windows⟩ := takeBack_eval h
    rw [windows] at hw
    exact one (window_stored hv (stored_node (fits 0 _ _ rfl rfl) hv stored (.inl rfl)
      (view_wf (viewOf_some hv).2).2.1)) ht hw
  · obtain ⟨t, u, e, s, rfl, _⟩ := insertAt_admits admitted
    obtain ⟨w, i, x, L, v, j, w', rfl, hv, _, _, _, stored, windows⟩ := insertAt_eval h
    rw [windows] at hw
    exact one (window_stored hv (stored_node (fits 0 _ _ rfl rfl) hv stored (.inl rfl)
      (view_wf (viewOf_some hv).2).2.1)) ht hw
  · obtain ⟨t, u, s, rfl, _⟩ := removeAt_admits admitted
    obtain ⟨w, i, L, v, j, x, w', rfl, hv, _, _, stored, windows⟩ := removeAt_eval h
    rw [windows] at hw
    exact one (window_stored hv (stored_node (fits 0 _ _ rfl rfl) hv stored (.inl rfl)
      (view_wf (viewOf_some hv).2).2.1)) ht hw
  · obtain ⟨td, ts, sd, ss, rfl, _, _⟩ := append_admits admitted
    obtain ⟨d, s, Ld, vd, Ls, vs', d', s', rfl, hvd, hvs, _, hd, hs, windows⟩ := append_eval h
    rw [windows] at hw
    exact two
      (window_stored hvd (stored_node (fits 0 _ _ rfl rfl) hvd hd (.inl rfl) (view_wf (viewOf_some hvd).2).2.1))
      (window_stored hvs (stored_node (fits 1 _ _ rfl rfl) hvs hs (.inl rfl) (view_wf (viewOf_some hvs).2).2.1))
      ht hw
  · obtain ⟨ts, td, ss, sd, rfl, _, _⟩ := splitOff_admits admitted
    obtain ⟨s, i, d, Ls, vs', j, Ld, vd, s', d', rfl, hvs, _, hvd, _, _, hs, hd, windows⟩ := splitOff_eval h
    rw [windows] at hw
    exact two
      (window_stored hvs (stored_node (fits 0 _ _ rfl rfl) hvs hs (.inl rfl) (view_wf (viewOf_some hvs).2).2.1))
      (window_stored hvd (stored_node (fits 2 _ _ rfl rfl) hvd hd (.inl rfl) (view_wf (viewOf_some hvd).2).2.1))
      ht hw
  · obtain ⟨t, u, b, c, j, rfl, rfl, _, grown⟩ := grow_eval h
    have shape : ∀ inner, boxContent t = some inner → shapeOf inner = some .slots := by
      intro inner hi
      simp only [winGrow, hi] at admitted
      split at admitted
      · rename_i both
        exact eq_of_beq (Bool.and_eq_true_iff.mp both).1
      · simp at admitted
    obtain ⟨w, windows, st⟩ := grown_stored (.inl rfl) shape (fits 0 _ _ rfl rfl) grown
    rw [windows] at hw
    exact one st ht hw
  · have h' : winGrow.eval Layouts.machine tys vs = some res := h
    obtain ⟨t, u, b, c, j, rfl, rfl, _, grown⟩ := grow_eval h'
    have shape : ∀ inner, boxContent t = some inner → shapeOf inner = some .paged := by
      intro inner hi
      simp only [winGrowPaged, hi] at admitted
      split at admitted
      · rename_i both
        exact eq_of_beq (Bool.and_eq_true_iff.mp both).1
      · simp at admitted
    obtain ⟨w, windows, st⟩ := grown_stored (.inr (.inr rfl)) shape (fits 0 _ _ rfl rfl) grown
    rw [windows] at hw
    exact one st ht hw
  · obtain ⟨t, e, s, rfl, _, _⟩ := placeFront_admits admitted
    obtain ⟨w, x, L, v, w', rfl, hv, room, stored, windows⟩ := placeFront_eval h
    rw [windows] at hw
    exact one (window_stored hv (stored_node (fits 0 _ _ rfl rfl) hv stored (.inl rfl)
      (.inr (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) room))))) ht hw
  · obtain ⟨t, s, rfl, _, _⟩ := takeFront_admits admitted
    obtain ⟨w, L, v, x, w', rfl, hv, first, stored, windows⟩ := takeFront_eval h
    rw [windows] at hw
    have wf := view_wf (viewOf_some hv).2
    have some : 0 < v.len := length_pos_of_head? first
    exact one (window_stored hv (stored_node (fits 0 _ _ rfl rfl) hv stored (.inl rfl)
      (.inr (Nat.mod_lt _ (Nat.lt_of_lt_of_le some wf.1))))) ht hw
  · obtain ⟨t, s, rfl, _⟩ := clear_admits admitted
    obtain ⟨w, L, v, w', rfl, hv, stored, windows⟩ := clear_eval h
    rw [windows] at hw
    exact one (window_stored hv (stored_node (fits 0 _ _ rfl rfl) hv stored (.inl rfl)
      (view_wf (viewOf_some hv).2).2.1)) ht hw
  · have none : res.windows = [] := by
      simp only [winFreeEmpty] at h
      split at h
      · try simp only [Option.bind_eq_bind] at h
        obtain ⟨v, _, h⟩ := bind_some h
        split at h
        · cases h
          rfl
        · contradiction
      · contradiction
    rw [none] at hw
    simp at hw

end PreludeFit
end Kernel
