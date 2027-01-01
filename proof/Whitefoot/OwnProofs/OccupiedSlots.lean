module

public import Whitefoot.OwnProofs.CallFill
public import Whitefoot.ConcurrencyProof.MemberHandles
public import Whitefoot.OwnProofs.RowEntriesTyped
public import Whitefoot.OwnProofs.Consequences
public import Whitefoot.OwnProofs.ConstantsKept

/-!
# Part L4, block G, part 3. Occupied slots [WIN-1]

The first event can name a subscript even if its row gets stuck. Follow
the selected path from the running frame, using the type and bounds at
each prefix. Only an index into storage applies the storage's slot map.
An index into elements already selected uses their order.
-/

@[expose] public section


namespace Kernel
namespace OccupiedSlots

variable {Ty : Type} {tc : TypeCells Ty} {st : Store} {t e : Ty} {q : Place}

/-- Descending through a value retains the remaining fuel of its fit. -/
def Fits (tc : TypeCells Ty) (st : Store) (t : Ty) (q : Place) : Prop :=
  ∃ v n, st.get? q = some (.owned v) ∧ fitsF tc n t v [] = true

/-- A field step appends a path without reading it. Its fit is needed
when a subsequent step actually finds a value there. -/
def FitsIfPresent (tc : TypeCells Ty) (st : Store) (t : Ty) (q : Place) : Prop :=
  ∀ v, st.get? q = some (.owned v) → ∃ n, fitsF tc n t v [] = true

theorem Fits.present (h : Fits tc st t q) : st.holds q = true := by
  obtain ⟨v, _, hg, _⟩ := h
  simp [Store.holds, hg]

theorem Fits.ifPresent (h : Fits tc st t q) : FitsIfPresent tc st t q := by
  obtain ⟨v, n, hg, hf⟩ := h
  intro w hw
  rw [hg] at hw
  cases hw
  exact ⟨n, hf⟩

private theorem fits_of_no_holes (h : holdsFitExcept tc st t q [] = true) : Fits tc st t q := by
  simp only [holdsFitExcept, exemptUnder, List.filterMap_nil,
    show ([] : List Path).contains [] = false from rfl, Bool.false_or] at h
  cases hg : st.get? q with
  | none => simp [hg] at h
  | some a =>
    cases a with
    | owned v => exact ⟨v, v.size + 1, hg, by simpa [hg, fitsTyExcept] using h⟩
    | _ => simp [hg] at h

/-- Reading a child forces its parent to be an owned aggregate, even
when the selection of the parent itself did no lookup. -/
private theorem parent_of_child {i : Nat} {w : Owned} (hf : FitsIfPresent tc st t q) (hg : st.get? (q.below [i]) = some (.owned w)) :
    ∃ heap tag ps, st.get? q = some (.owned (.agg heap tag ps)) ∧ ps.get? i = some (some w) := by
  have parent : ∃ v, st.get? q = some (.owned v) := by
    obtain ⟨r, path⟩ := q
    cases hr : st.root? r with
    | none => cases path <;> simp [Store.get?, Place.below, hr] at hg
    | some h =>
      cases h with
      | ref _ | range _ _ => cases path <;> simp [Store.get?, Place.below, hr] at hg
      | owned v =>
        cases path with
        | nil => exact ⟨v, hr⟩
        | cons x xs =>
          cases ha : v.at? (x :: xs) with
          | some a => exact ⟨a, by simp [Store.get?, hr, ha]⟩
          | none =>
            have hnil : v.at? ((x :: xs) ++ [i]) = none := by rw [ov_at?_append, ha]; rfl
            simp only [List.cons_append] at hnil
            simp [Store.get?, Place.below, hr, hnil] at hg
  obtain ⟨v, hv⟩ := parent
  rw [ov_get_below hv] at hg
  cases v with
  | agg heap tag ps =>
    refine ⟨heap, tag, ps, hv, ?_⟩
    cases hi : ps.get? i with
    | none => simp [Owned.at?, hi] at hg
    | some o =>
      cases o <;> simp [Owned.at?, hi] at hg
      subst w
      rfl
  | keyed s =>
    obtain ⟨n, h⟩ := hf _ hv
    cases n <;> simp [fitsF] at h
  | _ => simp [Owned.at?] at hg

/-- A struct step reads a declared field. For a payload step the
variant query identifies which field list the fit checked. -/
private theorem field_fit {i : Nat} {fs : List Ty}
    (hf : FitsIfPresent tc st t q) (he : tc.elem t = none) (hi : fs[i]? = some e)
    (fields : ∀ heap tag ps, st.get? q = some (.owned (.agg heap tag ps)) →
      (match tc.variants t with
       | [] => some (tc.fields t)
       | vs => vs[tag]?) = some fs) :
    FitsIfPresent tc st e (q.below [i]) := by
  intro w hw
  obtain ⟨heap, tag, ps, hg, hp⟩ := parent_of_child hf hw
  obtain ⟨n, h⟩ := hf _ hg
  cases n with
  | zero => cases h
  | succ n =>
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he] at h
    have shape := h.2
    have ht := fields _ _ _ hg
    have hparts : partsFitF (fitsF tc n) [] 0 fs ps = true := by
      cases hv : tc.variants t with
      | nil =>
        simp [hv] at ht
        subst fs
        have nonempty : (tc.fields t).isEmpty = false := by
          cases eq : tc.fields t with
          | nil => simp [eq] at hi
          | cons => rfl
        simpa only [hv, nonempty, Bool.false_eq_true, and_false, ↓reduceIte] using shape
      | cons u us =>
        simp only [hv] at ht shape
        rw [ht] at shape
        exact (Bool.and_eq_true_iff.mp shape).2
    obtain ⟨a, ha, hfit⟩ := part_fit hparts hp
    rw [hi] at ha
    cases ha
    exact ⟨n, hfit⟩

/-- A physical slot reached by a logical offset below the length is
among the slots checked by the shape and among its filled slots. -/
private theorem slot_present {ps : Parts} {sub : Subscript} {len head cap i : Nat}
    (bound : sub.slot head cap i < cap) (hi : i < len)
    (h : (List.range cap).all (fun j =>
      match ps.get? j with
      | some (some _) => ((offsets 0 len).map (sub.slot head cap)).contains j
      | some none => !((offsets 0 len).map (sub.slot head cap)).contains j
      | none => false) = true) :
    ∃ v, ps.get? (sub.slot head cap i) = some (some v) := by
  have hm := List.all_eq_true.mp h _ (List.mem_range.mpr bound)
  have mem : sub.slot head cap i ∈ (offsets 0 len).map (sub.slot head cap) :=
    List.mem_map.mpr ⟨i, mem_offsets.mpr ⟨Nat.zero_le _, hi⟩, rfl⟩
  cases hg : ps.get? (sub.slot head cap i) with
  | none => simp [hg] at hm
  | some o =>
    cases o with
    | none =>
      rw [hg] at hm
      have filled := List.contains_iff_mem.mpr mem
      simp only [filled] at hm
      cases hm
    | some v => exact ⟨v, rfl⟩

private theorem storage_fit (law : LawfulCells tc) (hf : FitsIfPresent tc st t q)
    (he : tc.elem t = some e) {len head cap i : Nat}
    (hd : descriptor st q = some (len, head, cap)) (hi : i < filledEnd tc t len cap) :
    Fits tc st e (q.below [Layout.slots, (tc.subscript t).slot head cap i]) := by
  have hl := (ov_desc_words hd).1
  unfold wordAt at hl
  split at hl
  · rename_i hg
    obtain ⟨heap, tag, ps, hv, hp⟩ := parent_of_child hf hg
    obtain ⟨n, h⟩ := hf _ hv
    cases n with
    | zero => cases h
    | succ n =>
      simp only [fitsF, show ([] : List Path).contains [] = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he, pathsUnder, List.filterMap_nil] at h
      have dense : tc.keyed t = false := by
        cases hk : tc.keyed t with
        | false => rfl
        | true =>
          have shape := h.2
          simp only [hk, ↓reduceIte] at shape
          split at shape <;> try contradiction
          simp [Layout.len, Parts.get?] at hp
      have shape := h.2
      simp only [dense, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at shape
      obtain ⟨hw, hs, _⟩ := shape
      unfold windowShapedExcept at hw
      split at hw
      · rename_i eq
        cases eq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        unfold descriptor wordAt at hd
        rw [ov_get_below hv, ov_get_below hv, ov_get_below hv] at hd
        simp [Owned.at?, Parts.get?, Layout.len, Layout.head, Layout.cap] at hd
        rw [hd.1, hd.2.1, hd.2.2] at hw
        have bound := law.slot_lt t (by simp [he]) head cap i (Nat.lt_of_lt_of_le hi hw.1.1.2)
        simp only [Bool.false_or] at hw
        obtain ⟨v, hget⟩ := slot_present bound hi hw.2
        refine ⟨v, n, ?_, slot_fit hs hget⟩
        have hslt := ov_get_below hv Layout.slots
        simp only [Layout.slots, Owned.at?, Parts.get?, Option.map_some] at hslt
        let j := (tc.subscript t).slot head cap i
        rw [show q.below [Layout.slots, j] = (q.below [3]).below [j] by
              simp [Place.below, Layout.slots, List.append_assoc]]
        rw [ov_get_below hslt]
        simp [Owned.at?, j, hget]
      · cases hw
  · cases hl

/-- A byte-key step needs neither a length bound nor a descriptor.
Its parent supplies the fit of both the default and the finite support. -/
private theorem key_fit {heap : Bool} {tag : Nat} {ps : Parts}
    (hf : FitsIfPresent tc st t q) (he : tc.elem t = some e) (hk : tc.keyed t = true)
    (hg : st.get? q = some (.owned (.agg heap tag ps))) (i : Nat) :
    Fits tc st e (q.below [Layout.slots, i]) := by
  obtain ⟨n, h⟩ := hf _ hg
  cases n with
  | zero => cases h
  | succ n =>
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he, hk, pathsUnder, List.filterMap_nil] at h
    have shape := h.2
    split at shape <;> try contradiction
    simp only [Bool.and_eq_true] at shape
    obtain ⟨v, hv, fit⟩ := Sparse.fits_get shape.1.2 _ _ i shape.2
    refine ⟨v, n, ?_, fit⟩
    have hslt := ov_get_below hg Layout.slots
    simp only [Layout.slots, Owned.at?, Parts.get?, Option.map_some] at hslt
    rw [show q.below [Layout.slots, i] = (q.below [3]).below [i] by
          simp [Place.below, Layout.slots, List.append_assoc]]
    rw [ov_get_below hslt]
    simp [Owned.at?, hv]

/-! ## A prefix of a typed slot path -/

/-- Indexing gives a present value. A range-forming step cannot give
a single place, even when its type still names the underlying storage.
A held range or a freshly selected range fits element by element. -/
def Selected (tc : TypeCells Ty) (st : Store) (t : Ty)
    (last : Option (StepR Ty)) : Sel → Prop
  | .one q => FitsIfPresent tc st t q ∧
    match last with
    | some (.index ..) => st.holds q = true
    | some (.range ..) | some (.page ..) | some (.segment ..) | some (.segAll _) => False
    | _ => True
  | .elems _ es => ∃ e, tc.elem t = some e ∧ ∀ q ∈ es, Fits tc st e q

private theorem held_selection {sel : Sel} (h : selFitsExcept tc st [] t (some sel) = true) :
    Selected tc st t none sel := by
  cases sel with
  | one q => exact ⟨(fits_of_no_holes h).ifPresent, trivial⟩
  | elems b es =>
    unfold selFitsExcept at h
    cases he : tc.rangeElem? t with
    | none => simp [he] at h
    | some e =>
      simp only [he, List.all_eq_true] at h
      refine ⟨e, ?_, fun q hq => fits_of_no_holes (h q hq)⟩
      unfold TypeCells.rangeElem? at he
      split at he
      · cases he
      · exact he

private theorem single_not_range {p : RPlace Ty}
    (h : Selected tc st t p.steps.getLast? (.one q)) : p.formsRange = false := by
  have last := h.2
  unfold RPlace.formsRange
  cases hs : p.steps.getLast? with
  | none => rfl
  | some s => cases s <;> first | rfl | simp [hs] at last

variable {val : Valuation} {act : ActId} {b : Body Ty} {p : RPlace Ty}
  {pr : Query Ty → Bool} {n : Nat} {sel out : Sel}

/-- A route can be read now, or at the cut that typed an inherited
reference. In the latter case its entire frozen subtree must still agree. -/
inductive AvailableRoute (tc : TypeCells Ty) (st : Store) (rt : Root → Option Ty)
    (q : Place) (t : Ty) : Prop where
  | current : EntriesTyped.SupportedRoute tc st rt q t → AvailableRoute tc st rt q t
  | retained {s : Store} {types : Root → Option Ty} :
      FrozenFits tc types s → EntriesTyped.FrozenTree s st q.root →
      EntriesTyped.SupportedRoute tc s types q t → AvailableRoute tc st rt q t

theorem AvailableRoute.extend {rt : Root → Option Ty} {l : Path} (source : AvailableRoute tc st rt q t)
    (step : RowEdit.route tc st q t l = some e) : AvailableRoute tc st rt (q.below l) e := by
  cases source with
  | current path => exact .current (path.extend step)
  | retained fit tree path =>
    exact .retained fit tree (path.extend ((RowOperands.route_congr tree.root l q t rfl).symm.trans step))

theorem AvailableRoute.content {rt : Root → Option Ty} (source : AvailableRoute tc st rt q t)
    (fits : FrozenFits tc rt st) (kind : tc.frozenType t = some e)
    (step : selStep tc val st (.one q) .content = some out) :
    ∃ p v, out = .one p ∧ AvailableRoute tc st rt p e ∧
      st.get? p = some (.owned v) ∧ fitsTy tc e v = true := by
  cases source with
  | current path =>
    obtain ⟨p, v, eq, child, found, fit⟩ := path.content fits kind step
    exact ⟨p, v, eq, .current child, found, fit⟩
  | @retained s types fit tree path =>
    simp only [selStep] at step
    split at step
    · rename_i o get
      have old : s.get? q = some (.owned (.handle o)) :=
        (RowOperands.get_congr (p := q) tree.root).symm.trans get
      have occurrence := path.cross fit old kind
      obtain ⟨v, root, ok⟩ := fit o e occurrence
      have below := tree.child old root
      exact ⟨⟨.frozen o, []⟩, v, (Option.some.inj step).symm, .retained fit below ⟨e, .inr ⟨o, rfl, occurrence⟩, rfl⟩,
        below.root.trans root, ok⟩
    · cases step

/-- A prefix only needs an address derivation when a handle actually
lies at or below it. Vacant fields and scalar descriptor words impose
no obligation. -/
def RouteAt (tc : TypeCells Ty) (st : Store) (rt : Root → Option Ty)
    (t : Ty) (q : Place) : Prop :=
  ∀ l o, st.get? (q.below l) = some (.owned (.handle o)) →
    AvailableRoute tc st rt q t

def Routed (tc : TypeCells Ty) (st : Store) (rt : Root → Option Ty)
    (t : Ty) : Sel → Prop
  | .one q => RouteAt tc st rt t q
  | .elems _ es => ∀ e, tc.elem t = some e → ∀ q ∈ es, RouteAt tc st rt e q

variable {rt : Root → Option Ty}

private theorem first_child {i : Nat} {tail : Path} {o : ObjId}
    (found : st.get? (q.below (i :: tail)) = some (.owned (.handle o))) :
    ∃ w, st.get? (q.below [i]) = some (.owned w) := by
  have below : st.get? ((q.below [i]).below tail) = some (.owned (.handle o)) := by
    simpa [Place.below] using found
  cases tail with
  | nil => exact ⟨_, by simpa [Place.below] using below⟩
  | cons => exact EntriesTyped.get_owned_of_below (by simp) below

private theorem route_child {i : Nat} {tail : Path}
    (hf : FitsIfPresent tc st t q) (source : RouteAt tc st rt t q)
    (step : ∀ heap tag ps, st.get? q = some (.owned (.agg heap tag ps)) →
      tc.primitive t = false → tc.handle t = false →
      RowEdit.route tc st q t (i :: tail) = some e) :
    RouteAt tc st rt e (q.below (i :: tail)) := by
  intro l o found
  have atParent : st.get? (q.below (i :: (tail ++ l))) = some (.owned (.handle o)) := by
    simpa only [Place.below, List.append_assoc, List.cons_append] using found
  obtain ⟨w, read⟩ := first_child atParent
  obtain ⟨heap, tag, ps, get, _⟩ := parent_of_child hf read
  obtain ⟨n, fit⟩ := hf _ get
  cases n with
  | zero => cases fit
  | succ n =>
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at fit
    exact (source _ _ atParent).extend (step heap tag ps get fit.1.1.1 fit.1.1.2)

private theorem route_slots [DecidableEq Ty] {a : StepR Ty}
    (slot : a.isSlot = true) (he : tc.elem t = some e)
    (hf : Selected tc st t p.steps.getLast? sel) (source : Routed tc st rt t sel)
    (next : selStep tc val st sel a = some out) :
    ∀ z ∈ out.places, RouteAt tc st rt e z := by
  intro z mem
  cases sel with
  | one q =>
    have member : z ∈ ovPlaces (selStep tc val st (.one q) a) := by rw [next]; exact mem
    obtain ⟨k, rfl⟩ := ov_one_slot_below slot member
    apply route_child (tail := [k]) hf.1 source
    intro heap tag ps _ prim handle
    simp [RowEdit.route, prim, handle, he]
  | elems base es =>
    apply source e he z
    cases a with
    | index u i =>
      simp only [selStep] at next
      obtain ⟨r, get, eq⟩ := Option.map_eq_some_iff.mp next
      subst out
      have eq : z = r := by simpa [Sel.places] using mem
      exact eq.symm ▸ List.mem_of_getElem? get
    | range u lo hi =>
      simp only [selStep] at next
      split at next
      · cases next
      cases next
      exact List.mem_of_mem_drop (List.mem_of_mem_take mem)
    | measure | deref | content | field | payload => cases slot
    | _ => cases next

private theorem route_index [DecidableEq Ty] {a : StepR Ty}
    (slot : a.isSlot = true) (he : tc.elem t = some e)
    (hf : Selected tc st t p.steps.getLast? sel) (source : Routed tc st rt t sel)
    (next : selStep tc val st sel a = some out)
    (single : ∀ b es, out ≠ .elems b es) : Routed tc st rt e out := by
  cases out with
  | one q => exact route_slots slot he hf source next q (by simp [Sel.places])
  | elems b es => exact (single b es rfl).elim

private theorem route_range [DecidableEq Ty] {a : StepR Ty}
    (slot : a.isSlot = true) (he : tc.elem t = some e)
    (hf : Selected tc st t p.steps.getLast? sel) (source : Routed tc st rt t sel)
    (next : selStep tc val st sel a = some out)
    (many : ∀ q, out ≠ .one q) : Routed tc st rt t out := by
  cases out with
  | one q => exact (many q rfl).elim
  | elems b es =>
    intro u eq
    rw [he] at eq
    cases eq
    exact route_slots slot he hf source next

/-- Only a single storage place uses the type carried on the step.
Already selected elements can be indexed or sliced with any such tag. -/
private theorem slot_type [DecidableEq Ty] {s : StepR Ty} {u : Ty}
    (ht : slotStepTyped tc b p n = true) (hs : p.steps[n]? = some s)
    (hu : s.baseTy? = some u) (hp : b.placeTy tc (p.take n) = some t)
    (hf : Selected tc st t (p.take n).steps.getLast? sel) :
    ∃ e, tc.elem t = some e ∧ (∀ q, sel = .one q → t = u) := by
  obtain ⟨a, ha, he, tag⟩ := slot_base_typed ht hs hu
  rw [hp] at ha
  cases ha
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp he
  refine ⟨e, he, ?_⟩
  rintro q rfl
  exact tag.resolve_left (by simp [single_not_range hf])

/-- Read the bounds at the concrete prefix whose descriptor was used. -/
private theorem length_eq {len head cap : Nat}
    (hc : concretize tc val st act p = some (.one q))
    (hd : descriptor st q = some (len, head, cap)) :
    lenOf tc val st act p = some len := by
  simpa only [lenOf, hc] using (ov_desc_words hd).1

private theorem index_step [DecidableEq Ty] {u : Ty} {i : Sym}
    (law : LawfulCells tc) (he : tc.elem t = some e)
    (tag : ∀ q, sel = .one q → t = u) (seg : ∀ q, sel = .one q → tc.segmented t = false)
    (hc : concretize tc val st act p = some sel)
    (hf : Selected tc st t p.steps.getLast? sel)
    (hb : (Query.ltLen i p).holds tc val st act = true)
    (hs : selStep tc val st sel (.index u i) = some out) :
    Selected tc st e (some (.index u i)) out := by
  have done : ∀ r, Fits tc st e r → Selected tc st e (some (.index u i)) (.one r) :=
    fun _ h => ⟨h.ifPresent, h.present⟩
  cases sel with
  | one q =>
    have eq := tag q rfl
    subst u
    cases hd : descriptor st q with
    | none => simp [selStep, hd] at hs
    | some d =>
      obtain ⟨len, head, cap⟩ := d
      have hi : val i < len := by simpa [Query.holds, length_eq hc hd] using hb
      have hfe : val i < filledEnd tc t len cap := by simpa [filledEnd, seg q rfl] using hi
      rw [ov_sel_index hd] at hs
      cases hs
      exact done _ (storage_fit law hf.1 he hd hfe)
  | elems b es =>
    obtain ⟨a, ha, fit⟩ := hf
    rw [he] at ha
    cases ha
    rw [ov_sel_elems_index] at hs
    cases hg : es[val i]? with
    | none => simp [hg] at hs
    | some r =>
      rw [hg] at hs
      cases hs
      exact done r (fit r (ov_mem_of_get es _ _ hg))

private theorem range_elements {b : RunBase} {len head cap : Nat} {os : List Nat}
    (law : LawfulCells tc) (hf : FitsIfPresent tc st t q) (he : tc.elem t = some e)
    (hd : descriptor st q = some (len, head, cap)) (bound : ∀ i ∈ os, i < filledEnd tc t len cap)
    (s : StepR Ty) :
    Selected tc st t (some s) (.elems b (slotPlaces (tc.subscript t) q head cap os)) := by
  refine ⟨e, he, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact storage_fit law hf he hd (bound i hi)

private theorem range_step {u : Ty} {lo hi : Sym}
    (law : LawfulCells tc) (he : tc.elem t = some e)
    (tag : ∀ q, sel = .one q → t = u) (seg : ∀ q, sel = .one q → tc.segmented t = false)
    (hc : concretize tc val st act p = some sel)
    (hf : Selected tc st t p.steps.getLast? sel)
    (hb : (Query.leLen hi p).holds tc val st act = true)
    (hs : selStep tc val st sel (.range u lo hi) = some out) :
    Selected tc st t (some (.range u lo hi)) out := by
  cases sel with
  | one q =>
    have eq := tag q rfl
    subst u
    cases hd : descriptor st q with
    | none => simp [selStep, hd] at hs
    | some d =>
      obtain ⟨len, head, cap⟩ := d
      have le : val hi ≤ len := by simpa [Query.holds, length_eq hc hd] using hb
      have hfe : filledEnd tc t len cap = len := by simp [filledEnd, seg q rfl]
      simp only [selStep, hd, Option.map_some, Option.some.injEq] at hs
      subst out
      exact range_elements law hf.1 he hd
        (fun _ h => by rw [hfe]; exact Nat.lt_of_lt_of_le (mem_offsets.mp h).2 le) _
  | elems b es =>
    obtain ⟨a, ha, fit⟩ := hf
    simp only [selStep] at hs
    split at hs
    · cases hs
    cases hs
    exact ⟨a, ha, fun r h => fit r (List.mem_of_mem_drop (List.mem_of_mem_take h))⟩

private theorem page_step {u : Ty} {k : Sym}
    (law : LawfulCells tc) (he : tc.elem t = some e)
    (tag : ∀ q, sel = .one q → t = u) (seg : ∀ q, sel = .one q → tc.segmented t = false)
    (hf : Selected tc st t p.steps.getLast? sel)
    (hs : selStep tc val st sel (.page u k) = some out) :
    Selected tc st t (some (.page u k)) out := by
  cases sel with
  | elems _ _ => cases hs
  | one q =>
    have eq := tag q rfl
    subst u
    cases hd : descriptor st q with
    | none => simp [selStep, hd] at hs
    | some d =>
      obtain ⟨len, head, cap⟩ := d
      simp only [selStep, hd, Option.map_some, Option.some.injEq] at hs
      subst out
      have hfe : filledEnd tc t len cap = len := by simp [filledEnd, seg q rfl]
      apply range_elements law hf.1 he hd
      intro i hi
      rw [hfe]
      exact Nat.lt_of_lt_of_le (mem_offsets.mp hi).2 (Nat.min_le_right _ _)

private theorem all_step {u : Ty}
    (law : LawfulCells tc) (he : tc.elem t = some e)
    (tag : ∀ q, sel = .one q → t = u) (seg : tc.segmented t = true)
    (hf : Selected tc st t p.steps.getLast? sel)
    (hs : selStep tc val st sel (.segAll u) = some out) :
    Selected tc st t (some (.segAll u)) out := by
  cases sel with
  | elems _ _ => cases hs
  | one q =>
    have eq := tag q rfl
    subst u
    cases hd : descriptor st q with
    | none => simp [selStep, hd] at hs
    | some d =>
      obtain ⟨len, head, cap⟩ := d
      simp only [selStep, hd, Option.map_some, Option.some.injEq] at hs
      subst out
      have hfe : filledEnd tc t len cap = cap := by simp [filledEnd, seg]
      exact range_elements law hf.1 he hd (fun _ h => by rw [hfe]; exact (mem_offsets.mp h).2) _

-- The selected run is present. Its fit supplies the full shape required
-- by the cell law, including when the extent has no elements.
private theorem segment_step [DecidableEq Ty] {u : Ty} {i : Sym}
    (law : LawfulCells tc) (he : tc.elem t = some e)
    (tag : ∀ q, sel = .one q → t = u) (seg : tc.segmented t = true)
    (hf : Selected tc st t p.steps.getLast? sel)
    (hs : selStep tc val st sel (.segment u i) = some out) :
    Selected tc st t (some (.segment u i)) out := by
  cases sel with
  | elems => cases hs
  | one q =>
    have eq := tag q rfl
    subst u
    simp only [selStep] at hs
    split at hs
    · rename_i v len head cap hg hd
      cases hx : tc.segmentExtent t v (val i) with
      | none => simp [hx] at hs
      | some ab =>
        obtain ⟨a, b⟩ := ab
        simp only [hx, Option.map_some, Option.some.injEq] at hs
        subst out
        have hw : windowShaped tc t v = true := by
          obtain ⟨n, fit⟩ := hf.1 v hg
          cases n with
          | zero => cases fit
          | succ n =>
            cases v with
            | agg heap tag ps =>
              simp only [fitsF, show ([] : List Path).contains [] = false from rfl,
                Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he, pathsUnder, List.filterMap_nil] at fit
              have shape := fit.2
              cases hk : tc.keyed t with
              | false =>
                simp only [hk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at shape
                simpa [windowShaped, pathsUnder] using shape.1
              | true =>
                -- A map's first part is not a length word. It cannot
                -- supply the descriptor that selected this segment.
                have hl := (ov_desc_words hd).1
                unfold wordAt at hl
                rw [ov_get_below hg] at hl
                simp only [hk, ↓reduceIte] at shape
                split at shape <;> contradiction
            | keyed => simp [fitsF] at fit
            | _ =>
              have hl := (ov_desc_words hd).1
              unfold wordAt at hl
              rw [ov_get_below hg] at hl
              simp [Owned.at?] at hl
        apply range_elements law hf.1 he hd
        simpa [filledEnd, seg] using ov_segment_lt law hg seg hw hd hx
    · contradiction

private theorem field_step {i : Nat} (ht : fieldStepTyped tc t (.field i) = true)
    (hf : Selected tc st t p.steps.getLast? sel)
    (hs : selStep tc val st sel (.field i) = some out) :
    ∃ e, stepTy tc t (.field i) = some e ∧ Selected tc st e (some (.field i)) out := by
  cases sel with
  | elems _ _ => cases hs
  | one q =>
    simp [fieldStepTyped] at ht
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ht.1.2
    cases hs
    refine ⟨e, he, field_fit (fs := tc.fields t) hf.1 ht.1.1 he ?_, trivial⟩
    intro heap tag ps hg
    simp [ht.2]

private theorem payload_step {v i : Nat} (ht : fieldStepTyped tc t (.payload v i) = true)
    (hc : concretize tc val st act p = some sel)
    (hf : Selected tc st t p.steps.getLast? sel)
    (hv : (Query.variant p v).holds tc val st act = true)
    (hs : selStep tc val st sel (.payload v i) = some out) :
    ∃ e, stepTy tc t (.payload v i) = some e ∧ Selected tc st e (some (.payload v i)) out := by
  cases sel with
  | elems _ _ => cases hs
  | one q =>
    simp [fieldStepTyped] at ht
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ht.2
    cases hs
    refine ⟨e, he, ?_, trivial⟩
    change (tc.variants t)[v]?.bind (fun fs => fs[i]?) = some e at he
    cases hfs : (tc.variants t)[v]? with
    | none => simp [hfs] at he
    | some fs =>
      rw [hfs] at he
      apply field_fit (fs := fs) hf.1 ht.1 he
      intro heap tag ps hg
      have eq : tag = v := by simpa [Query.holds, hc, hg] using hv
      subst tag
      cases hvs : tc.variants t with
      | nil => simp [hvs] at hfs
      | cons _ _ => simpa only [hvs] using hfs

private theorem last_step (xs : List (StepR Ty)) (s : StepR Ty) :
    (xs ++ [s]).getLast? = some s := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => cases xs <;> exact ih

private theorem take_step {s : StepR Ty} (hs : p.steps[n]? = some s) :
    p.take (n + 1) = (p.take n).extend [s] := by
  simp [RPlace.take, RPlace.extend, List.take_add_one, hs]

variable [DecidableEq Ty]

/-- All steps after the root or initial dereference. A measure can only
be terminal, whereas this path ends in an index. -/
private theorem advance {s : StepR Ty} {u : Ty} {i : Sym}
    (law : LawfulCells tc) (sound : ∀ x, pr x = true → x.answerHolds tc val st act = true)
    (last : p.steps.getLast? = some (.index u i))
    (bounds : boundedIn pr p = true) (variants : variantsProved pr p = true)
    (parts : namesPart p = false) (ht : slotStepTyped tc b p n = true)
    (hs : p.steps[n]? = some s) (nd : s ≠ .deref)
    (hp : b.placeTy tc (p.take n) = some t)
    (hc : concretize tc val st act (p.take n) = some sel)
    (hf : Selected tc st t (p.take n).steps.getLast? sel)
    (frozen : FrozenFits tc rt st) (source : Routed tc st rt t sel)
    (next : selStep tc val st sel s = some out) :
    ∃ e, stepTy tc t s = some e ∧ Selected tc st e (some s) out ∧ Routed tc st rt e out := by
  have hn := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1
  have hb := List.all_eq_true.mp bounds n hn
  have hv := List.all_eq_true.mp variants n hn
  rw [hs] at hb hv
  cases s with
  | deref => exact absurd rfl nd
  | field j =>
    have field : fieldStepTyped tc t (.field j) = true := by
      simpa only [slotStepTyped, hp, hs] using ht
    obtain ⟨e, he, fit⟩ := field_step (p := p.take n) field hf next
    refine ⟨e, he, fit, ?_⟩
    cases sel with
    | elems => cases next
    | one q =>
      cases next
      simp [fieldStepTyped] at field
      apply route_child (tail := []) hf.1 source
      intro heap tag ps get prim handle
      change (tc.fields t)[j]? = some e at he
      simp [RowEdit.route, prim, handle, field.1.1, get, partTy, field.2, he]
  | payload v j =>
    have field : fieldStepTyped tc t (.payload v j) = true := by
      simpa only [slotStepTyped, hp, hs] using ht
    have active : (Query.variant (p.take n) v).holds tc val st act = true := sound _ hv
    obtain ⟨e, he, fit⟩ := payload_step field hc hf active next
    refine ⟨e, he, fit, ?_⟩
    cases sel with
    | elems => cases next
    | one q =>
      cases next
      simp [fieldStepTyped] at field
      apply route_child (tail := []) hf.1 source
      intro heap tag ps get prim handle
      have eq : tag = v := by simpa [Query.holds, hc, get] using active
      subst tag
      change (tc.variants t)[v]?.bind (fun fs => fs[j]?) = some e at he
      obtain ⟨fs, fields, atField⟩ := Option.bind_eq_some_iff.mp he
      cases variants : tc.variants t with
      | nil => simp [variants] at fields
      | cons x xs =>
        rw [variants] at fields
        simp [RowEdit.route, prim, handle, field.1, get, partTy, variants, fields, atField]
  | key j =>
    cases sel with
    | elems => cases next
    | one q =>
      simp only [slotStepTyped, hp, hs, Bool.and_eq_true] at ht
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ht.1.2
      have routes := route_slots (a := .key j) (p := p.take n) rfl he hf source next
      simp only [selStep] at next
      split at next <;> try contradiction
      rename_i hg
      cases next
      exact ⟨e, he, ⟨(key_fit hf.1 he ht.1.1 hg (val j)).ifPresent, trivial⟩, routes _ (.head _)⟩
  | keys => simp [slotStepTyped, hp, hs] at ht
  | index a j =>
    obtain ⟨e, he, tag⟩ := slot_type (u := a) ht hs rfl hp hf
    have seg : ∀ q, sel = .one q → tc.segmented t = false := by
      rintro q rfl
      have hr := single_not_range hf
      cases hseg : tc.segmented t with
      | false => rfl
      | true => simp [slotStepTyped, hp, hs, hr, hseg] at ht
    refine ⟨e, he, index_step law he tag seg hc hf (sound _ hb) next, ?_⟩
    apply route_index (a := .index a j) (p := p.take n) rfl he hf source next
    rintro base es rfl
    cases sel with
    | elems =>
      simp only [selStep] at next
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp next
      cases eq
    | one q =>
      cases hd : descriptor st q with
      | none => simp [selStep, hd] at next
      | some d =>
        obtain ⟨len, head, cap⟩ := d
        rw [ov_sel_index hd] at next
        cases next
  | range a lo hi =>
    obtain ⟨e, he, tag⟩ := slot_type (u := a) ht hs rfl hp hf
    have seg : ∀ q, sel = .one q → tc.segmented t = false := by
      rintro q rfl
      have hr := single_not_range hf
      cases hseg : tc.segmented t with
      | false => rfl
      | true => simp [slotStepTyped, hp, hs, hr, hseg] at ht
    have fit := range_step law he tag seg hc hf (sound _ hb) next
    refine ⟨t, rfl, fit, route_range (a := .range a lo hi) (p := p.take n) rfl he hf source next ?_⟩
    rintro q rfl
    exact fit.2
  | page a k =>
    obtain ⟨e, he, tag⟩ := slot_type (u := a) ht hs rfl hp hf
    have seg : ∀ q, sel = .one q → tc.segmented t = false := by
      intro q _
      cases hseg : tc.segmented t with
      | false => rfl
      | true => simp [slotStepTyped, hp, hs, hseg] at ht
    have fit := page_step (p := p.take n) law he tag seg hf next
    refine ⟨t, rfl, fit, route_range (a := .page a k) (p := p.take n) rfl he hf source next ?_⟩
    rintro q rfl
    exact fit.2
  | segAll a =>
    obtain ⟨e, he, tag⟩ := slot_type (u := a) ht hs rfl hp hf
    have seg : tc.segmented t = true := by
      cases hseg : tc.segmented t with
      | true => rfl
      | false => simp [slotStepTyped, hp, hs, hseg] at ht
    have fit := all_step (p := p.take n) law he tag seg hf next
    refine ⟨t, rfl, fit, route_range (a := .segAll a) (p := p.take n) rfl he hf source next ?_⟩
    rintro q rfl
    exact fit.2
  | segment a j =>
    obtain ⟨e, he, tag⟩ := slot_type (u := a) ht hs rfl hp hf
    have seg : tc.segmented t = true := by
      cases hseg : tc.segmented t with
      | false => simp [slotStepTyped, hp, hs, hseg] at ht
      | true => rfl
    have fit := segment_step (p := p.take n) law he tag seg hf next
    refine ⟨t, rfl, fit, route_range (a := .segment a j) (p := p.take n) rfl he hf source next ?_⟩
    rintro q rfl
    exact fit.2
  | part a w =>
    have bad : namesPart p = true :=
      List.any_eq_true.mpr ⟨.part a w, List.mem_iff_getElem?.mpr ⟨n, hs⟩, rfl⟩
    rw [parts] at bad
    cases bad
  | content =>
    cases sel with
    | elems => cases next
    | one q =>
      simp only [slotStepTyped, hp, hs, Bool.and_eq_true] at ht
      obtain ⟨u, kind⟩ := Option.isSome_iff_exists.mp ht.1
      have present : ∃ o, st.get? q = some (.owned (.handle o)) := by
        simp only [selStep] at next
        split at next
        · exact ⟨_, by assumption⟩
        · cases next
      obtain ⟨o, get⟩ := present
      have route := source [] o (by simpa [Place.below] using get)
      obtain ⟨z, v, rfl, child, found, fit⟩ := route.content frozen kind next
      have held : Fits tc st u z := ⟨v, v.size + 1, found, fit⟩
      exact ⟨u, kind, ⟨held.ifPresent, trivial⟩, fun _ _ _ => child⟩
  | measure m =>
    have endAt : n + 1 = p.steps.length := by
      simp only [slotStepTyped, hp, hs, measureStepTyped, Bool.and_eq_true] at ht
      exact beq_iff_eq.mp ht.2
    have eq := congrArg RPlace.steps (take_step hs)
    rw [endAt] at eq
    simp only [RPlace.take, RPlace.extend, List.take_length] at eq
    rw [eq, last_step] at last
    cases last

def PrefixFits (tc : TypeCells Ty) (rt : Root → Option Ty) (b : Body Ty) (val : Valuation)
    (st : Store) (act : ActId) (p : RPlace Ty) : Prop :=
  ∀ sel, concretize tc val st act p = some sel →
    ∃ t, b.placeTy tc p = some t ∧ Selected tc st t p.steps.getLast? sel ∧ Routed tc st rt t sel

omit [DecidableEq Ty] in
theorem append_type {s : StepR Ty} (hp : b.placeTy tc p = some t)
    (hs : stepTy tc t s = some e) : b.placeTy tc (p.extend [s]) = some e := by
  have aux (root : Option Ty) (xs : List (StepR Ty))
      (h : root.bind (fun a => stepsTy tc a xs) = some t) :
      root.bind (fun a => stepsTy tc a (xs ++ [s])) = some e := by
    cases root with
    | none => cases h
    | some a =>
      change stepsTy tc a xs = some t at h
      change stepsTy tc a (xs ++ [s]) = some e
      unfold stepsTy at h ⊢
      rw [List.foldl_append, h]
      exact hs
  unfold Body.placeTy at hp
  exact aux _ p.steps hp

private theorem follow {k : Nat} {u : Ty} {i : Sym}
    (law : LawfulCells tc) (sound : ∀ x, pr x = true → x.answerHolds tc val st act = true)
    (last : p.steps.getLast? = some (.index u i))
    (bounds : boundedIn pr p = true) (variants : variantsProved pr p = true)
    (parts : namesPart p = false)
    (typed : ∀ n, n < p.steps.length → slotStepTyped tc b p n = true)
    (frozen : FrozenFits tc rt st)
    (start : PrefixFits tc rt b val st act (p.take k))
    (nd : ∀ n, k ≤ n → p.steps[n]? ≠ some .deref)
    (d : Nat) (le : k + d ≤ p.steps.length) :
    PrefixFits tc rt b val st act (p.take (k + d)) := by
  induction d with
  | zero => exact start
  | succ d ih =>
    have lt : k + d < p.steps.length := le
    have hs := List.getElem?_eq_getElem lt
    generalize p.steps[k + d] = s at hs
    rw [Nat.add_succ, take_step hs]
    intro out hc
    change concretize tc val st act ⟨p.root, p.steps.take (k + d) ++ [s]⟩ = _ at hc
    rw [ov_conc_snoc] at hc
    change ovStep tc val st (concretize tc val st act (p.take (k + d))) s = some out at hc
    cases hp : concretize tc val st act (p.take (k + d)) with
    | none => rw [hp] at hc; cases hc
    | some sel =>
      rw [hp] at hc
      obtain ⟨t, ht, hf, source⟩ := ih (Nat.le_of_lt lt) sel hp
      have hn : s ≠ .deref := by
        rintro rfl
        exact nd _ (Nat.le_add_right _ _) hs
      obtain ⟨e, he, fit⟩ := advance law sound last bounds variants parts (typed _ lt) hs hn ht hp hf frozen source
        (out := out) hc
      refine ⟨e, append_type ht he, ?_⟩
      simp only [RPlace.extend, last_step]
      exact fit

/-! ## Where the selected path starts -/

private theorem deref_root (ht : slotStepTyped tc b p n = true)
    (hs : p.steps[n]? = some .deref) :
    n = 0 ∧ ∃ x, p.root = .binding x ∧ b.isRef x = true := by
  cases h : b.placeTy tc (p.take n) with
  | none => simp [slotStepTyped, hs, h] at ht
  | some t =>
    cases hr : p.root <;> simp [slotStepTyped, hs, h, hr] at ht ⊢
    exact ht

/-- The actual saved argument and the current reference binding have
different names. Their selectors can also be empty at an external entry. -/
def BindingRoutes (tc : TypeCells Ty) (st : Store) (rt : Root → Option Ty)
    (act : ActId) (x : String) (t : Ty) : Prop :=
  ∀ h, st.root? (.binding act x) = some h →
    ∀ sel, h.sel? = some sel → Selected tc st t none sel → Routed tc st rt t sel

structure InitialRoutes (tc : TypeCells Ty) (st : Store) (rt : Root → Option Ty)
    (b : Body Ty) (act : ActId) (a : AState Ty) : Prop where
  own : ∀ x u, b.decl? x = some (u, .own) → rt (.binding act x) = some u
  constant : ∀ x l o, st.get? ((⟨.constant x, []⟩ : Place).below l) ≠ some (.owned (.handle o))
  holder : ∀ h ∈ a.holders, h.invalid = none → ∀ u, b.decl? h.name = some (u, .ref) →
    BindingRoutes tc st rt act h.name u
  entry : ∀ x u, (x, u, BindMode.ref) ∈ b.params → b.inRow x = true →
    BindingRoutes tc st rt act (entryName x) u

def StaticBare (s : Store) : Prop :=
  ∀ x l o, s.get? ((⟨.constant x, []⟩ : Place).below l) ≠ some (.owned (.handle o))

omit [DecidableEq Ty] in
private theorem static_bare {C P : Type} [Code C P] {R : SeqRun C P Ty}
    {m : Machine P} (at_ : R.At m) : StaticBare m.store := by
  intro x l o found
  obtain ⟨v, root, sub⟩ := rel_get?_owned (r := .constant x) (path := l) found
  rw [at_.constants x] at root
  rcases Machine.start_root?_some root with entry | ⟨_, w, mem, _, same⟩
  · exact entry.ne_constant x rfl
  · have no := Owned.handles_nil_of_releaseWork (Code.releaseWork_of_mem mem)
    have eq := Held.owned.inj same
    subst w
    have has := path_handles sub (show o ∈ (Owned.handle o).handles from .head _)
    rw [no] at has
    cases has

private theorem route_typed (plain : StaticBare st) (typed : typedAt tc st rt t q = true)
    (external : q.root.isFrozen = true → RouteAt tc st rt t q) :
    RouteAt tc st rt t q := by
  cases frozen : q.root.isFrozen with
  | true => exact external frozen
  | false =>
    by_cases nc : ∀ c, q.root ≠ .constant c
    · have addr := CallFill.address_of_typed nc (RowEdit.typedAt_some nc frozen typed) typed
      unfold RowEdit.addressTy at addr
      obtain ⟨u, decl, path⟩ := Option.bind_eq_some_iff.mp addr
      exact fun _ _ _ => .current ⟨u, .inl decl, path⟩
    · obtain ⟨c, eq⟩ := Classical.not_forall.mp nc
      have root : q.root = .constant c := Classical.byContradiction eq
      intro l o found
      apply False.elim
      apply plain c (q.path ++ l) o
      obtain ⟨r, path⟩ := q
      change r = .constant c at root
      subst r
      exact found

omit [DecidableEq Ty] in
private theorem route_word (law : LawfulCells tc) (fit : FitsIfPresent tc st tc.word q) :
    RouteAt tc st rt tc.word q := by
  intro l o found
  obtain ⟨_, _, _, _, _, prim, word, _⟩ := law
  have no := (prim tc.word word).1
  cases l with
  | nil =>
    have get : st.get? q = some (.owned (.handle o)) := by simpa [Place.below] using found
    obtain ⟨n, ok⟩ := fit _ get
    cases n <;> simp [fitsF, no] at ok
  | cons i tail =>
    obtain ⟨_, read⟩ := first_child found
    obtain ⟨_, _, _, get, _⟩ := parent_of_child fit read
    obtain ⟨n, ok⟩ := fit _ get
    cases n <;> simp [fitsF, word] at ok

private theorem binding_routes {x : String} (law : LawfulCells tc) (plain : StaticBare st)
    (typed : bindingTyped tc st rt act t x = true ∨ bindingWord tc st rt act t x = true)
    (ranges : rangesWellFormed st = true)
    (external : EntriesTyped.RetainedBinding tc st act x t) : BindingRoutes tc st rt act x t := by
  intro h get sel matchSel fit
  have support := external h sel get matchSel
  cases h with
  | owned => cases matchSel
  | ref q ks =>
    cases matchSel
    simp only [bindingTyped, bindingWord, get] at typed
    rcases typed with addr | word
    · apply route_typed plain addr
      intro frozen
      obtain ⟨_, _, fits, route | ⟨word, _⟩, tree⟩ := support frozen
      · exact fun _ _ _ => .retained fits tree route
      · subst t
        exact route_word law fit.1
    · have eq : t = tc.word := beq_iff_eq.mp (Bool.and_eq_true_iff.mp word).1
      subst t
      exact route_word law fit.1
  | range base es ks =>
    cases matchSel
    intro u elem q mem
    have all : es.all (typedAt tc st rt u) = true := by
      simpa only [bindingTyped, bindingWord, get, elem, Bool.false_eq_true, or_false] using typed
    apply route_typed plain (List.all_eq_true.mp all q mem)
    intro frozen
    obtain ⟨_, same⟩ := (ov_range_ok (List.all_eq_true.mp ranges _ (ov_root?_mem get))).1 q mem
    have root : q.root = base.root := by rw [same]; rfl
    obtain ⟨_, _, fits, ⟨_, e, _, _, decl, routes⟩, tree⟩ :=
      support (show base.root.isFrozen = true by rw [← root]; exact frozen)
    have eq := (EntriesTyped.elem_of_rangeElem decl).symm.trans elem
    cases eq
    exact fun _ _ _ => .retained fits (by rw [root]; exact tree) (routes q mem)

private theorem initial_routes {C P : Type} [Code C P] {R : SeqRun C P Ty} {m : Machine P}
    {strand : Strand P} {f : Frame P} {fn j : Nat} {a : AState Ty}
    (frames : FramesAgree) (hr : R.runs m strand f fn j) (hb : R.prog[fn]? = some b)
    (ha : R.stateAt fn j = some a)
    (support : EntriesTyped.BindingsAt b a (EntriesTyped.RetainedBinding R.tc m.store f.act)) :
    InitialRoutes R.tc m.store (R.rootTy strand.frames m.store) b f.act a := by
  have frame := frameAgrees_running frames hr hb ha
  have refs : refsTyped R.tc m.store (R.rootTy strand.frames m.store) b f.act a = true := by
    unfold frameAgrees at frame
    simp only [Bool.and_eq_true] at frame
    exact frame.1.2.1.2
  have ranges : rangesWellFormed m.store = true := by
    unfold frameAgrees heldWellFormed at frame
    simp only [Bool.and_eq_true] at frame
    exact frame.1.2.2.2
  have plain := static_bare (R := R) hr.1.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := hr.1.1
  unfold refsTyped at refs
  obtain ⟨entries, holders⟩ := Bool.and_eq_true_iff.mp refs
  refine ⟨?_, plain, ?_, ?_⟩
  · intro x u decl
    obtain ⟨s, run⟩ := hr.2.1
    obtain ⟨rest, top⟩ := run.2.2.2.2.2
    simp [SeqRun.rootTy, stackRootTy, top, hr.2.2, hb, decl]
  · intro h mem valid u decl
    have typed := List.all_eq_true.mp holders h mem
    simp [valid, holderTyped, decl] at typed
    exact binding_routes law plain (typed.imp_right And.right) ranges
      (support _ _ (.inl ⟨h, mem, valid, rfl, decl⟩))
  · intro x u mem row
    obtain ⟨k, get⟩ := List.mem_iff_getElem?.mp mem
    have typed := List.all_eq_true.mp entries k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp get).1)
    simp [get, row, argTyped] at typed
    exact binding_routes law plain (typed.imp_right And.right) ranges
      (support _ _ (.inr ⟨x, rfl, mem, row⟩))

private theorem reference_start {lent : ObjId → Bool} {x : String} {trace : History}
    {a : AState Ty} {j : Nat} {queries : Nat → Query Ty → Bool} {rest : List (StepR Ty)}
    (routes : InitialRoutes tc st rt b act a)
    (frame : frameAgrees lent tc val st trace rt b act [] [] a = true)
    (ref : b.isRef x = true)
    (ready : placeReady (ctxAt tc queries b j) a ⟨.binding x, .deref :: rest⟩) :
    PrefixFits tc rt b val st act ⟨.binding x, [.deref]⟩ := by
  obtain ⟨h, hh, valid⟩ := ready.1 x (by simp [holderOf, ctxAt, ref])
  have eq : h.name = x := by simpa using List.find?_some hh
  obtain ⟨held, ts, hg, targets, _, _, _, fit⟩ :=
    holder_of_frameAgrees frame (List.mem_of_find?_eq_some hh) valid
  rw [eq] at hg fit
  unfold heldFits at fit
  cases decl : b.decl? x with
  | none => simp [decl] at fit
  | some d =>
    obtain ⟨t, mode⟩ := d
    cases mode with
    | own => simp [decl] at fit
    | ref =>
      simp only [decl] at fit
      replace fit := (Bool.and_eq_true_iff.mp fit).1
      intro sel hc
      refine ⟨t, by simp [Body.placeTy, decl, stepsTy, stepTy], ?_⟩
      have read : st.get? ⟨Root.binding act x, []⟩ = some held := hg
      have matchSel : held.sel? = some sel := by
        cases held <;> simp [Held.targets] at targets <;>
          simpa [concretize, rootSel, selStep, read, Held.sel?, Place.binding, Root.isFrozen] using hc
      rw [matchSel] at fit
      have source := routes.holder h (List.mem_of_find?_eq_some hh) valid
      rw [eq] at source
      exact ⟨held_selection fit, source t decl held hg sel matchSel (held_selection fit)⟩

omit [DecidableEq Ty] in
private theorem entry_start {x : String} {a : AState Ty}
    (routes : InitialRoutes tc st rt b act a)
    (fit : entryTargetsFit tc st b act [] = true)
    (row : b.inRow x = true)
    (ref : (b.params.find? (·.1 == x)).map (·.2.2) = some .ref) :
    PrefixFits tc rt b val st act ⟨.refParam x, []⟩ := by
  cases h : b.params.find? (·.1 == x) with
  | none => simp [h] at ref
  | some d =>
    obtain ⟨y, t, mode⟩ := d
    have eq : y = x := by simpa using List.find?_some h
    subst y
    simp [h] at ref
    subst mode
    have he := List.all_eq_true.mp fit _ (List.mem_of_find?_eq_some h)
    intro sel hc
    change rootSel st act (.refParam x) = some sel at hc
    refine ⟨t, by simp [Body.placeTy, Body.decl?, List.find?_append, h, stepsTy], ?_⟩
    have heldFit : Selected tc st t none sel := held_selection (by simpa [row, hc] using he)
    refine ⟨heldFit, ?_⟩
    · cases get : st.root? (.binding act (entryName x)) with
      | none => simp [rootSel, get] at hc
      | some held =>
        refine routes.entry x t (List.mem_of_find?_eq_some h) row held get sel ?_ heldFit
        cases held with
        | owned => simp [rootSel, get] at hc
        | _ => simpa [rootSel, get, Held.sel?] using hc

omit [DecidableEq Ty] in
private theorem constant_start {x : String} {prog : OwnProgram Ty} {a : AState Ty}
    (routes : InitialRoutes tc st rt b act a)
    (fit : constantsHeld tc prog st = true) (hm : b ∈ prog)
    (decl : b.consts.any (·.1 == x) = true) :
    PrefixFits tc rt b val st act ⟨.constant x, []⟩ := by
  cases h : b.consts.find? (·.1 == x) with
  | none =>
    obtain ⟨d, hd, hx⟩ := List.any_eq_true.mp decl
    have miss := List.find?_eq_none.mp h d hd
    simp [hx] at miss
  | some d =>
    obtain ⟨y, t⟩ := d
    have eq : y = x := by simpa using List.find?_some h
    subst y
    have he := List.all_eq_true.mp (List.all_eq_true.mp fit _ hm) _ (List.mem_of_find?_eq_some h)
    intro sel hc
    cases hc
    refine ⟨t, by simp [Body.placeTy, h, stepsTy], ⟨?_, trivial⟩,
      fun l o get => (routes.constant x l o get).elim⟩
    intro v hv
    exact ⟨v.size + 1, by simpa [hv, fitsTy] using he⟩

private theorem start {lent : ObjId → Bool} {trace : History} {prog : OwnProgram Ty}
    {a : AState Ty} {j : Nat} {queries : Nat → Query Ty → Bool}
    (routes : InitialRoutes tc st rt b act a)
    (frame : frameAgrees lent tc val st trace rt b act [] [] a = true)
    (constants : constantsHeld tc prog st = true) (hm : b ∈ prog)
    (ready : placeReady (ctxAt tc queries b j) a p)
    (root : slotRootTyped b p = true) (nonempty : p.steps ≠ [])
    (typed : ∀ n, n < p.steps.length → slotStepTyped tc b p n = true) :
    ∃ k, k ≤ p.steps.length ∧ PrefixFits tc rt b val st act (p.take k) ∧
      ∀ n, k ≤ n → p.steps[n]? ≠ some .deref := by
  have deref : ∀ n, p.steps[n]? = some .deref →
      n = 0 ∧ ∃ x, p.root = .binding x ∧ b.isRef x = true :=
    fun n h => deref_root (typed n (List.getElem?_eq_some_iff.mp h).1) h
  have fits := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp frame).1).1).1
  unfold fitsIn at fits
  simp only [Bool.and_eq_true] at fits
  obtain ⟨r, steps⟩ := p
  cases r with
  | state x => cases root
  | refParam x =>
    simp only [slotRootTyped, Bool.and_eq_true, beq_iff_eq] at root
    refine ⟨0, Nat.zero_le _, entry_start routes fits.2 root.1 root.2, ?_⟩
    intro n _ h
    obtain ⟨_, x, eq, _⟩ := deref n h
    cases eq
  | constant x =>
    refine ⟨0, Nat.zero_le _, constant_start routes constants hm root, ?_⟩
    intro n _ h
    obtain ⟨_, x, eq, _⟩ := deref n h
    cases eq
  | binding x =>
    simp only [slotRootTyped, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at root
    rcases root with own | ⟨ref, hd⟩
    · have nd : ∀ n : Nat, steps[n]? ≠ some (StepR.deref : StepR Ty) := by
        intro n h
        obtain ⟨_, y, eq, href⟩ := deref n h
        cases eq
        cases h : b.decl? x with
        | none => simp [Body.isOwn, h] at own
        | some d =>
          obtain ⟨t, mode⟩ := d
          cases mode <;> simp [Body.isOwn, Body.isRef, h] at own href
      have no : StepR.deref ∉ steps := by
        intro hm
        obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hm
        exact nd n hn
      have live := ready.2 x (by simp [ownRoot, ctxAt, own, no]) nonempty
      have fit := List.all_eq_true.mp fits.1 x live
      refine ⟨0, Nat.zero_le _, ?_, fun n _ => nd n⟩
      intro sel hc
      cases hc
      cases decl : b.decl? x with
      | none => simp [Body.isOwn, decl] at own
      | some d =>
        obtain ⟨t, mode⟩ := d
        simp [Body.isOwn, decl] at own
        subst mode
        simp only [decl] at fit
        exact ⟨t, by simp [Body.placeTy, RPlace.take, decl, stepsTy],
          ⟨(fits_of_no_holes fit).ifPresent, trivial⟩,
          fun _ _ _ => .current ⟨t, .inl (routes.own x t decl), rfl⟩⟩
    · cases steps with
      | nil => cases hd
      | cons s rest =>
        cases hd
        refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), reference_start routes frame ref ready, ?_⟩
        intro n hn h
        have eq := (deref n h).1
        omega

omit [DecidableEq Ty] in
private theorem occupied {u : Ty} {i : Sym}
    (last : p.steps.getLast? = some (.index u i))
    (h : PrefixFits tc rt b val st act p)
    (hc : concretize tc val st act p = some sel) (hq : q ∈ sel.places) :
    st.holds q = true := by
  obtain ⟨t, _, fit, _⟩ := h sel hc
  rw [last] at fit
  cases sel with
  | one r =>
    have eq : q = r := by simpa [Sel.places] using hq
    subst q
    exact fit.2
  | elems _ es =>
    obtain ⟨_, _, he⟩ := fit
    exact (he q hq).present

end OccupiedSlots

open OccupiedSlots in
/-- Every successful selection of an in-bounds subscript in a first
event holds a value, including through a reference [WIN-1]. The stack
types no frozen root, so each reference a running frame holds into a
frozen value is typed at the cut that formed it
(`EntriesTyped.RetainedBinding`, `RetainedRoutes.lean`). -/
theorem noHoleObserved_of_retained (frames : FramesAgree) (ready : FirstEventReady)
    (support : ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
      (f : Frame P) (fn j : Nat) (b : Body Ty) (a : AState Ty), R.runs m st f fn j → R.prog[fn]? = some b →
        R.stateAt fn j = some a →
          EntriesTyped.BindingsAt b a (EntriesTyped.RetainedBinding R.tc m.store f.act)) :
    SeqRun.NoHoleObserved := by
  intro C P Ty _ _ R m st f fn j hr b node hb hn ev hev p hp base u i eq bounds variants ht parts sel hs q hq
  have last : p.steps.getLast? = some (.index u i) := by
    rw [eq]
    exact last_step _ _
  have nonempty : p.steps ≠ [] := by intro h; rw [h] at last; cases last
  have slot : p.steps.any StepR.isSlot = true := by
    rw [eq]
    exact List.any_eq_true.mpr ⟨.index u i, by simp [RPlace.extend], rfl⟩
  obtain ⟨root, typed⟩ := slot_path_typed ht slot
  obtain ⟨c, a, nd, hat⟩ := nodeAt_running hr
  obtain ⟨b', hb', ha', _, _⟩ := nodeAt?_some hat
  rw [hb] at hb'
  cases hb'
  have ha := Realized.stateAt_of hb ha'
  have frame := frameAgrees_running frames hr hb ha
  have place := ready C P Ty R m st f fn j hr b node a hb hn ha ev hev p hp
  have routes := initial_routes frames hr hb ha (support C P Ty R m st f fn j b a hr hb ha)
  obtain ⟨prem, ⟨s, run⟩, point⟩ := hr
  obtain ⟨real, proves, reached, _, _, constants, passed⟩ := prem
  have frozen := (passed m reached (.refl m)).frozen.1 run.1.2.2 s st run.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := real
  obtain ⟨k, le, fit, nderef⟩ := start routes frame (reached.constantsHeld constants)
    (List.mem_of_getElem? hb) place root nonempty typed
  have all := follow law (proves m (Or.inr ⟨trivial, rfl⟩) s st f fn j run point _ (KeyVals.refl _)) last bounds variants parts typed
    frozen fit nderef (p.steps.length - k) (by omega)
  rw [Nat.add_sub_of_le le] at all
  have whole : p.take p.steps.length = p := by simp [RPlace.take]
  rw [whole] at all
  exact occupied last all (concretize_of_resolvePlace hs) hq

end Kernel
