module

public import Whitefoot.DescribeProof.WaysKept.Bridge
public import Whitefoot.DescribeProof.WaysKept.WindowEnds
public import Whitefoot.DescribeProof.ReferencesSelect.Leads
public import Whitefoot.OwnProofs.FitEdit
public import Whitefoot.OwnProofs.RowHeldFit

/-!
# The containers below a typed value (#2136)

The state follows a reference by steps of the setting's types, and chapter 7 types
a place by its cells. From a place both give one type, steps lead only to places
chapter 7 types too (`led_address`), and a value found there has the shape of its
type (`led_fits`). A window's words then number its slots (`window_shape`), so two
values of one storage with the same start select the same slot for an offset that
still holds a value (`container_stands`): a window by its shape, and an array,
which holds as many elements as it has slots, since none of its words changes.
-/

@[expose] public section


namespace Kernel.WaysKept

open DescribeProof.WaysKept (tagsAt_below tagsAt_here)
open DescribeProof.ReferencesSelect (tagsAt_owned)

variable {σ : StateSetting} {Ty : Type} {tc : TypeCells Ty} {placeTy : σ.Ty → Option Ty}

private theorem fit_open {t : Ty} (open_ : (tc.primitive t || tc.handle t) = false) {m : Nat} {a : Owned}
    (fit : fitsF tc m t a [] = true) : a.tag?.isSome = true := by
  obtain ⟨np, nh⟩ := Bool.or_eq_false_iff.mp open_
  cases m with
  | zero => simp [fitsF] at fit
  | succ m =>
    cases a with
    | agg heap n ps => rfl
    | _ => simp [fitsF, np, nh] at fit

/-- A storage that is no map and fits its type has a window's shape and its three
words. -/
theorem window_shape (law : LawfulCells tc) {t : Ty} {m : Nat} {a : Owned} (fit : fitsF tc m t a [] = true)
    (open_ : (tc.primitive t || tc.handle t) = false) (elem : (tc.elem t).isSome = true)
    (plain : tc.keyed t = false) :
    windowShaped tc t a = true ∧ ∃ h c l, a.wordAt Layout.head = some h ∧ a.wordAt Layout.cap = some c ∧
      a.wordAt Layout.len = some l := by
  obtain ⟨np, nh⟩ := Bool.or_eq_false_iff.mp open_
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp elem
  have number : ∀ {b s z}, tc.scalar tc.word (.int b s z) = true → b = 64 ∧ s = false ∧ 0 ≤ z ∧ z < 2 ^ 64 := by
    intro b s z scalar
    rw [law.word_scalar] at scalar
    obtain ⟨x, eq, range⟩ := Owned.isInt_iff.mp scalar
    cases eq
    exact ⟨rfl, rfl, by simpa [inRange] using range⟩
  cases m with
  | zero => simp [fitsF] at fit
  | succ m =>
    cases a with
    | agg heap tag ps =>
      simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, he, plain, pathsUnder, List.filterMap_nil] at fit
      obtain ⟨_, shaped, _, words⟩ := fit
      have shape : windowShaped tc t (.agg heap tag ps) = true := by simpa [windowShaped, pathsUnder] using shaped
      refine ⟨shape, ?_⟩
      obtain ⟨_, _, _, _, len, _, _, cap, _, _, head, _, _, _, _, eq⟩ := window_form shape
      cases eq
      simp only [wordsFit, Bool.and_eq_true] at words
      obtain ⟨rfl, rfl, l0, l1⟩ := number words.1.1
      obtain ⟨rfl, rfl, c0, c1⟩ := number words.1.2
      obtain ⟨rfl, rfl, h0, h1⟩ := number words.2
      refine ⟨head.toNat, cap.toNat, len.toNat, ?_, ?_, ?_⟩
      · show (if 0 ≤ head ∧ head < 2 ^ 64 then some head.toNat else none) = _
        rw [ite_eq_left ⟨h0, h1⟩]
      · show (if 0 ≤ cap ∧ cap < 2 ^ 64 then some cap.toNat else none) = _
        rw [ite_eq_left ⟨c0, c1⟩]
      · show (if 0 ≤ len ∧ len < 2 ^ 64 then some len.toNat else none) = _
        rw [ite_eq_left ⟨l0, l1⟩]
    | _ => simp [fitsF, np, nh] at fit

/-- An array that is no window holds as many elements as it has slots. -/
theorem full_words {t : Ty} {a : Owned} (shape : windowShaped tc t a = true) (window : tc.window t = false)
    (single : tc.segmented t = false) {c l : Nat} (cap : a.wordAt Layout.cap = some c)
    (len : a.wordAt Layout.len = some l) : a.at? [Layout.len] = a.at? [Layout.cap] := by
  obtain ⟨_, _, _, _, n, _, _, k, _, _, _, _, _, _, rest, rfl⟩ := window_form shape
  have after : afterSlots tc t n k rest = true := by
    unfold windowShaped windowShapedExcept at shape
    simp only [Bool.and_eq_true] at shape
    exact shape.1.2
  have same : n = k := by
    unfold afterSlots at after
    split at after
    · simpa [window, single] using after
    · simp [single] at after
    · cases after
  subst same
  obtain ⟨_, at1, _⟩ := word_read len
  obtain ⟨_, at2, _⟩ := word_read cap
  simp only [Layout.len, Layout.cap, Owned.at?, Parts.get?, Option.some.injEq, Owned.int.injEq] at at1 at2 ⊢
  obtain ⟨rfl, rfl, _⟩ := at1
  obtain ⟨rfl, rfl, _⟩ := at2
  simp

/-- **A container's lookup is the same at both ends**, or it is a window that
stands. Both values fit the type of the container and start at the same slot. -/
theorem container_stands (law : LawfulCells tc) (layout : WindowSteps σ tc placeTy) {el : σ.Ty} {V : Ty}
    (known : placeTy el = some V) (open_ : (tc.primitive V || tc.handle V) = false)
    (elem : (tc.elem V).isSome = true) (plain : tc.keyed V = false) {c d : Owned} {n n' : Nat}
    (left : fitsF tc n V c [] = true) (right : fitsF tc n' V d [] = true) {z : Int} {k : Nat}
    (selected : σ.slot el c z = some k)
    (count : (d.at? [Layout.slots]).map Owned.partCount = (c.at? [Layout.slots]).map Owned.partCount)
    (start : c.at? [Layout.head] = d.at? [Layout.head]) :
    (∀ path ∈ layoutPaths σ el c (.slot z), c.at? path = d.at? path) ∨
      WindowStands (σ := σ) tc placeTy el c d := by
  obtain ⟨before, h, m, l, head, cap, len⟩ := window_shape law left open_ elem plain
  obtain ⟨after, h', m', l', head', cap', len'⟩ := window_shape law right open_ elem plain
  cases window : tc.window V with
  | true =>
    exact .inr ⟨V, h, m, l, h', m', l', known, window, elem, before, after, ⟨head, cap, len⟩, ⟨head', cap', len'⟩,
      start⟩
  | false =>
    refine .inl fun path mem => ?_
    have single := layout.single el V c z k known selected
    have capacity := capacity_kept before after head cap len head' cap' len' count
    rcases List.mem_append.mp mem with word | word
    · rw [layout.len el c path (Option.mem_toList.mp word), full_words before window single cap len,
        full_words after window single cap' len']
      exact capacity
    · rcases layout.support el c z path word with rfl | rfl
      · exact capacity
      · exact start

/-- Steps from a typed place whose value fits lead to typed places. -/
theorem led_address (within : StepsWithin σ tc placeTy) (law : LawfulCells tc) {st : Store} {rt : Root → Option Ty}
    {q : Place} {U : Ty} (top : RowEdit.addressTy tc st rt q = some U) (fit : holdsFitExcept tc st U q [] = true)
    {tags : Path → Option Nat} {t el : σ.Ty} {path : Path} (way : TypeLeads σ tags t path el) :
    ∀ {b : Place} {s : Ty}, tags = tagsAt st b → placeTy t = some s → RowEdit.addressTy tc st rt b = some s →
      q.covers b = true → (∃ w, st.get? (b.below path) = some (.owned w)) →
      ∃ v, placeTy el = some v ∧ RowEdit.addressTy tc st rt (b.below path) = some v := by
  induction way with
  | nil tags ty =>
    intro b s _ known address _ _
    exact ⟨s, known, by simpa [Place.below] using address⟩
  | cons t p mid el step _ ih =>
    intro b s agree known address over there
    subst agree
    obtain ⟨v, next, open_, how⟩ := within _ _ _ _ _ known step
    have present : ∃ w, st.get? ((b.below t).below p) = some (.owned w) := by
      rw [RowLastBinding.below_below]
      exact there
    have one : RowEdit.route tc st b s t = some v := by
      rcases how with ⟨i, rfl, elem, part⟩ | ⟨k, rfl, elem⟩
      · obtain ⟨w, read⟩ := there
        obtain ⟨a, got⟩ := EntriesTyped.get_owned_of_below (l := [i] ++ p) (by simp) read
        obtain ⟨m, shape⟩ := FitEdit.fit_down law fit top address over got
        refine RowHeldFit.route_field got open_ elem (part a (fit_open open_ shape) ?_)
        rw [tagsAt_here]
        simp [tagAt, ownedAt, got]
      · exact RowHeldFit.route_slot open_ elem
    obtain ⟨u, last, found⟩ := ih (b := b.below t) (tagsAt_below st b t).symm next
      (RowHeldFit.addressTy_below address one) (ov_covers_trans over (ov_covers_below b t)) present
    exact ⟨u, last, by rwa [RowLastBinding.below_below] at found⟩

/-- A part steps lead to in a value that fits fits its own type. -/
theorem led_fits (within : StepsWithin σ tc placeTy) (law : LawfulCells tc) {t el : σ.Ty} {s : Ty} {a c : Owned}
    {path : Path} (way : TypeLeads σ (tagsIn a) t path el) (known : placeTy t = some s) {m : Nat}
    (fit : fitsF tc m s a [] = true) (found : a.at? path = some c) :
    ∃ v n, placeTy el = some v ∧ fitsF tc n v c [] = true := by
  let r : Root := .constant ""
  let st : Store := ({} : Store).setRoot r (some (.owned a))
  let b : Place := ⟨r, []⟩
  have here : st.get? b = some (.owned a) := Store.root?_setRoot_self _ _ _
  have top : RowEdit.addressTy tc st (fun _ => some s) b = some s := rfl
  have whole : holdsFitExcept tc st s b [] = true := FitEdit.fit_of_get here fit
  have there : st.get? (b.below path) = some (.owned c) := by
    rw [ov_get_path here, found]
    rfl
  have tags : tagsIn a = tagsAt st b := (tagsAt_owned (by unfold ownedAt; rw [here])).symm
  obtain ⟨v, last, address⟩ := led_address within law top whole way tags known top (ov_covers_refl b) ⟨c, there⟩
  obtain ⟨n, shape⟩ := FitEdit.fit_down law whole top address (ov_covers_below b path) there
  exact ⟨v, n, last, shape⟩

end Kernel.WaysKept
