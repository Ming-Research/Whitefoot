import Whitefoot.StateRows
import Whitefoot.StateProof.Writes.Observations
import Whitefoot.DescribeProof.ClauseReads.Shape
import Whitefoot.StateProof.CallWrites.Places

/-!
# The two layouts select one place

Chapter 9 finds the places of a path of a function's row by its type cells
(`selStep`). The states find those of the same path by the setting's fields,
elements and slots (`observePath`). This file proves that the places are the
same ones, in any store and from any place: where chapter 9's steps meet their
bounds and shapes, the parts the state lists are the places chapter 9 selects,
and everything else it lists is support (`region_places`).

Nothing about the two gives this by itself, since the cells of the views and
the setting are separate inputs of a reading. `RegionAlike` is what has to agree:
each step is of a type both know, and a type with elements has its slots at the
same numbers. It speaks of values and types, not of an execution.
-/

namespace Kernel
namespace StateProof
namespace PlacesAgree

open Writes CallWrites

variable {σ : StateSetting} {T : Type}

/-! ## What has to agree -/

/-- The number a part of a value holds, as `wordAt` reads it in the store. -/
def wordIn (a : Owned) (i : Nat) : Option Nat :=
  match a.at? [i] with
  | some (.int _ _ n) => some n.toNat
  | _ => none

/-- The state's type `t`, with the elements `u`, has the slots of chapter 9's
type `b`: they lie in the part `Layout.slots`, each offset below the length of a
value of the type is at the slot `b`'s cell gives, and a slot that holds
anything holds an element. The setting's own cells, by which a row's page,
segment or window part is read (`RowRegion.Selects`), are `b`'s at `t`. -/
structure ElementsAlike (σ : StateSetting) (tc : TypeCells T) (b : T) (t u : σ.Ty) : Prop where
  element : σ.element t = some u
  sequence : σ.slotsPath t = [Layout.slots]
  slot : tc.segmented b = false → ∀ (a : Owned) (n h c : Nat), σ.typed a t = true → wordIn a Layout.len = some n →
    wordIn a Layout.head = some h → wordIn a Layout.cap = some c →
    ∀ k < n, σ.slot t a k = some ((tc.subscript b).slot h c k)
  filled : ∀ (a x : Owned) (k : Nat), σ.typed a t = true → a.at? (Layout.slotPath k) = some x → σ.typed x u = true
  cells : ∀ tc', σ.rangeCells = some tc' → (tc'.subscript t).slot = (tc.subscript b).slot ∧
    tc'.pageSize t = tc.pageSize b ∧ tc'.segmentExtent t = tc.segmentExtent b

/-- One step of a path below a value, from the state's type `t` to `u`; `pos`
says which symbol of chapter 9's stands for a position's name. -/
inductive StepAlike (σ : StateSetting) (tc : TypeCells T) (pos : String → Sym → Prop) :
    σ.Ty → SStep → StepR T → σ.Ty → Prop
  | field {t u : σ.Ty} {f : String} {i : Nat} : σ.field t f = some (i, u) →
      StepAlike σ tc pos t (.field f) (.field i) u
  | payload {t u : σ.Ty} {vn f : String} {vs : List String} {v i : Nat} : σ.variants t = some vs →
      indexIn vn vs = some v → σ.payloadField t vn f = some (i, u) →
      StepAlike σ tc pos t (.payload vn f) (.payload v i) u
  | index {t u : σ.Ty} {x : String} {b : T} {s : Sym} : pos x s → tc.segmented b = false →
      ElementsAlike σ tc b t u → StepAlike σ tc pos t (.index x) (.index b s) u

/-- The steps of a path below a value. -/
inductive PathAlike (σ : StateSetting) (tc : TypeCells T) (pos : String → Sym → Prop) :
    σ.Ty → SPath → List (StepR T) → σ.Ty → Prop
  | nil (t : σ.Ty) : PathAlike σ tc pos t [] [] t
  | cons {t u w : σ.Ty} {s : SStep} {r : StepR T} {path : SPath} {steps : List (StepR T)} :
      StepAlike σ tc pos t s r u → PathAlike σ tc pos u path steps w →
      PathAlike σ tc pos t (s :: path) (r :: steps) w

/-- What a row's entry selects at its end, from a value of the state's type
`t`. -/
inductive SelectionAlike (σ : StateSetting) (tc : TypeCells T) (pos : String → Sym → Prop) (t : σ.Ty) :
    SRowSelection → List (StepR T) → Prop
  | whole : SelectionAlike σ tc pos t .whole []
  | measure {m : String} {k : Nat} : (∀ a, σ.measurePath t a m = some [k]) →
      SelectionAlike σ tc pos t (.measure m) [.measure k]
  | interval {lo hi : String} {b : T} {u : σ.Ty} {l h : Sym} : pos lo l → pos hi h → tc.segmented b = false →
      ElementsAlike σ tc b t u → SelectionAlike σ tc pos t (.interval lo hi) [.range b l h]
  | page {x : String} {b : T} {u : σ.Ty} {s : Sym} : pos x s → ElementsAlike σ tc b t u →
      SelectionAlike σ tc pos t (.page x) [.page b s]
  | segment {x : String} {b : T} {u : σ.Ty} {s : Sym} : pos x s → ElementsAlike σ tc b t u →
      SelectionAlike σ tc pos t (.segment x) [.segment b s]
  | window {b : T} {u : σ.Ty} {w : WinPart} : ElementsAlike σ tc b t u →
      SelectionAlike σ tc pos t (.window (partWord w)) [.part b w]

/-- A row's entry as the states and as chapter 9 read it, below a value of the
state's type `t`. Where the entry ends in a group of elements, nothing goes on
below them. -/
def RegionAlike (σ : StateSetting) (tc : TypeCells T) (pos : String → Sym → Prop) (t : σ.Ty) (r : RowRegion)
    (steps : List (StepR T)) : Prop :=
  ∃ front back base, steps = front ++ back ∧ PathAlike σ tc pos t (r.path ++ r.suffix) front base ∧
    SelectionAlike σ tc pos base r.selection back ∧ (r.selection = .whole ∨ r.suffix = [])

/-- An entry through a reference to a range, as the states and as chapter 9 read
it: the whole range, a part of it by its ends, or what goes on from one of its
elements. The slots of the storage the range was taken of have no say. -/
inductive RunAlike (σ : StateSetting) (tc : TypeCells T) (pos : String → Sym → Prop) (t : σ.Ty) :
    RowRegion → List (StepR T) → Prop
  | whole : RunAlike σ tc pos t ⟨[], .whole, []⟩ []
  | interval {lo hi : String} {b : T} {l h : Sym} : pos lo l → pos hi h →
      RunAlike σ tc pos t ⟨[], .interval lo hi, []⟩ [.range b l h]
  | element {r : RowRegion} {x : String} {rest : SPath} {b : T} {s : Sym} {u v : σ.Ty} {front back : List (StepR T)} :
      r.path ++ r.suffix = .index x :: rest → (r.selection = .whole ∨ r.suffix = []) → σ.element t = some u →
      pos x s → PathAlike σ tc pos u rest front v → SelectionAlike σ tc pos v r.selection back →
      RunAlike σ tc pos t r (.index b s :: (front ++ back))

/-! ## The store and a value in it -/

theorem below_twice (p : Place) (q r : Path) : (p.below q).below r = p.below (q ++ r) := by
  unfold Place.below
  simp only [List.append_assoc]

/-- What a place below one that holds a value holds. -/
theorem owned_below {st : Store} {p : Place} {a : Owned} (h : ownedAt st p = some a) (q : Path) :
    ownedAt st (p.below q) = a.at? q := by
  have e := ownedAt_suffix st p q
  rw [h] at e
  exact e

theorem held_of_owned {st : Store} {p : Place} {a : Owned} (h : ownedAt st p = some a) :
    st.get? p = some (.owned a) := by
  unfold ownedAt at h
  split at h
  · next e =>
    cases h
    exact e
  · cases h

theorem wordAt_eq {st : Store} {p : Place} {a : Owned} (h : ownedAt st p = some a) (i : Nat) :
    wordAt st p i = wordIn a i := by
  have e := owned_below h [i]
  unfold wordAt wordIn
  rw [← e]
  unfold ownedAt
  cases st.get? (p.below [i]) with
  | none => rfl
  | some x =>
    cases x with
    | owned w => cases w <;> rfl
    | _ => rfl

/-- The words the descriptor of a value gives. -/
theorem words_of {st : Store} {p : Place} {a : Owned} {n h c : Nat} (ha : ownedAt st p = some a)
    (hd : descriptor st p = some (n, h, c)) :
    wordIn a Layout.len = some n ∧ wordIn a Layout.head = some h ∧ wordIn a Layout.cap = some c := by
  unfold descriptor at hd
  rw [wordAt_eq ha, wordAt_eq ha, wordAt_eq ha] at hd
  split at hd
  · next hn hh hc =>
    cases hd
    exact ⟨hn, hh, hc⟩
  · cases hd

/-- A step that counts slots by the length meets a descriptor. -/
theorem words_shaped {tc : TypeCells T} {b : T} {st : Store} {p : Place} {a : Owned} (ha : ownedAt st p = some a)
    (h : (Sel.one p).lenShaped tc st b = true) :
    ∃ n h c, descriptor st p = some (n, h, c) ∧ wordIn a Layout.len = some n ∧ wordIn a Layout.head = some h ∧
      wordIn a Layout.cap = some c := by
  have h' : (!tc.segmented b && (descriptor st p).any fun (n, _, c) => decide (n ≤ c)) = true := h
  obtain ⟨⟨n, k, c⟩, hd, _⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 h').2
  exact ⟨n, k, c, hd, words_of ha hd⟩

theorem slot_path {tc : TypeCells T} {b : T} {t u : σ.Ty} (alike : ElementsAlike σ tc b t u) (k : Nat) :
    σ.toRelSetting.slotPath t k = Layout.slotPath k := by
  unfold RelSetting.slotPath
  rw [alike.sequence]
  rfl

/-! ## Support -/

/-- A part that is only support, and that no reading of a row refuses. -/
def Supports (x : ObservedPart) : Prop := x.support = true ∧ x.typed = true ∧ x.backed = true

theorem supports_absent (base : Path) : Supports (absentPart base) := ⟨rfl, rfl, rfl⟩

theorem supports_marked (base : Path) (n : Option Int) : Supports { absentPart base with number := n } :=
  ⟨rfl, rfl, rfl⟩

theorem supports_words (base : Path) (ty : σ.Ty) (a : Owned) (q : LayoutQuery) :
    ∀ x ∈ layoutWords σ false base ty (some a) q, Supports x := by
  intro x hx
  rw [layoutWords_list] at hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, rfl, rfl⟩

theorem supports_slotWords (base : Path) (ty : σ.Ty) (a : Owned) (z : Int) :
    ∀ x ∈ slotWords σ base ty a z, Supports x := by
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, rfl, rfl⟩

/-- The list `L` is `R` with support among it: the parts that are no support are
`R`'s, in order. -/
def ListsParts (L : List ObservedPart) (paths : List Path) : Prop :=
  (∀ x ∈ L, x.typed = true ∧ x.backed = true) ∧ (L.filter fun x => !x.support).map (·.path) = paths

theorem ListsParts.support {S L : List ObservedPart} {paths : List Path} (hs : ∀ x ∈ S, Supports x)
    (h : ListsParts L paths) : ListsParts (S ++ L) paths := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact (hs x hx).2
    · exact h.1 x hx
  · have none_ : S.filter (fun x => !x.support) = [] :=
      List.filter_eq_nil_iff.2 fun x hx => by simp [(hs x hx).1]
    rw [List.filter_append, none_, List.nil_append]
    exact h.2

theorem ListsParts.cons {x : ObservedPart} {L : List ObservedPart} {paths : List Path} (hs : Supports x)
    (h : ListsParts L paths) : ListsParts (x :: L) paths :=
  ListsParts.support (S := [x]) (fun y hy => by rw [List.mem_singleton.1 hy]; exact hs) h

/-- The parts of several lists, one after another. -/
theorem ListsParts.flatMap {α : Type} {f : α → List ObservedPart} {g : α → Path} :
    ∀ {ks : List α}, (∀ k ∈ ks, ListsParts (f k) [g k]) → ListsParts (ks.flatMap f) (ks.map g)
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | k :: ks, h => by
    have here := h k List.mem_cons_self
    have rest := ListsParts.flatMap (ks := ks) fun j hj => h j (List.mem_cons_of_mem k hj)
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [List.flatMap_cons] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact here.1 x hx
      · exact rest.1 x hx
    · have e : (((k :: ks).flatMap f).filter fun x => !x.support).map (·.path) = [g k] ++ ks.map g := by
        rw [List.flatMap_cons, List.filter_append, List.map_append, here.2, rest.2]
      exact e

/-- A whole value, or none, of its type. -/
theorem lists_whole (laws : StateLaws σ) (i : String → Option Int) (base : Path) (t : σ.Ty) (w : Option Owned)
    (typed : ∀ a, w = some a → σ.typed a t = true) : ListsParts (observePath σ i [] base t w false) [base] := by
  rw [observe_nil]
  refine ⟨fun x hx => ?_, rfl⟩
  rw [List.mem_singleton.1 hx]
  refine ⟨?_, rfl⟩
  cases w with
  | none => rfl
  | some a => exact typedHeld_of_typed laws (typed a rfl)

/-! ## One path -/

section Walk

variable {tc : TypeCells T} {pos : String → Sym → Prop} {val : Valuation} {st : Store} {idx : String → Option Int}

/-- The observation a step of a path makes, its position read by `idx`. -/
def stepSeen (idx : String → Option Int) : SStep → ObservationStep
  | .field f => .field f
  | .payload v f => .payload v f
  | .index x => ((idx x).map ObservationStep.index).getD .missing

/-- The selection the steps lead to, from another. -/
def walkFrom (tc : TypeCells T) (val : Valuation) (st : Store) (x : Option Sel) (steps : List (StepR T)) :
    Option Sel :=
  steps.foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) x

theorem walk_none : ∀ steps : List (StepR T), walkFrom tc val st none steps = none
  | [] => rfl
  | _ :: steps => walk_none steps

theorem walk_cons (x : Sel) (s : StepR T) (steps : List (StepR T)) :
    walkFrom tc val st (some x) (s :: steps) = walkFrom tc val st (selStep tc val st x s) steps := rfl

/-- One step: chapter 9 takes one place to one place, and the state goes on
below the same part after some support. -/
theorem step_place (laws : StateLaws σ) (named : ∀ x s, pos x s → idx x = some ((val s : Nat) : Int))
    {t u : σ.Ty} {s : SStep} {r : StepR T} (alike : StepAlike σ tc pos t s r u) {p : Place} {a : Owned}
    (ha : ownedAt st p = some a) (ht : σ.typed a t = true) {x : Sel}
    (bound : (Sel.one p).stepBound tc val st r = true) (shaped : (Sel.one p).stepShaped tc val st r = true)
    (hx : selStep tc val st (.one p) r = some x)
    (variant : ∀ v i, r = .payload v i → a.tag? = some v) :
    ∃ q b, x = .one (p.below q) ∧ a.at? q = some b ∧ σ.typed b u = true ∧
      ∀ (base : Path) (rest : ObservationPath), ∃ S, (∀ y ∈ S, Supports y) ∧
        observePath σ idx (stepSeen idx s :: rest) base t (some a) false =
          S ++ observePath σ idx rest (base ++ q) u (some b) false := by
  cases alike with
  | @field _ f i hf =>
    have part : ObservationStep.part σ a t (.field f) = some ([i], u) := by
      simp only [ObservationStep.part, hf, Option.map_some]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (laws.part_present t u a _ _ ht part)
    have hx' : some (Sel.one (p.below [i])) = some x := hx
    refine ⟨[i], b, (Option.some.inj hx').symm, hb, ?_, fun base rest => ⟨[], fun _ h => absurd h List.not_mem_nil, ?_⟩⟩
    · exact laws.parts (fun _ => none) a t [.field f] [i] u b ht (by simp [walkPath, hf, hb]) hb
    · show observePath σ idx (.field f :: rest) base t (some a) false = _
      rw [observe_field idx f rest base t u i (some a) hf, List.nil_append]
      simp only [Option.isSome_some, ↓reduceIte, Option.bind_some, hb]
  | @payload _ vn f vs v i hv hn hf =>
    have tag := variant v i rfl
    have tagged : (a.tag?.isSome && indexIn vn vs == a.tag?) = true := by
      rw [tag, hn]
      simp
    have part : ObservationStep.part σ a t (.payload vn f) = some ([i], u) := by
      simp only [ObservationStep.part, hv, hf, tagged, ↓reduceIte]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (laws.part_present t u a _ _ ht part)
    have hx' : some (Sel.one (p.below [i])) = some x := hx
    refine ⟨[i], b, (Option.some.inj hx').symm, hb, ?_, fun base rest =>
      ⟨[{ absentPart base with number := a.tag?.map Int.ofNat }], fun y hy => ?_, ?_⟩⟩
    · exact laws.parts (fun _ => none) a t [.payload vn f] [i] u b ht
        (by simp only [walkPath, hv, hf, tagged, hb, ite_true, Option.map_some]) hb
    · rw [List.mem_singleton.1 hy]
      exact supports_marked base _
    · show observePath σ idx (.payload vn f :: rest) base t (some a) false = _
      rw [observe_payload idx vn f rest base t u i vs (some a) hv hf]
      simp only [Option.bind_some, tagged, ↓reduceIte, hb, List.singleton_append]
  | @index _ y b s hs plain he =>
    have shown : stepSeen idx (.index y) = .index ((val s : Nat) : Int) := by
      simp only [stepSeen, named y s hs, Option.map_some, Option.getD_some]
    obtain ⟨n, h, c, hd, wn, wh, wc⟩ :=
      words_shaped ha (show (Sel.one p).lenShaped tc st b = true from shaped)
    have inside : val s < n := by
      have bound' : (wordAt st p Layout.len).any (fun n => decide (val s < n)) = true := bound
      rw [wordAt_eq ha, wn] at bound'
      exact of_decide_eq_true bound'
    have slot := he.slot plain a n h c ht wn wh wc (val s) inside
    have sel : some (Sel.one (p.below (Layout.slotPath ((tc.subscript b).slot h c (val s))))) = some x := by
      rw [← hx]
      simp only [selStep, hd, Option.bind_some]
      rfl
    have part : ObservationStep.part σ a t (.index ((val s : Nat) : Int)) =
        some (Layout.slotPath ((tc.subscript b).slot h c (val s)), u) := by
      simp only [ObservationStep.part, he.element, slot, slot_path he]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (laws.part_present t u a _ _ ht part)
    refine ⟨_, w, (Option.some.inj sel).symm, hw, he.filled a w _ ht hw, fun base rest =>
      ⟨slotWords σ base t a (val s : Nat) ++
        [{ absentPart base with number := some (Int.ofNat ((tc.subscript b).slot h c (val s))) }], fun y hy => ?_, ?_⟩⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact supports_slotWords base t a _ y hy
      · rw [List.mem_singleton.1 hy]
        exact supports_marked base _
    · rw [shown, observe_index idx _ rest base t u a he.element, slot]
      simp only [slot_path he, hw, List.append_assoc, List.singleton_append]

/-- Whether the value at a selection holds the variant a payload step is taken
of, as chapter 7 asks of a place an access names (`Query.variant`). -/
def variantHeld (st : Store) : Sel → StepR T → Prop
  | .one p, .payload v _ => ∃ a, ownedAt st p = some a ∧ a.tag? = some v
  | _, _ => True

/-- Each payload step of a walk is taken of a value that holds its variant. -/
def VariantsHeld (tc : TypeCells T) (val : Valuation) (st : Store) : Sel → List (StepR T) → Prop
  | _, [] => True
  | x, s :: steps => variantHeld st x s ∧ ∀ y, selStep tc val st x s = some y → VariantsHeld tc val st y steps

/-- A path of steps below a value: chapter 9 comes to one place below it, and
the state goes on from the same part after some support. -/
theorem path_place [DecidableEq T] (laws : StateLaws σ)
    (named : ∀ x s, pos x s → idx x = some ((val s : Nat) : Int)) :
    ∀ {t u : σ.Ty} {path : SPath} {front : List (StepR T)}, PathAlike σ tc pos t path front u →
    ∀ {p : Place} {a : Owned} {back : List (StepR T)}, ownedAt st p = some a → σ.typed a t = true →
      stepsHeld tc val st (.one p) (front ++ back) = true → VariantsHeld tc val st (.one p) (front ++ back) →
      ∀ {X : Sel}, walkFrom tc val st (some (.one p)) (front ++ back) = some X →
      ∃ q b, a.at? q = some b ∧ σ.typed b u = true ∧
        walkFrom tc val st (some (.one (p.below q))) back = some X ∧
        stepsHeld tc val st (.one (p.below q)) back = true ∧
        ∀ (base : Path) (rest : ObservationPath), ∃ S, (∀ y ∈ S, Supports y) ∧
          observePath σ idx (path.map (stepSeen idx) ++ rest) base t (some a) false =
            S ++ observePath σ idx rest (base ++ q) u (some b) false := by
  intro t u path front alike
  induction alike with
  | nil t =>
    intro p a back _ ht held _ X hX
    have here : p.below [] = p := by
      unfold Place.below
      rw [List.append_nil]
    refine ⟨[], a, by simp [Owned.at?], ht, ?_, ?_, fun base rest => ⟨[], fun _ h => absurd h List.not_mem_nil, ?_⟩⟩
    · rw [here]
      exact hX
    · rw [here]
      exact held
    · simp only [List.map_nil, List.nil_append, List.append_nil]
  | @cons t m u s r path steps first _ ih =>
    intro p a back ha ht held variants X hX
    rw [List.cons_append] at held variants hX
    rw [walk_cons] at hX
    simp only [stepsHeld, Bool.and_eq_true] at held
    obtain ⟨⟨bound, shaped⟩, held⟩ := held
    obtain ⟨holds, onward⟩ : variantHeld st (.one p) r ∧
        ∀ y, selStep tc val st (.one p) r = some y → VariantsHeld tc val st y (steps ++ back) := variants
    cases hx : selStep tc val st (.one p) r with
    | none =>
      rw [hx, walk_none] at hX
      cases hX
    | some x =>
      rw [hx] at hX held
      obtain ⟨q1, b1, rfl, hb1, ht1, seen1⟩ := step_place laws named first ha ht bound shaped hx fun v i e => by
        rw [e] at holds
        obtain ⟨b, hb, tag⟩ : ∃ b, ownedAt st p = some b ∧ b.tag? = some v := holds
        rw [ha] at hb
        cases hb
        exact tag
      have below : ownedAt st (p.below q1) = some b1 := (owned_below ha q1).trans hb1
      obtain ⟨q2, b2, hb2, ht2, walked, held2, seen2⟩ := ih below ht1 held (onward _ hx) hX
      rw [below_twice] at walked held2
      refine ⟨q1 ++ q2, b2, ?_, ht2, walked, held2, fun base rest => ?_⟩
      · rw [rel_at?_append, hb1]
        exact hb2
      · obtain ⟨S1, hS1, e1⟩ := seen1 base (path.map (stepSeen idx) ++ rest)
        obtain ⟨S2, hS2, e2⟩ := seen2 (base ++ q1) rest
        refine ⟨S1 ++ S2, fun y hy => ?_, ?_⟩
        · rcases List.mem_append.1 hy with hy | hy
          · exact hS1 y hy
          · exact hS2 y hy
        · rw [List.map_cons, List.cons_append, e1, e2]
          simp only [List.append_assoc]

/-! ## What an entry selects at its end -/

/-- What an entry's selection observes. -/
def endSeen : SRowSelection → ObservationPath
  | .whole => []
  | .measure m => [.measure m]
  | sel => [.group sel]

/-- The parts a row's selector of slots lists, where each slot that holds
anything holds an element, and the places of the same slots. -/
theorem slots_chosen (laws : StateLaws σ) {b : T} {t u : σ.Ty} (he : ElementsAlike σ tc b t u) {a : Owned}
    (ht : σ.typed a t = true) (p : Place) (sel : SRowSelection) (hs : ∀ lo hi, sel ≠ .interval lo hi) {h c : Nat}
    {offs : List Nat} (slots : σ.rowSlots t a sel idx = some (offs.map ((tc.subscript b).slot h c))) :
    ∃ qs : List Path, (Sel.elems p.run (slotPlaces (tc.subscript b) p h c offs)).places = qs.map p.below ∧
      ∀ base, ListsParts (observePath σ idx [.group sel] base t (some a) false) (qs.map (base ++ ·)) := by
  refine ⟨offs.map fun k => Layout.slotPath ((tc.subscript b).slot h c k), ?_, fun base => ?_⟩
  · simp only [Sel.places, slotPlaces, List.map_map, Function.comp_def]
  · have e : (offs.map fun k => Layout.slotPath ((tc.subscript b).slot h c k)).map (base ++ ·) =
        (offs.map ((tc.subscript b).slot h c)).map fun k => base ++ Layout.slotPath k := by
      simp only [List.map_map, Function.comp_def]
    rw [e, observe_group idx sel [] base t a hs, slots]
    refine ListsParts.support (supports_words base t a _) (ListsParts.cons (supports_absent base) ?_)
    refine ListsParts.flatMap fun k _ => ?_
    rw [stored_whole idx [] base t u a k he.element, slot_path he]
    exact ListsParts.cons (supports_marked base _)
      (lists_whole laws idx _ u _ fun x hx => he.filled a x k ht hx)

theorem interval_offsets (named : ∀ x s, pos x s → idx x = some ((val s : Nat) : Int)) {lo hi : String} {l h : Sym}
    (hl : pos lo l) (hh : pos hi h) (order : val l ≤ val h) :
    intervalOffsets idx lo hi = some (List.range' (val l) (val h - val l)) := by
  have t1 : ((val l : Nat) : Int).toNat = val l := by omega
  have t2 : (((val h : Nat) : Int) - ((val l : Nat) : Int)).toNat = val h - val l := by omega
  unfold intervalOffsets
  rw [named lo l hl, named hi h hh]
  show (if 0 ≤ ((val l : Nat) : Int) ∧ ((val l : Nat) : Int) ≤ ((val h : Nat) : Int) then
    some (List.range' ((val l : Nat) : Int).toNat (((val h : Nat) : Int) - ((val l : Nat) : Int)).toNat) else none) = _
  rw [ite_eq_left ⟨by omega, by omega⟩, t1, t2]

theorem offsets_range (lo hi : Nat) : offsets lo hi = List.range' lo (hi - lo) := by
  rw [offsets, List.range'_eq_map_range]
  exact List.map_congr_left fun k _ => Nat.add_comm k lo

/-- The slots a row's selection has in a value are those of chapter 9's type,
where the setting's cells are that type's. -/
theorem given_slots {tc' : TypeCells σ.Ty} {b : T} {t : σ.Ty} {sel : SRowSelection}
    {offs : Owned → Nat → Nat → List Nat} (same : (tc'.subscript t).slot = (tc.subscript b).slot)
    (given : SlotsGiven σ tc' t sel idx offs) {a : Owned} (ht : σ.typed a t = true) {n h c : Nat}
    (wn : wordIn a Layout.len = some n) (wh : wordIn a Layout.head = some h) (wc : wordIn a Layout.cap = some c) :
    σ.rowSlots t a sel idx = some ((offs a n c).map ((tc.subscript b).slot h c)) := by
  obtain ⟨_, _, _, en, eh, ec, e⟩ := given a ht
  have word : ∀ {i k : Nat}, a.at? [i] = some (.int 64 false k) → wordIn a i = some k := by
    intro i k hk
    unfold wordIn
    rw [hk]
    rfl
  cases (word en).symm.trans wn
  cases (word eh).symm.trans wh
  cases (word ec).symm.trans wc
  rw [e, same]

theorem partWord_read {w v : WinPart} (h : windowPart? (partWord w) = some v) : w = v := by
  cases w <;> exact Option.some.inj h

/-- What an entry selects at its end: the parts the state lists there are the
places chapter 9 selects. -/
theorem end_places [DecidableEq T] (laws : StateLaws σ)
    (named : ∀ x s, pos x s → idx x = some ((val s : Nat) : Int)) {t : σ.Ty} {sel : SRowSelection}
    {back : List (StepR T)} (alike : SelectionAlike σ tc pos t sel back) (selects : sel.SelectsAt σ t) {p : Place}
    {a : Owned} (ha : ownedAt st p = some a) (ht : σ.typed a t = true)
    (held : stepsHeld tc val st (.one p) back = true) {X : Sel}
    (hX : walkFrom tc val st (some (.one p)) back = some X) :
    ∃ qs : List Path, X.places = qs.map p.below ∧
      ∀ base, ListsParts (observePath σ idx (endSeen sel) base t (some a) false) (qs.map (base ++ ·)) := by
  have first : ∀ {r : StepR T}, back = [r] → (Sel.one p).stepBound tc val st r = true ∧
      (Sel.one p).stepShaped tc val st r = true ∧ selStep tc val st (.one p) r = some X := by
    intro r e
    rw [e] at held hX
    simp only [stepsHeld, Bool.and_eq_true] at held
    exact ⟨held.1.1, held.1.2, hX⟩
  cases alike with
  | whole =>
    cases (hX : some (Sel.one p) = some X)
    refine ⟨[[]], ?_, fun base => ?_⟩
    · simp only [Sel.places, List.map_cons, List.map_nil, Place.below, List.append_nil]
    · simp only [List.map_cons, List.map_nil, List.append_nil]
      exact lists_whole laws idx base t (some a) fun x hx => by
        cases hx
        exact ht
  | @measure m k hm =>
    cases (hX : some (Sel.one (p.below [k])) = some X)
    refine ⟨[[k]], rfl, fun base => ?_⟩
    show ListsParts (observePath σ idx [.measure m] base t (some a) false) [base ++ [k]]
    rw [observe_measure idx m [] base t a, hm a]
    refine ListsParts.support (supports_words base t a _) ⟨fun x hx => ?_, rfl⟩
    rw [List.mem_singleton.1 hx]
    exact ⟨rfl, rfl⟩
  | @interval lo hi b u l h hl hh plain he =>
    obtain ⟨bound, shaped, hx⟩ := first rfl
    have shaped' : ((Sel.one p).lenShaped tc st b && decide (val l ≤ val h)) = true := shaped
    obtain ⟨shape, order⟩ := Bool.and_eq_true_iff.1 shaped'
    have order := of_decide_eq_true order
    obtain ⟨n, k, c, hd, wn, wh, wc⟩ := words_shaped ha shape
    have inside : val h ≤ n := by
      have bound' : (wordAt st p Layout.len).any (fun n => decide (val h ≤ n)) = true := bound
      rw [wordAt_eq ha, wn] at bound'
      exact of_decide_eq_true bound'
    have sel : some (Sel.elems p.run (slotPlaces (tc.subscript b) p k c (offsets (val l) (val h)))) = some X := by
      rw [← hx]
      simp only [selStep, hd, Option.map_some]
    cases sel
    refine ⟨(offsets (val l) (val h)).map fun j => Layout.slotPath ((tc.subscript b).slot k c j), ?_, fun base => ?_⟩
    · simp only [Sel.places, slotPlaces, List.map_map, Function.comp_def]
    · show ListsParts (observePath σ idx [.group (.interval lo hi)] base t (some a) false) _
      rw [observe_interval, interval_offsets named hl hh order, List.map_map, offsets_range]
      refine ListsParts.cons (supports_absent base) (ListsParts.flatMap fun j hj => ?_)
      have below : j < n := by
        have := List.mem_range'_1.1 hj
        omega
      have slot : σ.slot t a (Int.ofNat j) = some ((tc.subscript b).slot k c j) :=
        he.slot plain a n k c ht wn wh wc j below
      rw [observe_index idx _ [] base t u a he.element, slot]
      refine ListsParts.support (supports_slotWords base t a _) (ListsParts.cons (supports_marked base _) ?_)
      rw [slot_path he]
      exact lists_whole laws idx _ u _ fun x hx => he.filled a x _ ht hx
  | @page x b u s hs he =>
    obtain ⟨_, shaped, hx⟩ := first rfl
    have shaped' : ((Sel.one p).lenShaped tc st b && decide (0 < tc.pageSize b)) = true := shaped
    obtain ⟨n, k, c, hd, wn, wh, wc⟩ := words_shaped ha (Bool.and_eq_true_iff.1 shaped').1
    have sel : some (Sel.elems p.run (slotPlaces (tc.subscript b) p k c
        (offsets (val s * tc.pageSize b) (min ((val s + 1) * tc.pageSize b) n)))) = some X := by
      rw [← hx]
      simp only [selStep, hd, Option.map_some]
    cases sel
    obtain ⟨tc', cells, _, _, given⟩ := selects
    obtain ⟨same, size, _⟩ := he.cells tc' cells
    have slots := given_slots same (given idx (val s) (named x s hs)) ht wn wh wc
    rw [size] at slots
    exact slots_chosen laws he ht p (.page x) (fun _ _ e => by cases e) slots
  | @segment x b u s hs he =>
    obtain ⟨_, _, hx⟩ := first rfl
    have got := held_of_owned ha
    cases hd : descriptor st p with
    | none =>
      simp only [selStep, got, hd] at hx
      cases hx
    | some d =>
      obtain ⟨n, k, c⟩ := d
      obtain ⟨wn, wh, wc⟩ := words_of ha hd
      cases extent : tc.segmentExtent b a (val s) with
      | none =>
        simp only [selStep, got, hd, extent, Option.map_none] at hx
        cases hx
      | some e =>
        have sel : some (Sel.elems p.run (slotPlaces (tc.subscript b) p k c (offsets e.1 e.2))) = some X := by
          rw [← hx]
          simp only [selStep, got, hd, extent, Option.map_some]
        cases sel
        obtain ⟨tc', cells, _, given⟩ := selects
        obtain ⟨same, _, ext⟩ := he.cells tc' cells
        have slots := given_slots same (given idx (val s) (named x s hs)) ht wn wh wc
        simp only [ext, extent, Option.map_some, Option.getD_some] at slots
        exact slots_chosen laws he ht p (.segment x) (fun _ _ e => by cases e) slots
  | @window b u w he =>
    obtain ⟨_, shaped, hx⟩ := first rfl
    obtain ⟨n, k, c, hd, wn, wh, wc⟩ := words_shaped ha (show (Sel.one p).lenShaped tc st b = true from shaped)
    have sel : some (Sel.elems p.run (slotPlaces (tc.subscript b) p k c (partOffsets w n c))) = some X := by
      rw [← hx]
      simp only [selStep, hd, Option.map_some]
    cases sel
    obtain ⟨tc', part, cells, _, _, _, read, given⟩ := selects
    cases partWord_read read
    exact slots_chosen laws he ht p (.window (partWord w)) (fun _ _ e => by cases e)
      (given_slots (he.cells tc' cells).1 (given idx) ht wn wh wc)

/-- An entry below a value: the parts the state lists are the places chapter 9
selects. -/
theorem entry_places [DecidableEq T] (laws : StateLaws σ)
    (named : ∀ x s, pos x s → idx x = some ((val s : Nat) : Int)) {t v : σ.Ty} {path : SPath} {sel : SRowSelection}
    {front back : List (StepR T)} (walk : PathAlike σ tc pos t path front v)
    (alike : SelectionAlike σ tc pos v sel back) (selects : sel.SelectsAt σ v) {p : Place} {a : Owned}
    (ha : ownedAt st p = some a) (ht : σ.typed a t = true)
    (held : stepsHeld tc val st (.one p) (front ++ back) = true)
    (variants : VariantsHeld tc val st (.one p) (front ++ back)) {X : Sel}
    (hX : walkFrom tc val st (some (.one p)) (front ++ back) = some X) :
    ∃ qs : List Path, X.places = qs.map p.below ∧ ∀ base, ListsParts
      (observePath σ idx (path.map (stepSeen idx) ++ endSeen sel) base t (some a) false) (qs.map (base ++ ·)) := by
  obtain ⟨q, b, hb, tb, walked, held', seen⟩ := path_place (idx := idx) laws named walk ha ht held variants hX
  obtain ⟨qs, places, lists⟩ :=
    end_places (idx := idx) laws named alike selects ((owned_below ha q).trans hb) tb held' walked
  refine ⟨qs.map (q ++ ·), ?_, fun base => ?_⟩
  · rw [places, List.map_map]
    exact List.map_congr_left fun x _ => below_twice p q x
  · obtain ⟨S, hS, e⟩ := seen base (endSeen sel)
    have paths : (qs.map (q ++ ·)).map (base ++ ·) = qs.map ((base ++ q) ++ ·) := by
      simp only [List.map_map, Function.comp_def, List.append_assoc]
    rw [e, paths]
    exact ListsParts.support hS (lists (base ++ q))

/-! ## The places of a region -/

theorem append_same {α : Type} {a b c d : List α} (h : a = b) (k : c = d) : a ++ c = b ++ d := by rw [h, k]

/-- The region of a row, its positions read by `idx`. -/
theorem region_seen (r : RowRegion) :
    r.region (fun t => match t with | .name x => idx x | _ => none) =
      r.path.map (stepSeen idx) ++ endSeen r.selection ++ r.suffix.map (stepSeen idx) := by
  obtain ⟨path, sel, suffix⟩ := r
  have steps : ∀ (F : SStep → ObservationStep) (l : SPath), (∀ s, F s = stepSeen idx s) →
      l.map F = l.map (stepSeen idx) := fun F l h => List.map_congr_left fun s _ => h s
  unfold RowRegion.region
  refine append_same (append_same (steps _ path fun s => ?_) ?_) (steps _ suffix fun s => ?_)
  · cases s <;> rfl
  · cases sel <;> rfl
  · cases s <;> rfl

theorem mapM_places {f : Path → Option Place} : ∀ L : List ObservedPart,
    L.mapM (fun x => f x.path) = (L.map (·.path)).mapM f
  | [] => rfl
  | x :: L => by simp only [List.map_cons, List.mapM_cons, mapM_places L]

/-- The places of a list whose parts that are no support are at the paths;
`ranged` is whether the reference holds a range. -/
theorem places_listed {r : RowRegion} {t : σ.Ty} {h : Held} {w : Option Owned} {ranged : Bool} {paths : List Path}
    {ps : List Place} (opened : r.places σ idx t h w =
      ((guard ((r.parts σ idx t w ranged).all (fun part => part.typed && part.backed) = true) : Option Unit).bind
        fun _ => ((r.parts σ idx t w ranged).filter fun x => !x.support).mapM (physicalObservation h)))
    (lists : ListsParts (r.parts σ idx t w ranged) paths) (placed : paths.mapM (placeOf h) = some ps) :
    r.places σ idx t h w = some ps := by
  have all : (r.parts σ idx t w ranged).all (fun part => part.typed && part.backed) = true :=
    List.all_eq_true.2 fun x hx => Bool.and_eq_true_iff.2 (lists.1 x hx)
  have at_ : ((r.parts σ idx t w ranged).filter fun x => !x.support).mapM (physicalObservation h) = some ps := by
    rw [show physicalObservation h = fun x => placeOf h x.path from funext (physical_placeOf h), mapM_places, lists.2]
    exact placed
  rw [opened, all, at_]
  rfl

theorem placed_below (p : Place) (ks : List Place) : ∀ qs : List Path,
    qs.mapM (placeOf (.ref p ks)) = some (qs.map p.below)
  | [] => rfl
  | q :: qs => by
    rw [List.mapM_cons, placed_below p ks qs]
    rfl

theorem path_type {t u : σ.Ty} {path : SPath} {front : List (StepR T)} (walk : PathAlike σ tc pos t path front u) :
    pathTy σ t path = some u := by
  induction walk with
  | nil => rfl
  | cons first _ ih =>
    cases first with
    | field hf => simp only [pathTy, hf, Option.bind_some, ih]
    | payload _ _ hf => simp only [pathTy, hf, Option.bind_some, ih]
    | index _ _ he => simp only [pathTy, he.element, Option.bind_some, ih]

/-- A region both read, through a reference to one place: where chapter 9's
path stands in the store, the places the state gives the region are the ones
chapter 9 selects. -/
theorem region_places [DecidableEq T] (laws : StateLaws σ)
    (named : ∀ x s, pos x s → idx x = some ((val s : Nat) : Int)) {t : σ.Ty} {r : RowRegion}
    {steps : List (StepR T)} (alike : RegionAlike σ tc pos t r steps) (selects : r.Selects σ t) {p : Place}
    {ks : List Place} {a : Owned} (ha : ownedAt st p = some a) (ht : σ.typed a t = true)
    (held : stepsHeld tc val st (.one p) steps = true) (variants : VariantsHeld tc val st (.one p) steps) {X : Sel}
    (hX : walkFrom tc val st (some (.one p)) steps = some X) :
    r.places σ idx t (.ref p ks) (some a) = some X.places := by
  obtain ⟨front, back, v, rfl, walk, last, ends⟩ := alike
  have here : r.selection.SelectsAt σ v := by
    rcases ends with whole | none_
    · rw [whole]
      trivial
    · rw [none_, List.append_nil] at walk
      exact (selects.2 v (path_type walk)).1
  obtain ⟨qs, places, lists⟩ := entry_places (idx := idx) laws named walk last here ha ht held variants hX
  have seen : r.region (fun t => match t with | .name x => idx x | _ => none) =
      (r.path ++ r.suffix).map (stepSeen idx) ++ endSeen r.selection := by
    rw [region_seen]
    rcases ends with whole | none_
    · rw [whole]
      simp only [endSeen, List.append_nil, List.map_append]
    · rw [none_]
      simp only [List.map_nil, List.append_nil]
  have listed := lists []
  rw [← seen] at listed
  have same : qs.map (([] : Path) ++ ·) = qs := by simp only [List.nil_append, List.map_id']
  rw [same] at listed
  rw [places]
  exact places_listed (ranged := false) rfl listed (placed_below p ks qs)

/-! ## Through a reference to a range -/

theorem ListsParts.map {α : Type} {f : α → ObservedPart} {g : α → Path} : ∀ {ks : List α},
    (∀ k ∈ ks, (f k).support = false ∧ (f k).typed = true ∧ (f k).backed = true ∧ (f k).path = g k) →
      ListsParts (ks.map f) (ks.map g)
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | k :: ks, h => by
    obtain ⟨plain, typed, backed, path⟩ := h k List.mem_cons_self
    have rest := ListsParts.map (ks := ks) fun j hj => h j (List.mem_cons_of_mem k hj)
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨typed, backed⟩
      · exact rest.1 x hx
    · rw [List.map_cons, List.filter_cons_of_pos (by rw [plain]; rfl), List.map_cons, List.map_cons, path, rest.2]

theorem run_part (st : Store) (es : List Place) (i : Nat) :
    (projectRange st es).at? [i] = es[i]?.bind (ownedAt st) := by
  rw [projectRange_at]
  simp only [List.append_nil]

/-- Consecutive offsets of a range lead to its elements there. -/
theorem placed_run (b : RunBase) (es ks : List Place) : ∀ (n lo : Nat), lo + n ≤ es.length →
    ((List.range' lo n).map fun k => [k]).mapM (placeOf (.range b es ks)) = some ((es.drop lo).take n)
  | 0, _, _ => by
    rw [List.take_zero]
    rfl
  | n + 1, lo, h => by
    have inside : lo < es.length := by omega
    have here : placeOf (.range b es ks) [lo] = some es[lo] := by
      show es[lo]?.map (fun p => (⟨p.root, p.path ++ []⟩ : Place)) = _
      rw [List.getElem?_eq_getElem inside]
      simp only [Option.map_some, List.append_nil]
    rw [List.range'_succ, List.map_cons, List.mapM_cons, here, placed_run b es ks n (lo + 1) (by omega),
      List.drop_eq_getElem_cons inside, List.take_succ_cons]
    rfl

theorem placed_element {b : RunBase} {es ks : List Place} {i : Nat} {e : Place} (he : es[i]? = some e) :
    ∀ qs : List Path, (qs.map ([i] ++ ·)).mapM (placeOf (.range b es ks)) = some (qs.map e.below)
  | [] => rfl
  | q :: qs => by
    have here : placeOf (.range b es ks) ([i] ++ q) = some (e.below q) := by
      show es[i]?.map (fun p => (⟨p.root, p.path ++ q⟩ : Place)) = _
      rw [he]
      rfl
    rw [List.map_cons, List.mapM_cons, here, placed_element he qs]
    rfl

/-- What a subscript of a range observes: its element, after a mark. -/
theorem observe_run (st : Store) (es : List Place) {t u : σ.Ty} (hu : σ.element t = some u) (rest : ObservationPath)
    (base : Path) {i : Nat} (inside : i < es.length) :
    observePath σ idx (.index (Int.ofNat i) :: rest) base t (some (projectRange st es)) true =
      { absentPart base with number := some (Int.ofNat i) } ::
        observePath σ idx rest (base ++ [i]) u ((projectRange st es).at? [i]) false := by
  have ok : 0 ≤ Int.ofNat i ∧ (Int.ofNat i).toNat < (projectRange st es).partCount :=
    ⟨Int.natCast_nonneg i, by rw [projectRange_count]; exact inside⟩
  rw [observe_slot idx _ rest base t u _ hu, ite_eq_left ok]
  rfl

/-- `region_places` through a reference to a range whose elements hold values
of the element type. -/
theorem run_places [DecidableEq T] (laws : StateLaws σ)
    (named : ∀ x s, pos x s → idx x = some ((val s : Nat) : Int)) {t u : σ.Ty} {r : RowRegion}
    {steps : List (StepR T)} (alike : RunAlike σ tc pos t r steps) (selects : r.Selects σ t)
    (hu : σ.element t = some u) {b : RunBase} {es ks : List Place}
    (full : ∀ e ∈ es, ∃ w, ownedAt st e = some w ∧ σ.typed w u = true)
    (held : stepsHeld tc val st (.elems b es) steps = true) (variants : VariantsHeld tc val st (.elems b es) steps)
    {X : Sel} (hX : walkFrom tc val st (some (.elems b es)) steps = some X) :
    r.places σ idx t (.range b es ks) (some (projectRange st es)) = some X.places := by
  have typed : ∀ i x, (projectRange st es).at? [i] = some x → σ.typed x u = true := by
    intro i x hx
    rw [run_part] at hx
    obtain ⟨e, he, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨w, hw, tw⟩ := full e (List.mem_of_getElem? he)
    rw [hw] at hx
    cases hx
    exact tw
  cases alike with
  | whole =>
    cases (hX : some (Sel.elems b es) = some X)
    have listed : ListsParts (observePath σ idx [] [] t (some (projectRange st es)) true)
        ((List.range' 0 es.length).map fun k => [k]) := by
      rw [observePath]
      case heq => exact hu
      simp only [↓reduceIte, projectRange_count, List.range_eq_range', List.nil_append]
      refine ListsParts.map fun k _ => ⟨rfl, ?_, rfl, rfl⟩
      cases hv : (projectRange st es).at? [k] with
      | none => rfl
      | some x => exact typedHeld_of_typed laws (typed k x hv)
    have placed := placed_run b es ks es.length 0 (by omega)
    rw [List.drop_zero, List.take_length] at placed
    exact places_listed (ranged := true) rfl listed placed
  | @interval lo hi c l h hl hh =>
    simp only [stepsHeld, Bool.and_eq_true] at held
    obtain ⟨⟨bound, shaped⟩, _⟩ := held
    have inside : val h ≤ es.length := of_decide_eq_true (show decide (val h ≤ es.length) = true from bound)
    have order : val l ≤ val h := of_decide_eq_true (Bool.and_eq_true_iff.1
      (show ((Sel.elems b es).lenShaped tc st c && decide (val l ≤ val h)) = true from shaped)).2
    have sel : (if b.keyed then none else some (Sel.elems b ((es.drop (val l)).take (val h - val l)))) = some X := hX
    split at sel
    · cases sel
    · cases sel
      have listed : ListsParts
          (observePath σ idx [.group (.interval lo hi)] [] t (some (projectRange st es)) true)
          ((List.range' (val l) (val h - val l)).map fun k => [k]) := by
        rw [observe_interval, interval_offsets named hl hh order]
        refine ListsParts.cons (supports_absent []) (ListsParts.flatMap fun k hk => ?_)
        have below : k < es.length := by
          have := List.mem_range'_1.1 hk
          omega
        rw [observe_run st es hu [] [] below]
        exact ListsParts.cons (supports_marked [] _) (lists_whole laws idx [k] u _ (typed k))
      exact places_listed (ranged := true) rfl listed (placed_run b es ks (val h - val l) (val l) (by omega))
  | @element _ x rest c s u' v front back split_ ends hu' hs walk last =>
    cases hu.symm.trans hu'
    simp only [stepsHeld, Bool.and_eq_true] at held
    obtain ⟨⟨bound, _⟩, held⟩ := held
    have inside : val s < es.length := of_decide_eq_true (show decide (val s < es.length) = true from bound)
    have at_ : es[val s]? = some es[val s] := List.getElem?_eq_getElem inside
    have first : selStep tc val st (.elems b es) (.index c s) = some (.one es[val s]) := by
      show es[val s]?.map Sel.one = _
      rw [at_]
      rfl
    rw [walk_cons, first] at hX
    rw [first] at held
    obtain ⟨w, hw, tw⟩ := full es[val s] (List.getElem_mem inside)
    have here : r.selection.SelectsAt σ v := by
      rcases ends with whole | none_
      · rw [whole]
        trivial
      · rw [none_, List.append_nil] at split_
        refine (selects.2 v ?_).1
        rw [split_]
        simp only [pathTy, hu, Option.bind_some, path_type walk]
    obtain ⟨qs, places, lists⟩ :=
      entry_places (idx := idx) laws named walk last here hw tw held (variants.2 _ first) hX
    have seen : r.region (fun t => match t with | .name x => idx x | _ => none) =
        .index (Int.ofNat (val s)) :: (rest.map (stepSeen idx) ++ endSeen r.selection) := by
      have joined : r.region (fun t => match t with | .name x => idx x | _ => none) =
          (r.path ++ r.suffix).map (stepSeen idx) ++ endSeen r.selection := by
        rw [region_seen]
        rcases ends with whole | none_
        · rw [whole]
          simp only [endSeen, List.append_nil, List.map_append]
        · rw [none_]
          simp only [List.map_nil, List.append_nil]
      rw [joined, split_, List.map_cons, List.cons_append]
      simp only [stepSeen, named x s hs, Option.map_some, Option.getD_some]
      rfl
    have part : (projectRange st es).at? [val s] = some w := by
      rw [run_part, at_]
      exact hw
    have listed : ListsParts (observePath σ idx
        (r.region (fun t => match t with | .name x => idx x | _ => none)) [] t (some (projectRange st es)) true)
        (qs.map ([val s] ++ ·)) := by
      rw [seen, observe_run st es hu _ [] inside, part]
      exact ListsParts.cons (supports_marked [] _) (lists [val s])
    rw [places]
    exact places_listed (ranged := true) rfl listed (placed_element at_ qs)

end Walk

end PlacesAgree
end StateProof
end Kernel
