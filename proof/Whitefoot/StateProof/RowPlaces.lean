module

public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.Writes.Observations
public import Whitefoot.StateProof.TypedPath

/-!
# A place chapter 9 selects is one the state's row names

`PlacesSeen` takes each part a state observes to chapter 9's path. This file goes
the other way, for a region that ends where the path does (`Whole`): each place
the path selects is one the region observes (`seen_covers`, `run_covers`), where
the write goes at or below it. So the places a state gives the region
(`RowRegion.places`) cover the write (`row_covers`), which is what a write is
attributed to a row by (`attributedWrite`).

Nothing is asked of the type of the referent as a whole, since a row may have
written part of it already: a window the path passes has its shape (`FitsAlong`),
and the parts the state observes are typed.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace RowPlaces

open Writes PlacesAgree RegionReads PlacesSeen MidRow TypedPath CallWrites

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {val : Valuation} {st : Store}
  {Fit : T → Owned → Prop} {idx : String → Option Int}

theorem elements_untyped (i : String → Option Int) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (h : σ.element ty = none) :
    observePath σ i [] base ty w true = [{ path := base, typed := false }] := by
  cases w with
  | none => exact observe_elements_none i base ty
  | some a =>
    first
      | simp [observePath, h]
      | (unfold observePath; simp [h])
      | (unfold observePath; split <;> simp_all)

theorem whole_tail {s : ObservationStep} {o : ObservationPath} {r : StepR T} {ts : List (StepR T)}
    (h : Whole val (s :: o) (r :: ts)) : Whole val o ts := by
  obtain ⟨len, none_, clear, reads, all⟩ := h
  refine ⟨Nat.succ.inj len, fun m hm => none_ m (List.mem_cons_of_mem _ hm),
    fun m hm => clear m (List.mem_cons_of_mem _ hm), fun i z b s hz hs => ?_,
    fun sel picks hm => all sel picks (List.mem_cons_of_mem _ hm)⟩
  refine reads (i + 1) z b s ?_ ?_
  · rw [List.getElem?_cons_succ]
    exact hz
  · rw [List.getElem?_cons_succ]
    exact hs

theorem whole_one {s : ObservationStep} {o : ObservationPath} {r : StepR T} (h : Whole val (s :: o) [r]) : o = [] :=
  List.eq_nil_of_length_eq_zero (Nat.succ.inj h.1)

theorem seen_plain {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (h : Seen σ tc Fit idx val t o ts) :
    ∀ r ∈ ts, plainStep r = true := by
  induction h with
  | cut =>
    intro r hr
    cases hr
  | field _ _ ih | payload _ _ _ _ ih | index _ _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · rfl
    · exact ih r hr
  | measure | interval | page | segment | window =>
    intro r hr
    rw [List.mem_singleton.1 hr]
    rfl

theorem seen_direct {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (h : Seen σ tc Fit idx val t o ts) :
    .deref ∉ ts := fun hm => Bool.false_ne_true (seen_plain h _ hm)

/-! ## The parts at an end -/

/-- A whole value is one part, at the place it is observed at. -/
theorem whole_part (base : Path) (t : σ.Ty) (w : Option Owned) :
    ∃ x ∈ observePath σ idx [] base t w false, x.support = false ∧ x.path = base :=
  ⟨{ path := base, value := w, typed := w.all fun x => typedHeld σ (.owned x) t },
    by rw [observe_nil]; exact List.mem_singleton.2 rfl, rfl, rfl⟩

theorem whole_backed (base : Path) (t : σ.Ty) (w : Option Owned) :
    ∀ x ∈ observePath σ idx [] base t w false, x.backed = true := by
  intro x hx
  rw [observe_nil] at hx
  rw [List.mem_singleton.1 hx]

theorem slot_backed (base : Path) (t : σ.Ty) (a : Owned) (z : Int) : ∀ x ∈ slotWords σ base t a z, x.backed = true :=
  fun x hx => (supports_slotWords base t a z x hx).2.2

/-- An element observed whole. -/
theorem index_backed {t u : σ.Ty} (he : σ.element t = some u) (base : Path) (a : Owned) (z : Int) :
    ∀ x ∈ observePath σ idx [.index z] base t (some a) false, x.backed = true := by
  intro x hx
  rw [observe_index idx z [] base t u a he] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact slot_backed base t a z x hx
  · cases hk : σ.slot t a z with
    | none =>
      rw [hk, List.mem_singleton] at hx
      rw [hx]
      rfl
    | some k =>
      rw [hk] at hx
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]
        rfl
      · exact whole_backed _ u _ x hx

/-- What a subscript below the length observes: its element, after support. -/
theorem index_found {b : T} {t u : σ.Ty} (alike : SlotsAlike σ tc Fit b t u) (plain : tc.segmented b = false)
    {p : Place} {a : Owned} (ha : ownedAt st p = some a) (fit : Fit b a) {n d c : Nat}
    (wn : wordIn a Layout.len = some n) (wh : wordIn a Layout.head = some d) (wc : wordIn a Layout.cap = some c)
    {j : Nat} (inside : j < n) (o : ObservationPath) (base : Path) :
    observePath σ idx (.index ((j : Nat) : Int) :: o) base t (some a) false =
      slotWords σ base t a ((j : Nat) : Int) ++
        ({ absentPart base with number := some (Int.ofNat ((tc.subscript b).slot d c j)) } ::
          observePath σ idx o (base ++ Layout.slotPath ((tc.subscript b).slot d c j)) u
            (ownedAt st (p.below (Layout.slotPath ((tc.subscript b).slot d c j)))) false) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (alike.found plain a n d c fit wn wh wc j inside)
  obtain ⟨i, hi, _, e⟩ := alike.slot plain a n d c fit wn wh wc _ _ hk
  have same : i = j := by omega
  subst same
  subst e
  have value : a.at? (Layout.slotPath ((tc.subscript b).slot d c i)) =
      ownedAt st (p.below (Layout.slotPath ((tc.subscript b).slot d c i))) := (owned_below ha _).symm
  rw [observe_index idx _ o base t u a alike.element, hk]
  simp only [slot_at alike.toWindowAlike, value]

/-- A selection with no step after it picks all it selects. -/
theorem picked_all (ks : List Nat) : (some ks).bind (pickRun []) = some (ks, none) := rfl

/-- What a selector of slots observes, where each part is typed: each slot it
names, whole. -/
theorem group_whole {t u : σ.Ty} (he : σ.element t = some u) {a : Owned} {sel : SRowSelection}
    (hs : ∀ lo hi, sel ≠ .interval lo hi) (base : Path)
    (typed : ∀ x ∈ observePath σ idx [.group sel []] base t (some a) false, x.typed = true) :
    ∃ ks, σ.rowSlots t a sel idx = some ks ∧
      (∀ x ∈ observePath σ idx [.group sel []] base t (some a) false, x.backed = true) ∧
      ∀ k ∈ ks, ∃ x ∈ observePath σ idx [.group sel []] base t (some a) false,
        x.support = false ∧ x.path = base ++ σ.toRelSetting.slotPath t k := by
  rw [observe_group idx sel [] [] base t a hs] at typed ⊢
  cases hk : σ.rowSlots t a sel idx with
  | none =>
    rw [hk] at typed
    exact absurd (typed { absentPart base with typed := false } (List.mem_append_right _ (List.mem_singleton.2 rfl)))
      Bool.false_ne_true
  | some ks =>
    rw [picked_all]
    refine ⟨ks, rfl, fun x hx => ?_, fun k hk' => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact (supports_words base t a _ x hx).2.2
      · rcases List.mem_cons.1 hx with hx | hx
        · rw [hx]
          rfl
        · obtain ⟨k, _, hx⟩ := List.mem_flatMap.1 hx
          rw [stored_whole idx [] base t u a k he] at hx
          rcases List.mem_cons.1 hx with hx | hx
          · rw [hx]
            rfl
          · exact whole_backed _ u _ x hx
    · obtain ⟨x, hx, hs', hp⟩ := whole_part (σ := σ) (idx := idx) (base ++ σ.toRelSetting.slotPath t k) u
        (a.at? (σ.toRelSetting.slotPath t k))
      refine ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, hk', ?_⟩)), hs', hp⟩
      rw [stored_whole idx [] base t u a k he]
      exact List.mem_cons_of_mem _ hx

/-! ## The places of a path -/

theorem shaped_words {p : Place} {b : T} (h : (Sel.one p).lenShaped tc st b = true) :
    ∃ n d c, descriptor st p = some (n, d, c) := by
  have h' : (!tc.segmented b && (descriptor st p).any fun (n, _, c) => decide (n ≤ c)) = true := h
  obtain ⟨⟨n, d, c⟩, hd, _⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 h').2
  exact ⟨n, d, c, hd⟩

/-- One of the slots a step selects, as a place below the window. -/
theorem slot_of {p e : Place} {sub : Subscript} {d c : Nat} {offs : List Nat}
    (h : e ∈ (Sel.elems p.run (slotPlaces sub p d c offs)).places) :
    ∃ j ∈ offs, e = p.below (Layout.slotPath (sub.slot d c j)) := by
  obtain ⟨j, hj, e⟩ := List.mem_map.1 h
  exact ⟨j, hj, e.symm⟩

variable [DecidableEq T]

/-- The first step of a path that stands meets its bound and its shape. -/
theorem stands_first {x z : Sel} {r : StepR T} {ts : List (StepR T)} (h : StandsFrom tc val st x (r :: ts) z) :
    x.stepBound tc val st r = true ∧ x.stepShaped tc val st r = true := by
  have held := h.1
  simp only [stepsHeld, Bool.and_eq_true] at held
  exact ⟨held.1.1, held.1.2⟩

theorem stands_end {x z : Sel} (h : StandsFrom tc val st x [] z) : x = z :=
  Option.some.inj (show some x = some z from h.2)

theorem selects_end {x z : Sel} (h : SelectsNow tc val st x [] z) : x = z := by
  rcases h with full | ⟨front, _, _, _, _, eq, _⟩
  · exact stands_end full
  · cases front <;> cases eq

/-- Only a final range can be cut. All earlier steps still meet their bounds. -/
theorem selects_step {x z : Sel} {r : StepR T} {ts : List (StepR T)} (h : SelectsNow tc val st x (r :: ts) z)
    (other : ∀ t l u, r ≠ .range t l u) :
    (x.stepBound tc val st r = true ∧ x.stepShaped tc val st r = true) ∧
      ∃ y, selStep tc val st x r = some y ∧ SelectsNow tc val st y ts z := by
  rcases h with full | ⟨front, t, l, u, w, eq, pre, cut⟩
  · obtain ⟨y, hy, tail⟩ := stands_step full
    exact ⟨stands_first full, y, hy, .inl tail⟩
  · cases front with
    | nil => exact absurd (List.cons.inj eq).1 (other t l u)
    | cons a rest =>
      rw [List.cons_append] at eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨y, hy, tail⟩ := stands_step pre
      exact ⟨stands_first pre, y, hy, .inr ⟨rest, t, l, u, w, rfl, tail, cut⟩⟩

theorem selects_under {c : Place} {ts : List (StepR T)} {y : Sel} (nd : .deref ∉ ts)
    (h : SelectsNow tc val st (.one c) ts y) : ∀ e ∈ y.places, c.covers e = true := by
  rcases h with full | ⟨front, _, _, _, _, rfl, pre, cut⟩
  · exact stands_under nd full
  · exact below_under cut (stands_under (fun hm => nd (List.mem_append_left _ hm)) pre)

/-- For a range wholly in bounds, cutting it at the length gives the same places. -/
theorem selects_range {x y : Sel} {b : T} {l h : Sym} (sel : SelectsNow tc val st x [.range b l h] y) :
    x.rangeBelow tc st b (val l) (val h) = some y := by
  rcases sel with full | ⟨front, t, lo, hi, w, eq, pre, cut⟩
  · obtain ⟨z, step, tail⟩ := stands_step full
    cases stands_end tail
    cases x with
    | elems => exact step
    | one p =>
      obtain ⟨bound, shaped⟩ := stands_first full
      have shape : (Sel.one p).lenShaped tc st b = true :=
        (Bool.and_eq_true_iff.1 (show ((Sel.one p).lenShaped tc st b && decide (val l ≤ val h)) = true from shaped)).1
      obtain ⟨n, d, c, hd⟩ := shaped_words shape
      have top : val h ≤ n := by
        have ok : (wordAt st p Layout.len).any (fun n => decide (val h ≤ n)) = true := bound
        rw [(ov_desc_words hd).1] at ok
        exact of_decide_eq_true ok
      have valid : (!tc.segmented b && decide (n ≤ c)) = true := by
        simpa only [Sel.lenShaped, hd, Option.any_some] using shape
      simp only [Sel.rangeBelow, hd, Option.bind_some, valid, ↓reduceIte, Nat.min_eq_left top]
      simpa only [selStep, hd, Option.map_some] using step
  · have len := congrArg List.length eq
    simp only [List.length_append, List.length_singleton] at len
    have nil : front = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst front
    rw [List.nil_append] at eq
    cases eq
    cases stands_end pre
    exact cut

/-- Where a region goes the whole way of chapter 9's path from `p`, each place the
path selects at or above `z` is one the region observes, no support of it. The
values above `z` are there. -/
theorem seen_covers {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (alike : Seen σ tc Fit idx val t o ts) :
    Whole val o ts → ∀ {p : Place} {base : Path} {X : Sel} {e z : Place}, FitsAlong tc val st Fit (.one p) ts →
      SelectsNow tc val st (.one p) ts X → VariantsHeld tc val st (.one p) ts → e ∈ X.places → e.covers z = true →
      (∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt st c).isSome = true) →
      (∀ x ∈ observePath σ idx o base t (ownedAt st p) false, x.typed = true) →
      (∀ x ∈ observePath σ idx o base t (ownedAt st p) false, x.backed = true) ∧
        ∃ x ∈ observePath σ idx o base t (ownedAt st p) false, x.support = false ∧
          ∃ r, x.path = base ++ r ∧ p.below r = e := by
  have part : ∀ (p : Place) (i : Nat), ownedAt st (p.below [i]) = (ownedAt st p).bind fun a => a.at? [i] :=
    fun p i => ownedAt_suffix st p [i]
  -- the end at a group of slots, `ks` those the state's selector names
  have ends : ∀ {t u : σ.Ty} {b : T} {p : Place} {a : Owned} {sel : SRowSelection} {base : Path} {d c j : Nat},
      WindowAlike σ tc Fit b t u → ownedAt st p = some a → (∀ lo hi, sel ≠ .interval lo hi) →
      (∀ x ∈ observePath σ idx [.group sel []] base t (some a) false, x.typed = true) →
      (∀ ks, σ.rowSlots t a sel idx = some ks → (tc.subscript b).slot d c j ∈ ks) →
      (∀ x ∈ observePath σ idx [.group sel []] base t (some a) false, x.backed = true) ∧
        ∃ x ∈ observePath σ idx [.group sel []] base t (some a) false, x.support = false ∧
          ∃ r, x.path = base ++ r ∧ p.below r = p.below (Layout.slotPath ((tc.subscript b).slot d c j)) := by
    intro t u b p a sel base d c j he _ hs typed mem
    obtain ⟨ks, hks, backed, each⟩ := group_whole (idx := idx) he.element hs base typed
    obtain ⟨x, hx, plain, path⟩ := each _ (mem ks hks)
    rw [slot_at he] at path
    exact ⟨backed, x, hx, plain, _, path, rfl⟩
  induction alike with
  | cut t o =>
    intro whole p base X e z _ stands _ he _ _ _
    have none_ : o = [] := List.eq_nil_of_length_eq_zero whole.1
    subst none_
    cases selects_end stands
    obtain ⟨x, hx, plain, path⟩ := whole_part (σ := σ) (idx := idx) base t (ownedAt st p)
    exact ⟨whole_backed base t _, x, hx, plain, [], by rw [path, List.append_nil],
      by rw [below_nil]; exact (List.mem_singleton.1 he).symm⟩
  | @field t u f i o ts hf rest ih =>
    intro whole p base X e z fits stands vs he hc above typed
    obtain ⟨_, y, hy, next⟩ := selects_step stands (fun _ _ _ eq => by cases eq)
    have hy' : some (Sel.one (p.below [i])) = some y := hy
    cases hy'
    have under := selects_under (seen_direct rest) next e he
    have there : (ownedAt st p).isSome = true :=
      above p [i] (List.cons_ne_nil _ _) (ov_covers_trans under hc)
    rw [observe_field idx f o base t u i _ hf, ite_eq_left there, ← part p i] at typed ⊢
    obtain ⟨backed, x, hx, plain, r, hr, eq⟩ :=
      ih (whole_tail whole) (fits.2 trivial (.one (p.below [i])) rfl) next (vs.2 (.one (p.below [i])) rfl) he hc above
        typed
    refine ⟨backed, x, hx, plain, [i] ++ r, by rw [hr, List.append_assoc], ?_⟩
    rw [← below_twice]
    exact eq
  | @payload t u vn f vs' v i o ts hv named hf rest ih =>
    intro whole p base X e z fits stands vs he hc above typed
    obtain ⟨_, y, hy, next⟩ := selects_step stands (fun _ _ _ eq => by cases eq)
    have hy' : some (Sel.one (p.below [i])) = some y := hy
    cases hy'
    have variant : tagHeld st (.one p) (.payload v i : StepR T) := vs.1
    have tag : (ownedAt st p).bind Owned.tag? = some v := by
      obtain ⟨a, ha, ht⟩ : ∃ a, ownedAt st p = some a ∧ a.tag? = some v := variant
      rw [ha]
      exact ht
    have cond : (((ownedAt st p).bind Owned.tag?).isSome && indexIn vn vs' == (ownedAt st p).bind Owned.tag?) = true := by
      rw [tag, named]
      simp
    rw [observe_payload idx vn f o base t u i vs' _ hv hf, ite_eq_left cond, ← part p i] at typed ⊢
    obtain ⟨backed, x, hx, plain, r, hr, eq⟩ :=
      ih (whole_tail whole) (fits.2 variant (.one (p.below [i])) rfl) next (vs.2 (.one (p.below [i])) rfl) he hc above
        fun x hx => typed x (List.mem_cons_of_mem _ hx)
    refine ⟨fun x hx => ?_, x, List.mem_cons_of_mem _ hx, plain, [i] ++ r, by rw [hr, List.append_assoc], ?_⟩
    · rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]
        rfl
      · exact backed x hx
    · rw [← below_twice]
      exact eq
  | @index t u b s z' o ts plain _ he rest ih =>
    intro whole p base X e z fits stands vs hm hc above typed
    have at_ : z' = ((val s : Nat) : Int) :=
      whole.2.2.2.1 0 z' b s (by rw [List.getElem?_cons_zero]) (by rw [List.getElem?_cons_zero])
    subst at_
    obtain ⟨⟨bound, shaped⟩, y, hy, next⟩ := selects_step stands (fun _ _ _ eq => by cases eq)
    obtain ⟨n, d, c, hd⟩ := shaped_words (show (Sel.one p).lenShaped tc st b = true from shaped)
    have sel : selStep tc val st (.one p) (.index b s) =
        some (.one (p.below (Layout.slotPath ((tc.subscript b).slot d c (val s))))) := by
      simp only [selStep, hd, Option.bind_some]
      rfl
    have hy' := hy
    rw [sel] at hy'
    cases hy'
    have under := selects_under (seen_direct rest) next e hm
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
      (above p (Layout.slotPath ((tc.subscript b).slot d c (val s))) (List.cons_ne_nil _ _) (ov_covers_trans under hc))
    obtain ⟨wn, wh, wc⟩ := words_of ha hd
    have inside : val s < n := by
      have bound' : (wordAt st p Layout.len).any (fun n => decide (val s < n)) = true := bound
      rw [wordAt_eq ha, wn] at bound'
      exact of_decide_eq_true bound'
    have list := index_found (idx := idx) he plain ha (fits.1 p b a rfl rfl ha) wn wh wc inside o base
    rw [ha, list] at typed ⊢
    obtain ⟨backed, x, hx, clear, r, hr, eq⟩ :=
      ih (whole_tail whole) (fits.2 trivial _ sel) next (vs.2 _ sel) hm hc above
        fun x hx => typed x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    refine ⟨fun x hx => ?_, x, List.mem_append_right _ (List.mem_cons_of_mem _ hx), clear,
      Layout.slotPath ((tc.subscript b).slot d c (val s)) ++ r, by rw [hr, List.append_assoc], ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact slot_backed base t a _ x hx
      · rcases List.mem_cons.1 hx with hx | hx
        · rw [hx]
          rfl
        · exact backed x hx
    · rw [← below_twice]
      exact eq
  | @measure t m k o _ _ =>
    intro whole
    exact absurd (List.mem_singleton.2 rfl) (whole.2.1 k)
  | @interval t u lo hi b l h picks o plain hl hh he =>
    intro whole p base X e z fits stands _ hm hc above _
    have none_ := whole_one whole
    subst none_
    cases whole.2.2.2.2 _ _ List.mem_cons_self
    obtain ⟨⟨n, d, c⟩, hd, cut⟩ := Option.bind_eq_some_iff.1 (selects_range stands)
    have cut : (if !tc.segmented b && decide (n ≤ c) then
        some (Sel.elems p.run (slotPlaces (tc.subscript b) p d c (offsets (val l) (min (val h) n))))
        else none) = some X := cut
    split at cut <;> cases cut
    obtain ⟨j, hj, rfl⟩ := slot_of hm
    have within := mem_offsets.1 hj
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (above p _ (List.cons_ne_nil _ _) hc)
    obtain ⟨wn, wh, wc⟩ := words_of ha hd
    have offs := interval_offsets (idx := idx) (val := val) (pos := fun x s => idx x = some ((val s : Nat) : Int))
      (fun _ _ e => e) hl hh
    rw [ha, observe_interval, offs, picked_all]
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]
        rfl
      · obtain ⟨i, _, hx⟩ := List.mem_flatMap.1 hx
        exact index_backed he.element base a _ x hx
    · obtain ⟨x, hx, clear, path⟩ := whole_part (σ := σ) (idx := idx)
        (base ++ Layout.slotPath ((tc.subscript b).slot d c j)) u
        (ownedAt st (p.below (Layout.slotPath ((tc.subscript b).slot d c j))))
      refine ⟨x, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, List.mem_range'_1.2 (by omega), ?_⟩), clear, _, path,
        rfl⟩
      show x ∈ observePath σ idx [.index ((j : Nat) : Int)] base t (some a) false
      rw [index_found (idx := idx) he plain ha (fits.1 p b a rfl rfl ha) wn wh wc (by omega) [] base]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  | @page t u y b s picks o plain hs he =>
    intro whole p base X e z fits stands _ hm hc above typed
    have none_ := whole_one whole
    subst none_
    cases whole.2.2.2.2 _ _ List.mem_cons_self
    obtain ⟨⟨_, shaped⟩, y', hy, next⟩ := selects_step stands (fun _ _ _ eq => by cases eq)
    have shaped' : ((Sel.one p).lenShaped tc st b && decide (0 < tc.pageSize b)) = true := shaped
    obtain ⟨n, d, c, hd⟩ := shaped_words (Bool.and_eq_true_iff.1 shaped').1
    have sel : selStep tc val st (.one p) (.page b s) = some (.elems p.run (slotPlaces (tc.subscript b) p d c
        (offsets (val s * tc.pageSize b) (min ((val s + 1) * tc.pageSize b) n)))) := by
      simp only [selStep, hd, Option.map_some]
    rw [sel] at hy
    cases hy
    cases selects_end next
    obtain ⟨j, hj, rfl⟩ := slot_of hm
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (above p _ (List.cons_ne_nil _ _) hc)
    obtain ⟨wn, wh, wc⟩ := words_of ha hd
    rw [ha] at typed ⊢
    refine ends he.toWindowAlike ha (fun _ _ e => by cases e) typed fun ks hks => ?_
    obtain ⟨_, rfl⟩ := he.page plain a n d c (fits.1 p b a rfl rfl ha) wn wh wc y idx (val s) ks hs hks
    exact List.mem_map.2 ⟨j, hj, rfl⟩
  | @segment t u y b s picks o runs hs he =>
    intro whole p base X e z fits stands _ hm hc above typed
    have none_ := whole_one whole
    subst none_
    cases whole.2.2.2.2 _ _ List.mem_cons_self
    obtain ⟨⟨bound, shaped⟩, y', hy, next⟩ := selects_step stands (fun _ _ _ eq => by cases eq)
    cases ha : ownedAt st p with
    | none =>
      exfalso
      simp only [Sel.stepShaped] at shaped
      cases hg : st.get? p with
      | none =>
        rw [hg] at shaped
        exact Bool.false_ne_true shaped
      | some w =>
        rw [hg] at shaped
        cases w with
        | owned v =>
          have full : ownedAt st p = some v := by
            unfold ownedAt
            rw [hg]
          rw [ha] at full
          cases full
        | ref => exact Bool.false_ne_true shaped
        | range => exact Bool.false_ne_true shaped
    | some a =>
      have got := held_of_owned ha
      cases hd : descriptor st p with
      | none =>
        simp only [selStep, got, hd] at hy
        cases hy
      | some w =>
        obtain ⟨n, d, c⟩ := w
        obtain ⟨wn, wh, wc⟩ := words_of ha hd
        cases extent : tc.segmentExtent b a (val s) with
        | none =>
          simp only [selStep, got, hd, extent, Option.map_none] at hy
          cases hy
        | some w =>
          have sel : selStep tc val st (.one p) (.segment b s) =
              some (.elems p.run (slotPlaces (tc.subscript b) p d c (offsets w.1 w.2))) := by
            simp only [selStep, got, hd, extent, Option.map_some]
          rw [sel] at hy
          cases hy
          cases selects_end next
          obtain ⟨j, hj, rfl⟩ := slot_of hm
          have below : val s < n := by
            have bound' : (wordAt st p Layout.len).any (fun n => decide (val s < n)) = true := bound
            rw [wordAt_eq ha, wn] at bound'
            exact of_decide_eq_true bound'
          rw [ha] at typed
          refine ends he.toWindowAlike ha (fun _ _ e => by cases e) typed fun ks hks => ?_
          rcases he.segment runs a n d c (fits.1 p b a rfl rfl ha) wn wh wc y idx (val s) ks hs hks with
            ⟨past, _⟩ | ⟨_, lo, hi, ext, _, _, rfl⟩
          · omega
          · rw [extent] at ext
            cases ext
            exact List.mem_map.2 ⟨j, hj, rfl⟩
  | @window t u b w picks o plain he =>
    intro whole p base X e z fits stands _ hm hc above typed
    have none_ := whole_one whole
    subst none_
    cases whole.2.2.2.2 _ _ List.mem_cons_self
    obtain ⟨⟨_, shaped⟩, y', hy, next⟩ := selects_step stands (fun _ _ _ eq => by cases eq)
    obtain ⟨n, d, c, hd⟩ := shaped_words (show (Sel.one p).lenShaped tc st b = true from shaped)
    have sel : selStep tc val st (.one p) (.part b w) =
        some (.elems p.run (slotPlaces (tc.subscript b) p d c (partOffsets w n c))) := by
      simp only [selStep, hd, Option.map_some]
    rw [sel] at hy
    cases hy
    cases selects_end next
    obtain ⟨j, hj, rfl⟩ := slot_of hm
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (above p _ (List.cons_ne_nil _ _) hc)
    obtain ⟨wn, wh, wc⟩ := words_of ha hd
    rw [ha] at typed ⊢
    refine ends he ha (fun _ _ e => by cases e) typed fun ks hks => ?_
    cases he.window plain a n d c (fits.1 p b a rfl rfl ha) wn wh wc w idx ks hks
    exact List.mem_map.2 ⟨j, hj, rfl⟩

/-! ## Through a reference to a range -/

/-- `seen_covers` through a reference to a range. Each part that is no support is at
a place. -/
theorem run_covers {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (alike : RunSeen σ tc Fit idx val t o ts)
    (whole : Whole val o ts) {b : RunBase} {es ks : List Place} {X : Sel} {e z : Place}
    (fits : FitsAlong tc val st Fit (.elems b es) ts) (stands : SelectsNow tc val st (.elems b es) ts X)
    (vs : VariantsHeld tc val st (.elems b es) ts) (he : e ∈ X.places) (hc : e.covers z = true)
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt st c).isSome = true)
    (typed : ∀ x ∈ observePath σ idx o [] t (some (projectRange st es)) true, x.typed = true) :
    (∀ x ∈ observePath σ idx o [] t (some (projectRange st es)) true, x.backed = true ∧
      (x.support = false → (physicalObservation (.range b es ks) x).isSome = true)) ∧
      ∃ x ∈ observePath σ idx o [] t (some (projectRange st es)) true, x.support = false ∧
        physicalObservation (.range b es ks) x = some e := by
  have placed : ∀ {x : ObservedPart} {e : Place} {j : Nat} {r : Path}, x.path = j :: r → es[j]? = some e →
      physicalObservation (.range b es ks) x = some (e.below r) := by
    intro x e j r hp he
    unfold physicalObservation
    rw [hp]
    show es[j]?.map (fun p => (⟨p.root, p.path ++ r⟩ : Place)) = _
    rw [he]
    rfl
  cases alike with
  | cut =>
    have none_ : o = [] := List.eq_nil_of_length_eq_zero whole.1
    subst none_
    cases selects_end stands
    cases hu : σ.element t with
    | none =>
      rw [elements_untyped idx [] t _ hu] at typed
      exact absurd (typed _ (List.mem_singleton.2 rfl)) Bool.false_ne_true
    | some u =>
      rw [observe_elements idx [] t u _ hu]
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        have inside : i < es.length := by
          rw [← projectRange_count st es]
          exact List.mem_range.1 hi
        refine ⟨rfl, fun _ => ?_⟩
        show (es[i]?.map fun p => (⟨p.root, p.path ++ []⟩ : Place)).isSome = true
        rw [List.getElem?_eq_getElem inside]
        rfl
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem he
        have hi : es[i]? = some e := hi
        have inside : i < es.length := (List.getElem?_eq_some_iff.1 hi).1
        refine ⟨{ path := [] ++ [i], value := (projectRange st es).at? [i],
                  typed := ((projectRange st es).at? [i]).all fun x => typedHeld σ (.owned x) u },
          List.mem_map.2 ⟨i, List.mem_range.2 (by rw [projectRange_count]; exact inside), rfl⟩, rfl, ?_⟩
        show (es[i]?.map fun p => (⟨p.root, p.path ++ []⟩ : Place)) = some e
        rw [hi]
        simp only [Option.map_some, List.append_nil]
  | measure m o => exact absurd List.mem_cons_self (whole.2.2.1 m)
  | @index u c s z' o ts hu _ rest =>
    have at_ : z' = ((val s : Nat) : Int) :=
      whole.2.2.2.1 0 z' c s (by rw [List.getElem?_cons_zero]) (by rw [List.getElem?_cons_zero])
    subst at_
    obtain ⟨⟨bound, _⟩, y, hy, next⟩ := selects_step stands (fun _ _ _ eq => by cases eq)
    have inside : val s < es.length := of_decide_eq_true (show decide (val s < es.length) = true from bound)
    have hes : es[val s]? = some es[val s] := List.getElem?_eq_getElem inside
    have sel : selStep tc val st (.elems b es) (.index c s) = some (.one es[val s]) := by
      show es[val s]?.map Sel.one = _
      rw [hes]
      rfl
    rw [sel] at hy
    cases hy
    have list : observePath σ idx (.index ((val s : Nat) : Int) :: o) [] t (some (projectRange st es)) true =
        { absentPart [] with number := some (Int.ofNat (val s)) } ::
          observePath σ idx o [val s] u (ownedAt st es[val s]) false := by
      have h := observe_run (idx := idx) st es hu o [] inside
      rw [run_part, hes, Option.bind_some] at h
      exact h
    rw [list] at typed ⊢
    obtain ⟨backed, x, hx, clear, r, hr, eq⟩ := seen_covers rest (whole_tail whole) (fits.2 trivial _ sel) next
      (vs.2 _ sel) he hc above fun x hx => typed x (List.mem_cons_of_mem _ hx)
    refine ⟨fun x hx => ?_, x, List.mem_cons_of_mem _ hx, clear, ?_⟩
    · rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]
        exact ⟨rfl, fun h => absurd (show true = false from h) (by decide)⟩
      · refine ⟨backed x hx, fun _ => ?_⟩
        obtain ⟨r, hr⟩ := observe_prefix idx o _ _ _ x hx
        rw [placed hr.symm hes]
        rfl
    · rw [placed (r := r) hr hes, eq]
  | @interval u lo hi c l h picks o hu hl hh =>
    have none_ := whole_one whole
    subst none_
    cases whole.2.2.2.2 _ _ List.mem_cons_self
    have hy : (if b.keyed then none else some (Sel.elems b ((es.drop (val l)).take (val h - val l)))) =
        some X := selects_range stands
    cases keyed : b.keyed with
    | true =>
      rw [keyed] at hy
      cases hy
    | false =>
      rw [keyed] at hy
      cases hy
      have offs := interval_offsets (idx := idx) (val := val) (pos := fun x s => idx x = some ((val s : Nat) : Int))
        (fun _ _ e => e) hl hh
      rw [observe_interval, offs, picked_all]
      have each : ∀ i, i < es.length → observePath σ idx [.index (Int.ofNat i)] [] t (some (projectRange st es)) true =
          { absentPart [] with number := some (Int.ofNat i) } ::
            observePath σ idx [] [i] u ((projectRange st es).at? [i]) false := fun i inside =>
        observe_run (idx := idx) st es hu [] [] inside
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.1 hx with hx | hx
        · rw [hx]
          exact ⟨rfl, fun h => absurd (show true = false from h) (by decide)⟩
        · obtain ⟨i, _, hx⟩ := List.mem_flatMap.1 hx
          by_cases inside : i < es.length
          case neg =>
            have past : ¬ (0 ≤ Int.ofNat i ∧ (Int.ofNat i).toNat < (projectRange st es).partCount) := by
              rw [projectRange_count]
              exact fun h => inside h.2
            rw [observe_slot idx _ [] [] t u _ hu, ite_eq_right past] at hx
            rw [List.mem_singleton.1 hx]
            exact ⟨rfl, fun h => absurd (show true = false from h) (by decide)⟩
          rw [each i inside] at hx
          rcases List.mem_cons.1 hx with hx | hx
          · rw [hx]
            exact ⟨rfl, fun h => absurd (show true = false from h) (by decide)⟩
          · refine ⟨whole_backed _ u _ x hx, fun _ => ?_⟩
            obtain ⟨r, hr⟩ := observe_prefix idx [] _ _ _ x hx
            rw [placed hr.symm (List.getElem?_eq_getElem inside)]
            rfl
      · obtain ⟨i, inside, hi⟩ := List.getElem_of_mem he
        have len : i < val h - val l := by
          have h' : i < ((es.drop (val l)).take (val h - val l)).length := inside
          rw [List.length_take] at h'
          omega
        have eq : es[val l + i]? = some e := by
          have h' : ((es.drop (val l)).take (val h - val l))[i]? = some e := by
            rw [← hi]
            exact List.getElem?_eq_getElem inside
          rw [List.getElem?_take_of_lt len, List.getElem?_drop] at h'
          exact h'
        obtain ⟨x, hx, clear, path⟩ :=
          whole_part (σ := σ) (idx := idx) [val l + i] u ((projectRange st es).at? [val l + i])
        refine ⟨x, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨val l + i, List.mem_range'_1.2 (by omega), ?_⟩), clear, ?_⟩
        · rw [each _ (List.getElem?_eq_some_iff.1 eq).1]
          exact List.mem_cons_of_mem _ hx
        · rw [placed path eq, below_nil]

/-! ## The places a state gives a row -/

theorem mapM_all {α β : Type} {f : α → Option β} : ∀ (l : List α), (∀ x ∈ l, (f x).isSome = true) →
    ∃ ys, l.mapM f = some ys ∧ ∀ x ∈ l, ∀ y, f x = some y → y ∈ ys
  | [], _ => ⟨[], rfl, fun _ hx => (by cases hx)⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x List.mem_cons_self)
    obtain ⟨ys, hys, each⟩ := mapM_all l fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨y :: ys, ?_, fun z hz w hw => ?_⟩
    · rw [List.mapM_cons, hy, hys]
      rfl
    · rcases List.mem_cons.1 hz with rfl | hz
      · rw [hy] at hw
        cases hw
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (each z hz w hw)

/-- A row whose parts are typed and backed has places, those of its parts that are no
support. -/
theorem row_placed {row : RowRegion} {ty : σ.Ty} {h : Held} {w : Option Owned}
    (good : ∀ x ∈ row.parts σ idx ty w (heldRange h), x.typed = true ∧ x.backed = true ∧
      (x.support = false → (physicalObservation h x).isSome = true)) :
    ∃ ps, row.places σ idx ty h w = some ps ∧ ∀ x ∈ row.parts σ idx ty w (heldRange h), x.support = false →
      ∀ z, physicalObservation h x = some z → z ∈ ps := by
  obtain ⟨ps, hps, each⟩ := mapM_all (f := physicalObservation h)
    ((row.parts σ idx ty w (heldRange h)).filter fun x => !x.support) fun x hx => by
      obtain ⟨hx, plain⟩ := List.mem_filter.1 hx
      exact (good x hx).2.2 (by simpa using plain)
  have all : (row.parts σ idx ty w (heldRange h)).all (fun x => x.typed && x.backed) = true :=
    List.all_eq_true.2 fun x hx => by
      rw [(good x hx).1, (good x hx).2.1]
      rfl
  have opened : row.places σ idx ty h w =
      ((guard ((row.parts σ idx ty w (heldRange h)).all (fun x => x.typed && x.backed) = true) : Option Unit).bind
        fun _ => ((row.parts σ idx ty w (heldRange h)).filter fun x => !x.support).mapM (physicalObservation h)) := by
    cases h <;> rfl
  refine ⟨ps, ?_, fun x hx plain z hz => each x (List.mem_filter.2 ⟨hx, by rw [plain]; rfl⟩) z hz⟩
  rw [opened, all]
  exact hps

/-- The places a state gives a row cover what lies under a place chapter 9's path selects,
where the row's region goes the whole way of the path. -/
theorem row_covers {d : FormalReads} {row : RowRegion} {eval : Term → Option Int} {ty : σ.Ty} {u : T} {h : Held}
    {x X : Sel} {ts : List (StepR T)} {e z : Place}
    (goes : Goes σ tc d (fun x => eval (.name x)) val ty u (row.region eval) ts) (whole : Whole val (row.region eval) ts)
    (hmode : heldRange h = d.mode.isSome) (sel : h.sel? = some x) (fits : FitsAlong tc val st (Shaped tc) x ts)
    (stands : SelectsNow tc val st x ts X) (vs : VariantsHeld tc val st x ts) (he : e ∈ X.places)
    (hc : e.covers z = true)
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt st c).isSome = true)
    (typed : ∀ y ∈ observePath σ (fun x => eval (.name x)) (row.region eval) [] ty (captureContents st h) (heldRange h),
      y.typed = true) :
    ∃ ps, row.places σ (fun x => eval (.name x)) ty h (captureContents st h) = some ps ∧
      ∃ q ∈ ps, q.covers z = true := by
  have key : (∀ y ∈ observePath σ (fun x => eval (.name x)) (row.region eval) [] ty (captureContents st h) (heldRange h),
        y.backed = true ∧ (y.support = false → (physicalObservation h y).isSome = true)) ∧
      ∃ y ∈ observePath σ (fun x => eval (.name x)) (row.region eval) [] ty (captureContents st h) (heldRange h),
        y.support = false ∧ physicalObservation h y = some e := by
    cases h with
    | owned => cases sel
    | ref b ks =>
      cases sel
      have goes : Seen σ tc (Shaped tc) (fun x => eval (.name x)) val ty (row.region eval) ts := by
        unfold Goes at goes
        cases hm : d.mode with
        | none =>
          rw [hm] at goes
          exact goes.1
        | some m =>
          rw [hm] at hmode
          exact absurd (show false = true from hmode) Bool.false_ne_true
      obtain ⟨backed, y, hy, clear, r, path, eq⟩ := seen_covers goes whole (base := []) fits stands vs he hc above typed
      refine ⟨fun y hy => ⟨backed y hy, fun _ => rfl⟩, y, hy, clear, ?_⟩
      rw [← eq]
      show some (⟨b.root, b.path ++ y.path⟩ : Place) = some (b.below r)
      rw [path]
      rfl
    | range b es ks =>
      cases sel
      have goes : RunSeen σ tc (Shaped tc) (fun x => eval (.name x)) val ty (row.region eval) ts := by
        unfold Goes at goes
        cases hm : d.mode with
        | none =>
          rw [hm] at hmode
          exact absurd (show true = false from hmode).symm Bool.false_ne_true
        | some m =>
          rw [hm] at goes
          exact goes.1
      exact run_covers goes whole fits stands vs he hc above typed
  obtain ⟨good, y, hy, plain, at_⟩ := key
  obtain ⟨ps, hps, each⟩ := row_placed (row := row) (idx := fun x => eval (.name x)) (ty := ty) (h := h)
    (w := captureContents st h) fun y hy => ⟨typed y hy, good y hy⟩
  exact ⟨ps, hps, e, each y hy plain e at_, hc⟩

/-- A step's write under a place of a row the parameter counts as written is
attributed to it. -/
theorem attributed_of {S : State σ} {a : ArrivalAt σ} {root : String} {d : FormalReads} {h : Held} {ty : σ.Ty}
    {row : RowRegion} {z : Place} {ps : List Place} (hd : S.formal? root = some d) (capture : a.capture d = some h)
    (hty : (S.rootVer root).bind S.tyOf = some ty) (mem : row ∈ d.writes) (plain : row.measured = false)
    (places : row.places σ (fun x => frozenIndex S a.entry (a.inputs d) d (.name x)) ty h
      (captureContents a.store h) = some ps)
    (under : ∃ q ∈ ps, q.covers z = true) : attributedWrite S a root z true = true := by
  unfold attributedWrite
  simp only [hd, capture, hty]
  refine List.any_eq_true.2 ⟨row, mem, ?_⟩
  rw [plain, ite_eq_left trivial, places]
  exact List.any_eq_true.2 under

end RowPlaces
end StateProof
end Kernel
