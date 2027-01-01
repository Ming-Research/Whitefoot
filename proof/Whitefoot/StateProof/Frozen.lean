module

public import Whitefoot.StateProof.Selections
public import Whitefoot.StateProof.ReadMap

/-!
# A read a formal observes at its frozen positions

A formal lists what its contract reads of its referent along the positions
its activation fixed (`FormalReads.regions`). A position it does not fix is
`every`: the offsets below the length, one after the other. The version of
the referent agrees with the store at those lists alone, and a clause reads
the referent at the positions its own subscripts give. This file shows that
agreement along the formal's list gives agreement along the clause's
(`refine`): the clause's read takes the same steps, each frozen position the
same integer and each widened one some integer (`StepsLe`).

The list for `every` is the lists of its offsets end to end, so the proof
first shows that such a list can be taken apart in one way (`blocks_inj`):
each offset's list is some layout words, a mark at the place it starts from,
and parts below that place, the last of them no layout word.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Frozen

variable {σ : StateSetting}

/-! ## Lists of offsets, taken apart -/

/-- A list whose last part, if it has one, is no layout word. -/
def Ends : List ObservedPart → Prop
  | [] => True
  | [p] => p.descriptor = false
  | _ :: q :: r => Ends (q :: r)

theorem ends_cons {p : ObservedPart} : ∀ {r : List ObservedPart}, r ≠ [] → Ends r → Ends (p :: r)
  | [], h, _ => absurd rfl h
  | _ :: _, _, h => h

theorem ends_tail {p : ObservedPart} : ∀ {r : List ObservedPart}, Ends (p :: r) → Ends r
  | [], _ => trivial
  | _ :: _, h => h

theorem ends_mark {p : ObservedPart} (hp : p.descriptor = false) :
    ∀ {r : List ObservedPart}, Ends r → Ends (p :: r)
  | [], _ => hp
  | _ :: _, h => h

theorem ends_append {B : List ObservedPart} (hB : B ≠ []) (h : Ends B) :
    ∀ A : List ObservedPart, Ends (A ++ B)
  | [] => h
  | _ :: A => ends_cons (by
      intro he
      exact hB (List.append_eq_nil_iff.1 he).2) (ends_append hB h A)

theorem ends_words : ∀ {U : List ObservedPart}, Ends U → (∀ u ∈ U, u.descriptor = true) → U = []
  | [], _, _ => rfl
  | [p], h, hd => by
    have := hd p List.mem_cons_self
    rw [show p.descriptor = false from h] at this
    cases this
  | _ :: q :: r, h, hd => by
    have := ends_words (U := q :: r) h fun u hu => hd u (List.mem_cons_of_mem _ hu)
    cases this

/-- Layout words, a mark at `base` that is none, and parts below `base` that
end in no layout word. -/
def Block (base : Path) (L : List ObservedPart) : Prop :=
  ∃ D x U, L = D ++ x :: U ∧ (∀ p ∈ D, p.descriptor = true) ∧ x.descriptor = false ∧ x.path = base ∧
    (∀ u ∈ U, base.length < u.path.length) ∧ Ends U

/-- What follows a block: nothing, or a list that begins as a block does. -/
def Tail (base : Path) (L : List ObservedPart) : Prop :=
  L = [] ∨ ∃ D x R, L = D ++ x :: R ∧ (∀ p ∈ D, p.descriptor = true) ∧ x.path = base

theorem block_ends {base : Path} {L : List ObservedPart} (h : Block base L) : L ≠ [] ∧ Ends L := by
  obtain ⟨D, x, U, rfl, _, hx, _, _, hU⟩ := h
  refine ⟨?_, ends_append (List.cons_ne_nil _ _) (ends_mark hx hU) D⟩
  intro he
  cases (List.append_eq_nil_iff.1 he).2

theorem prefix_words {base : Path} {x : ObservedPart} {R G : List ObservedPart} (hx : x.path = base) :
    ∀ (W D : List ObservedPart), D ++ x :: R = W ++ G → (∀ p ∈ D, p.descriptor = true) →
      (∀ w ∈ W, base.length < w.path.length) → ∀ w ∈ W, w.descriptor = true
  | [], _, _, _, _ => fun _ h => nomatch h
  | w :: W, [], h, _, hW => by
    have he : x = w := (List.cons.inj h).1
    have := hW w List.mem_cons_self
    rw [← he, hx] at this
    exact absurd this (Nat.lt_irrefl _)
  | w :: W, d :: D, h, hD, hW => by
    obtain ⟨he, ht⟩ := List.cons.inj h
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [← he]
      exact hD d List.mem_cons_self
    · exact prefix_words hx W D ht (fun p hp => hD p (List.mem_cons_of_mem _ hp))
        (fun p hp => hW p (List.mem_cons_of_mem _ hp)) u hu

theorem tail_nil {base : Path} {V F G : List ObservedPart} (hV : ∀ u ∈ V, base.length < u.path.length)
    (eV : Ends V) (hF : Tail base F) (h : F = V ++ G) : V = [] := by
  rcases hF with rfl | ⟨D, x, R, rfl, hD, hx⟩
  · exact (List.append_eq_nil_iff.1 h.symm).1
  · exact ends_words eV (prefix_words hx V D h hD hV)

theorem tail_split {base : Path} {F G : List ObservedPart} (hF : Tail base F) (hG : Tail base G) :
    ∀ (U V : List ObservedPart), (∀ u ∈ U, base.length < u.path.length) →
      (∀ u ∈ V, base.length < u.path.length) → Ends U → Ends V → U ++ F = V ++ G → U = V ∧ F = G
  | [], V, _, hV, _, eV, h => by
    have hn := tail_nil hV eV hF h
    subst hn
    exact ⟨rfl, h⟩
  | u :: U, [], hU, _, eU, _, h => by
    have hn := tail_nil hU eU hG h.symm
    cases hn
  | u :: U, v :: V, hU, hV, eU, eV, h => by
    obtain ⟨he, ht⟩ := List.cons.inj h
    obtain ⟨h1, h2⟩ := tail_split hF hG U V (fun p hp => hU p (List.mem_cons_of_mem _ hp))
      (fun p hp => hV p (List.mem_cons_of_mem _ hp)) (ends_tail eU) (ends_tail eV) ht
    exact ⟨by rw [he, h1], h2⟩

theorem tail_blocks {base : Path} {f : Nat → List ObservedPart} :
    ∀ l : List Nat, (∀ k ∈ l, Block base (f k)) → Tail base (l.flatMap f)
  | [], _ => Or.inl rfl
  | k :: l, h => by
    obtain ⟨D, x, U, he, hD, _, hx, _, _⟩ := h k List.mem_cons_self
    refine Or.inr ⟨D, x, U ++ l.flatMap f, ?_, hD, hx⟩
    rw [List.flatMap_cons, he, List.append_assoc]
    rfl

theorem ends_blocks {base : Path} {f : Nat → List ObservedPart} :
    ∀ l : List Nat, (∀ k ∈ l, Block base (f k)) → Ends (l.flatMap f)
  | [], _ => trivial
  | k :: l, h => by
    rw [List.flatMap_cons]
    have hr := ends_blocks l fun j hj => h j (List.mem_cons_of_mem _ hj)
    by_cases hn : l.flatMap f = []
    · rw [hn, List.append_nil]
      exact (block_ends (h k List.mem_cons_self)).2
    · exact ends_append hn hr _

/-- Two lists of blocks end to end, one for each offset, agree only where
each offset's blocks do. -/
theorem blocks_inj {base : Path} {f g : Nat → List ObservedPart} :
    ∀ l : List Nat, (∀ k ∈ l, Block base (f k)) → (∀ k ∈ l, Block base (g k)) →
      l.flatMap f = l.flatMap g → ∀ k ∈ l, f k = g k
  | [], _, _, _ => fun _ h => nomatch h
  | j :: l, hf, hg, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    have hfl := fun k hk => hf k (List.mem_cons_of_mem j hk)
    have hgl := fun k hk => hg k (List.mem_cons_of_mem j hk)
    obtain ⟨D, x, U, he, hD, hx, _, hU, eU⟩ := hf j List.mem_cons_self
    obtain ⟨D', x', U', he', hD', hx', _, hU', eU'⟩ := hg j List.mem_cons_self
    rw [he, he', List.append_assoc, List.append_assoc, List.cons_append, List.cons_append] at h
    obtain ⟨h1, h2, h3⟩ := ReadMapProof.split_desc D D' x x' _ _ hD hD' hx hx' h
    obtain ⟨h4, h5⟩ := tail_split (tail_blocks l hfl) (tail_blocks l hgl) U U' hU hU' eU eU' h3
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · rw [he, he', h1, h2, h4]
    · exact blocks_inj l hfl hgl h5 k hk

/-! ## The list of one step -/

/-- The slot an offset selects of a content, none where its type has no
elements. -/
def elementSlot (σ : StateSetting) (ty : σ.Ty) (w : Option Owned) (z : Int) (projected : Bool) : Option Nat :=
  (σ.element ty).bind fun _ => slotOf σ projected ty w z

/-- The layout words finding that slot reads. -/
def wordsAt (σ : StateSetting) (base : Path) (ty : σ.Ty) (w : Option Owned) (z : Int) (projected : Bool) :
    List ObservedPart :=
  if (σ.element ty).isSome then layoutWords σ projected base ty w (.slot z) else []

/-- What an observation lists below the slot it selects. -/
def belowAt (σ : StateSetting) (i : String → Option Int) (o : ObservationPath) (base : Path) (ty : σ.Ty)
    (w : Option Owned) (z : Int) (projected : Bool) : List ObservedPart :=
  match elementSlot σ ty w z projected, σ.element ty with
  | some k, some el => observePath σ i o (base ++ slotAt σ projected ty k) el
      (w.bind fun x => x.at? (slotAt σ projected ty k)) false
  | _, _ => []

/-- `step_index` and `step_index_none` in one form. -/
theorem index_form (i : String → Option Int) (z : Int) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (w : Option Owned) (projected : Bool) :
    observePath σ i (.index z :: o) base ty w projected =
      wordsAt σ base ty w z projected ++
        { absentPart base with number := (elementSlot σ ty w z projected).map Int.ofNat } ::
          belowAt σ i o base ty w z projected := by
  cases he : σ.element ty with
  | none =>
    rw [step_index_none i z o base ty w projected he]
    simp only [wordsAt, belowAt, elementSlot, he, Option.bind_none, Option.map_none, Option.isSome_none,
      Bool.false_eq_true, ite_false, List.nil_append]
    rfl
  | some el =>
    rw [step_index i z o base ty el w projected he]
    simp only [wordsAt, belowAt, elementSlot, he, Option.bind_some, Option.isSome_some, ite_true]
    cases slotOf σ projected ty w z <;> rfl

theorem layoutWords_words (base : Path) (ty : σ.Ty) (w : Option Owned) (q : LayoutQuery) (projected : Bool) :
    ∀ p ∈ layoutWords σ projected base ty w q, p.descriptor = true ∧ p.support = true ∧
      base.length ≤ p.path.length := by
  intro p hp
  unfold layoutWords at hp
  split at hp
  · cases hp
  · split at hp
    · cases hp
    · obtain ⟨r, _, rfl⟩ := List.mem_map.1 hp
      exact ⟨rfl, rfl, by simp only [List.length_append]; omega⟩

theorem wordsAt_words (base : Path) (ty : σ.Ty) (w : Option Owned) (z : Int) (projected : Bool) :
    ∀ p ∈ wordsAt σ base ty w z projected, p.descriptor = true ∧ p.support = true ∧
      base.length ≤ p.path.length := by
  intro p hp
  unfold wordsAt at hp
  split at hp
  · exact layoutWords_words base ty w _ projected p hp
  · cases hp

/-- `step_payload` where the type has the field. -/
theorem payload_form (i : String → Option Int) (u f : String) (o : ObservationPath) (base : Path)
    (ty el : σ.Ty) (k : Nat) (vs : List String) (w : Option Owned) (projected : Bool)
    (hv : σ.variants ty = some vs) (h : σ.payloadField ty u f = some (k, el)) :
    observePath σ i (.payload u f :: o) base ty w projected =
      { absentPart base with number := (w.bind Owned.tag?).map Int.ofNat, present := w.isSome } ::
        (if ((w.bind Owned.tag?).isSome && indexIn u vs == w.bind Owned.tag?) = true
          then observePath σ i o (base ++ [k]) el (w.bind fun x => x.at? [k]) false else []) := by
  rw [step_payload]
  simp only [hv, h]

/-- `step_payload` where it has not. -/
theorem payload_none (i : String → Option Int) (u f : String) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (w : Option Owned) (projected : Bool)
    (h : ∀ vs k el, σ.variants ty = some vs → σ.payloadField ty u f = some (k, el) → False) :
    observePath σ i (.payload u f :: o) base ty w projected =
      [{ absentPart base with number := (w.bind Owned.tag?).map Int.ofNat, present := w.isSome }] := by
  rw [step_payload]
  cases hv : σ.variants ty with
  | none => rfl
  | some vs =>
    cases hp : σ.payloadField ty u f with
    | none => rfl
    | some r =>
      obtain ⟨k, el⟩ := r
      exact (h vs k el hv hp).elim

/-- An observation of a measure reads nothing of the steps after it. -/
theorem measure_form (i j : String → Option Int) (m : String) (o o' : ObservationPath) (base : Path)
    (ty : σ.Ty) (w : Option Owned) (projected : Bool) :
    observePath σ i (.measure m :: o) base ty w projected =
      observePath σ j (.measure m :: o') base ty w projected := by
  first
    | rfl
    | (rw [observePath, observePath])
    | (simp only [observePath])

/-- An observation that takes no step reads no position. -/
theorem nil_form (i j : String → Option Int) (base : Path) (ty : σ.Ty) (w : Option Owned) (projected : Bool) :
    observePath σ i [] base ty w projected = observePath σ j [] base ty w projected := by
  first
    | rfl
    | (rw [observePath, observePath])
    | (simp only [observePath])

/-! ## Where an observation's parts lie -/

/-- A step a contract's read takes: any but a group of positions. -/
def Plain : ObservationStep → Bool
  | .group _ => false
  | _ => true

theorem slotPath_length (ty : σ.Ty) (projected : Bool) (k : Nat) :
    0 < (slotAt σ projected ty k).length := by
  unfold slotAt RelSetting.slotPath
  split
  · exact Nat.zero_lt_one
  · simp only [List.length_append, List.length_singleton]
    omega

/-- An observation lists parts at or below the place it starts from, one at
least, and ends in no layout word. -/
theorem observe_shape (i : String → Option Int) :
    ∀ (o : ObservationPath), (∀ s ∈ o, Plain s = true) →
      ∀ (base : Path) (ty : σ.Ty) (w : Option Owned),
        observePath σ i o base ty w false ≠ [] ∧ Ends (observePath σ i o base ty w false) ∧
          ∀ p ∈ observePath σ i o base ty w false, base.length ≤ p.path.length
  | [], _, base, ty, w => by
    rw [observe_nil]
    refine ⟨List.cons_ne_nil _ _, rfl, ?_⟩
    intro p hp
    rw [List.mem_singleton.1 hp]
    exact Nat.le_refl _
  | s :: o, hP, base, ty, w => by
    have ih := observe_shape i o fun t ht => hP t (List.mem_cons_of_mem _ ht)
    have hs := hP s List.mem_cons_self
    have one : ∀ x : ObservedPart, x.descriptor = false → base.length ≤ x.path.length →
        [x] ≠ [] ∧ Ends [x] ∧ ∀ p ∈ [x], base.length ≤ p.path.length := by
      intro x hx hl
      refine ⟨List.cons_ne_nil _ _, hx, ?_⟩
      intro p hp
      rw [List.mem_singleton.1 hp]
      exact hl
    have up : ∀ (q : Path) (el : σ.Ty) (x : Option Owned), ∀ p ∈ observePath σ i o (base ++ q) el x false,
        base.length ≤ p.path.length := by
      intro q el x p hp
      have := (ih (base ++ q) el x).2.2 p hp
      simp only [List.length_append] at this
      omega
    have block : ∀ z : Int, Block base (observePath σ i (.index z :: o) base ty w false) := by
      intro z
      refine ⟨_, _, _, index_form i z o base ty w false, fun p hp => (wordsAt_words base ty w z false p hp).1,
        rfl, rfl, ?_, ?_⟩
      · intro u hu
        unfold belowAt at hu
        split at hu
        · rename_i k el _ _
          have h1 := (ih _ el _).2.2 u hu
          have h2 := slotPath_length (σ := σ) ty false k
          simp only [List.length_append] at h1
          omega
        · cases hu
      · unfold belowAt
        split
        · exact (ih _ _ _).2.1
        · trivial
    have blockLen : ∀ z : Int, ∀ p ∈ observePath σ i (.index z :: o) base ty w false,
        base.length ≤ p.path.length := by
      intro z p hp
      rw [index_form] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact (wordsAt_words base ty w z false p hp).2.2
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact Nat.le_refl _
        · unfold belowAt at hp
          split at hp
          · exact up _ _ _ p hp
          · cases hp
    cases s with
    | missing =>
      rw [observe_missing]
      exact one _ rfl (Nat.le_refl _)
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [step_field_none i f o base ty w false hf]
        exact one _ rfl (Nat.le_refl _)
      | some r =>
        obtain ⟨k, el⟩ := r
        rw [step_field i f o base ty el k w false hf]
        split
        · exact ⟨(ih _ _ _).1, (ih _ _ _).2.1, up _ _ _⟩
        · exact one _ rfl (Nat.le_refl _)
    | payload u f =>
      by_cases hn : ∀ vs k el, σ.variants ty = some vs → σ.payloadField ty u f = some (k, el) → False
      · rw [payload_none i u f o base ty w false hn]
        exact one _ rfl (Nat.le_refl _)
      · cases hv : σ.variants ty with
        | none => exact (hn fun _ _ _ h => by rw [hv] at h; cases h).elim
        | some vs =>
          cases hp : σ.payloadField ty u f with
          | none => exact (hn fun _ _ _ _ h => by rw [hp] at h; cases h).elim
          | some r =>
            obtain ⟨k, el⟩ := r
            rw [payload_form i u f o base ty el k vs w false hv hp]
            refine ⟨List.cons_ne_nil _ _, ends_mark rfl ?_, ?_⟩
            · split
              · exact (ih _ _ _).2.1
              · trivial
            · intro p hp'
              rcases List.mem_cons.1 hp' with rfl | hp'
              · exact Nat.le_refl _
              · split at hp'
                · exact up _ _ _ p hp'
                · cases hp'
    | index z => exact ⟨(block_ends (block z)).1, (block_ends (block z)).2, blockLen z⟩
    | measure m =>
      have shape : ∃ D x, observePath σ i (.measure m :: o) base ty w false = D ++ [x] ∧
          x.descriptor = false ∧ (∀ p ∈ D, base.length ≤ p.path.length) ∧ base.length ≤ x.path.length := by
        rw [observePath]
        refine ⟨_, _, rfl, rfl, ?_, ?_⟩
        · intro p hp
          cases w with
          | none => cases hp
          | some a =>
            obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
            simp only [List.length_append]
            omega
        · simp only [List.length_append]
          omega
      obtain ⟨D, x, he, hx, hD, hl⟩ := shape
      rw [he]
      refine ⟨by simp, ends_append (B := [x]) (List.cons_ne_nil _ _) hx D, ?_⟩
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hD p hp
      · rw [List.mem_singleton.1 hp]
        exact hl
    | every =>
      rw [step_every]
      refine ⟨by simp, ends_append (List.cons_ne_nil _ _) (ends_mark rfl (ends_blocks _ fun k _ => block _)) _, ?_⟩
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact (layoutWords_words base ty w _ false p hp).2.2
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact Nat.le_refl _
        · obtain ⟨k, _, hp⟩ := List.mem_flatMap.1 hp
          exact blockLen _ p hp
    | group g => cases hs

/-- One offset's list is a block. -/
theorem index_block (i : String → Option Int) {o : ObservationPath} (hP : ∀ s ∈ o, Plain s = true)
    (base : Path) (ty : σ.Ty) (w : Option Owned) (z : Int) (projected : Bool) :
    Block base (observePath σ i (.index z :: o) base ty w projected) := by
  refine ⟨_, _, _, index_form i z o base ty w projected,
    fun p hp => (wordsAt_words base ty w z projected p hp).1, rfl, rfl, ?_, ?_⟩
  · intro u hu
    unfold belowAt at hu
    split at hu
    · rename_i k el _ _
      have h1 := (observe_shape i o hP _ el _).2.2 u hu
      have h2 := slotPath_length (σ := σ) ty projected k
      simp only [List.length_append] at h1
      omega
    · cases hu
  · unfold belowAt
    split
    · exact (observe_shape i o hP _ _ _).2.1
    · trivial

/-! ## The clause's steps and the formal's -/

/-- The steps of a clause's read against those of the region a formal
observes: the same field, payload field or measure, the same integer at a
frozen position, any integer at a widened one. A position with no value is
missing, at either. Where the formal's end, the clause's go on by `tail`. -/
inductive StepsUpTo (tail : ObservationPath) : ObservationPath → ObservationPath → Prop
  | nil : StepsUpTo tail [] tail
  | lost {r e : ObservationPath} : StepsUpTo tail (.missing :: r) e
  | missing {r e : ObservationPath} : StepsUpTo tail r (.missing :: e)
  | field {r e : ObservationPath} (f : String) : StepsUpTo tail r e → StepsUpTo tail (.field f :: r) (.field f :: e)
  | payload {r e : ObservationPath} (u f : String) :
      StepsUpTo tail r e → StepsUpTo tail (.payload u f :: r) (.payload u f :: e)
  | measure {r e : ObservationPath} (m : String) : StepsUpTo tail (.measure m :: r) (.measure m :: e)
  | index {r e : ObservationPath} (z : Int) : StepsUpTo tail r e → StepsUpTo tail (.index z :: r) (.index z :: e)
  | every {r e : ObservationPath} (z : Int) : StepsUpTo tail r e → StepsUpTo tail (.every :: r) (.index z :: e)

/-- The two end at one place. -/
abbrev StepsLe : ObservationPath → ObservationPath → Prop := StepsUpTo []

/-- The clause's steps may go on where the formal's end. -/
theorem StepsUpTo.append {tail r e : ObservationPath} (h : StepsLe r e) : StepsUpTo tail r (e ++ tail) := by
  induction h with
  | nil => exact .nil
  | lost => exact .lost
  | missing => exact .missing
  | field f _ ih => exact .field f ih
  | payload u f _ ih => exact .payload u f ih
  | measure m => exact .measure m
  | index z _ ih => exact .index z ih
  | every z _ ih => exact .every z ih

/-- Agreement of two contents along a clause's steps, each part it lists a
layout fact or typed: what `ReadUse.sameObservation` asks. -/
def Same (σ : StateSetting) (e : ObservationPath) (base : Path) (ty : σ.Ty) (w w' : Option Owned)
    (projected : Bool) : Prop :=
  observePath σ (fun _ => none) e base ty w projected = observePath σ (fun _ => none) e base ty w' projected ∧
    ∀ p ∈ observePath σ (fun _ => none) e base ty w projected, (p.support || p.typed) = true

/-- Agreement along the formal's steps, each part typed. -/
def Listed (σ : StateSetting) (i : String → Option Int) (r : ObservationPath) (base : Path) (ty : σ.Ty)
    (w w' : Option Owned) (projected : Bool) : Prop :=
  observePath σ i r base ty w projected = observePath σ i r base ty w' projected ∧
    ∀ p ∈ observePath σ i r base ty w projected, p.typed = true

/-- Agreement below an offset the formal lists gives agreement below it for
the clause. -/
theorem refine_index {i : String → Option Int} {r e : ObservationPath}
    (ih : ∀ (base : Path) (ty : σ.Ty) (w w' : Option Owned),
      Listed σ i r base ty w w' false → Same σ e base ty w w' false)
    {base : Path} {ty : σ.Ty} {w w' : Option Owned} {z : Int} {projected : Bool}
    (h : Listed σ i (.index z :: r) base ty w w' projected) :
    Same σ (.index z :: e) base ty w w' projected := by
  obtain ⟨heq, ht⟩ := h
  rw [index_form] at ht
  rw [index_form, index_form] at heq
  obtain ⟨h1, h2, h3⟩ := ReadMapProof.split_desc _ _ _ _ _ _
    (fun p hp => (wordsAt_words base ty w z projected p hp).1)
    (fun p hp => (wordsAt_words base ty w' z projected p hp).1) rfl rfl heq
  have hs : elementSlot σ ty w z projected = elementSlot σ ty w' z projected :=
    map_ofNat_inj (congrArg ObservedPart.number h2)
  have hb : belowAt σ (fun _ => none) e base ty w z projected =
      belowAt σ (fun _ => none) e base ty w' z projected ∧
      ∀ p ∈ belowAt σ (fun _ => none) e base ty w z projected, (p.support || p.typed) = true := by
    have ht' : ∀ p ∈ belowAt σ i r base ty w z projected, p.typed = true := fun p hp =>
      ht p (List.mem_append_right _ (List.mem_cons_of_mem _ hp))
    unfold belowAt at h3 ht' ⊢
    rw [← hs] at h3 ⊢
    cases hk : elementSlot σ ty w z projected with
    | none => exact ⟨rfl, fun _ hp => nomatch hp⟩
    | some k =>
      cases he : σ.element ty with
      | none => exact ⟨rfl, fun _ hp => nomatch hp⟩
      | some el =>
        rw [hk, he] at h3 ht'
        exact ih _ _ _ _ ⟨h3, ht'⟩
  refine ⟨?_, ?_⟩
  · rw [index_form, index_form, h1, h2, hb.1]
  · intro p hp
    rw [index_form] at hp
    rcases List.mem_append.1 hp with hp | hp
    · rw [(wordsAt_words base ty w z projected p hp).2.1]
      rfl
    · rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      · exact hb.2 p hp

/-- What the lookup of the element at `z` lists of a word the measure `len`
lists: of the length, whether it admits the position. -/
def passedLength (σ : StateSetting) (ty : σ.Ty) (c : Owned) (base : Path) (z : Int) (x : ObservedPart) :
    ObservedPart :=
  if (σ.measurePath ty c "len").map (fun p => base ++ p) = some x.path then
    { x with value := none, lookup := some (z, lengthAdmits x.value z) }
  else x

theorem passed_word (laws : StateLaws σ) (ty : σ.Ty) (c a : Owned) (base : Path) (z : Int) (p : Path) :
    ({ path := base ++ p, value := listedValue σ ty a (.slot z) p, support := true, descriptor := true,
       lookup := lookupOf σ ty a (.slot z) p } : ObservedPart) =
      passedLength σ ty c base z
        { path := base ++ p, value := listedValue σ ty a (.measure "len") p, support := true, descriptor := true,
          lookup := lookupOf σ ty a (.measure "len") p } := by
  have hw : listedValue σ ty a (.measure "len") p = a.at? p := listedValue_whole rfl
  rw [hw]
  unfold passedLength
  dsimp only
  rw [laws.measure_path ty "len" c a]
  by_cases hm : σ.measurePath ty a "len" = some p
  · have hp : (σ.measurePath ty a "len").map (fun p => base ++ p) = some (base ++ p) := by rw [hm]; rfl
    have e1 : lookupOf σ ty a (.slot z) p = some (z, lengthAdmits (a.at? p) z) := ite_eq_left hm
    have e2 : listedValue σ ty a (.slot z) p = none := by
      unfold listedValue
      rw [e1]
      rfl
    rw [ite_eq_left hp, e1, e2]
  · have hp : ¬ (σ.measurePath ty a "len").map (fun p => base ++ p) = some (base ++ p) := by
      intro h
      obtain ⟨p', h1, h2⟩ := Option.map_eq_some_iff.1 h
      exact hm (by rw [h1, List.append_cancel_left h2])
    have e1 : lookupOf σ ty a (.slot z) p = none := ite_eq_right hm
    rw [ite_eq_right hp, listedValue_whole e1, e1]
    rfl

/-- An offset outside the length selects nothing and reads what the length
reads, but of the length only that it does not admit the offset. -/
theorem outside (laws : StateLaws σ) (c : Owned) {base : Path} {ty : σ.Ty} {w : Option Owned} {z : Int} {projected : Bool}
    (hz : ∀ n, countOf σ projected ty w = some n → ¬ (0 ≤ z ∧ z < n)) :
    elementSlot σ ty w z projected = none ∧
      wordsAt σ base ty w z projected =
        if (σ.element ty).isSome then
          (layoutWords σ projected base ty w (.measure "len")).map (passedLength σ ty c base z) else [] := by
  cases he : σ.element ty with
  | none => exact ⟨by simp only [elementSlot, he, Option.bind_none], by simp [wordsAt, he]⟩
  | some el =>
    have hs : slotOf σ projected ty w z = none ∧
        layoutWords σ projected base ty w (.slot z) =
          (layoutWords σ projected base ty w (.measure "len")).map (passedLength σ ty c base z) := by
      cases w with
      | none => exact ⟨rfl, rfl⟩
      | some a =>
        cases projected with
        | true =>
          have hn := hz (Int.ofNat a.partCount) rfl
          have hc : ¬ (0 ≤ z ∧ z.toNat < a.partCount) := by
            intro hc
            apply hn
            refine ⟨hc.1, ?_⟩
            have h1 := hc.1
            have h2 := hc.2
            show z < (a.partCount : Int)
            omega
          refine ⟨?_, rfl⟩
          show (if 0 ≤ z ∧ z.toNat < a.partCount then some z.toNat else none) = none
          exact ite_eq_right hc
        | false =>
          obtain ⟨h1, h2⟩ := laws.slot_outside ty el a z he fun n hn => hz n hn
          refine ⟨h1, ?_⟩
          have hp : layoutPaths σ ty a (.slot z) = layoutPaths σ ty a (.measure "len") := by
            unfold layoutPaths
            rw [h2]
          show (layoutPaths σ ty a (.slot z)).map _ = ((layoutPaths σ ty a (.measure "len")).map _).map _
          rw [hp, List.map_map]
          exact List.map_congr_left fun p _ => passed_word laws ty c a base z p
    exact ⟨by simp only [elementSlot, he, Option.bind_some, hs.1], by simp [wordsAt, he, hs.2]⟩

/-- Agreement along a formal's list gives agreement along a clause's steps
that the list covers. -/
theorem refine_to (laws : StateLaws σ) (i : String → Option Int) {tail r e : ObservationPath}
    (last : ∀ (base : Path) (ty : σ.Ty) (w w' : Option Owned) (projected : Bool), (projected = true → tail = []) →
      Listed σ i [] base ty w w' projected → Same σ tail base ty w w' projected)
    (hle : StepsUpTo tail r e) :
    (∀ s ∈ r, Plain s = true) → ∀ (base : Path) (ty : σ.Ty) (w w' : Option Owned) (projected : Bool),
      (projected = true → r = [] → tail = []) →
      Listed σ i r base ty w w' projected → Same σ e base ty w w' projected := by
  induction hle with
  | nil => exact fun _ base ty w w' projected start h => last base ty w w' projected (fun e => start e rfl) h
  | lost =>
    intro _ base ty w w' projected _ h
    have := h.2
    rw [observe_missing] at this
    exact nomatch this _ List.mem_cons_self
  | missing =>
    intro _ base ty w w' projected _ _
    refine ⟨by rw [observe_missing, observe_missing], ?_⟩
    intro p hp
    rw [observe_missing] at hp
    rw [List.mem_singleton.1 hp]
    rfl
  | @measure r e m =>
    intro _ base ty w w' projected _ h
    obtain ⟨heq, ht⟩ := h
    rw [measure_form i (fun _ => none) m r e base ty w projected] at heq ht
    rw [measure_form i (fun _ => none) m r e base ty w' projected] at heq
    exact ⟨heq, fun p hp => by rw [ht p hp, Bool.or_true]⟩
  | @field r e f _ ih =>
    intro hP base ty w w' projected _ h
    have hP' : ∀ s ∈ r, Plain s = true := fun s hs => hP s (List.mem_cons_of_mem _ hs)
    obtain ⟨heq, ht⟩ := h
    cases hf : σ.field ty f with
    | none =>
      refine ⟨by rw [step_field_none _ f e base ty w projected hf, step_field_none _ f e base ty w' projected hf], ?_⟩
      intro p hp
      rw [step_field_none _ f e base ty w projected hf] at hp
      rw [List.mem_singleton.1 hp]
      rfl
    | some q =>
      obtain ⟨k, el⟩ := q
      rw [step_field i f r base ty el k w projected hf] at heq ht
      rw [step_field i f r base ty el k w' projected hf] at heq
      have apart : ∀ x : Option Owned, observePath σ i r (base ++ [k]) el x false ≠ [absentPart base] := by
        intro x he
        have := (observe_shape i r hP' (base ++ [k]) el x).2.2 (absentPart base) (by
          rw [he]
          exact List.mem_cons_self)
        simp only [absentPart, List.length_append, List.length_singleton] at this
        omega
      unfold Same
      rw [step_field _ f e base ty el k w projected hf, step_field _ f e base ty el k w' projected hf]
      cases w with
      | none =>
        cases w' with
        | none =>
          refine ⟨rfl, ?_⟩
          intro p hp
          have hp : p ∈ [absentPart base] := hp
          rw [List.mem_singleton.1 hp]
          rfl
        | some b => exact absurd heq.symm (apart _)
      | some a =>
        cases w' with
        | none => exact absurd heq (apart _)
        | some b => exact ih hP' _ _ _ _ false (fun e => nomatch e) ⟨heq, ht⟩
  | @payload r e u f _ ih =>
    intro hP base ty w w' projected _ h
    have hP' : ∀ s ∈ r, Plain s = true := fun s hs => hP s (List.mem_cons_of_mem _ hs)
    obtain ⟨heq, ht⟩ := h
    by_cases hn : ∀ vs k el, σ.variants ty = some vs → σ.payloadField ty u f = some (k, el) → False
    · rw [payload_none i u f r base ty w projected hn, payload_none i u f r base ty w' projected hn] at heq
      unfold Same
      rw [payload_none _ u f e base ty w projected hn, payload_none _ u f e base ty w' projected hn]
      refine ⟨heq, ?_⟩
      intro p hp
      rw [List.mem_singleton.1 hp]
      rfl
    · cases hv : σ.variants ty with
      | none => exact (hn fun _ _ _ h => by rw [hv] at h; cases h).elim
      | some vs =>
        cases hp : σ.payloadField ty u f with
        | none => exact (hn fun _ _ _ _ h => by rw [hp] at h; cases h).elim
        | some q =>
          obtain ⟨k, el⟩ := q
          rw [payload_form i u f r base ty el k vs w projected hv hp] at heq ht
          rw [payload_form i u f r base ty el k vs w' projected hv hp] at heq
          obtain ⟨h1, h2⟩ := List.cons.inj heq
          have htag : w.bind Owned.tag? = w'.bind Owned.tag? :=
            map_ofNat_inj (congrArg ObservedPart.number h1)
          have there : w.isSome = w'.isSome := congrArg ObservedPart.present h1
          have ht' := fun p hp => ht p (List.mem_cons_of_mem _ hp)
          unfold Same
          rw [payload_form _ u f e base ty el k vs w projected hv hp,
            payload_form _ u f e base ty el k vs w' projected hv hp, ← htag, ← there]
          rw [← htag] at h2
          cases hc : ((w.bind Owned.tag?).isSome && indexIn u vs == w.bind Owned.tag?) with
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            refine ⟨trivial, ?_⟩
            intro p hp
            rw [List.mem_singleton.1 hp]
            rfl
          | true =>
            rw [hc] at h2 ht'
            simp only [ite_true] at h2 ht' ⊢
            obtain ⟨h3, h4⟩ := ih hP' _ _ _ _ false (fun e => nomatch e) ⟨h2, ht'⟩
            refine ⟨by rw [h3], ?_⟩
            intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            · rfl
            · exact h4 p hp
  | @index r e z _ ih =>
    intro hP base ty w w' projected _ h
    exact refine_index (fun b t x x' hx => ih (fun s hs => hP s (List.mem_cons_of_mem _ hs)) b t x x' false
      (fun e => nomatch e) hx) h
  | @every r e z _ ih =>
    intro hP base ty w w' projected _ h
    have hP' : ∀ s ∈ r, Plain s = true := fun s hs => hP s (List.mem_cons_of_mem _ hs)
    obtain ⟨heq, ht⟩ := h
    rw [step_every] at ht
    rw [step_every, step_every] at heq
    obtain ⟨h1, h2, h3⟩ := ReadMapProof.split_desc _ _ _ _ _ _
      (fun p hp => (layoutWords_words base ty w _ projected p hp).1)
      (fun p hp => (layoutWords_words base ty w' _ projected p hp).1) rfl rfl heq
    have hn : countOf σ projected ty w = countOf σ projected ty w' := congrArg ObservedPart.number h2
    rw [← hn] at h3
    by_cases hin : ∃ n, countOf σ projected ty w = some n ∧ 0 ≤ z ∧ z < n
    · obtain ⟨n, hl, h0, hz⟩ := hin
      have hk : z.toNat ∈ List.range ((countOf σ projected ty w).getD 0).toNat := by
        rw [List.mem_range, hl]
        show z.toNat < n.toNat
        omega
      have hzk : Int.ofNat z.toNat = z := Int.toNat_of_nonneg h0
      have hblock := blocks_inj _ (fun k _ => index_block i hP' base ty w (Int.ofNat k) projected)
        (fun k _ => index_block i hP' base ty w' (Int.ofNat k) projected) h3 z.toNat hk
      have htyped : ∀ p ∈ observePath σ i (.index (Int.ofNat z.toNat) :: r) base ty w projected,
          p.typed = true := fun p hp =>
        ht p (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨z.toNat, hk, hp⟩)))
      rw [hzk] at hblock htyped
      exact refine_index (fun b t x x' hx => ih hP' b t x x' false (fun e => nomatch e) hx) ⟨hblock, htyped⟩
    · have ho := outside laws .unit (base := base) (z := z) fun n hl hz => hin ⟨n, hl, hz⟩
      have ho' := outside laws .unit (base := base) (z := z) fun n hl hz => hin ⟨n, hn.trans hl, hz⟩
      have form : ∀ x : Option Owned, elementSlot σ ty x z projected = none →
          observePath σ (fun _ => none) (.index z :: e) base ty x projected =
            wordsAt σ base ty x z projected ++ [absentPart base] := by
        intro x hx
        rw [index_form]
        unfold belowAt
        rw [hx]
        rfl
      refine ⟨by rw [form w ho.1, form w' ho'.1, ho.2, ho'.2, h1], ?_⟩
      intro p hp
      rw [form w ho.1] at hp
      rcases List.mem_append.1 hp with hp | hp
      · rw [(wordsAt_words base ty w z projected p hp).2.1]
        rfl
      · rw [List.mem_singleton.1 hp]
        rfl

/-- The same of two that end at one place. -/
theorem refine (laws : StateLaws σ) (i : String → Option Int) {r e : ObservationPath} (hle : StepsLe r e)
    (plain : ∀ s ∈ r, Plain s = true) (base : Path) (ty : σ.Ty) (w w' : Option Owned) (projected : Bool)
    (h : Listed σ i r base ty w w' projected) : Same σ e base ty w w' projected := by
  refine refine_to laws i (fun base ty w w' projected _ h => ?_) hle plain base ty w w' projected (fun _ _ => rfl) h
  obtain ⟨heq, ht⟩ := h
  rw [nil_form i (fun _ => none) base ty w projected] at heq ht
  rw [nil_form i (fun _ => none) base ty w' projected] at heq
  exact ⟨heq, fun p hp => by rw [ht p hp, Bool.or_true]⟩

/-- The tag of a value known whole. -/
theorem tag_last (laws : StateLaws σ) (i : String → Option Int) (v : String) (base : Path) (ty : σ.Ty)
    (w w' : Option Owned) (projected : Bool) (start : projected = true → [ObservationStep.payload v ""] = [])
    (h : Listed σ i [] base ty w w' projected) : Same σ [.payload v ""] base ty w w' projected := by
  cases projected with
  | true => exact nomatch start rfl
  | false =>
    obtain ⟨heq, ht⟩ := h
    rw [observe_nil, observe_nil] at heq
    have same : w = w' := congrArg ObservedPart.value (List.cons.inj heq).1
    subst same
    refine ⟨rfl, fun p hp => ?_⟩
    rw [step_payload] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    cases hv : σ.variants ty with
    | none =>
      rw [hv] at hp
      exact absurd hp List.not_mem_nil
    | some vs =>
      cases hf : σ.payloadField ty v "" with
      | none =>
        rw [hv, hf] at hp
        exact absurd hp List.not_mem_nil
      | some q =>
        obtain ⟨k, el⟩ := q
        rw [hv, hf] at hp
        dsimp only at hp
        split at hp
        · next tag =>
          rw [observe_nil] at hp
          obtain rfl := List.mem_singleton.1 hp
          cases w with
          | none => rfl
          | some a =>
            have whole := ht { path := base, value := some a, typed := (some a).all fun x => typedHeld σ (.owned x) ty } (by
              rw [observe_nil]
              exact List.mem_singleton.2 rfl)
            have whole : typedHeld σ (.owned a) ty = true := whole
            show (false || Option.all (fun x => typedHeld σ (.owned x) el) (a.at? [k])) = true
            cases part : a.at? [k] with
            | none => rfl
            | some b =>
              have walk : walkPath σ (fun _ => none) a ty [.payload v ""] = some ([k], el) := by
                change (a.tag?.isSome && indexIn v vs == a.tag?) = true at tag
                rw [walkPath, hv, hf]
                dsimp only
                rw [ite_eq_left tag, part]
                rfl
              have valid := laws.parts (fun _ => none) a ty [.payload v ""] [k] el b
                (Bool.and_eq_true_iff.mp whole).2 walk part
              exact Bool.and_eq_true_iff.mpr ⟨inTypeRange_of_typed laws valid, valid⟩
        · exact absurd hp List.not_mem_nil

end Frozen
end StateProof
end Kernel
