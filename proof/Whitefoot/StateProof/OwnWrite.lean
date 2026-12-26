import Whitefoot.OwnProofs.Overlap
import Whitefoot.StateProof.Entry
import Whitefoot.StateProof.Writes.Observations

/-!
# A function's own write and the words another parameter's lookup reads

Finding an element reads words of its window: the length for one. Each
observation of a reference parameter's referent lists them as descriptors, and
`PlaceApart` asks that a write through another parameter leave them alone. The
comparison of the arguments at entry (`comparedApart`) does not ask it, since a
measure overlaps no slot [WIN-2]. This file proves it of a write one of the
function's own steps makes (`ownWrite_words`).

The write lies under a place the function's row writes (`attributedWrite`),
and that place does not cover the value the lookup is made in, which the
comparison excludes. So the write lies strictly inside that value, or apart
from it. Inside, a step names a part, and no word of a layout lies in a part
(`StateLaws.layout_apart`, `StateLaws.slots_apart`).

A call's row can name a measure, which is no part, so this says nothing of the
places a call writes.
-/

namespace Kernel
namespace StateProof
namespace OwnWrite

open Writes

variable {σ : StateSetting}

/-! ## The value a lookup is made in -/

/-- One step of an observation into a value. The elements of a range are
listed in the order of its capture, so there the path of one is its position
alone. -/
inductive Enters (σ : StateSetting) : Bool → Owned → σ.Ty → Path → σ.Ty → Prop
  | inside {a : Owned} {ty el : σ.Ty} {t : Path} : PartAt σ a ty t el → Enters σ false a ty t el
  | item {a : Owned} {ty el : σ.Ty} (k : Nat) : σ.element ty = some el → Enters σ true a ty [k] el
  | part {a : Owned} {ty el : σ.Ty} {s : ObservationStep} {t : Path} :
      ObservationStep.part σ a ty s = some (t, el) → Enters σ true a ty t el

/-- The steps of an observation lead from a content to the value `b`, of type
`u`, at the path `r`. -/
inductive Passes (σ : StateSetting) : Bool → Option Owned → σ.Ty → Path → Owned → σ.Ty → Prop
  | here (a : Owned) (ty : σ.Ty) : Passes σ false (some a) ty [] a ty
  | step {projected : Bool} {a b : Owned} {ty el u : σ.Ty} {t r : Path} :
      Enters σ projected a ty t el → Passes σ false (a.at? t) el r b u → Passes σ projected (some a) ty (t ++ r) b u

theorem enters_ne_nil {projected : Bool} {a : Owned} {ty el : σ.Ty} {t : Path} (h : Enters σ projected a ty t el) :
    t ≠ [] := by
  cases h with
  | inside h => exact partAt_ne_nil h
  | item k _ => exact List.cons_ne_nil _ _
  | part h => exact part_ne_nil h

theorem passes_ne_nil {w : Option Owned} {ty u : σ.Ty} {r : Path} {b : Owned} (h : Passes σ true w ty r b u) :
    r ≠ [] := by
  cases h with
  | step h _ => exact fun he => enters_ne_nil h (List.append_eq_nil_iff.1 he).1

/-- The part `x` is a word of the layout of a value the observation passes,
and the observation `L` has a part at that value, or one below it that is
compared for its value. -/
def WordOf (σ : StateSetting) (L : List ObservedPart) (projected : Bool) (w : Option Owned) (ty : σ.Ty) (base : Path)
    (x : ObservedPart) : Prop :=
  ∃ r b u q wd, Passes σ projected w ty r b u ∧ x.path = base ++ r ++ wd ∧ wd ∈ layoutPaths σ u b q ∧
    ∃ y ∈ L, y.descriptor = false ∧ (base ++ r) <+: y.path ∧ (y.support = true → y.path = base ++ r)

theorem WordOf.below {L L' : List ObservedPart} {projected : Bool} {a : Owned} {ty el : σ.Ty} {t base : Path}
    {x : ObservedPart} (h : Enters σ projected a ty t el) (hsub : ∀ y ∈ L, y ∈ L')
    (hw : WordOf σ L false (a.at? t) el (base ++ t) x) : WordOf σ L' projected (some a) ty base x := by
  obtain ⟨r, b, u, q, wd, hp, hx, hwd, y, hy, hd, hpre, hs⟩ := hw
  have hassoc : base ++ t ++ r = base ++ (t ++ r) := List.append_assoc _ _ _
  rw [hassoc] at hx hpre
  exact ⟨t ++ r, b, u, q, wd, .step h hp, hx, hwd, y, hsub y hy, hd, hpre, fun h => (hs h).trans hassoc⟩

theorem WordOf.here {L : List ObservedPart} {a : Owned} {ty : σ.Ty} {base : Path} {x y : ObservedPart}
    {q : LayoutQuery} (hx : x ∈ layoutWords σ false base ty (some a) q) (hy : y ∈ L) (hd : y.descriptor = false)
    (hpre : base <+: y.path) (hs : y.support = true → y.path = base) : WordOf σ L false (some a) ty base x := by
  rw [layoutWords_list] at hx
  obtain ⟨wd, hwd, he⟩ := List.mem_map.1 hx
  have h0 : base ++ [] = base := List.append_nil base
  refine ⟨[], a, ty, q, wd, .here a ty, ?_, hwd, y, hy, hd, ?_, ?_⟩
  · rw [h0, ← he]
  · rw [h0]
    exact hpre
  · rw [h0]
    exact hs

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

/-- Each word an observation lists is one of the layout of a value it passes,
and it has another part at that value or below it. -/
theorem observe_words (i : String → Option Int) : ∀ (o : ObservationPath) (base : Path) (ty : σ.Ty)
    (w : Option Owned) (projected : Bool), ∀ x ∈ observePath σ i o base ty w projected, x.descriptor = true →
      WordOf σ (observePath σ i o base ty w projected) projected w ty base x
  | [], base, ty, w, projected, x, hx, hd => by
    have hno : ∀ y : ObservedPart, y.descriptor = false → x = y → False := by
      intro y hy he
      rw [he, hy] at hd
      cases hd
    exfalso
    cases projected with
    | false =>
      rw [observe_nil, List.mem_singleton] at hx
      exact hno _ rfl hx
    | true =>
      cases he : σ.element ty with
      | none =>
        rw [elements_untyped i base ty w he, List.mem_singleton] at hx
        exact hno _ rfl hx
      | some el =>
        cases w with
        | none =>
          rw [observe_elements_none, List.mem_singleton] at hx
          exact hno _ rfl hx
        | some a =>
          rw [observe_elements i base ty el a he] at hx
          obtain ⟨k, _, hk⟩ := List.mem_map.1 hx
          exact hno _ rfl hk.symm
  | s :: o, base, ty, w, projected, x, hx, hd => by
    have ih := observe_words i o
    have hno : ∀ {C : Prop} (y : ObservedPart), y.descriptor = false → x = y → C := by
      intro C y hy he
      rw [he, hy] at hd
      cases hd
    -- The words of the value at `base`, beside a mark there.
    have hhere : ∀ (a : Owned) (q : LayoutQuery) (L : List ObservedPart) (y : ObservedPart), y ∈ L →
        y.descriptor = false → base <+: y.path → (y.support = true → y.path = base) →
        x ∈ layoutWords σ projected base ty (some a) q → WordOf σ L projected (some a) ty base x := by
      intro a q L y hy h1 h2 h3 h
      cases projected with
      | false => exact WordOf.here h hy h1 h2 h3
      | true =>
        have h' : x ∈ ([] : List ObservedPart) := h
        cases h'
    have hnone : ∀ q, ¬ x ∈ layoutWords σ projected base ty none q := by
      intro q h
      have h' : x ∈ ([] : List ObservedPart) := h
      cases h'
    -- An element at a slot.
    have hslot : ∀ (a : Owned) (el : σ.Ty) (k : Nat) (L : List ObservedPart), σ.element ty = some el →
        Enters σ projected a ty (slotAt σ projected ty k) el →
        (∀ y ∈ observePath σ i o (base ++ slotAt σ projected ty k) el (a.at? (slotAt σ projected ty k)) false,
          y ∈ L) →
        x ∈ observePath σ i o (base ++ slotAt σ projected ty k) el (a.at? (slotAt σ projected ty k)) false →
        WordOf σ L projected (some a) ty base x := by
      intro a el k L _ hent hsub h
      exact WordOf.below hent hsub (ih _ _ _ false x h hd)
    have hindex : ∀ (z : Int) (a : Owned) (L : List ObservedPart),
        (∀ y ∈ observePath σ i (.index z :: o) base ty (some a) projected, y ∈ L) →
        x ∈ observePath σ i (.index z :: o) base ty (some a) projected → WordOf σ L projected (some a) ty base x := by
      intro z a L hsub h
      cases he : σ.element ty with
      | none =>
        rw [step_index_none i z o base ty _ _ he, List.mem_singleton] at h
        exact hno _ rfl h
      | some el =>
        rw [step_index i z o base ty el _ _ he] at h hsub
        cases hk : slotOf σ projected ty (some a) z with
        | none =>
          rw [hk] at h hsub
          rcases List.mem_append.1 h with h | h
          · exact hhere a _ L (absentPart base) (hsub _ (List.mem_append_right _ List.mem_cons_self)) rfl
              (List.prefix_refl _) (fun _ => rfl) h
          · exact hno _ rfl (List.mem_singleton.1 h)
        | some k =>
          rw [hk] at h hsub
          rcases List.mem_append.1 h with h | h
          · exact hhere a _ L _ (hsub _ (List.mem_append_right _ List.mem_cons_self)) rfl
              (List.prefix_refl _) (fun _ => rfl) h
          · rcases List.mem_cons.1 h with h | h
            · exact hno _ rfl h
            · refine hslot a el k L he ?_
                (fun y hy => hsub y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))) h
              cases projected with
              | false =>
                have hk' : σ.slot ty a z = some k := hk
                exact .inside (.step (s := .index z) (by
                  simp only [ObservationStep.part, he, hk']
                  rfl))
              | true => exact .item k he
    have hstored : ∀ (a : Owned) (sel : SRowSelection) (ks : List Nat) (k : Nat) (L : List ObservedPart),
        (projected = false → σ.rowSlots ty a sel i = some ks) → k ∈ ks →
        (∀ y ∈ storedParts σ i o base ty (some a) projected k, y ∈ L) →
        x ∈ storedParts σ i o base ty (some a) projected k → WordOf σ L projected (some a) ty base x := by
      intro a sel ks k L hks hk hsub h
      cases he : σ.element ty with
      | none =>
        rw [stored_none i o base ty _ _ _ he, List.mem_singleton] at h
        exact hno _ rfl h
      | some el =>
        cases projected with
        | false =>
          rw [stored_whole i o base ty el a k he] at h hsub
          rcases List.mem_cons.1 h with h | h
          · exact hno _ rfl h
          · exact hslot a el k L he (.inside (.slot he (hks rfl) hk))
              (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) h
        | true =>
          rw [stored_slot i o base ty el a k he] at h hsub
          by_cases hc : k < a.partCount
          · rw [ite_eq_left hc] at h hsub
            rcases List.mem_cons.1 h with h | h
            · exact hno _ rfl h
            · exact hslot a el k L he (.item k he) (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) h
          · rw [ite_eq_right hc, List.mem_singleton] at h
            exact hno _ rfl h
    cases s with
    | missing =>
      rw [observe_missing, List.mem_singleton] at hx
      exact hno _ rfl hx
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [step_field_none i f o base ty w projected hf, List.mem_singleton] at hx
        exact hno _ rfl hx
      | some e =>
        rw [step_field i f o base ty e.2 e.1 w projected hf] at hx ⊢
        cases w with
        | none => exact hno _ rfl (List.mem_singleton.1 hx)
        | some a =>
          have hp : ObservationStep.part σ a ty (.field f) = some ([e.1], e.2) := by
            simp only [ObservationStep.part, hf, Option.map_some]
          have hent : Enters σ projected a ty [e.1] e.2 := by
            cases projected with
            | false => exact .inside (.step hp)
            | true => exact .part hp
          exact WordOf.below hent (fun _ h => h) (ih _ _ _ false x hx hd)
    | payload u f =>
      rw [step_payload] at hx ⊢
      rcases List.mem_cons.1 hx with h | h
      · exact hno _ rfl h
      · cases hv : σ.variants ty with
        | none =>
          rw [hv] at h
          cases h
        | some vs =>
          cases hf : σ.payloadField ty u f with
          | none =>
            rw [hv, hf] at h
            cases h
          | some e =>
            rw [hv, hf] at h
            by_cases hc : ((w.bind Owned.tag?).isSome && indexIn u vs == w.bind Owned.tag?) = true
            · cases w with
              | none => cases hc
              | some a =>
                have hp : ObservationStep.part σ a ty (.payload u f) = some ([e.1], e.2) := by
                  simp only [ObservationStep.part, hv, hf]
                  exact ite_eq_left hc
                have hent : Enters σ projected a ty [e.1] e.2 := by
                  cases projected with
                  | false => exact .inside (.step hp)
                  | true => exact .part hp
                have h' : x ∈ observePath σ i o (base ++ [e.1]) e.2 (a.at? [e.1]) false := by
                  dsimp only at h
                  rw [ite_eq_left hc] at h
                  exact h
                refine WordOf.below hent (fun y hy => List.mem_cons_of_mem _ ?_) (ih _ _ _ false x h' hd)
                dsimp only
                rw [ite_eq_left hc]
                exact hy
            · dsimp only at h
              rw [ite_eq_right hc] at h
              cases h
    | index z =>
      cases w with
      | none =>
        rw [observe_index_none, List.mem_singleton] at hx
        exact hno _ rfl hx
      | some a => exact hindex z a _ (fun _ h => h) hx
    | measure m =>
      cases projected with
      | true =>
        rw [step_length, List.mem_singleton] at hx
        exact hno _ rfl hx
      | false =>
        rw [step_measure] at hx ⊢
        rcases List.mem_append.1 hx with h | h
        · cases w with
          | none => exact absurd h (hnone _)
          | some a =>
            refine hhere a _ _ _ (List.mem_append_right _ (List.mem_singleton.2 rfl)) rfl
              (List.prefix_append _ _) (fun hs => ?_) h
            have hs' : (σ.measurePath ty a m).isNone = true := hs
            have hn : σ.measurePath ty a m = none := Option.isNone_iff_eq_none.1 hs'
            show base ++ (σ.measurePath ty a m).getD [] = base
            rw [hn]
            exact List.append_nil _
        · exact hno _ rfl (List.mem_singleton.1 h)
    | every =>
      rw [step_every] at hx ⊢
      rcases List.mem_append.1 hx with h | h
      · cases w with
        | none => exact absurd h (hnone _)
        | some a =>
          exact hhere a _ _ _ (List.mem_append_right _ List.mem_cons_self) rfl (List.prefix_refl _) (fun _ => rfl) h
      · rcases List.mem_cons.1 h with h | h
        · exact hno _ rfl h
        · obtain ⟨j, hj, hin⟩ := List.mem_flatMap.1 h
          cases w with
          | none =>
            rw [observe_index_none, List.mem_singleton] at hin
            exact hno _ rfl hin
          | some a =>
            exact hindex _ a _ (fun y hy => List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, hj, hy⟩))) hin
    | group sel =>
      rw [step_group] at hx ⊢
      cases hps : positionsOf σ i projected ty w sel with
      | none =>
        rw [hps] at hx
        rcases List.mem_append.1 hx with h | h
        · cases w with
          | none => cases sel <;> first | exact absurd h (hnone _) | cases h
          | some a =>
            refine hhere a (.group i sel) _ { absentPart base with typed := false }
              (List.mem_append_right _ (List.mem_singleton.2 rfl)) rfl (List.prefix_refl _) (fun _ => rfl) ?_
            cases sel <;> first | exact h | cases h
        · exact hno _ rfl (List.mem_singleton.1 h)
      | some ks =>
        rw [hps] at hx
        cases w with
        | none => cases hps
        | some a =>
          rcases List.mem_append.1 hx with h | h
          · refine hhere a (.group i sel) _ (absentPart base)
              (List.mem_append_right _ List.mem_cons_self) rfl (List.prefix_refl _) (fun _ => rfl) ?_
            cases sel <;> first | exact h | cases h
          · rcases List.mem_cons.1 h with h | h
            · exact hno _ rfl h
            · obtain ⟨k, hk, hin⟩ := List.mem_flatMap.1 h
              have hsub : ∀ y ∈ selectedParts σ i o base ty (some a) projected sel k,
                  y ∈ positionWords σ i projected base ty (some a) sel ++
                    (absentPart base :: ks.flatMap fun k => selectedParts σ i o base ty (some a) projected sel k) :=
                fun y hy => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, hk, hy⟩))
              by_cases hs : ∃ lo hi, sel = .interval lo hi
              · obtain ⟨lo, hi, rfl⟩ := hs
                exact hindex _ a _ hsub hin
              · have hne : ∀ lo hi, sel ≠ .interval lo hi := fun lo hi h => hs ⟨lo, hi, h⟩
                rw [positionsOf_slots hne] at hps
                rw [selectedParts_slots hne] at hin hsub
                refine hstored a sel ks k _ (fun hp => ?_) hk hsub hin
                subst hp
                exact hps

/-! ## The places of an observation -/

/-- The value an observation passes at `r` and its parts below `r` lie in the
store as their paths do. -/
theorem physical_below {h : Held} {x : ObservedPart} {r wd : Path} {z : Place}
    (hr : heldRange h = true → r ≠ []) (hx : x.path = r ++ wd) (hz : physicalObservation h x = some z) :
    ∃ b : Place, z = b.below wd ∧ ∀ (y : ObservedPart) (s : Path), y.path = r ++ s →
      physicalObservation h y = some (b.below s) := by
  cases h with
  | ref p _ =>
    refine ⟨p.below r, ?_, fun y s hy => ?_⟩
    · have h1 : (⟨p.root, p.path ++ x.path⟩ : Place) = z := Option.some.inj hz
      rw [← h1, hx]
      simp only [Place.below, List.append_assoc]
    · show some (⟨p.root, p.path ++ y.path⟩ : Place) = _
      rw [hy]
      simp only [Place.below, List.append_assoc]
  | range b es ks =>
    cases r with
    | nil => exact absurd rfl (hr rfl)
    | cons j r =>
      have h1 : (es[j]?.map fun p => (⟨p.root, p.path ++ (r ++ wd)⟩ : Place)) = some z := by
        rw [← hz]
        unfold physicalObservation
        rw [hx]
        rfl
      obtain ⟨p, hp, h2⟩ := Option.map_eq_some_iff.1 h1
      refine ⟨p.below r, ?_, fun y s hy => ?_⟩
      · rw [← h2]
        simp only [Place.below, List.append_assoc]
      · unfold physicalObservation
        rw [hy]
        show (es[j]?.map fun p => (⟨p.root, p.path ++ (r ++ s)⟩ : Place)) = _
        rw [hp]
        simp only [Option.map_some, Place.below, List.append_assoc]
  | _ => cases hz

/-! ## The comparison at entry, and the write -/

/-- Two parts of a comparison were compared, in one order or the other. -/
theorem separated_pair : ∀ {l : List ComparedPart}, ComparedPart.separated l = true → ∀ {e f : ComparedPart},
    e ∈ l → f ∈ l → e.argument ≠ f.argument → e.compatible f = true ∨ f.compatible e = true
  | [], _, _, _, he, _, _ => by cases he
  | g :: rest, h, e, f, he, hf, hne => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (show (rest.all g.compatible && ComparedPart.separated rest) = true from h)
    rcases List.mem_cons.1 he with he | he
    · rcases List.mem_cons.1 hf with hf | hf
      · exact absurd (by rw [he, hf]) hne
      · rw [he]
        exact Or.inl (List.all_eq_true.1 h1 f hf)
    · rcases List.mem_cons.1 hf with hf | hf
      · rw [hf]
        exact Or.inr (List.all_eq_true.1 h1 e he)
      · exact separated_pair h2 he hf hne

/-- A part written through one argument covers no mark of another's
traversal, and overlaps no part of another's that is compared for its value. -/
theorem compared_write {parts : List ComparedPart} (hs : ComparedPart.separated parts = true) {e f : ComparedPart}
    (he : e ∈ parts) (hf : f ∈ parts) (hne : e.argument ≠ f.argument) (hw : e.writes = true)
    (hed : e.descriptor = false) (hes : e.support = false) (hfd : f.descriptor = false) :
    (f.support = true → e.place.covers f.place = false) ∧ (f.support = false → e.place.overlaps f.place = false) := by
  have hne' : (e.argument == f.argument) = false := beq_eq_false_iff_ne.2 hne
  have hne'' : (f.argument == e.argument) = false := beq_eq_false_iff_ne.2 fun h => hne h.symm
  rcases separated_pair hs he hf hne with h | h
  · unfold ComparedPart.compatible at h
    simp only [hw, hed, hes, hfd, hne', Bool.not_true, Bool.false_and, Bool.or_self, Bool.false_eq_true,
      ite_false] at h
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · simpa [hs] using h
    · simpa [hs] using h
  · unfold ComparedPart.compatible at h
    simp only [hw, hed, hes, hfd, hne'', Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_self,
      Bool.false_eq_true, ite_false] at h
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · simpa [hs] using h
    · rw [overlaps_comm]
      simpa [hs] using h

/-- What the comparison of the arguments at entry (`comparisonParts`) still
says where a step writes under the declared place `q` of the parameter
`writer`: the place lies under one the comparison had as written, and each
part the observations of the parameter `d` show now, but for the words of
lookups, is one it compared. At entry it holds by the definition of the
comparison. Later it holds as long as no lookup of either row selects another
place than it did, which `PlaceApart` of each write in between gives. -/
def stillCompared (st : State σ) (a : ArrivalAt σ) (parts : List ComparedPart) (writer : String) (q : Place)
    (d : FormalReads) (ty : σ.Ty) (h : Held) : Bool :=
  parts.any (fun e => e.argument == writer && e.writes && !e.descriptor && !e.support && e.place.covers q) &&
    (observed st d (a.inputs d) a.entry ty (captureContents a.store h)).all fun part => part.descriptor ||
      (physicalObservation h part).all fun z =>
        parts.any fun e => e.argument == d.parameter && !e.descriptor && e.place == z && e.support == part.support

/-- Where a write lies strictly inside a value an observation of the
parameter `d` passes, it lies in a part of that value. The place a step
writes is named by a path of fields, payload fields and subscripts, each of
which names a part (`PartAt`), and a measure is none of these. -/
def InsideAPart (a : ArrivalAt σ) (d : FormalReads) (ty : σ.Ty) (h : Held) (p : Place) : Prop :=
  ∀ r b u (at_ : ObservedPart) base, Passes σ d.mode.isSome (captureContents a.store h) ty r b u → at_.path = r →
    physicalObservation h at_ = some base → base.covers p = true → p ≠ base →
    ∃ s el, PartAt σ b u s el ∧ (base.below s).covers p = true

/-- A step's write overlaps no word a lookup of another parameter reads, where
the place `q` it lies under covers no other part an observation of that
parameter has. -/
theorem word_apart (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {d : FormalReads} {ty : σ.Ty} {h : Held}
    {p q : Place}
    (hrest : ∀ y ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h), y.descriptor = false →
      ∀ z, physicalObservation h y = some z → q.covers z = false)
    (hq : q.covers p = true) (hmode : heldRange h = d.mode.isSome) (hin : InsideAPart a d ty h p) :
    ∀ part ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h), part.descriptor = true →
      ∀ z, physicalObservation h part = some z → z.overlaps p = false := by
  intro part hpart hd z hz
  obtain ⟨L, hL, hx⟩ := List.mem_flatten.1 (show part ∈ (observedEach st d (a.inputs d) a.entry ty
    (captureContents a.store h)).flatten from hpart)
  obtain ⟨o, ho, hLe⟩ := List.mem_map.1 hL
  rw [← hLe] at hx
  obtain ⟨r, b, u, lq, wd, hpass, hpath, hwd, y, hy, hyd, hypre, hysup⟩ :=
    observe_words _ o [] ty (captureContents a.store h) d.mode.isSome part hx hd
  rw [List.nil_append] at hpath hypre hysup
  have hr : heldRange h = true → r ≠ [] := by
    intro hh
    rw [hmode] at hh
    rw [hh] at hpass
    exact passes_ne_nil hpass
  obtain ⟨base, hzb, hbelow⟩ := physical_below hr hpath hz
  -- The value the lookup is made in is not covered by the place `q`.
  have hfree : q.covers base = false := by
    cases hc : q.covers base with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨s, hs⟩ := hypre
      have hymem : y ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h) := by
        refine List.mem_flatten.2 ⟨L, hL, ?_⟩
        rw [← hLe]
        exact hy
      have h1 := hrest y hymem hyd _ (hbelow y s hs.symm)
      rw [ov_covers_trans hc (ov_covers_below base s)] at h1
      cases h1
  have hword : ∀ s el, PartAt σ b u s el → (base.below s).covers p = true →
      ¬ (z.covers p = true ∨ p.covers z = true) := by
    intro s el hs hsp hov
    have h1 := pathsApart_iff.1 ((part_apart laws hs).2.1 lq wd hwd)
    obtain ⟨hr1, hp1⟩ := covers_iff.1 hsp
    have hp1' : base.path ++ s <+: p.path := hp1
    rcases hov with hov | hov
    · obtain ⟨_, hp2⟩ := covers_iff.1 hov
      rw [hzb] at hp2
      have hp2' : base.path ++ wd <+: p.path := hp2
      rcases List.prefix_or_prefix_of_prefix hp1' hp2' with h2 | h2
      · exact h1.1 ((List.prefix_append_right_inj _).1 h2)
      · exact h1.2 ((List.prefix_append_right_inj _).1 h2)
    · obtain ⟨_, hp2⟩ := covers_iff.1 hov
      rw [hzb] at hp2
      have hp2' : p.path <+: base.path ++ wd := hp2
      exact h1.1 ((List.prefix_append_right_inj _).1 (hp1'.trans hp2'))
  cases hov : z.overlaps p with
  | false => rfl
  | true =>
    exfalso
    have hov' : z.covers p = true ∨ p.covers z = true := Bool.or_eq_true_iff.1 hov
    have hbz : base.covers z = true := by
      rw [hzb]
      exact ov_covers_below base wd
    have hbp : base.covers p = true := by
      rcases hov' with h1 | h1
      · exact ov_covers_trans hbz h1
      · obtain ⟨r1, p1⟩ := covers_iff.1 hbz
        obtain ⟨r2, p2⟩ := covers_iff.1 h1
        rcases List.prefix_or_prefix_of_prefix p1 p2 with h2 | h2
        · exact covers_iff.2 ⟨r2.symm.trans r1, h2⟩
        · have h3 : p.covers base = true := covers_iff.2 ⟨r1.symm.trans r2, h2⟩
          rw [ov_covers_trans hq h3] at hfree
          cases hfree
    have hnb : p ≠ base := by
      intro h1
      rw [h1, hfree] at hq
      cases hq
    have hself : physicalObservation h ({ path := r } : ObservedPart) = some (base.below []) :=
      hbelow _ [] (List.append_nil r).symm
    have hnil : base.below [] = base := by
      simp only [Place.below, List.append_nil]
    rw [hnil] at hself
    obtain ⟨s, el, hs, hsp⟩ := hin r b u { path := r } base hpass rfl hself hbp hnb
    exact hword s el hs hsp hov'

/-- A step's write overlaps no word a lookup of another parameter reads. The
comparison of the arguments at entry gives it, so a row that writes an
element through one parameter and looks one up through another needs no
declared read of the length for it.

`p` is the place written, under the declared place `q` of `writer`. -/
theorem ownWrite_words (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {parts : List ComparedPart}
    {writer : String} {d : FormalReads} {ty : σ.Ty} {h : Held} {p q : Place}
    (hsep : ComparedPart.separated parts = true) (hne : writer ≠ d.parameter)
    (hstill : stillCompared st a parts writer q d ty h = true) (hq : q.covers p = true)
    (hmode : heldRange h = d.mode.isSome) (hin : InsideAPart a d ty h p) :
    ∀ part ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h), part.descriptor = true →
      ∀ z, physicalObservation h part = some z → z.overlaps p = false := by
  obtain ⟨hw, hread⟩ := Bool.and_eq_true_iff.1 hstill
  obtain ⟨e, he, hew⟩ := List.any_eq_true.1 hw
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hew
  obtain ⟨⟨⟨⟨hea, hewr⟩, hed⟩, hes⟩, heq⟩ := hew
  refine word_apart laws ?_ hq hmode hin
  intro y hymem hyd z hyz
  cases hc : q.covers z with
  | false => rfl
  | true =>
    exfalso
    have h1 := List.all_eq_true.1 hread y hymem
    rw [hyd, Bool.false_or, hyz] at h1
    obtain ⟨f, hf, hfy⟩ := List.any_eq_true.1 (show parts.any (fun e => e.argument == d.parameter &&
      !e.descriptor && e.place == z && e.support == y.support) = true from h1)
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hfy
    obtain ⟨⟨⟨hfa, hfd⟩, hfp⟩, hfs⟩ := hfy
    obtain ⟨h2, h3⟩ := compared_write hsep he hf (by rw [hea, hfa]; exact hne) hewr hed hes hfd
    have hcov : e.place.covers z = true := ov_covers_trans heq hc
    cases hsup : y.support with
    | true =>
      have h4 := h2 (hfs.trans hsup)
      rw [hfp, hcov] at h4
      cases h4
    | false =>
      have h4 := h3 (hfs.trans hsup)
      unfold Place.overlaps at h4
      rw [hfp, hcov, Bool.true_or] at h4
      cases h4

end OwnWrite
end StateProof
end Kernel
