module

public import Whitefoot.StateProof.ObservedAlong
public import Whitefoot.StateProof.TypedPath
public import Whitefoot.StateProof.UnderRow

/-!
# What another parameter observes part of the way along a row

`RowApartOn` speaks of the store of the machine that runs a row. An act of the
row may come after writes of the same row, so a state observes the other
parameter in a later store. `observed_away` still holds a place apart from
what is observed there. A part observed on chapter 9's path of the
machine's store is apart by the entries. Any other part lies below a place the
row has written since, which the path meets in the machine's store. A place
written through another parameter than the one observed is not met, by the same
entries. One written through the observed parameter itself is apart from the
new write, since the two lie under written entries of two parameters. A word of
a window lies outside the window's slots, and a typed write that does not cover
the window lies in its slots or apart from it.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace UnderRow

open Writes PlacesAgree RegionReads PlacesSeen MidRow TypedPath

variable {σ : StateSetting} {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation}
  {idx : String → Option Int}

/-- What a state asks of a part it observes at `z` when a write goes to `p`: the
write does not cover it, and does not overlap it where it is more than a mark. -/
def Spared (p : Place) (y : ObservedPart) (z : Place) : Prop :=
  p.covers z = false ∧ (y.prefixOnly = false → p.overlaps z = false)

theorem Spared.of_apart {p z : Place} {y : ObservedPart} (h : p.overlaps z = false) : Spared p y z :=
  ⟨(Bool.or_eq_false_iff.1 h).1, fun _ => h⟩

theorem Spared.under {p q z : Place} {y : ObservedPart} (h : Spared q y z) (under : q.covers p = true) :
    Spared p y z := by
  refine ⟨Bool.eq_false_iff.2 fun hc => Bool.eq_false_iff.1 h.1 (ov_covers_trans under hc), fun hp => ?_⟩
  exact ov_apart_of_covers (h.2 hp) under (ov_covers_refl z)

/-- A typed place under one that covers no beginning of the path overlaps no word
of a window the path leads to. -/
theorem word_away {rt : Root → Option T} {s t : Store} {x : Sel} {ts : List (StepR T)} {p q z : Place}
    (away : Away tc val s q x ts) (under : q.covers p = true) (typed : (RowEdit.addressTy tc t rt p).isSome = true)
    {y : ObservedPart} (word : WordIn tc rt val s t x ts y z) : p.overlaps z = false := by
  obtain ⟨k, c, b, e, _, i, rest, hc, addr, elem, _, hi, _, rfl⟩ := word
  obtain ⟨U, tp⟩ := Option.isSome_iff_exists.1 typed
  have free : p.covers c = false :=
    Bool.eq_false_iff.2 fun h => Bool.eq_false_iff.1 (away.2 k c hc) (ov_covers_trans under h)
  rcases under_window addr tp elem free with apart | ⟨j, more, rfl⟩
  · exact ov_apart_of_covers apart (ov_covers_refl p) (ov_covers_below c _)
  · cases ov : (c.below (Layout.slots :: j :: more)).overlaps (c.below (i :: rest)) with
    | false => rfl
    | true =>
      exfalso
      rcases Bool.or_eq_true_iff.1 ov with ov | ov
      · have h : c.path ++ Layout.slots :: j :: more <+: c.path ++ i :: rest := (ov_covers_iff.1 ov).2
        exact hi (List.cons_prefix_cons.1 ((List.prefix_append_right_inj _).1 h)).1.symm
      · have h : c.path ++ i :: rest <+: c.path ++ Layout.slots :: j :: more := (ov_covers_iff.1 ov).2
        exact hi (List.cons_prefix_cons.1 ((List.prefix_append_right_inj _).1 h)).1

/-- What is found on a path the written entry is away from is spared by a place under
the entry, or is a word of a window the path leads to. The places `D` written since are
met by no other parameter's path, and one written through this parameter is apart from
the entry. -/
theorem spared_or_word {rt : Root → Option T} {s t : Store} {D : List Place} {x : Sel} {ts : List (StepR T)}
    {p q z : Place} {y : ObservedPart} (away : Away tc val s q x ts)
    (since : ∀ e ∈ D, (∀ k w, StandsFrom tc val s x (ts.take k) (.one w) → e.covers w = false) ∨
      ∀ z, e.covers z = true → q.overlaps z = false)
    (under : q.covers p = true) (found : FoundBefore tc rt val s t D x ts y z) :
    Spared p y z ∨ WordIn tc rt val s t x ts y z := by
  rcases found with (lies | ⟨e, ⟨he, k, c, hc, at_⟩, cov⟩) | ⟨_, word⟩
  · exact Or.inl (Spared.under (lies.away away.1 away.2) under)
  · rcases since e he with none_ | apart
    · rw [none_ k c hc] at at_
      cases at_
    · exact Or.inl ((Spared.of_apart (apart z cov)).under under)
  · exact Or.inr word

/-- Each part the state observes of a parameter is found on a path one of its regions
goes the way of, in a store that the writes at the places `D` lead to from the store `s`
of the row's machine. -/
theorem observed_found (lawful : LawfulCells tc) {rt : Root → Option T} {s : Store} {D : List Place}
    {st : State σ} {a : ArrivalAt σ} (wrote : Wrote tc rt s D a.store) {d : FormalReads} {ty : σ.Ty} {h : Held}
    {x : Sel} {u : T} (sel : h.sel? = some x) (hmode : heldRange h = d.mode.isSome)
    (fit : ∀ q ∈ x.places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    (comes : ∀ q ∈ x.places, Comes tc rt s a.store q u) {P : List (StepR T) → Prop}
    (paths : ∀ o ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false, ∃ o' ts, ObservedAlong σ o o' ∧
      SeenFrom σ tc (Shaped tc) (fun n => frozenIndex st a.entry (a.inputs d) d (.name n)) val ty o' ts h ∧
        FromTyped tc u x ts ∧ P ts) :
    ∀ y ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h), y.typed = true →
      ∀ z, physicalObservation h y = some z →
        ∃ ts, FromTyped tc u x ts ∧ P ts ∧ FoundBefore tc rt val s a.store D x ts y z := by
  intro y hy ht z hz
  obtain ⟨L, hL, hy⟩ := List.mem_flatten.1 (show y ∈ (observedEach st d (a.inputs d) a.entry ty
    (captureContents a.store h)).flatten from hy)
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hL
  obtain ⟨o', ts, along, seen, path, says⟩ := paths o ho
  have hy := observed_along _ along _ _ _ _ hy
  refine ⟨ts, path, says, ?_⟩
  cases h with
  | owned => cases sel
  | ref b ks =>
    cases sel
    rw [← show false = d.mode.isSome from hmode] at hy
    obtain ⟨r, hr, found⟩ := seen_before lawful wrote fit path comes seen [] y hy ht
    have e : z = b.below r := by
      have hz' : some (⟨b.root, b.path ++ y.path⟩ : Place) = some z := hz
      rw [hr, List.nil_append] at hz'
      exact (Option.some.inj hz').symm
    rw [e]
    exact found
  | range b es ks =>
    cases sel
    rw [← show true = d.mode.isSome from hmode] at hy
    exact run_before lawful wrote fit path comes seen.1 seen.2 y hy ht z hz

/-- A typed place under the written entry is spared by each part the state observes
of the other parameter. -/
theorem observed_away (lawful : LawfulCells tc) {rt : Root → Option T} {s : Store} {D : List Place}
    {st : State σ} {a : ArrivalAt σ} (wrote : Wrote tc rt s D a.store) {d : FormalReads} {ty : σ.Ty} {h : Held}
    {x : Sel} {p q : Place} {u : T} (sel : h.sel? = some x) (hmode : heldRange h = d.mode.isSome)
    (fit : ∀ q ∈ x.places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    (comes : ∀ q ∈ x.places, Comes tc rt s a.store q u)
    (paths : ∀ o ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false, ∃ o' ts, ObservedAlong σ o o' ∧
      SeenFrom σ tc (Shaped tc) (fun n => frozenIndex st a.entry (a.inputs d) d (.name n)) val ty o' ts h ∧
        FromTyped tc u x ts ∧ Away tc val s q x ts ∧
        ∀ e ∈ D, (∀ k w, StandsFrom tc val s x (ts.take k) (.one w) → e.covers w = false) ∨
          ∀ z, e.covers z = true → q.overlaps z = false)
    (under : q.covers p = true) (typed : (RowEdit.addressTy tc a.store rt p).isSome = true) :
    ∀ y ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h), y.typed = true →
      ∀ z, physicalObservation h y = some z → Spared p y z := by
  intro y hy ht z hz
  obtain ⟨ts, _, ⟨away, since⟩, found⟩ := observed_found lawful wrote sel hmode fit comes
    (P := fun ts => Away tc val s q x ts ∧ ∀ e ∈ D,
      (∀ k w, StandsFrom tc val s x (ts.take k) (.one w) → e.covers w = false) ∨
        ∀ z, e.covers z = true → q.overlaps z = false) paths y hy ht z hz
  rcases spared_or_word away since under found with spared | word
  · exact spared
  · exact Spared.of_apart (word_away away under typed word)

/-- A write that every observed part of a parameter spares leaves the parameter
protected. -/
theorem protectedApart_of {st : State σ} {a : ArrivalAt σ} {d : FormalReads} {ver : String} {ty : σ.Ty} {h : Held}
    {p : Place} (capture : a.capture d = some h) (hty : st.tyOf ver = some ty)
    (typed : ∀ y ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h), y.typed = true)
    (spared : ∀ y ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h), y.typed = true →
      ∀ z, physicalObservation h y = some z → Spared p y z) : protectedApart st a d ver p = true := by
  unfold protectedApart
  rw [capture, hty]
  refine List.all_eq_true.2 fun y hy => ?_
  rw [typed y hy, Bool.true_and, Bool.false_and, Bool.false_or]
  cases hz : physicalObservation h y with
  | none => rfl
  | some z =>
    show (if y.prefixOnly then !p.covers z else !z.overlaps p) = true
    obtain ⟨one, two⟩ := spared y hy (typed y hy) z hz
    cases hp : y.prefixOnly with
    | true => simp only [one, ↓reduceIte, Bool.not_false]
    | false => simp only [overlaps_comm z p, two hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]

end UnderRow
end StateProof
end Kernel
