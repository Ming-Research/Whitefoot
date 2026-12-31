module

public import Whitefoot.StateProof.Header.Walk
public import Whitefoot.StateProof.PlacesAgree
public import Whitefoot.ChapterSettingProof.Windows

/-! # The slot at a header's recorded offset (REF-1, WIN-1) -/

@[expose] public section


namespace Kernel.HeaderPaths

open StateProof.PlacesAgree

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {own : σ.Ty → Option T}
  {s : Store} {p : Place} {w : Owned}

/-- Local descriptor and typing facts needed only at storage that the
path indexes. A run is indexed from its captured elements instead. -/
structure Base [DecidableEq T] (σ : StateSetting) (tc : TypeCells T) (s : Store)
    (rt : Root → Option T) (p : Place) (w : Owned) (ty : σ.Ty) (b : T) : Prop where
  storage : RowEdit.storageAt tc s rt p = some b
  slots : σ.slotsPath ty = [Layout.slots]
  words : ∃ n h c, descriptor s p = some (n, h, c) ∧ n ≤ c ∧
    ∀ m : Nat, σ.measure ty "len" w = some (m : Int) → m ≤ n

def Slots [DecidableEq T] (σ : StateSetting) (tc : TypeCells T) (own : σ.Ty → Option T) : Prop :=
  ∀ {rt s p w ty b z k}, own ty = some b → ownedAt s p = some w →
    Base σ tc s rt p w ty b → σ.slot ty w z = some k →
    ∃ n h c, descriptor s p = some (n, h, c) ∧ n ≤ c ∧ tc.segmented b = false ∧
      z.toNat < n ∧ k = (tc.subscript b).slot h c z.toNat

private theorem word {i n} (h : w.wordAt i = some n) : wordIn w i = some n := by
  unfold Owned.wordAt at h
  split at h
  · next z hz =>
    split at h
    · unfold wordIn
      rw [hz]
      exact h
    · contradiction
  · contradiction

theorem chapterSlots [DecidableEq Ty] (I : ChapterInput) : Slots I.chapterSetting I.cells MT.ownedTy? := by
  intro rt st q a ty b z k hb ha base hs
  have e : ty = MT.owned b := by
    change MT.ownedTy? ty = some b at hb
    cases ty <;> simp [MT.ownedTy?] at hb
    rw [hb]
  subst ty
  obtain ⟨n, h, c, desc, cap, len⟩ := base.words
  have slot : I.slot (.owned b) a z = some k := hs
  obtain ⟨m, hm, _, below, where_⟩ := ChapterInput.slot_spec slot
  have measure : I.chapterSetting.measure (.owned b) "len" a = some (m : Int) :=
    congrArg (Option.map Int.ofNat) hm
  have plain : I.cells.segmented b = false := by
    cases seg : I.cells.segmented b with
    | false => rfl
    | true => simp [ChapterInput.slot, seg] at slot
  refine ⟨n, h, c, desc, cap, plain, Nat.lt_of_lt_of_le below (len m measure), ?_⟩
  rcases where_ with ⟨no, eq⟩ | ⟨_, c', h', hc, hh, _, eq⟩
  · rw [eq, ChapterInput.plain_slot no]
  · obtain ⟨_, head, capacity⟩ := words_of ha desc
    rw [word hc] at capacity
    rw [word hh] at head
    rw [← Option.some.inj capacity, ← Option.some.inj head]
    exact eq

variable [DecidableEq T] {rt : Root → Option T} {ty : σ.Ty} {b : T} {k : Nat}
  {z : Int} {val : Valuation} {i : Sym}

theorem slotStep (law : Slots σ tc own) (hb : own ty = some b)
    (ha : ownedAt s p = some w) (base : Base σ tc s rt p w ty b)
    (hs : σ.slot ty w z = some k) (hi : val i = z.toNat) :
    let a := StepR.index b i
    selStep tc val s (.one p) a = some (.one (p.below (σ.toRelSetting.slotPath ty k))) ∧
    (Sel.one p).stepBound tc val s a = true ∧ (Sel.one p).stepShaped tc val s a = true ∧
    RowEdit.slotBase tc s rt (.one p) a = true := by
  obtain ⟨n, hd, c, desc, cap, seg, bound, eq⟩ := law hb ha base hs
  have len : wordAt s p Layout.len = some n := by
    rw [wordAt_eq ha]
    exact (words_of ha desc).1
  have path : σ.toRelSetting.slotPath ty k = Layout.slotPath k := by
    change σ.slotsPath ty ++ [k] = _
    rw [base.slots]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [path, eq]
    simp only [selStep, desc, Option.bind_some, slotPlaces, hi]
    rfl
  · simp [Sel.stepBound, Sel.len?, len, hi, bound]
  · simp [Sel.stepShaped, Sel.lenShaped, seg, desc, cap]
  · simp [RowEdit.slotBase, StepR.baseTy?, base.storage]

end Kernel.HeaderPaths
