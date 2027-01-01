module

public import Whitefoot.OwnProofs.PassedValid
public import Whitefoot.DescribeProof.WaysKept.Paths

/-!
# A surviving selection keeps the same physical slot [REF-2, WIN-1]

The history used here can be that of any binding, including a callee's
entry copy. A shorter length can exclude an old offset only if the
corresponding slot was consumed. A write to a ring's length cannot
change the other words on which the slot calculation depends.
-/

@[expose] public section


namespace Kernel.WaysKept

variable {σ : StateSetting} {history : History} {root : Root} {i : Nat} {h : Held}

/-- A removal effective for this holder since the binding. An update
that temporarily takes its target counts as a write, not a removal. -/
def ConsumedSince (history : History) (i : Nat) (root : Root) (h : Held) (p : Place) : Prop :=
  ∃ j e, i < j ∧ history[j]? = some e ∧ invEvOf (fun _ => none) e (some (root, heldPlaces h, h.support)) = some (.consume p)

/-- In particular a slot containing the base of an empty range cannot
have been consumed, even though there is no element to test. -/
theorem not_consumed (valid : refValid history root = true)
    (bound : lastBind history root = some (i, heldPlaces h, h.support))
    {q d : Place} (along : LiesAlong h q) (above : d.covers q = true) : ¬ ConsumedSince history i root h d := by
  rintro ⟨j, e, later, at_, consumed⟩
  rcases along with ⟨z, mem, over⟩ | ⟨b, es, ks, rfl, over⟩
  · have spared : d.covers z = false := StepHeads.spared_after valid bound later at_ consumed mem
    exact Bool.false_ne_true (spared.symm.trans (ov_covers_trans above over))
  · have hit : (Held.range b es ks).support.endedBy (.consume d) = true :=
      List.any_eq_true.mpr ⟨b.toPlace, List.mem_append_left _ List.mem_cons_self, ov_covers_trans above over⟩
    have inside := (Array.getElem?_eq_some_iff.mp at_).1
    simp only [refValid, refValidWith, survivesWith, bound, List.all_eq_true, List.mem_filter, List.mem_range] at valid
    have spared := valid j ⟨inside, decide_eq_true later⟩
    simp [at_, consumed, hit] at spared

/-- The only history condition used by the layout proof. The index
belongs to the actual binding, even after the holder has left scope. -/
def Unconsumed (history : History) (i : Nat) (root : Root) (h : Held) : Prop :=
  ∀ q d, LiesAlong h q → d.covers q = true → ¬ ConsumedSince history i root h d

theorem unconsumed_of_selection {entry : History}
    (selection : CallWrites.ContractSelection entry history root (heldPlaces h) h.support)
    (bound : lastBind entry root = some (i, heldPlaces h, h.support)) :
    Unconsumed history i root h := by
  rintro q d along above ⟨j, e, later, at_, consumed⟩
  obtain ⟨events, trace, survives⟩ := selection.kept
  rw [trace, ← Array.getElem?_toList, Array.toList_append, List.toList_toArray] at at_
  by_cases early : j < entry.toList.length
  · rw [List.getElem?_append_left early, Array.getElem?_toList] at at_
    exact not_consumed selection.valid bound along above ⟨j, e, later, at_, consumed⟩
  rw [List.getElem?_append_right (Nat.le_of_not_lt early)] at at_
  have safe := survives e (List.mem_of_getElem? at_)
  have plain : invEvOf (fun _ => none) e = some (.consume d) := by
    unfold invEvOf at consumed ⊢
    split at consumed
    · rename_i a kind
      split at consumed
      · cases consumed
      · rename_i takes
        by_cases mark : a.updateTarget = true
        · simp [mark] at consumed
        · simp [mark]
          dsimp only at consumed
          split at consumed
          · cases consumed
          · cases consumed
            rfl
      · cases consumed
    · cases consumed
    · dsimp only at consumed
      split at consumed <;> cases consumed
    · simp at consumed
  simp only [CallWrites.selectionSurvives, plain, Bool.and_eq_true, Bool.not_eq_true'] at safe
  rcases along with ⟨z, mem, over⟩ | ⟨b, es, ks, rfl, over⟩
  · exact Bool.false_ne_true (safe.2.1.symm.trans
      (List.any_eq_true.mpr ⟨z, mem, ov_covers_trans above over⟩))
  · have hit : (Held.range b es ks).support.endedBy (.consume d) = true :=
      List.any_eq_true.mpr ⟨b.toPlace, List.mem_append_left _ List.mem_cons_self, ov_covers_trans above over⟩
    exact Bool.false_ne_true (safe.2.2.symm.trans hit)

/-- The length information needed from a storage transition. For an
unchanged word this also covers layouts with no length word. For a
changed length, every position lost has a consumption in the history. -/
def LengthChange (σ : StateSetting) (history : History) (i : Nat) (root : Root) (h : Held) (slot : Place)
    (ty : σ.Ty) (a b : Owned) (z : Int) : Prop :=
  (∀ path, σ.measurePath ty a "len" = some path → a.at? path = b.at? path) ∨
  ∃ n n', σ.measure ty "len" a = some n ∧ σ.measure ty "len" b = some n' ∧
    z < n ∧ (n' ≤ z → ConsumedSince history i root h slot)

/-- A slot at or above the selection survives every change to the
length. For a ring, the support comparison includes head and capacity. -/
theorem slot_of_unconsumed (laws : StateLaws σ) (kept : Unconsumed history i root h)
    {q slot : Place} (along : LiesAlong h q) (above : slot.covers q = true)
    {ty : σ.Ty} {a b : Owned} {z : Int} {k : Nat} (tag : a.tag? = b.tag?) (count : a.partCount = b.partCount)
    (support : ∀ d ∈ σ.layoutSupport ty a (.slot z), a.at? d = b.at? d)
    (length : LengthChange σ history i root h slot ty a b z) (selected : σ.slot ty a z = some k) :
    σ.slot ty b z = some k := by
  suffices same : σ.slot ty a z = σ.slot ty b z from same.symm.trans selected
  rcases length with same | ⟨n, n', before, after, lt, lost⟩
  · refine (laws.layout_stable ty a b (.slot z) tag count ?_).2
    intro d mem
    rcases List.mem_append.mp mem with word | word
    · exact same d (Option.mem_toList.mp word)
    · exact support d word
  · exact laws.slot_within_both ty a b z n n' tag count support before after lt
      (Int.not_le.mp fun le => kept q slot along above (lost le))

theorem slot_of_history (laws : StateLaws σ) (valid : refValid history root = true)
    (bound : lastBind history root = some (i, heldPlaces h, h.support))
    {q slot : Place} (along : LiesAlong h q) (above : slot.covers q = true)
    {ty : σ.Ty} {a b : Owned} {z : Int} {k : Nat} (tag : a.tag? = b.tag?) (count : a.partCount = b.partCount)
    (support : ∀ d ∈ σ.layoutSupport ty a (.slot z), a.at? d = b.at? d)
    (length : LengthChange σ history i root h slot ty a b z) (selected : σ.slot ty a z = some k) :
    σ.slot ty b z = some k :=
  slot_of_unconsumed laws (fun _ _ => not_consumed valid bound) along above tag count support length selected

/-- Apply the layout comparison only along typed paths in the selected
value. Both stores may be projections of the execution stores. -/
theorem slots_of_unconsumed (laws : StateLaws σ) (kept : Unconsumed history i root h)
    {s t : Store} (heads : HeadsKept s t h) {p : Place} {a b : Owned} {ty : σ.Ty} {r : Path}
    (here : ownedAt s p = some a) (there : ownedAt t p = some b) (along : LiesAlong h (p.below r))
    (words : ∀ (u : Path) (el : σ.Ty) (c d : Owned) (z : Int) (k : Nat),
      TypeLeads σ (tagsIn a) ty u el → a.at? u = some c → b.at? u = some d →
      (σ.element el).isSome = true → σ.slot el c z = some k → (u ++ σ.toRelSetting.slotPath el k) <+: r →
      (∀ path ∈ σ.layoutSupport el c (.slot z), c.at? path = d.at? path) ∧
      LengthChange σ history i root h (p.below (u ++ σ.toRelSetting.slotPath el k)) el c d z) :
    SlotsAbove σ ty a b r := by
  intro u el c d z k leads left right element selected pre
  have above : (p.below (u ++ σ.toRelSetting.slotPath el k)).covers (p.below r) = true :=
    ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj p.path).mpr pre⟩
  have strict : u ≠ r := by
    have le := pre.length_le
    simp only [RelSetting.slotPath, List.length_append, List.length_singleton] at le
    intro eq
    rw [eq] at le
    omega
  have same := heads.above along here there u ((List.prefix_append _ _).trans pre) strict
  obtain ⟨d', at_, tag, count⟩ := headIn_some same left
  have eq := Option.some.inj (at_.symm.trans right)
  subst d'
  obtain ⟨support, length⟩ := words u el c d z k leads left right element selected pre
  exact slot_of_unconsumed laws kept along above tag.symm count.symm support length selected

theorem slots_of_history (laws : StateLaws σ) (valid : refValid history root = true)
    (bound : lastBind history root = some (i, heldPlaces h, h.support))
    {s t : Store} (heads : HeadsKept s t h) {p : Place} {a b : Owned} {ty : σ.Ty} {r : Path}
    (here : ownedAt s p = some a) (there : ownedAt t p = some b) (along : LiesAlong h (p.below r))
    (words : ∀ (u : Path) (el : σ.Ty) (c d : Owned) (z : Int) (k : Nat),
      TypeLeads σ (tagsIn a) ty u el → a.at? u = some c → b.at? u = some d →
      (σ.element el).isSome = true → σ.slot el c z = some k → (u ++ σ.toRelSetting.slotPath el k) <+: r →
      (∀ path ∈ σ.layoutSupport el c (.slot z), c.at? path = d.at? path) ∧
      LengthChange σ history i root h (p.below (u ++ σ.toRelSetting.slotPath el k)) el c d z) :
    SlotsAbove σ ty a b r :=
  slots_of_unconsumed laws (fun _ _ => not_consumed valid bound) heads here there along words

end Kernel.WaysKept
