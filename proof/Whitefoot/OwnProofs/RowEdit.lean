import Whitefoot.OwnProofs.Interface

/-! # Replay of a bounded walk at one edit -/

namespace Kernel.RowEdit

variable {Ty : Type} {tc : TypeCells Ty} {val : Valuation} {s u : Store}

/-- At one slot step from one place, replay needs the descriptor and,
for a segment, the location of the edit within the old value. -/
def Observed (s u : Store) (q : Place) (a : StepR Ty) : Prop :=
  wordAt u q Layout.len = wordAt s q Layout.len ∧
  wordAt u q Layout.head = wordAt s q Layout.head ∧
  wordAt u q Layout.cap = wordAt s q Layout.cap ∧
  ∀ t i, a = .segment t i → ∃ v v', s.get? q = some (.owned v) ∧
    u.get? q = some (.owned v') ∧ SegmentSlotEdit v v'

theorem replay_step (law : LawfulCells tc) {z y : Sel} {a : StepR Ty}
    (ok : formationStep tc val s z a = some y) (hd : a ≠ .deref)
    (obs : ∀ q, z = .one q → a.isSlot = true → Observed s u q a) :
    formationStep tc val u z a = some y := by
  cases z with
  | elems b es =>
    cases a <;> exact ok
  | one q =>
    by_cases slot : a.isSlot = true
    · obtain ⟨len, head, cap, seg⟩ := obs q rfl slot
      have desc : descriptor u q = descriptor s q := by rw [descriptor, len, head, cap, descriptor]
      suffices formationStep tc val u (.one q) a = formationStep tc val s (.one q) a by
        exact this.trans ok
      suffices ((Sel.one q).stepBound val u a && (Sel.one q).stepShaped tc val u a) =
          ((Sel.one q).stepBound val s a && (Sel.one q).stepShaped tc val s a) ∧
          selStep tc val u (.one q) a = selStep tc val s (.one q) a by
        unfold formationStep
        rw [this.1, this.2]
      ·
        cases a with
        | segment t i =>
          obtain ⟨v, v', h, h', edit⟩ := seg t i rfl
          have ht : tc.segmented t = true := by
            cases ht : tc.segmented t with
            | true => rfl
            | false =>
              cases hdsc : descriptor s q <;>
                simp [formationStep, Sel.stepShaped, h, hdsc, ht] at ok
          have he := edit.extent law ht (val i)
          cases hdsc : descriptor s q <;>
            simp [Sel.stepBound, Sel.len?, Sel.stepShaped, selStep, len, desc, hdsc, h, h', ← he]
        | deref => contradiction
        | _ => simp [Sel.stepBound, Sel.len?, Sel.stepShaped, Sel.lenShaped, selStep, len, desc]
    · cases a <;> first | contradiction | exact ok

/-- A known path starts at its resolved root. A suffix starts at the
selection the map gives. Indices and slices from captured elements need
no storage observation. -/
theorem replay (law : LawfulCells tc) (ss : List (StepR Ty)) {z y : Sel}
    (hd : .deref ∉ ss) (ok : stepsFrom tc val s z ss = some y)
    (obs : ∀ n q a, ss[n]? = some a → stepsFrom tc val s z (ss.take n) = some (.one q) →
      a.isSlot = true → Observed s u q a) :
    stepsFrom tc val u z ss = some y := by
  induction ss generalizing z with
  | nil => exact ok
  | cons a ss ih =>
    simp only [stepsFrom, List.foldl_cons, Option.bind_some] at ok ⊢
    cases ha : formationStep tc val s z a with
    | none =>
      rw [ha] at ok
      have hn : ∀ xs : List (StepR Ty), xs.foldl
          (fun o b => o.bind fun x => formationStep tc val s x b) (none : Option Sel) = none := by
        intro xs
        induction xs with
        | nil => rfl
        | cons _ _ h => exact h
      rw [hn] at ok
      contradiction
    | some x =>
      rw [ha] at ok
      have head := replay_step (u := u) law ha (by rintro rfl; simp at hd)
        (fun q h => obs 0 q a rfl (by rw [h]; rfl))
      rw [head]
      apply ih (z := x) (fun h => hd (List.mem_cons_of_mem a h)) ok
      intro n q b hb hq
      apply obs (n + 1) q b (by simpa using hb)
      simpa only [stepsFrom, List.take_succ_cons, List.foldl_cons, Option.bind_some, ha] using hq

/-- Each selected field comes from the common snapshot. Earlier
bindings of the name do not participate in the uniqueness check. -/
theorem select_source (st : AState Ty) (p : RPlace Ty) (v : Nat) (bs : List (String × Nat))
    (unique : (bs.map Prod.fst).Nodup) (h : Holder Ty)
    (member : h ∈ (selectRef st p v bs).holders) (name : h.name ∈ bs.map Prod.fst) :
    ∃ i, bs.find? (·.1 == h.name) = some (h.name, i) ∧
      h.targets = (resolve st p).map (·.extend [.payload v i]) := by
  let put := fun (s : AState Ty) (b : String × Nat) =>
    s.bindRef b.1 ((resolve st p).map (·.extend [.payload v b.2]))
  have untouched : ∀ (xs : List (String × Nat)) (s : AState Ty), h.name ∉ xs.map Prod.fst →
      h ∈ (xs.foldl put s).holders → h ∈ s.holders := by
    intro xs
    induction xs with
    | nil => exact fun _ _ hm => hm
    | cons b xs ih =>
      intro s hn hm
      simp only [List.map_cons, List.mem_cons, not_or] at hn
      have hh := ih (put s b) hn.2 hm
      simp only [put, AState.bindRef, List.mem_append, List.mem_filter, List.mem_singleton] at hh
      rcases hh with h' | rfl
      · exact h'.1
      · exact (hn.1 rfl).elim
  suffices ∀ init, h ∈ (bs.foldl put init).holders →
      ∃ i, bs.find? (·.1 == h.name) = some (h.name, i) ∧
        h.targets = (resolve st p).map (·.extend [.payload v i]) from this st member
  clear member
  intro init member
  induction bs generalizing init with
  | nil => simp at name
  | cons b bs ih =>
    obtain ⟨x, i⟩ := b
    rw [List.map_cons, List.nodup_cons] at unique
    rw [List.map_cons, List.mem_cons] at name
    by_cases hx : x = h.name
    · subst x
      have hh := untouched bs (put init (h.name, i)) unique.1 member
      simp [put, AState.bindRef] at hh
      exact ⟨i, by simp, congrArg Holder.targets hh⟩
    · have rest : h.name ∈ bs.map Prod.fst := name.resolve_left (Ne.symm hx)
      obtain ⟨j, hj, hts⟩ := ih (init := put init (x, i)) unique.2 rest member
      exact ⟨j, by simp [hx, hj], hts⟩

end Kernel.RowEdit
