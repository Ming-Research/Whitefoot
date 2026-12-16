import Whitefoot.OwnProofs.Interface
import Whitefoot.OpProof.WindowFacts

/-! # Replay of a bounded walk at one edit -/

namespace Kernel.RowEdit

variable {Ty : Type} {tc : TypeCells Ty} {val : Valuation} {s u : Store}

/-- Walk a physical address from a declared root. Only the parents of
fields are read, so the destination of a take can be vacant. Storage
has elements at two components of address depth. -/
def route (tc : TypeCells Ty) (s : Store) (q : Place) (t : Ty) : Path → Option Ty
  | [] => some t
  | i :: rest =>
    if tc.primitive t || tc.handle t then none else
    match tc.elem t with
    | none =>
      match s.get? q with
      | some (.owned v) => (partTy tc t v i).bind fun a => route tc s (q.below [i]) a rest
      | _ => none
    | some e =>
      match rest with
      | [] => none
      | j :: tail =>
        if i == Layout.slots then route tc s (q.below [i, j]) e tail else none
termination_by structural path => path

/-- A prefix attested in the same store fixes the type from which
the rest of the address has to continue. -/
theorem route_cut {p tail : Path} {q : Place} {t a b : Ty}
    (short : route tc s q t p = some a) (long : route tc s q t (p ++ tail) = some b) :
    route tc s (q.below p) a tail = some b := by
  cases p with
  | nil =>
    simp [route] at short
    subst a
    simpa [Place.below] using long
  | cons i rest =>
    rw [List.cons_append] at long
    rw [route] at short long
    split at short
    · contradiction
    · rename_i outer
      rw [ite_eq_right outer] at long
      cases el : tc.elem t with
      | none =>
        simp only [el] at short long
        split at short
        · rename_i v hv
          rw [hv] at long
          cases f : partTy tc t v i with
          | none => simp [f] at short
          | some child =>
            simp only [f, Option.bind_some] at short long
            simpa [Place.below] using route_cut short long
        · contradiction
      | some child =>
        cases rest with
        | nil => simp [el] at short
        | cons j rest =>
          by_cases hi : i == Layout.slots
          · simp only [el, List.cons_append, hi, ite_true] at short long
            simpa [Place.below] using route_cut short long
          · simp [el, hi] at short
termination_by p.length

theorem primitive_leaf {q : Place} {t a : Ty} {p : Path}
    (hp : tc.primitive t = true) (h : route tc s q t p = some a) : p = [] := by
  cases p with
  | nil => rfl
  | cons => simp [route, hp] at h

theorem storage_tail {q : Place} {t a e : Ty} {p : Path}
    (el : tc.elem t = some e) (h : route tc s q t p = some a) (hne : p ≠ []) :
    ∃ j rest, p = Layout.slots :: j :: rest := by
  cases p with
  | nil => contradiction
  | cons i rest =>
    cases rest with
    | nil => simp [route, el] at h
    | cons j rest =>
      by_cases hi : i = Layout.slots
      · exact ⟨j, rest, by rw [hi]⟩
      · simp [route, el, hi] at h

/-- An edit below a storage base is disjoint from each descriptor
word. The path of the edit and the base are typed at the same root. -/
theorem outside_word {p tail : Path} {q : Place} {t a b e : Ty}
    (short : route tc s q t p = some a) (el : tc.elem a = some e)
    (long : route tc s q t (p ++ tail) = some b) (hne : tail ≠ [])
    (i : Nat) (hi : i ≠ Layout.slots) : ¬ tail <+: [i] ∧ ¬ [i] <+: tail := by
  obtain ⟨j, rest, rfl⟩ := storage_tail el (route_cut short long) hne
  constructor
  · rintro ⟨_, eq⟩
    exact hi (List.cons.inj eq).1.symm
  · rintro ⟨_, eq⟩
    exact hi (List.cons.inj eq).1

/-- Localize a successful nested edit, including clearing a slot. -/
theorem setAt_inside {p tail : Path} {v v' : Owned} {w : Option Owned}
    (hne : tail ≠ []) (edit : v.setAt (p ++ tail) w = some v') :
    ∃ x x', v.at? p = some x ∧ v'.at? p = some x' ∧ x.setAt tail w = some x' := by
  induction p generalizing v v' with
  | nil => exact ⟨v, v', rfl, rfl, edit⟩
  | cons i p ih =>
    have ht : (p ++ tail).isEmpty = false := by
      cases p with
      | nil => cases tail <;> first | contradiction | rfl
      | cons => rfl
    cases v with
    | agg hp tag ps =>
      simp only [List.cons_append, Owned.setAt, ht, Bool.false_eq_true, ite_false] at edit
      cases get : ps.get? i with
      | none => simp [get] at edit
      | some c =>
        cases c with
        | none => simp [get] at edit
        | some c =>
          cases put : c.setAt (p ++ tail) w with
          | none => simp [get, put] at edit
          | some c' =>
            simp only [get, put] at edit
            obtain ⟨ps', new, rfl⟩ := WinFacts.map_some edit
            have here := WinFacts.get?_set?_self ps i (some c') ps' new
            simpa only [Owned.at?, get, here] using ih put
    | _ => simp [Owned.setAt] at edit

theorem segment_inside {p tail : Path} {q : Place} {t a b e : Ty}
    {v v' : Owned} {w : Option Owned}
    (short : route tc s q t p = some a) (el : tc.elem a = some e)
    (long : route tc s q t (p ++ tail) = some b) (hne : tail ≠ [])
    (edit : v.setAt (p ++ tail) w = some v') :
    ∃ x x', v.at? p = some x ∧ v'.at? p = some x' ∧ SegmentSlotEdit x x' := by
  obtain ⟨x, x', old, new, inside⟩ := setAt_inside hne edit
  obtain ⟨j, rest, rfl⟩ := storage_tail el (route_cut short long) hne
  exact ⟨x, x', old, new, .inr ⟨j, rest, w, inside⟩⟩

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
