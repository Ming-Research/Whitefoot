import Whitefoot.CallProof.KeptPaths
import Whitefoot.StateProof.Follows

/-!
# What a call can have reached, seen from the store it began in [EFF-1, WIN-2]

`S` is the store a call began in, `s` a later one while it runs, and `D` holds
of the places the call may write, each with all below it. Where no place of `D`
covers a place, the place has one node in both (`SameNode`): it holds an owned
value in both or in neither, of one shape, and the same value where that has no
parts.

A path is then read in `s` as it was in `S` (`reached_before`): each place it
selects in `s` lies under a place of `D` or is one the path selects in `S`, a
window's `next` read there as any slot past its length and `last` as any slot
below it, as a call reaches them (`stepsDuringCall`). No bound of a step is asked:
a subscript past the length names the same slot in both stores.
-/

namespace Kernel
namespace CallProof

open Joins RowComparison RowTail

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation} {S s : Store} {D : Place → Prop}

/-- A place holds an owned value in both stores or in neither, of one shape, and
the same value where that has no parts (`Owned.node`). -/
def SameNode (S s : Store) (p : Place) : Prop := (ownedAt S p).map Owned.node = (ownedAt s p).map Owned.node

/-- A place of `D` covers `p`. -/
def UnderWritten (D : Place → Prop) (p : Place) : Prop := ∃ d, D d ∧ d.covers p = true

theorem UnderWritten.trans {p q : Place} (h : UnderWritten D p) (cov : p.covers q = true) : UnderWritten D q := by
  obtain ⟨d, hd, c⟩ := h
  exact ⟨d, hd, ov_covers_trans c cov⟩

theorem owned_get {st : Store} {p : Place} {w : Owned} (h : st.get? p = some (.owned w)) : ownedAt st p = some w := by
  unfold ownedAt
  rw [h]

theorem get_owned {st : Store} {p : Place} {w : Owned} (h : ownedAt st p = some w) : st.get? p = some (.owned w) := by
  unfold ownedAt at h
  split at h
  · rename_i e
    cases h
    exact e
  · cases h

theorem SameNode.parts {p : Place} {k : Bool} {t : Nat} {ps : Parts} (h : SameNode S s p)
    (now : s.get? p = some (.owned (.agg k t ps))) : ∃ qs, S.get? p = some (.owned (.agg k t qs)) := by
  unfold SameNode at h
  rw [owned_get now] at h
  obtain ⟨w, hw, same⟩ := Option.map_eq_some_iff.mp h
  cases w with
  | agg k' t' qs =>
    have same : Owned.agg k' t' (Parts.ofList (List.replicate qs.length none)) =
        .agg k t (Parts.ofList (List.replicate ps.length none)) := same
    cases (Owned.agg.inj same).1
    cases (Owned.agg.inj same).2.1
    exact ⟨qs, get_owned hw⟩
  | keyed m => exact absurd (show Owned.keyed _ = Owned.agg k t _ from same) (by simp)
  | _ => exact absurd same (by simp [Owned.node])

/-- A slot of the storage at `q`. -/
abbrev slotAt (tc : TypeCells T) (t : T) (q : Place) (h c j : Nat) : Place :=
  q.below (Layout.slotPath ((tc.subscript t).slot h c j))

/-- The storage at `q` keeps its `head` and `cap`. -/
def HeaderKept (S s : Store) (q : Place) : Prop :=
  ∀ n' h c, descriptor s q = some (n', h, c) → ∃ n, descriptor S q = some (n, h, c)

/-- What the two stores keep of the storage a step reads at `q`: its `head` and
`cap`; where the step reads the length, that a slot no place of `D` covers lies
below it in both or in neither; and of a run of segments its extents. -/
def WindowKept (tc : TypeCells T) (S s : Store) (D : Place → Prop) (q : Place) : StepR T → Prop
  | .index .. | .range .. | .segAll _ => HeaderKept S s q
  | .page t _ | .part t _ =>
    ∀ n' h c, descriptor s q = some (n', h, c) → ∃ n, descriptor S q = some (n, h, c) ∧ n' ≤ c ∧
      ∀ j, j < c → ¬ UnderWritten D (slotAt tc t q h c j) → (j < n ↔ j < n')
  | .segment t _ => HeaderKept S s q ∧
    ∀ i v w, S.get? q = some (.owned v) → s.get? q = some (.owned w) →
      tc.segmentExtent t v i = tc.segmentExtent t w i
  | _ => True

/-! ## One step -/

omit [DecidableEq T] in
/-- A step that reads no length selects from a place that no place of `D` covers
what it selected. -/
theorem step_before {a : StepR T} {q : Place} {y : Sel} (nd : a ≠ .deref)
    (kept : ¬ UnderWritten D q → SameNode S s q) (free : ¬ UnderWritten D q) (window : WindowKept tc S s D q a)
    (page : ∀ t k, a ≠ .page t k) (part : ∀ t w, a ≠ .part t w) (sel : selStep tc val s (.one q) a = some y) :
    selStep tc val S (.one q) a = some y := by
  cases a with
  | deref => exact absurd rfl nd
  | page t k => exact absurd rfl (page t k)
  | part t w => exact absurd rfl (part t w)
  | field i => exact sel
  | payload v i => exact sel
  | measure m => exact sel
  | key i =>
    simp only [selStep] at sel
    split at sel
    · rename_i k t ps e
      obtain ⟨qs, e'⟩ := (kept free).parts e
      simp only [selStep, e']
      exact sel
    · cases sel
  | keys i =>
    simp only [selStep] at sel
    split at sel
    · rename_i k t ps e
      obtain ⟨qs, e'⟩ := (kept free).parts e
      simp only [selStep, e']
      exact sel
    · cases sel
  | index t i =>
    simp only [selStep] at sel
    obtain ⟨⟨n', hd, c⟩, d', eq⟩ := Option.bind_eq_some_iff.mp sel
    obtain ⟨n, d⟩ := window n' hd c d'
    simp only [selStep]
    exact Option.bind_eq_some_iff.mpr ⟨_, d, eq⟩
  | range t lo hi =>
    simp only [selStep] at sel
    obtain ⟨⟨n', hd, c⟩, d', eq⟩ := Option.map_eq_some_iff.mp sel
    obtain ⟨n, d⟩ := window n' hd c d'
    simp only [selStep]
    exact Option.map_eq_some_iff.mpr ⟨_, d, eq⟩
  | segAll t =>
    simp only [selStep] at sel
    obtain ⟨⟨n', hd, c⟩, d', eq⟩ := Option.map_eq_some_iff.mp sel
    obtain ⟨n, d⟩ := window n' hd c d'
    simp only [selStep]
    exact Option.map_eq_some_iff.mpr ⟨_, d, eq⟩
  | segment t i =>
    simp only [selStep] at sel
    split at sel
    · rename_i v n' hd c hv d'
      obtain ⟨n, d⟩ := window.1 n' hd c d'
      obtain ⟨v', hv'⟩ := desc_owned d
      simp only [selStep, hv', d, window.2 (val i) v' v hv' hv]
      exact sel
    · cases sel

omit [DecidableEq T] in
/-- The slots a page or a part has from a place that no place of `D` covers: each
was written, or is one a call reaches from the length the window had. -/
theorem slots_before {a : StepR T} {q e : Place} {y : Sel} (window : WindowKept tc S s D q a)
    (of : (∃ t k, a = .page t k) ∨ ∃ t w, a = .part t w) (sel : selStep tc val s (.one q) a = some y)
    (he : e ∈ y.places) :
    UnderWritten D e ∨ ∃ y', selStep tc val S (.one q) a.duringCall = some y' ∧ e ∈ y'.places := by
  apply Classical.or_iff_not_imp_left.mpr
  intro free
  rcases of with ⟨t, k, rfl⟩ | ⟨t, w, rfl⟩
  · simp only [selStep] at sel
    obtain ⟨⟨n', hd, c⟩, d', rfl⟩ := Option.map_eq_some_iff.mp sel
    obtain ⟨n, d, le, slots⟩ := window n' hd c d'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have m := mem_offsets.mp hj
    have end_ := Nat.lt_min.mp m.2
    have same := slots j (Nat.lt_of_lt_of_le end_.2 le) free
    refine ⟨_, by simp only [StepR.duringCall, selStep]; exact Option.map_eq_some_iff.mpr ⟨_, d, rfl⟩, ?_⟩
    exact List.mem_map.mpr ⟨j, mem_offsets.mpr ⟨m.1, Nat.lt_min.mpr ⟨end_.1, same.mpr end_.2⟩⟩, rfl⟩
  · simp only [selStep] at sel
    obtain ⟨⟨n', hd, c⟩, d', rfl⟩ := Option.map_eq_some_iff.mp sel
    obtain ⟨n, d, le, slots⟩ := window n' hd c d'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    refine ⟨_, by simp only [StepR.duringCall, selStep]; exact Option.map_eq_some_iff.mpr ⟨_, d, rfl⟩, ?_⟩
    refine List.mem_map.mpr ⟨j, ?_, rfl⟩
    show j ∈ partOffsets w.duringCall n c
    have same := fun lt => slots j lt free
    cases w with
    | next =>
      by_cases room : n' < c
      · simp only [partOffsets, room, ite_true, List.mem_singleton] at hj
        have := same (by omega)
        exact mem_offsets.mpr ⟨by omega, by omega⟩
      · simp only [partOffsets, room, ite_false, List.not_mem_nil] at hj
    | last =>
      by_cases some_ : 0 < n'
      · simp only [partOffsets, some_, ite_true, List.mem_singleton] at hj
        have := same (by omega)
        exact mem_offsets.mpr ⟨Nat.zero_le _, by omega⟩
      · simp only [partOffsets, some_, ite_false, List.not_mem_nil] at hj
    | filled =>
      have m := mem_offsets.mp hj
      exact mem_offsets.mpr ⟨Nat.zero_le _, (same (by omega)).mpr m.2⟩
    | free =>
      have m := mem_offsets.mp hj
      have := same m.2
      exact mem_offsets.mpr ⟨by omega, m.2⟩

/-! ## A path -/

/-- What steps select from a selection, one after another. -/
abbrev walk (tc : TypeCells T) (val : Valuation) (st : Store) (z : Sel) (ts : List (StepR T)) : Option Sel :=
  ts.foldl (ovStep tc val st) (some z)

omit [DecidableEq T] in
theorem walk_none (ts : List (StepR T)) (st : Store) : ts.foldl (ovStep tc val st) none = none := by
  induction ts with
  | nil => rfl
  | cons a ts ih => exact ih

omit [DecidableEq T] in
theorem walk_cons {st : Store} {z y : Sel} {a : StepR T} (h : selStep tc val st z a = some y) (ts : List (StepR T)) :
    walk tc val st z (a :: ts) = walk tc val st y ts := by
  show ts.foldl (ovStep tc val st) (selStep tc val st z a) = _
  rw [h]

/-- Each place steps select from one place lies under it. -/
theorem walk_under {st : Store} {ts : List (StepR T)} {q e : Place} (nd : .deref ∉ ts)
    (he : e ∈ ovPlaces (walk tc val st (.one q) ts)) : q.covers e = true := by
  obtain ⟨p, hp, cov⟩ := ov_fold_covers_nd (tc := tc) (val := val) (st := st) ts (fun a ha e => nd (e ▸ ha))
    (some (.one q)) e (ov_places_reach he)
  exact ov_reach_one.mp hp ▸ cov

omit [DecidableEq T] in
theorem during_cons {a : StepR T} {ts : List (StepR T)} (h : ts ≠ []) :
    stepsDuringCall (a :: ts) = a :: stepsDuringCall ts := by
  cases ts with
  | nil => exact absurd rfl h
  | cons => rfl

omit [DecidableEq T] in
/-- Only a part is read otherwise during a call. -/
theorem during_plain {a : StepR T} (h : ∀ t w, a ≠ .part t w) : a.duringCall = a := by
  cases a with
  | part t w => exact absurd rfl (h t w)
  | _ => rfl

omit [DecidableEq T] in
/-- A step from elements reads no store. -/
theorem elems_alike {b : RunBase} {es : List Place} (a : StepR T) (s u : Store) :
    selStep tc val s (.elems b es) a = selStep tc val u (.elems b es) a := by
  cases a <;> rfl

/-- **Each place a path selects in the later store lies under a place the call
may write, or is one the path reaches from the store the call began in.** `R`
holds of the roots at which the places outside `D` are as they were. A step that
takes several places ends the path. -/
theorem reached_before {R : Root → Prop} (kept : ∀ p, R p.root → ¬ UnderWritten D p → SameNode S s p) :
    ∀ {ts : List (StepR T)} {z : Sel} {e : Place}, .deref ∉ ts →
      (∀ as a bs, ts = as ++ a :: bs → a.many = true → bs = []) → (∀ p ∈ z.reach, R p.root) →
      (∀ as a bs q, ts = as ++ a :: bs → walk tc val s z as = some (.one q) → ¬ UnderWritten D q →
        WindowKept tc S s D q a) →
      e ∈ ovPlaces (walk tc val s z ts) →
      UnderWritten D e ∨ e ∈ ovPlaces (walk tc val S z (stepsDuringCall ts))
  | [], _, _, _, _, _, _, he => .inr he
  | a :: ts, z, e, nd, last, rooted, windows, he => by
    have nd' : .deref ∉ ts := fun m => nd (List.mem_cons_of_mem _ m)
    have na : a ≠ .deref := fun e => nd (e ▸ List.mem_cons_self)
    cases formed : selStep tc val s z a with
    | none =>
      have none_ : walk tc val s z (a :: ts) = none := by
        show ts.foldl (ovStep tc val s) (selStep tc val s z a) = none
        rw [formed, walk_none]
      rw [none_] at he
      exact absurd he ov_mem_none
    | some y =>
      have he' : e ∈ ovPlaces (walk tc val s y ts) := by
        rw [← walk_cons formed]
        exact he
      -- The step was taken alike in the store the call began in.
      have on : selStep tc val S z a = some y → (ts = [] → a.duringCall = a) →
          UnderWritten D e ∨ e ∈ ovPlaces (walk tc val S z (stepsDuringCall (a :: ts))) := by
        intro before plain
        have rooted' : ∀ p ∈ y.reach, R p.root := by
          intro p hp
          obtain ⟨p₀, h₀, cov⟩ := ov_step_covers (tc := tc) (val := val) (st := s) (some z) a (.inl na) p
            (by show p ∈ ovReach (selStep tc val s z a); rw [formed]; exact hp)
          rw [(ov_covers_iff.mp cov).1]
          exact rooted p₀ h₀
        rcases reached_before kept nd' (fun as b bs e => last (a :: as) b bs (congrArg (List.cons a) e)) rooted'
          (fun as b bs q e hw => windows (a :: as) b bs q (congrArg (List.cons a) e)
            ((walk_cons formed as).trans hw)) he' with under | goes
        · exact .inl under
        · by_cases end_ : ts = []
          · subst end_
            refine .inr ?_
            show e ∈ ovPlaces (walk tc val S z [a.duringCall])
            rw [plain rfl, walk_cons before]
            exact goes
          · rw [during_cons end_, walk_cons before]
            exact .inr goes
      cases z with
      | elems b es =>
        refine on ((elems_alike a S s).trans formed) fun _ => during_plain fun t w e => ?_
        subst e
        cases formed
      | one q =>
        by_cases free : UnderWritten D q
        · exact .inl (free.trans (walk_under nd he))
        · have window := windows [] a ts q rfl rfl free
          by_cases of : (∃ t k, a = .page t k) ∨ ∃ t w, a = .part t w
          · have many : a.many = true := by
              rcases of with ⟨t, k, rfl⟩ | ⟨t, w, rfl⟩ <;> rfl
            obtain rfl := last [] a ts rfl many
            rcases slots_before window of formed he' with under | ⟨y', before, mem⟩
            · exact .inl under
            · refine .inr ?_
              show e ∈ ovPlaces (walk tc val S (.one q) [a.duringCall])
              rw [walk_cons before]
              exact mem
          · refine on (step_before na (kept q (rooted q List.mem_cons_self)) free window
              (fun t k e => of (.inl ⟨t, k, e⟩)) (fun t w e => of (.inr ⟨t, w, e⟩)) formed)
              fun _ => during_plain fun t w e => of (.inr ⟨t, w, e⟩)

end CallProof
end Kernel
