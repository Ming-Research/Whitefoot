import Whitefoot.CallProof.KeptPaths

/-!
# What a call can have reached, seen from the store it began in [EFF-1, WIN-2]

`S` is the store a call began in, `s` a later one while it runs, and `D` holds
of the places the call may write, each with all below it. Where no place of `D`
covers a place, the place has one node in both (`SameNode`): it holds a value in
both or in neither, of one shape, and the same value where that has no parts.

A path is then read in `s` as it was in `S` (`reached_before`): each place it
selects in `s` lies under a place of `D` or is one the path reaches from `S`
(`CallReach`), a window's `next` read as any slot past its length and `last` as
any slot below it, as a call reaches them (`stepsDuringCall`).
-/

namespace Kernel
namespace CallProof

open Joins RowComparison RowTail

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation} {S s : Store} {D : Place → Prop}

/-- What a content is apart from what its parts hold. -/
def nodeOf : Held → Held ⊕ (Bool × Nat × Nat)
  | .owned (.agg h t ps) => .inr (h, t, ps.length)
  | h => .inl h

/-- A place holds a value in both stores or in neither, of one shape, and the
same value where that has no parts. -/
def SameNode (S s : Store) (p : Place) : Prop := (S.get? p).map nodeOf = (s.get? p).map nodeOf

/-- A place of `D` covers `p`. -/
def UnderWritten (D : Place → Prop) (p : Place) : Prop := ∃ d, D d ∧ d.covers p = true

theorem UnderWritten.trans {p q : Place} (h : UnderWritten D p) (cov : p.covers q = true) : UnderWritten D q := by
  obtain ⟨d, hd, c⟩ := h
  exact ⟨d, hd, ov_covers_trans c cov⟩

theorem SameNode.present {p : Place} (h : SameNode S s p) : (S.get? p).isSome = (s.get? p).isSome := by
  have := congrArg Option.isSome h
  simpa only [Option.isSome_map] using this

theorem SameNode.parts {p : Place} {k : Bool} {t : Nat} {ps : Parts} (h : SameNode S s p)
    (now : s.get? p = some (.owned (.agg k t ps))) : ∃ qs, S.get? p = some (.owned (.agg k t qs)) := by
  unfold SameNode at h
  rw [now] at h
  cases e : S.get? p with
  | none =>
    rw [e] at h
    cases h
  | some held =>
    rw [e] at h
    have same : nodeOf held = .inr (k, t, ps.length) := Option.some.inj h
    cases held with
    | ref => cases same
    | range => cases same
    | owned v =>
      cases v with
      | agg k' t' qs =>
        obtain ⟨rfl, rest⟩ := Prod.mk.inj (Sum.inr.inj same)
        obtain ⟨rfl, _⟩ := Prod.mk.inj rest
        exact ⟨qs, rfl⟩
      | _ => cases same

/-- A slot of the storage at `q`. -/
abbrev slotAt (tc : TypeCells T) (t : T) (q : Place) (h c j : Nat) : Place :=
  q.below (Layout.slotPath ((tc.subscript t).slot h c j))

/-- The offsets a step that takes several slots reaches while a call runs, the
length being `n` and the capacity `c` where the call begins. -/
def SlotReached (tc : TypeCells T) (val : Valuation) (n c : Nat) : StepR T → T → Nat → Prop
  | .range t lo hi, u, j => u = t ∧ val lo ≤ j ∧ j < val hi ∧ j < n
  | .page t k, u, j => u = t ∧ val k * tc.pageSize t ≤ j ∧ j < (val k + 1) * tc.pageSize t ∧ j < n
  | .part t .next, u, j | .part t .free, u, j => u = t ∧ n ≤ j ∧ j < c
  | .part t .last, u, j | .part t .filled, u, j => u = t ∧ j < n
  | _, _, _ => False

/-- A place that steps from a selection reach while a call that began in store
`S` runs: the steps are formed in `S`, and at the end a step that takes several
slots gives those of `SlotReached`. -/
inductive CallReach (tc : TypeCells T) (val : Valuation) (S : Store) : Sel → List (StepR T) → Place → Prop
  | done {z : Sel} {e : Place} : e ∈ z.places → CallReach tc val S z [] e
  | step {z y : Sel} {a : StepR T} {ts : List (StepR T)} {e : Place} :
      formationStep tc val S z a = some y → CallReach tc val S y ts e → CallReach tc val S z (a :: ts) e
  | slots {q : Place} {a : StepR T} {t : T} {n h c j : Nat} :
      descriptor S q = some (n, h, c) → tc.segmented t = false → n ≤ c → SlotReached tc val n c a t j →
      CallReach tc val S (.one q) [a] (slotAt tc t q h c j)

/-- What the two stores keep of the storage a step reads at `q`: a window its
`head` and `cap`, and in each store a slot holds a value where it is below the
length there; a run of segments its descriptor and its extents. -/
def WindowKept (tc : TypeCells T) (S s : Store) (q : Place) : StepR T → Prop
  | .index t _ | .range t _ _ | .page t _ | .part t _ =>
    ∀ n' h c, descriptor s q = some (n', h, c) → n' ≤ c → ∃ n, descriptor S q = some (n, h, c) ∧ n ≤ c ∧
      ∀ j, j < c → ((S.get? (slotAt tc t q h c j)).isSome = true ↔ j < n) ∧
        ((s.get? (slotAt tc t q h c j)).isSome = true ↔ j < n')
  | .segAll _ => descriptor S q = descriptor s q
  | .segment t _ => descriptor S q = descriptor s q ∧
    ∀ i v w, S.get? q = some (.owned v) → s.get? q = some (.owned w) → tc.segmentExtent t v i = tc.segmentExtent t w i
  | _ => True

/-! ## A slot that came or went -/

omit [DecidableEq T] in
/-- A slot below the length in one store and past it in the other was written. -/
theorem slot_moved {t : T} {q : Place} {n n' h c j : Nat}
    (kept : ¬ UnderWritten D (slotAt tc t q h c j) → SameNode S s (slotAt tc t q h c j))
    (slots : ((S.get? (slotAt tc t q h c j)).isSome = true ↔ j < n) ∧
      ((s.get? (slotAt tc t q h c j)).isSome = true ↔ j < n'))
    (moved : ¬ (j < n ↔ j < n')) : UnderWritten D (slotAt tc t q h c j) := by
  apply Classical.byContradiction
  intro free
  have same := (kept free).present
  have alike : (S.get? (slotAt tc t q h c j)).isSome = true ↔ (s.get? (slotAt tc t q h c j)).isSome = true := by
    rw [same]
  exact moved (slots.1.symm.trans (alike.trans slots.2))

/-! ## One step -/

omit [DecidableEq T] in
/-- A step from a place that no place of `D` covers, to one selection. -/
theorem step_before {a : StepR T} {q : Place} {y : Sel} (nd : a ≠ .deref) (one : a.many = false)
    (kept : ∀ p, q.covers p = true → ¬ UnderWritten D p → SameNode S s p) (free : ¬ UnderWritten D q)
    (window : WindowKept tc S s q a) (h : formationStep tc val s (.one q) a = some y) :
    (∃ w, y = .one w ∧ UnderWritten D w) ∨ formationStep tc val S (.one q) a = some y := by
  obtain ⟨b, sh, sel⟩ := formation_parts h
  cases a with
  | deref => exact absurd rfl nd
  | field i => exact .inr (formation_of rfl rfl (formation_sel h))
  | payload v i => exact .inr (formation_of rfl rfl (formation_sel h))
  | measure m => exact .inr (formation_of rfl rfl (formation_sel h))
  | key i =>
    simp only [selStep] at sel
    split at sel
    · rename_i k t ps e
      obtain ⟨qs, e'⟩ := (kept q (ov_covers_refl q) free).parts e
      refine .inr (formation_of rfl rfl ?_)
      simp only [selStep, e']
      exact sel
    · cases sel
  | index t i =>
    simp only [selStep] at sel
    obtain ⟨⟨n', hd, c⟩, d', eq⟩ := Option.bind_eq_some_iff.mp sel
    simp only [Sel.stepBound, Sel.len?, (ov_desc_words d').1, Option.any_some, decide_eq_true_eq] at b
    simp only [Sel.stepShaped, Sel.lenShaped, d', Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at sh
    obtain ⟨n, d, le, slots⟩ := window n' hd c d' sh.2
    by_cases below : val i < n
    · refine .inr (formation_of ?_ ?_ (by simp only [selStep]; exact Option.bind_eq_some_iff.mpr ⟨_, d, eq⟩))
      · simp only [Sel.stepBound, Sel.len?, (ov_desc_words d).1, Option.any_some, decide_eq_true_eq]
        exact below
      · simp only [Sel.stepShaped, Sel.lenShaped, d, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨sh.1, le⟩
    · have at_ : y = .one (slotAt tc t q hd c (val i)) := by
        simp only [slotPlaces, List.map_cons, List.head?_cons, Option.map_some] at eq
        exact (Option.some.inj eq).symm
      exact .inl ⟨_, at_, slot_moved (kept _ (ov_covers_below q _)) (slots _ (Nat.lt_of_lt_of_le b sh.2))
        fun same => below (same.2 b)⟩
  | _ => cases one

omit [DecidableEq T] in
/-- The slots a step takes from a window that no place of `D` covers. -/
theorem slots_before {a : StepR T} {t : T} {q e : Place} {n' h c : Nat} {offs : List Nat}
    (kept : ∀ p, q.covers p = true → ¬ UnderWritten D p → SameNode S s p)
    (whole : tc.segmented t = false) (d' : descriptor s q = some (n', h, c)) (le' : n' ≤ c)
    (window : ∀ n' h c, descriptor s q = some (n', h, c) → n' ≤ c → ∃ n, descriptor S q = some (n, h, c) ∧ n ≤ c ∧
      ∀ j, j < c → ((S.get? (slotAt tc t q h c j)).isSome = true ↔ j < n) ∧
        ((s.get? (slotAt tc t q h c j)).isSome = true ↔ j < n'))
    (reached : ∀ n j, n ≤ c → j ∈ offs → j < c ∧ ((j < n ↔ j < n') → SlotReached tc val n c a t j))
    (he : e ∈ (Sel.elems q.run (slotPlaces (tc.subscript t) q h c offs)).places) :
    UnderWritten D e ∨ CallReach tc val S (.one q) [a] e := by
  obtain ⟨n, d, le, slots⟩ := window n' h c d' le'
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  obtain ⟨lt, goes⟩ := reached n j le hj
  by_cases same : j < n ↔ j < n'
  · exact .inr (.slots d whole le (goes same))
  · exact .inl (slot_moved (kept _ (ov_covers_below q _)) (slots j lt) same)

omit [DecidableEq T] in
/-- A step from a place that no place of `D` covers, to several places. -/
theorem many_before {a : StepR T} {q e : Place} {y : Sel} (many : a.many = true)
    (kept : ∀ p, q.covers p = true → ¬ UnderWritten D p → SameNode S s p) (free : ¬ UnderWritten D q)
    (window : WindowKept tc S s q a) (h : formationStep tc val s (.one q) a = some y) (he : e ∈ y.places) :
    UnderWritten D e ∨ CallReach tc val S (.one q) [a] e := by
  obtain ⟨b, sh, sel⟩ := formation_parts h
  have same : formationStep tc val S (.one q) a = some y → CallReach tc val S (.one q) [a] e :=
    fun formed => .step formed (.done he)
  cases a with
  | keys i =>
    simp only [selStep] at sel
    split at sel
    · rename_i k t ps e'
      obtain ⟨qs, e''⟩ := (kept q (ov_covers_refl q) free).parts e'
      refine .inr (same (formation_of rfl rfl ?_))
      simp only [selStep, e'']
      exact sel
    · cases sel
  | range t lo hi =>
    simp only [selStep] at sel
    obtain ⟨⟨n', hd, c⟩, d', rfl⟩ := Option.map_eq_some_iff.mp sel
    simp only [Sel.stepBound, Sel.len?, (ov_desc_words d').1, Option.any_some, decide_eq_true_eq] at b
    simp only [Sel.stepShaped, Sel.lenShaped, d', Option.any_some, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at sh
    refine slots_before kept sh.1.1 d' sh.1.2 window (fun n j _ hj => ?_) he
    have m := mem_offsets.mp hj
    exact ⟨by omega, fun e => ⟨rfl, m.1, m.2, e.2 (by omega)⟩⟩
  | page t k =>
    simp only [selStep] at sel
    obtain ⟨⟨n', hd, c⟩, d', rfl⟩ := Option.map_eq_some_iff.mp sel
    simp only [Sel.stepShaped, Sel.lenShaped, d', Option.any_some, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at sh
    refine slots_before kept sh.1.1 d' sh.1.2 window (fun n j _ hj => ?_) he
    have m := mem_offsets.mp hj
    have end_ := Nat.lt_min.mp m.2
    exact ⟨Nat.lt_of_lt_of_le end_.2 sh.1.2, fun e => ⟨rfl, m.1, end_.1, e.2 end_.2⟩⟩
  | part t w =>
    simp only [selStep] at sel
    obtain ⟨⟨n', hd, c⟩, d', rfl⟩ := Option.map_eq_some_iff.mp sel
    simp only [Sel.stepShaped, Sel.lenShaped, d', Option.any_some, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at sh
    refine slots_before kept sh.1 d' sh.2 window (fun n j _ hj => ?_) he
    cases w with
    | next =>
      by_cases room : n' < c
      · simp only [partOffsets, room, ite_true, List.mem_singleton] at hj
        exact ⟨by omega, fun e => ⟨rfl, by omega, by omega⟩⟩
      · simp only [partOffsets, room, ite_false, List.not_mem_nil] at hj
    | last =>
      by_cases some_ : 0 < n'
      · simp only [partOffsets, some_, ite_true, List.mem_singleton] at hj
        exact ⟨by omega, fun e => ⟨rfl, by omega⟩⟩
      · simp only [partOffsets, some_, ite_false, List.not_mem_nil] at hj
    | filled =>
      have m := mem_offsets.mp hj
      exact ⟨by omega, fun e => ⟨rfl, e.2 m.2⟩⟩
    | free =>
      have m := mem_offsets.mp hj
      exact ⟨m.2, fun e => ⟨rfl, by omega, m.2⟩⟩
  | segAll t =>
    simp only [selStep] at sel
    obtain ⟨x, d', eq⟩ := Option.map_eq_some_iff.mp sel
    exact .inr (same (formation_of rfl sh
      (by simp only [selStep]; exact Option.map_eq_some_iff.mpr ⟨x, window.trans d', eq⟩)))
  | segment t i =>
    simp only [selStep] at sel
    split at sel
    · rename_i v n hd c hv d'
      have d := window.1.trans d'
      obtain ⟨v', hv'⟩ := desc_owned d
      have extent := window.2 (val i) v' v hv' hv
      simp only [Sel.stepBound, Sel.len?, (ov_desc_words d').1, Option.any_some, decide_eq_true_eq] at b
      refine .inr (same (formation_of ?_ ?_ ?_))
      · simp only [Sel.stepBound, Sel.len?, (ov_desc_words d).1, Option.any_some, decide_eq_true_eq]
        exact b
      · simp only [Sel.stepShaped, hv, d'] at sh
        simp only [Sel.stepShaped, hv', d, extent]
        exact sh
      · simp only [selStep, hv', d, extent]
        exact sel
    · cases sel
  | _ => cases many

/-! ## A path -/

/-- What steps select from a selection lies under what it reaches. -/
theorem steps_under {ts : List (StepR T)} {z X : Sel} (nd : .deref ∉ ts) (h : stepsFrom tc val s z ts = some X)
    {e : Place} (he : e ∈ X.reach) : ∃ p ∈ z.reach, p.covers e = true := by
  refine ov_fold_covers_nd (tc := tc) (val := val) (st := s) ts (fun a ha e => nd (e ▸ ha)) (some z) e ?_
  rw [show ts.foldl (ovStep tc val s) (some z) = some X from fold_steps h]
  exact he

/-- **Each place a path selects in the later store lies under a place the call
may write, or is one the path reaches from the store the call began in.** `R`
holds of the roots at which the places outside `D` are as they were. -/
theorem reached_before {R : Root → Prop} (kept : ∀ p, R p.root → ¬ UnderWritten D p → SameNode S s p) :
    ∀ {ts : List (StepR T)} {z X : Sel} {e : Place}, .deref ∉ ts →
      (∀ as a bs, ts = as ++ a :: bs → a.many = true → bs = []) → (∀ p ∈ z.reach, R p.root) →
      (∀ as a bs q, ts = as ++ a :: bs → stepsFrom tc val s z as = some (.one q) → ¬ UnderWritten D q →
        WindowKept tc S s q a) →
      stepsFrom tc val s z ts = some X → e ∈ X.places → UnderWritten D e ∨ CallReach tc val S z ts e
  | [], z, X, e, _, _, _, _, h, he => .inr (.done (by rw [Option.some.inj (show some z = some X from h)]; exact he))
  | a :: ts, z, X, e, nd, last, rooted, windows, h, he => by
    obtain ⟨y, formed, rest⟩ := from_cons h
    have nd' : .deref ∉ ts := fun m => nd (List.mem_cons_of_mem _ m)
    have na : a ≠ .deref := fun e => nd (e ▸ List.mem_cons_self)
    have on : formationStep tc val S z a = some y → UnderWritten D e ∨ CallReach tc val S z (a :: ts) e := by
      intro before
      have rooted' : ∀ p ∈ y.reach, R p.root := by
        intro p hp
        obtain ⟨p₀, h₀, cov⟩ := steps_under (ts := [a]) (fun m => na (List.mem_singleton.mp m).symm)
          (cons_from formed rfl) hp
        rw [(ov_covers_iff.mp cov).1]
        exact rooted p₀ h₀
      rcases reached_before kept nd' (fun as b bs e => last (a :: as) b bs (congrArg (List.cons a) e)) rooted'
        (fun as b bs q e hw => windows (a :: as) b bs q (congrArg (List.cons a) e) (cons_from formed hw)) rest he with
        under | goes
      · exact .inl under
      · exact .inr (.step before goes)
    cases z with
    | elems b es => exact on ((formationStep_congr a fun q e => by cases e).trans formed)
    | one q =>
      by_cases free : UnderWritten D q
      · obtain ⟨p, hp, cov⟩ := steps_under nd h (Sel.places_reach he)
        cases List.mem_singleton.mp hp
        exact .inl (free.trans cov)
      · have near : ∀ p, q.covers p = true → ¬ UnderWritten D p → SameNode S s p := fun p cov =>
          kept p (by rw [(ov_covers_iff.mp cov).1]; exact rooted q List.mem_cons_self)
        have window := windows [] a ts q rfl rfl free
        cases many : a.many with
        | true =>
          cases last [] a ts rfl many
          obtain rfl : y = X := Option.some.inj (show some y = some X from rest)
          exact many_before many near free window formed he
        | false =>
          rcases step_before na many near free window formed with ⟨w, rfl, low⟩ | before
          · obtain ⟨p, hp, cov⟩ := steps_under nd' rest (Sel.places_reach he)
            cases List.mem_singleton.mp hp
            exact .inl (low.trans cov)
          · exact on before

end CallProof
end Kernel
