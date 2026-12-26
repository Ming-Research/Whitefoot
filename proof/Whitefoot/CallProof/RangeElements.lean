import Whitefoot.CallProof.RangeVerdict
import Whitefoot.CallProof.Walks
import Whitefoot.ComparedCalls
import Whitefoot.OwnProofs.TargetIdentities

/-!
# What a verdict says of a range past its window's length [EFF-5, OWN-7]

A call may pass ends for a range of its callee's row that the callee has yet to
compare with the length. The range's path does not stand then, and the
judgment's soundness (`ViewsProof.locationsApart`) says nothing of it. Each
element it still has below the length is selected by a path that does stand:
the range's, with the range replaced by an index no step captured
(`element`). The verdict on the range is one on that path
(`judgeLoc_ended`), so the element is apart from what the other location
selects and covers no storage a part of it ends at (`below_apart`).

Where the verdict rests on the function's row (`Query.apart`), the row's
judgment of a range past the length says it (`RowRangesApartOn`).
-/

namespace Kernel
namespace CallProof

open Joins RowComparison

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val w : Valuation} {entry st : Store} {act : ActId}
  {targets : Nat × String → Option Sel}

/-! ## Locations that stand -/

/-- A location meets the conditions `Realization.standsAt` asks and selects
`x`. -/
structure LocStands (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (l : Loc T) (x : Sel) : Prop where
  held : l.heldAt tc val st act targets = true
  target : l.targetHeld tc val st act targets = true
  select : l.select tc val st act targets = some x

omit [DecidableEq T] in
theorem append_from {as bs : List (StepR T)} {z y x : Sel} (one : stepsFrom tc val st z as = some y)
    (two : stepsFrom tc val st y bs = some x) : stepsFrom tc val st z (as ++ bs) = some x := by
  unfold stepsFrom at one two ⊢
  rw [List.foldl_append, one]
  exact two

/-- One formation step after a location that stands. -/
theorem LocStands.snoc {l : Loc T} {z y : Sel} {a : StepR T} (h : LocStands tc val st act targets l z)
    (nd : a ≠ .deref) (formed : formationStep tc val st z a = some y) :
    LocStands tc val st act targets (l.extend [a]) y := by
  have last : stepsFrom tc val st z [a] = some y := cons_from formed rfl
  cases l with
  | path p =>
    obtain ⟨r, ts⟩ := p
    obtain ⟨nd', u, hu, steps⟩ := steps_of_stands (r := r) (ts := ts) (x := z) ⟨h.held, h.select⟩
    have no : .deref ∉ ts ++ [a] := by
      intro mem
      rcases List.mem_append.mp mem with mem | mem
      · exact nd' mem
      · exact nd (List.mem_singleton.mp mem).symm
    have s := stands_of_steps (act := act) no hu (append_from steps last)
    exact ⟨s.1, rfl, s.2⟩
  | cover b t suf m =>
    obtain ⟨held, target, select⟩ := h
    cases e : targets t with
    | none => simp [Loc.targetHeld, e] at target
    | some sel =>
      simp only [Loc.heldAt, e, Option.all_some, Bool.and_eq_true, Bool.not_eq_true'] at held
      simp only [Loc.select, e] at select
      obtain ⟨all, walk⟩ := held_append held.2 select last
      have no : (suf ++ [a]).contains (.deref : StepR T) = false := by
        cases c : (suf ++ [a]).contains (.deref : StepR T) with
        | false => rfl
        | true =>
          rcases List.mem_append.mp (List.contains_iff_mem.mp c) with mem | mem
          · have has := List.contains_iff_mem.mpr mem
            rw [held.1.2] at has
            cases has
          · exact absurd (List.mem_singleton.mp mem).symm nd
      refine ⟨?_, target, ?_⟩
      · simp only [Loc.extend, Loc.heldAt, e, Option.all_some, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨held.1.1, no⟩, all⟩
      · simp only [Loc.extend, Loc.select, e]
        exact walk

/-- A place stands under any values its steps' symbols keep. -/
theorem place_same {p : RPlace T} {x : Sel} (h : p.Stands tc val st act x)
    (same : ∀ i ∈ p.steps.flatMap StepR.syms, val i = w i) : p.Stands tc w st act x := by
  obtain ⟨r, ts⟩ := p
  obtain ⟨nd, z, hz, steps⟩ := steps_of_stands h
  exact stands_of_steps nd hz
    ((TargetIdentities.stepsFrom_congr z ts fun i hi => (same i hi).symm).trans steps)

theorem targetHeld_same {l : Loc T} (same : ∀ i ∈ l.syms, val i = w i)
    (h : l.targetHeld tc val st act targets = true) : l.targetHeld tc w st act targets = true := by
  cases l with
  | path p => rfl
  | cover a t suf m =>
    have anchor : concretize tc val st act a = concretize tc w st act a :=
      concretize_congr a fun i hi => same i (List.mem_append_left _ hi)
    cases e : targets t with
    | none => simp [Loc.targetHeld, e] at h
    | some sel =>
      simp only [Loc.targetHeld, e, Option.any_some, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, cover_iff.mpr ?_⟩
      rw [← anchor]
      exact cover_iff.mp h.2

theorem LocStands.same {l : Loc T} {x : Sel} (h : LocStands tc val st act targets l x)
    (same : ∀ i ∈ l.syms, val i = w i) : LocStands tc w st act targets l x := by
  cases l with
  | path p =>
    have s := place_same (p := p) (x := x) ⟨h.held, h.select⟩ same
    exact ⟨s.1, rfl, s.2⟩
  | cover a t suf m =>
    have target := targetHeld_same same h.target
    obtain ⟨held, target', select⟩ := h
    cases e : targets t with
    | none => simp [Loc.targetHeld, e] at target'
    | some sel =>
      simp only [Loc.targetHeld, e, Option.any_some, Bool.and_eq_true] at target'
      simp only [Loc.heldAt, e, Option.all_some, Bool.and_eq_true, Bool.not_eq_true'] at held
      simp only [Loc.select, e] at select
      obtain ⟨u, hu⟩ := present (cover_iff.mp target'.2)
      have anchor := place_same (p := a) (x := u) ⟨held.1.1, hu⟩ fun i hi => same i (List.mem_append_left _ hi)
      have steps : stepsFrom tc w st sel suf = some x :=
        (TargetIdentities.stepsFrom_congr sel suf fun i hi => (same i (List.mem_append_right _ hi)).symm).trans
          (ViewsProof.stepsFrom_of_held held.2 select)
      refine ⟨?_, target, ?_⟩
      · simp only [Loc.heldAt, e, Option.all_some, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨anchor.1, held.1.2⟩, held_steps steps⟩
      · simp only [Loc.select, e]
        exact fold_steps steps

/-- A location that stands selects storage under what each cut of its known
prefix does. -/
theorem LocStands.cut {l : Loc T} {x : Sel} (h : LocStands tc val st act targets l x) (n : Nat) :
    ∃ u, (l.known.take n).Stands tc val st act u ∧ Encloses (some u) x.places x.base? :=
  cut_stands (ViewsProof.cut_of_held h.held h.target h.select n)

/-! ## A range below the length -/

omit [DecidableEq T] in
theorem last_split {ss : List (StepR T)} {a : StepR T} (h : ss.getLast? = some a) : ss = ss.dropLast ++ [a] := by
  rcases List.eq_nil_or_concat ss with rfl | ⟨front, b, rfl⟩
  · cases h
  · rw [List.concat_eq_append] at h ⊢
    rw [List.getLast?_append, List.getLast?_singleton, Option.some_or] at h
    rw [List.dropLast_concat, Option.some.inj h]

omit [DecidableEq T] in
theorem front_extend {l : Loc T} {a : StepR T} (h : l.last? = some a) : l = l.front.extend [a] := by
  cases l with
  | path p =>
    obtain ⟨r, ts⟩ := p
    exact congrArg (fun ss => Loc.path ⟨r, ss⟩) (last_split (ss := ts) h)
  | cover b t suf m => exact congrArg (fun ss => Loc.cover b t ss m) (last_split (ss := suf) h)

omit [DecidableEq T] in
theorem extend_front (l : Loc T) (a : StepR T) : (l.extend [a]).front = l ∧ (l.extend [a]).last? = some a := by
  cases l with
  | path p => simp [Loc.extend, RPlace.extend, Loc.front, Loc.last?]
  | cover b t suf m => simp [Loc.extend, Loc.front, Loc.last?]

omit [DecidableEq T] in
theorem extend_syms (l : Loc T) (a : StepR T) :
    (∀ i ∈ l.syms, i ∈ (l.extend [a]).syms) ∧ ∀ i ∈ a.syms, i ∈ (l.extend [a]).syms := by
  cases l with
  | path p =>
    simp only [Loc.extend, RPlace.extend, Loc.syms, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append]
    exact ⟨fun _ h => .inl h, fun _ h => .inr h⟩
  | cover b t suf m =>
    simp only [Loc.extend, Loc.syms, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append]
    exact ⟨fun _ h => h.imp id .inl, fun _ h => .inr (.inr h)⟩

theorem below_parts {l : Loc T} {x : Sel} (h : l.belowLength tc val st act targets = some x) :
    ∃ t lo hi z, l = l.front.extend [.range t lo hi] ∧ LocStands tc val st act targets l.front z ∧
      z.rangeBelow tc st t (val lo) (val hi) = some x := by
  unfold Loc.belowLength at h
  split at h
  · rename_i t lo hi last
    split at h
    · rename_i ok
      obtain ⟨held, target⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨z, hz, hx⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨t, lo, hi, z, front_extend last, ⟨held, target, hz⟩, hx⟩
    · cases h
  · cases h

theorem below_of {l : Loc T} {t : T} {lo hi : Sym} {z x : Sel} (h : LocStands tc val st act targets l z)
    (cut : z.rangeBelow tc st t (val lo) (val hi) = some x) :
    (l.extend [.range t lo hi]).belowLength tc val st act targets = some x := by
  obtain ⟨front, last⟩ := extend_front l (.range t lo hi)
  unfold Loc.belowLength
  rw [last]
  dsimp only
  rw [front, h.held, h.target, h.select]
  exact cut

theorem below_same {l : Loc T} {x : Sel} (h : l.belowLength tc val st act targets = some x)
    (same : ∀ i ∈ l.syms, val i = w i) : l.belowLength tc w st act targets = some x := by
  obtain ⟨t, lo, hi, z, eq, stands, cut⟩ := below_parts h
  obtain ⟨inFront, inLast⟩ := extend_syms l.front (.range t lo hi)
  rw [← eq] at inFront inLast
  rw [same lo (inLast lo (by simp [StepR.syms])), same hi (inLast hi (by simp [StepR.syms]))] at cut
  rw [eq]
  exact below_of (stands.same fun i hi => same i (inFront i hi)) cut

omit [DecidableEq T] in
/-- Each place a range holds below the length is what an index from its lower
end up to its upper one selects, within the bound and the shape of the storage
or range it is taken of. -/
theorem range_element {z x : Sel} {t : T} {lo hi : Nat} {p : Place} (h : z.rangeBelow tc st t lo hi = some x)
    (mem : p ∈ x.places) : ∃ j, lo ≤ j ∧ j < hi ∧ ∀ (v : Valuation) (k : Sym), v k = j →
      formationStep tc v st z (.index t k) = some (.one p) := by
  cases z with
  | one q =>
    simp only [Sel.rangeBelow] at h
    obtain ⟨⟨n, d, c⟩, hd, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i ok
      obtain rfl := Option.some.inj h
      obtain ⟨plain, le⟩ := Bool.and_eq_true_iff.mp ok
      have mem : p ∈ slotPlaces (tc.subscript t) q d c (offsets lo (min hi n)) := mem
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
      have within := mem_offsets.mp hj
      refine ⟨j, within.1, by omega, fun v k hk => ?_⟩
      have len : wordAt st q Layout.len = some n := (ov_desc_words hd).1
      have bound : (Sel.one q).stepBound tc v st (.index t k) = true := by
        show (wordAt st q Layout.len).any (fun n => decide (v k < n)) = true
        rw [len, hk]
        exact decide_eq_true (by omega)
      have shape : (Sel.one q).stepShaped tc v st (.index t k) = true := by
        show (!tc.segmented t && (descriptor st q).any fun (n, _, c) => decide (n ≤ c)) = true
        rw [plain, hd]
        exact le
      have sel : selStep tc v st (.one q) (.index t k) =
          some (.one (q.below (Layout.slotPath ((tc.subscript t).slot d c j)))) := by
        simp only [selStep, hd, Option.bind_some, slotPlaces, hk, List.map_cons, List.map_nil, List.head?_cons,
          Option.map_some]
      unfold formationStep
      rw [bound, shape]
      exact sel
    · cases h
  | elems b es =>
    simp only [Sel.rangeBelow] at h
    split at h
    · cases h
    · obtain rfl := Option.some.inj h
      have mem : p ∈ (es.drop lo).take (hi - lo) := mem
      obtain ⟨i, inside, at_⟩ := List.getElem_of_mem mem
      have here : ((es.drop lo).take (hi - lo))[i]? = some p := by
        rw [← at_]
        exact List.getElem?_eq_getElem inside
      have len := inside
      rw [List.length_take, List.length_drop] at len
      rw [List.getElem?_take_of_lt (by omega : i < hi - lo), List.getElem?_drop] at here
      refine ⟨lo + i, by omega, by omega, fun v k hk => ?_⟩
      have bound : (Sel.elems b es).stepBound tc v st (.index t k) = true := by
        show decide (v k < es.length) = true
        rw [hk]
        exact decide_eq_true (by omega)
      have shape : (Sel.elems b es).stepShaped tc v st (.index t k) = true := rfl
      have sel : selStep tc v st (.elems b es) (.index t k) = some (.one p) := by
        show es[v k]?.map Sel.one = some (.one p)
        rw [hk, here]
        rfl
      unfold formationStep
      rw [bound, shape]
      exact sel

/-! ## The answers that are true of a store -/

/-- What the store and the values answer, but for whether two places are
apart. The answers may be those of an earlier store (`entry` below) than the
one the locations are read in. -/
def truth (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId) : Query T → Bool :=
  noApart fun q => q.holds tc val st act

omit [DecidableEq T] in
theorem truth_facts (cells : LawfulCells tc) (held : heldWellFormed st act = true) :
    RowFacts tc (truth tc val entry act) val entry st act :=
  ⟨cells, held, fun _ _ yes => (Bool.and_eq_true_iff.mp yes).2, fun _ _ _ _ yes => (Bool.false_ne_true yes).elim⟩

omit [DecidableEq T] in
theorem truth_clear : RowsClear tc (truth tc val entry act) val st act := by
  intro p q k z y says
  exact says.elim (fun says => (Bool.false_ne_true says).elim) fun says => (Bool.false_ne_true says).elim

variable {pr : Query T → Bool} {k : Sym}

omit [DecidableEq T] in
theorem lenOf_same {b : RPlace T} (off : ∀ i, i ≠ k → w i = val i) (fresh : Fresh k b.steps) :
    lenOf tc w st act b = lenOf tc val st act b := by
  unfold lenOf
  rw [concretize_congr b fun i hi => off i (fresh i hi)]

omit [DecidableEq T] in
theorem truth_keeps (yes : ∀ q, q.isApart = false → pr q = true → q.holds tc val st act = true)
    (off : ∀ i, i ≠ k → w i = val i) : Keeps pr (truth tc w st act) k where
  ne i j hi hj h := by
    have h := yes (.ne i j) rfl h
    show (Query.ne i j : Query T).holds tc w st act = true
    simp only [Query.holds, off i hi, off j hj] at h ⊢
    exact h
  lt i j hi hj h := by
    have h := yes (.lt i j) rfl h
    show (Query.lt i j : Query T).holds tc w st act = true
    simp only [Query.holds, off i hi, off j hj] at h ⊢
    exact h
  le i j hi hj h := by
    have h := yes (.le i j) rfl h
    show (Query.le i j : Query T).holds tc w st act = true
    simp only [Query.holds, off i hi, off j hj] at h ⊢
    exact h
  ltLen i b hi fresh h := by
    have h := yes (.ltLen i b) rfl h
    show (Query.ltLen i b).holds tc w st act = true
    simp only [Query.holds, off i hi, lenOf_same off fresh] at h ⊢
    exact h
  leLen i b hi fresh h := by
    have h := yes (.leLen i b) rfl h
    show (Query.leLen i b).holds tc w st act = true
    simp only [Query.holds, off i hi, lenOf_same off fresh] at h ⊢
    exact h

omit [DecidableEq T] in
theorem truth_within {lo hi : Sym} {j : Nat}
    (yes : ∀ q, q.isApart = false → pr q = true → q.holds tc val st act = true)
    (off : ∀ i, i ≠ k → w i = val i) (at_ : w k = j) (ge : val lo ≤ j) (lt : j < val hi) :
    Within pr (truth tc w st act) k lo hi where
  order := by
    cases h : pr (.le hi lo) with
    | false => rfl
    | true =>
      have := of_decide_eq_true (show decide (val hi ≤ val lo) = true from yes (.le hi lo) rfl h)
      omega
  above i hi' h := by
    have := of_decide_eq_true (show decide (val hi ≤ val i) = true from yes (.le hi i) rfl h)
    refine show decide (w k < w i) = true from decide_eq_true ?_
    rw [at_, off i hi']
    omega
  start i hi' h := by
    have := of_decide_eq_true (show decide (val i ≤ val lo) = true from yes (.le i lo) rfl h)
    refine show decide (w i ≤ w k) = true from decide_eq_true ?_
    rw [at_, off i hi']
    omega
  under i hi' h := by
    have := of_decide_eq_true (show decide (val i < val lo) = true from yes (.lt i lo) rfl h)
    refine show decide (w i < w k) = true from decide_eq_true ?_
    rw [at_, off i hi']
    omega
  inside b fresh h := by
    have h := yes (.leLen hi b) rfl h
    show (Query.ltLen k b).holds tc w st act = true
    simp only [Query.holds] at h ⊢
    rw [lenOf_same off fresh]
    cases e : lenOf tc val st act b with
    | none =>
      rw [e] at h
      cases h
    | some n =>
      rw [e] at h
      have := of_decide_eq_true h
      refine decide_eq_true ?_
      rw [at_]
      omega

/-! ## An element as a location of its own -/

/-- Of two locations the judgment separates, the one that ends in a range past
the length has each element below it as a location that stands, under values
that differ from the present ones only at a symbol of neither, and the
judgment separates that location from the other. -/
theorem element {l r : Loc T} {x : Sel} {p : Place}
    (yes : ∀ q, q.isApart = false → pr q = true → q.holds tc val entry act = true)
    (silent : ∀ p q, pr (.apart p q) = false)
    (judged : judgeLoc tc pr l r = .disjoint ∨ judgeLoc tc pr r l = .disjoint)
    (below : l.belowLength tc val st act targets = some x) (mem : p ∈ x.places) :
    ∃ (w : Valuation) (l' : Loc T), (∀ i ∈ l.syms ++ r.syms, val i = w i) ∧
      LocStands tc w st act targets l' (.one p) ∧
      (judgeLoc tc (truth tc w entry act) l' r = .disjoint ∨ judgeLoc tc (truth tc w entry act) r l' = .disjoint) := by
  obtain ⟨t, lo, hi, z, eq, stands, cut⟩ := below_parts below
  obtain ⟨j, ge, lt, formed⟩ := range_element cut mem
  obtain ⟨k, new⟩ := fresh_exists (l.syms ++ r.syms)
  have newL : ∀ i ∈ l.syms, i ≠ k := fun i h => new i (List.mem_append_left _ h)
  have newR : ∀ i ∈ r.syms, i ≠ k := fun i h => new i (List.mem_append_right _ h)
  let w : Valuation := fun i => if i = k then j else val i
  have off : ∀ i, i ≠ k → w i = val i := fun i ne => ite_eq_right ne
  have at_ : w k = j := ite_eq_left rfl
  obtain ⟨inFront, _⟩ := extend_syms l.front (.range t lo hi)
  rw [← eq] at inFront
  have K := truth_keeps yes off
  have W := truth_within yes off at_ ge lt
  have ended : LocEnded t lo hi k l (l.front.extend [.index t k]) := by
    have h := LocEnded.extend (t := t) (lo := lo) (hi := hi) (k := k) l.front
    rwa [← eq] at h
  refine ⟨w, l.front.extend [.index t k], fun i h => (off i (new i h)).symm,
    (stands.same fun i h => (off i (newL i (inFront i h))).symm).snoc (by simp) (formed w k at_), ?_⟩
  rcases judged with h | h
  · exact .inl (judgeLoc_ended K W silent ended (.refl r) (.inr rfl) newL newR h)
  · exact .inr (judgeLoc_ended K W silent (.refl r) ended (.inl rfl) newR newL h)

/-! ## A verdict that rests on the function's row -/

/-- The row's answers say what `RowApartOn` and `RowRangesApartOn` do. -/
structure RowSays (tc : TypeCells T) (pr : Query T → Bool) (val : Valuation) (st : Store) (act : ActId) : Prop where
  stands : ∀ p q y, (pr (.apart p q) = true ∨ pr (.apart q p) = true) → q.Stands tc val st act y →
    (∀ x, p.Stands tc val st act x → x.Apart y) ∧ ∀ k z, (p.take k).Stands tc val st act z → y.clears z
  below : ∀ p q x, (pr (.apart p q) = true ∨ pr (.apart q p) = true) → p.StandsBelow tc val st act x →
    (∀ y, (q.Stands tc val st act y ∨ q.StandsBelow tc val st act y) → x.Apart y) ∧
      ∀ k z, (q.take k).Stands tc val st act z → x.clears z

/-- The answers separate two locations without the row's, or the row does at
the two known prefixes, each cut where they were compared. -/
def ByRow (pr : Query T → Bool) (l r : Loc T) : Prop :=
  ∃ n m, pr (.apart (l.known.take n) (r.known.take m)) = true ∨ pr (.apart (r.known.take m) (l.known.take n)) = true

theorem before_says {a b : RPlace T} (h : separatedBefore tc pr a b = true) :
    separatedBefore tc (noApart pr) a b = true ∨ ∃ n, pr (.apart (a.take n) (b.take n)) = true := by
  obtain ⟨roots, judged⟩ := Bool.and_eq_true_iff.mp h
  rcases judge_noApart (beq_iff_eq.mp judged) with h | h
  · exact .inl (Bool.and_eq_true_iff.mpr ⟨roots, beq_iff_eq.mpr h⟩)
  · exact .inr ⟨_, h⟩

theorem judgeLoc_says {l r : Loc T} (h : judgeLoc tc pr l r = .disjoint) :
    judgeLoc tc (noApart pr) l r = .disjoint ∨
      ∃ n m, pr (.apart (l.known.take n) (r.known.take m)) = true ∨
        pr (.apart (r.known.take m) (l.known.take n)) = true := by
  cases l with
  | path p =>
    cases r with
    | path q =>
      refine (judge_noApart h).imp id fun h => ⟨p.steps.length, q.steps.length, .inl ?_⟩
      show pr (.apart (p.take p.steps.length) (q.take q.steps.length)) = true
      rw [ViewsProof.take_whole, ViewsProof.take_whole]
      exact h
    | cover b u s m =>
      exact (before_says (before_verdict h)).imp (fun h => ite_eq_left h) fun ⟨n, h⟩ => ⟨n, n, .inr h⟩
  | cover a t s m =>
    cases r with
    | path q => exact (before_says (before_verdict h)).imp (fun h => ite_eq_left h) fun ⟨n, h⟩ => ⟨n, n, .inl h⟩
    | cover b u s' m' =>
      simp only [judgeLoc] at h ⊢
      by_cases eq : (t == u) = true
      · rw [ite_eq_left eq] at h ⊢
        rw [noApart_steps]
        exact .inl h
      · rw [ite_eq_right eq] at h ⊢
        exact (before_says (before_verdict h)).imp (fun h => ite_eq_left h) fun ⟨n, h⟩ => ⟨n, n, .inl h⟩

/-- At each cut of a location's known prefix, what stands there or holds below
the length encloses place `p`. -/
def Around (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId) (l : Loc T) (p : Place) : Prop :=
  ∀ n, ∃ u, ((l.known.take n).Stands tc val st act u ∨ (l.known.take n).StandsBelow tc val st act u) ∧
    Encloses (some u) (Sel.one p).places (Sel.one p).base?

theorem encloses_place {u x : Sel} {p : Place} (h : Encloses (some u) x.places x.base?) (mem : p ∈ x.places) :
    Encloses (some u) (Sel.one p).places (Sel.one p).base? := by
  refine ⟨fun q hq => ?_, fun q hq => by cases hq⟩
  rw [List.mem_singleton.mp hq]
  exact h.1 p mem

theorem around_stands {l : Loc T} {x : Sel} {p : Place} (h : LocStands tc val st act targets l x)
    (mem : p ∈ x.places) : Around tc val st act l p := by
  intro n
  obtain ⟨u, hu, enc⟩ := h.cut n
  exact ⟨u, .inl hu, encloses_place enc mem⟩

theorem around_below {l : Loc T} {x : Sel} {p : Place} (h : l.belowLength tc val st act targets = some x)
    (mem : p ∈ x.places) : Around tc val st act l p := by
  intro n
  obtain ⟨t, lo, hi, z, eq, stands, cut⟩ := below_parts h
  obtain ⟨j, _, _, formed⟩ := range_element cut mem
  obtain ⟨k, new⟩ := fresh_exists l.front.syms
  let w : Valuation := fun i => if i = k then j else val i
  have off : ∀ i ∈ l.front.syms, val i = w i := fun i m => (ite_eq_right (new i m)).symm
  have there := (stands.same off).snoc (by simp) (formed w k (ite_eq_left rfl))
  obtain ⟨u, hu, enc⟩ := there.cut n
  generalize l.front = f at eq stands new off there hu
  subst eq
  cases f with
  | cover a v s m =>
    refine ⟨u, .inl (place_same hu fun i hi => (off i ?_).symm), enc⟩
    obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨b, List.mem_of_mem_take hb, hi⟩)
  | path q =>
    obtain ⟨r, ss⟩ := q
    rcases Nat.lt_or_ge ss.length n with lt | le
    · refine ⟨x, .inr ⟨ss, t, lo, hi, z, ?_, ⟨stands.held, stands.select⟩, cut⟩,
        encloses_place (encloses_self x) mem⟩
      show (ss ++ [StepR.range t lo hi]).take n = ss ++ [.range t lo hi]
      exact List.take_of_length_le (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    · have one : (Loc.extend (.path ⟨r, ss⟩) [.index t k]).known.take n = (⟨r, ss.take n⟩ : RPlace T) :=
        congrArg (RPlace.mk r) (List.take_append_of_le_length le)
      have two : (Loc.extend (.path ⟨r, ss⟩) [.range t lo hi]).known.take n = (⟨r, ss.take n⟩ : RPlace T) :=
        congrArg (RPlace.mk r) (List.take_append_of_le_length le)
      rw [one] at hu
      rw [two]
      refine ⟨u, .inl (place_same hu fun i hi => (off i ?_).symm), enc⟩
      obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
      exact List.mem_flatMap.mpr ⟨b, List.mem_of_mem_take hb, hi⟩

theorem RowSays.apart (R : RowSays tc pr val st act) {p q : RPlace T} {u v : Sel}
    (says : pr (.apart p q) = true ∨ pr (.apart q p) = true)
    (hu : p.Stands tc val st act u ∨ p.StandsBelow tc val st act u)
    (hv : q.Stands tc val st act v ∨ q.StandsBelow tc val st act v) : u.Apart v := by
  rcases hu with hu | hu
  · rcases hv with hv | hv
    · exact (R.stands p q v says hv).1 u hu
    · exact ((R.below q p v says.symm hv).1 u (.inl hu)).swap
  · exact (R.below p q u says hu).1 v hv

theorem RowSays.clears (R : RowSays tc pr val st act) {p q : RPlace T} {u z : Sel} {k : Nat}
    (says : pr (.apart p q) = true ∨ pr (.apart q p) = true)
    (hu : p.Stands tc val st act u ∨ p.StandsBelow tc val st act u) (hz : (q.take k).Stands tc val st act z) :
    u.clears z := by
  rcases hu with hu | hu
  · exact (R.stands q p u says.symm hu).2 k z hz
  · exact (R.below p q u says hu).2 k z hz

omit [DecidableEq T] in
/-- Where a location ends sooner, its known prefix is a cut of the longer
one's: the whole of it, or, of a path, a shorter one. -/
theorem cut_known {c r : Loc T} (h : c.CutOf r) :
    c.known = r.known ∨ ∃ k, c = .path (r.known.take k) := by
  have path {p' p : RPlace T} (root : p'.root = p.root) (steps : p'.steps <+: p.steps) :
      p' = p.take p'.steps.length := by
    cases p
    cases p'
    simp only [RPlace.take, RPlace.mk.injEq]
    exact ⟨root, List.prefix_iff_eq_take.mp steps⟩
  cases c with
  | path p' =>
    cases r with
    | path p => exact .inr ⟨_, congrArg Loc.path (path h.1 h.2)⟩
    | cover a t s m => exact .inr ⟨_, congrArg Loc.path (path h.1 h.2)⟩
  | cover a' t' s' m' =>
    cases r with
    | path p => exact h.elim
    | cover a t s m => exact .inl h.1

omit [DecidableEq T] in
theorem cut_syms {c r : Loc T} (h : c.CutOf r) : ∀ i ∈ c.syms, i ∈ r.syms := by
  have sub {as bs : List (StepR T)} (h : as <+: bs) : ∀ i ∈ as.flatMap StepR.syms, i ∈ bs.flatMap StepR.syms := by
    intro i m
    obtain ⟨b, hb, m⟩ := List.mem_flatMap.mp m
    exact List.mem_flatMap.mpr ⟨b, h.subset hb, m⟩
  cases c with
  | path p' =>
    cases r with
    | path p => exact sub h.2
    | cover a t s m => exact fun i m => List.mem_append_left _ (sub h.2 i m)
  | cover a' t' s' m' =>
    cases r with
    | path p => exact h.elim
    | cover a t s m =>
      obtain ⟨rfl, _, steps⟩ := h
      intro i m
      rcases List.mem_append.mp m with m | m
      · exact List.mem_append_left _ m
      · exact List.mem_append_right _ (sub steps i m)

/-- What the row says of an element of the first location, against the second
and against a part of it. -/
theorem byRow_apart (R : RowSays tc pr val st act) {l r : Loc T} {p : Place} (says : ByRow pr l r)
    (around : Around tc val st act l p) :
    (∀ q, Around tc val st act r q → p.overlaps q = false) ∧
      ∀ c z, c.CutOf r → LocStands tc val st act targets c z → p.covers z.storage = false := by
  obtain ⟨n, m, says⟩ := says
  obtain ⟨u, hu, enc⟩ := around n
  constructor
  · intro q other
    obtain ⟨v, hv, enc'⟩ := other m
    exact (apart_under (x := .one p) (y := .one q) (R.apart says hu hv) enc enc').beside.1 p List.mem_cons_self q
      List.mem_cons_self
  · intro c z cut stands
    have clear : (Sel.one p).clears z → p.covers z.storage = false := fun h =>
      clears_places h p List.mem_cons_self
    -- A part that goes at least as far as the second prefix lies under it.
    have deep : c.known.take m = r.known.take m → p.covers z.storage = false := by
      intro same
      obtain ⟨v, hv, enc'⟩ := stands.cut m
      rw [same] at hv
      exact clear (clears_of_apart (apart_under (x := .one p) (R.apart says hu (.inl hv)) enc enc'))
    rcases cut_known cut with same | ⟨k, rfl⟩
    · exact deep (by rw [same])
    · rcases Nat.le_total k m with le | le
      · refine clear (clears_under (R.clears (k := k) says hu ?_) enc)
        rw [ViewsProof.take_shorter _ le]
        exact ⟨stands.held, stands.select⟩
      · exact deep (ViewsProof.take_shorter _ le)

/-! ## The judgment of a pair -/

/-- Of a pair the judgment separates in one order or the other, an element a
range of the first location has below the length is apart from what the second
selects, a range below the length too, and covers no storage a part of the
second ends at. -/
theorem below_apart (cells : LawfulCells tc) (held : heldWellFormed st act = true)
    (yes : ∀ q, q.isApart = false → pr q = true → q.holds tc val entry act = true) (R : RowSays tc pr val st act)
    {l r : Loc T} {x : Sel} {p : Place}
    (judged : judgeLoc tc pr l r = .disjoint ∨ judgeLoc tc pr r l = .disjoint)
    (below : l.belowLength tc val st act targets = some x) (mem : p ∈ x.places) :
    (∀ y, (LocStands tc val st act targets r y ∨ r.belowLength tc val st act targets = some y) → ∀ q ∈ y.places,
      p.overlaps q = false) ∧
    ∀ c z, c.CutOf r → r.known.hasDeref = false → r.targetHeld tc val st act targets = true →
      LocStands tc val st act targets c z → p.covers z.storage = false := by
  have silent : ∀ (pr : Query T → Bool) (p q : RPlace T), noApart pr (.apart p q) = false := fun _ _ _ => rfl
  have split : (judgeLoc tc (noApart pr) l r = .disjoint ∨ judgeLoc tc (noApart pr) r l = .disjoint) ∨
      ByRow pr l r := by
    rcases judged with h | h
    · exact (judgeLoc_says h).imp .inl id
    · exact (judgeLoc_says h).imp .inr fun ⟨n, m, h⟩ => ⟨m, n, h.symm⟩
  rcases split with judged | says
  · have yes' : ∀ q, q.isApart = false → noApart pr q = true → q.holds tc val entry act = true :=
      fun q no h => yes q no (Bool.and_eq_true_iff.mp h).2
    obtain ⟨w, l', same, stands, judged⟩ := element yes' (silent pr) judged below mem
    have sameR : ∀ i ∈ r.syms, val i = w i := fun i h => same i (List.mem_append_right _ h)
    constructor
    · intro y hy q hq
      rcases hy with hy | hy
      · have hy := hy.same sameR
        have facts := truth_facts (val := w) (entry := entry) cells held
        have apart : (Sel.one p).Apart y := by
          rcases judged with h | h
          · exact ViewsProof.locationsApart facts h stands.held hy.held stands.target hy.target stands.select hy.select
          · exact (ViewsProof.locationsApart facts h hy.held stands.held hy.target stands.target hy.select
              stands.select).swap
        exact apart.beside.1 p List.mem_cons_self q hq
      · obtain ⟨w', r', same', other, judged⟩ := element (val := w) (pr := truth tc w entry act)
          (fun q _ h => (Bool.and_eq_true_iff.mp h).2) (fun _ _ => rfl) judged.symm (below_same hy sameR) hq
        have stands := stands.same fun i h => same' i (List.mem_append_right _ h)
        have facts := truth_facts (val := w') (entry := entry) cells held
        have apart : (Sel.one p).Apart (.one q) := by
          rcases judged with h | h
          · exact (ViewsProof.locationsApart facts h other.held stands.held other.target stands.target other.select
              stands.select).swap
          · exact ViewsProof.locationsApart facts h stands.held other.held stands.target other.target stands.select
              other.select
        exact apart.beside.1 p List.mem_cons_self q List.mem_cons_self
    · intro c z cut resolved target hz
      have hz := hz.same fun i h => sameR i (cut_syms cut i h)
      exact clears_places (ViewsProof.cutClears (truth_facts (val := w) (entry := entry) cells held) truth_clear judged.symm cut resolved
        (targetHeld_same sameR target) hz.held hz.target stands.held stands.target hz.select stands.select) p
        List.mem_cons_self
  · obtain ⟨others, parts⟩ := byRow_apart (targets := targets) R says (around_below below mem)
    exact ⟨fun y hy q hq => others q (hy.elim (around_stands · hq) (around_below · hq)),
      fun c z cut _ _ hz => parts c z cut hz⟩

end CallProof
end Kernel
