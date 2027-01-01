module

public import Whitefoot.Realize
public import Whitefoot.OwnProofs.RowCuts

/-!
# OWN-7's judgment at the paths chapter 9 names

`Realize.lean` states `ResolvedOverlapSoundAt`; `resolvedOverlapAt` proves it
from the cell laws, the truth of the state's answers and the form of the
references the running frames hold. An exact pair is part L4's comparison of
two paths. Two summaries of one target are two walks from the one selection
the target is; any other pair with a summary is separated in the known
prefixes, which enclose what the locations select. `cutClears` is the same for
a path that ends sooner than one of the two.
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

open Joins RowComparison

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation} {st : Store} {act : ActId}
  {pr : Query T → Bool} {targets : Nat × String → Option Sel}

omit [DecidableEq T] in
theorem fold_none (tc : TypeCells T) (val : Valuation) (st : Store) (ss : List (StepR T)) :
    ss.foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) (none : Option Sel) = none := by
  induction ss with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Steps that meet their bounds and shapes are taken as a formation takes
them. -/
theorem stepsFrom_of_held {ss : List (StepR T)} {sel x : Sel} (h : stepsHeld tc val st sel ss = true)
    (hx : ss.foldl (fun acc s => acc.bind fun z => selStep tc val st z s) (some sel) = some x) :
    stepsFrom tc val st sel ss = some x := by
  induction ss generalizing sel with
  | nil => exact hx
  | cons s ss ih =>
    simp only [stepsHeld, Bool.and_eq_true] at h
    obtain ⟨⟨bound, shape⟩, rest⟩ := h
    simp only [List.foldl_cons, Option.bind_some] at hx
    cases e : selStep tc val st sel s with
    | none => rw [e, fold_none] at hx; cases hx
    | some y =>
      rw [e] at hx rest
      have formed : formationStep tc val st sel s = some y := by
        simp [formationStep, bound, shape, e]
      unfold stepsFrom
      simp only [List.foldl_cons, Option.bind_some, formed]
      exact ih rest hx

theorem noDeref {p : RPlace T} (h : p.hasDeref = false) : ∀ s ∈ p.steps, s ≠ .deref := by
  intro s hs e
  subst e
  have mem := List.contains_iff_mem.mpr hs
  unfold RPlace.hasDeref at h
  rw [mem] at h
  cases h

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

private theorem held_prefix {ss ts : List (StepR T)} (pre : ss <+: ts) {x : Sel}
    (h : stepsHeld tc val st x ts = true) : stepsHeld tc val st x ss = true := by
  obtain ⟨rest, rfl⟩ := pre
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.cons_append, stepsHeld, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    cases e : selStep tc val st x s with
    | none => rfl
    | some y =>
      rw [e] at h
      exact ih h.2

theorem held_known {l : Loc T} (held : l.heldAt tc val st act targets = true) :
    l.known.hasDeref = false := by
  cases l <;> simp only [Loc.heldAt, RPlace.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
  · exact held.1.1
  · exact held.1.1.1.1

/-- An earlier stop on a standing walk keeps its bounds and its target. -/
theorem cut_held {l c : Loc T} (cut : c.CutOf l) (held : l.heldAt tc val st act targets = true)
    (target : l.targetHeld tc val st act targets = true) :
    c.heldAt tc val st act targets = true ∧ c.targetHeld tc val st act targets = true := by
  have nd {as bs : List (StepR T)} (pre : as <+: bs) (h : bs.contains .deref = false) :
      as.contains .deref = false := by
    exact Bool.eq_false_iff.mpr fun m =>
      Bool.eq_false_iff.mp h (List.contains_iff_mem.mpr (pre.subset (List.contains_iff_mem.mp m)))
  have path {p q : RPlace T} (root : p.root = q.root) (pre : p.steps <+: q.steps)
      (ok : q.heldAt tc val st act = true) : p.heldAt tc val st act = true := by
    simp only [RPlace.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at ok ⊢
    exact ⟨⟨nd pre ok.1.1, bounded_prefix root pre ok.1.2⟩, shaped_prefix root pre ok.2⟩
  cases l with
  | path q =>
    cases c with
    | path p => exact ⟨path cut.1 cut.2 held, rfl⟩
    | cover => exact cut.elim
  | cover a t ss mark =>
    simp only [Loc.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
    cases c with
    | path p => exact ⟨path cut.1 cut.2 held.1.1, rfl⟩
    | cover a' t' ts mark' =>
      obtain ⟨ea, et, pre⟩ := cut
      subst a' t'
      refine ⟨?_, target⟩
      simp only [Loc.heldAt, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨⟨held.1.1, nd pre held.1.2⟩, ?_⟩
      cases e : targets t with
      | none => rfl
      | some y =>
        rw [e] at held
        exact held_prefix pre held.2

/-- What a location that meets its conditions selects lies under every cut of
its known prefix. -/
theorem cut_of_held {l : Loc T} {x : Sel} (h : l.heldAt tc val st act targets = true)
    (ht : l.targetHeld tc val st act targets = true) (hx : l.select tc val st act targets = some x) (n : Nat) :
    Cut tc val st act (l.known.take n) x := by
  have whole : ∃ a : RPlace T, a = l.known ∧ a.heldAt tc val st act = true ∧
      EnclosesIn st (concretize tc val st act a) x.places x.base? := by
    cases l with
    | path p =>
      refine ⟨p, rfl, h, ?_⟩
      have e : concretize tc val st act p = some x := hx
      rw [e]
      exact encloses_self x
    | cover a t suffix _ =>
      simp only [Loc.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨ha, nd⟩, steps⟩ := h
      refine ⟨a, rfl, ha, ?_⟩
      cases e : targets t with
      | none => simp [Loc.targetHeld, e] at ht
      | some sel =>
        simp only [Loc.targetHeld, e, Option.any_some, Bool.and_eq_true] at ht
        simp only [e, Option.all_some] at steps
        simp only [Loc.select, e] at hx
        have nd' : .deref ∉ suffix := by
          intro mem
          rw [List.contains_iff_mem.mpr mem] at nd
          cases nd
        exact encloses_steps nd' (stepsFrom_of_held steps hx) (cover_iff.mp ht.2)
  obtain ⟨a, rfl, held, enc⟩ := whole
  simp only [RPlace.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
  refine ⟨.cover l.known (0, "") [] {}, noDeref held.1.1, ?_, rfl, List.take_prefix _ _⟩
  exact Bool.and_eq_true_iff.mpr ⟨cover_iff.mpr enc, Bool.and_eq_true_iff.mpr ⟨held.1.2, held.2⟩⟩

/-- Each side of a comparison with a standing selection has an actual
selection at its known prefix, even for an empty range or a frozen target. -/
theorem selected_at_cut {p : RPlace T} {x : Sel} (h : Cut tc val st act p x) :
    ∃ u, concretize tc val st act p = some u := by
  have enc := h.facts.2.1
  cases hit : concretize tc val st act p with
  | some u => exact ⟨u, rfl⟩
  | none =>
    rw [hit] at enc
    have impossible : ∀ q, Covered st none q → False := by
      rintro q (⟨_, mem, _⟩ | ⟨_, mem, _⟩)
      · exact ov_cell_none mem
      · exact ov_reach_none mem
    exfalso
    cases x with
    | one q => exact impossible q (enc.1 q (List.mem_singleton.mpr rfl))
    | elems b es =>
      rcases enc.2 b rfl with h | ⟨_, _, eq, _⟩
      · exact impossible b h
      · cases eq

omit [DecidableEq T] in
theorem take_whole (p : RPlace T) : p.take p.steps.length = p := by
  simp [RPlace.take]

omit [DecidableEq T] in
theorem take_shorter (p : RPlace T) {k n : Nat} (h : k ≤ n) : (p.take n).take k = p.take k := by
  simp [RPlace.take, List.take_take, Nat.min_eq_left h]

theorem separated_judge {a b : RPlace T} (h : separatedBefore tc pr a b = true) :
    ∃ n, judge tc pr (a.take n) (b.take n) = .disjoint :=
  ⟨_, beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2⟩

theorem separated_of {a b : RPlace T} {v w : PathVerdict} (hw : w ≠ .disjoint)
    (h : (if separatedBefore tc pr a b then v else w) = .disjoint) : separatedBefore tc pr a b = true := by
  by_cases s : separatedBefore tc pr a b = true
  · exact s
  · rw [ite_eq_right s] at h
    exact absurd h hw

/-- Two summaries of one target are two walks from the selection the target
is. -/
structure FromTarget (tc : TypeCells T) (val : Valuation) (now : Store) (targets : Nat × String → Option Sel)
    (t : Nat × String) (s : List (StepR T)) (sel x : Sel) : Prop where
  target : targets t = some sel
  formed : sel.wellFormed = true
  noDeref : StepR.deref ∉ s
  walk : s.foldl (ovStep tc val now) (some sel) = some x
  ok : OkFrom tc val now (some sel) s

theorem fromTarget {a : RPlace T} {t : Nat × String} {s : List (StepR T)} {crossed : PathCrossings} {x : Sel}
    (h : (Loc.cover a t s crossed).heldAt tc val st act targets = true)
    (ht : (Loc.cover a t s crossed).targetHeld tc val st act targets = true)
    (hx : (Loc.cover a t s crossed).select tc val st act targets = some x) :
    ∃ sel, FromTarget tc val st targets t s sel x := by
  cases e : targets t with
  | none => simp [Loc.targetHeld, e] at ht
  | some sel =>
    simp only [Loc.targetHeld, e, Option.any_some, Bool.and_eq_true] at ht
    simp only [Loc.heldAt, e, Option.all_some, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [Loc.select, e] at hx
    have ex := stepsFrom_of_held h.2 hx
    obtain ⟨walk, ok⟩ := ov_stepsFrom ex (shaped ex)
    refine ⟨sel, e, ht.1, fun mem => ?_, walk, ok⟩
    rw [List.contains_iff_mem.mpr mem] at h
    exact absurd h.1.2 (by simp)

omit [DecidableEq T] in
theorem formed_sibs {sel : Sel} (h : sel.wellFormed = true) : SibsO (some sel) ∧ NodupO (some sel) := by
  cases sel with
  | one => exact ⟨trivial, trivial⟩
  | elems c es => exact ov_range_ok (r := c.root) (keys := []) h

/-- OWN-7 for two locations that meet their conditions: where the judgment
separates them, what they select is apart, the number of selected entries of a
map included (`Sel.Apart`). The state's answers are those of the store `entry`,
in which they were given. -/
theorem locationsApart {entry : Store} (facts : RowFacts tc pr val entry st act)
    {l r : Loc T} (hj : judgeLoc tc pr l r = .disjoint)
    (hl : l.heldAt tc val st act targets = true) (hr : r.heldAt tc val st act targets = true)
    (tl : l.targetHeld tc val st act targets = true) (tr : r.targetHeld tc val st act targets = true)
    {x y : Sel} (hx : l.select tc val st act targets = some x) (hy : r.select tc val st act targets = some y) :
    x.Apart y := by
  have before (h : separatedBefore tc pr l.known r.known = true) : x.Apart y :=
    facts.disjoint (cut_of_held hl tl hx _) (cut_of_held hr tr hy _)
      (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2)
  have before' (h : separatedBefore tc pr r.known l.known = true) : x.Apart y :=
    (facts.disjoint (cut_of_held hr tr hy _) (cut_of_held hl tl hx _)
      (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2)).swap
  cases l with
  | path p =>
    cases r with
    | path q =>
      have a := cut_of_held hl tl hx p.steps.length
      have b := cut_of_held hr tr hy q.steps.length
      rw [show (Loc.path p).known.take p.steps.length = p from take_whole p] at a
      rw [show (Loc.path q).known.take q.steps.length = q from take_whole q] at b
      exact facts.disjoint a b hj
    | cover b u s' _ => exact before' (separated_of (by simp) hj)
  | cover a t s _ =>
    cases r with
    | path q => exact before (separated_of (by simp) hj)
    | cover b u s' _ =>
      by_cases eq : t = u
      · subst u
        simp only [judgeLoc, beq_self_eq_true, ite_true] at hj
        obtain ⟨sel, fx⟩ := fromTarget hl tl hx
        obtain ⟨sel', fy⟩ := fromTarget hr tr hy
        obtain rfl := Option.some.inj (fx.target.symm.trans fy.target)
        obtain ⟨sibs, nodup⟩ := formed_sibs fx.formed
        rw [← noApart_steps] at hj
        have apart := ov_besideFrom facts.cells facts.below.answers facts.ranges hj sibs (fun _ => nodup) fx.ok fy.ok
        rw [fx.walk, fy.walk] at apart
        exact apart_of_walk apart
      · simp only [judgeLoc, beq_iff_eq, eq, ite_false] at hj
        exact before (separated_of (by simp) hj)

/-- A path that ends where the known prefix of a location does, or sooner,
against a location separated from that one before either ends. -/
theorem known_clears {entry : Store} (facts : RowFacts tc pr val entry st act) (rows : RowsClear tc pr val st act)
    {a p b : RPlace T} {n : Nat}
    (hj : judge tc pr (a.take n) (b.take n) = .disjoint ∨ judge tc pr (b.take n) (a.take n) = .disjoint)
    (root : p.root = a.root) (steps : p.steps <+: a.steps) {z y : Sel}
    (hz : concretize tc val st act p = some z) (cz : ∀ m, Cut tc val st act (p.take m) z)
    (cy : Cut tc val st act (b.take n) y) : y.clears z := by
  have eq : p = a.take p.steps.length := by
    cases p
    cases a
    simp only [RPlace.take, RPlace.mk.injEq]
    exact ⟨root, List.prefix_iff_eq_take.mp steps⟩
  rcases Nat.le_total p.steps.length n with le | le
  · have cut : (a.take n).take p.steps.length = p := (take_shorter a le).trans eq.symm
    refine facts.cut_clears rows (p := a.take n) (q := b.take n) (k := p.steps.length) ?_ ?_ cy hj
    · rw [cut]
      exact hz
    · rw [cut]
      have whole := cz p.steps.length
      rwa [take_whole] at whole
  · have cut : p.take n = a.take n := by
      rw [eq, take_shorter a le]
    have c := cz n
    rw [cut] at c
    exact clears_of_apart (facts.either c cy hj).swap

/-- A path that ends sooner than one of two locations the judgment separates
selects storage the other does not cover: neither its one place nor the base
of its range. The longer path need select nothing. -/
theorem cutClears {entry : Store} (facts : RowFacts tc pr val entry st act) (rows : RowsClear tc pr val st act)
    {l r c : Loc T}
    (hj : judgeLoc tc pr l r = .disjoint ∨ judgeLoc tc pr r l = .disjoint) (cut : c.CutOf l)
    (resolved : l.known.hasDeref = false) (tl : l.targetHeld tc val st act targets = true)
    (hc : c.heldAt tc val st act targets = true) (tc' : c.targetHeld tc val st act targets = true)
    (hr : r.heldAt tc val st act targets = true) (tr : r.targetHeld tc val st act targets = true)
    {z y : Sel} (hz : c.select tc val st act targets = some z) (hy : r.select tc val st act targets = some y) :
    y.clears z := by
  have cy := cut_of_held hr tr hy
  have cz := cut_of_held hc tc' hz
  have whole {p : RPlace T} (h : ∀ n, Cut tc val st act (p.take n) y) : Cut tc val st act p y := by
    have := h p.steps.length
    rwa [take_whole] at this
  -- Two locations separated before either ends.
  have known : (separatedBefore tc pr l.known r.known = true ∨ separatedBefore tc pr r.known l.known = true) →
      y.clears z := by
    intro sep
    have hj' : ∃ n, judge tc pr (l.known.take n) (r.known.take n) = .disjoint ∨
        judge tc pr (r.known.take n) (l.known.take n) = .disjoint := by
      rcases sep with h | h
      · obtain ⟨n, h⟩ := separated_judge h
        exact ⟨n, .inl h⟩
      · obtain ⟨n, h⟩ := separated_judge h
        exact ⟨n, .inr h⟩
    obtain ⟨n, hj'⟩ := hj'
    cases c with
    | path p =>
      cases l with
      | path _ => exact known_clears facts rows hj' cut.1 cut.2 hz cz (cy n)
      | cover _ _ _ _ => exact known_clears facts rows hj' cut.1 cut.2 hz cz (cy n)
    | cover a' t' s' _ =>
      cases l with
      | path _ => exact cut.elim
      | cover a t s _ =>
        obtain ⟨rfl, _, _⟩ := cut
        exact clears_of_apart (facts.either (cz n) (cy n) hj').swap
  cases l with
  | path p =>
    cases r with
    | path q =>
      cases c with
      | cover => exact cut.elim
      | path p' =>
        have eq : p.take p'.steps.length = p' := by
          cases p
          cases p'
          simp only [RPlace.take, RPlace.mk.injEq]
          exact ⟨cut.1.symm, (List.prefix_iff_eq_take.mp cut.2).symm⟩
        refine facts.cut_clears rows (p := p) (k := p'.steps.length) ?_ ?_ (whole cy) hj
        · rw [eq]
          exact hz
        · rw [eq]
          have := cz p'.steps.length
          rwa [show (Loc.path p').known.take p'.steps.length = p' from take_whole p'] at this
    | cover b u s' _ => exact known (.inr (hj.elim (separated_of (by simp)) (separated_of (by simp))))
  | cover a t s _ =>
    cases r with
    | path q => exact known (.inl (hj.elim (separated_of (by simp)) (separated_of (by simp))))
    | cover b u s' _ =>
      by_cases eq : t = u
      · subst u
        simp only [judgeLoc, beq_self_eq_true, ite_true] at hj
        obtain ⟨sel, fy⟩ := fromTarget hr tr hy
        obtain ⟨sibs, nodup⟩ := formed_sibs fy.formed
        by_cases ny : y.inFrozen = true
        · have sy := ov_sibs_fold (tc := tc) (val := val) facts.ranges s' sibs
          rw [fy.walk] at sy
          exact clears_frozen sy ny
        have ny := Bool.eq_false_iff.mpr ny
        obtain ⟨sy, m, hm, ly⟩ := ov_suffixDepth facts.ranges sibs fy.noDeref fy.walk ny
        cases c with
        | cover a' t' s₀ _ =>
          obtain ⟨rfl, rfl, pre⟩ := cut
          obtain ⟨sel', fz⟩ := fromTarget hc tc' hz
          obtain rfl := Option.some.inj (fy.target.symm.trans fz.target)
          have eq : s₀ = s.take s₀.length := List.prefix_iff_eq_take.mp pre
          have down : judgeSteps tc pr a' s₀ s' true = .disjoint ∨ judgeSteps tc pr b s' s₀ true = .disjoint ∨
              ∀ e, EndsAbove e s₀ s' := by
            rw [eq]
            rcases hj with h | h
            · exact (cut_depth s s' _ true _ h).imp id .inr
            · exact .inr (cut_depth' s s' _ true _ h)
          rcases down with h | h | h
          · rw [← noApart_steps] at h
            have apart := ov_besideFrom facts.cells facts.below.answers facts.ranges h sibs (fun _ => nodup) fz.ok fy.ok
            rw [fz.walk, fy.walk] at apart
            exact clears_of_apart (apart_of_walk apart).swap
          · rw [← noApart_steps] at h
            have apart := ov_besideFrom facts.cells facts.below.answers facts.ranges h sibs (fun _ => nodup) fy.ok fz.ok
            rw [fz.walk, fy.walk] at apart
            exact clears_of_apart (apart_of_walk apart)
          · exact clears_of_ends facts.ranges sibs fz.noDeref fy.noDeref fz.walk fy.walk (h _)
        | path p =>
          -- The path ends above the target, from which the other goes on.
          have deep : sel.storage.path.length < y.pathDepth := by
            rw [ly]
            cases sel with
            | elems c es =>
              change c.path.length < c.path.length + 2 + m
              omega
            | one q =>
              change q.path.length < q.path.length + m
              have pos : 0 < m := by
                cases s' with
                | nil =>
                  rcases hj with h | h
                  · cases s <;> simp [judgeSteps] at h
                  · cases s <;> simp [judgeSteps] at h
                | cons e es => exact depth_below hm rfl
              omega
          have under : Encloses (concretize tc val st act a) sel.places sel.base? := by
            simp only [Loc.targetHeld, fy.target, Option.any_some, Bool.and_eq_true] at tl
            exact (cover_iff.mp tl.2).outside
          obtain ⟨rest, split⟩ := cut.2
          have none_ := noDeref resolved
          have enc : Encloses (concretize tc val st act p) sel.places sel.base? := by
            refine enclose_prefix (tc := tc) (v := val) (st := st) rest _
              (fun e he => none_ e ?_) ?_
            · show e ∈ a.steps
              rw [← split]
              exact List.mem_append_right _ he
            · rw [ov_conc_fold] at under ⊢
              rw [← List.foldl_append, split, cut.1]
              exact under
          have hz' : concretize tc val st act p = some z := hz
          rw [hz'] at enc
          have sz : SibsO (some z) := by
            rw [ov_conc_fold] at hz'
            have start := (ov_root_sibs (act := act) facts.ranges p.root).1
            cases hu : rootSel st act p.root with
            | none => rw [hu, ov_none] at hz'; cases hz'
            | some u =>
              rw [hu] at hz' start
              have sz := ov_sibs_fold (tc := tc) (val := val) facts.ranges p.steps start
              rw [hz'] at sz
              exact sz
          have ns : sel.inFrozen = false := Bool.eq_false_iff.mpr fun inside =>
            Bool.false_ne_true (ny.symm.trans (ov_fold_frozen facts.ranges sibs fy.noDeref fy.walk (.inl inside)))
          exact clears_below sibs sy sz enc ns deep
      · have ne : ¬ u = t := fun e => eq e.symm
        simp only [judgeLoc, beq_iff_eq, eq, ne, ite_false] at hj
        exact known (hj.imp (separated_of (by simp)) (separated_of (by simp)))

variable {K C P : Type} [Code C P]

theorem mem_places {g : Sel → List Place} {o : Option Sel} {p : Place} (h : p ∈ (o.map g).getD []) :
    ∃ x, o = some x ∧ p ∈ g x := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

/-- `ResolvedOverlapSoundAt` of a machine whose cells are lawful, whose
state's answers are true and whose running frames hold well-formed
references. -/
theorem resolvedOverlapAt [PointReading P] {c : C} {env : Env} {r : Realization T P} {m : Machine P}
    (cells : ∀ fn i, LawfulCells (r.states fn i).tc) (answers : AnswersHoldAt c env r m)
    (held : ReferencesHeldAt c env m) : ResolvedOverlapSoundAt c env r m := by
  intro s st fr fn i a b run site hj ha hb x y hx hy
  unfold OverlapAt.disjoint at hj
  unfold Realization.standsAt at ha hb
  unfold Realization.selectedAt OverlapAt.selected at hx hy
  cases ea : (r.states fn i).resolve a with
  | none => simp [ea] at hj
  | some la =>
    cases eb : (r.states fn i).resolve b with
    | none => simp [ea, eb] at hj
    | some lb =>
      simp only [ea, eb, beq_iff_eq] at hj
      simp only [ea, Option.any_some, Bool.and_eq_true] at ha
      simp only [eb, Option.any_some, Bool.and_eq_true] at hb
      simp only [ea, Option.bind_some] at hx
      simp only [eb, Option.bind_some] at hy
      have truth (q : Query T) (h : (r.states fn i).pr q = true) := answers s st fr fn i q run site h
      exact locationsApart (Facts.sameStore (cells fn i) (held s st fr run) (fun q yes => Query.answer_of_holds (truth q yes))).rows hj ha.1 hb.1 ha.2 hb.2 hx hy

end ViewsProof
end Kernel
