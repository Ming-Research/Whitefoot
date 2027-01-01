module

public import Whitefoot.ArgumentPaths
public import Whitefoot.OwnProofs.RowOperands
public import Whitefoot.OwnProofs.StrandLocal
public import Whitefoot.ViewsProof.Overlap

/-!
# One walk read in two stores, and the store an activation recalls

A resolved place that meets its bounds and shapes selects what its steps
select one by one from its root (`steps_of_stands`, `stands_of_steps`). Two
lists of steps of one shape, or from a range alike (`SameFrom`), whose positions have
the same values select the same from one selection in two stores that agree at its roots (`steps_alike`).
`Store.recall` keeps what an activation's roots select (`rootSel_recall`).
-/

@[expose] public section


namespace Kernel
namespace CallProof

open Joins RowComparison RowOperands StrandLocal

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val v w : Valuation} {st s u : Store} {act : ActId}

/-! ## A walk step by step -/

omit [DecidableEq T] in
theorem from_cons {a : StepR T} {ss : List (StepR T)} {z x : Sel} (h : stepsFrom tc val st z (a :: ss) = some x) :
    ∃ y, formationStep tc val st z a = some y ∧ stepsFrom tc val st y ss = some x := by
  unfold stepsFrom at h
  simp only [List.foldl_cons, Option.bind_some] at h
  cases e : formationStep tc val st z a with
  | none =>
    rw [e, ov_formation_none] at h
    cases h
  | some y =>
    rw [e] at h
    exact ⟨y, rfl, h⟩

omit [DecidableEq T] in
theorem cons_from {a : StepR T} {ss : List (StepR T)} {z x y : Sel} (h : formationStep tc val st z a = some y)
    (rest : stepsFrom tc val st y ss = some x) : stepsFrom tc val st z (a :: ss) = some x := by
  unfold stepsFrom at rest ⊢
  simp only [List.foldl_cons, Option.bind_some, h]
  exact rest

omit [DecidableEq T] in
/-- The last step of a place within its bounds and shapes is a formation
step. -/
theorem last_formed {r : SRoot} {as ts : List (StepR T)} {a : StepR T} {z y : Sel}
    (bounds : boundsHold tc val st act ⟨r, as ++ a :: ts⟩ = true)
    (shapes : shapedAlong tc val st act ⟨r, as ++ a :: ts⟩ = true)
    (hz : concretize tc val st act ⟨r, as⟩ = some z) (hy : selStep tc val st z a = some y) :
    formationStep tc val st z a = some y := by
  have lt : as.length ∈ List.range (as ++ a :: ts).length := by
    rw [List.mem_range, List.length_append, List.length_cons]
    omega
  have hb := List.all_eq_true.mp bounds as.length lt
  have hs := List.all_eq_true.mp shapes as.length lt
  have at_ : (as ++ a :: ts)[as.length]? = some a := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have cut : (⟨r, as ++ a :: ts⟩ : RPlace T).take as.length = ⟨r, as⟩ := by
    simp [RPlace.take]
  dsimp only at hb hs
  rw [at_, cut] at hb hs
  dsimp only at hs
  rw [hz] at hs
  have len : lenOf tc val st act ⟨r, as⟩ = z.len? st := by
    cases z <;> simp [lenOf, hz, Sel.len?]
  have bound : z.stepBound tc val st a = true := by
    cases a <;> cases hl : z.len? st <;>
      simp [Query.holds, len, Sel.stepBound, hl, hz] at hb ⊢ <;> exact hb
  have shape : z.stepShaped tc val st a = true := hs
  unfold formationStep
  rw [bound, shape]
  exact hy

theorem steps_of_walk {r : SRoot} : ∀ (ts as : List (StepR T)) (z x : Sel),
    boundsHold tc val st act ⟨r, as ++ ts⟩ = true → shapedAlong tc val st act ⟨r, as ++ ts⟩ = true →
    concretize tc val st act ⟨r, as⟩ = some z → concretize tc val st act ⟨r, as ++ ts⟩ = some x →
    stepsFrom tc val st z ts = some x
  | [], as, z, x, _, _, hz, hx => by
    rw [List.append_nil, hz] at hx
    exact hx
  | a :: ts, as, z, x, bounds, shapes, hz, hx => by
    have split : as ++ a :: ts = (as ++ [a]) ++ ts := by simp
    have next : concretize tc val st act ⟨r, as ++ [a]⟩ = selStep tc val st z a := by
      rw [ov_conc_snoc, hz, ov_step_some]
    cases hy : selStep tc val st z a with
    | none =>
      rw [split, ov_conc_append, next, hy, ov_none] at hx
      cases hx
    | some y =>
      refine cons_from (last_formed bounds shapes hz hy)
        (steps_of_walk ts (as ++ [a]) y x ?_ ?_ (next.trans hy) ?_)
      · rw [← split]
        exact bounds
      · rw [← split]
        exact shapes
      · rw [← split]
        exact hx

theorem walk_of_steps {r : SRoot} : ∀ (ts as : List (StepR T)) (z x : Sel),
    boundsHold tc val st act ⟨r, as⟩ = true → shapedAlong tc val st act ⟨r, as⟩ = true →
    concretize tc val st act ⟨r, as⟩ = some z → stepsFrom tc val st z ts = some x →
    boundsHold tc val st act ⟨r, as ++ ts⟩ = true ∧ shapedAlong tc val st act ⟨r, as ++ ts⟩ = true ∧
      concretize tc val st act ⟨r, as ++ ts⟩ = some x
  | [], as, z, x, bounds, shapes, hz, hx => by
    cases hx
    rw [List.append_nil]
    exact ⟨bounds, shapes, hz⟩
  | a :: ts, as, z, x, bounds, shapes, hz, hx => by
    have split : as ++ a :: ts = (as ++ [a]) ++ ts := by simp
    obtain ⟨y, formed, rest⟩ := from_cons hx
    obtain ⟨b, sh⟩ := snoc_bound (p := ⟨r, as⟩) hz formed bounds shapes
    rw [split]
    refine walk_of_steps ts (as ++ [a]) y x b sh ?_ rest
    rw [ov_conc_snoc, hz]
    exact (formation_ok formed).1

theorem deref_of {p : RPlace T} : p.hasDeref = false ↔ .deref ∉ p.steps := by
  unfold RPlace.hasDeref
  rw [← Bool.not_eq_true, List.contains_iff_mem]

theorem stands_iff {p : RPlace T} {x : Sel} : p.Stands tc val st act x ↔
    .deref ∉ p.steps ∧ boundsHold tc val st act p = true ∧ shapedAlong tc val st act p = true ∧
      concretize tc val st act p = some x := by
  unfold RPlace.Stands RPlace.heldAt
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', deref_of]
  exact ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩⟩

omit [DecidableEq T] in
theorem from_append {as bs : List (StepR T)} {z x : Sel} (h : stepsFrom tc val st z (as ++ bs) = some x) :
    ∃ y, stepsFrom tc val st z as = some y ∧ stepsFrom tc val st y bs = some x := by
  induction as generalizing z with
  | nil => exact ⟨z, rfl, h⟩
  | cons a as ih =>
    obtain ⟨u, formed, rest⟩ := from_cons h
    obtain ⟨y, one, two⟩ := ih rest
    exact ⟨y, cons_from formed one, two⟩

omit [DecidableEq T] in
theorem root_walk (r : SRoot) : boundsHold tc val st act ⟨r, []⟩ = true ∧ shapedAlong tc val st act ⟨r, []⟩ = true :=
  ⟨rfl, rfl⟩

/-- A place that stands selects what its steps select from its root. -/
theorem steps_of_stands {r : SRoot} {ts : List (StepR T)} {x : Sel}
    (h : (⟨r, ts⟩ : RPlace T).Stands tc val st act x) :
    .deref ∉ ts ∧ ∃ z, rootSel st act r = some z ∧ stepsFrom tc val st z ts = some x := by
  obtain ⟨nd, bounds, shapes, hx⟩ := stands_iff.mp h
  refine ⟨nd, ?_⟩
  cases hz : rootSel st act r with
  | none =>
    have hx' : ts.foldl (ovStep tc val st) (rootSel st act r) = some x := hx
    rw [hz, ov_none] at hx'
    cases hx'
  | some z => exact ⟨z, rfl, steps_of_walk ts [] z x bounds shapes hz hx⟩

theorem stands_of_steps {r : SRoot} {ts : List (StepR T)} {z x : Sel} (nd : .deref ∉ ts)
    (hz : rootSel st act r = some z) (h : stepsFrom tc val st z ts = some x) :
    (⟨r, ts⟩ : RPlace T).Stands tc val st act x := by
  obtain ⟨b, sh⟩ := root_walk (tc := tc) (val := val) (st := st) (act := act) r
  exact stands_iff.mpr ⟨nd, walk_of_steps ts [] z x b sh hz h⟩

/-- A place that stands does at each step before its end, where it selects
storage around what it selects. -/
theorem take_stands {r : SRoot} {ts : List (StepR T)} {n : Nat} {x : Sel}
    (h : (⟨r, ts⟩ : RPlace T).Stands tc val st act x) :
    ∃ y, (⟨r, ts.take n⟩ : RPlace T).Stands tc val st act y ∧ Encloses (some y) x.places x.base? := by
  obtain ⟨nd, z, hz, steps⟩ := steps_of_stands h
  rw [← List.take_append_drop n ts] at steps
  obtain ⟨y, one, rest⟩ := from_append steps
  exact ⟨y, stands_of_steps (fun m => nd (List.mem_of_mem_take m)) hz one,
    (encloses_steps (fun m => nd (List.mem_of_mem_drop m)) rest (encloses_self y)).outside⟩

/-- Of a path cut before an unknown tail, the part that is known stands and
selects storage around what the whole selects. -/
theorem cut_stands {p : RPlace T} {x : Sel} (h : Cut tc val st act p x) :
    ∃ y, p.Stands tc val st act y ∧ Encloses (some y) x.places x.base? := by
  obtain ⟨nd, enc, _⟩ := h.facts
  obtain ⟨l, _, hl, hr, hp⟩ := h
  obtain ⟨_, hb⟩ := Bool.and_eq_true_iff.mp hl
  obtain ⟨bound, shape⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨y, hy⟩ := present enc
  rw [hy] at enc
  exact ⟨y, stands_iff.mpr ⟨fun m => nd _ m rfl, bounded_prefix hr hp (pr := fun q => q.holds tc val st act) bound,
    shaped_prefix hr hp shape, hy⟩, enc.outside⟩

/-! ## Steps appended to a location -/

omit [DecidableEq T] in
theorem fold_steps {ss : List (StepR T)} {z x : Sel} (h : stepsFrom tc val st z ss = some x) :
    ss.foldl (fun acc a => acc.bind fun sel => selStep tc val st sel a) (some z) = some x := by
  induction ss generalizing z with
  | nil => exact h
  | cons a ss ih =>
    obtain ⟨y, formed, rest⟩ := from_cons h
    rw [List.foldl_cons, Option.bind_some, formation_sel formed]
    exact ih rest

theorem held_steps {ts : List (StepR T)} {z x : Sel} (h : stepsFrom tc val st z ts = some x) :
    stepsHeld tc val st z ts = true := by
  induction ts generalizing z with
  | nil => rfl
  | cons a ts ih =>
    obtain ⟨y, formed, rest⟩ := from_cons h
    have sel := formation_sel formed
    unfold formationStep at formed
    split at formed
    · rename_i ok
      obtain ⟨b, sh⟩ := Bool.and_eq_true_iff.mp ok
      unfold stepsHeld
      rw [b, sh, sel]
      exact ih rest
    · cases formed

theorem held_append {ss ts : List (StepR T)} {z y x : Sel} (h : stepsHeld tc val st z ss = true)
    (hy : ss.foldl (fun acc a => acc.bind fun sel => selStep tc val st sel a) (some z) = some y)
    (hx : stepsFrom tc val st y ts = some x) :
    stepsHeld tc val st z (ss ++ ts) = true ∧
      (ss ++ ts).foldl (fun acc a => acc.bind fun sel => selStep tc val st sel a) (some z) = some x := by
  induction ss generalizing z with
  | nil =>
    obtain rfl := Option.some.inj hy
    exact ⟨held_steps hx, fold_steps hx⟩
  | cons a ss ih =>
    unfold stepsHeld at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨b, sh⟩, rest⟩ := h
    rw [List.foldl_cons, Option.bind_some] at hy
    cases e : selStep tc val st z a with
    | none =>
      rw [e, ViewsProof.fold_none] at hy
      cases hy
    | some z' =>
      rw [e] at rest hy
      obtain ⟨held, walk⟩ := ih rest hy
      constructor
      · rw [List.cons_append]
        unfold stepsHeld
        rw [b, sh, e]
        exact held
      · rw [List.cons_append, List.foldl_cons, Option.bind_some, e]
        exact walk

/-- Steps formed from what a location selects are formed below the location. -/
theorem location_extend {l : Loc T} {ts : List (StepR T)} {targets : Nat × String → Option Sel} {z x : Sel}
    (held : l.heldAt tc val st act targets = true) (hz : l.select tc val st act targets = some z)
    (nd : .deref ∉ ts) (hx : stepsFrom tc val st z ts = some x) :
    (l.extend ts).heldAt tc val st act targets = true ∧ (l.extend ts).select tc val st act targets = some x := by
  cases l with
  | path p =>
    obtain ⟨nd', b, sh, hp⟩ := stands_iff.mp (⟨held, hz⟩ : p.Stands tc val st act z)
    obtain ⟨b', sh', hx'⟩ := walk_of_steps ts p.steps z x b sh hp hx
    have all : (p.extend ts).Stands tc val st act x := by
      refine stands_iff.mpr ⟨fun mem => ?_, b', sh', hx'⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact nd' mem
      · exact nd mem
    exact all
  | cover a t suffix measured =>
    simp only [Loc.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
    obtain ⟨⟨known, nd'⟩, steps⟩ := held
    have nd'' : .deref ∉ suffix := fun mem => by
      rw [List.contains_iff_mem.mpr mem] at nd'
      cases nd'
    simp only [Loc.select] at hz
    cases e : targets t with
    | none =>
      rw [e, ViewsProof.fold_none] at hz
      cases hz
    | some sel =>
      rw [e] at steps hz
      obtain ⟨held, walk⟩ := held_append (z := sel) steps hz hx
      constructor
      · simp only [Loc.extend, Loc.heldAt, Bool.and_eq_true, Bool.not_eq_true', e, Option.all_some]
        refine ⟨⟨known, ?_⟩, held⟩
        rw [← Bool.not_eq_true, List.contains_iff_mem]
        intro mem
        rcases List.mem_append.mp mem with mem | mem
        · exact nd'' mem
        · exact nd mem
      · simp only [Loc.extend, Loc.select, e]
        exact walk

/-! ## Two walks alike -/

section
omit [DecidableEq T]

/-! A step reads of the valuation the values of its positions alone. -/

theorem index_value {z : Sel} {t : T} {i : Sym} :
    formationStep tc v st z (.index t i) = formationStep tc (fun _ => v i) st z (.index t 0) := by
  cases z <;> rfl

theorem key_value {z : Sel} {i : Sym} :
    formationStep tc v st z (.key i) = formationStep tc (fun _ => v i) st z (.key 0) := by
  cases z <;> rfl

theorem keys_value {z : Sel} {i : Sym} :
    formationStep tc v st z (.keys i) = formationStep tc (fun _ => v i) st z (.keys 0) := by
  cases z <;> rfl

theorem segment_value {z : Sel} {t : T} {i : Sym} :
    formationStep tc v st z (.segment t i) = formationStep tc (fun _ => v i) st z (.segment t 0) := by
  cases z <;> rfl

theorem page_value {z : Sel} {t : T} {i : Sym} :
    formationStep tc v st z (.page t i) = formationStep tc (fun _ => v i) st z (.page t 0) := by
  cases z <;> rfl

/-- The values of a range's two ends, at the symbols 0 and 1. -/
def rangeEnds (lo hi : Nat) : Valuation
  | .at 0 => lo
  | _ => hi

theorem range_value {z : Sel} {t : T} {lo hi : Sym} :
    formationStep tc v st z (.range t lo hi) =
      formationStep tc (rangeEnds (v lo) (v hi)) st z (.range t (.at 0) (.at 1)) := by
  cases z <;> rfl

/-- Steps of one shape whose positions have the same values form alike. -/
theorem formation_alike {a b : StepR T} {z : Sel} (shape : a.shape = b.shape) (vals : a.syms.map v = b.syms.map w) :
    formationStep tc v st z a = formationStep tc w st z b := by
  cases a with
  | index t i =>
    cases b <;> simp only [StepR.shape, StepR.index.injEq, and_true, reduceCtorEq] at shape
    subst shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    rw [index_value (v := v), index_value (v := w), vals]
  | key i =>
    cases b <;> simp only [StepR.shape, reduceCtorEq] at shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    rw [key_value (v := v), key_value (v := w), vals]
  | keys i =>
    cases b <;> simp only [StepR.shape, reduceCtorEq] at shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    rw [keys_value (v := v), keys_value (v := w), vals]
  | segment t i =>
    cases b <;> simp only [StepR.shape, StepR.segment.injEq, and_true, reduceCtorEq] at shape
    subst shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    rw [segment_value (v := v), segment_value (v := w), vals]
  | page t i =>
    cases b <;> simp only [StepR.shape, StepR.page.injEq, and_true, reduceCtorEq] at shape
    subst shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    rw [page_value (v := v), page_value (v := w), vals]
  | range t lo hi =>
    cases b <;> simp only [StepR.shape, StepR.range.injEq, and_true, reduceCtorEq] at shape
    subst shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    rw [range_value (v := v), range_value (v := w), vals.1, vals.2]
  | _ =>
    -- A step with no position is its own shape.
    cases b <;> simp only [StepR.shape, reduceCtorEq] at shape
    all_goals first
      | (cases shape
         cases z <;> rfl)
      | (cases z <;> rfl)

end

/-- A walk can leave a root at a content step. Only the values of
handles stored under admitted roots need to be included [SHARE-1]. -/
def ClosedUnderHandles (s : Store) (ok : Root → Prop) : Prop :=
  ∀ (q : Place) (o : ObjId), ok q.root → s.get? q = some (.owned (.handle o)) → ok (.frozen o)

/-- Two stores with the same frozen values. -/
theorem closed_of_frozen {s u : Store} (same : ∀ o, s.root? (.frozen o) = u.root? (.frozen o)) :
    ClosedUnderHandles s fun R => s.root? R = u.root? R := fun _ o _ _ => same o

omit [DecidableEq T] in
/-- A resolved step stays under roots closed under frozen handles. -/
theorem step_roots_of {ok : Root → Prop} {a : StepR T} {z y : Sel} (hz : z.RootsIn ok) (nd : a ≠ .deref)
    (h : selStep tc val st z a = some y) (closed : a = .content → ClosedUnderHandles st ok) : y.RootsIn ok := by
  cases z with
  | one q =>
    have hq : ok q.root := hz.1 q List.mem_cons_self
    by_cases hc : a = .content
    · subst a
      simp only [selStep] at h
      split at h
      · rename_i o found
        cases h
        refine ⟨fun p hp => ?_, fun _ hb => by cases hb⟩
        cases List.mem_singleton.mp hp
        exact closed rfl q o hq found
      · cases h
    have below : under q.root y := selStep_under (z := .one q) rfl nd hc h
    refine ⟨fun p hp => ?_, fun b hb => ?_⟩
    · rw [under_places below hp]
      exact hq
    · cases y with
      | one => cases hb
      | elems b' es =>
        cases hb
        rw [below.1]
        exact hq
  | elems b es =>
    have base : ok b.root := hz.2 b rfl
    cases a with
    | deref => exact absurd rfl nd
    | index t i =>
      simp only [selStep] at h
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨fun p hp => ?_, fun _ hb => by cases hb⟩
      cases List.mem_singleton.mp hp
      exact hz.1 e (List.mem_of_getElem? he)
    | range t lo hi =>
      simp only [selStep] at h
      split at h
      · cases h
      · cases h
        refine ⟨fun p hp => hz.1 p (List.mem_of_mem_drop (List.mem_of_mem_take hp)), fun b' hb => ?_⟩
        cases hb
        exact base
    | measure m =>
      simp only [selStep] at h
      split at h
      · cases h
        refine ⟨fun p hp => ?_, fun _ hb => by cases hb⟩
        cases List.mem_singleton.mp hp
        exact base
      · cases h
    | _ => simp [selStep] at h

omit [DecidableEq T] in
theorem step_roots {ok : Root → Prop} {a : StepR T} {z y : Sel} (hz : z.RootsIn ok) (nd : a ≠ .deref)
    (h : selStep tc val st z a = some y) (closed : ClosedUnderHandles st ok) : y.RootsIn ok :=
  step_roots_of hz nd h fun _ => closed

omit [DecidableEq T] in
theorem steps_roots {ok : Root → Prop} {ts : List (StepR T)} {z x : Sel} (hz : z.RootsIn ok) (nd : .deref ∉ ts)
    (h : stepsFrom tc val st z ts = some x) (closed : ClosedUnderHandles st ok) : x.RootsIn ok := by
  induction ts generalizing z with
  | nil =>
    cases h
    exact hz
  | cons a ts ih =>
    obtain ⟨y, formed, rest⟩ := from_cons h
    exact ih (step_roots hz (fun e => nd (e ▸ List.mem_cons_self)) (formation_sel formed) closed)
      (fun mem => nd (List.mem_cons_of_mem _ mem)) rest

omit [DecidableEq T] in
theorem entries_elems {q : Place} {code : Nat} {x : Sel} (h : entriesAt q code = some x) :
    ∃ b es, x = .elems b es := by
  unfold entriesAt at h
  split at h
  · cases h
  · rename_i keys _
    by_cases nd : (keys.map q.entry).Nodup
    · have e : some (Sel.elems q.keyedBase (keys.map q.entry)) = some x := (ite_eq_left nd).symm.trans h
      exact ⟨_, _, (Option.some.inj e).symm⟩
    · have e : none = some x := (ite_eq_right nd).symm.trans h
      cases e

omit [DecidableEq T] in
/-- What a step to a range or a set selects. -/
theorem many_elems {a : StepR T} {z x : Sel} (many : a.many = true) (h : selStep tc val st z a = some x) :
    ∃ b es, x = .elems b es := by
  cases z with
  | elems b es =>
    cases a with
    | range t lo hi =>
      simp only [selStep] at h
      split at h
      · cases h
      · exact ⟨_, _, (Option.some.inj h).symm⟩
    | keys => simp [selStep] at h
    | segment => simp [selStep] at h
    | segAll => simp [selStep] at h
    | page => simp [selStep] at h
    | part => simp [selStep] at h
    | _ => cases many
  | one q =>
    cases a with
    | keys i =>
      simp only [selStep] at h
      split at h
      · exact entries_elems h
      · cases h
    | segment t i =>
      simp only [selStep] at h
      split at h
      · obtain ⟨⟨a, b⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨_, _, rfl⟩
      · cases h
    | range t lo hi =>
      simp only [selStep] at h
      obtain ⟨⟨n, h', c⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, _, rfl⟩
    | segAll t =>
      simp only [selStep] at h
      obtain ⟨⟨n, h', c⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, _, rfl⟩
    | page t k =>
      simp only [selStep] at h
      obtain ⟨⟨n, h', c⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, _, rfl⟩
    | part t w =>
      simp only [selStep] at h
      obtain ⟨⟨n, h', c⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, _, rfl⟩
    | _ => cases many

omit [DecidableEq T] in
/-- A fold of steps that ends in a step to a range or a set selects one. -/
theorem fold_many {ts : List (StepR T)} {o : Option Sel} {x : Sel} (many : ts.getLast?.any StepR.many = true)
    (h : ts.foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) o = some x) : ∃ b es, x = .elems b es := by
  rcases List.eq_nil_or_concat ts with rfl | ⟨as, a, rfl⟩
  · cases many
  · rw [List.concat_eq_append] at many h
    rw [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.any_some] at many
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp h
    exact many_elems many last

/-- A location that ends in a step to a range or a set selects one. -/
theorem location_many {l : Loc T} {targets : Nat × String → Option Sel} {x : Sel} (many : l.endsMany = true)
    (h : l.select tc val st act targets = some x) : ∃ b es, x = .elems b es := by
  cases l with
  | path p => exact fold_many many h
  | cover a t suffix measured => exact fold_many many h

omit [DecidableEq T] in
/-- From a range's elements a subscript or a part reads no base type. -/
theorem slice_alike {a b : StepR T} {q : RunBase} {es : List Place} (both : a.bothSlice b = true)
    (vals : a.syms.map v = b.syms.map w) :
    formationStep tc v st (.elems q es) a = formationStep tc w st (.elems q es) b := by
  cases a with
  | index t i =>
    cases b with
    | index t' j =>
      exact (show formationStep tc v st (.elems q es) (.index t i) = formationStep tc v st (.elems q es) (.index t' i)
        from rfl).trans (formation_alike rfl vals)
    | _ => cases both
  | range t lo hi =>
    cases b with
    | range t' lo' hi' =>
      exact (show formationStep tc v st (.elems q es) (.range t lo hi) =
        formationStep tc v st (.elems q es) (.range t' lo hi) from rfl).trans (formation_alike rfl vals)
    | _ => cases both
  | _ => cases b <;> cases both

omit [DecidableEq T] in
/-- Steps read alike (`SameFrom`) whose positions have the same values select
the same from one selection in two stores that agree at its roots and through handles. -/
theorem steps_alike {many : Bool} {ts us : List (StepR T)} {z x : Sel} (shapes : SameFrom many ts us)
    (vals : SamePositions v w ts us) (elems : many = true → ∃ b es, z = .elems b es)
    (nd : .deref ∉ ts) (hz : z.RootsIn fun R => s.root? R = u.root? R) (h : stepsFrom tc v s z ts = some x)
    (closed : ClosedUnderHandles s fun R => s.root? R = u.root? R) :
    stepsFrom tc w u z us = some x := by
  unfold SamePositions at vals
  induction ts generalizing us z many with
  | nil =>
    cases us with
    | nil => exact h
    | cons => cases shapes
  | cons a ts ih =>
    cases us with
    | nil => cases shapes
    | cons b us =>
      obtain ⟨here, after⟩ := shapes
      simp only [List.map_cons, List.cons.injEq] at vals
      obtain ⟨y, formed, rest⟩ := from_cons h
      have ne : a ≠ .deref := fun e => nd (e ▸ List.mem_cons_self)
      have same : formationStep tc v u z a = some y := by
        rw [← formationStep_congr a fun q hq => ?_]
        · exact formed
        · subst hq
          exact hz.1 q List.mem_cons_self
      have alike : formationStep tc v u z a = formationStep tc w u z b := by
        rcases here with shape | ⟨many, both⟩
        · exact formation_alike shape vals.1
        · obtain ⟨q, es, rfl⟩ := elems many
          exact slice_alike both vals.1
      refine cons_from (alike.symm.trans same)
        (ih after vals.2 (fun many => many_elems many (formation_sel formed))
          (fun mem => nd (List.mem_cons_of_mem _ mem)) ?_ rest)
      exact step_roots hz ne (formation_sel formed) closed

omit [DecidableEq T] in
/-- Steps of the same shapes are read alike from whatever they start. -/
theorem from_shapes {ts us : List (StepR T)} (h : SameShapes ts us) (many : Bool) : SameFrom many ts us := by
  unfold SameShapes at h
  induction ts generalizing us many with
  | nil =>
    cases us with
    | nil => exact trivial
    | cons => simp at h
  | cons a ts ih =>
    cases us with
    | nil => simp at h
    | cons b us =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact ⟨.inl h.1, ih h.2 _⟩

omit [DecidableEq T] in
theorem shapes_take {ts us : List (StepR T)} (h : SameShapes ts us) (k : Nat) : SameShapes (ts.take k) (us.take k) := by
  unfold SameShapes at h ⊢
  rw [List.map_take, List.map_take, h]

omit [DecidableEq T] in
theorem from_take {many : Bool} {ts us : List (StepR T)} (h : SameFrom many ts us) (k : Nat) :
    SameFrom many (ts.take k) (us.take k) := by
  induction k generalizing many ts us with
  | zero => exact trivial
  | succ k ih =>
    cases ts with
    | nil =>
      cases us with
      | nil => exact trivial
      | cons => cases h
    | cons a ts =>
      cases us with
      | nil => cases h
      | cons b us =>
        obtain ⟨here, after⟩ := h
        exact ⟨here, ih after⟩

omit [DecidableEq T] in
theorem from_length {many : Bool} {ts us : List (StepR T)} (h : SameFrom many ts us) : ts.length = us.length := by
  induction ts generalizing many us with
  | nil =>
    cases us with
    | nil => rfl
    | cons => cases h
  | cons a ts ih =>
    cases us with
    | nil => cases h
    | cons b us =>
      obtain ⟨_, after⟩ := h
      exact congrArg Nat.succ (ih after)

omit [DecidableEq T] in
theorem positions_take {ts us : List (StepR T)} (h : SamePositions v w ts us) (k : Nat) :
    SamePositions v w (ts.take k) (us.take k) := by
  unfold SamePositions at h ⊢
  rw [List.map_take, List.map_take, h]

omit [DecidableEq T] in
theorem from_deref {many : Bool} {ts us : List (StepR T)} (h : SameFrom many ts us) (nd : .deref ∉ ts) :
    .deref ∉ us := by
  induction ts generalizing many us with
  | nil =>
    cases us with
    | nil => exact nd
    | cons => cases h
  | cons a ts ih =>
    cases us with
    | nil => cases h
    | cons b us =>
      intro mem
      obtain ⟨here, after⟩ := h
      rcases List.mem_cons.mp mem with rfl | mem
      · rcases here with shape | ⟨_, both⟩
        · cases a <;> simp only [StepR.shape, reduceCtorEq] at shape
          exact nd List.mem_cons_self
        · cases a <;> cases both
      · exact ih after (fun m => nd (List.mem_cons_of_mem _ m)) mem

/-! ## From a captured prefix -/

omit [DecidableEq T] in
/-- Steps formed from a capture select, from a selection it begins, what they
did or a selection that begins with it. -/
theorem steps_prefix {ts : List (StepR T)} {z z' x : Sel} (pre : z.IsPrefix z') (nd : .deref ∉ ts)
    (h : stepsFrom tc val st z ts = some x) : ∃ x', stepsFrom tc val st z' ts = some x' ∧ x.IsPrefix x' := by
  cases ts with
  | nil =>
    cases h
    exact ⟨z', rfl, pre⟩
  | cons a ts =>
    obtain ⟨y, formed, rest⟩ := from_cons h
    exact ⟨x, cons_from (formationStep_prefix pre (fun e => nd (e ▸ List.mem_cons_self)) formed) rest,
      Sel.IsPrefix.refl x⟩

theorem prefix_base {x x' : Sel} (h : x.IsPrefix x') : x.base? = x'.base? ∧ x.storage = x'.storage := by
  cases x <;> cases x' <;> simp only [Sel.IsPrefix] at h
  · subst h
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, _⟩ := h
    exact ⟨rfl, rfl⟩

theorem prefix_reach {x x' : Sel} (h : x.IsPrefix x') {a : Place} (ha : a ∈ x.reach) : a ∈ x'.reach := by
  cases x with
  | one p =>
    cases x' with
    | one q =>
      obtain rfl : p = q := h
      exact ha
    | elems => exact h.elim
  | elems b es =>
    cases x' with
    | one => exact h.elim
    | elems c fs =>
      have sub := h.places_subset
      obtain ⟨rfl, _, _⟩ := h
      rcases ov_reach_elems.mp (show a ∈ ovReach (some (.elems b es)) from ha) with ha | ha
      · exact ov_reach_elems.mpr (.inl (sub ha))
      · exact ov_reach_elems.mpr (.inr ha)

theorem prefix_cell {x x' : Sel} (h : x.IsPrefix x') {a : Place} (ha : ovCell (some x) a) : ovCell (some x') a := by
  cases x with
  | one p =>
    cases x' with
    | one q =>
      obtain rfl : p = q := h
      exact ha
    | elems => exact h.elim
  | elems b es =>
    cases x' with
    | one => exact h.elim
    | elems c fs =>
      have sub := h.places_subset
      obtain ⟨rfl, _, _⟩ := h
      rcases ov_cell_elems.mp ha with ha | ha
      · exact ov_cell_elems.mpr (.inl (sub ha))
      · exact ov_cell_elems.mpr (.inr ha)

theorem prefix_apart {x x' y y' : Sel} (hx : x.IsPrefix x') (hy : y.IsPrefix y') (h : x'.Apart y') :
    x.Apart y := by
  refine ⟨fun a ha b hb => h.1 a (prefix_reach hx ha) b (prefix_reach hy hb), fun a ha b hb => ?_,
    fun a ha b hb => ?_⟩
  · rw [(prefix_base hy).1] at hb
    exact h.2.1 a (prefix_reach hx ha) b hb
  · rw [(prefix_base hx).1] at hb
    exact h.2.2 a (prefix_reach hy ha) b hb

theorem prefix_clears {y y' z z' : Sel} (hy : y.IsPrefix y') (hz : z.IsPrefix z') (h : y'.clears z') :
    y.clears z := by
  refine clears_iff.mpr fun a ha => ?_
  rw [(prefix_base hz).2]
  exact clears_iff.mp h a (prefix_cell hy ha)

/-! ## The store an activation recalls -/

theorem find_filter (l : List (Root × Held)) (q : Root → Bool) (r : Root) :
    (l.filter fun e => q e.1).find? (·.1 == r) = if q r then l.find? (·.1 == r) else none := by
  induction l with
  | nil => cases q r <;> rfl
  | cons e l ih =>
    by_cases h : e.1 = r
    · subst h
      cases hq : q e.1 with
      | true => simp [hq]
      | false =>
        rw [hq] at ih
        simpa [List.filter_cons, hq] using ih
    · have ne : (e.1 == r) = false := by simp [h]
      cases hq : q e.1 with
      | true =>
        rw [List.filter_cons, hq]
        simp only [↓reduceIte, List.find?_cons, ne]
        exact ih
      | false =>
        rw [List.filter_cons, hq]
        simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons, ne]
        exact ih

variable {before now : Store}

/-- What a root of the recalled store holds. -/
theorem recall_root (before now : Store) (act : ActId) (r : Root) :
    (before.recall now act).root? r = if before.recalls now act r then before.root? r else now.root? r := by
  unfold Store.recall
  simp only [Store.root?]
  rw [List.find?_append, find_filter now.roots (fun r => !before.recalls now act r),
    find_filter before.roots (fun r => before.recalls now act r)]
  cases before.recalls now act r <;> simp

theorem recall_other {r : Root} (h : before.recalls now act r = false) :
    (before.recall now act).root? r = now.root? r := by
  rw [recall_root, h]
  rfl

/-- What two activations recall of a store has the same frozen values. -/
theorem recall_closed {before' : Store} {act' : ActId} :
    ClosedUnderHandles (before.recall now act) fun R => (before.recall now act).root? R = (before'.recall now act').root? R :=
  closed_of_frozen fun _ => (recall_other rfl).trans (recall_other rfl).symm

theorem recall_self (r : Root) : (now.recall now act).root? r = now.root? r := by
  rw [recall_root]
  split <;> rfl

theorem not_reference {st : Store} {r : Root} (h : st.holdsReference r = false) :
    ∀ h', st.root? r = some h' → h'.targets = none := by
  intro h' e
  unfold Store.holdsReference at h
  rw [e] at h
  simpa using h

/-- An activation's roots select in the store that recalls it what they
selected before. -/
theorem rootSel_recall (before now : Store) (act : ActId) (r : SRoot) :
    rootSel (before.recall now act) act r = rootSel before act r := by
  have either (x : String) : (before.recall now act).root? (.binding act x) = before.root? (.binding act x) ∨
      ((∀ h, (before.recall now act).root? (.binding act x) = some h → h.targets = none) ∧
        ∀ h, before.root? (.binding act x) = some h → h.targets = none) := by
    cases e : before.recalls now act (.binding act x) with
    | true =>
      left
      rw [recall_root, e]
      rfl
    | false =>
      right
      have none_ : before.holdsReference (.binding act x) = false ∧ now.holdsReference (.binding act x) = false := by
        simpa [Store.recalls] using e
      rw [recall_other e]
      exact ⟨not_reference none_.2, not_reference none_.1⟩
  cases r with
  | binding x => rfl
  | constant c => rfl
  | refParam x =>
    rcases either (entryName x) with same | ⟨a, b⟩
    · simp only [rootSel, same]
    · rw [rootSel_refParam_noRef a, rootSel_refParam_noRef b]
  | state x =>
    rcases either x with same | ⟨a, b⟩
    · simp only [rootSel, same]
    · rw [rootSel_state_noRef a, rootSel_state_noRef b]

end CallProof
end Kernel
