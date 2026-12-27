import Whitefoot.CallProof.CallReach
import Whitefoot.CallProof.Climb
import Whitefoot.CallProof.RowComposes
import Whitefoot.CalleeWrites

/-!
# A callee's write lies under its caller's row [EFF-2, EFF-5]

`CoverWrites` says that a place lies under what a written entry of an
activation's row selects, read as a call reaches it (`stepsDuringCall`). The
entry's steps are followed whether or not they meet their bounds, since a callee
may shorten a window its row still names below. The call that began the
activation shows a write there (`Linked.writes`), which the caller's row states
(`cover_over`), and so on up to an activation all of them were begun from
(`Setting.climbs`), in the one store all are read in.
-/

namespace Kernel
namespace CallProof

open Joins RowComparison RowTail
open StrandLocal (covers_root)

variable {T K C P : Type}

/-! ## Steps read as a call reaches them -/

section
variable {tc : TypeCells T} {v w : Valuation} {s u : Store}

theorem during_shape (a : StepR T) : a.duringCall.shape = a.shape.duringCall := by cases a <;> rfl

theorem during_syms (a : StepR T) : a.duringCall.syms = a.syms := by cases a <;> rfl

theorem during_from {many : Bool} {ts us : List (StepR T)} (h : SameFrom many ts us) :
    SameFrom many (stepsDuringCall ts) (stepsDuringCall us) := by
  induction ts generalizing many us with
  | nil =>
    cases us with
    | nil => exact trivial
    | cons => cases h
  | cons a ts ih =>
    cases us with
    | nil => cases h
    | cons b us =>
      obtain ⟨here, after⟩ := h
      cases ts with
      | nil =>
        cases us with
        | nil =>
          show (a.duringCall.shape = b.duringCall.shape ∨ many = true ∧ a.duringCall.bothSlice b.duringCall = true) ∧
            True
          refine ⟨?_, trivial⟩
          rcases here with shape | ⟨many, both⟩
          · exact .inl (by rw [during_shape, during_shape, shape])
          · refine .inr ⟨many, ?_⟩
            cases a <;> cases b <;> first
              | exact both
              | cases both
        | cons => cases after
      | cons c ts =>
        cases us with
        | nil => cases after
        | cons d us =>
          show (a.shape = b.shape ∨ many = true ∧ a.bothSlice b = true) ∧
            SameFrom a.many (stepsDuringCall (c :: ts)) (stepsDuringCall (d :: us))
          exact ⟨here, ih after⟩

theorem during_map {β : Type} (f : StepR T → β) (h : ∀ a, f a.duringCall = f a) :
    ∀ ts : List (StepR T), (stepsDuringCall ts).map f = ts.map f
  | [] => rfl
  | [a] => by
    show [f a.duringCall] = [f a]
    rw [h]
  | a :: b :: ts => by
    show f a :: (stepsDuringCall (b :: ts)).map f = f a :: (b :: ts).map f
    rw [during_map f h (b :: ts)]

theorem during_positions {ts us : List (StepR T)} (h : SamePositions v w ts us) :
    SamePositions v w (stepsDuringCall ts) (stepsDuringCall us) := by
  unfold SamePositions at h ⊢
  rw [during_map (fun a : StepR T => a.syms.map v) (fun a => congrArg (List.map v) (during_syms a)),
    during_map (fun a : StepR T => a.syms.map w) (fun a => congrArg (List.map w) (during_syms a)), h]

theorem during_deref : ∀ {ts : List (StepR T)}, .deref ∉ ts → .deref ∉ stepsDuringCall ts
  | [], nd => nd
  | [a], nd => fun m => by
    have e : StepR.deref = a.duringCall := List.mem_singleton.mp m
    cases a with
    | deref => exact nd List.mem_cons_self
    | _ => cases e
  | a :: b :: ts, nd => fun m => by
    rcases List.mem_cons.mp m with e | m
    · exact nd (e ▸ List.mem_cons_self)
    · exact during_deref (ts := b :: ts) (fun h => nd (List.mem_cons_of_mem _ h)) m

/-- Of steps that go on, only the later ones are read as a call reaches them. -/
theorem during_split (as : List (StepR T)) (a : StepR T) (bs : List (StepR T)) :
    stepsDuringCall (as ++ a :: bs) = as ++ stepsDuringCall (a :: bs) := by
  induction as with
  | nil => rfl
  | cons c as ih =>
    rw [List.cons_append, during_cons (a := c) (ts := as ++ a :: bs) (by cases as <;> simp), ih, List.cons_append]

theorem during_prefix {ts us : List (StepR T)} (h : ts <+: us) :
    stepsDuringCall ts = stepsDuringCall us ∨ ts <+: stepsDuringCall us := by
  obtain ⟨rest, rfl⟩ := h
  cases rest with
  | nil => exact .inl (by rw [List.append_nil])
  | cons a rest => exact .inr ⟨stepsDuringCall (a :: rest), (during_split ts a rest).symm⟩

theorem during_twice : ∀ ts : List (StepR T), stepsDuringCall (stepsDuringCall ts) = stepsDuringCall ts
  | [] => rfl
  | [a] => by
    show [a.duringCall.duringCall] = [a.duringCall]
    cases a with
    | part t w => cases w <;> rfl
    | _ => rfl
  | a :: b :: ts => by
    show stepsDuringCall (a :: stepsDuringCall (b :: ts)) = a :: stepsDuringCall (b :: ts)
    rw [during_cons (a := a) (ts := stepsDuringCall (b :: ts)) (by cases ts <;> simp [stepsDuringCall]),
      during_twice (b :: ts)]

theorem plain_during {ts : List (StepR T)} (plain : PlainSteps ts) : stepsDuringCall ts = ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    cases ts with
    | nil =>
      show [a.duringCall] = [a]
      rw [during_plain fun t w e => ?_]
      have named := plain a List.mem_cons_self
      rw [e] at named
      cases named
    | cons b ts =>
      rw [during_cons (a := a) (ts := b :: ts) (by simp), ih fun d hd => plain d (List.mem_cons_of_mem _ hd)]

theorem plain_measure {ts : List (StepR T)} (plain : PlainSteps ts) : ts.any StepR.isMeasure = false := by
  refine Bool.eq_false_iff.mpr fun crosses => ?_
  obtain ⟨a, ha, measure⟩ := List.any_eq_true.mp crosses
  have named := plain a ha
  cases a with
  | measure m => cases named
  | _ => cases measure

/-! ## The lengths steps take -/

theorem takes_cons {o : Option Sel} {a : StepR T} {ts : List (StepR T)} :
    takesLength tc v s o (a :: ts) = false ↔
      takesLength tc v s o [a] = false ∧ takesLength tc v s (ovStep tc v s o a) ts = false :=
  ⟨fun h => takesLength_append (l₁ := [a]) (l₂ := ts) h, fun h => takesLength_join (l₁ := [a]) (l₂ := ts) h.1 h.2⟩

theorem measure_alike {many : Bool} {a b : StepR T} (h : a.shape = b.shape ∨ many = true ∧ a.bothSlice b = true) :
    b.isMeasure = a.isMeasure := by
  have kind : ∀ c : StepR T, c.shape.isMeasure = c.isMeasure := fun c => by cases c <;> rfl
  rcases h with shape | ⟨_, both⟩
  · rw [← kind b, ← shape, kind a]
  · cases a <;> cases b <;> first
      | rfl
      | cases both

theorem takes_alike {a b : StepR T} {z z' : Sel} (pre : z.IsPrefix z') (kind : b.isMeasure = a.isMeasure)
    (h : takesLength tc v s (some z) [a] = false) : takesLength tc w u (some z') [b] = false := by
  cases b with
  | measure m =>
    cases a with
    | measure m' =>
      cases z with
      | one p =>
        cases z' with
        | one q => rfl
        | elems => cases pre
      | elems => exact absurd (show true = false from h) (by decide)
    | _ => cases kind
  | _ => cases z' <;> rfl

theorem takes_during : ∀ {ts : List (StepR T)} {o : Option Sel}, takesLength tc v s o ts = false →
    takesLength tc v s o (stepsDuringCall ts) = false
  | [], _, h => h
  | [a], o, h => by
    cases a with
    | part t p =>
      show takesLength tc v s o [.part t p.duringCall] = false
      cases o with
      | none => rfl
      | some z => cases z <;> rfl
    | _ => exact h
  | _ :: _ :: _, _, h => takes_cons.mpr ⟨(takes_cons.mp h).1, takes_during (takes_cons.mp h).2⟩

/-! ## What steps select, read as a call reaches them -/

theorem part_during {p : WinPart} {n c j : Nat} (h : j ∈ partOffsets p n c) : j ∈ partOffsets p.duringCall n c := by
  cases p with
  | next =>
    by_cases room : n < c
    · simp only [partOffsets, room, ite_true, List.mem_singleton] at h
      exact mem_offsets.mpr ⟨by omega, by omega⟩
    · simp only [partOffsets, room, ite_false, List.not_mem_nil] at h
  | last =>
    by_cases some_ : 0 < n
    · simp only [partOffsets, some_, ite_true, List.mem_singleton] at h
      exact mem_offsets.mpr ⟨by omega, by omega⟩
    · simp only [partOffsets, some_, ite_false, List.not_mem_nil] at h
  | filled => exact h
  | free => exact h

/-- What steps select they select as a call reaches them too. -/
theorem during_more : ∀ {ts : List (StepR T)} {o : Option Sel} {q : Place}, q ∈ ovPlaces (ts.foldl (ovStep tc v s) o) →
    q ∈ ovPlaces ((stepsDuringCall ts).foldl (ovStep tc v s) o)
  | [], _, _, h => h
  | [a], o, q, h => by
    cases a with
    | part t p =>
      cases o with
      | none => exact h
      | some z =>
        cases z with
        | elems b es => exact h
        | one e =>
          have h : q ∈ ovPlaces (selStep tc v s (.one e) (.part t p)) := h
          show q ∈ ovPlaces (selStep tc v s (.one e) (.part t p.duringCall))
          simp only [selStep] at h ⊢
          cases d : descriptor s e with
          | none =>
            rw [d] at h
            exact absurd h ov_mem_none
          | some words =>
            obtain ⟨n, hd, c⟩ := words
            rw [d] at h
            obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
            exact List.mem_map.mpr ⟨j, part_during hj, eq⟩
    | _ => exact h
  | _ :: b :: ts, _, _, h => during_more (ts := b :: ts) h

/-- Steps of one shape whose positions have the same values select alike. -/
theorem step_alike {a b : StepR T} {z : Sel} (shape : a.shape = b.shape) (vals : a.syms.map v = b.syms.map w) :
    selStep tc v s z a = selStep tc w s z b := by
  cases a with
  | index t i =>
    cases b <;> simp only [StepR.shape, StepR.index.injEq, and_true, reduceCtorEq] at shape
    subst shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    cases z <;> simp only [selStep, vals]
  | key i =>
    cases b <;> simp only [StepR.shape, reduceCtorEq] at shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    cases z <;> simp only [selStep, vals]
  | keys i =>
    cases b <;> simp only [StepR.shape, reduceCtorEq] at shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    cases z <;> simp only [selStep, vals]
  | segment t i =>
    cases b <;> simp only [StepR.shape, StepR.segment.injEq, and_true, reduceCtorEq] at shape
    subst shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    cases z <;> simp only [selStep, vals]
  | page t i =>
    cases b <;> simp only [StepR.shape, StepR.page.injEq, and_true, reduceCtorEq] at shape
    subst shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    cases z <;> simp only [selStep, vals]
  | range t lo hi =>
    cases b <;> simp only [StepR.shape, StepR.range.injEq, and_true, reduceCtorEq] at shape
    subst shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    cases z <;> simp only [selStep, vals.1, vals.2]
  | _ =>
    -- A step with no position is its own shape.
    cases b <;> simp only [StepR.shape, reduceCtorEq] at shape
    all_goals first
      | (cases shape
         cases z <;> rfl)
      | (cases z <;> rfl)

/-- From a range's elements a subscript or a part reads no base type. -/
theorem slice_step {a b : StepR T} {q : RunBase} {es : List Place} (both : a.bothSlice b = true)
    (vals : a.syms.map v = b.syms.map w) : selStep tc v s (.elems q es) a = selStep tc w s (.elems q es) b := by
  cases a with
  | index t i =>
    cases b with
    | index t' j =>
      exact (show selStep tc v s (.elems q es) (.index t i) = selStep tc v s (.elems q es) (.index t' i) from rfl).trans
        (step_alike rfl vals)
    | _ => cases both
  | range t lo hi =>
    cases b with
    | range t' lo' hi' =>
      exact (show selStep tc v s (.elems q es) (.range t lo hi) = selStep tc v s (.elems q es) (.range t' lo hi)
        from rfl).trans (step_alike rfl vals)
    | _ => cases both
  | _ => cases b <;> cases both

/-- A step reads the store under the root it steps from. -/
theorem step_store {a : StepR T} {z : Sel} (h : ∀ q, z = .one q → s.root? q.root = u.root? q.root) :
    selStep tc v s z a = selStep tc v u z a := by
  cases z with
  | elems b es => cases a <;> rfl
  | one q =>
    have hr := h q rfl
    have hq : s.get? q = u.get? q := get_congr hr
    have hw : ∀ i, wordAt s q i = wordAt u q i := fun i => by
      unfold wordAt
      rw [get_congr (p := q.below [i]) hr]
    have hd : descriptor s q = descriptor u q := by simp only [descriptor, hw]
    cases a <;> simp only [selStep, hd, hq]

/-- Place `d` lies under one that steps select from `z`, on the way to which
they take no length of selected entries. -/
def WalksOver (tc : TypeCells T) (val : Valuation) (st : Store) (z : Sel) (ts : List (StepR T)) (d : Place) : Prop :=
  takesLength tc val st (some z) ts = false ∧ ∃ q ∈ ovPlaces (walk tc val st z ts), q.covers d = true

/-- Steps read alike (`SameFrom`) whose positions have the same values go over
the same places in two stores that agree at the roots they start from, from a
selection that the first begins. -/
theorem WalksOver.alike {many : Bool} {ts us : List (StepR T)} {z z' : Sel} {d : Place}
    (h : WalksOver tc v s z ts d) (shapes : SameFrom many ts us) (vals : SamePositions v w ts us)
    (elems : many = true → ∃ b es, z = .elems b es) (nd : .deref ∉ ts)
    (hz : z.RootsIn fun R => s.root? R = u.root? R) (pre : z.IsPrefix z') : WalksOver tc w u z' us d := by
  unfold SamePositions at vals
  induction ts generalizing us z z' many with
  | nil =>
    cases us with
    | nil =>
      obtain ⟨_, q, hq, cov⟩ := h
      exact ⟨rfl, q, pre.places_subset hq, cov⟩
    | cons => cases shapes
  | cons a ts ih =>
    cases us with
    | nil => cases shapes
    | cons b us =>
      obtain ⟨here, after⟩ := shapes
      simp only [List.map_cons, List.cons.injEq] at vals
      obtain ⟨plain, q, hq, cov⟩ := h
      cases formed : selStep tc v s z a with
      | none =>
        have none_ : walk tc v s z (a :: ts) = none := by
          show ts.foldl (ovStep tc v s) (selStep tc v s z a) = none
          rw [formed, walk_none]
        rw [none_] at hq
        exact absurd hq ov_mem_none
      | some y =>
        rw [walk_cons formed] at hq
        have ne : a ≠ .deref := fun e => nd (e ▸ List.mem_cons_self)
        have same : selStep tc v u z a = some y := by
          rw [← step_store (s := s) fun q hq => ?_]
          · exact formed
          · subst hq
            exact hz.1 q List.mem_cons_self
        have alike : selStep tc v u z a = selStep tc w u z b := by
          rcases here with shape | ⟨many, both⟩
          · exact step_alike shape vals.1
          · obtain ⟨q, es, rfl⟩ := elems many
            exact slice_step both vals.1
        obtain ⟨y', goes, py⟩ := selStep_prefix pre (alike.symm.trans same)
        obtain ⟨first, rest⟩ := takes_cons.mp plain
        have rest : takesLength tc v s (some y) ts = false := by
          have rest : takesLength tc v s (selStep tc v s z a) ts = false := rest
          rwa [formed] at rest
        obtain ⟨rest', q', hq', cov'⟩ := ih ⟨rest, q, hq, cov⟩ after vals.2 (fun many => many_elems many formed)
          (fun m => nd (List.mem_cons_of_mem _ m)) (step_roots hz ne formed) py
        refine ⟨takes_cons.mpr ⟨takes_alike pre (measure_alike here) first, ?_⟩, q', ?_, cov'⟩
        · show takesLength tc w u (selStep tc w u z' b) us = false
          rw [goes]
          exact rest'
        · rw [walk_cons goes]
          exact hq'

/-- What steps go over, those of a beginning of them go over, read as a call
reaches it. -/
theorem WalksOver.cut [DecidableEq T] {z : Sel} {ts us : List (StepR T)} {d : Place}
    (h : WalksOver tc v s z us d) (nd : .deref ∉ us) (pre : ts <+: us) : WalksOver tc v s z (stepsDuringCall ts) d := by
  obtain ⟨rest, rfl⟩ := pre
  obtain ⟨plain, q, hq, cov⟩ := h
  obtain ⟨first, after⟩ := takesLength_append plain
  have hq : q ∈ ovPlaces (rest.foldl (ovStep tc v s) (ts.foldl (ovStep tc v s) (some z))) := by
    rw [← List.foldl_append]
    exact hq
  obtain ⟨y, hy, over⟩ := ov_fold_stored rest (fun a ha e => nd (List.mem_append_right _ (e ▸ ha))) _ after q hq
  exact ⟨takes_during first, y, during_more hy, ov_covers_trans over cov⟩

/-- A place steps go over has a root of what they start at. -/
theorem WalksOver.root [DecidableEq T] {z : Sel} {ts : List (StepR T)} {d : Place} (h : WalksOver tc v s z ts d)
    (nd : .deref ∉ ts) {ok : Root → Prop} (hz : z.RootsIn ok) : ok d.root := by
  obtain ⟨_, q, hq, cov⟩ := h
  obtain ⟨y, hy, over⟩ := ov_fold_covers_nd (tc := tc) (val := v) (st := s) ts (fun a ha e => nd (e ▸ ha)) (some z) q
    (ov_places_reach hq)
  rw [covers_root cov, covers_root over]
  cases z with
  | one p =>
    rw [ov_reach_one.mp hy]
    exact hz.1 p List.mem_cons_self
  | elems b es =>
    rcases ov_reach_elems.mp hy with hy | ⟨_, rfl⟩
    · exact hz.1 y hy
    · exact hz.2 b rfl

end

/-! ## A place under a written entry -/

section
variable [DecidableEq T] [TypeSys T] [ContractReads K]

/-- Place `d` lies under what a written cover of function `self` selects for
activation `act`, read as a call reaches it. -/
def CoverWrites (self : Boundary T K) (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId) (d : Place) :
    Prop :=
  ∃ (y : String) (ts : List (StepR T)) (u : Sel), o.CoverAt self true y ts ∧ rootSel st act (.refParam y) = some u ∧
    WalksOver o.tc val st u (stepsDuringCall ts) d

section
variable {self : Boundary T K} {o : OverlapAt T} {val : Valuation} {st : Store} {act : ActId}

/-- `covers_transfer`, of a cover that writes a place. -/
theorem writes_transfer {o₀ : OverlapAt T} {v₀ : Valuation} {s₀ : Store} {a₀ : ActId} {d : Place}
    (h : CoverWrites self o val st act d) (cells : o.tc = o₀.tc)
    (resolved : ∀ a l, o.resolve a = some l → l.known.hasDeref = false)
    (alike : ∀ w c x ts, (w, c) ∈ comparedCovers self → c.root = .refParam x →
      o.resolve c = some (.path ⟨.refParam x, ts⟩) →
      ∃ us, o₀.resolve c = some (.path ⟨.refParam x, us⟩) ∧ SameShapes ts us ∧ SamePositions val v₀ ts us)
    (refs : ∀ w c x u, (w, c) ∈ comparedCovers self → c.root = .refParam x →
      rootSel st act (.refParam x) = some u →
      rootSel s₀ a₀ (.refParam x) = some u ∧ u.RootsIn fun R => st.root? R = s₀.root? R) :
    CoverWrites self o₀ v₀ s₀ a₀ d := by
  obtain ⟨y, ts, u, ⟨c, hc, root, res⟩, hu, over⟩ := h
  obtain ⟨us, res', shapes, vals⟩ := alike true c y ts hc root res
  obtain ⟨hu', same⟩ := refs true c y u hc root hu
  have nd : .deref ∉ ts := (deref_of (p := ⟨.refParam y, ts⟩)).mp (resolved _ _ res)
  rw [cells] at over
  exact ⟨y, us, u, ⟨c, hc, root, res'⟩, hu', over.alike (during_from (from_shapes shapes false)) (during_positions vals)
    (fun many => by cases many) (during_deref nd) same (Sel.IsPrefix.refl u)⟩

/-- A write at a node, under a reference parameter of the function, that goes
over a place by steps from what an argument's path selects is under a written
cover that goes over it: the row states it [EFF-2]. -/
theorem cover_over {prog : Prog T K} {b : BodyView T} {i : Nat} {x : PathAccess} {y : String} {d : Place}
    {targets : Nat × String → Option Sel} (exact_ : eff2Check prog self b = none) (lt : i < b.nodes.length)
    (mem : x ∈ nodeContributes prog b i) (write : x.write = true) (root : x.path.root = .refParam y)
    (cut : ∀ (a : CodePath) n l, o.resolve a = some l →
      ∃ l', o.resolve { a with steps := a.steps.take n } = some l' ∧ l'.CutOf l)
    (own : ∀ c l, (true, c) ∈ comparedCovers self → c.root = .refParam y → o.resolve c = some l →
      ∃ ts, l = .path ⟨.refParam y, ts⟩)
    {l : Loc T} {us : List (StepR T)} {u : Sel} (res : o.resolve x.path = some (l.extend us)) (nd : .deref ∉ us)
    (held : l.heldAt o.tc val st act targets = true) (stored : l.targetStored o.tc val st act targets = true)
    (sel : l.select o.tc val st act targets = some u) (plain : PlainSteps l.allSteps)
    (over : WalksOver o.tc val st u (stepsDuringCall us) d) : CoverWrites self o val st act d := by
  obtain ⟨e, he, name, steps, wrote⟩ := stated_by_row exact_ lt mem root
  subst name
  have writes : (e.cat == .writes) = true := by simp [wrote write]
  have pre : e.steps <+: x.path.steps := steps.trans (ViewsProof.staticPrefix_prefix _ _)
  have cover : (true, ({ root := .refParam e.root, steps := e.steps } : CodePath)) ∈ comparedCovers self := by
    rw [← writes]
    exact row_cover he
  -- The cover resolves to a beginning of what the write's path does.
  obtain ⟨l', hl', cutOf⟩ := cut x.path e.steps.length _ res
  have path : ({ x.path with steps := x.path.steps.take e.steps.length } : CodePath) =
      { root := .refParam e.root, steps := e.steps } := by
    have beginning := List.prefix_iff_eq_take.mp pre
    show (⟨x.path.root, x.path.steps.take e.steps.length⟩ : CodePath) = ⟨.refParam e.root, e.steps⟩
    rw [root, ← beginning]
  rw [path] at hl'
  obtain ⟨ts, rfl⟩ := own _ _ cover rfl hl'
  have at_ : o.CoverAt self true e.root ts := ⟨_, cover, rfl, hl'⟩
  have noDeref : .deref ∉ stepsDuringCall us := during_deref nd
  -- What the walk goes over from a root, the cover does.
  have done : ∀ {R : SRoot} {ws : List (StepR T)}, SRoot.refParam e.root = R → .deref ∉ ws →
      takesLength o.tc val st (rootSel st act R) ws = false →
      (∃ q ∈ ovPlaces (ws.foldl (ovStep o.tc val st) (rootSel st act R)), q.covers d = true) →
      (stepsDuringCall ts = ws ∨ ts <+: ws) → CoverWrites self o val st act d := by
    intro R ws er nw takes goes begins
    subst er
    cases hu : rootSel st act (.refParam e.root) with
    | none =>
      rw [hu, walk_none] at goes
      obtain ⟨_, hq, _⟩ := goes
      exact absurd hq ov_mem_none
    | some z =>
      rw [hu] at takes goes
      have over : WalksOver o.tc val st z ws d := ⟨takes, goes⟩
      refine ⟨e.root, ts, z, at_, hu, ?_⟩
      rcases begins with eq | pre
      · rw [eq]
        exact over
      · exact over.cut nw pre
  cases l with
  | path p =>
    obtain ⟨er, sub⟩ : SRoot.refParam e.root = p.root ∧ ts <+: p.steps ++ us := cutOf
    have plain : PlainSteps p.steps := plain
    have here : p.steps.foldl (ovStep o.tc val st) (rootSel st act p.root) = some u := sel
    have whole : stepsDuringCall (p.steps ++ us) = p.steps ++ stepsDuringCall us := by
      cases us with
      | nil =>
        rw [List.append_nil, plain_during plain]
        exact (List.append_nil _).symm
      | cons a us => exact during_split p.steps a us
    simp only [Loc.heldAt, RPlace.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
    refine done (ws := p.steps ++ stepsDuringCall us) er
      (fun m => (List.mem_append.mp m).elim (deref_of.mp held.1.1) noDeref)
      (takesLength_join (takesLength_plain _ (plain_measure plain)) (by rw [here]; exact over.1)) ?_ ?_
    · rw [List.foldl_append, here]
      exact over.2
    · rw [← whole]
      exact during_prefix sub
  | cover a t suffix measured =>
    obtain ⟨er, sub⟩ : SRoot.refParam e.root = a.root ∧ ts <+: a.steps := cutOf
    simp only [Loc.heldAt, RPlace.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
    have noMeasure : suffix.any StepR.isMeasure = false :=
      plain_measure fun a' ha => plain a' (List.mem_append_right _ ha)
    have noStep : ∀ a' ∈ suffix, a' ≠ .deref := fun a' ha e => by
      have none_ := held.1.2
      rw [e] at ha
      rw [List.contains_iff_mem.mpr ha] at none_
      cases none_
    obtain ⟨plain', q, hq, cov⟩ := over
    obtain ⟨q₁, h₁, c₁⟩ := ov_fold_stored _ (fun a ha e => noDeref (e ▸ ha)) _ plain' q hq
    have h₁ : q₁ ∈ ovPlaces (suffix.foldl (ovStep o.tc val st) (targets t)) := by
      have sel : suffix.foldl (ovStep o.tc val st) (targets t) = some u := sel
      rw [sel]
      exact h₁
    obtain ⟨q₂, h₂, c₂⟩ := ov_fold_stored suffix noStep (targets t) (takesLength_plain _ noMeasure) q₁ h₁
    have stored : (((targets t).map Sel.places).getD []).all
      ((Loc.cover a t suffix measured).stored o.tc val st act) = true := stored
    obtain ⟨under, takes⟩ :=
      Bool.and_eq_true_iff.mp (List.all_eq_true.mp stored q₂ (by rw [places_eq]; exact h₂))
    obtain ⟨q₃, h₃, c₃⟩ := List.any_eq_true.mp under
    have h₃ : q₃ ∈ ((concretize o.tc val st act a).map Sel.places).getD [] := h₃
    rw [places_eq] at h₃
    exact done er (deref_of.mp held.1.1.1.1) ((Bool.not_eq_true' _).mp takes)
      ⟨q₃, h₃, ov_covers_trans c₃ (ov_covers_trans c₂ (ov_covers_trans c₁ cov))⟩ (.inr sub)

end

/-! ## From an activation to the call that began it -/

section
variable {og o : OverlapAt T} {vg v : Valuation} {S s : Store} {ga a : ActId} {tg : Nat × String → Option Sel}
  {callee : Boundary T K} {ch : String → CodePath} {args : List CallArg} {ok : String → Prop}

/-- Where a written cover of the callee goes over a place, a write the call
shows at the caller's node does too, by steps from what the path of the argument
selects. -/
theorem Linked.writes (L : Linked ok og vg S ga tg callee args o v s a ch) (named : ∀ e ∈ callee.row, ok e.root)
    {d : Place} (called : ∀ en ∈ callee.row, ∀ paths, callee.argument args en.root = some (.ref paths) →
      ∀ l l', o.resolve ⟨.refParam en.root, en.steps⟩ = some l → og.resolve (ch en.root) = some l' →
      ∃ l'', og.resolve { ch en.root with
        steps := (ch en.root).steps ++ en.steps.map (substStep callee args) } = some l'')
    (h : CoverWrites callee o v s a d) :
    ∃ e ∈ callAccesses callee args, e.access.write = true ∧
      ∃ y paths, callee.argument args y = some (.ref paths) ∧ e.access.path.root = (ch y).root ∧
        ∃ l us u, og.resolve (ch y) = some l ∧ og.resolve e.access.path = some (l.extend us) ∧ .deref ∉ us ∧
          l.heldAt og.tc vg S ga tg = true ∧ l.targetHeld og.tc vg S ga tg = true ∧
          l.select og.tc vg S ga tg = some u ∧ WalksOver og.tc vg S u (stepsDuringCall us) d := by
  obtain ⟨y, ts, u, ⟨c, mem, root, res⟩, hu, over⟩ := h
  obtain ⟨q, as_⟩ := (cover_compared mem).2 args ch
  obtain ⟨⟨paths, arg⟩, roots, selects⟩ := L.passed true c y u mem root hu
  obtain ⟨en, he, eq, form⟩ : ∃ en ∈ callee.row, c = ⟨.refParam en.root, en.steps⟩ ∧
      q = { ch en.root with steps := (ch en.root).steps ++ en.steps.map (substStep callee args) } := by
    generalize write : true = w at as_
    cases as_ with
    | row en he => exact ⟨en, he, rfl, rfl⟩
    | read => cases write
  subst eq
  obtain rfl : en.root = y := SRoot.refParam.inj root
  obtain ⟨l, u', hl, held, target, sel, pre⟩ := selects (named en he)
  obtain ⟨l', hl'⟩ := called en he paths arg _ _ res hl
  rw [← form] at hl'
  obtain ⟨nd, l₀, us, hl₀, rfl, shapes, vals⟩ := L.steps true _ q en.root ts l' as_ mem rfl res hl'
  obtain rfl : l = l₀ := Option.some.inj (hl.symm.trans hl₀)
  obtain ⟨e, path, write, _, in_⟩ := compared_effect as_ rfl arg L.chosen
  refine ⟨e, in_.resolve_right fun h => (by cases h.1), write, en.root, paths, arg, by rw [path, form], l, us, u', hl,
    by rw [path]; exact hl', from_deref shapes nd, held, target, sel, ?_⟩
  rw [L.cells] at over
  refine over.alike (during_from shapes) (during_positions vals) (fun many => ?_) (during_deref nd) roots pre
  -- An argument that ends in a range is a range, and so is the parameter's referent.
  obtain ⟨b, es, rfl⟩ := location_many many sel
  cases u with
  | one => cases pre
  | elems b' es' => exact ⟨b', es', rfl⟩

end

/-! ## The climb -/

section
variable [Code C P] {prog : Prog T K} {c : C} {r : Realization T P} {env : Env} {ms : Nat → Machine P} {n : Nat}
  {e : EntryCall T}

/-- Place `d` is of no activation begun from `act` and of no object that a
statement of such an activation opened, and of no constant: a write there is one
under a reference `act` was passed. -/
structure Outer (r : Realization T P) (c : C) (env : Env) (ms : Nat → Machine P) (n : Nat) (act : ActId) (d : Place) :
    Prop where
  bound : ∀ a i, d.root = .binding a i → ¬ BegunFrom c env ms n act a
  const : ∀ k, d.root ≠ .constant k
  state : ∀ (t : Nat) (s : StrandId) (st : Strand P) (g : Frame P) (gn : String) (k : Nat) (o : String) (v : Sel),
    t ≤ n → BegunFrom c env ms n act g.act → RunningFrame c env (ms t) s st g → r.site g.point = some (gn, k) →
    (r.states gn k).opened.contains o = true → rootSel (ms t).store g.act (.state o) = some v →
    v.RootsIn fun R => d.root ≠ R

/-- A written cover of a running frame of `a`, at some turn so far, goes over
place `d` in the store of turn `n`. -/
def WritesAt (prog : Prog T K) (r : Realization T P) (c : C) (env : Env) (ms : Nat → Machine P) (n : Nat) (d : Place)
    (a : ActId) : Prop :=
  ∃ (t : Nat) (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (fd : Fn T K) (bd : BodyView T),
    t ≤ n ∧ RunningFrame c env (ms t) s st fr ∧ fr.act = a ∧ AtNode prog r fr.point fn i fd bd ∧
      CoverWrites fd.boundary (r.states fn i) (r.val (ms t) fr) ((ms t).store.recall (ms n).store a) a d

/-- **What an activation begun from `act` may write outside is under a written
entry of `act`'s row**, both read in the store of turn `n`, at which the
activation is in use. -/
theorem Setting.climbs (H : Setting prog c r env e ms n) (stored : ArgumentTargetsStoredAt c env prog r ms n)
    {act : ActId} {d : Place} (outer : Outer r c env ms n act d) {a : ActId} (h : BegunFrom c env ms n act a) :
    InUse c env ms n a → WritesAt prog r c env ms n d a → WritesAt prog r c env ms n d act := by
  induction h with
  | self => exact fun _ h => h
  | @step j' s' st' g next before begins lt ih =>
    rintro used ⟨t, s, st, fr, fn, i, fd, bd, le, run, same, at', writes⟩
    subst same
    refine ih (InUse.before used begins lt) ?_
    obtain ⟨began, reached⟩ := H.known le run at'
    rcases began.how with first | ⟨_, _, st₀, _, gn, k, gf, gb, site, begins', at₀, reached₀, node, lt', rfl⟩ |
        ⟨_, _, st₀, _, k, gf, gb, begins', at₀, _, node, lt'⟩
    · exact absurd first (begun_not_first H.run begins lt)
    · obtain ⟨rfl, rfl, rfl⟩ := begins_once H.run begins lt begins' (Nat.lt_of_lt_of_le lt' le)
      obtain ⟨_, ch, linked⟩ := H.linked begins' at₀ reached₀ node lt' le used run at' reached
      obtain ⟨e', he, write, y, paths, arg, start, l, us, u, hl, res, nd, held, target, sel, over⟩ := linked.writes
        (fun w hw => .inl ⟨w, hw, rfl⟩)
        (fun en hen paths arg l l' res res' => H.paths.called gn gf gb k site fd bd i paths (ch en.root) en l l' at₀.fn
          at₀.body reached₀ node at'.fn at'.body reached hen arg (linked.chosen en.root paths arg) res res') writes
      have chosen := linked.chosen y paths arg
      have passed := argument_mem arg
      obtain ⟨z, hz, roots⟩ := select_roots held target sel
      rw [rootSel_recall, H.paths.rooted _ _ _ _ hl] at hz
      have nd' := during_deref nd
      cases root : (ch y).root with
      | binding x =>
        rw [root] at hz
        obtain rfl : Sel.one (Place.binding g.act x) = z := Option.some.inj hz
        have own := over.root nd' (roots (fun R => R = .binding g.act x)
          ⟨fun q hq => congrArg Place.root (List.mem_singleton.mp hq), fun b hb => by cases hb⟩)
        exact absurd before (outer.bound _ _ own)
      | constant x =>
        rw [root] at hz
        obtain rfl : Sel.one ⟨.constant x, []⟩ = z := Option.some.inj hz
        exact absurd (over.root nd' (roots (fun R => R = .constant x)
          ⟨fun q hq => congrArg Place.root (List.mem_singleton.mp hq), fun b hb => by cases hb⟩)) (outer.const x)
      | state o =>
        rw [root] at hz
        have opened := H.paths.opened gn gf gb k site paths (ch y) o at₀.fn at₀.body reached₀ node passed chosen root
        have away := outer.state j' s' st₀ g gn k o z (Nat.le_of_lt lt) before begins'.running at₀.site opened hz
        exact absurd rfl (show d.root ≠ d.root from over.root nd' (roots (fun R => d.root ≠ R) away))
      | refParam x =>
        refine ⟨j', s', st₀, g, gn, k, gf, gb, Nat.le_of_lt lt, begins'.running, rfl, at₀, ?_⟩
        refine cover_over (accepted_row H.laid.accepted at₀.fn at₀.body) (call_bound node)
          (call_contributes node (boundary_of at'.fn) he) write (start.trans root) (H.paths.cut gn k)
          (fun cv l hc rt res => ?_) res nd held
          (stored j' s' st₀ g _ gn k gf gb site paths (ch y) l begins' lt used at₀ node passed chosen hl held target)
          sel (H.paths.passed gn gf gb k site paths (ch y) l at₀.fn at₀.body reached₀ node passed chosen hl) over
        obtain ⟨ts, eq, _⟩ := H.paths.own gn gf gb k true cv x l at₀.fn at₀.body reached₀ hc rt res
        exact ⟨ts, eq⟩
    · obtain ⟨rfl, rfl, rfl⟩ := begins_once H.run begins lt begins' (Nat.lt_of_lt_of_le lt' le)
      obtain rfl : gf = fd := Option.some.inj (at₀.fn.symm.trans at'.fn)
      obtain rfl : gb = bd := Option.some.inj (at₀.body.symm.trans at'.body)
      obtain ⟨_, reached₀⟩ := H.known (Nat.le_of_lt lt) begins'.running at₀
      refine ⟨j', s', st₀, g, fn, k, gf, gb, Nat.le_of_lt lt, begins'.running, rfl, at₀,
        writes_transfer writes (H.paths.cells _ _ _ _) (H.paths.resolved _ _) ?_ (same_referents
          ((H.passed.called _ used t s st fr fn i gf gb le run rfl at').2.1 j' s' st₀ g k begins' lt' at₀ node))⟩
      intro v cv y ts mem root res
      obtain ⟨us, res', shapes⟩ := covers_alike H.paths at₀.fn at₀.body reached reached₀ mem root res
      exact ⟨us, res', shapes, ((H.kept _ (H.run.reaches le (Nat.le_refl _))).1 s st fr fn i gf gb run at').2.1 _ s' st₀
        g _ k v cv y ts us begins' (H.run.reaches lt' le) at₀ node mem res res'⟩

end

end

end CallProof
end Kernel
