module

public import Whitefoot.SiblingStatements
public import Whitefoot.ViewsProof.Written
public import Whitefoot.CallProof.Climb

/-!
# What a member's access touches of a storage [PAR-1, EFF-2, EFF-5]

Two accesses are followed from a frame below a member of an overlapped run up
to the member's own: a write that names a storage, and the read of a path that
steps through it. `LocTouches` says of a location, for the first kind that it
names the storage at `w` (`OverlapAt.ReachesStorage`), and for the second that
a plain part of it selects storage that whatever holds `w` meets (`Meets`),
short of `w` itself where the location goes on. Both kinds go from a path to
the cover of the function's row over it (`cover_of_touch`), from a callee's
cover to a path the call shows (`Linked.touch`), and from a member's frame to
its starter's (`touch_transfer`, `LocTouches.alike`). Two locations that OWN-7
separates on true grounds are not one of each kind for one storage
(`touches_apart`).
-/

@[expose] public section


namespace Kernel
namespace CallProof

open Joins RowComparison

variable {T K : Type}

/-! ## A selection that every holder of a storage meets -/

/-- No selection that holds the storage at `w` is apart from `x`. -/
def Meets (x : Sel) (w : Place) : Prop := ∀ u : Sel, u.holds w = true → ¬ u.Apart x

theorem Inside.meets {x : Sel} {w : Place} (h : Inside x w) : Meets x w := by
  intro u there apart
  obtain ⟨q, hq, cov⟩ := ov_holds_iff.mp there
  have clear : u.holds x.storage = false := clears_of_apart apart h.outsideFrozen
  rw [ov_holds_iff.mpr ⟨q, hq, ov_covers_trans cov h.2⟩] at clear
  cases clear

theorem Meets.around {x y : Sel} {w : Place} (h : Meets x w) (enc : Encloses (some y) x.places x.base?) : Meets y w :=
  fun u there apart => h u there (apart_under apart (encloses_self (st := {}) u).outside enc)

theorem Meets.begins {x x' : Sel} {w : Place} (h : Meets x w) (pre : x.IsPrefix x') : Meets x' w :=
  fun u there apart => h u there (prefix_apart (Sel.IsPrefix.refl u) pre apart)

theorem Meets.root {x : Sel} {w : Place} (h : Meets x w) {ok : Root → Prop} (r : x.RootsIn ok) : ok w.root := by
  refine Classical.byContradiction fun no => h (.one w) (one_holds w) ?_
  refine (roots_apart (A := fun R => ¬ ok R) (B := ok) (fun _ _ a b => a b) ⟨fun p hp => ?_, fun b hb => ?_⟩ r).1
  · obtain rfl := List.mem_singleton.mp hp
    exact no
  · cases hb

/-- A selection that is not outside a storage starts at one it covers. -/
theorem covered_storage {x : Sel} {w : Place} (h : ¬ x.Outside w) : w.covers x.storage = true := by
  refine Classical.byContradiction fun no => h ⟨fun yes => absurd yes no, fun b hb e => no ?_⟩
  cases x with
  | one => cases hb
  | elems b' es =>
    cases hb
    rw [show (Sel.elems b es).storage = w from e]
    exact ov_covers_refl w

/-! ## Locations -/

theorem extend_nil (l : Loc T) : l.extend [] = l := by
  cases l <;> simp [Loc.extend, RPlace.extend]

theorem known_steps {l : Loc T} {b : StepR T} (h : b ∈ l.known.steps) : b ∈ l.allSteps := by
  cases l with
  | path p => exact h
  | cover a t s measured => exact List.mem_append_left _ h

theorem reads_root {v w : Valuation} {tg tg' : Nat × String → Option Sel} {l l' : Loc T}
    (h : l.ReadsAs v w tg tg' l') : l.known.root = l'.known.root := by
  cases l with
  | path p =>
    cases l' with
    | path q => exact h.1
    | cover => cases h
  | cover a t s m =>
    cases l' with
    | path => cases h
    | cover a' t' s' m' => exact h.1.1

theorem reads_shapes {v w : Valuation} {tg tg' : Nat × String → Option Sel} {l l' : Loc T}
    (h : l.ReadsAs v w tg tg' l') : SameShapes l.allSteps l'.allSteps := by
  cases l with
  | path p =>
    cases l' with
    | path q => exact h.2.1
    | cover => cases h
  | cover a t s m =>
    cases l' with
    | path => cases h
    | cover a' t' s' m' =>
      obtain ⟨⟨_, first, _⟩, _, then_, _⟩ := h
      show List.map StepR.shape (a.steps ++ s) = List.map StepR.shape (a'.steps ++ s')
      rw [List.map_append, List.map_append, show List.map StepR.shape a.steps = _ from first,
        show List.map StepR.shape s = _ from then_]

/-- A location that reads as one with steps after it has such steps itself. -/
theorem reads_split {v w : Valuation} {tg tg' : Nat × String → Option Sel} {l l' : Loc T} {us : List (StepR T)}
    (h : (l.extend us).ReadsAs v w tg tg' l') :
    ∃ c us', l' = c.extend us' ∧ l.ReadsAs v w tg tg' c ∧ SameShapes us us' := by
  have after : ∀ {as bs cs : List (StepR T)}, SameShapes (as ++ bs) cs → SameShapes bs (cs.drop as.length) := by
    intro as bs cs h
    have len : as.length = (as.map StepR.shape).length := by rw [List.length_map]
    unfold SameShapes at h ⊢
    rw [List.map_drop, ← h, List.map_append, len, List.drop_left]
  cases l with
  | path p =>
    cases l' with
    | cover => cases h
    | path q =>
      obtain ⟨root, shapes, vals⟩ := h
      have shapes : SameShapes (p.steps ++ us) q.steps := shapes
      have vals : SamePositions v w (p.steps ++ us) q.steps := vals
      have first := shapes_take shapes p.steps.length
      have pos := positions_take vals p.steps.length
      rw [List.take_left] at first pos
      refine ⟨.path ⟨q.root, q.steps.take p.steps.length⟩, q.steps.drop p.steps.length, ?_, ⟨root, first, pos⟩,
        after shapes⟩
      show Loc.path q = .path ⟨q.root, q.steps.take p.steps.length ++ q.steps.drop p.steps.length⟩
      rw [List.take_append_drop]
  | cover a t s m =>
    cases l' with
    | path => cases h
    | cover a' t' s' m' =>
      obtain ⟨anchor, target, shapes, vals⟩ := h
      have shapes : SameShapes (s ++ us) s' := shapes
      have vals : SamePositions v w (s ++ us) s' := vals
      have first := shapes_take shapes s.length
      have pos := positions_take vals s.length
      rw [List.take_left] at first pos
      refine ⟨.cover a' t' (s'.take s.length) m', s'.drop s.length, ?_, ⟨anchor, target, first, pos⟩, after shapes⟩
      show Loc.cover a' t' s' m' = .cover a' t' (s'.take s.length ++ s'.drop s.length) m'
      rw [List.take_append_drop]

section
variable [DecidableEq T] {tc : TypeCells T} {v v' : Valuation} {s u : Store} {a b : ActId}
  {tg tg' : Nat × String → Option Sel}

/-- Two locations that read alike, at roots that select the same, meet the same
bounds and select the same. -/
theorem reads_select {l l' : Loc T} {x : Sel} (h : l.ReadsAs v v' tg tg' l') (held : l.heldAt tc v s a tg = true)
    (target : l.targetHeld tc v s a tg = true) (sel : l.select tc v s a tg = some x)
    (root : ∀ z, rootSel s a l.known.root = some z →
      rootSel u b l'.known.root = some z ∧ z.RootsIn fun R => s.root? R = u.root? R)
    (frozen : ∀ o, s.root? (.frozen o) = u.root? (.frozen o)) :
    l'.heldAt tc v' u b tg' = true ∧ l'.targetHeld tc v' u b tg' = true ∧ l'.select tc v' u b tg' = some x := by
  cases l with
  | path p =>
    cases l' with
    | cover => cases h
    | path q =>
      obtain ⟨_, shapes, vals⟩ := h
      have there := stands_alike (r := p.root) (r' := q.root) (ts := p.steps) (us := q.steps)
        (show (⟨p.root, p.steps⟩ : RPlace T).Stands tc v s a x from ⟨held, sel⟩) shapes vals root (closed_of_frozen frozen)
      exact ⟨there.1, rfl, there.2⟩
  | cover p t ss m =>
    cases l' with
    | path => cases h
    | cover q t' ss' m' =>
      obtain ⟨⟨_, shapes₀, vals₀⟩, same, shapes, vals⟩ := h
      have cut := ViewsProof.cut_of_held held target sel p.steps.length
      rw [show (Loc.cover p t ss m).known.take p.steps.length = p from ViewsProof.take_whole p] at cut
      obtain ⟨y, sy, _⟩ := cut_stands cut
      have sy' := stands_alike (r := p.root) (r' := q.root) (ts := p.steps) (us := q.steps) sy shapes₀ vals₀ root (closed_of_frozen frozen)
      obtain ⟨nd₀, z, hz, walk⟩ := steps_of_stands (r := p.root) (ts := p.steps) sy
      have roots := steps_roots (root z hz).2 nd₀ walk (closed_of_frozen frozen)
      simp only [Loc.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
      obtain ⟨⟨_, no⟩, steps⟩ := held
      have nd : .deref ∉ ss := fun mem => by
        rw [List.contains_iff_mem.mpr mem] at no
        cases no
      have nd' : .deref ∉ ss' := from_deref (from_shapes shapes false) nd
      cases e : tg t with
      | none => simp [Loc.targetHeld, e] at target
      | some start =>
        have e' : tg' t' = some start := same.symm.trans e
        simp only [Loc.targetHeld, e, Option.any_some, Bool.and_eq_true] at target
        simp only [e, Option.all_some] at steps
        simp only [Loc.select, e] at sel
        have enc := cover_iff.mp target.2
        rw [show concretize tc v s a p = some y from sy.2] at enc
        have walk' := steps_alike (from_shapes shapes false) vals (fun no => by cases no) nd (roots_under enc.outside roots frozen)
          (ViewsProof.stepsFrom_of_held steps sel) (closed_of_frozen frozen)
        refine ⟨?_, ?_, ?_⟩
        · simp only [Loc.heldAt, Bool.and_eq_true, Bool.not_eq_true', e', Option.all_some]
          refine ⟨⟨sy'.1, ?_⟩, held_steps walk'⟩
          cases has : ss'.contains .deref with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp has) nd'
        · simp only [Loc.targetHeld, e', Option.any_some, Bool.and_eq_true]
          refine ⟨target.1, cover_iff.mpr ?_⟩
          rw [show concretize tc v' u b q = some y from sy'.2]
          have carry : ∀ q, Covered s (some y) q → Covered u (some y) q :=
            fun _ h => h.imp_right fun hit =>
              hit.kept (fun _ hp => (reach_root roots hp).symm) (fun o => (frozen o).symm)
          exact ⟨fun q hq => carry q (enc.1 q hq), fun b hb => (enc.2 b hb).imp_left (carry b)⟩
        · simp only [Loc.select, e']
          exact fold_steps walk'

/-! ## What a location touches -/

/-- A location touches the storage at `w`, as a write (`k` true) or as a path
that steps through it (`k` false). A part of the location meets its bounds and
selects `x`. For a write, that part is the whole and `x` holds `w`, or the
window at `w`'s last or filled part follows it. For a path, the part is plain
and `x` meets what holds `w`, and where steps follow `x` is not outside the
storage. -/
def LocTouches (k : Bool) (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (l : Loc T) (w : Place) : Prop :=
  ∃ (c : Loc T) (us : List (StepR T)) (x : Sel), l = c.extend us ∧ .deref ∉ us ∧
    c.heldAt tc val st act targets = true ∧ c.targetHeld tc val st act targets = true ∧
    c.select tc val st act targets = some x ∧
    match k with
    | true => (us = [] ∧ x.holds w = true) ∨ ∃ t p, us = [.part t p] ∧ p.holdsLast = true ∧ x = .one w
    | false => PlainSteps c.allSteps ∧ Meets x w ∧ (us = [] ∨ ¬ x.Outside w)

theorem LocTouches.alike {k : Bool} {l l' : Loc T} {w : Place} (h : LocTouches k tc v s a tg l w)
    (reads : l.ReadsAs v v' tg tg' l') (root : ∀ z, rootSel s a l.known.root = some z →
      rootSel u b l'.known.root = some z ∧ z.RootsIn fun R => s.root? R = u.root? R)
    (frozen : ∀ o, s.root? (.frozen o) = u.root? (.frozen o)) :
    LocTouches k tc v' u b tg' l' w := by
  obtain ⟨c, us, x, rfl, nd, held, target, sel, how⟩ := h
  obtain ⟨c', us', rfl, reads', shapes⟩ := reads_split reads
  rw [extend_root, extend_root] at root
  obtain ⟨held', target', sel'⟩ := reads_select reads' held target sel root frozen
  have empty : us = [] → us' = [] := fun e => by
    rw [e] at shapes
    exact List.map_eq_nil_iff.mp (Eq.symm shapes)
  refine ⟨c', us', x, rfl, from_deref (from_shapes shapes false) nd, held', target', sel', ?_⟩
  cases k with
  | true =>
    rcases how with ⟨e, there⟩ | ⟨t, p, e, last, one⟩
    · exact .inl ⟨empty e, there⟩
    · rw [e] at shapes
      obtain ⟨us₀, rfl, none_⟩ := shapes_part (ys := []) shapes
      obtain rfl : us₀ = [] := List.map_eq_nil_iff.mp (Eq.symm none_)
      exact .inr ⟨t, p, rfl, last, one⟩
  | false =>
    obtain ⟨plain, meets, side⟩ := how
    exact ⟨plain_shapes (reads_shapes reads') plain, meets, side.imp_left empty⟩

/-- A location a write names a storage by, and one that steps through it, are
separated on no true grounds. -/
theorem touches_apart {o : OverlapAt T} {val : Valuation} {entry now : Store} {act : ActId}
    {targets : Nat × String → Option Sel} {l r : Loc T} {w : Place}
    (nf : w.root.isFrozen = false) (hl : LocTouches true o.tc val now act targets l w) (hr : LocTouches false o.tc val now act targets r w)
    (sep : Grounded o val entry now act l r) : False := by
  obtain ⟨_, facts, rows, gone, _, judged⟩ := sep
  obtain ⟨q, vs, y, rfl, _, hq, tq, sq, how⟩ := hl
  obtain ⟨c, us, x, rfl, nd, hc, tc', sc, plain, meets, side⟩ := hr
  have known := extend_known hc nd
  rcases how with ⟨rfl, there⟩ | ⟨t, p, rfl, last, rfl⟩
  · rw [extend_nil] at judged
    rcases side with rfl | low
    · rw [extend_nil] at judged
      refine meets y there ?_
      rcases judged with h | h
      · exact ViewsProof.locationsApart facts h hq hc tq tc' sq sc
      · exact (ViewsProof.locationsApart facts h hc hq tc' tq sc sq).swap
    · have cut : c.CutOf (c.extend us) := by
        have := cut_extend c us 0
        rwa [List.take_zero, extend_nil] at this
      have clear : y.holds x.storage = false := ViewsProof.cutClears facts rows judged.symm cut known
        ((ViewsProof.targetHeld_extend c us).trans tc') hc tc' hq tq sc sq
        ((ov_frozen_covers (covered_storage low)).trans nf)
      obtain ⟨z, hz, cov⟩ := ov_holds_iff.mp there
      rw [ov_holds_iff.mpr ⟨z, hz, ov_covers_trans cov (covered_storage low)⟩] at clear
      cases clear
  · rcases side with rfl | low
    · rw [extend_nil] at judged
      exact meets _ (one_holds w) (removed_apart facts gone last judged.symm plain hc tc' hq tq sc sq nf).swap
    · exact low (removed_outside facts rows gone last judged.symm plain known hc tc' hq tq sc sq nf)

/-! ## What a path and a function's covers touch -/

/-- Path `p`, as it resolves at a point, touches the storage at `w`. -/
def PathTouches (k : Bool) (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (p : CodePath) (w : Place) : Prop :=
  ∃ l, o.resolve p = some l ∧ LocTouches k o.tc val st act targets l w

theorem reaches_touches {o : OverlapAt T} {val : Valuation} {st : Store} {act : ActId}
    {targets : Nat × String → Option Sel} {p : CodePath} {w : Place} :
    o.ReachesStorage val st act targets p w ↔ PathTouches true o val st act targets p w := by
  constructor
  · rintro ⟨l, x, held, target, sel, ⟨res, there⟩ | ⟨t, q, last, res, rfl⟩⟩
    · exact ⟨l, res, l, [], x, (extend_nil l).symm, List.not_mem_nil, held, target, sel, .inl ⟨rfl, there⟩⟩
    · exact ⟨_, res, l, [.part t q], _, rfl, fun m => (by cases List.mem_singleton.mp m), held, target, sel,
        .inr ⟨t, q, rfl, last, rfl⟩⟩
  · rintro ⟨_, res, c, us, x, rfl, _, held, target, sel, ⟨rfl, there⟩ | ⟨t, q, rfl, last, rfl⟩⟩
    · rw [extend_nil] at res
      exact ⟨c, x, held, target, sel, .inl ⟨res, there⟩⟩
    · exact ⟨c, _, held, target, sel, .inr ⟨t, q, last, res, rfl⟩⟩

/-- A path that touches a storage starts at a root that selects places of the
storage's root. -/
theorem touch_root {k : Bool} {o : OverlapAt T} {val : Valuation} {st : Store} {act : ActId}
    {targets : Nat × String → Option Sel} {p : CodePath} {w : Place}
    (nf : w.root.isFrozen = false) (rooted : ∀ l, o.resolve p = some l → l.known.root = p.root) (h : PathTouches k o val st act targets p w) :
    ∃ z, rootSel st act p.root = some z ∧ ∀ ok : Root → Prop, z.RootsIn ok → ok w.root := by
  cases k with
  | true => exact reaches_root nf rooted (reaches_touches.mpr h)
  | false =>
    obtain ⟨_, res, c, us, x, rfl, _, held, target, sel, _, meets, _⟩ := h
    obtain ⟨z, hz, roots⟩ := select_roots held target sel
    rw [← extend_root c us, rooted _ res] at hz
    exact ⟨z, hz, fun ok r => meets.root (roots ok r) nf⟩

variable [TypeSys T] [ContractReads K]

/-- An entry of function `self`'s row is at a path that steps through the
storage at `w`: a beginning of it selects storage that whatever holds `w`
meets, the whole of it, or one that is not outside the storage. -/
def CoverNear (self : Boundary T K) (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId) (w : Place) :
    Prop :=
  ∃ e ∈ self.row, ∃ ts, o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩) ∧
    ∃ n x, PlainSteps (ts.take n) ∧ (⟨.refParam e.root, ts.take n⟩ : RPlace T).Stands o.tc val st act x ∧
      Meets x w ∧ (ts.length ≤ n ∨ ¬ x.Outside w)

/-- A cover of function `self`'s row touches the storage at `w`. -/
def CoverTouches (k : Bool) (self : Boundary T K) (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId)
    (w : Place) : Prop :=
  match k with
  | true => CoverNames self o val st act w
  | false => CoverNear self o val st act w

section
variable {self : Boundary T K} {o : OverlapAt T} {val : Valuation} {st : Store} {act : ActId} {w : Place}

/-- `covers_transfer`, of a cover that touches a storage. -/
theorem touch_transfer {k : Bool} {o₀ : OverlapAt T} {v₀ : Valuation} {s₀ : Store} {a₀ : ActId}
    (frozen : ∀ x, st.root? (.frozen x) = s₀.root? (.frozen x))
    (h : CoverTouches k self o val st act w) (cells : o.tc = o₀.tc)
    (alike : ∀ w c x ts, (w, c) ∈ comparedCovers self → c.root = .refParam x →
      o.resolve c = some (.path ⟨.refParam x, ts⟩) →
      ∃ us, o₀.resolve c = some (.path ⟨.refParam x, us⟩) ∧ SameShapes ts us ∧ SamePositions val v₀ ts us)
    (refs : ∀ w c x u, (w, c) ∈ comparedCovers self → c.root = .refParam x →
      rootSel st act (.refParam x) = some u →
      rootSel s₀ a₀ (.refParam x) = some u ∧ u.RootsIn fun R => st.root? R = s₀.root? R) :
    CoverTouches k self o₀ v₀ s₀ a₀ w := by
  cases k with
  | true => exact names_transfer frozen h cells alike refs
  | false =>
    obtain ⟨e, he, ts, res, n, x, plain, hx, meets, side⟩ := h
    obtain ⟨us, res', shapes, vals⟩ := alike _ _ e.root ts (row_cover he) rfl res
    have hx' := stands_alike hx (shapes_take shapes n) (positions_take vals n)
      (fun z hz => refs _ _ e.root z (row_cover he) rfl hz) (closed_of_frozen frozen)
    rw [cells] at hx'
    refine ⟨e, he, us, res', n, x, plain_shapes (shapes_take shapes n) plain, hx', meets, side.imp_left fun le => ?_⟩
    rw [← from_length (from_shapes shapes false)]
    exact le

/-- An access at a node, under a reference parameter of the function, that
touches a storage is under a cover of the row that does [EFF-2]. -/
theorem cover_of_touch {k : Bool} {prog : Prog T K} {b : BodyView T} {i : Nat} {x : PathAccess} {y : String}
    {targets : Nat × String → Option Sel} (nf : w.root.isFrozen = false) (exact_ : eff2Check prog self b = none) (lt : i < b.nodes.length)
    (mem : x ∈ nodeContributes prog b i) (write : k = true → x.write = true) (root : x.path.root = .refParam y)
    (cut : ∀ (a : CodePath) n l, o.resolve a = some l →
      ∃ l', o.resolve { a with steps := a.steps.take n } = some l' ∧ l'.CutOf l)
    (own : ∀ v c l, (v, c) ∈ comparedCovers self → c.root = .refParam y → o.resolve c = some l →
      ∃ ts, l = .path ⟨.refParam y, ts⟩)
    (projection : ∀ n ≤ (anchorSteps x.path.steps).length,
      ProjectedCut o val (x.path.upTo n) ((b.rowAccess i x).path.upTo n))
    (h : PathTouches k o val st act targets x.path w) : CoverTouches k self o val st act w := by
  cases k with
  | true =>
    exact cover_of_write exact_ lt mem (write rfl) root cut (fun c l => own true c l) projection nf (reaches_touches.mpr h)
  | false =>
    obtain ⟨l, res, c, us, z, rfl, _, held, target, sel, plain, meets, side⟩ := h
    obtain ⟨e, he, name, steps, _⟩ := stated_by_row exact_ lt mem root
    subst name
    have pre := steps.trans (ViewsProof.staticPrefix_prefix _ _)
    have bound := ViewsProof.static_known self.valueParams (b.rowSteps i x)
    rw [ViewsProof.row_anchor] at bound
    have aligned := projection _ (Nat.le_trans steps.length_le bound)
    have path : (b.rowAccess i x).path.upTo e.steps.length = ⟨.refParam e.root, e.steps⟩ := by
      show (⟨x.path.root, (b.rowSteps i x).take e.steps.length⟩ : CodePath) = _
      rw [root, ← List.prefix_iff_eq_take.mp pre]
    rw [path] at aligned
    obtain ⟨l', hl', cutOf⟩ := cut x.path e.steps.length _ res
    have raw : o.resolve (x.path.upTo e.steps.length) = some l' := hl'
    obtain ⟨ts, turns, us₀, eq, shapes, vals⟩ : ∃ ts,
        l' = .path ⟨.refParam e.root, ts⟩ ∧
        ∃ us, o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, us⟩) ∧
          SameShapes ts us ∧ SamePositions val val ts us := by
      rcases aligned with same | ⟨r, ts, us, before, after, sh, vs⟩
      · have named := same.symm.trans raw
        obtain ⟨ts, eq⟩ := own _ _ _ (row_cover he) rfl named
        rw [eq] at named
        exact ⟨ts, eq, ts, named, rfl, rfl⟩
      · obtain ⟨_, eq⟩ := own _ _ _ (row_cover he) rfl after
        have rootEq := congrArg Loc.root eq
        change r = .refParam e.root at rootEq
        subst r
        exact ⟨ts, Option.some.inj (raw.symm.trans before), us, after, sh, vs⟩
    rw [turns] at cutOf
    refine ⟨e, he, us₀, eq, ?_⟩
    suffices ∃ n x, PlainSteps (ts.take n) ∧ (⟨.refParam e.root, ts.take n⟩ : RPlace T).Stands o.tc val st act x ∧
        Meets x w ∧ (ts.length ≤ n ∨ ¬ x.Outside w) by
      obtain ⟨n, u, safe, stands, hit, side'⟩ := this
      refine ⟨n, u, plain_shapes (shapes_take shapes n) safe,
        stands_alike stands (shapes_take shapes n) (positions_take vals n) ?_ (closed_of_frozen (fun _ => rfl)), hit, ?_⟩
      · exact fun _ h => ⟨h, fun _ _ => rfl, fun _ _ => rfl⟩
      · rw [← from_length (from_shapes shapes false)]
        exact side'
    -- The entry ends in what the plain part steps through.
    have whole : SRoot.refParam e.root = c.known.root → ts <+: c.known.steps →
        ∃ n x, PlainSteps (ts.take n) ∧ (⟨.refParam e.root, ts.take n⟩ : RPlace T).Stands o.tc val st act x ∧
          Meets x w ∧ (ts.length ≤ n ∨ ¬ x.Outside w) := by
      intro er sub
      obtain ⟨X, sX, enc⟩ := cut_stands (ViewsProof.cut_of_held held target sel ts.length)
      have same : c.known.take ts.length = ⟨.refParam e.root, ts⟩ := by
        unfold RPlace.take
        rw [← er, ← List.prefix_iff_eq_take.mp sub]
      rw [same] at sX
      refine ⟨ts.length, X, ?_, ?_, meets.around enc, .inl (Nat.le_refl _)⟩
      · rw [List.take_length]
        exact fun b hb => plain b (known_steps (sub.subset hb))
      · rw [List.take_length]
        exact sX
    cases c with
    | cover a t s m => exact whole cutOf.1 cutOf.2
    | path P =>
      have er : SRoot.refParam e.root = P.root := cutOf.1
      have sub : ts <+: P.steps ++ us := cutOf.2
      by_cases short : ts.length ≤ P.steps.length
      · exact whole er (List.prefix_of_prefix_length_le sub (List.prefix_append _ _) short)
      · have long : P.steps <+: ts := List.prefix_of_prefix_length_le (List.prefix_append _ _) sub (by omega)
        have low : ¬ z.Outside w := by
          refine side.resolve_left fun none_ => short ?_
          rw [none_, List.append_nil] at sub
          exact sub.length_le
        have eq : ts.take P.steps.length = P.steps := (List.prefix_iff_eq_take.mp long).symm
        refine ⟨P.steps.length, z, ?_, ?_, meets, .inr low⟩
        · rw [eq]
          exact plain
        · rw [eq, er]
          exact ⟨held, sel⟩

end

section
variable {og o : OverlapAt T} {vg v : Valuation} {S s : Store} {ga a : ActId} {tg : Nat × String → Option Sel}
  {callee : Boundary T K} {ch : String → CodePath} {args : List CallArg} {ok : String → Prop}

/-- Where a cover of the callee touches a storage, an access the call shows at
the caller's node touches it too, under the argument passed for the cover's
parameter. -/
theorem Linked.touch {k : Bool} (L : Linked ok og vg S ga tg callee args o v s a ch)
    (named : ∀ e ∈ callee.row, ok e.root) {w : Place}
    (called : ∀ en ∈ callee.row, ∀ paths, callee.argument args en.root = some (.ref paths) →
      ∀ l l', o.resolve ⟨.refParam en.root, en.steps⟩ = some l → og.resolve (ch en.root) = some l' →
      ∃ l'', og.resolve { ch en.root with
        steps := (ch en.root).steps ++ en.steps.map (substStep callee args) } = some l'')
    (lent : ∀ x paths l, callee.argument args x = some (.ref paths) → og.resolve (ch x) = some l →
      PlainSteps l.allSteps)
    (h : CoverTouches k callee o v s a w) :
    ∃ e ∈ callAccesses callee args, (k = true → e.access.write = true) ∧
      (∃ y paths, callee.argument args y = some (.ref paths) ∧ e.access.path.root = (ch y).root) ∧
      PathTouches k og vg S ga tg e.access.path w := by
  cases k with
  | true =>
    obtain ⟨e, he, write, arg, reaches⟩ := L.names named called h
    exact ⟨e, he, fun _ => write, arg, reaches_touches.mp reaches⟩
  | false =>
    obtain ⟨en, he, ts, res, n, X, plain, hX, meets, side⟩ := h
    obtain ⟨_, u, hu, _⟩ := steps_of_stands hX
    obtain ⟨⟨paths, arg⟩, _, selects⟩ := L.passed _ _ en.root u (row_cover he) rfl hu
    obtain ⟨l, u', hl, held, target, sel, pre⟩ := selects (named en he)
    obtain ⟨l', hl'⟩ := called en he paths arg _ _ res hl
    obtain ⟨us, rfl, shapes, nd, go, _⟩ := L.goes (.row en he) (row_cover he) rfl res hu hl held target sel pre hl'
    obtain ⟨X', held', target', sel', pX⟩ := go n X hX
    obtain ⟨e, shown, is⟩ := row_access he arg (L.chosen _ _ arg)
    refine ⟨e, shown, fun no => (by cases no), ⟨en.root, paths, arg, by rw [is]⟩, _, by rw [is]; exact hl',
      l.extend (us.take n), us.drop n, X', ?_, fun m => nd (List.mem_of_mem_drop m), held', target', sel', ?_,
      meets.begins pX, ?_⟩
    · rw [extend_append, List.take_append_drop]
    · rw [extend_steps]
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact lent _ _ _ arg hl b hb
      · exact from_plain (from_take shapes n) plain b hb
    · refine side.imp (fun le => List.drop_eq_nil_of_le ?_) fun low out => low (outside_prefix pX out)
      rw [← from_length shapes]
      exact le

end

/-- At a call whose callee's row names a parameter, the call shows an access
that touches each storage the parameter's argument lies strictly inside of. -/
theorem lent_touches {P : Type} {prog : Prog T K} {r : Realization T P} {pt : P} {gn : String} {k : Nat}
    {gf f : Fn T K} {gb b : BodyView T} {site : CallSite} {val : Valuation} {st : Store} {act : ActId}
    {targets : Nat × String → Option Sel} {ch : String → CodePath} {x : String} {paths : List CodePath} {l : Loc T}
    {y : Sel} {w : Place} (byStep : PathsResolveByStep prog r) (written : f.boundary.NamesNoSummary)
    (at₀ : AtNode prog r pt gn k gf gb) (reached : k ∈ reachableVertices gb) (node : (gb.node k).callSite? = some site)
    (hf : prog.fn? site.callee = some f) (hb : f.body = some b)
    (chosen : ∀ y paths, f.boundary.argument site.args y = some (.ref paths) → ch y ∈ paths)
    (arg : f.boundary.argument site.args x = some (.ref paths)) (named : f.boundary.RowNames x)
    (res : (r.states gn k).resolve (ch x) = some l) (held : l.heldAt (r.states gn k).tc val st act targets = true)
    (target : l.targetHeld (r.states gn k).tc val st act targets = true)
    (sel : l.select (r.states gn k).tc val st act targets = some y) (plain : PlainSteps l.allSteps)
    (inside : Inside y w) :
    ∃ a ∈ nodeContributes prog gb k, a.path.root = (ch x).root ∧
      PathTouches false (r.states gn k) val st act targets a.path w := by
  obtain ⟨en, he, rfl⟩ := named
  have entry := entry_reachable b
  obtain ⟨lc, res₀⟩ := byStep.covers site.callee f b b.entry _ _ hf hb entry (row_cover he) (written.1 en he)
  obtain ⟨ts, rfl, _⟩ := byStep.own site.callee f b b.entry _ _ en.root lc hf hb entry (row_cover he) rfl res₀
  obtain ⟨l', res'⟩ := byStep.called gn gf gb k site f b b.entry paths (ch en.root) en _ l at₀.fn at₀.body reached node
    hf hb entry he arg (chosen _ _ arg) res₀ res
  obtain ⟨l₀, us, resl, rfl, shapes⟩ := byStep.call gn gf gb k site f b b.entry ch _ _ _ en.root ts l' at₀.fn at₀.body
    reached node hf hb entry (.row en he) rfl chosen res₀ res'
  obtain rfl := Option.some.inj (res.symm.trans resl)
  obtain ⟨a, shown, is⟩ := row_access he arg (chosen _ _ arg)
  have nd : .deref ∉ ts := (deref_of (p := ⟨.refParam en.root, ts⟩)).mp (byStep.resolved _ _ _ _ res₀)
  exact ⟨a.access, call_contributes node (boundary_of hf) shown, by rw [is], _, by rw [is]; exact res', l, us, y, rfl,
    from_deref shapes nd, held, target, sel, plain, inside.meets, .inr inside.within⟩

end

end CallProof
end Kernel
