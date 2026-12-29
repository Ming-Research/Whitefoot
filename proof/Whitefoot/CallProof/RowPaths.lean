import Whitefoot.CallProof.RowHits
import Whitefoot.CallProof.Climb
import Whitefoot.CallProof.RowComposes

/-!
# The cuts of the paths a row and a call name [EFF-2, REF-1]

What the reading of a program (`PathsResolveByStep`) gives of a path's cuts:
each cut of an entry of a function's row resolves to a beginning of what the
entry resolves to (`EntryAt`), and each cut of the path a call puts for it to
the argument's location with a beginning of the entry's steps (`path_cuts`).
`entry_named` gives the entry that a path contributed by a node lies under.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the statements of `RowCover.lean`.
-/

namespace Kernel
namespace CallProof

open Joins RowComparison RowOperands StrandLocal

/-! ## Selections -/

section
variable {T : Type} {tc : TypeCells T} {val : Valuation} {s S : Store} {d : Place}

theorem reach_root {x : Sel} {ok : Root → Prop} (h : x.RootsIn ok) {z : Place} (hz : z ∈ x.reach) : ok z.root := by
  cases x with
  | one p => exact h.1 z hz
  | elems b es =>
    simp only [Sel.reach] at hz
    split at hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact h.1 z hz
      · rw [List.mem_singleton.mp hz]
        exact h.2 b rfl
    · exact h.1 z hz

theorem prefix_roots {x y : Sel} {ok : Root → Prop} (pre : x.IsPrefix y) (h : y.RootsIn ok) : x.RootsIn ok := by
  cases x with
  | one p =>
    cases y with
    | one q =>
      obtain rfl : p = q := pre
      exact h
    | elems => exact pre.elim
  | elems b es =>
    cases y with
    | one => exact pre.elim
    | elems b' es' =>
      obtain ⟨rfl, sub, _⟩ := pre
      exact ⟨fun p hp => h.1 p (sub.subset hp), h.2⟩

/-- A walk reads the stores only at the places it steps from. -/
theorem fold_same (h : ∀ R, s.root? R = S.root? R) (o : Option Sel) (ss : List (StepR T)) :
    ss.foldl (ovStep tc val s) o = ss.foldl (ovStep tc val S) o := by
  induction ss generalizing o with
  | nil => rfl
  | cons a ss ih =>
    have one : ovStep tc val s o a = ovStep tc val S o a := by
      cases o with
      | none => rfl
      | some z => exact sel_store (s := s) (S := S) a fun q _ => h q.root
    rw [List.foldl_cons, List.foldl_cons, one]
    exact ih _

theorem root_same (h : ∀ R, s.root? R = S.root? R) (act : ActId) (R : SRoot) : rootSel s act R = rootSel S act R := by
  cases R <;> simp only [rootSel, h]

variable [DecidableEq T]

theorem select_same (h : ∀ R, s.root? R = S.root? R) (act : ActId) (targets : Nat × String → Option Sel) (l : Loc T) :
    l.select tc val s act targets = l.select tc val S act targets := by
  cases l with
  | path p =>
    show p.steps.foldl (ovStep tc val s) (rootSel s act p.root) = p.steps.foldl (ovStep tc val S) (rootSel S act p.root)
    rw [root_same h, fold_same h]
  | cover a t suffix measured => exact fold_same h _ suffix

omit [DecidableEq T] in
theorem fold_roots {ok : Root → Prop} {ss : List (StepR T)} {z y : Sel} (hz : z.RootsIn ok) (nd : .deref ∉ ss)
    (h : ss.foldl (ovStep tc val s) (some z) = some y)
    (closed : .content ∈ ss → ClosedUnderHandles s ok) : y.RootsIn ok := by
  induction ss generalizing z with
  | nil =>
    obtain rfl := Option.some.inj h
    exact hz
  | cons a ss ih =>
    have h : ss.foldl (ovStep tc val s) (selStep tc val s z a) = some y := h
    cases first : selStep tc val s z a with
    | none =>
      rw [first, walk_sees.foldl_none] at h
      cases h
    | some x =>
      rw [first] at h
      exact ih (step_roots_of hz (fun e => nd (e ▸ List.mem_cons_self)) first
        fun eq => closed (eq ▸ List.mem_cons_self))
        (fun mem => nd (List.mem_cons_of_mem _ mem)) h fun mem => closed (List.mem_cons_of_mem _ mem)

omit [DecidableEq T] in
theorem deref_during {ss : List (StepR T)} (nd : .deref ∉ ss) : .deref ∉ stepsDuringCall ss := by
  rcases during_cases ss with ⟨_, e⟩ | ⟨as, b, eq, e⟩
  · rw [e]
    exact List.not_mem_nil
  · rw [e]
    intro mem
    refine nd ?_
    rw [eq]
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ mem
    · refine List.mem_append_right _ (List.mem_singleton.mpr ?_)
      have mem := List.mem_singleton.mp mem
      cases b <;> first
        | rfl
        | cases mem

/-- A path that selects a place over `d` starts at a selection whose roots hold
that of `d`. -/
theorem hit_root (nf : d.root.isFrozen = false) {act : ActId} {targets : Nat × String → Option Sel} {write : Bool} {R : SRoot} {ss : List (StepR T)}
    (nd : .deref ∉ ss) (h : Hit tc val s act targets write d (.path ⟨R, ss⟩)) :
    ∃ u, rootSel s act R = some u ∧ ∀ ok : Root → Prop, u.RootsIn ok → ok d.root := by
  obtain ⟨y, hy, hit⟩ := h
  have hy : ss.foldl (ovStep tc val s) (rootSel s act R) = some y := hy
  cases start : rootSel s act R with
  | none =>
    rw [start, walk_sees.foldl_none] at hy
    cases hy
  | some u =>
    rw [start] at hy
    refine ⟨u, rfl, fun ok hu => ?_⟩
    have nc := no_cross nf nd hy (over_accessed hit)
    obtain ⟨z, hz, cov⟩ := over_accessed hit
    rw [covers_root cov]
    exact reach_root (fold_roots hu nd hy fun mem => (nc mem).elim) hz

omit [DecidableEq T] in
/-- What a cut that resolves to a path reaches starts where the path does. -/
theorem reached_path {o : OverlapAt T} {write : Bool} {a : CodePath} {R : SRoot} {ss : List (StepR T)} {l : Loc T}
    (res : o.resolve a = some (.path ⟨R, ss⟩)) (nd : .deref ∉ ss) (mem : l ∈ o.reached write a) :
    ∃ ss', l = .path ⟨R, ss'⟩ ∧ .deref ∉ ss' := by
  unfold OverlapAt.reached at mem
  rw [res] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨ss, rfl, nd⟩
  · cases write with
    | true => cases mem
    | false =>
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
      obtain ⟨k, x, m, _, _, rfl⟩ := ViewsProof.mem_positionSteps.mp hs
      refine ⟨_, rfl, fun mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact nd (List.mem_of_mem_take mem)
      · cases List.mem_singleton.mp mem

/-! ## A cover carried to less -/

theorem accessed_less {x : Sel} {v w : Bool} (write : w = true → v = true) {z : Place} (h : z ∈ x.accessed v) :
    z ∈ x.accessed w := by
  cases w with
  | true =>
    obtain rfl := write rfl
    exact h
  | false =>
    cases v with
    | false => exact h
    | true => exact Sel.places_reach h

omit [DecidableEq T] in
theorem reached_less {o : OverlapAt T} {v w : Bool} (write : w = true → v = true) {a : CodePath} {l : Loc T}
    (h : l ∈ o.reached v a) : l ∈ o.reached w a := by
  cases w with
  | true =>
    obtain rfl := write rfl
    exact h
  | false =>
    cases v with
    | false => exact h
    | true =>
      unfold OverlapAt.reached at h ⊢
      split at h
      · obtain rfl := List.mem_singleton.mp h
        exact List.mem_cons_self
      · cases h

/-- What covers a write's place covers each place in it, for a read too. -/
theorem covers_less {o : OverlapAt T} {act : ActId} {targets : Nat × String → Option Sel} {v w : Bool} {a : CodePath}
    {q : Place} (write : w = true → v = true) (cov : q.covers d = true) (h : o.CoversDuring val s act targets v a q) :
    o.CoversDuring val s act targets w a d := by
  intro n le
  obtain ⟨l, mem, x, sel, z, hz, over⟩ := h n le
  exact ⟨l, reached_less write mem, x, sel, z, accessed_less write hz, ov_covers_trans over cov⟩

end

/-! ## Two stores that hold the same at the roots a location reaches -/

section
variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation} {E S : Store} {d : Place} {o : OverlapAt T}
  {write : Bool}

omit [DecidableEq T] in
theorem same_storage {Tch : Place → Prop} {q : Place} (a : StepR T) (h : E.root? q.root = S.root? q.root) :
    StorageAlike tc E S Tch q a := by
  have hq : E.get? q = S.get? q := get_congr h
  have hw : ∀ i, wordAt E q i = wordAt S q i := fun i => by
    unfold wordAt
    rw [get_congr (p := q.below [i]) h]
  have hd : descriptor E q = descriptor S q := by
    simp only [descriptor, hw]
  exact ⟨fun _ _ len _ _ here => ⟨len, hd.trans here, fun o ge lt => by omega⟩,
    fun k t ps here => ⟨k, t, ps, hq.trans here⟩, fun _ _ v _ here => ⟨v, hq.trans here, fun _ => rfl⟩⟩

omit [DecidableEq T] in
theorem same_steps {Tch : Place → Prop} {ok : Root → Prop} (closed : ClosedUnderHandles S ok) (same : ∀ R, ok R → E.root? R = S.root? R)
    {start : Option Sel} (roots : ∀ x, start = some x → x.RootsIn ok) {ss : List (StepR T)} (plain : .deref ∉ ss)
    (part : ∀ s ∈ ss.dropLast, ∀ t w, s ≠ .part t w) : StepsAlike tc val E S Tch start ss := by
  refine ⟨plain, part, fun k step w _ sel => .inr (same_storage step (same _ ?_))⟩
  cases start with
  | none =>
    rw [walk_sees.foldl_none] at sel
    cases sel
  | some x =>
    exact (fold_roots (roots x rfl) (fun mem => plain (List.mem_of_mem_take mem)) sel fun _ => closed).1 w List.mem_cons_self

theorem last_left {α : Type} {as bs : List α} {s : α} (h : s ∈ as.dropLast) : s ∈ (as ++ bs).dropLast := by
  cases bs with
  | nil => rwa [List.append_nil]
  | cons b bs =>
    rw [List.dropLast_append_of_ne_nil (by simp)]
    exact List.mem_append_left _ ((List.dropLast_sublist as).subset h)

theorem last_right {α : Type} {as bs : List α} {s : α} (h : s ∈ bs.dropLast) : s ∈ (as ++ bs).dropLast := by
  cases bs with
  | nil => cases h
  | cons b bs =>
    rw [List.dropLast_append_of_ne_nil (by simp)]
    exact List.mem_append_right _ h

omit [DecidableEq T] in
/-- The steps of a location's known prefix are steps of the location, and those
before the last of them are none of its last. -/
theorem prefix_steps (l : Loc T) : (∀ s ∈ l.known.steps, s ∈ l.allSteps) ∧
    ∀ s ∈ l.known.steps.dropLast, s ∈ l.allSteps.dropLast := by
  cases l with
  | path p => exact ⟨fun _ h => h, fun _ h => h⟩
  | cover k t s m => exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => last_left h⟩

omit [DecidableEq T] in
theorem same_alike {Tch : Place → Prop} {ok : Root → Prop} {act : ActId} {targets : Nat × String → Option Sel} {l : Loc T}
    (closed : ClosedUnderHandles S ok) (same : ∀ R, ok R → E.root? R = S.root? R) (root : rootSel E act l.known.root = rootSel S act l.known.root)
    (plain : .deref ∉ l.allSteps) (part : ∀ s ∈ l.allSteps.dropLast, ∀ t w, s ≠ .part t w)
    (roots : ∀ x, rootSel S act l.known.root = some x → x.RootsIn ok)
    (cover : ∀ k t s m x, l = .cover k t s m → targets t = some x → x.RootsIn ok) :
    LocAlike tc val E S Tch act targets l := by
  obtain ⟨all, last⟩ := prefix_steps l
  refine ⟨root, same_steps closed same roots (fun mem => plain (all _ mem)) fun s hs => part s (last s hs), ?_⟩
  rintro k t s m rfl
  exact same_steps closed same (fun x hx => cover k t s m x rfl hx) (fun mem => plain (List.mem_append_right _ mem))
    fun s hs => part s (last_right hs)

theorem up_to_cut {m n : Nat} (a : CodePath) (le : m ≤ n) : (a.upTo n).upTo m = a.upTo m := by
  show (⟨a.root, (a.steps.take n).take m⟩ : CodePath) = ⟨a.root, a.steps.take m⟩
  rw [List.take_take, Nat.min_eq_left le]

/-- What each cut of a path covers, each cut of a shorter one does. -/
theorem covers_cut {act : ActId} {targets : Nat × String → Option Sel} {p : CodePath}
    (h : o.CoversDuring val S act targets write p d) (n : Nat) : o.CoversDuring val S act targets write (p.upTo n) d := by
  intro m le
  have le : m ≤ (p.steps.take n).length := le
  rw [List.length_take] at le
  rw [up_to_cut p (by omega)]
  exact h m (by omega)

theorem covers_same {act : ActId} {targets : Nat × String → Option Sel} {p : CodePath}
    (same : ∀ R, S.root? R = E.root? R) (h : o.CoversDuring val S act targets write p d) :
    o.CoversDuring val E act targets write p d := by
  intro n le
  obtain ⟨l, mem, x, sel, hit⟩ := h n le
  exact ⟨l, mem, x, (select_same same act targets l.duringCall).symm.trans sel, hit⟩

omit [DecidableEq T] in
/-- What a path reaches starts where the path's location does. -/
theorem reached_root {p : CodePath} {l l' : Loc T} (res : o.resolve p = some l') (h : l ∈ o.reached write p) :
    l.root = l'.known.root := by
  unfold OverlapAt.reached at h
  rw [res] at h
  rcases List.mem_cons.mp h with rfl | h
  · cases l <;> rfl
  · cases write with
    | true => cases h
    | false =>
      cases l' with
      | path q =>
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        rfl
      | cover k t ss m =>
        rcases List.mem_append.mp h with h | h <;> (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl)

omit [DecidableEq T] in
theorem reached_resolves {p : CodePath} {l : Loc T} (h : l ∈ o.reached write p) : ∃ l', o.resolve p = some l' := by
  unfold OverlapAt.reached at h
  cases res : o.resolve p with
  | none =>
    rw [res] at h
    cases h
  | some l' => exact ⟨l', rfl⟩

end

/-! ## Cuts -/

section
variable {T K P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] {prog : Prog T K} {r : Realization T P}

omit [DecidableEq T] [TypeSys T] in
theorem extend_cut {l : Loc T} {us vs : List (StepR T)} (h : (l.extend vs).CutOf (l.extend us)) : vs <+: us := by
  cases l with
  | path p => exact (List.prefix_append_right_inj _).mp h.2
  | cover a t suffix measured => exact (List.prefix_append_right_inj _).mp h.2.2

/-- Each cut of steps appended to a path resolves to the path's location with a
beginning of what the steps resolve to. -/
theorem path_cuts (paths : PathsResolveByStep prog r) {fn : String} {i : Nat} {p : CodePath} {ss : List RStep}
    {l l' : Loc T} (plain : ss.any RStep.isBelow = false) (hp : (r.states fn i).resolve p = some l)
    (h : (r.states fn i).resolve ⟨p.root, p.steps ++ ss⟩ = some l') :
    ∃ us, l' = l.extend us ∧ us.length = ss.length ∧
      ∀ m, (r.states fn i).resolve ⟨p.root, p.steps ++ ss.take m⟩ = some (l.extend (us.take m)) := by
  obtain ⟨l₁, us, res₁, eq, len⟩ := paths.appended fn i p ss l' plain h
  obtain rfl := Option.some.inj (hp.symm.trans res₁)
  refine ⟨us, eq, len, fun m => ?_⟩
  obtain ⟨l₂, res₂, cut⟩ := paths.cut fn i ⟨p.root, p.steps ++ ss⟩ (p.steps.length + m) l' h
  have path : (p.steps ++ ss).take (p.steps.length + m) = p.steps ++ ss.take m := by
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have res₂ : (r.states fn i).resolve ⟨p.root, p.steps ++ ss.take m⟩ = some l₂ := by
    rw [← path]
    exact res₂
  have less : (ss.take m).any RStep.isBelow = false := by
    rw [Bool.eq_false_iff] at plain ⊢
    intro some_
    obtain ⟨x, hx, is⟩ := List.any_eq_true.mp some_
    exact plain (List.any_eq_true.mpr ⟨x, List.mem_of_mem_take hx, is⟩)
  obtain ⟨l₃, vs, res₃, eq₃, len₃⟩ := paths.appended fn i p (ss.take m) l₂ less res₂
  obtain rfl := Option.some.inj (hp.symm.trans res₃)
  rw [res₂, eq₃]
  rw [eq₃, eq] at cut
  have pre := List.prefix_iff_eq_take.mp (extend_cut cut)
  rw [pre, len₃, List.length_take, ← len, List.take_eq_take_min (i := m)]

/-- The entry `e` of a function's row resolves, each cut of it to `k₀` steps
and one for each of its own, to a beginning of `ts`. -/
structure EntryAt (o : OverlapAt T) (e : Entry) (ts : List (StepR T)) (k₀ : Nat) : Prop where
  cuts : ∀ m, o.resolve ⟨.refParam e.root, e.steps.take m⟩ = some (.path ⟨.refParam e.root, ts.take (k₀ + m)⟩)
  length : ts.length = k₀ + e.steps.length
  plain : .deref ∉ ts
  part : ∀ s ∈ ts.dropLast, ∀ t w, s ≠ .part t w

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem EntryAt.whole {o : OverlapAt T} {e : Entry} {ts : List (StepR T)} {k₀ : Nat} (h : EntryAt o e ts k₀) :
    o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩) := by
  have all := h.cuts e.steps.length
  rwa [List.take_length, ← h.length, List.take_length] at all

variable {pt : P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}

theorem entry_at (paths : PathsResolveByStep prog r) (parts : PartsEndPaths prog r)
    (unnamed : f.boundary.NamesNoSummary) (at_ : AtNode prog r pt fn i f b) (reached : i ∈ reachableVertices b)
    {e : Entry} (he : e ∈ f.boundary.row) : ∃ ts k₀, EntryAt (r.states fn i) e ts k₀ := by
  have cover := row_cover he
  have plain := unnamed.1 e he
  obtain ⟨l, res⟩ := paths.covers fn f b i _ _ at_.fn at_.body reached cover plain
  obtain ⟨ts, rfl, _⟩ := paths.own fn f b i _ _ e.root l at_.fn at_.body reached cover rfl res
  obtain ⟨l₀, res₀, cut⟩ := paths.cut fn i ⟨.refParam e.root, e.steps⟩ 0 _ res
  have res₀ : (r.states fn i).resolve ⟨.refParam e.root, []⟩ = some l₀ := res₀
  cases l₀ with
  | cover => exact cut.elim
  | path p =>
    obtain ⟨R, ts₀⟩ := p
    obtain rfl : R = .refParam e.root := cut.1
    obtain ⟨us, eq, len, cuts⟩ := path_cuts paths (p := ⟨.refParam e.root, []⟩) (ss := e.steps) plain res₀ res
    obtain rfl : ts = ts₀ ++ us := congrArg RPlace.steps (Loc.path.inj eq)
    obtain ⟨nd, part⟩ := parts fn f b i _ _ at_.fn at_.body (.inl ⟨e, he, rfl⟩) res
    refine ⟨ts₀ ++ us, ts₀.length, fun m => ?_, by rw [List.length_append, len], nd, part⟩
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact cuts m

omit [DecidableEq T] in
theorem prefix_anchor : ∀ {es ss : List RStep}, es <+: ss → es.any RStep.isBelow = false →
    es.length ≤ (anchorSteps ss).length
  | [], _, _, _ => Nat.zero_le _
  | e :: es, [], h, _ => absurd (List.prefix_nil.mp h) (List.cons_ne_nil _ _)
  | e :: es, s :: ss, h, no => by
    obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.mp h
    rw [List.any_cons, Bool.or_eq_false_iff] at no
    unfold anchorSteps
    rw [List.takeWhile_cons, ite_eq_left (by rw [no.1]; rfl)]
    exact Nat.succ_le_succ (prefix_anchor h' no.2)

/-- A path that a node contributes at a reference parameter goes on from an entry
of its function's row, a written one from a `writes` entry. -/
theorem entry_named (accepted : Accepted prog r.states) (unnamed : f.boundary.NamesNoSummary)
    (at_ : AtNode prog r pt fn i f b) (bound : i < b.nodes.length) {x : PathAccess} (mem : x ∈ nodeContributes prog b i)
    {y : String} (root : x.path.root = .refParam y) :
    ∃ e ∈ f.boundary.row, (x.write = true → e.cat = .writes) ∧ ∀ n ≤ e.steps.length,
      n ≤ (anchorSteps x.path.steps).length ∧ n ≤ x.path.steps.length ∧
        (⟨.refParam e.root, e.steps.take n⟩ : CodePath) = x.path.upTo n := by
  obtain ⟨e, he, rfl, pre, write⟩ := stated_by_row (accepted_row accepted at_.fn at_.body) bound mem root
  have pre := pre.trans (ViewsProof.staticPrefix_prefix _ _)
  refine ⟨e, he, write, fun n le => ⟨Nat.le_trans le (prefix_anchor pre (unnamed.1 e he)),
    Nat.le_trans le pre.length_le, ?_⟩⟩
  unfold CodePath.upTo
  rw [root]
  congr 1
  rw [List.prefix_iff_eq_take.mp pre, List.take_take, Nat.min_eq_left le]

end
end CallProof
end Kernel
