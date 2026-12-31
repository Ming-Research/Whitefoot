module

public import Whitefoot.OwnProofs.RowBinding
public import Whitefoot.OwnProofs.RowOperands

/-!
# A location in a frozen value selects the same after a write [SHARE-1, REF-2]

Nothing writes a frozen value, so a location that leads into one selects the
same in every store that has the frozen values stored handles name and reads the
same at the handle the location enters through: the walk to the handle is the handle's own
location, and every step past it stays in frozen values (`located_kept`).
-/

@[expose] public section


namespace Kernel.FrozenLocations

open Joins RowOperands

section
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {s u : Store} {act : ActId}

omit [DecidableEq Ty] in
/-- A step, its bound and its shape read the store only at the place it steps
from. -/
theorem step_congr {z : Sel} (a : StepR Ty) (h : ∀ q, z = .one q → u.root? q.root = s.root? q.root) :
    selStep tc val u z a = selStep tc val s z a ∧ z.stepBound tc val u a = z.stepBound tc val s a ∧
      z.stepShaped tc val u a = z.stepShaped tc val s a := by
  cases z with
  | one q =>
    have hr : u.root? q.root = s.root? q.root := h q rfl
    have hq : u.get? q = s.get? q := get_congr hr
    have hw : ∀ i, wordAt u q i = wordAt s q i := fun i => by
      unfold wordAt
      rw [get_congr (p := q.below [i]) hr]
    have hd : descriptor u q = descriptor s q := by
      simp only [descriptor, hw]
    cases a <;> simp only [Sel.stepBound, Sel.stepShaped, Sel.len?, Sel.pageBound, Sel.lenShaped, selStep, hw, hd,
      hq, and_self]
  | elems b es => cases a <;> exact ⟨rfl, rfl, rfl⟩

/-- Whether a selection lies in one frozen value, the same in both stores,
where there is one. -/
def Inside (s u : Store) (o : Option Sel) : Prop :=
  ∀ z, o = some z → ∃ x, under (.frozen x) z ∧ u.root? (.frozen x) = s.root? (.frozen x)

omit [DecidableEq Ty] in
/-- The step through a handle enters the value of the object the handle
names. -/
theorem enters_named {z y : Sel} (h : selStep tc val s z (.content : StepR Ty) = some y) :
    ∃ o q, y = .one ⟨.frozen o, []⟩ ∧ HandleIn s q o := by
  cases z with
  | elems => cases h
  | one q =>
    simp only [selStep] at h
    split at h
    · rename_i o held
      exact ⟨o, q, (Option.some.inj h).symm, _, held, by simp [Owned.handles]⟩
    · cases h

/-- The steps from a selection in a frozen value select the same in a store
that has the frozen values handles name, and stay in them. -/
theorem fold_kept (kept : HandlesKept s u) :
    ∀ (steps : List (StepR Ty)) (o : Option Sel), .deref ∉ steps → Inside s u o →
      steps.foldl (fun acc a => acc.bind fun sel => selStep tc val u sel a) o =
        steps.foldl (fun acc a => acc.bind fun sel => selStep tc val s sel a) o ∧
      Inside s u (steps.foldl (fun acc a => acc.bind fun sel => selStep tc val s sel a) o)
  | [], _, _, inside => ⟨rfl, inside⟩
  | a :: rest, o, nd, inside => by
    have hrest : .deref ∉ rest := fun m => nd (List.mem_cons_of_mem _ m)
    have ha : a ≠ .deref := fun e => nd (by rw [← e]; exact List.mem_cons_self)
    have same : (o.bind fun sel => selStep tc val u sel a) = o.bind fun sel => selStep tc val s sel a := by
      cases o with
      | none => rfl
      | some z =>
        obtain ⟨x, hx, root⟩ := inside z rfl
        exact (step_congr a fun q hq => by subst hq; rw [show q.root = .frozen x from hx]; exact root).1
    have next : Inside s u (o.bind fun sel => selStep tc val s sel a) := by
      intro y hy
      obtain ⟨z, hz, step⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨x, hx, root⟩ := inside z hz
      by_cases hc : a = .content
      · subst hc
        obtain ⟨k, q, rfl, held⟩ := enters_named step
        exact ⟨k, rfl, kept q k held⟩
      · exact ⟨x, selStep_under hx ha hc step, root⟩
    simp only [List.foldl_cons]
    rw [same]
    exact fold_kept kept rest _ hrest next

/-- A path past a prefix that selects the same in a frozen value selects the
same, and keeps its bounds where the prefix keeps its own. -/
theorem past {r : SRoot} {front rest : List (StepR Ty)} (nd : .deref ∉ rest) (kept : HandlesKept s u)
    (here : concretize tc val u act ⟨r, front⟩ = concretize tc val s act ⟨r, front⟩)
    (inside : Inside s u (concretize tc val s act ⟨r, front⟩))
    (head : boundedIn (fun q => q.holds tc val u act) (⟨r, front⟩ : RPlace Ty) = true ∧
      shapedAlong tc val u act (⟨r, front⟩ : RPlace Ty) = true)
    (whole : boundedIn (fun q => q.holds tc val s act) (⟨r, front ++ rest⟩ : RPlace Ty) = true ∧
      shapedAlong tc val s act (⟨r, front ++ rest⟩ : RPlace Ty) = true) :
    concretize tc val u act ⟨r, front ++ rest⟩ = concretize tc val s act ⟨r, front ++ rest⟩ ∧
      Inside s u (concretize tc val s act ⟨r, front ++ rest⟩) ∧
      boundedIn (fun q => q.holds tc val u act) (⟨r, front ++ rest⟩ : RPlace Ty) = true ∧
      shapedAlong tc val u act (⟨r, front ++ rest⟩ : RPlace Ty) = true := by
  have split (st : Store) (more : List (StepR Ty)) : concretize tc val st act ⟨r, front ++ more⟩ =
      more.foldl (fun acc a => acc.bind fun sel => selStep tc val st sel a) (concretize tc val st act ⟨r, front⟩) := by
    simp only [concretize, List.foldl_append]
  have walk (more : List (StepR Ty)) (free : .deref ∉ more) :
      concretize tc val u act ⟨r, front ++ more⟩ = concretize tc val s act ⟨r, front ++ more⟩ ∧
        Inside s u (concretize tc val s act ⟨r, front ++ more⟩) := by
    rw [split, split, here]
    exact fold_kept kept more _ free inside
  refine ⟨(walk rest nd).1, (walk rest nd).2, RowBinding.bounds_moved (fun i step atStep => ?_) whole.1 whole.2⟩
  have atStep' : (front ++ rest)[i]? = some step := atStep
  by_cases lt : i < front.length
  · refine .inl ⟨⟨r, front⟩, head.1, head.2, ?_, ?_⟩
    · exact (List.getElem?_append_left lt).symm.trans atStep'
    · simp only [RPlace.take, List.take_append_of_le_length (Nat.le_of_lt lt)]
  · have ge : front.length ≤ i := Nat.le_of_not_lt lt
    have cut : (⟨r, front ++ rest⟩ : RPlace Ty).take i = ⟨r, front ++ rest.take (i - front.length)⟩ := by
      simp only [RPlace.take, List.take_append, List.take_of_length_le ge]
    obtain ⟨eq, inner⟩ := walk (rest.take (i - front.length)) fun m => nd (List.mem_of_mem_take m)
    rw [cut]
    refine .inr ⟨eq, fun z hz => ?_⟩
    obtain ⟨x, hx, root⟩ := inner z hz
    exact (step_congr step fun q hq => by subst hq; rw [show q.root = .frozen x from hx]; exact root).2

omit [DecidableEq Ty] in
/-- A path that holds with one place and no base selects that place. -/
theorem one_of_path {p : RPlace Ty} {q : Place} (h : locHolds tc val s act (.path p) [q] none = true) :
    concretize tc val s act p = some (.one q) := by
  have sel := (Bool.and_eq_true_iff.mp h).1
  unfold locSelects at sel
  cases hc : concretize tc val s act p with
  | none => simp [hc] at sel
  | some z =>
    cases z with
    | one q' =>
      simp only [hc, Sel.matchesCapture, Bool.and_eq_true, beq_iff_eq] at sel
      rw [List.cons.inj sel.1 |>.1]
    | elems b es => simp [hc, Sel.matchesCapture] at sel

omit [DecidableEq Ty] in
/-- The path to the handle keeps its place, so the step through it enters the
same frozen value. -/
theorem entered {r : SRoot} {front : List (StepR Ty)} {q : Place} (kept : HandlesKept s u)
    (before : locHolds tc val s act (.path ⟨r, front⟩) [q] none = true)
    (after : locHolds tc val u act (.path ⟨r, front⟩) [q] none = true) (value : u.get? q = s.get? q) :
    concretize tc val u act ⟨r, front ++ [.content]⟩ = concretize tc val s act ⟨r, front ++ [.content]⟩ ∧
      Inside s u (concretize tc val s act ⟨r, front ++ [(.content : StepR Ty)]⟩) ∧
      boundedIn (fun q => q.holds tc val u act) (⟨r, front ++ [.content]⟩ : RPlace Ty) = true ∧
      shapedAlong tc val u act (⟨r, front ++ [.content]⟩ : RPlace Ty) = true := by
  have one := one_of_path before
  have one' := one_of_path after
  have bounded := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp after).2
  have split (st : Store) : concretize tc val st act ⟨r, front ++ [.content]⟩ =
      (concretize tc val st act ⟨r, front⟩).bind fun sel => selStep tc val st sel (.content : StepR Ty) := by
    simp only [concretize, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine ⟨?_, ?_, RowBinding.bounds_moved (s := u) (fun i step atStep => ?_) ?_ ?_⟩
  · rw [split, split, one, one']
    simp only [Option.bind_some, selStep, value]
  · intro z hz
    rw [split, one] at hz
    obtain ⟨x, q', rfl, held⟩ := enters_named (show selStep tc val s (.one q) (.content : StepR Ty) = some z from hz)
    exact ⟨x, rfl, kept q' x held⟩
  · exact .inr ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  · have old := bounded.1
    simp only [boundedIn, List.all_eq_true, List.mem_range] at old ⊢
    intro i hi
    by_cases lt : i < front.length
    · have at' := old i lt
      simp only [RPlace.take, List.getElem?_append_left lt, List.take_append_of_le_length (Nat.le_of_lt lt)] at at' ⊢
      exact at'
    · have eq : i = front.length := by simp at hi; omega
      subst eq
      simp
  · have old := bounded.2
    change shapedAlong tc val u act ⟨r, front⟩ = true at old
    simp only [shapedAlong, List.all_eq_true, List.mem_range] at old ⊢
    intro i hi
    by_cases lt : i < front.length
    · have at' := old i lt
      simp only [RPlace.take, List.getElem?_append_left lt, List.take_append_of_le_length (Nat.le_of_lt lt)] at at' ⊢
      exact at'
    · have eq : i = front.length := by simp at hi; omega
      subst eq
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      exact Option.all_eq_true _ _ |>.mpr fun _ _ => rfl

/-- A reference location that leads into a frozen value holds the same places in
another store, where that store has the frozen values handles name and the
location starts in one it keeps, or its handle's own location keeps the place it selected and
the place its value. -/
theorem located_kept {l : Loc Ty} {ts : List Place} {base : Option RunBase} (nd : .deref ∉ l.known.steps)
    (kept : HandlesKept s u)
    (holds : locHolds tc val s act l ts base = true)
    (start : (rootSel u act l.known.root = rootSel s act l.known.root ∧ Inside s u (rootSel s act l.known.root)) ∨
      ∃ k q, l.handlePart = some k ∧ locHolds tc val s act k [q] none = true ∧
        locHolds tc val u act k [q] none = true ∧ u.get? q = s.get? q ∧
        ∀ p, p ∈ ts ∨ base.map RunBase.toPlace = some p → q.enters s p = true) :
    locHolds tc val u act l ts base = true := by
  obtain ⟨selects, bounded⟩ := Bool.and_eq_true_iff.mp holds
  have whole := Bool.and_eq_true_iff.mp bounded
  have finish (moved : concretize tc val u act l.known = concretize tc val s act l.known ∧
      Inside s u (concretize tc val s act l.known) ∧
      boundedIn (fun q => q.holds tc val u act) l.known = true ∧ shapedAlong tc val u act l.known = true) :
      locHolds tc val u act l ts base = true := by
    refine Bool.and_eq_true_iff.mpr ⟨selects_moved moved.1 (fun q _ entered => entered.carried (fun p hp => ?_) kept)
      selects, Bool.and_eq_true_iff.mpr moved.2.2⟩
    cases hc : concretize tc val s act l.known with
    | none =>
      rw [hc] at hp
      exact absurd hp ov_reach_none
    | some z =>
      rw [hc] at hp
      obtain ⟨x, hx, same⟩ := moved.2.1 z hc
      have root : p.root = .frozen x := by
        cases z with
        | one a => rw [ov_reach_one.mp hp]; exact hx
        | elems b es =>
          rcases ov_reach_elems.mp hp with mem | ⟨_, eq⟩
          · exact hx.2 p mem
          · rw [eq]; exact hx.1
      rw [root]
      exact same
  have through {front : List (StepR Ty)} {q : Place} (cut : beforeContent l.known.steps = some front)
      (before : locHolds tc val s act (.path ⟨l.known.root, front⟩) [q] none = true)
      (after : locHolds tc val u act (.path ⟨l.known.root, front⟩) [q] none = true) (value : u.get? q = s.get? q) :
      locHolds tc val u act l ts base = true := by
    obtain ⟨rest, eq⟩ := beforeContent_split cut
    have path : l.known = ⟨l.known.root, (front ++ [.content]) ++ rest⟩ := by
      rw [List.append_assoc, List.singleton_append, ← eq]
    obtain ⟨here, inside, head⟩ := entered kept before after value
    have ndr : .deref ∉ rest := fun m => nd (by rw [eq]; simp [m])
    refine finish ?_
    rw [path]
    exact past ndr kept here inside head (by rw [← path]; exact whole)
  rcases start with ⟨root, inside⟩ | ⟨k, q, handle, before, after, value, enters⟩
  · refine finish ?_
    have p := past (tc := tc) (val := val) (act := act) (s := s) (u := u) (r := l.known.root) (front := [])
      (rest := l.known.steps) nd kept root inside ⟨rfl, rfl⟩ whole
    exact p
  · cases l with
    | path p =>
      obtain ⟨front, cut, rfl⟩ := Option.map_eq_some_iff.mp (show (beforeContent p.steps).map _ = some k from handle)
      exact through cut before after value
    | cover a t suf crossed =>
      cases cut : beforeContent a.steps with
      | some front =>
        simp only [Loc.handlePart, cut, Option.some.injEq] at handle
        subst handle
        exact through cut before after value
      | none =>
        have known : ∃ t' suf' crossed', k = .cover a t' suf' crossed' := by
          simp only [Loc.handlePart, cut] at handle
          split at handle
          · exact ⟨_, _, _, (Option.some.inj handle).symm⟩
          · obtain ⟨front, _, rfl⟩ := Option.map_eq_some_iff.mp handle
            exact ⟨_, _, _, rfl⟩
        obtain ⟨t', suf', crossed', rfl⟩ := known
        obtain ⟨chosen, bounds⟩ := Bool.and_eq_true_iff.mp after
        have cover := (cover_iff.mp chosen).1 q (List.mem_singleton_self q)
        have reach : ∀ p, p ∈ ts ∨ base.map RunBase.toPlace = some p →
            EnteredO u (concretize tc val u act a) p := by
          intro p hp
          have there : EnteredFrom u q p := entered_iff.mp (enters_kept value kept (enters p hp))
          rcases cover with above | ⟨r, hr, inner⟩
          · obtain ⟨r, hr, le⟩ := above.reach
            exact ⟨r, hr, there.above le⟩
          · exact ⟨r, hr, inner.trans there⟩
        refine Bool.and_eq_true_iff.mpr ⟨cover_iff.mpr ⟨fun p hp => .inr (reach p (.inl hp)), fun b hb =>
          .inl (.inr (reach b (.inr (by rw [hb]; rfl))))⟩, bounds⟩

end
end Kernel.FrozenLocations
