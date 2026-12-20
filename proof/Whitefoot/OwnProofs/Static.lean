import Whitefoot.OwnProofs.Common
import Whitefoot.OwnProofs.Joins

/-!
# Part L4, block C (#916): the static procedures terminate

The proofs of `HeaderSummaryConverges`, `ReleaseTraversalTerminates` and
`NodropNeverReleased`, each a theorem of namespace `Kernel` whose type is the
statement, listed in `Whitefoot/theorems.txt` under this file. They are facts
of the analysis and of the release's type traversal, and read no other block's
statement. `research/investigations/spec-redesign/LEAN-L4.md` gives the blocks
and what each may take as a premise.
-/

namespace Kernel
namespace Static

variable {Ty : Type}

/-- The bounds in the checker add the entries of a list from left to right. -/
theorem add_sum (xs : List Nat) (a : Nat) : xs.foldl (· + ·) a = a + xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.sum_cons, Nat.add_assoc]

/-! ## The type graph of a release -/

section
variable [DecidableEq Ty] (tc : TypeCells Ty)

/-- Only unread types can still put their children on the worklist. -/
def pending (seen univ : List Ty) :=
  (univ.map fun t => if t ∈ seen then 0 else (ownedPartTypes tc t).length).sum

theorem pending_step (seen : List Ty) (t : Ty) (fresh : t ∉ seen) (us : List Ty) :
    pending tc (seen ++ [t]) us + (if t ∈ us then (ownedPartTypes tc t).length else 0)
      ≤ pending tc seen us := by
  induction us with
  | nil => simp [pending]
  | cons u us ih =>
    by_cases eq : t = u
    · subst u
      simp only [pending, List.map_cons, List.sum_cons, List.mem_append, List.mem_singleton,
        List.mem_cons, fresh, or_true, true_or, if_true, if_false] at *
      split at ih <;> omega
    · simp only [pending, List.map_cons, List.sum_cons, List.mem_append, List.mem_singleton,
        List.mem_cons, eq, Ne.symm eq, false_or, or_false] at *
      omega

def ClosedUpTo (seen todo : List Ty) : Prop :=
  ∀ u ∈ seen, ∀ v ∈ ownedPartTypes tc u, v ∈ seen ∨ v ∈ todo

theorem traverse (us : List Ty) (closed : ∀ u ∈ us, ∀ v ∈ ownedPartTypes tc u, v ∈ us)
    (n : Nat) (todo seen : List Ty) (inside : todo ⊆ us) (once : seen.Nodup)
    (front : ClosedUpTo tc seen todo) (fuel : todo.length + pending tc seen us ≤ n) :
    let out := typeTraversal tc n todo seen
    out.Nodup ∧ seen ⊆ out ∧ todo ⊆ out ∧ ClosedUpTo tc out [] := by
  induction n generalizing todo seen with
  | zero =>
    have he : todo = [] := List.length_eq_zero_iff.mp (by omega)
    subst todo
    exact ⟨once, List.Subset.refl _, List.nil_subset _, front⟩
  | succ n ih =>
    cases todo with
    | nil => exact ⟨once, List.Subset.refl _, List.nil_subset _, front⟩
    | cons t ts =>
      rw [typeTraversal]
      have ht := List.cons_subset.mp inside
      simp only [List.length_cons] at fuel
      split
      · rename_i old
        have hm := List.contains_iff_mem.mp old
        have f : ClosedUpTo tc seen ts := by
          intro u hu v hv
          rcases front u hu v hv with h | h
          · exact .inl h
          rcases List.mem_cons.mp h with rfl | h
          · exact .inl hm
          · exact .inr h
        obtain ⟨d, a, b, c⟩ := ih ts seen ht.2 once f (by omega)
        exact ⟨d, a, List.cons_subset.mpr ⟨a hm, b⟩, c⟩
      · rename_i fresh
        have hn : t ∉ seen := fun h => fresh (List.contains_iff_mem.mpr h)
        have dec := pending_step tc seen t hn us
        rw [if_pos ht.1] at dec
        have f : ClosedUpTo tc (seen ++ [t]) (ts ++ ownedPartTypes tc t) := by
          intro u hu v hv
          simp only [List.mem_append, List.mem_singleton] at hu ⊢
          rcases hu with hu | rfl
          · have h := front u hu v hv
            simp only [List.mem_cons] at h
            exact h.elim (fun w => .inl (.inl w))
              (fun w => w.elim (fun e => .inl (.inr e)) (fun m => .inr (.inl m)))
          · exact .inr (.inr hv)
        have sub : ts ++ ownedPartTypes tc t ⊆ us := by
          intro v hv
          exact (List.mem_append.mp hv).elim (fun h => ht.2 h) (closed t ht.1 v)
        obtain ⟨d, a, b, c⟩ := ih _ _ sub (by simp [List.nodup_append, once, hn, List.disjoint_left])
          f (by rw [List.length_append]; omega)
        exact ⟨d, fun _ h => a (List.mem_append_left _ h),
          List.cons_subset.mpr ⟨a (by simp), fun _ h => b (List.mem_append_left _ h)⟩, c⟩

end
end Static

theorem releaseTraversalTerminates : ReleaseTraversalTerminates := by
  intro Ty inst tc us t ht closed
  have fuel : [t].length + Static.pending tc [] us ≤ traversalFuel tc us := by
    simp [Static.pending, traversalFuel, Static.add_sum]
    <;> omega
  obtain ⟨d, _, sub, f⟩ := Static.traverse tc us closed _ [t] [] (by simpa using ht) (by simp)
    (by simp [Static.ClosedUpTo]) fuel
  exact ⟨d, sub List.mem_cons_self, fun u hu v hv => (f u hu v hv).resolve_right (by simp)⟩

namespace Static

/-! ## Releases recorded at an accepted node -/

variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty}
  {p : RPlace Ty} {lt : Loc Ty × Ty}

omit [DecidableEq Ty] in
theorem other_field {fs : List Ty} {i k : Nat} {w : Ty} (ne : k ≠ i)
    (hw : fs[k]? = some w) : w ∈ others fs i := by
  apply List.mem_append.mpr
  by_cases h : k < i
  · exact .inl (List.mem_of_getElem? (i := k) (by simpa [List.getElem?_take, h] using hw))
  · refine .inr (List.mem_of_getElem? (i := k - (i + 1)) ?_)
    rw [List.getElem?_drop, show i + 1 + (k - (i + 1)) = k by omega, hw]

omit [DecidableEq Ty] in
/-- The release list interleaves siblings with the nested walk, while
`leftBehind` groups all siblings of a level together. -/
theorem sibling_type (c : Ctx Ty) (x : String) (t : Ty) (pre ss : List (StepR Ty))
    (hm : lt ∈ siblingReleases.go c x t pre ss) : lt.2 ∈ leftBehind c.tc t ss := by
  induction ss generalizing t pre with
  | nil => simp [siblingReleases.go] at hm
  | cons s ss ih =>
    have deeper (w : Ty) := ih w (pre ++ [s])
    cases hw : stepTy c.tc t s <;> cases s <;>
      simp only [siblingReleases.go, leftBehind, hw, mem_sibling_walk, List.mem_append,
        List.not_mem_nil, false_or] at hm ⊢
    all_goals try contradiction
    all_goals try exact deeper _ hm
    all_goals try
      rcases hm with hm | hm
      · apply Or.inl
      · exact .inr (deeper _ hm)
    all_goals
      obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hm
      split at hk
      · contradiction
      rename_i ne
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hk
      exact other_field (by simpa using ne) hw

def SafeRelease (c : Ctx Ty) (ls : List (Leaf Ty)) (lt : Loc Ty × Ty) : Prop :=
  c.tc.declaredNodrop lt.2 = false ∧
    (c.tc.drop lt.2 = true ∨ ∃ p, Leaf.use p .move ∈ ls ∧ (siblingReleases c p).getLast? = some lt)

theorem of_drop {ls : List (Leaf Ty)} (hd : c.tc.drop lt.2 = true) : SafeRelease c ls lt := by
  refine ⟨?_, .inl hd⟩
  cases he : c.tc.declaredNodrop lt.2 with
  | false => rfl
  | true => exact absurd hd (by rw [c.tc.declaredNodrop_excludes_drop _ he]; decide)

theorem siblings {ls : List (Leaf Ty)} (use : Leaf.use p .move ∈ ls)
    (ok : consumeRejection c p = none) (hm : lt ∈ siblingReleases c p) : SafeRelease c ls lt := by
  unfold siblingReleases at hm
  split at hm
  · rename_i x _ root hr
    split at hm
    · contradiction
    rename_i nonempty
    split at hm
    · rename_i t m decl
      rcases List.mem_append.mp hm with hm | hm
      · apply of_drop
        have h := sibling_type c x t [] p.steps hm
        simp only [consumeRejection, root, decl] at ok
        split at ok <;> try contradiction
        split at ok <;> try contradiction
        split at ok <;> try contradiction
        split at ok <;> try contradiction
        exact List.all_eq_true.mp (by assumption : (leftBehind c.tc t p.steps).all c.tc.drop = true) _ h
      · rw [List.mem_singleton.mp hm]
        refine ⟨consumeRejection_noDeclaredNodrop c p root decl (by simpa using nonempty) ok,
          .inr ⟨p, use, ?_⟩⟩
        simp [siblingReleases, root, hr, decl, nonempty]
    · contradiction
  · contradiction

abbrev Acc (Ty : Type) := AState Ty × List OwnRejection

omit [DecidableEq Ty] in
theorem clean_fold {α : Type} (f : Acc Ty → α → Acc Ty) (P : α → Prop)
    (step : ∀ z x, (f z x).2 = [] → z.2 = [] ∧ P x)
    (xs : List α) (z : Acc Ty) (h : (xs.foldl f z).2 = []) :
    z.2 = [] ∧ ∀ x ∈ xs, P x := by
  induction xs generalizing z with
  | nil => exact ⟨h, by simp⟩
  | cons x xs ih =>
    obtain ⟨hz, rest⟩ := ih (f z x) h
    obtain ⟨hz', hx⟩ := step _ _ hz
    exact ⟨hz', by simpa using And.intro hx rest⟩

def Checked (c : Ctx Ty) (l : Leaf Ty) := ∀ p, l = .use p .move → consumeRejection c p = none

theorem checked_leaf {l : Leaf Ty} (h : (useLeaf c a l).2 = []) : Checked c l := by
  intro p he
  subst l
  simp only [useLeaf] at h
  split at h
  · contradiction
  split at h <;> first | contradiction | assumption

def leafStep (c : Ctx Ty) (z : Acc Ty) (l : Leaf Ty) : Acc Ty :=
  ((useLeaf c z.1 l).1, z.2 ++ (useLeaf c z.1 l).2)

theorem checked_leaves {ls : List (Leaf Ty)} (h : (useLeaves c a ls).2 = []) :
    ∀ l ∈ ls, Checked c l := by
  refine (clean_fold (leafStep c) (Checked c) ?_ ls (a, []) h).2
  intro z l ok
  have hs := List.append_eq_nil_iff.mp ok
  exact ⟨hs.1, checked_leaf hs.2⟩

def argStep (c : Ctx Ty) (z : Acc Ty) : Arg Ty → Acc Ty
  | .own l => leafStep c z l
  | .ref q => (z.1, z.2 ++ (formationRejection c z.1 q).toList)

theorem checked_args {args : List (Arg Ty)} {ws : List (RPlace Ty)} {d : Option String}
    (h : (callStep c a args ws d).2 = []) :
    ∀ l, Arg.own l ∈ args → Checked c l := by
  have ok : (args.foldl (argStep c) (a, [])).2 = [] := by
    unfold callStep at h
    cases d <;> exact (List.append_eq_nil_iff.mp h).1
  have each := clean_fold (argStep c) (fun x => ∀ l, x = .own l → Checked c l)
    (by
      intro z x hx
      cases x with
      | own l =>
        have hs := List.append_eq_nil_iff.mp hx
        exact ⟨hs.1, by simpa using (checked_leaf hs.2 : Checked c l)⟩
      | ref q => exact ⟨(List.append_eq_nil_iff.mp hx).1, by simp⟩) args (a, []) ok
  exact fun l hl => each.2 _ hl l rfl

theorem checked_siblings {ls : List (Leaf Ty)} {l : Leaf Ty}
    (hl : l ∈ ls) (ok : Checked c l) (hm : lt ∈ leafSiblings c l) : SafeRelease c ls lt := by
  cases l with
  | lit => contradiction
  | use p sp =>
    cases sp with
    | bare => contradiction
    | move => exact siblings hl (ok _ rfl) hm

theorem from_leaves {ls : List (Leaf Ty)} (ok : (useLeaves c a ls).2 = [])
    (hm : lt ∈ ls.flatMap (leafSiblings c)) : SafeRelease c ls lt := by
  obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp hm
  exact checked_siblings hl (checked_leaves ok _ hl) h

theorem from_args {args : List (Arg Ty)} {ws : List (RPlace Ty)} {d : Option String}
    (ok : (callStep c a args ws d).2 = [])
    (hm : lt ∈ args.flatMap fun x => match x with
      | .own l => leafSiblings c l
      | .ref _ => []) : SafeRelease c (ownOperands args) lt := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp hm
  cases x with
  | ref => contradiction
  | own l =>
    exact checked_siblings (List.mem_filterMap.mpr ⟨_, hx, rfl⟩) (checked_args ok l hx) h

theorem selection (k : Nat) (l : Leaf Ty) (fs : List Ty) (cov : List Nat)
    (ok : (useLeaf c a l).2 ++
      (if l.consumes then (coveredRejection c fs cov).toList else []) = [])
    (hm : lt ∈ leafSiblings c l ++ (if l.consumes then
      cov.filterMap fun i => (fs[i]?).map fun t => (bindingLoc (coverName k i), t)
      else [])) : SafeRelease c [l] lt := by
  obtain ⟨hl, hc⟩ := List.append_eq_nil_iff.mp ok
  rcases List.mem_append.mp hm with hm | hm
  · exact checked_siblings List.mem_cons_self (checked_leaf hl) hm
  split at hm
  · rename_i h
    rw [if_pos h] at hc
    unfold coveredRejection at hc
    split at hc
    · rename_i hd
      obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hm
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp he
      apply of_drop
      simpa [ht] using List.all_eq_true.mp hd _ hi
    · contradiction
  · contradiction

theorem displaces {t : Ty} (h : targetJudgment c a p = .displaces)
    (ht : c.body.placeTy c.tc p = some t) : c.tc.drop t = true := by
  cases hd : c.tc.drop t with
  | true => rfl
  | false =>
    simp only [targetJudgment, ht, hd] at h
    split at h <;> repeat first | contradiction | split at h

theorem temporary (k : Nat) (e : Ev Ty) (ok : (evStep c a e).2 = [])
    (hm : lt ∈ evTempReleases c a k e) : SafeRelease c e.operands lt := by
  cases e <;> simp only [evTempReleases, Ev.operands] at hm ⊢
  all_goals try contradiction
  case init => exact from_leaves ok hm
  case share => exact from_leaves ok hm
  case start => exact from_leaves ok hm
  case ret src r =>
    cases r <;> simp only [evStep, List.append_eq_nil_iff, List.cons_ne_nil, and_false] at ok
    · cases src <;> exact from_leaves ok hm
    · contradiction
  case select l v bs cov => exact selection k l (coveredTypes c l (some v)) cov ok hm
  case destructure l bs cov => exact selection k l (coveredTypes c l none) cov ok hm
  case call => exact from_args ok hm
  case update =>
    simp only [evStep] at ok
    split at ok
    · contradiction
    split at ok
    · simp at ok
    · exact from_args ok hm
  case assign p src =>
    have hs : (useLeaves c a src.leaves).2 = [] := by
      simp only [evStep] at ok
      split at ok
      · simp at ok
      split at ok <;> first | exact ok | simp at ok
    split at hm
    · rename_i t hd ht
      rcases List.mem_append.mp hm with h | h
      · exact from_leaves hs h
      rw [List.mem_singleton.mp h]
      exact of_drop (displaces hd ht)
    · exact from_leaves hs hm

theorem edge (scopes : List (List String)) (ok : scopeExitRejections c a scopes.flatten = [])
    (hm : lt ∈ (edgeReleases c.body a scopes).map fun z => (bindingLoc z.1, z.2)) :
    c.tc.drop lt.2 = true := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
  obtain ⟨sc, hsc, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hz
  split at he <;> try contradiction
  rename_i t ht
  split at he <;> try contradiction
  rename_i live
  cases he
  cases hd : c.tc.drop t with
  | true => rfl
  | false =>
    have bad : ∃ r, r ∈ scopeExitRejections c a scopes.flatten :=
      ⟨c.reject "PROV-6" s!"the binding {x}, whose type lacks drop, is live on an edge leaving its scope",
        List.mem_filterMap.mpr ⟨x, List.mem_flatten.mpr ⟨sc, hsc, List.mem_reverse.mp hx⟩,
          by simp [ht, live, hd]⟩⟩
    simp [ok] at bad

def Clean (c : Ctx Ty) (a : AState Ty) (es : List (Ev Ty)) :=
  ∀ pre e post, es = pre ++ e :: post →
    (evStep c (pre.foldl (fun s x => (evStep c s x).1) a) e).2 = []

theorem node (es : List (Ev Ty)) (k : Nat) (ok : Clean c a es)
    (hm : lt ∈ (nodeReleasesFrom c k a es).1) :
    c.tc.declaredNodrop lt.2 = false ∧ (c.tc.drop lt.2 = true ∨
      ∃ e ∈ es, ∃ p, Leaf.use p .move ∈ e.operands ∧ (siblingReleases c p).getLast? = some lt) := by
  induction es generalizing a k with
  | nil => contradiction
  | cons e es ih =>
    have he : (evStep c a e).2 = [] := ok [] e es rfl
    have rest : Clean c (evStep c a e).1 es :=
      fun pre x post eq => ok (e :: pre) x post (by rw [eq]; rfl)
    have cases' : lt ∈ evTempReleases c a k e ∨
        lt ∈ (nodeReleasesFrom c (k+1) (evStep c a e).1 es).1 ∨ c.tc.drop lt.2 = true := by
      cases es with
      | cons e' es =>
        have h : lt ∈ evTempReleases c a k e ++
            (nodeReleasesFrom c (k+1) (evStep c a e).1 (e' :: es)).1 := by
          cases e <;> exact hm
        exact (List.mem_append.mp h).imp_right Or.inl
      | nil =>
        cases e <;> simp only [nodeReleasesFrom, List.append_nil] at hm <;> try exact .inl hm
        case scopeExit scopes => exact .inr (.inr (edge scopes he hm))
    rcases cases' with h | h | h
    · obtain ⟨hd, h'⟩ := temporary k e he h
      exact ⟨hd, h'.imp_right fun hp => ⟨e, List.mem_cons_self, hp⟩⟩
    · obtain ⟨hd, h'⟩ := ih _ rest h
      refine ⟨hd, h'.imp_right ?_⟩
      rintro ⟨x, hx, hp⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, hp⟩
    · exact ⟨(of_drop (c := c) (ls := []) (lt := lt) h).1, .inl h⟩

end Static

theorem nodropNeverReleased : NodropNeverReleased := by
  intro Ty inst tc pr prog ha fn b hb j nd a hn hs lt hm
  have lookup : nodeAt? tc prog pr fn j = some (ctxAt tc (pr fn) b j, a, nd) := by
    simp [nodeAt?, hb, hs, hn, ctxAt]
  exact Static.node nd.evs 0 (event_not_rejected ha lookup) hm

end Kernel
