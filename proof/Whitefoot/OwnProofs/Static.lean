module

public import Whitefoot.OwnProofs.Common
public import Whitefoot.OwnProofs.Joins

/-!
# Part L4, block C: static analysis and release

The type traversal finishes even on cyclic descriptions. Every release
recorded at an accepted node excludes a declared `nodrop` type. The loop
analysis settles within its bound for every body, including rejected ones.
All three statements concern the static judgments alone.
-/

@[expose] public section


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
      simp only [pending, List.map_cons, List.sum_cons, List.mem_append,
        List.mem_cons, fresh, or_true, true_or, ite_true, ite_false] at *
      split at ih <;> omega
    · simp only [pending, List.map_cons, List.sum_cons, List.mem_append, List.not_mem_nil,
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
        simp only [ht.1, ite_true] at dec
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
        obtain ⟨d, a, b, c⟩ := ih _ _ sub (by
          simp [List.nodup_append, once]
          exact fun _ h eq => hn (eq ▸ h))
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
      simp only [siblingReleases.go, hw, mem_sibling_walk, List.not_mem_nil, false_or] at hm <;>
      simp only [leftBehind, hw, List.mem_append, List.not_mem_nil, false_or]
    all_goals try contradiction
    all_goals try exact deeper _ hm
    all_goals try
      refine Or.imp ?_ (deeper _) hm
      clear hm
      intro hm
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

theorem checked_args {args : List (Arg Ty)} {ws : List (RPlace Ty)} {d : List String}
    (h : (callStep c a args ws d).2 = []) :
    ∀ l, Arg.own l ∈ args → Checked c l := by
  have ok : (args.foldl (argStep c) (a, [])).2 = [] := by
    unfold callStep at h
    exact (List.append_eq_nil_iff.mp h).1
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

theorem from_args {args : List (Arg Ty)} {ws : List (RPlace Ty)} {d : List String}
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
    simp only [h, ite_true] at hc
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
    · exact from_leaves ok hm
  case select l v bs cov => exact selection k l (coveredTypes c l (some v)) cov ok hm
  case destructure l bs cov => exact selection k l (coveredTypes c l none) cov ok hm
  case call => exact from_args ok hm
  case update =>
    simp only [evStep] at ok
    split at ok
    · contradiction
    split at ok
    · simp at ok
    · exact from_args (d := []) ok hm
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

omit [DecidableEq Ty] in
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
    unfold scopeExitRejections at ok
    have check := List.filterMap_eq_nil_iff.mp ok x
      (List.mem_flatten.mpr ⟨sc, hsc, List.mem_reverse.mp hx⟩)
    simp [ht, List.contains_iff_mem.mp live, hd] at check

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

namespace Kernel.Static

/-! ## Bounds for a single forward pass

A pass can reach rejected nodes. Its inventory comes from the binding
events themselves, independently of the declarations in the body. -/

variable {Ty : Type} {b : Body Ty} {m n : Nat}

def vars (b : Body Ty) :=
  ((b.params.filter (·.2.2 == .ref)).map (·.1)) ++
    (b.nodes.flatMap (·.evs)).flatMap (fun e => e.refBounds.1)

def roots (b : Body Ty) :=
  ((b.params.filter (·.2.2 == .ref)).map (fun p => SRoot.refParam p.1)) ++
    (b.nodes.flatMap (·.evs)).flatMap (fun e => e.refBounds.2.1)

def growth (es : List (Ev Ty)) := (es.map fun e => e.refBounds.2.2).sum

def Bounded (b : Body Ty) (m : Nat) (l : Loc Ty) : Prop :=
  l.root ∈ roots b ∧ l.known.steps.length ≤ m

def Within (b : Body Ty) (m : Nat) (ls : List (Loc Ty)) : Prop :=
  ∀ l ∈ ls, Bounded b m l

def DepBounded (b : Body Ty) (m : Nat) (d : SelectionDep Ty) : Prop :=
  Bounded b m d.target ∧ Bounded b m d.selector

def DepsWithin (b : Body Ty) (m : Nat) (ds : List (SelectionDep Ty)) : Prop :=
  ∀ d ∈ ds, DepBounded b m d

theorem Bounded.mono {l : Loc Ty} (h : Bounded b m l) (le : m ≤ n) : Bounded b n l :=
  ⟨h.1, Nat.le_trans h.2 le⟩

theorem DepsWithin.mono {ds : List (SelectionDep Ty)} (h : DepsWithin b m ds) (le : m ≤ n) :
    DepsWithin b n ds :=
  fun d hd => ⟨(h d hd).1.mono le, (h d hd).2.mono le⟩

structure Fits (b : Body Ty) (m : Nat) (xs : List (Holder Ty)) : Prop where
  distinct : (xs.map Holder.name).Nodup
  names : ∀ x ∈ xs, x.name ∈ vars b
  limits : ∀ x ∈ xs, Within b m x.targets
  deps : ∀ x ∈ xs, DepsWithin b m x.dependencies

variable {xs ys : List (Holder Ty)} {ls : List (Loc Ty)} {a : AState Ty}

theorem Within.mono (h : Within b m ls) (le : m ≤ n) : Within b n ls :=
  fun l hl => ⟨(h l hl).1, Nat.le_trans (h l hl).2 le⟩

theorem Fits.mono (h : Fits b m xs) (le : m ≤ n) : Fits b n xs :=
  ⟨h.distinct, h.names, fun x hx => (h.limits x hx).mono le, fun x hx => (h.deps x hx).mono le⟩

theorem Fits.nil : Fits b m [] := ⟨by simp, by simp, by simp, by simp⟩

theorem Fits.filter (h : Fits b m xs) (p : Holder Ty → Bool) : Fits b m (xs.filter p) :=
  ⟨h.distinct.sublist (List.filter_sublist.map _), fun x hx => h.names x (List.mem_filter.mp hx).1,
    fun x hx => h.limits x (List.mem_filter.mp hx).1, fun x hx => h.deps x (List.mem_filter.mp hx).1⟩

theorem Fits.map (h : Fits b m xs) (f : Holder Ty → Holder Ty)
    (name : ∀ x ∈ xs, (f x).name = x.name)
    (limits : ∀ x ∈ xs, Within b m (f x).targets)
    (deps : ∀ x ∈ xs, DepsWithin b m (f x).dependencies) : Fits b m (xs.map f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.map_map, List.map_congr_left (f := Holder.name ∘ f) (g := Holder.name) name]
    exact h.distinct
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [name y hy]
    exact h.names y hy
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact limits y hy
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact deps y hy

theorem Fits.append (hx : Fits b m xs) (hy : Fits b m ys)
    (sep : ∀ x ∈ xs, ∀ y ∈ ys, x.name ≠ y.name) : Fits b m (xs ++ ys) := by
  refine ⟨?_, fun x h => (List.mem_append.mp h).elim (hx.names x) (hy.names x),
    fun x h => (List.mem_append.mp h).elim (hx.limits x) (hy.limits x),
    fun x h => (List.mem_append.mp h).elim (hx.deps x) (hy.deps x)⟩
  rw [List.map_append]
  apply List.nodup_append.mpr
  refine ⟨hx.distinct, hy.distinct, ?_⟩
  intro i hi j hj
  obtain ⟨x, h, rfl⟩ := List.mem_map.mp hi
  obtain ⟨y, k, e⟩ := List.mem_map.mp hj
  cases e
  exact sep x h y k

theorem Fits.bindWith (h : Fits b m a.holders) {r : String} (hr : r ∈ vars b)
    {ds : List (SelectionDep Ty)} (hl : Within b m ls) (hd : DepsWithin b m ds)
    (subj : RefSubjects Ty := {}) {capturedRange : Bool} :
    Fits b m (a.bindRef r ls subj capturedRange ds).holders := by
  apply (h.filter (·.name != r)).append
    (ys := [{name := r, targets := ls, capturedRange, dependencies := ds}])
  · exact ⟨by simp, by simpa using hr, by simpa using hl, by simpa using hd⟩
  · intro x hx y hy
    rw [List.mem_singleton.mp hy]
    simpa using (List.mem_filter.mp hx).2

theorem Fits.bindRef (h : Fits b m a.holders) {r : String} (hr : r ∈ vars b)
    (hl : Within b m ls) (subj : RefSubjects Ty := {}) {capturedRange : Bool} :
    Fits b m (a.bindRef r ls subj capturedRange).holders :=
  h.bindWith hr hl (by simp [DepsWithin]) subj

theorem extend_bound {l : Loc Ty} (h : Bounded b m l) (ss : List (StepR Ty)) :
    Bounded b (m + ss.length) (l.extend ss) := by
  obtain ⟨hr, hl⟩ := h
  cases l <;> refine ⟨hr, ?_⟩ <;>
    simp only [Loc.extend, Loc.known, RPlace.extend, List.length_append] at * <;> omega

theorem Fits.dependencies (h : Fits b m a.holders) (p : RPlace Ty) :
    DepsWithin b (m + p.steps.length) (dependenciesOf a p) := by
  intro d hd
  unfold dependenciesOf at hd
  split at hd
  · rename_i r rest _ hs
    split at hd
    · rename_i g hg
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd
      obtain ⟨ht, hk⟩ := h.deps g (List.mem_of_find?_eq_some hg) z hz
      exact ⟨(extend_bound ht rest).mono (by rw [hs, List.length_cons]; omega),
        hk.mono (Nat.le_add_right _ _)⟩
    · contradiction
  · contradiction

theorem Fits.resolve (h : Fits b m a.holders) (p : RPlace Ty) (hr : p.root ∈ roots b) :
    Within b (m + p.steps.length) (Kernel.resolve a p) := by
  intro l hl
  unfold Kernel.resolve at hl
  split at hl
  · rename_i r rest _ hs
    split at hl
    · rename_i g hg
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
      have hz' := extend_bound (h.limits g (List.mem_of_find?_eq_some hg) z hz) rest
      exact ⟨hz'.1, Nat.le_trans hz'.2 (by rw [hs, List.length_cons]; omega)⟩
    · rw [List.mem_singleton.mp hl]
      exact ⟨hr, Nat.le_add_left _ _⟩
  · rw [List.mem_singleton.mp hl]
    exact ⟨hr, Nat.le_add_left _ _⟩

variable [DecidableEq Ty]

theorem Fits.join (hx : Fits b m xs) (hy : Fits b m ys) : Fits b m (joinHolders xs ys) := by
  unfold joinHolders
  apply Fits.append
  · apply hx.map
    · intro x _; split <;> rfl
    · intro x h
      split
      · rename_i y he
        intro l hl
        exact (List.mem_append.mp (List.mem_eraseDups.mp hl)).elim (hx.limits x h l)
          (hy.limits y (List.mem_of_find?_eq_some he) l)
      · exact hx.limits x h
    · intro x h
      split
      · rename_i y he
        intro d hd
        exact (List.mem_append.mp (List.mem_eraseDups.mp hd)).elim (hx.deps x h d)
          (hy.deps y (List.mem_of_find?_eq_some he) d)
      · exact hx.deps x h
  · have hf := hy.filter fun y => !xs.any (·.name == y.name)
    exact hf.map _ (fun _ _ => rfl) hf.limits hf.deps
  · intro x h y k
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp k
    have he : u.name ≠ v.name := by
      intro eq
      have yes : xs.any (·.name == v.name) = true := List.any_eq_true.mpr ⟨u, hu, by simp [eq]⟩
      have no := (List.mem_filter.mp hv).2
      simp [yes] at no
    split <;> exact he

omit [DecidableEq Ty] in
theorem Bounded.header {l : Loc Ty} (h : Bounded b m l) (j : Nat) (name : String) :
    Bounded b m (l.atHeader j name) := by
  cases l <;> simpa only [Bounded, Loc.atHeader, Loc.root, Loc.known, RPlace.atHeader,
    Joins.headerSteps_length] using h

theorem Fits.header (hx : Fits b m xs) (j : Nat) (rb : List String) :
    Fits b m (xs.map (Holder.atHeader j rb)) := by
  apply hx.map _ (fun x _ => Holder.atHeader_name j rb x)
  · intro x h
    unfold Holder.atHeader
    split
    · intro l hl
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hl)
      exact (hx.limits x h z hz).header _ _
    · exact hx.limits x h
  · intro x h
    unfold Holder.atHeader
    split
    · intro d hd
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hd)
      obtain ⟨ht, hk⟩ := hx.deps x h z hz
      exact ⟨ht.header _ _, hk.header _ _⟩
    · exact hx.deps x h

/-- Even when the entering alternatives have several paths of the same
root, a contribution uses at most the incoming location's known steps. -/
theorem Within.contribute (h : Within b m ls) (t : Nat × String) {l : Loc Ty} (hl : Bounded b m l) :
    Within b m (Kernel.contribute t ls l) := by
  unfold Kernel.contribute
  split
  · exact h
  dsimp only
  split
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h z hz
    rw [List.mem_singleton.mp hz]
    cases l <;> exact hl
  split
  · exact h
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact h z (List.mem_filter.mp hz).1
  rw [List.mem_singleton.mp hz]
  exact ⟨hl.1, Nat.le_trans (Joins.anchor_pre (ls.filter (·.root == l.root))
    l.known.steps).1.length_le hl.2⟩

theorem Bounded.summary {l : Loc Ty} (h : Bounded b m l) (t : Nat × String)
    (same : List (Loc Ty)) : Bounded b m (summarizePart t same l) := by
  unfold summarizePart
  split
  · cases l <;> exact h
  split
  · exact h
  exact ⟨h.1, Nat.le_trans (Joins.anchor_pre same l.known.steps).1.length_le h.2⟩

theorem DepsWithin.contribute {ds : List (SelectionDep Ty)} (h : DepsWithin b m ds)
    (j : Nat) (name : String) {d : SelectionDep Ty} (hd : DepBounded b m d) :
    DepsWithin b m (contributeDep j name ds d) := by
  unfold contributeDep
  split
  · exact h
  dsimp only
  split
  · exact h
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x (List.mem_filter.mp hx).1
  rw [List.mem_singleton.mp hx]
  exact ⟨hd.1.summary _ _, hd.2.summary _ _⟩

theorem Fits.entering (hx : Fits b m xs) (j : Nat) (rb : List String) :
    Fits b m (xs.map (Holder.joinEntering j rb)) := by
  apply hx.map
  · exact fun x _ => Holder.joinEntering_name j rb x
  · intro x h
    have hl := hx.limits x h
    exact Joins.joinEntering_inv (I := Within b m) j rb x hl (by simp [Within])
      (fun _ ha l hm => ha.contribute _ (hl l hm))
  · intro x h
    rw [Holder.joinEntering_dependencies]
    exact hx.deps x h

theorem Fits.keys (hx : Fits b m xs) (j : Nat) (rb : List String) :
    Fits b m (xs.map (Holder.joinKeySets j rb)) := by
  apply hx.map
  · exact fun x _ => Holder.joinKeySets_name j rb x
  · intro x h
    rw [Holder.joinKeySets_targets]
    exact hx.limits x h
  · intro x h
    unfold Holder.joinKeySets
    split
    · intro d hd
      obtain ⟨hs, u, hu, ht, _⟩ := Joins.joinSelectors_mem hd
      refine ⟨by rw [ht]; exact (hx.deps x h u hu).1, ?_⟩
      apply Joins.fold_inv (Within b m) (by simp [Within]) ?_ _ hs
      intro _ ha l hl
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hl
      exact ha.contribute _ (hx.deps x h w hw).2
    · exact hx.deps x h

theorem Fits.enter (hx : Fits b m xs) (hy : Fits b m ys) (j : Nat) (live : List String) :
    Fits b m (enterHolders j live xs ys) := by
  unfold enterHolders
  apply hx.map
  · intro x _; split <;> rfl
  · intro x h
    split
    · rename_i y he
      apply Joins.fold_inv (Within b m) (hx.limits _ h)
      exact fun _ ha _ hl => ha.contribute _ (hy.limits y (List.mem_of_find?_eq_some he) _ hl)
    · exact hx.limits x h
  · intro x h
    split
    · rename_i y he
      apply Joins.fold_inv (DepsWithin b m) (hx.deps _ h)
      exact fun _ ha _ hd => ha.contribute _ _ (hy.deps y (List.mem_of_find?_eq_some he) _ hd)
    · exact hx.deps x h

omit [DecidableEq Ty] in
theorem entry (b : Body Ty) (m : Nat) : Fits b m (entryState b).holders := by
  unfold entryState
  apply Joins.fold_inv (fun s : AState Ty => Fits b m s.holders) Fits.nil
  rintro s hs ⟨x, t, mode⟩ h
  cases mode with
  | own => exact hs
  | ref =>
    have hm : (x, t, BindMode.ref) ∈ b.params.filter (·.2.2 == .ref) :=
      List.mem_filter.mpr ⟨h, by simp⟩
    apply hs.bindRef
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
    intro l hl
    rw [List.mem_singleton.mp hl]
    exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, rfl⟩), Nat.zero_le _⟩

theorem input (c : Ctx Ty) {ps : List (AState Ty)}
    (hp : ∀ s ∈ ps, Fits c.body m s.holders) (hs : Fits c.body m xs) :
    Fits c.body m (passInput c ps xs).1.holders := by
  have hj : Fits c.body m (joinEdges (ps.map (·.holders))) := by
    cases ps with
    | nil => exact Fits.nil
    | cons s ss =>
      simp only [List.map_cons, joinEdges]
      apply Joins.fold_inv (Fits c.body m) (hp s List.mem_cons_self)
      intro acc ha ls hl
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
      exact ha.join (hp u (List.mem_cons_of_mem _ hu))
  unfold passInput
  split
  · exact ((((entry _ _).header _ _).entering _ _).enter hs _ _).keys _ _
  split
  · exact (((hj.header _ _).entering _ _).enter hs _ _).keys _ _
  · exact hj

/-! ### Growth within a node -/

def Holds (b : Body Ty) (m : Nat) (s : AState Ty) := Fits b m s.holders

omit [DecidableEq Ty] in
theorem Holds.mono (ha : Holds b m a) (le : m ≤ n) : Holds b n a := Fits.mono ha le

omit [DecidableEq Ty] in
theorem Holds.bind (ha : Holds b m a) (x : String) : Holds b m (a.bind x) := ha

theorem Holds.invalidate (ha : Holds b m a) (c : Ctx Ty) (e : InvEv (Loc Ty) String) (w : String) :
    Holds b m (a.invalidate c e w) := by
  apply Fits.map ha
  · intro x _; split <;> rfl
  · intro x hx; split <;> exact Fits.limits ha x hx
  · intro x hx; split <;> exact Fits.deps ha x hx

theorem Holds.write (ha : Holds b m a) (c : Ctx Ty) (p : RPlace Ty) :
    Holds b m (writeEffect c a p) := by
  unfold writeEffect
  split
  · exact ha
  · exact Joins.fold_inv (Holds b m) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem Holds.leaf (ha : Holds b m a) (c : Ctx Ty) (l : Leaf Ty) :
    Holds b m (useLeaf c a l).1 := by
  cases l with
  | lit => exact ha
  | use p sp =>
    cases sp <;> simp only [useLeaf] <;> split <;> try exact ha
    split <;> try exact ha
    unfold consumeEffect
    split
    · exact (ha.invalidate _ _ _)
    · exact Joins.fold_inv (Holds b m) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem Holds.leaves (ha : Holds b m a) (c : Ctx Ty) (ls : List (Leaf Ty)) :
    Holds b m (useLeaves c a ls).1 := by
  unfold useLeaves
  apply Joins.fold_inv (fun z : Acc Ty => Holds b m z.1) ha
  rintro ⟨s, rs⟩ hs l _
  exact hs.leaf c l

theorem Holds.window (ha : Holds b m a) (c : Ctx Ty) (p : RPlace Ty) (w : Ty)
    (f : Loc Ty → Loc Ty → Bool) : Holds b m (endWindowRefs c a p w f) :=
  Joins.fold_inv (Holds b m) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem Holds.call (ha : Holds b m a) (c : Ctx Ty) (args : List (Arg Ty)) (ws : List (RPlace Ty))
    (d : List String) : Holds b m (callStep c a args ws d).1 := by
  have h : Holds b m (args.foldl (argStep c) (a, [])).1 := by
    apply Joins.fold_inv (fun z : Acc Ty => Holds b m z.1) ha
    intro z hz arg _
    cases arg with
    | own l => exact hz.leaf c l
    | ref => exact hz
  have hw : Holds b m (ws.foldl (writeEffect c) (args.foldl (argStep c) (a, [])).1) :=
    Joins.fold_inv (Holds b m) h (fun _ hs _ _ => hs.write _ _)
  unfold callStep
  exact Joins.fold_inv (Holds b m) (Joins.fold_inv (Holds b m) hw (fun _ hs _ _ => hs.window _ _ _ _))
    (fun _ hs _ _ => (hs.write _ _).bind _)

theorem Holds.form (ha : Holds b m a) (c : Ctx Ty) (x : String) (p : RPlace Ty)
    (hx : x ∈ vars b) (hp : p.root ∈ roots b) : Holds b (m + p.steps.length) (formRef c a x p).1 := by
  unfold formRef
  split
  · exact ha.mono (Nat.le_add_right _ _)
  · exact Fits.bindWith (ha.mono (Nat.le_add_right _ _)) hx (Fits.resolve ha p hp)
      (Fits.dependencies ha p) _

theorem Holds.select (ha : Holds b m a) (p : RPlace Ty) (v : Nat) (bs : List (String × Nat))
    (hn : ∀ x ∈ bs, x.1 ∈ vars b) (hp : p.root ∈ roots b) :
    Holds b (m + bs.length * (p.steps.length + 1)) (selectRef a p v bs) := by
  unfold selectRef
  apply Joins.fold_inv (Holds b _) (ha.mono (Nat.le_add_right _ _))
  rintro s hs ⟨x, i⟩ hx
  have he : 1 ≤ bs.length := List.length_pos_of_mem hx
  have hg := Nat.mul_le_mul_right (p.steps.length + 1) he
  rw [Nat.one_mul] at hg
  refine Fits.bindWith hs (hn _ hx) ?_ ?_ _
  · intro l hl
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
    exact (extend_bound (Fits.resolve ha p hp u hu) [.payload v i]).mono
      (by simp only [List.length_singleton]; omega)
  · exact (Fits.dependencies ha (p.extend [.payload v i])).mono
      (by simp only [RPlace.extend, List.length_append, List.length_singleton]; omega)

theorem Holds.entries (ha : Holds b m a) (c : Ctx Ty) (p keys : RPlace Ty) (x : String) (i : Sym)
    (hn : x ∈ vars b) (hp : p.root ∈ roots b) (hk : keys.root ∈ roots b) :
    Holds b (m + (p.steps.length + 1 + keys.steps.length)) (a.bindEntries c x p keys i) := by
  let cap := m + (p.steps.length + 1 + keys.steps.length)
  have targets : Within b cap ((Kernel.resolve a p).map (·.extend [.keys i])) := by
    intro l hl
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
    exact (extend_bound (Fits.resolve ha p hp u hu) [.keys i]).mono
      (by simp only [cap, List.length_singleton]; omega)
  unfold AState.bindEntries
  refine Fits.bindWith (ha.mono (Nat.le_add_right _ _)) hn targets ?_ _
  intro d hd
  rcases List.mem_append.mp (List.mem_eraseDups.mp hd) with old | fresh
  · exact (Fits.dependencies ha (p.extend [.keys i])).mono
      (by simp only [RPlace.extend, List.length_append, List.length_singleton]; omega) d old
  obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp fresh
  obtain ⟨s, chosen, rfl⟩ := List.mem_map.mp hs
  refine ⟨targets t ht, ?_⟩
  rcases List.mem_append.mp chosen with direct | inherited
  · exact (Fits.resolve ha keys hk s direct).mono (by omega)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp inherited
  exact (Fits.dependencies ha keys u hu).2.mono (by omega)

theorem Holds.event (ha : Holds b m a) (c : Ctx Ty) (e : Ev Ty)
    (he : e ∈ b.nodes.flatMap (·.evs)) : Holds b (m + e.refBounds.2.2) (evStep c a e).1 := by
  have vn : e.refBounds.1 ⊆ vars b :=
    fun _ h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, he, h⟩)
  have vr : e.refBounds.2.1 ⊆ roots b :=
    fun _ h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, he, h⟩)
  cases e with
  | init | share => exact ((ha.leaves _ _).write _ _).bind _
  | close x y => exact ((ha.leaves c [.use (wholeOf y) .move]).write _ _).bind _
  | joinOne | input | handle => exact (ha.write _ _).bind _
  | atomicBegin x h g =>
    show Holds b m (a.bindStates (g.named x h))
    refine AState.bindStates_keeps (I := Holds b m) ha fun s hs y hy => ?_
    apply Fits.bindRef hs (vn (List.mem_map.mpr ⟨y, hy, rfl⟩))
    intro l hl
    rw [List.mem_singleton.mp hl]
    exact ⟨vr (List.mem_map.mpr ⟨y, hy, rfl⟩), Nat.zero_le _⟩
  | atomicEnd => exact ha.invalidate _ _ _
  | assign p s =>
    have h := ha.leaves c s.leaves
    simp only [evStep]
    split <;> try exact h
    split <;> first | exact h | exact h.write _ _ | exact (h.bind _).write _ _
  | update p f args ws =>
    have h := ha.call c args ws []
    simp only [evStep]
    split
    · exact ha
    · split <;> first | exact h | exact h.write _ _
  | swap => simp only [evStep]; split <;> first | exact ha | exact (ha.write _ _).write _ _
  | read | prepareRef | decide | test | storeRef | branch | join => exact ha
  | start _ args _ => exact ha.leaves c args
  | formRef x p => exact ha.form c x p (vn List.mem_cons_self) (vr List.mem_cons_self)
  | formEntries x p keys i =>
    simp only [evStep, Ev.refBounds]
    split
    · exact ha.entries c p keys x i (vn List.mem_cons_self) (vr List.mem_cons_self)
        (vr (List.mem_cons_of_mem _ List.mem_cons_self))
    all_goals exact ha.mono (Nat.le_add_right _ _)
  | formRange x p lo hi =>
    simp only [evStep, formRange, Ev.refBounds]
    split
    · exact ha.mono (Nat.le_add_right _ _)
    · rename_i t _
      simpa only [RPlace.extend, List.length_append, List.length_singleton] using
        ha.form c x (p.extend [.range t lo hi]) (vn List.mem_cons_self) (vr List.mem_cons_self)
  | selectRef p v bs =>
    simp only [evStep, Ev.refBounds]
    split
    · exact ha.mono (Nat.le_add_right _ _)
    · exact ha.select p v bs (fun x hx => vn (List.mem_map_of_mem hx)) (vr List.mem_cons_self)
  | select l _ bs _ | destructure l bs _ =>
    simp only [evStep, Ev.refBounds, Nat.add_zero]
    exact Joins.fold_inv (Holds b m) (ha.leaf c l) (fun _ h _ _ => (h.write _ _).bind _)
  | call => exact ha.call _ _ _ _
  | ret s r =>
    cases r <;> exact ha.leaves c (s.flatMap Src.leaves)
  | pop p _ =>
    simp only [evStep, popStep]
    split
    · exact ha
    split
    · exact ((ha.window _ _ _ _).write _ _).bind _
    · have noted : Holds b m (a.recordWrite (resolve a p)) := ha
      exact ((noted.invalidate _ _ _).write _ _).bind _
  | scopeExit => exact Fits.filter (ha.invalidate _ _ _) _

omit [DecidableEq Ty] in
/-- The same bound accumulates through a node's events and through the
indices of the pass. Each step spends only its own contribution. -/
theorem fold_growth {α β : Type} (I : Nat → β → Prop) (cost : α → Nat) {f : β → α → β}
    {xs : List α} {z : β} (init : I m z)
    (step : ∀ k y, m ≤ k → I k y → ∀ x ∈ xs, I (k + cost x) (f y x)) :
    I (m + (xs.map cost).sum) (xs.foldl f z) := by
  induction xs generalizing m z with
  | nil => exact init
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc, List.foldl_cons]
    exact ih (step _ _ (Nat.le_refl _) init _ List.mem_cons_self)
      (fun k y le => fun h a ha => step k y (Nat.le_trans (Nat.le_add_right _ _) le)
        h a (List.mem_cons_of_mem _ ha))

theorem events (ha : Holds b m a) (c : Ctx Ty) (es : List (Ev Ty))
    (he : es ⊆ b.nodes.flatMap (·.evs)) : Holds b (m + growth es) (passEvents c a es).1 := by
  unfold passEvents growth
  apply fold_growth (fun k (z : Acc Ty) => Holds b k z.1) _ ha
  intro k z _ hz e h
  exact hz.event c e (he h)

abbrev Table (Ty : Type) := List (Option (AState Ty))

def TableFits (b : Body Ty) (m : Nat) (xs : Table Ty) :=
  ∀ s, some s ∈ xs → Holds b m s

structure PassFits (b : Body Ty) (m : Nat) (p : PassOut Ty) : Prop where
  ins : TableFits b m p.ins
  outs : TableFits b m p.outs

omit [DecidableEq Ty] in
theorem TableFits.read {xs : Table Ty} (h : TableFits b m xs) {i : Nat}
    (he : (xs[i]?).bind id = some a) : Holds b m a := by
  cases hi : xs[i]? with
  | none => simp [hi] at he
  | some s =>
    have hs : s = some a := by simpa [hi] using he
    exact h a (hs ▸ List.mem_of_getElem? hi)

omit [DecidableEq Ty] in
theorem TableFits.set {xs : Table Ty} (h : TableFits b m xs) (le : m ≤ n)
    (ha : Holds b n a) (j : Nat) : TableFits b n (xs.set j (some a)) := by
  induction xs generalizing j with
  | nil => simp [TableFits]
  | cons y ys ih =>
    have tail : TableFits b m ys := fun s hs => h s (List.mem_cons_of_mem _ hs)
    intro s hs
    cases j with
    | zero =>
      rcases List.mem_cons.mp hs with eq | hm
      · cases eq; exact ha
      · exact (tail s hm).mono le
    | succ j =>
      rcases List.mem_cons.mp hs with eq | hm
      · exact (h s (List.mem_cons.mpr (.inl eq))).mono le
      · exact ih tail j s hm

def costAt (b : Body Ty) (i : Nat) := growth ((b.nodes[i]?).getD {}).evs

omit [DecidableEq Ty] in
theorem cost_sum (b : Body Ty) :
    ((List.range b.nodes.length).map (costAt b)).sum = growth (b.nodes.flatMap (·.evs)) := by
  suffices ∀ ns : List (Node Ty),
      ((List.range ns.length).map fun i => growth ((ns[i]?).getD {}).evs).sum =
        growth (ns.flatMap (·.evs)) from this b.nodes
  intro ns
  induction ns with
  | nil => rfl
  | cons nd ns ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.getElem?_cons_zero, Option.getD_some, List.map_map, Function.comp_def,
      List.getElem?_cons_succ, List.flatMap_cons]
    rw [ih]
    simp [growth, List.sum_append]

theorem pass (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty) (ex : Joins.Summaries Ty)
    (hx : ∀ j, Fits b m (summaryAt ex j)) :
    PassFits b (m + growth (b.nodes.flatMap (·.evs))) (runPass tc pr b ex) := by
  rw [← cost_sum]
  unfold runPass
  apply fold_growth (PassFits b) (costAt b)
  · constructor <;> simp [TableFits]
  intro k po le hp j hj
  let c := ctxAt tc pr b j
  have hi : Holds b k (passInput c ((preds b j).filterMap fun i => (po.outs[i]?).bind id)
      (summaryAt ex j)).1 := by
    refine input c ?_ ((hx j).mono le)
    intro s hs
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hs
    exact hp.outs.read hi
  have he : ((b.nodes[j]?).getD {}).evs ⊆ b.nodes.flatMap (·.evs) := by
    intro e hm
    rw [List.getElem?_eq_getElem (List.mem_range.mp hj), Option.getD_some] at hm
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (List.mem_range.mp hj), hm⟩
  exact ⟨hp.ins.set (Nat.le_add_right _ _) (hi.mono (Nat.le_add_right _ _)) j,
    hp.outs.set (Nat.le_add_right _ _) (events hi c _ he) j⟩

end Kernel.Static

namespace Kernel.Static

/-! ## Progress of a round

Count the occupied positions (header, holder, root) separately from
the score. Only a fresh position can raise the maximum known length.
A change in the actual ordered lists must raise the score. -/

variable {α β Ty : Type} {m n k : Nat}

def total (f : α → Nat) (xs : List α) := (xs.map f).sum

theorem total_le (f : α → Nat) (xs : List α) (h : ∀ x ∈ xs, f x ≤ n) :
    total f xs ≤ xs.length * n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have ht := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have hx := h x List.mem_cons_self
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

def Every (P : Nat → α → Prop) (m : Nat) (xs : List α) := ∀ x ∈ xs, P m x

/-- `P d` includes the bound of `d` known steps per location. A pass
can always establish the larger bound `n`. If no position was added,
`kept` carries the tighter bound from before the pass. -/
structure Progress (count score : α → Nat) (P : Nat → α → Prop) (n : Nat) (x y : α) : Prop where
  more : count x ≤ count y
  strict : x = y ∨ score x < score y
  valid : P n y
  kept : count x = count y → ∀ d, P d x → P d y

variable {count score : α → Nat} {P : Nat → α → Prop} {x y z : α}

theorem Progress.same (h : P n x) : Progress count score P n x x :=
  ⟨Nat.le_refl _, .inl rfl, h, fun _ _ hx => hx⟩

theorem Progress.trans (h : Progress count score P n x y) (g : Progress count score P n y z) :
    Progress count score P n x z := by
  have a := h.more
  have b := g.more
  refine ⟨Nat.le_trans a b, ?_, g.valid, fun he d hx => g.kept (by omega) d (h.kept (by omega) d hx)⟩
  rcases h.strict with rfl | h'
  · exact g.strict
  rcases g.strict with rfl | g'
  · exact .inr h'
  · exact .inr (Nat.lt_trans h' g')

theorem Progress.fold {xs : List β} {f : α → β → α} (init : P n x)
    (step : ∀ u, P n u → ∀ v ∈ xs, Progress count score P n u (f u v)) :
    Progress count score P n x (xs.foldl f x) :=
  Joins.fold_inv (Progress count score P n x) (.same init) fun u hu v hv =>
    hu.trans (step u hu.valid v hv)

theorem Progress.map (f : α → α) (xs : List α)
    (step : ∀ u ∈ xs, Progress count score P n u (f u)) :
    Progress (total count) (total score) (Every P) n xs (xs.map f) := by
  induction xs with
  | nil => exact .same (by simp [Every])
  | cons u us ih =>
    have a := step u List.mem_cons_self
    have b := ih (fun v hv => step v (List.mem_cons_of_mem _ hv))
    rw [List.map_cons]
    have hc := a.more
    have ht := b.more
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [total, List.map_cons, List.sum_cons] using Nat.add_le_add hc ht
    · rcases a.strict with eq | lt <;> rcases b.strict with eq' | lt'
      · exact .inl (by rw [← eq, ← eq'])
      · right
        simp only [total, List.map_cons, List.sum_cons] at *
        rw [← eq]
        omega
      · right
        simp only [total, List.map_cons, List.sum_cons] at *
        rw [← eq']
        omega
      · right
        simpa only [total, List.map_cons, List.sum_cons] using Nat.add_lt_add lt lt'
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact a.valid
      · exact b.valid v h
    · intro he d hd v hv
      simp only [total, List.map_cons, List.sum_cons] at he
      unfold total at ht
      rcases List.mem_cons.mp hv with rfl | h
      · exact a.kept (by omega) d (hd _ List.mem_cons_self)
      · exact b.kept (by unfold total; omega) d (fun w hw => hd w (List.mem_cons_of_mem _ hw)) v h

/-- Appending a new name always increases the score. If it has no
locations, its length bound is vacuous. -/
theorem Progress.append {xs ys : List α}
    (h : Progress (total count) (total score) (Every P) n xs ys) (zs : List α)
    (hz : ∀ v ∈ zs, P n v ∧ 0 < score v ∧ (count v = 0 → ∀ d, P d v)) :
    Progress (total count) (total score) (Every P) n xs (ys ++ zs) := by
  apply h.trans
  refine ⟨by simp [total, List.sum_append], ?_, ?_, ?_⟩
  · cases zs with
    | nil => exact .inl (by simp)
    | cons u us =>
      have hp := (hz u List.mem_cons_self).2.1
      right
      simp only [total, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      omega
  · intro v hv
    exact (List.mem_append.mp hv).elim (h.valid v) (fun hm => (hz v hm).1)
  · intro he d hd v hv
    rcases List.mem_append.mp hv with hm | hm
    · exact hd v hm
    apply (hz v hm).2.2 _ d
    obtain ⟨as, bs, rfl⟩ := List.append_of_mem hm
    simp only [total, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at he
    omega

/-! ### The positions of one holder -/

/-- An absent root contributes zero. The longest possible cover scores
two, so even replacing an exact path at equal length makes progress. A cover
that crossed a measure scores one more, and one that crossed a frozen handle
too, so marking it makes progress too. -/
def locScore (k : Nat) : Loc Ty → Nat
  | .path _ => 1
  | .cover p _ _ crossed => k + 2 - p.steps.length + (crossed.measure.toNat + crossed.content.toNat)

def Canonical (t : Nat × String) : Loc Ty → Prop
  | .path _ => True
  | .cover _ id ss _ => id = t ∧ ss = []

structure Slots (b : Body Ty) (t : Nat × String) (m : Nat) (ls : List (Loc Ty)) : Prop where
  distinct : (ls.map Loc.root).Nodup
  bounds : Within b m ls
  form : ∀ l ∈ ls, Canonical t l

variable {b : Body Ty} {t : Nat × String} {ls : List (Loc Ty)} {l : Loc Ty}

theorem Slots.empty : Slots b t m [] := ⟨by simp, by simp [Within], by simp⟩

theorem Slots.push (h : Slots b t m ls) (hl : Bounded b m l) (hc : Canonical t l)
    (fresh : ∀ z ∈ ls, z.root ≠ l.root) : Slots b t m (ls ++ [l]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.map_singleton]
    apply List.nodup_append.mpr
    refine ⟨h.distinct, by simp, ?_⟩
    intro i hi j hj
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_singleton.mp hj]
    exact fresh z hz
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h.bounds z hz
    · rwa [List.mem_singleton.mp hz]
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h.form z hz
    · rwa [List.mem_singleton.mp hz]

theorem Slots.filter (h : Slots b t m ls) (p : Loc Ty → Bool) : Slots b t m (ls.filter p) :=
  ⟨h.distinct.sublist (List.filter_sublist.map _),
    fun z hz => h.bounds z (List.mem_filter.mp hz).1,
    fun z hz => h.form z (List.mem_filter.mp hz).1⟩

/-- Splitting by a root preserves every additive count, independently of
the position of that root in the list. -/
theorem split_root (r : SRoot) (f : Loc Ty → Nat) (ls : List (Loc Ty)) :
    total f ls = total f (ls.filter (·.root != r)) + total f (ls.filter (·.root == r)) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    by_cases he : x.root = r <;>
      simp [total, he] at ih ⊢ <;> omega

theorem split_length (r : SRoot) (ls : List (Loc Ty)) :
    ls.length = (ls.filter (·.root != r)).length + (ls.filter (·.root == r)).length := by
  induction ls with
  | nil => rfl
  | cons x xs ih => by_cases he : x.root = r <;> simp [he] <;> omega

theorem Slots.single (h : Slots b t m ls) (r : SRoot) :
    (ls.filter (·.root == r)).length ≤ 1 := by
  have sub : ((ls.filter (·.root == r)).map Loc.root) ⊆ [r] := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
    exact List.mem_singleton.mpr (by simpa using (List.mem_filter.mp hz).2)
  simpa using (h.filter (·.root == r)).distinct.length_le_of_subset sub

/-- The replacement cover has a shorter prefix or replaces an exact
path. At equal length a prefix is the original sequence, so a canonical
cover with the same mark would have triggered the unchanged-list branch. The
mark only turns on. -/
theorem replace_score (hk : n ≤ k) {p : RPlace Ty} {crossed : PathCrossings} {z : Loc Ty}
    (valid : Bounded b n z) (canon : Canonical t z) (root : z.root = p.root)
    (pre : p.steps <+: z.known.steps) (keeps : z.crossed.Within crossed)
    (ne : z ≠ .cover p t [] crossed) :
    locScore k z < locScore k (.cover p t [] crossed) := by
  have h := valid.2
  have le := pre.length_le
  cases z with
  | path q => simp only [locScore]; omega
  | cover q id ss old =>
    obtain ⟨rfl, rfl⟩ := canon
    have within {x y : Bool} (h : x = true → y = true) : x.toNat ≤ y.toNat := by
      cases x with
      | false => exact Nat.zero_le _
      | true => rw [h rfl]; exact Nat.le_refl _
    have measure : old.measure = true → crossed.measure = true :=
      fun e => keeps.measure (by simp [Loc.crossed, Loc.throughMeasure, e])
    have content : old.content = true → crossed.content = true :=
      fun e => keeps.content (by simp [Loc.crossed, Loc.throughContent, e])
    have marks := Nat.add_le_add (within measure) (within content)
    have bound : q.steps.length ≤ n := h
    by_cases he : p.steps = q.steps
    · have same : q = p := by
        cases p; cases q
        simp only [Loc.root] at root
        simp_all
      have more : old.measure.toNat + old.content.toNat < crossed.measure.toNat + crossed.content.toNat := by
        have differ : old ≠ crossed := fun e => ne (by rw [same, e])
        obtain ⟨m, c⟩ := old
        obtain ⟨m', c'⟩ := crossed
        cases m <;> cases c <;> cases m' <;> cases c' <;> first
          | exact absurd rfl differ
          | decide
          | (cases measure rfl; done)
          | (cases content rfl; done)
      simp only [locScore, he]
      omega
    have lt : p.steps.length < q.steps.length := by
      obtain ⟨s, hs⟩ := pre
      change p.steps ++ s = q.steps at hs
      cases s with
      | nil => exact (he (by simpa using hs)).elim
      | cons a s => rw [← hs, List.length_append, List.length_cons]; omega
    simp only [locScore]
    omega

theorem contribute_progress [DecidableEq Ty] (hk : n ≤ k) (h : Slots b t n ls) (hl : Bounded b n l) :
    Progress List.length (total (locScore k)) (Slots b t) n ls (contribute t ls l) := by
  unfold contribute
  split
  · exact .same h
  let same := ls.filter (·.root == l.root)
  let rest := ls.filter (·.root != l.root)
  let p : RPlace Ty := ⟨l.root, Joins.anchor same l.known.steps⟩
  let cov := Loc.cover p t [] (l.crossed.or (crossedAny same))
  change Progress _ _ _ _ _ (if same.isEmpty then ls ++ [l.asOwn t] else
    if same == [cov] then ls else rest ++ [cov])
  split
  · rename_i he
    have fresh : ∀ z ∈ ls, z.root ≠ (l.asOwn t).root := by
      intro z hz eq
      have hr : (l.asOwn t).root = l.root := by cases l <;> rfl
      have hm : z ∈ same := List.mem_filter.mpr ⟨hz, by simp [eq, hr]⟩
      rw [List.isEmpty_iff.mp he] at hm
      contradiction
    have pos : 0 < locScore k (l.asOwn t) := by
      have hlen := hl.2
      cases l <;> simp only [Loc.known, Loc.asOwn, locScore] at * <;> omega
    refine ⟨by simp, .inr ?_, h.push (by cases l <;> exact hl) (by cases l <;> simp [Canonical, Loc.asOwn])
      fresh, by simp⟩
    simpa [total, List.sum_append] using pos
  split
  · exact .same h
  rename_i nonempty changed
  have one : ∃ z, same = [z] := by
    have len : same.length ≤ 1 := h.single _
    cases eq : same with
    | nil => simp [eq] at nonempty
    | cons z zs =>
      have e : zs = [] := List.length_eq_zero_iff.mp (by rw [eq, List.length_cons] at len; omega)
      exact ⟨z, by rw [e]⟩
  obtain ⟨z, hz⟩ := one
  have mem : z ∈ same := by simp [hz]
  have info := List.mem_filter.mp mem
  have hr : z.root = l.root := by simpa using info.2
  have pre : p.steps <+: z.known.steps := (Joins.anchor_pre same l.known.steps).2 _ mem
  have replace : ∀ d, Slots b t d ls → Slots b t d (rest ++ [cov]) := by
    intro d hd
    have hb := hd.bounds z info.1
    apply (hd.filter (·.root != l.root)).push
    · exact ⟨hr ▸ hb.1, Nat.le_trans pre.length_le hb.2⟩
    · exact ⟨rfl, rfl⟩
    · intro u hu
      exact bne_iff_ne.mp (List.mem_filter.mp hu).2
  refine ⟨?_, .inr ?_, replace n h, fun _ => replace⟩
  · have he : ls.length = rest.length + same.length := split_length _ _
    simp only [he, hz, List.length_append, List.length_singleton, Nat.le_refl]
  · have ne : z ≠ cov := by intro e; exact changed (by simp [hz, e])
    have lt : locScore k z < locScore k cov :=
      replace_score hk (h.bounds _ info.1) (h.form _ info.1) hr pre
        (Joins.crossed_of (.inr mem)) ne
    have he : total (locScore k) ls = total (locScore k) rest + total (locScore k) same :=
      split_root _ _ _
    rw [he, hz]
    simpa [total, List.sum_append] using lt

/-! ### A pair of roots has two positions, one for each path -/

def depRoots (d : SelectionDep Ty) := (d.target.root, d.selector.root)

def depScore (k : Nat) (d : SelectionDep Ty) :=
  locScore k d.target + locScore k d.selector

def depCanonical (t : Nat × String) (d : SelectionDep Ty) :=
  Canonical t d.target ∧ Canonical (t.1, "$keys" ++ t.2) d.selector

structure DepSlots (b : Body Ty) (t : Nat × String) (m : Nat) (ds : List (SelectionDep Ty)) : Prop where
  distinct : (ds.map depRoots).Nodup
  bounds : DepsWithin b m ds
  form : ∀ d ∈ ds, depCanonical t d

variable {ds : List (SelectionDep Ty)} {d : SelectionDep Ty}

theorem DepSlots.empty : DepSlots b t m [] := ⟨by simp, by simp [DepsWithin], by simp⟩

theorem DepSlots.push (h : DepSlots b t m ds) (hd : DepBounded b m d) (hc : depCanonical t d)
    (fresh : ∀ z ∈ ds, depRoots z ≠ depRoots d) : DepSlots b t m (ds ++ [d]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.map_singleton]
    apply List.nodup_append.mpr
    refine ⟨h.distinct, by simp, ?_⟩
    intro i hi j hj
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_singleton.mp hj]
    exact fresh z hz
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h.bounds z hz
    · rwa [List.mem_singleton.mp hz]
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h.form z hz
    · rwa [List.mem_singleton.mp hz]

theorem DepSlots.filter (h : DepSlots b t m ds) (p : SelectionDep Ty → Bool) :
    DepSlots b t m (ds.filter p) :=
  ⟨h.distinct.sublist (List.filter_sublist.map _),
    fun z hz => h.bounds z (List.mem_filter.mp hz).1,
    fun z hz => h.form z (List.mem_filter.mp hz).1⟩

theorem matching {z : SelectionDep Ty} : d.matchesRoots z = true ↔ depRoots z = depRoots d := by
  simp [SelectionDep.matchesRoots, depRoots]

theorem DepSlots.single (h : DepSlots b t m ds) (d : SelectionDep Ty) :
    (ds.filter d.matchesRoots).length ≤ 1 := by
  have sub : ((ds.filter d.matchesRoots).map depRoots) ⊆ [depRoots d] := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
    exact List.mem_singleton.mpr (matching.mp (List.mem_filter.mp hz).2)
  simpa using (h.filter d.matchesRoots).distinct.length_le_of_subset sub

theorem partition_deps (ds : List (SelectionDep Ty)) (d : SelectionDep Ty) (k : Nat) :
    let rest := ds.filter fun z => !d.matchesRoots z
    let same := ds.filter d.matchesRoots
    ds.length = rest.length + same.length ∧
    total (depScore k) ds = total (depScore k) rest + total (depScore k) same := by
  induction ds with
  | nil => simp [total]
  | cons z zs ih =>
    cases eq : d.matchesRoots z <;> simp [total, eq] at ih ⊢ <;> omega

/-- A side unchanged by the incoming path keeps its score. The other
possibility is a cover of the old path at an equal or shorter prefix. -/
theorem summarize_step [DecidableEq Ty] {z : Loc Ty} (hk : n ≤ k)
    (valid : Bounded b n z) (canon : Canonical t z) (root : z.root = l.root) :
    let y := summarizePart t [z] l
    (∀ m, Bounded b m z → Bounded b m y) ∧ Canonical t y ∧
      (z = y ∨ locScore k z < locScore k y) := by
  simp only [summarizePart, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    List.all_cons, List.all_nil, Bool.and_true, List.foldl_cons, List.foldl_nil]
  split
  · rename_i eq
    rw [← eq_of_beq eq]
    exact ⟨fun _ h => h, canon, Or.inl rfl⟩
  have pre := (Joins.common_pre l.known.steps z.known.steps).2
  refine ⟨fun _ h => ⟨root ▸ h.1, Nat.le_trans pre.length_le h.2⟩, ⟨rfl, rfl⟩, ?_⟩
  by_cases eq : z = .cover ⟨l.root, commonPrefix l.known.steps z.known.steps⟩ t []
      (l.crossed.or (crossedAny [z]))
  · exact .inl eq
  · exact .inr (replace_score hk valid canon root pre
      (Joins.crossed_of (.inr (List.mem_singleton_self z))) eq)

theorem asOwn_info (t : Nat × String) (k : Nat) {z : Loc Ty} (hk : n ≤ k) (h : Bounded b n z) :
    (z.asOwn t).root = z.root ∧ Bounded b n (z.asOwn t) ∧ Canonical t (z.asOwn t) ∧
      0 < locScore k (z.asOwn t) := by
  have len := h.2
  cases z <;> refine ⟨rfl, h, ?_, ?_⟩ <;>
    simp only [Loc.known, Loc.asOwn, Canonical, locScore] at * <;> first | trivial | omega | exact ⟨rfl, rfl⟩

theorem dep_progress [DecidableEq Ty] {j : Nat} {name : String} (hk : n ≤ k)
    (h : DepSlots b (j, name) n ds) (hd : DepBounded b n d) :
    Progress List.length (total (depScore k)) (DepSlots b (j, name)) n ds
      (contributeDep j name ds d) := by
  unfold contributeDep
  split
  · exact .same h
  let same := ds.filter d.matchesRoots
  let rest := ds.filter fun z => !d.matchesRoots z
  let pair := d.summary j name same
  change Progress _ _ _ _ _ (if same == [pair] then ds else rest ++ [pair])
  split
  · exact .same h
  rename_i changed
  have size : same.length ≤ 1 := h.single d
  obtain ⟨count, score⟩ := partition_deps ds d k
  change ds.length = rest.length + same.length at count
  change total _ ds = total _ rest + total _ same at score
  have fresh (y : SelectionDep Ty) (hy : depRoots y = depRoots d) :
      ∀ z ∈ rest, depRoots z ≠ depRoots y := by
    intro z hz eq
    have no := (List.mem_filter.mp hz).2
    simp [matching.mpr (eq.trans hy)] at no
  cases eq : same with
  | nil =>
    have shape : pair = ⟨d.target.asOwn (j, name), d.selector.asOwn (j, "$keys" ++ name)⟩ := by
      unfold pair
      rw [eq]
      rfl
    obtain ⟨rt, bt, ct, pt⟩ := asOwn_info (j, name) k hk hd.1
    obtain ⟨rs, bs, cs, ps⟩ := asOwn_info (j, "$keys" ++ name) k hk hd.2
    have root : depRoots pair = depRoots d := by rw [shape]; exact Prod.ext rt rs
    have valid : DepSlots b (j, name) n (rest ++ [pair]) := by
      refine (h.filter _).push ?_ ?_ (fresh pair root)
      · rw [shape]; exact ⟨bt, bs⟩
      · rw [shape]; exact ⟨ct, cs⟩
    have pos : 0 < depScore k pair := by
      rw [shape]
      exact Nat.lt_of_lt_of_le pt (Nat.le_add_right _ _)
    rw [eq] at count score
    refine ⟨by simp at count ⊢; omega, .inr ?_, valid, ?_⟩
    · rw [score]; simpa [total, List.sum_append] using pos
    · simp at count ⊢; omega
  | cons z zs =>
    have one : same = [z] := by
      rw [eq, List.length_cons] at size
      rw [eq, List.length_eq_zero_iff.mp (show zs.length = 0 by omega)]
    have mem : z ∈ same := by simp [one]
    have hz := (List.mem_filter.mp mem).1
    have roots := matching.mp (List.mem_filter.mp mem).2
    have ht := summarize_step (l := d.target) hk (h.bounds z hz).1 (h.form z hz).1 (congrArg Prod.fst roots)
    have hs := summarize_step (l := d.selector) hk (h.bounds z hz).2 (h.form z hz).2 (congrArg Prod.snd roots)
    let y : SelectionDep Ty := ⟨summarizePart (j, name) [z.target] d.target,
      summarizePart (j, "$keys" ++ name) [z.selector] d.selector⟩
    have shape : pair = y := by unfold pair; rw [one]; rfl
    have root : depRoots pair = depRoots d := by
      have sr (t : Nat × String) (xs : List (Loc Ty)) (u : Loc Ty) :
          (summarizePart t xs u).root = u.root := by
        unfold summarizePart
        split
        · cases u <;> rfl
        split <;> rfl
      simp only [pair, SelectionDep.summary, depRoots, sr]
    have replace : ∀ m, DepSlots b (j, name) m ds → DepSlots b (j, name) m (rest ++ [pair]) := by
      intro m old
      refine (old.filter _).push ?_ ?_ (fresh pair root)
      · rw [shape]
        exact ⟨ht.1 m (old.bounds z hz).1, hs.1 m (old.bounds z hz).2⟩
      · rw [shape]
        exact ⟨ht.2.1, hs.2.1⟩
    have lt : depScore k z < depScore k pair := by
      have ne : z ≠ y := fun e => changed (by rw [one, shape, e]; simp)
      rw [shape]
      change locScore k z.target + locScore k z.selector < locScore k y.target + locScore k y.selector
      have a : z.target = y.target ∨ locScore k z.target < locScore k y.target := ht.2.2
      have b' : z.selector = y.selector ∨ locScore k z.selector < locScore k y.selector := hs.2.2
      rcases a with a | a <;> rcases b' with b' | b'
      · apply False.elim
        apply ne
        exact (congrArg (fun v => SelectionDep.mk v z.selector) a).trans
          (congrArg (SelectionDep.mk y.target) b')
      · rw [a]; omega
      · rw [b']; omega
      · omega
    refine ⟨by rw [count, one, List.length_append]; exact Nat.le_refl _, .inr ?_, replace n h,
      fun _ => replace⟩
    rw [score, one]
    simpa [total, List.sum_append] using lt

end Kernel.Static

namespace Kernel.Static

/-! ### One holder, then all holders of a header -/

variable {Ty : Type} {b : Body Ty} {j n k : Nat} {old cur : List (Holder Ty)}
  {backs : List (AState Ty)} {g x : Holder Ty}

def occupied (x : Holder Ty) := x.targets.length + 2 * x.dependencies.length

def holderScore (k : Nat) (x : Holder Ty) :=
  total (locScore k) x.targets + total (depScore k) x.dependencies + (if x.invalid.isSome then 2 else 1) +
    (if x.capturedRange then 0 else 1) + (if x.bound then 0 else 1)

def Stored (b : Body Ty) (j n : Nat) (x : Holder Ty) :=
  x.name ∈ vars b ∧ Slots b (j, x.name) n x.targets ∧ DepSlots b (j, x.name) n x.dependencies

def Header (b : Body Ty) (j n : Nat) (hs : List (Holder Ty)) :=
  (hs.map Holder.name).Nodup ∧ Every (Stored b j) n hs

theorem Header.fits (h : Header b j n old) : Fits b n old :=
  ⟨h.1, fun x hx => (h.2 x hx).1, fun x hx => (h.2 x hx).2.1.bounds,
    fun x hx => (h.2 x hx).2.2.bounds⟩

theorem Header.mono (h : Header b j n old) {d : Nat} (le : n ≤ d) : Header b j d old := by
  refine ⟨h.1, ?_⟩
  intro x hx
  obtain ⟨hn, hs, hd⟩ := h.2 x hx
  exact ⟨hn, {hs with bounds := hs.bounds.mono le}, {hd with bounds := hd.bounds.mono le}⟩

theorem Header.lookup (h : Header b j n old) (hx : x ∈ old) :
    old.find? (·.name == x.name) = some x := by
  have dist := h.1
  clear h
  induction old with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp dist
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have ne : y.name ≠ x.name := fun e => fresh (e.symm ▸ List.mem_map_of_mem hx)
      simp [ne, ih hx tail]

/-- Invalidity keeps its reason, and the guarantees of a captured range and of
a binding on every way can only be lost. These changes, as the targets' and dependencies' growth, advance the
summary's score. This is needed for equality of the lists compared by `settle`. -/
theorem update_holder {ls : List (Loc Ty)} {ds : List (SelectionDep Ty)} {why : Option String}
    {capturedRange bound : Bool}
    (h : Stored b j n x)
    (p : Progress List.length (total (locScore k)) (Slots b (j, x.name)) n x.targets ls)
    (q : Progress List.length (total (depScore k)) (DepSlots b (j, x.name)) n x.dependencies ds)
    (keep : ∀ w, x.invalid = some w → why = some w)
    (keepRange : capturedRange = true → x.capturedRange = true)
    (keepBound : bound = true → x.bound = true) :
    Progress occupied (holderScore k) (Stored b j) n x
      {x with targets := ls, dependencies := ds, invalid := why, capturedRange, bound} := by
  have pl := p.more
  have ql := q.more
  refine ⟨by simp only [occupied]; omega, ?_, ⟨h.1, p.valid, q.valid⟩, ?_⟩
  · have flag : x.invalid = why ∨
        (if x.invalid.isSome then 2 else 1 : Nat) < (if why.isSome then 2 else 1 : Nat) := by
      cases hi : x.invalid with
      | some w => exact .inl (keep w hi).symm
      | none => cases why <;> simp
    have rangeFlag : x.capturedRange = capturedRange ∨
        (if x.capturedRange then 0 else 1 : Nat) < (if capturedRange then 0 else 1 : Nat) := by
      cases hx : x.capturedRange <;> cases hr : capturedRange <;> simp_all
    have boundFlag : x.bound = bound ∨
        (if x.bound then 0 else 1 : Nat) < (if bound then 0 else 1 : Nat) := by
      cases hx : x.bound <;> cases hr : bound <;> simp_all
    simp only [holderScore]
    rcases p.strict with rfl | pt <;> rcases q.strict with rfl | qt <;> rcases flag with rfl | wt <;>
      rcases rangeFlag with rfl | rt <;> rcases boundFlag with rfl | bt
    · exact .inl rfl
    all_goals right; omega
  · intro eq d hd
    simp only [occupied] at eq
    exact ⟨hd.1, p.kept (by omega) d hd.2.1, q.kept (by omega) d hd.2.2⟩

variable [DecidableEq Ty]

theorem add_progress (hk : n ≤ k) (h : Stored b j n x) (name : x.name = g.name)
    {s : AState Ty} (hs : Holds b n s) :
    Progress occupied (holderScore k) (Stored b j) n x (addBack g j x s) := by
  let y := (s.holders.find? (·.name == g.name)).getD (unboundOnEdge {name := g.name, targets := []})
  have hy : Within b n y.targets := by
    unfold y
    cases hf : s.holders.find? (·.name == g.name) with
    | none => simp [unboundOnEdge, Within]
    | some u => exact Fits.limits hs u (List.mem_of_find?_eq_some hf)
  have hy' : DepsWithin b n y.dependencies := by
    unfold y
    cases hf : s.holders.find? (·.name == g.name) with
    | none => simp [unboundOnEdge, DepsWithin]
    | some u => exact Fits.deps hs u (List.mem_of_find?_eq_some hf)
  unfold addBack
  apply update_holder h
  · rw [← name]
    apply Progress.fold h.2.1
    intro _ hu l hl
    rw [name] at hl
    exact contribute_progress hk hu (hy l (List.mem_filter.mp hl).1)
  · rw [← name]
    apply Progress.fold h.2.2
    intro _ hu d hd
    rw [name] at hd
    exact dep_progress hk hu (hy' d (List.mem_filter.mp hd).1)
  · intro w hw
    simp [hw]
  · intro kept
    exact (Bool.and_eq_true_iff.mp kept).1
  · intro kept
    exact (Bool.and_eq_true_iff.mp kept).1

def previous (old : List (Holder Ty)) (g : Holder Ty) :=
  (old.find? (·.name == g.name)).getD { name := g.name, targets := [], capturedRange := true }

theorem summary_progress (hk : n ≤ k) (h : Header b j n old) (hn : g.name ∈ vars b)
    (hb : ∀ s ∈ backs, Holds b n s) :
    (summarizeHolder old j backs g).name = g.name ∧
      Progress occupied (holderScore k) (Stored b j) n (previous old g) (summarizeHolder old j backs g) := by
  have init : (previous old g).name = g.name ∧ Stored b j n (previous old g) := by
    unfold previous
    cases he : old.find? (·.name == g.name) with
    | none => exact ⟨rfl, hn, Slots.empty, DepSlots.empty⟩
    | some y => exact ⟨by simpa using List.find?_some he, h.2 y (List.mem_of_find?_eq_some he)⟩
  unfold summarizeHolder
  apply Joins.fold_inv (fun u => u.name = g.name ∧
    Progress occupied (holderScore k) (Stored b j) n (previous old g) u) ⟨init.1, .same init.2⟩
  intro u hu s hs
  exact ⟨hu.1, hu.2.trans (add_progress hk hu.2.valid hu.1 (hb _ hs))⟩

theorem header_progress (hk : n ≤ k) (h : Header b j n old) (hc : Fits b n cur)
    (hb : ∀ s ∈ backs, Holds b n s) :
    Progress (total occupied) (total (holderScore k)) (Header b j) n old
      (keepHolders old (headerHolders old cur j backs)) := by
  let new := headerHolders old cur j backs
  let update := fun x : Holder Ty => (new.find? (·.name == x.name)).getD x
  let extra := new.filter fun y => !old.any (·.name == y.name)
  have item : ∀ y ∈ new, ∃ g ∈ cur, y.name = g.name ∧
      Progress occupied (holderScore k) (Stored b j) n (previous old g) y := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
    exact ⟨g, hg, summary_progress hk h (hc.names g hg) hb⟩
  have step : ∀ x ∈ old, (update x).name = x.name ∧
      Progress occupied (holderScore k) (Stored b j) n x (update x) := by
    intro x hx
    unfold update
    cases he : new.find? (·.name == x.name) with
    | none => exact ⟨rfl, .same (h.2 x hx)⟩
    | some y =>
      have eq : y.name = x.name := by simpa using List.find?_some he
      obtain ⟨g, _, name, p⟩ := item _ (List.mem_of_find?_eq_some he)
      unfold previous at p
      rw [← name, eq, h.lookup hx] at p
      exact ⟨eq, p⟩
  have extra_ok : ∀ y ∈ extra, Stored b j n y ∧ 0 < holderScore k y ∧
      (occupied y = 0 → ∀ d, Stored b j d y) := by
    intro y hy
    obtain ⟨_, _, _, p⟩ := item _ (List.mem_filter.mp hy).1
    refine ⟨p.valid, by unfold holderScore; split <;> omega, ?_⟩
    intro zero d
    unfold occupied at zero
    have empty : y.targets = [] := List.length_eq_zero_iff.mp (by omega)
    have deps : y.dependencies = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨p.valid.1, by rw [empty]; exact Slots.empty, by rw [deps]; exact DepSlots.empty⟩
  have prog := (Progress.map update old (fun x hx => (step x hx).2)).append extra extra_ok
  have distinct : ((old.map update ++ extra).map Holder.name).Nodup := by
    have left := h.fits.map update (fun x hx => (step x hx).1)
      (fun x hx => (step x hx).2.valid.2.1.bounds)
      (fun x hx => (step x hx).2.valid.2.2.bounds)
    have right : Fits b n new := by
      apply hc.map
      · exact fun g hg => (summary_progress hk h (hc.names _ hg) hb).1
      · exact fun g hg => (summary_progress hk h (hc.names _ hg) hb).2.valid.2.1.bounds
      · exact fun g hg => (summary_progress hk h (hc.names _ hg) hb).2.valid.2.2.bounds
    refine Fits.distinct (left.append (right.filter _) ?_)
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    rw [(step u hu).1]
    intro eq
    have yes : old.any (·.name == y.name) = true := List.any_eq_true.mpr ⟨_, hu, by simp [eq]⟩
    have no := (List.mem_filter.mp hy).2
    simp [yes] at no
  exact ⟨prog.more, prog.strict, ⟨distinct, prog.valid⟩,
    fun he d hd => ⟨distinct, prog.kept he d hd.2⟩⟩

end Kernel.Static

namespace Kernel.Static

/-! ### All loop heads together -/

variable {Ty : Type} {b : Body Ty} {n k : Nat}

abbrev Row (Ty : Type) := Nat × List (Holder Ty)

def rowOK (b : Body Ty) (n : Nat) (r : Row Ty) := Header b r.1 n r.2

def filled (r : Row Ty) := total occupied r.2

def points (k : Nat) (r : Row Ty) := total (holderScore k) r.2

def width (b : Body Ty) := (roots b).length + 2 * (roots b).length * (roots b).length

def slots (b : Body Ty) := b.nodes.length * (vars b).length * width b

def grow (b : Body Ty) := growth (b.nodes.flatMap (·.evs))

def ceiling (b : Body Ty) := grow b * (slots b + 1)

def limit (b : Body Ty) :=
  4 * b.nodes.length * (vars b).length + slots b * (ceiling b + 4)

def depth (b : Body Ty) (ex : Joins.Summaries Ty) := grow b * total filled ex

def Ready (b : Body Ty) (ex : Joins.Summaries Ty) :=
  Every (rowOK b) (depth b ex) ex

def rows (b : Body Ty) (f : Nat → List (Holder Ty)) : Joins.Summaries Ty :=
  (heads b).map fun j => (j, f j)

theorem flat_length {α β : Type} (f : α → List β) (xs : List α) :
    (xs.flatMap f).length = (xs.map fun x => (f x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem fuel_eq (b : Body Ty) : summaryFuel b = limit b + 2 := by
  simp only [summaryFuel, limit, ceiling, grow, slots, width, growth, vars, roots,
    List.length_append, List.length_map, flat_length, add_sum, Nat.zero_add]

theorem rows_length (b : Body Ty) (f : Nat → List (Holder Ty)) :
    (rows b f).length ≤ b.nodes.length := by
  unfold rows heads
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem holder_count {j : Nat} {hs : List (Holder Ty)} (h : Header b j n hs) :
    hs.length ≤ (vars b).length := by
  have hsub : hs.map Holder.name ⊆ vars b := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    exact h.fits.names x hx
  simpa using h.1.length_le_of_subset hsub

theorem slot_count {j : Nat} {x : Holder Ty} (h : Stored b j n x) :
    occupied x ≤ width b := by
  have hsub : x.targets.map Loc.root ⊆ roots b := by
    intro u hu
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu
    exact (h.2.1.bounds l hl).1
  have ht : x.targets.length ≤ (roots b).length := by
    simpa using h.2.1.distinct.length_le_of_subset hsub
  let pairs := fun xs : List SRoot => xs.flatMap fun r => (roots b).map (Prod.mk r)
  have size (xs : List SRoot) : (pairs xs).length = xs.length * (roots b).length := by
    induction xs with
    | nil => simp [pairs]
    | cons z zs ih => simp [pairs, Nat.succ_mul, Nat.add_comm] at ih ⊢; omega
  have sub : x.dependencies.map depRoots ⊆ pairs (roots b) := by
    intro u hu
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
    obtain ⟨t, s⟩ := h.2.2.bounds d hd
    exact List.mem_flatMap.mpr ⟨_, t.1, List.mem_map.mpr ⟨_, s.1, rfl⟩⟩
  have hs := h.2.2.distinct.length_le_of_subset sub
  rw [List.length_map, size] at hs
  unfold occupied width
  rw [Nat.mul_assoc]
  exact Nat.add_le_add ht (Nat.mul_le_mul_left _ hs)

theorem depth_limit {f : Nat → List (Holder Ty)} (h : Ready b (rows b f)) :
    depth b (rows b f) + grow b ≤ ceiling b := by
  have per : ∀ r ∈ rows b f, filled r ≤ (vars b).length * width b := by
    intro r hr
    have hd : Header b r.1 _ r.2 := h r hr
    exact Nat.le_trans (total_le occupied _ (fun x hx => slot_count (hd.2 x hx)))
      (Nat.mul_le_mul_right _ (holder_count hd))
  have bound : total filled (rows b f) ≤ slots b := by
    unfold slots
    rw [Nat.mul_assoc]
    exact Nat.le_trans (total_le filled _ per) (Nat.mul_le_mul_right _ (rows_length b f))
  unfold depth ceiling
  rw [Nat.mul_succ]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _

theorem score_limit {f : Nat → List (Holder Ty)} (h : Ready b (rows b f)) :
    total (points (ceiling b)) (rows b f) ≤ limit b := by
  let cap := width b * (ceiling b + 4) + 4
  have per : ∀ r ∈ rows b f, points (ceiling b) r ≤ (vars b).length * cap := by
    intro r hr
    have hd : Header b r.1 _ r.2 := h r hr
    refine Nat.le_trans (total_le _ _ ?_) (Nat.mul_le_mul_right _ (holder_count hd))
    intro x hx
    have unit (l : Loc Ty) : locScore (ceiling b) l ≤ ceiling b + 4 := by
      cases l with
      | path => simp only [locScore]; omega
      | cover p _ _ crossed =>
        have one : crossed.measure.toNat ≤ 1 := Bool.toNat_le _
        have two : crossed.content.toNat ≤ 1 := Bool.toNat_le _
        simp only [locScore]
        omega
    have below : total (locScore (ceiling b)) x.targets + total (depScore (ceiling b)) x.dependencies ≤
        width b * (ceiling b + 4) := by
      apply Nat.le_trans _ (Nat.mul_le_mul_right _ (slot_count (hd.2 x hx)))
      unfold occupied
      rw [Nat.add_mul, Nat.mul_comm 2, Nat.mul_assoc]
      exact Nat.add_le_add (total_le _ _ (fun l _ => unit l)) (total_le _ _ (fun d _ => by
        unfold depScore
        rw [Nat.two_mul]
        exact Nat.add_le_add (unit d.target) (unit d.selector)))
    unfold holderScore cap
    split <;> split <;> split <;> omega
  have he : b.nodes.length * ((vars b).length * cap) = limit b := by
    unfold limit slots cap
    rw [← Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm]
    ac_rfl
  rw [← he]
  exact Nat.le_trans (total_le _ _ per) (Nat.mul_le_mul_right _ (rows_length b f))

variable [DecidableEq Ty]

def nextAt (b : Body Ty) (po : PassOut Ty) (ex : Joins.Summaries Ty) (j : Nat) :=
  let cur := (((po.ins[j]?).bind id).map (·.holders)).getD []
  let old := summaryAt ex j
  keepHolders old (headerHolders old cur j ((Joins.backs b po j).map (AState.atHeader j (reboundAt b j))))

theorem row_progress {po : PassOut Ty} {ex : Joins.Summaries Ty} (hk : n ≤ k)
    (hp : PassFits b n po) (r : Row Ty) (hr : rowOK b n r) (he : summaryAt ex r.1 = r.2) :
    Progress filled (points k) (rowOK b) n r (r.1, nextAt b po ex r.1) := by
  have hi : Fits b n ((((po.ins[r.1]?).bind id).map (·.holders)).getD []) := by
    cases eq : (po.ins[r.1]?).bind id with
    | none => exact Fits.nil
    | some a => exact hp.ins.read eq
  have hb : ∀ a ∈ (Joins.backs b po r.1).map (AState.atHeader r.1 (reboundAt b r.1)),
      Holds b n a := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, _, eq⟩ := List.mem_filterMap.mp hs
    exact Fits.header (hp.outs.read eq) _ _
  unfold nextAt
  rw [he]
  have p := header_progress hk hr hi hb
  exact ⟨p.more, p.strict.imp_left (fun eq => Prod.ext rfl eq), p.valid, p.kept⟩

/-- On the first round the previous list is empty. For accounting give
it one empty row per head, with the same lookup result as the empty list. -/
theorem round (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool)
    (ex : Joins.Summaries Ty) (f : Nat → List (Holder Ty))
    (h : Ready b (rows b f))
    (read : ∀ j ∈ heads b, summaryAt ex j = f j)
    (fits : ∀ j, Fits b (depth b (rows b f)) (summaryAt ex j)) :
    let out := nextSummaries b (runPass tc pr b ex) ex
    Ready b out ∧ (rows b f = out ∨ total (points (ceiling b)) (rows b f) < total (points (ceiling b)) out) := by
  let po := runPass tc pr b ex
  let d := depth b (rows b f)
  let update := fun r : Row Ty => (r.1, nextAt b po ex r.1)
  have hp : PassFits b (d + grow b) po := pass tc pr b ex fits
  have p : Progress (total filled) (total (points (ceiling b))) (Every (rowOK b))
      (d + grow b) (rows b f) ((rows b f).map update) := by
    apply Progress.map
    intro r hr
    have hr' : Header b r.1 d r.2 := h r hr
    apply row_progress (depth_limit h) hp r (hr'.mono (Nat.le_add_right _ _))
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    exact read j hj
  have eq : (rows b f).map update = nextSummaries b po ex := by
    unfold rows
    rw [List.map_map]
    rfl
  rw [eq] at p
  refine ⟨?_, p.strict⟩
  let out := nextSummaries b po ex
  rcases Nat.eq_or_lt_of_le p.more with same | lt
  · have dd : depth b out = d := congrArg (grow b * ·) same.symm
    change Every (rowOK b) (depth b out) out
    rw [dd]
    exact p.kept same d h
  · have le : d + grow b ≤ depth b out := by
      change grow b * total filled (rows b f) + grow b ≤ _
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ lt
    exact fun r hr => Header.mono (p.valid r hr) le

omit [DecidableEq Ty] in
theorem lookup_fits {ex : Joins.Summaries Ty} (h : Ready b ex) (j : Nat) :
    Fits b (depth b ex) (summaryAt ex j) := by
  unfold summaryAt
  cases he : ex.find? (·.1 == j) with
  | none => exact Fits.nil
  | some r => exact Header.fits (h r (List.mem_of_find?_eq_some he))

/-- Once the head list is present, each pass either returns or consumes
at least one point of the remaining score bound. -/
theorem finish (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty) (fuel : Nat)
    (f : Nat → List (Holder Ty)) (h : Ready b (rows b f))
    (enough : limit b < fuel + total (points (ceiling b)) (rows b f)) :
    (settle tc pr b fuel (rows b f)).2.2 = true := by
  induction fuel generalizing f with
  | zero =>
    have := score_limit h
    omega
  | succ n ih =>
    have step := round tc pr (rows b f) f h (fun _ hj => Joins.summary_map hj) (lookup_fits h)
    rw [settle]
    split
    · rfl
    rename_i diff
    have inc := step.2.resolve_left (fun eq => diff (beq_iff_eq.mpr eq.symm))
    exact ih (nextAt b (runPass tc pr b (rows b f)) (rows b f)) step.1
      (by change limit b < n + total (points (ceiling b))
            (nextSummaries b (runPass tc pr b (rows b f)) (rows b f))
          omega)

end Kernel.Static

namespace Kernel
open Static in
theorem headerSummaryConverges : HeaderSummaryConverges := by
  intro Ty inst tc pr b
  have seed : Ready b (rows b (fun _ => [])) := by
    intro r hr
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨by simp, by simp [Every]⟩
  have step := Static.round tc pr [] _ seed (fun _ _ => rfl) (fun _ => Fits.nil)
  change (settle tc pr b (summaryFuel b) []).2.2 = true
  rw [fuel_eq, settle]
  split
  · rfl
  · exact finish tc pr b (limit b + 1) (nextAt b (runPass tc pr b []) []) step.1 (by omega)

end Kernel
