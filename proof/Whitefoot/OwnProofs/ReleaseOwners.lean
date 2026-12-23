import Whitefoot.OwnProofs.Handles
import Whitefoot.OwnProofs.StartStore
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.Joins
import Std.Data.String.ToNat

/-!
# Part L4, block H, part 2 (#1037) — scope exits and returns

The store in both clauses is the one after the row, even when the input
order prevents its control from committing. At that point `ownersLive`
allows a root awaiting a release of a part, and an argument temporary
awaiting a self transfer.
-/

namespace Kernel.ReleaseOwners

variable {Ty : Type}

/-! ## A release of a part comes with the release of its root -/

private def Under (x : String) (l : Loc Ty) : Prop :=
  ∃ ss, l = .path ⟨.binding x, ss⟩ ∧ StepR.deref ∉ ss

/-! A part must still have the release of its owner ahead of it when
it is processed. The property of the name is independent of which
part is next. -/
def Ordered (ok : String → Prop) (rs : List (Loc Ty × Ty)) : Prop :=
  ∀ i l t, (l, t) ∈ rs.drop i →
    ∃ x, ok x ∧ Under x l ∧ ∃ u, (bindingLoc x, u) ∈ rs.drop i

variable {ok : String → Prop}

theorem Ordered.empty : Ordered (Ty := Ty) ok [] := by simp [Ordered]

private theorem whole (x : String) (t : Ty) (hx : ok x) : Ordered ok [(bindingLoc x, t)] := by
  intro i l u h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (List.mem_of_mem_drop h))
  exact ⟨x, hx, ⟨[], rfl, by simp⟩, _, h⟩

theorem Ordered.append {rs ss : List (Loc Ty × Ty)} (h : Ordered ok rs) (g : Ordered ok ss) :
    Ordered ok (rs ++ ss) := by
  intro i l t ht
  rcases Nat.le_total i rs.length with le | ge
  · rw [List.drop_append_of_le_length le] at ht ⊢
    rcases List.mem_append.mp ht with h₁ | h₂
    · obtain ⟨x, hx, hu, u, hm⟩ := h i _ _ h₁
      exact ⟨x, hx, hu, u, List.mem_append_left _ hm⟩
    · obtain ⟨x, hx, hu, u, hm⟩ := g 0 _ _ h₂
      exact ⟨x, hx, hu, u, List.mem_append_right _ hm⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ge
    rw [← List.drop_drop, List.drop_append_length] at ht ⊢
    exact g n l t ht

private theorem flat {α : Type} (xs : List α) (f : α → List (Loc Ty × Ty))
    (h : ∀ x ∈ xs, Ordered ok (f x)) : Ordered ok (xs.flatMap f) := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    exact (h x List.mem_cons_self).append (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem bindings {α : Type} (xs : List α) (f : α → Option (Loc Ty × Ty))
    (h : ∀ i l t, f i = some (l, t) → ∃ x, ok x ∧ l = bindingLoc x) :
    Ordered ok (xs.filterMap f) := by
  intro j l t hm
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp (List.mem_of_mem_drop hm)
  obtain ⟨x, hx, rfl⟩ := h i l t hi
  exact ⟨x, hx, ⟨[], rfl, by simp⟩, t, hm⟩

variable [DecidableEq Ty]

omit [DecidableEq Ty] in
private theorem sibling_paths (c : Ctx Ty) (x : String) (t : Ty) (pre ss : List (StepR Ty))
    (hp : .deref ∉ pre) (hs : .deref ∉ ss) :
    ∀ a ∈ siblingReleases.go c x t pre ss, Under x a.1 := by
  induction ss generalizing t pre with
  | nil => simp [siblingReleases.go]
  | cons s ss ih =>
    have hne : StepR.deref ≠ s := fun e => hs (List.mem_cons.mpr (.inl e))
    have hpre : StepR.deref ∉ pre ++ [s] := by simp [hp, hne]
    intro a h
    have deeper (w : Ty) := ih w _ hpre (fun h => hs (List.mem_cons_of_mem _ h)) a
    cases hw : stepTy c.tc t s <;> cases s <;>
      simp only [siblingReleases.go, hw, mem_sibling_walk, List.not_mem_nil, false_or] at h
    all_goals try exact deeper _ h
    all_goals try
      refine Or.elim h ?_ (deeper _)
      clear h
      intro h
    all_goals
      obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp h
      split at hk
      · contradiction
      obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hk
      exact ⟨_, rfl, by simp [hp]⟩

private theorem siblings (c : Ctx Ty) (p : RPlace Ty)
    (allow : ∀ x, ownRoot c p = some x → p.steps.isEmpty ≠ true → ok x) :
    Ordered ok (siblingReleases c p) := by
  unfold siblingReleases
  split
  · rename_i x _ hx _
    have hd : StepR.deref ∉ p.steps := by
      unfold ownRoot at hx
      split at hx <;> try contradiction
      split at hx <;> try contradiction
      rename_i h
      simpa using (Bool.and_eq_true_iff.mp h).2
    split
    · exact .empty
    rename_i nonempty
    split
    · rename_i t _ _
      intro i l u h
      let parts := siblingReleases.go c x t [] p.steps
      have le : i ≤ parts.length := by
        apply Nat.le_of_not_gt
        intro gt
        have hn : (parts ++ [(bindingLoc x, t)]).length ≤ i := by rw [List.length_append, List.length_singleton]; omega
        rw [List.drop_eq_nil_of_le hn] at h
        contradiction
      rw [List.drop_append_of_le_length le] at h ⊢
      refine ⟨x, allow x hx nonempty, ?_, t, List.mem_append_right _ (List.mem_singleton_self _)⟩
      rcases List.mem_append.mp h with h | h
      · exact sibling_paths c x t [] p.steps (by simp) hd _ (List.mem_of_mem_drop h)
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact ⟨[], rfl, by simp⟩
    · exact .empty
  · exact .empty

theorem ordered_event (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty)
    (move : ∀ p, Leaf.use p .move ∈ e.operands → ∀ x, ownRoot c p = some x →
      p.steps.isEmpty ≠ true → ok x)
    (old : ok (tempName "old" k)) (covered : ∀ i, ok (coverName k i)) :
    Ordered ok (evTempReleases c a k e) := by
  have leaf : ∀ l ∈ e.operands, Ordered ok (leafSiblings c l) := by
    intro l hl
    cases l with
    | lit => exact .empty
    | use p sp =>
      cases sp with
      | bare => exact .empty
      | move => exact siblings c p (move p hl)
  have args (xs : List (Arg Ty)) (eq : e.operands = ownOperands xs) :
      Ordered ok (xs.flatMap fun
        | .own l => leafSiblings c l
        | .ref _ => []) := by
    apply flat
    intro arg hm
    cases arg with
    | own l => exact leaf l (by rw [eq]; exact List.mem_filterMap.mpr ⟨.own l, hm, rfl⟩)
    | ref => exact .empty
  cases e with
  | init | share | start => exact flat _ _ leaf
  | call _ xs _ _ _ | update _ _ xs _ => exact args xs rfl
  | ret src _ => cases src <;> first | exact .empty | exact flat _ _ leaf
  | assign p s =>
    simp only [evTempReleases]
    split
    · exact (flat s.leaves (leafSiblings c) leaf).append (whole _ _ old)
    · exact flat _ _ leaf
  | select l _ _ _ | destructure l _ _ =>
    simp only [evTempReleases]
    apply (leaf l List.mem_cons_self).append
    split
    · apply bindings
      intro i l t h
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, covered i, (Prod.mk.inj he).1.symm⟩
    · exact .empty
  | _ => exact .empty

omit [DecidableEq Ty] in
theorem ordered_edge (b : Body Ty) (a : AState Ty) (scopes : List (List String))
    (exit : ∀ x ∈ scopes.flatten, b.isOwn x = true → ok x) :
    Ordered ok ((edgeReleases b a scopes).map fun (x, t) => (bindingLoc x, t)) := by
  intro i l t h
  obtain ⟨⟨x, u⟩, hx, he⟩ := List.mem_map.mp (List.mem_of_mem_drop h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  refine ⟨x, ?_, ⟨[], rfl, by simp⟩, u, h⟩
  obtain ⟨sc, hs, hm⟩ := List.mem_flatMap.mp hx
  obtain ⟨y, hy, hd⟩ := List.mem_filterMap.mp hm
  split at hd <;> try contradiction
  rename_i ty decl
  split at hd <;> try contradiction
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hd)
  exact exit _ (List.mem_flatten.mpr ⟨sc, hs, List.mem_reverse.mp hy⟩) (by simp [Body.isOwn, decl])

private abbrev Complete (rs : List (Loc Ty × Ty)) := Ordered (fun _ => True) rs

private theorem node_complete (c : Ctx Ty) (k : Nat) (a : AState Ty) (es : List (Ev Ty)) :
    Complete (nodeReleasesFrom c k a es).1 := by
  induction es generalizing k a with
  | nil => exact Ordered.empty
  | cons e es ih =>
    have both := (ordered_event (ok := fun _ => True) c a k e (by intros; trivial) trivial
      (fun _ => trivial)).append (ih (k + 1) (evStep c a e).1)
    cases es with
    | cons f es => cases e <;> simp only [nodeReleasesFrom] <;> exact both
    | nil =>
      cases e <;> simp only [nodeReleasesFrom] <;> try exact both
      exact ordered_edge c.body a _ (by intros; trivial)

private abbrev Releases := List (Place × (Owned → List ObjId))

variable {tc : TypeCells Ty} {val : Valuation} {store : Store} {act : ActId}
  {ls : List (Loc Ty × Ty)} {rs : Releases}

omit [DecidableEq Ty] in
/-- The matching relates membership in both directions, even if some
places no longer hold a value in the store after the row. -/
private theorem matched (h : releasesMatch tc val store act ls rs = true) :
    (∀ q ∈ rs.map Prod.fst, ∃ l t, (l, t) ∈ ls ∧ concretizesB tc val store act l q = true) ∧
    (∀ l t, (l, t) ∈ ls → ∃ q ∈ rs.map Prod.fst, concretizesB tc val store act l q = true) := by
  induction ls generalizing rs with
  | nil => cases rs <;> simp [releasesMatch] at *
  | cons p ls ih =>
    obtain ⟨l, t⟩ := p
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨q, w⟩ := r
      simp only [releasesMatch, Bool.and_eq_true] at h
      obtain ⟨forward, backward⟩ := ih h.2
      rw [List.map_cons]
      constructor
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hm
        · exact ⟨l, t, List.mem_cons_self, h.1.1⟩
        obtain ⟨l', t', hm', hc⟩ := forward _ hm
        exact ⟨l', t', List.mem_cons_of_mem _ hm', hc⟩
      · intro l' t' hp
        rcases List.mem_cons.mp hp with he | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          exact ⟨_, List.mem_cons_self, h.1.1⟩
        obtain ⟨p, hm', hc⟩ := backward _ _ hm
        exact ⟨p, List.mem_cons_of_mem _ hm', hc⟩

omit [DecidableEq Ty] in
private theorem drop_matches (h : releasesMatch tc val store act ls rs = true) (i : Nat) :
    releasesMatch tc val store act (ls.drop i) (rs.drop i) = true := by
  induction i generalizing ls rs with
  | zero => exact h
  | succ i ih =>
    cases ls with
    | nil => cases rs <;> simp [releasesMatch] at *
    | cons x ls =>
      obtain ⟨l, t⟩ := x
      cases rs with
      | nil => contradiction
      | cons r rs =>
        obtain ⟨q, w⟩ := r
        simp only [releasesMatch, Bool.and_eq_true] at h
        exact ih h.2

theorem Ordered.concrete (hc : Ordered ok ls) (h : releasesMatch tc val store act ls rs = true)
    (i : Nat) (q : Place) (hq : q ∈ (rs.drop i).map Prod.fst) :
    ∃ x, ok x ∧ q.root = .binding act x ∧ (⟨q.root, []⟩ : Place) ∈ (rs.drop i).map Prod.fst := by
  have hm := drop_matches h i
  obtain ⟨l, t, hl, hq'⟩ := (matched hm).1 q hq
  obtain ⟨x, hx, ⟨ss, rfl, hd⟩, u, hu⟩ := hc i _ _ hl
  have mem : q ∈ selPlaces tc val store act ⟨.binding x, ss⟩ := List.contains_iff_mem.mp hq'
  rw [ov_selPlaces, ov_conc_fold] at mem
  obtain ⟨p, hp, hpq⟩ := ov_fold_covers_nd ss (fun s hs e => hd (e ▸ hs))
    (rootSel store act (.binding x)) q mem
  have he : p = Place.binding act x := ov_mem_one.mp hp
  obtain ⟨r, hr, hr'⟩ := (matched hm).2 _ _ hu
  have he' : r = Place.binding act x := List.mem_singleton.mp (List.contains_iff_mem.mp hr')
  rw [(ov_covers_iff.mp hpq).1, he]
  rw [he'] at hr
  exact ⟨x, hx, rfl, hr⟩

/-! ## The state left by a successful row -/

private def afterEvents (c : Ctx Ty) (a : AState Ty) (es : List (Ev Ty)) :=
  es.foldl (fun s e => (evStep c s e).1) a

private theorem pass_after (c : Ctx Ty) (a : AState Ty) (es : List (Ev Ty)) :
    (passEvents c a es).1 = afterEvents c a es :=
  Joins.passEvents_fst c a es

private theorem last_split {α : Type} {xs : List α} {e : α} (h : xs.getLast? = some e) :
    ∃ pre, xs = pre ++ [e] := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[], congrArg (fun y => [y]) (Option.some.inj h)⟩
    | cons y ys =>
      obtain ⟨pre, he⟩ := ih h
      exact ⟨x :: pre, congrArg (List.cons x) he⟩

private theorem drop_last {α : Type} (pre : List α) (e : α) : (pre ++ [e]).dropLast = pre := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact congrArg (List.cons x) ih

private theorem no_transfer {c : Ctx Ty} {a : AState Ty} {node : Node Ty}
    (hf : nodeFormed c a node.evs = true) {pre : List (Ev Ty)} {e : Ev Ty}
    (he : node.evs = pre ++ [e]) (hne : ∀ f n, e ≠ .transfer f n) : node.transfers = false := by
  unfold nodeFormed at hf
  simp only [Bool.and_eq_true, and_assoc] at hf
  have hd := hf.1
  rw [he, drop_last] at hd
  unfold Node.transfers
  rw [he]
  apply List.any_eq_false.mpr
  intro d hm
  rcases List.mem_append.mp hm with hp | hl
  · have h := List.all_eq_true.mp hd d hp
    cases d <;> first | exact Bool.false_ne_true | contradiction
  · have := List.mem_singleton.mp hl
    subst d
    cases e <;> first | exact Bool.false_ne_true | exact (hne _ _ rfl).elim

theorem exit_last (c : Ctx Ty) (k : Nat) (a : AState Ty) (es : List (Ev Ty)) (x : String)
    (h : x ∈ (nodeReleasesFrom c k a es).2) :
    ∃ pre scopes, es = pre ++ [.scopeExit scopes] ∧ x ∈ scopes.flatten := by
  induction es generalizing k a with
  | nil => contradiction
  | cons e es ih =>
    cases es with
    | nil =>
      cases e <;> simp only [nodeReleasesFrom, List.not_mem_nil] at h
      exact ⟨[], _, rfl, h⟩
    | cons e' es =>
      have hm : x ∈ (nodeReleasesFrom c (k + 1) (evStep c a e).1 (e' :: es)).2 := by
        cases e <;> simp only [nodeReleasesFrom] at h <;> exact h
      obtain ⟨pre, scopes, he, hx⟩ := ih (k + 1) (evStep c a e).1 hm
      exact ⟨e :: pre, scopes, congrArg (List.cons e) he, hx⟩

omit [DecidableEq Ty] in
private theorem owner_cases {b : Body Ty} {a : AState Ty} {holes releasing : List Place}
    {x : String} {v : Owned} (h : ownersLive store b act holes releasing a = true)
    (hx : store.root? (.binding act x) = some (.owned v)) (hw : v.releaseWork = true) :
    (∃ t, b.decl? x = some (t, .own) ∧ x ∈ a.live) ∨
    (b.decl? x = none ∧ ∃ i < b.params.length, tempName "arg" i = x) ∨
    ∃ q ∈ releasing, q.root = .binding act x := by
  have hm : Root.binding act x ∈ store.activationRoots act :=
    List.mem_filterMap.mpr ⟨(_, _), ov_root?_mem hx, by simp⟩
  have hr := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 _ hm
  simp only [hx, Held.releaseWork, hw, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at hr
  rcases hr with (hl | ht) | hq
  · left
    cases hd : b.decl? x with
    | none => simp [hd] at hl
    | some p =>
      obtain ⟨t, mode⟩ := p
      cases mode <;> simp [hd] at hl
      exact ⟨t, rfl, hl⟩
  · exact .inr (.inl ⟨Option.isNone_iff_eq_none.mp ht.1, ht.2⟩)
  · exact .inr (.inr hq)

variable {C P : Type} [Code C P] {R : Realized C P Ty} {m : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat} {b : Body Ty}
  {node : Node Ty} {a : AState Ty} {evs : List RowEvent} {ctl : Control P}

private theorem running_agrees (frames : R.ReachableFrames) (hr : R.Reached m)
    (run : RunningFrame R.code R.env m s st f) (hn : R.nodeOf f.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a) :
    frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true := by
  obtain ⟨_, hend, hs, hp, _, rest, he⟩ := run
  have stack := (frames m hr).2 hend s st hs
  rw [hp, he] at stack
  rw [he]
  simp only [Realized.StackAgrees, pendingPlaces, List.filterMap_nil] at stack
  obtain ⟨⟨fn', j', b', a', hn', hb', ha', hag⟩, _⟩ := stack
  rw [hn] at hn'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn')
  rw [hb] at hb'
  rw [ha] at ha'
  obtain rfl := Option.some.inj hb'
  obtain rfl := Option.some.inj ha'
  exact hag

private theorem agree_after (row : RowEventsAgree) (frames : R.ReachableFrames)
    (hr : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (hres : R.result m st f = .ok store evs ctl) (hnt : node.transfers = false) :
    let o := afterEvents (ctxAt R.tc (R.pr fn) b j) a node.evs
    fitsIn R.tc store b f.act ctl.pendingDest o = true ∧
    ownersLive store b f.act ctl.pendingDest ctl.releasedPlaces o = true ∧
    refsTyped R.tc store (R.rootTy st.frames store) b f.act o = true := by
  obtain ⟨ex, hp⟩ := Joins.final_pass hr.1.1 hr.1.2.1 hb
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hj
  have hrec := hp.atNode lt
  have hi := Realized.ins_of_stateAt hb ha
  rw [hrec.before] at hi
  have he := Option.some.inj (Option.some.inj hi)
  have ho := hrec.after
  unfold Joins.output at ho
  rw [he, hj, Option.getD_some, pass_after] at ho
  have hag := row C P Ty R m s st f fn j b node a _ store evs ctl hr run hn hb hj hnt ha
    (Realized.outAt_of hb ho) (running_agrees frames hr run hn hb ha) hres
  simp only [frameAgrees, Bool.and_eq_true] at hag
  exact ⟨hag.1.1.1, hag.1.1.2, hag.1.2.1.2⟩

/-! ## Scope exits -/

private theorem exit_releases (row : RowEventsAgree) (frames : R.ReachableFrames)
    (hg : scopesNameDeclared R.prog = true) (hr : R.Reached m)
    (run : RunningFrame R.code R.env m s st f) (hn : R.nodeOf f.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (hf : nodeFormed (ctxAt R.tc (R.pr fn) b j) a node.evs = true)
    {ends : List Root} {next : P} (hres : R.result m st f = .ok store evs (.scopeExit ends rs next))
    (hc : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a node.evs store
      f.act (.scopeExit ends rs next) = true)
    (r : Root) (he : r ∈ ends) (v : Owned) (hv : store.root? r = some (.owned v))
    (hw : v.releaseWork = true) : (⟨r, []⟩ : Place) ∈ rs.map Prod.fst := by
  let c := ctxAt R.tc (R.pr fn) b j
  unfold controlMatches at hc
  generalize hrel : nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = pair at hc
  obtain ⟨ls, names⟩ := pair
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rw [hc.1.1] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have hends : x ∈ (nodeReleases c a node.evs).2 := by unfold c; rw [hrel]; exact hx
  obtain ⟨pre, scopes, hevs, hexit⟩ := exit_last c 0 a node.evs x hends
  have decl := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hg b
    (List.mem_of_getElem? hb)) node (List.mem_of_getElem? hj)) (.scopeExit scopes)
    (by simp [hevs])
  have hd : (b.decl? x).isSome = true := List.all_eq_true.mp decl x hexit
  have hnt := no_transfer hf hevs (by intro _ _ h; cases h)
  have ho := (agree_after row frames hr run hn hb hj ha hres hnt).2.1
  rcases owner_cases ho hv hw with ⟨_, _, hl⟩ | ⟨h, _⟩ | ⟨q, hq, hroot⟩
  · rw [hevs] at hl
    simp only [afterEvents, List.foldl_append, List.foldl_cons, List.foldl_nil] at hl
    rw [evStep] at hl
    have hdead := (List.mem_filter.mp hl).2
    change (!scopes.flatten.contains x) = true at hdead
    rw [List.contains_iff_mem.mpr hexit] at hdead
    contradiction
  · simp [h] at hd
  · have hcomp : Complete ls := by
      have h : Complete (nodeReleases c a node.evs).1 := node_complete c 0 a node.evs
      unfold c at h
      rw [hrel] at h
      exact h
    rw [← hroot]
    obtain ⟨_, _, _, whole⟩ := Ordered.concrete hcomp hc.1.2.1 0 q hq
    exact whole

/-! ## Returns -/

/-- A successful program-wide event check holds at each event in the state left by its prefix. -/
theorem check_at (ok : Nat → Body Ty → Ctx Ty → AState Ty → Ev Ty → Bool)
    (hg : programEvsAll R.tc R.pr R.prog ok = true)
    (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    {pre post : List (Ev Ty)} {e : Ev Ty} (h : node.evs = pre ++ e :: post) :
    let c := ctxAt R.tc (R.pr fn) b j
    ok fn b c (afterEvents c a pre) e = true := by
  have hi := Realized.ins_of_stateAt hb ha
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨lj, _⟩ := List.getElem?_eq_some_iff.mp hj
  unfold programEvsAll at hg
  have hf := List.all_eq_true.mp hg fn (List.mem_range.mpr lt)
  simp only [hb] at hf
  have hn := List.all_eq_true.mp hf j (List.mem_range.mpr lj)
  simp only [hi, hj, Option.bind_some, id, h] at hn
  let c := ctxAt R.tc (R.pr fn) b j
  let step := fun (acc : Bool × AState Ty) (d : Ev Ty) =>
    (acc.1 && ok fn b c acc.2 d, (evStep c acc.2 d).1)
  have state (es : List (Ev Ty)) (z : Bool × AState Ty) :
      (es.foldl step z).2 = afterEvents c z.2 es := by
    induction es generalizing z with
    | nil => rfl
    | cons d ds ih => exact ih (step z d)
  have kept (es : List (Ev Ty)) (z : Bool × AState Ty) :
      (es.foldl step z).1 = true → z.1 = true := by
    induction es generalizing z with
    | nil => exact id
    | cons d ds ih => exact fun ht => (Bool.and_eq_true_iff.mp (ih (step z d) ht)).1
  change ((pre ++ e :: post).foldl step (true, a)).1 = true at hn
  rw [List.foldl_append, List.foldl_cons] at hn
  have ht := (Bool.and_eq_true_iff.mp (kept post _ hn)).2
  change ok fn b c (pre.foldl step (true, a)).2 e = true at ht
  rw [state] at ht
  exact ht

omit [DecidableEq Ty] in
private theorem primitive_quiet (law : LawfulCells tc) {t : Ty} (ht : tc.primitive t = true)
    {v : Owned} (hv : fitsTyExcept tc t v [] = true) : v.releaseWork = false := by
  have hh := law.primitive_not_handle t ht
  cases v <;> first | rfl | simp [fitsTyExcept, fitsF, ht, hh] at hv

private theorem return_last {c : Ctx Ty} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {h : List Owned} {es : List (Ev Ty)}
    (hc : controlMatches c fn prog nodeOf val a es store act (.ret h) = true) :
    ∃ pre src ref, es = pre ++ [.ret src ref] := by
  unfold controlMatches at hc
  generalize nodeReleases c a es = pair at hc
  obtain ⟨ls, names⟩ := pair
  simp only [Bool.and_eq_true] at hc
  cases hl : es.getLast? with
  | none => simp [hl] at hc
  | some e =>
    obtain ⟨pre, he⟩ := last_split hl
    cases e <;> simp only [hl, Bool.false_eq_true, and_false] at hc
    exact ⟨pre, _, _, he⟩

private theorem return_quiet (row : RowEventsAgree) (frames : R.ReachableFrames)
    (hg : programReleasesOwners R.tc R.pr R.prog = true) (hr : R.Reached m)
    (run : RunningFrame R.code R.env m s st f) (hn : R.nodeOf f.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (hf : nodeFormed (ctxAt R.tc (R.pr fn) b j) a node.evs = true)
    {h : List Owned} (hres : R.result m st f = .ok store evs (.ret h))
    (hc : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a node.evs store
      f.act (.ret h) = true)
    (noArgs : ∀ i < b.params.length, store.root? (.binding f.act (tempName "arg" i)) = none)
    (x : String) (v : Owned) (hv : store.root? (.binding f.act x) = some (.owned v)) :
    v.releaseWork = false := by
  obtain ⟨pre, src, ref, he⟩ := return_last hc
  have hnt := no_transfer hf he (by intro _ _ h; cases h)
  obtain ⟨fit, owners, _⟩ := agree_after row frames hr run hn hb hj ha hres hnt
  cases hw : v.releaseWork with
  | false => rfl
  | true =>
    rcases owner_cases owners hv hw with ⟨t, hd, hl⟩ | ⟨_, i, hi, rfl⟩ | ⟨q, hq, _⟩
    · have hfit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fit).1).1 x hl
      simp [hd, Control.pendingDest, holdsFitExcept, exemptUnder, Place.binding, Store.get?_root, hv] at hfit
      unfold programReleasesOwners at hg
      have hg' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1).1
      have ht := check_at (R := R) _ hg' hb hj ha (pre := pre) (e := .ret src ref) (post := []) he
      simp only [afterEvents, he, List.foldl_append, List.foldl_cons, List.foldl_nil] at hl
      have hp := List.all_eq_true.mp ht x hl
      simp only [hd] at hp
      have law : LawfulCells R.tc := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlaw⟩ := hr.1
        exact hlaw
      exact (Bool.false_ne_true ((primitive_quiet law hp hfit).symm.trans hw)).elim
    · rw [noArgs i hi] at hv
      contradiction
    · contradiction

/-! ## The roots selected through reference parameters -/

/-- Only a reference parameter has a saved entry binding. -/
private def Entries (b : Body Ty) (store : Store) (act : ActId) : Prop :=
  ∀ x h, store.root? (.binding act (entryName x)) = some h → ∃ t, (x, t, BindMode.ref) ∈ b.params

private def Ordinary (r : Root) : Prop :=
  ∀ a x, r = .binding a x → machineName x = false

omit [DecidableEq Ty] in
private theorem ordinary_decl {prog : OwnProgram Ty} (hn : namesFormed prog = true)
    (hb : b ∈ prog) {x : String} (hd : (b.decl? x).isSome = true) : machineName x = false := by
  unfold Body.decl? at hd
  cases h : (b.params ++ b.locals).find? (·.1 == x) with
  | none => simp [h] at hd
  | some p =>
    have he : p.1 = x := by simpa using List.find?_some h
    have hm : x ∈ (b.params ++ b.locals).map Prod.fst :=
      List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some h, he⟩
    have hall := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hn b hb)).2
    have hx := List.all_eq_true.mp hall x (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hm))))
    simpa using hx

private theorem typed_ordinary {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {frames : List (Frame P)} {t : Ty} {p : Place} (hn : namesFormed prog = true)
    (hc : ∀ x t, nodeOf.caller x = some t → machineName x = false)
    (ht : typedAt tc store (stackRootTy prog nodeOf frames store) t p = true) : Ordinary p.root := by
  intro act x hx
  unfold typedAt at ht
  rw [hx] at ht
  simp only [stackRootTy] at ht
  cases hf : frames.find? (·.act == act) with
  | none =>
    simp only [hf, NodeMap.callerTy] at ht
    split at ht
    · rename_i t' found
      split at found
      · exact hc x t' found
      · cases found
    · cases ht
  | some g =>
    cases hp : nodeOf g.point with
    | none => simp [hf, hp] at ht
    | some idx =>
      cases hb : prog[idx.1]? with
      | none => simp [hf, hp, hb] at ht
      | some body =>
        apply ordinary_decl hn (List.mem_of_getElem? hb)
        cases hd : body.decl? x with
        | some => rfl
        | none => simp [hf, hp, hb, hd] at ht

private theorem entry_ordinary {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {frames : List (Frame P)} (hn : namesFormed prog = true)
    (hc : ∀ x t, nodeOf.caller x = some t → machineName x = false)
    (entries : Entries b store act)
    (ht : refsTyped tc store (stackRootTy prog nodeOf frames store) b act a = true)
    {x : String} (hx : b.inRow x = true) {q : Place}
    (hq : q ∈ heldTargets store (.binding act (entryName x))) : Ordinary q.root := by
  unfold heldTargets at hq
  cases he : store.root? (.binding act (entryName x)) with
  | none => simp [he] at hq
  | some h =>
    obtain ⟨t, hm⟩ := entries x h he
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hty := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).1 i (List.mem_range.mpr lt)
    cases h with
    | owned => simp [he, Held.targets] at hq
    | ref p =>
      have eq : q = p := by simpa [he, Held.targets] using hq
      subst q
      simp only [hi, hx, Bool.not_true, Bool.false_or, bindingTyped, he] at hty
      exact typed_ordinary hn hc (Bool.and_eq_true_iff.mp hty).1
    | range base es =>
      have mem : q ∈ es := by simpa [he, Held.targets] using hq
      simp only [hi, hx, Bool.not_true, Bool.false_or, bindingTyped, he] at hty
      have held := (Bool.and_eq_true_iff.mp hty).1
      cases hel : tc.elem t with
      | none => simp [hel] at held
      | some u =>
        simp only [hel] at held
        exact typed_ordinary hn hc (List.all_eq_true.mp held q mem)

/-- A row check rules out a residual dereference. Thus even a cover can
reach a reserved root only if the static location names it directly. The
location may select in a store `w` that holds `store`'s entry binding for a
reference parameter it is rooted at. -/
private theorem selected_root {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {frames : List (Frame P)} (hn : namesFormed prog = true)
    (hc : ∀ x t, nodeOf.caller x = some t → machineName x = false)
    (entries : Entries b store act)
    (ht : refsTyped tc store (stackRootTy prog nodeOf frames store) b act a = true)
    {pr : Query Ty → Bool} {l : Loc Ty} {p : Place} {w : Store}
    (hu : underRow tc pr b.row true l = true) (hc : concretizesB tc val w act l p = true)
    (hentry : ∀ x, l.root = .refParam x →
      w.root? (.binding act (entryName x)) = store.root? (.binding act (entryName x))) :
    Ordinary p.root ∨ ∃ x, l.root = .binding x ∧ p.root = .binding act x := by
  have hsel : ∃ q ∈ selPlaces tc val w act l.known, q.covers p = true := by
    cases l with
    | path path => exact ⟨p, List.contains_iff_mem.mp hc, ov_covers_refl p⟩
    | cover anchor _ _ => exact List.any_eq_true.mp hc
  obtain ⟨q, hq, hqp⟩ := hsel
  unfold underRow at hu
  obtain ⟨hd, hr⟩ := Bool.and_eq_true_iff.mp hu
  have hnd : ∀ s ∈ l.known.steps, s ≠ .deref := by
    intro d hm he
    subst d
    simp [RPlace.hasDeref] at hd
    exact hd hm
  rw [ov_selPlaces, ov_conc_fold] at hq
  obtain ⟨r, hroot, hrq⟩ := ov_fold_covers_nd _ hnd _ q hq
  rw [(ov_covers_iff.mp hqp).1, (ov_covers_iff.mp hrq).1]
  rw [Joins.known_root] at hroot
  cases h : l.root with
  | binding x =>
    rw [h] at hroot
    exact .inr ⟨x, rfl, by rw [ov_mem_one.mp hroot]; rfl⟩
  | constant x =>
    rw [h] at hroot
    rw [ov_mem_one.mp hroot]
    exact .inl (by intro _ _ he; cases he)
  | state x =>
    simp only [h, rootSel] at hroot
    split at hroot
    · rw [ov_mem_one.mp hroot]
      exact .inl (by intro _ _ he; cases he)
    · exact absurd hroot ov_mem_none
  | refParam x =>
    rw [h] at hr hroot
    obtain ⟨e, he, hw⟩ := List.any_eq_true.mp hr
    have hx : b.inRow x = true := List.any_eq_true.mpr ⟨e, he,
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).1).1).1⟩
    have heq : heldTargets store (.binding act (entryName x)) =
        ovPlaces (rootSel w act (.refParam x)) := by
      simp only [heldTargets, rootSel, hentry x h]
      cases store.root? (.binding act (entryName x)) with
      | none => rfl
      | some v => cases v <;> rfl
    rw [← heq] at hroot
    exact .inl (entry_ordinary hn hc entries ht hx hroot)

/-- A binding of the entry's caller has no name of the machine's. -/
private theorem caller_names (hr : R.Reached m) :
    ∀ x t, R.nodeOf.caller x = some t → machineName x = false := by
  intro x t typed
  have entry := StartState.realized hr.1
  obtain ⟨v, mem⟩ := entry.typed x t typed
  exact entry.named x v mem

/-! ## Names written in the source -/

private abbrev Written (x : String) := machineName x = false

omit [DecidableEq Ty] in
/-- The source names of an event satisfy the program's reserved-name check. -/
theorem event_names {prog : OwnProgram Ty} (hn : namesFormed prog = true) (hb : b ∈ prog) :
    ∀ n ∈ b.nodes, ∀ e ∈ n.evs, ∀ x ∈ e.names, Written x := by
  intro n hn' e he x hx
  have hall := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hn b hb)).2
  have hm : x ∈ b.nodes.flatMap (·.evs.flatMap Ev.names) :=
    List.mem_flatMap.mpr ⟨n, hn', List.mem_flatMap.mpr ⟨e, he, hx⟩⟩
  simpa [Written] using List.all_eq_true.mp hall x (List.mem_append.mpr (.inr hm))

omit [DecidableEq Ty] in
private theorem formation_names {prog : OwnProgram Ty} (hn : namesFormed prog = true) (hb : b ∈ prog) :
    ∀ n ∈ b.nodes, ∀ e ∈ n.evs, Joins.FormationRoot (Joins.Allowed Written) e := by
  intro n hnode e he
  have h := event_names hn hb n hnode e he
  cases e <;> try exact True.intro
  all_goals
    intro x hx
    first
      | cases hx
      | exact h x (by simp [Ev.names, hx, SRoot.name?])

private theorem good_in (hr : R.Reached m) (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) : Joins.Good (Joins.Allowed Written) a := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := hr.1
  obtain ⟨_, pass⟩ := Joins.final_pass_for hr.1.1 hr.1.2.1 hb
    (by simp [Joins.Allowed]) (formation_names names (List.mem_of_getElem? hb))
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hj
  have hi := Realized.ins_of_stateAt hb ha
  rw [(pass.atNode lt).before] at hi
  exact Option.some.inj (Option.some.inj hi) ▸ (pass.goodAt lt).1

private theorem good_before (hr : R.Reached m) (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) {pre post : List (Ev Ty)} (he : node.evs = pre ++ post) :
    Joins.Good (Joins.Allowed Written) (afterEvents (ctxAt R.tc (R.pr fn) b j) a pre) := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := hr.1
  have formed := Joins.bindings_formed hr.1.2.1 hb
    (by simp [Joins.Allowed]) (formation_names names (List.mem_of_getElem? hb))
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hj
  have hall := formed.2 j lt
  rw [hj, Option.getD_some, he] at hall
  exact Joins.fold_inv (Joins.Good (Joins.Allowed Written)) (good_in hr hb hj ha)
    (fun _ hs e h => hs.event _ e (hall e (List.mem_append.mpr (.inl h))))

/-- An update resolves its target in the analysis state before the last
event. The control selects the concrete destination in the store left by
the row, so the typing of entry targets must hold in that store. -/
private theorem update_dest (hr : R.Reached m) (hb : R.prog[fn]? = some b)
    (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (entries : Entries b store f.act) {o : AState Ty}
    (ht : refsTyped R.tc store (R.rootTy st.frames store) b f.act o = true)
    {pre : List (Ev Ty)} {p : RPlace Ty} {callee : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    (he : node.evs = pre ++ [.update p callee args ws]) {d : Place}
    (hd : (resolve (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) p).any
      (fun l => concretizesB R.tc (R.val m f) store f.act l d) = true) : Ordinary d.root := by
  obtain ⟨_, _, _, _, _, cover, _, _, names, _⟩ := hr.1
  have hnames := event_names names (List.mem_of_getElem? hb) node (List.mem_of_getElem? hj)
    (.update p callee args ws) (by simp [he])
  have hp : Joins.Allowed Written p.root := fun x hx => hnames x (by simp [Ev.names, hx, SRoot.name?])
  have hg := good_before hr hb hj ha he
  unfold rowsCover at cover
  have hu := check_at (R := R) _ (Bool.and_eq_true_iff.mp cover).2 hb hj ha (pre := pre) (e := .update p callee args ws)
    (post := []) he
  obtain ⟨l, hl, hs⟩ := List.any_eq_true.mp hd
  unfold stateBeforeLast at hl
  rw [he, drop_last] at hl
  have hrow := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hu).2 l hl
  rcases selected_root names (caller_names hr) entries ht hrow hs (fun _ _ => rfl) with h | ⟨x, hx, heq⟩
  · exact h
  · intro act y hy
    rw [heq] at hy
    obtain ⟨_, rfl⟩ := Root.binding.inj hy
    exact hg.resolve_root hp hl _ hx

/-! ## Which events can write a reserved binding -/

private def HasTail (node : Node Ty) := ∃ e ∈ node.evs, Ev.isTailCall e = true

private inductive Destination (b : Body Ty) (e : Ev Ty) : String → Prop
  | source {x} : Written x → Destination b e x
  | old (k) : Destination b e (tempName "old" k)
  | covered (k i) : Destination b e (coverName k i)
  | entry {x t} : e.isTransfer = true → (x, t, BindMode.ref) ∈ b.params → Destination b e (entryName x)
  | arg {i} : Ev.isTailCall e = true → i < b.params.length → Destination b e (tempName "arg" i)

/-- Consumption removes a value. Only an actual write can introduce one. -/
private def Targets (ok : String → Prop) (xs : List (SAccess Ty)) (kind : AccessKind := .write) : Prop :=
  ∀ z ∈ xs, z.kind = kind → ∀ l ∈ z.locs, Joins.Allowed ok l.root

section
omit [DecidableEq Ty]
variable {ok : String → Prop} {xs ys : List (SAccess Ty)} {kind : AccessKind}

private theorem targets_nil : Targets (Ty := Ty) ok [] kind := by simp [Targets]

private theorem targets_cons {k : AccessKind} {ls : List (Loc Ty)} {mark : Bool} {pl : Option (RPlace Ty)} :
    Targets ok (⟨k, ls, mark, pl⟩ :: xs) kind ↔
    (k = kind → ∀ l ∈ ls, Joins.Allowed ok l.root) ∧ Targets ok xs kind := by
  simp [Targets]

private theorem targets_append : Targets ok (xs ++ ys) kind ↔ Targets ok xs kind ∧ Targets ok ys kind := by
  constructor
  · exact fun h => ⟨fun z hz => h z (List.mem_append.mpr (.inl hz)),
      fun z hz => h z (List.mem_append.mpr (.inr hz))⟩
  · intro h z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact h.1 z hm
    · exact h.2 z hm

private theorem targets_flatMap {α : Type} {ls : List α} {g : α → List (SAccess Ty)} :
    Targets ok (ls.flatMap g) kind ↔ ∀ i ∈ ls, Targets ok (g i) kind := by
  constructor
  · exact fun h i hi z hz => h z (List.mem_flatMap.mpr ⟨i, hi, hz⟩)
  · intro h z hz
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hz
    exact h i hi z hm

private theorem targets_bindings {α : Type} {ls : List α} {name : α → String}
    (h : ∀ i ∈ ls, ok (name i)) :
    Targets (Ty := Ty) ok (ls.map fun i => ⟨.write, [bindingLoc (name i)], false, none⟩) := by
  intro z hz _ l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  rw [List.mem_singleton.mp hl]
  intro x hx
  exact SRoot.binding.inj hx ▸ h i hi

private theorem targets_binding {x : String} :
    Joins.Allowed ok (bindingLoc (Ty := Ty) x).root ↔ ok x := by
  simp [Joins.Allowed, bindingLoc, Loc.root]

private theorem targets_sym (b : Body Ty) (i : Sym) : Targets ok (symRead b i) := by
  unfold symRead
  split <;> simp [Targets]

private theorem param_written {prog : OwnProgram Ty} (hn : namesFormed prog = true)
    (hb : b ∈ prog) {x : String} {t : Ty} {mode : BindMode}
    (hm : (x, t, mode) ∈ b.params) : Written x := by
  have h : x ∈ (b.params ++ b.locals).map Prod.fst :=
    List.mem_map.mpr ⟨_, List.mem_append.mpr (.inl hm), rfl⟩
  have hall := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hn b hb)).2
  simpa [Written] using List.all_eq_true.mp hall x
    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h))))

end

section
variable {ok : String → Prop} {c : Ctx Ty}

attribute [local simp] targets_nil targets_cons targets_append targets_flatMap targets_sym targets_binding

omit [DecidableEq Ty] in
private theorem targets_resolve (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    Targets ok (resolveAccesses c a p) := by
  have he : ∃ d ss, writtenSteps c p = (d, ss) :=
    ⟨(writtenSteps c p).1, (writtenSteps c p).2, rfl⟩
  obtain ⟨d, ss, he⟩ := he
  simp only [resolveAccesses, he, targets_append, targets_flatMap]
  constructor
  · split <;> simp
  · intro n _
    split <;> simp [wordRead] <;> split <;> simp

attribute [local simp] targets_resolve

omit [DecidableEq Ty] in
private theorem targets_leaf (c : Ctx Ty) (a : AState Ty) (l : Leaf Ty) :
    Targets ok (leafAccesses c a l) := by
  cases l with
  | lit => simp [leafAccesses]
  | use p mode => cases mode <;> simp [leafAccesses]

attribute [local simp] targets_leaf

omit [DecidableEq Ty] in
private theorem targets_args (c : Ctx Ty) (a : AState Ty) (args : List (Arg Ty)) :
    Targets ok (args.flatMap fun
      | .own l => leafAccesses c a l
      | .ref p => resolveAccesses c a p) := by
  rw [targets_flatMap]
  intro arg _
  cases arg <;> simp

private theorem typed_event {prog : OwnProgram Ty} (ht : callsTyped tc prog = true)
    (hb : prog[fn]? = some b) (hj : b.nodes[j]? = some node) {e : Ev Ty} (he : e ∈ node.evs) :
    evTyped tc prog fn b e = true :=
  (callsTyped_at ht hb (List.mem_of_getElem? hj) he).1

private theorem tail_length {prog : OwnProgram Ty} (hb : prog[fn]? = some b)
    {g : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {d : Option String}
    (ht : evTyped tc prog fn b (.call g args ws d true) = true) :
    args.length = b.params.length := by
  simp only [evTyped] at ht
  split at ht
  · rename_i cb hg
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1)
    have eq : g = fn := by simpa using h.2
    subst g
    rw [hb] at hg
    obtain rfl := Option.some.inj hg
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h.1).1
  · contradiction

omit [DecidableEq Ty] in
private theorem targets_resolved {e : Ev Ty} (hg : Joins.Good (Joins.Allowed Written) a) {p : RPlace Ty}
    (hp : Joins.Allowed Written p.root) :
    ∀ l ∈ resolve a p, Joins.Allowed (Destination b e) l.root :=
  fun _ hl x hx => .source (hg.resolve_root hp hl x hx)

omit [DecidableEq Ty] in
private theorem targets_binders {e : Ev Ty} {bs : List (String × Nat)} (hs : ∀ x ∈ bs.map Prod.fst, Written x) :
    Targets (Ty := Ty) (Destination b e) (bs.map fun (x, _) => ⟨.write, [bindingLoc x], false, none⟩) :=
  targets_bindings (name := Prod.fst) fun i hi => .source (hs _ (List.mem_map.mpr ⟨i, hi, rfl⟩))

omit [DecidableEq Ty] in
private theorem targets_covered {e : Ev Ty} (k : Nat) (cov : List Nat) (take : Bool) :
    Targets (Ty := Ty) (Destination b e)
      (if take then cov.map fun i => ⟨.write, [bindingLoc (coverName k i)], false, none⟩ else []) := by
  split
  · exact targets_bindings (name := coverName k) fun i _ => .covered k i
  · exact targets_nil

private theorem targets_transfer {prog : OwnProgram Ty} (hn : namesFormed prog = true)
    (hb : c.body ∈ prog) (g n k : Nat) :
    Targets (Destination c.body (.transfer g n)) (evAccesses c a k (.transfer g n)) := by
  simp only [evAccesses, targets_flatMap]
  intro i _
  cases h : c.body.params[i]? with
  | none => simp
  | some p =>
    obtain ⟨x, t, mode⟩ := p
    have hm := List.mem_of_getElem? h
    have hx : Destination c.body (.transfer g n) x := .source (param_written hn hb hm)
    cases mode with
    | own => simp [hx]
    | ref => simp [hx, Destination.entry (e := .transfer g n) rfl hm]

attribute [local simp] targets_covered

private theorem event_targets {prog : OwnProgram Ty} (hn : namesFormed prog = true)
    (ht : callsTyped c.tc prog = true) (hb : prog[fn]? = some c.body)
    (hj : c.body.nodes[j]? = some node) (hg : Joins.Good (Joins.Allowed Written) a)
    (k : Nat) (e : Ev Ty) (he : e ∈ node.evs) :
    Targets (Destination c.body e) (evAccesses c a k e) := by
  have hs := event_names hn (List.mem_of_getElem? hb) node (List.mem_of_getElem? hj) e he
  have typed := typed_event ht hb hj he
  cases e with
  | init x _ | formRef x _ | formEntries x _ _ _ =>
    simp [evAccesses, Destination.source (b := c.body) (hs x (by simp [Ev.names]))]
  | formRange x p lo hi =>
    simp only [evAccesses]
    split <;> simp [Destination.source (b := c.body) (hs x (by simp [Ev.names]))]
  | assign p s =>
    have hp : Joins.Allowed Written p.root := fun x hx => hs x (by simp [Ev.names, hx, SRoot.name?])
    simp only [evAccesses, targets_append]
    refine ⟨⟨⟨by simp, targets_resolve c _ p⟩, ?_⟩, ?_⟩
    · split <;> simp [Destination.old]
    · simpa using targets_resolved (b := c.body) (e := .assign p s) (hg.leaves c s.leaves) hp
  | update p g args ws =>
    simp only [evAccesses, targets_append]
    refine ⟨?_, targets_args c a args⟩
    cases targetConsumed c p <;> simp
  | swap p q =>
    have hp : Joins.Allowed Written p.root := fun x hx => hs x (by simp [Ev.names, hx, SRoot.name?])
    have hq : Joins.Allowed Written q.root := fun x hx => hs x (by simp [Ev.names, hx, SRoot.name?])
    simpa [evAccesses] using And.intro (targets_resolved (b := c.body) (e := .swap p q) hg hp)
      (targets_resolved (b := c.body) (e := .swap p q) hg hq)
  | selectRef p v bs =>
    have h := targets_binders (b := c.body) (e := .selectRef p v bs) (bs := bs)
      (fun x hx => hs x (by simp [Ev.names, hx]))
    simp [evAccesses, h]
  | select l v bs cov =>
    have h := targets_binders (b := c.body) (e := .select l v bs cov) (bs := bs)
      (fun x hx => hs x (by simp [Ev.names, hx]))
    simp [evAccesses, h]
  | destructure l bs cov =>
    have h := targets_binders (b := c.body) (e := .destructure l bs cov) (bs := bs)
      (fun x hx => hs x (by simp [Ev.names, hx]))
    simp [evAccesses, h]
  | call g args ws d tail =>
    cases tail with
    | false =>
      simp only [evAccesses, targets_append]
      exact ⟨targets_args c a args, by simp⟩
    | true =>
      have len := tail_length hb typed
      simp only [evAccesses, ite_true, targets_append]
      refine ⟨targets_args c a args, targets_bindings (name := tempName "arg") ?_⟩
      intro i hi
      exact .arg rfl (len ▸ List.mem_range.mp hi)
  | pop p x =>
    have hp : Joins.Allowed Written p.root := fun y hy => hs y (by simp [Ev.names, hy, SRoot.name?])
    have hx : Destination c.body (.pop p x) x := .source (hs x (by simp [Ev.names]))
    simp only [evAccesses, targets_append]
    refine ⟨targets_resolve c a p, ?_⟩
    simp [wordRead, hx]
    intro l hl
    have h := targets_resolved (b := c.body) (e := .pop p x) hg hp l hl
    cases l <;> exact h
  | transfer g n => exact targets_transfer hn (List.mem_of_getElem? hb) g n k
  | atomicBegin x p g =>
    simp [evAccesses, Destination.source (b := c.body) (hs x (by simp [Ev.names]))]
  | read | test | branch | ret | share | scopeExit | storeRef | start | join | joinOne | handle | atomicEnd =>
    simp [evAccesses]

end

private theorem access_event (c : Ctx Ty) {k : Nat} {es : List (Ev Ty)} {z : SAccess Ty}
    (hz : z ∈ nodeAccessesFrom c k a es) :
    ∃ pre e post i, es = pre ++ e :: post ∧ z ∈ evAccesses c (afterEvents c a pre) i e := by
  induction es generalizing k a with
  | nil => simp [nodeAccessesFrom] at hz
  | cons e es ih =>
    rw [nodeAccessesFrom] at hz
    rcases List.mem_append.mp hz with h | h
    · exact ⟨[], e, es, k, rfl, h⟩
    · obtain ⟨pre, d, post, i, eq, hd⟩ := ih h
      exact ⟨e :: pre, d, post, i, congrArg (List.cons e) eq, hd⟩

private theorem recorded_write {dest : List Place} {before : Nat → Option Store} (hr : R.Reached m)
    (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (entries : Entries b m.store f.act)
    (ht : refsTyped R.tc m.store (R.rootTy st.frames m.store) b f.act a = true)
    (hm : accessesMatch R.tc (R.val m f) m.store before f.act dest (RowEvent.accesses evs)
      (nodeAccesses (ctxAt R.tc (R.pr fn) b j) a node.evs) = true)
    {acc : Access} (hac : acc ∈ RowEvent.accesses evs) (hw : acc.kind = .write) :
    Ordinary acc.place.root ∨
      ∃ x e, acc.place.root = .binding f.act x ∧ e ∈ node.evs ∧ Destination b e x := by
  obtain ⟨_, _, _, typed, _, rows, _, _, names, _⟩ := hr.1
  let c := ctxAt R.tc (R.pr fn) b j
  have hat : nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) := by
    simp only [nodeAt?, hb, Realized.ins_of_stateAt hb ha, Option.bind_some, id, hj] <;> rfl
  obtain ⟨z, hz, hk, l, hl, hu, now, hc⟩ :=
    matchedNodeWrite hat rows hm hac (by simp [Access.writes, hw])
  have hentry : ∀ x, l.root = .refParam x →
      (formationStore m.store now f.act l.known.root).root? (.binding f.act (entryName x)) =
        m.store.root? (.binding f.act (entryName x)) := fun x h => by
    rw [Joins.known_root, h]
    exact Store.root?_setRoot_self _ _ _
  rcases selected_root names (caller_names hr) entries ht hu hc hentry with h | ⟨x, hx, he⟩
  · exact .inl h
  obtain ⟨pre, e, post, k, hevs, hacc⟩ := access_event c hz
  have hg := good_before hr hb hj ha hevs
  have mem : e ∈ node.evs := by simp [hevs]
  have dest := event_targets (c := c) names typed hb hj hg k e mem
  exact .inr ⟨x, e, he, mem, dest z hacc (hk.symm.trans hw) l hl x hx⟩

/-! ## Distinguishing the machine's names -/

private theorem reserved (x : String) : ¬Written ("$" ++ x) := by
  have h : ("$" ++ x).startsWith "$" = true := by
    rw [String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  simp [Written, machineName, h]

private theorem arg_reserved (i : Nat) : ¬Written (tempName "arg" i) := by
  change ¬Written ("$" ++ "arg" ++ toString i)
  rw [String.append_assoc]
  exact reserved _

private theorem entry_reserved (x : String) : ¬Written (entryName x) := by
  change ¬Written ("$in" ++ x)
  rw [show "$in" = "$" ++ "in" by decide, String.append_assoc]
  exact reserved _

private theorem entry_inj {x y : String} (h : entryName x = entryName y) : x = y :=
  (String.append_right_inj "$in").mp h

/-- Each argument in a preparation has its own temporary. -/
theorem arg_inj {i j : Nat} (h : tempName "arg" i = tempName "arg" j) : i = j :=
  Nat.repr_inj.mp ((String.append_right_inj ("$" ++ "arg")).mp h)

/-- The character immediately after the reserved prefix distinguishes
the four classes independently of number or parameter spelling. -/
private def tag (x : String) := x.toList[1]?

private theorem tag_arg (i : Nat) : tag (tempName "arg" i) = some 'a' := by
  change ("$" ++ "arg" ++ toString i).toList[1]? = _
  simp only [String.toList_append, show "$".toList = ['$'] by decide,
    show "arg".toList = ['a', 'r', 'g'] by decide]
  rfl

private theorem tag_old (k : Nat) : tag (tempName "old" k) = some 'o' := by
  change ("$" ++ "old" ++ toString k).toList[1]? = _
  simp only [String.toList_append, show "$".toList = ['$'] by decide,
    show "old".toList = ['o', 'l', 'd'] by decide]
  rfl

private theorem tag_covered (k i : Nat) : tag (coverName k i) = some 'c' := by
  change ("$" ++ ("cov" ++ toString k ++ "_") ++ toString i).toList[1]? = _
  simp only [String.toList_append, show "$".toList = ['$'] by decide,
    show "cov".toList = ['c', 'o', 'v'] by decide]
  rfl

private theorem tag_entry (x : String) : tag (entryName x) = some 'i' := by
  change ("$in" ++ x).toList[1]? = _
  simp only [String.toList_append, show "$in".toList = ['$', 'i', 'n'] by decide]
  rfl

section
omit [DecidableEq Ty]
attribute [local simp] tag_arg tag_old tag_covered tag_entry

theorem apart_from_parameters {x : String}
    (h : machineName x = false ∨ (∃ k, x = tempName "old" k) ∨ ∃ k i, x = coverName k i) :
    (∀ y, x ≠ entryName y) ∧ ∀ i, x ≠ tempName "arg" i := by
  rcases h with source | ⟨k, rfl⟩ | ⟨k, i, rfl⟩
  · exact ⟨fun y he => entry_reserved y (he ▸ source), fun i he => arg_reserved i (he ▸ source)⟩
  all_goals
    constructor <;> intro _ he <;> have ht := congrArg tag he <;> simp at ht

private theorem Destination.arg_only {e : Ev Ty} {x : String} {i : Nat} (h : Destination b e x)
    (he : x = tempName "arg" i) : Ev.isTailCall e = true ∧ i < b.params.length := by
  have ht := congrArg tag he
  cases h with
  | source hw => exact absurd (he ▸ hw) (arg_reserved i)
  | arg ht' hi => exact ⟨ht', arg_inj he ▸ hi⟩
  | old | entry | covered => simp at ht

private theorem Destination.entry_only {e : Ev Ty} {x y : String} (h : Destination b e x)
    (he : x = entryName y) : e.isTransfer = true ∧ ∃ t, (y, t, BindMode.ref) ∈ b.params := by
  have ht := congrArg tag he
  cases h with
  | source hw => exact absurd (he ▸ hw) (entry_reserved y)
  | entry transfer hm => exact ⟨transfer, _, entry_inj he ▸ hm⟩
  | old | arg | covered => simp at ht

end

omit [DecidableEq Ty] in
private theorem tail_event {e : Ev Ty} (h : Ev.isTailCall e = true) :
    ∃ fn args writes dest, e = .call fn args writes dest true := by
  cases e <;> try contradiction
  case call fn args writes dest tail =>
    cases tail <;> first | contradiction | exact ⟨_, _, _, _, rfl⟩

/-- The reserved names an ordinary row can write are determined by the
event containing the static access, even when several events share an argument slot. -/
theorem ordinary_write_names {C P : Type} [Code C P] (d : RowContext C P Ty)
    {pre post : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} {l : Loc Ty}
    (events : d.node.evs = pre ++ e :: post)
    (access : sa ∈ evAccesses d.context (pre.foldl (fun a ev => (evStep d.context a ev).1) d.input)
      pre.length e) (write : sa.kind = .write) (loc : l ∈ sa.locs) :
    (∀ x, l.root ≠ .binding (entryName x)) ∧
    ∀ i, l.root = .binding (tempName "arg" i) → ∃ fn args writes dest, e = .call fn args writes dest true := by
  obtain ⟨_, _, _, typed, _, _, _, _, names, _⟩ := d.reached.1
  have mem : e ∈ d.node.evs := by simp [events]
  have good := good_before d.reached d.body d.atNode d.state events
  have targets := event_targets (c := d.context) names typed d.body d.atNode good pre.length e mem
  have allowed := targets sa access write l loc
  refine ⟨fun x hx => ?_, fun i hi => tail_event ((allowed _ hi).arg_only rfl).1⟩
  exact List.any_eq_false.mp d.ordinary e mem ((allowed _ hx).entry_only rfl).1

/-- Only the final suffix of a self-tail event writes arguments, in argument order. -/
theorem tail_write_index (c : Ctx Ty) (a : AState Ty) (k fn : Nat) (args : List (Arg Ty))
    (writes : List (RPlace Ty)) (dest : Option String) {offset i : Nat} {sa : SAccess Ty} {l : Loc Ty}
    (atAccess : (evAccesses c a k (.call fn args writes dest true))[offset]? = some sa)
    (write : sa.kind = .write) (loc : l ∈ sa.locs) (binding : l.root = .binding (tempName "arg" i)) :
    let operands := args.flatMap fun | .own v => leafAccesses c a v | .ref p => resolveAccesses c a p
    offset = operands.length + i ∧ i < args.length := by
  let operands := args.flatMap fun | .own v => leafAccesses c a v | .ref p => resolveAccesses c a p
  change (operands ++ (List.range args.length).map (fun j =>
    (⟨.write, [bindingLoc (tempName "arg" j)], false, none⟩ : SAccess Ty)))[offset]? = some sa at atAccess
  by_cases h : offset < operands.length
  · rw [List.getElem?_append_left h] at atAccess
    exact ((targets_args (ok := fun _ => False) c a args) _ (List.mem_of_getElem? atAccess) write _ loc _ binding).elim
  · rw [List.getElem?_append_right (Nat.le_of_not_gt h), List.getElem?_map] at atAccess
    cases hidx : (List.range args.length)[offset - operands.length]? with
    | none => simp [hidx] at atAccess
    | some j =>
      simp only [hidx, Option.map_some, Option.some.injEq] at atAccess
      subst sa
      have index := (List.getElem?_eq_some_iff.mp hidx)
      have hj : j = offset - operands.length := by simpa using index.2.symm
      rw [List.mem_singleton.mp loc] at binding
      have he : j = i := arg_inj (SRoot.binding.inj binding)
      have lt := List.mem_range.mp (List.mem_of_getElem? hidx)
      change offset = operands.length + i ∧ i < args.length
      omega

section
variable {c : Ctx Ty} {ok : String → Prop}

omit [DecidableEq Ty] in
private theorem consumes_sym (b : Body Ty) (i : Sym) : Targets ok (symRead b i) .consume := by
  unfold symRead
  split <;> simp [Targets]

attribute [local simp] targets_nil targets_cons targets_append targets_flatMap consumes_sym

omit [DecidableEq Ty] in
private theorem consumes_resolve (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    Targets ok (resolveAccesses c a p) .consume := by
  obtain ⟨d, ss, he⟩ : ∃ d ss, writtenSteps c p = (d, ss) :=
    ⟨(writtenSteps c p).1, (writtenSteps c p).2, rfl⟩
  simp only [resolveAccesses, he, targets_append, targets_flatMap]
  constructor
  · split <;> simp
  · intro n _
    split <;> simp [wordRead] <;> split <;> simp

attribute [local simp] consumes_resolve

omit [DecidableEq Ty] in
private theorem consumes_leaf (h : Joins.Good (Joins.Allowed Written) a) (l : Leaf Ty)
    (names : ∀ x ∈ l.names, Written x) : Targets Written (leafAccesses c a l) .consume := by
  cases l with
  | lit => simp [leafAccesses]
  | use p mode =>
    have hp : Joins.Allowed Written p.root := fun x hx => names x (by simp [Leaf.names, SRoot.name?, hx])
    cases mode <;> simp [leafAccesses]
    exact fun _ hl => h.resolve_root hp hl

omit [DecidableEq Ty] in
private theorem consumes_args (h : Joins.Good (Joins.Allowed Written) a) (args : List (Arg Ty))
    (names : ∀ x ∈ args.flatMap Arg.names, Written x) :
    Targets Written (args.flatMap fun | .own l => leafAccesses c a l | .ref p => resolveAccesses c a p) .consume := by
  rw [targets_flatMap]
  intro arg mem
  cases arg with
  | ref => simp
  | own l =>
    exact consumes_leaf h l fun x hx => names x (List.mem_flatMap.mpr ⟨_, mem, hx⟩)

omit [DecidableEq Ty] in
private theorem consumes_binders {α : Type} (xs : List α) (name : α → String) :
    Targets (Ty := Ty) ok (xs.map fun x => ⟨.write, [bindingLoc (name x)], false, none⟩) .consume := by
  intro sa mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  intro h
  cases h

attribute [local simp] consumes_binders

private theorem event_consumes (good : Joins.Good (Joins.Allowed Written) a) (k : Nat) (e : Ev Ty)
    (names : ∀ x ∈ e.names, Written x) (ordinary : e.isTransfer = false) :
    Targets Written (evAccesses c a k e) .consume := by
  have root (p : RPlace Ty) (mem : ∀ x ∈ p.root.name?.toList, x ∈ e.names) : Joins.Allowed Written p.root :=
    fun x hx => names x (mem x (by simp [hx, SRoot.name?]))
  have leaves (ls : List (Leaf Ty)) (mem : ∀ x ∈ ls.flatMap Leaf.names, x ∈ e.names) :
      Targets Written (ls.flatMap (leafAccesses c a)) .consume := by
    rw [targets_flatMap]
    exact fun l hl => consumes_leaf good l fun x hx => names x (mem x (List.mem_flatMap.mpr ⟨l, hl, hx⟩))
  cases e with
  | init x s | share x s _ =>
    have h := leaves s.leaves (fun y hy => List.mem_cons_of_mem _ hy)
    simpa [evAccesses] using h
  | assign p s =>
    have h := leaves s.leaves (fun y hy => List.mem_append.mpr (.inr hy))
    simp only [evAccesses, targets_append, h, true_and]
    split <;> simp
  | ret s r =>
    simpa only [evAccesses] using leaves ((s.map Src.leaves).getD []) (fun y hy => List.mem_append.mpr (.inl hy))
  | select l _ _ _ | destructure l _ _ =>
    have h := consumes_leaf (c := c) good l fun x hx => names x (by simp [Ev.names, hx])
    simp only [evAccesses, targets_append, h, true_and]
    split <;> simp
  | call fn args ws dest tail =>
    simp only [evAccesses, targets_append]
    exact ⟨consumes_args good args fun x hx => names x (by simp [Ev.names, hx]), by split <;> simp⟩
  | update p fn args ws =>
    have hp := root p (fun y hy => List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hy))))
    simp only [evAccesses, targets_append, consumes_resolve, true_and]
    refine ⟨?_, consumes_args good args fun x hx => names x (by simp [Ev.names, hx])⟩
    cases targetConsumed c p <;> simp
    exact fun _ hl => good.resolve_root hp hl
  | pop p dest =>
    have hp := root p (fun y hy => List.mem_cons_of_mem _ hy)
    simp [evAccesses, wordRead]
    split <;> simp
    intro l hl
    have h := good.resolve_root hp hl
    cases l <;> exact h
  | start fn args dest => simpa only [evAccesses] using leaves args (fun y hy => List.mem_append.mpr (.inl hy))
  | transfer => cases ordinary
  | formRange => simp only [evAccesses]; split <;> simp
  | _ => simp [evAccesses]

end

/-- An ordinary event consumes through source names. The self transfer is the event that consumes argument temporaries. -/
theorem ordinary_consume_names {C P : Type} [Code C P] (d : RowContext C P Ty)
    {pre post : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} {l : Loc Ty}
    (events : d.node.evs = pre ++ e :: post)
    (access : sa ∈ evAccesses d.context (pre.foldl (fun a ev => (evStep d.context a ev).1) d.input)
      pre.length e) (consume : sa.kind = .consume) (loc : l ∈ sa.locs) :
    ∀ x, l.root ≠ .binding (entryName x) := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have mem : e ∈ d.node.evs := by simp [events]
  have good := good_before d.reached d.body d.atNode d.state events
  have allowed := event_consumes (c := d.context) good pre.length e
    (event_names names (List.mem_of_getElem? d.body) d.node (List.mem_of_getElem? d.atNode) e mem)
    (Bool.eq_false_iff.mpr (List.any_eq_false.mp d.ordinary e mem))
  exact fun x hx => entry_reserved x (allowed sa access consume l loc _ hx)

/-! ## From the execution record to the store

An occupied root either saw a write or was already occupied and never
consumed whole. This also applies to redirected places and claims. -/

private def Survives (before : Store) (r : Root) (acc : List Access) : Prop :=
  (∃ z ∈ acc, z.kind = .write ∧ z.place.root = r) ∨
    (before.root? r ≠ none ∧ ∀ z ∈ acc, z.kind = .consume → z.place ≠ ⟨r, []⟩)

private structure RowEffect (before after : Store) (acc : List Access) : Prop where
  acts : after.acts = before.acts
  kept : ∀ r, after.root? r ≠ none → Survives before r acc

section
variable {before after : Store} {acc : List Access} {p : Place} {w : Option Held}

private theorem put_effect (h : store.put p w = some after) :
    after.acts = store.acts ∧
    ∀ r, after.root? r ≠ none → (p.root = r ∧ w.isSome = true) ∨
      (store.root? r ≠ none ∧ (w = none → p ≠ ⟨r, []⟩)) := by
  obtain ⟨root, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at h
    obtain rfl := Option.some.inj h
    constructor
    · cases w <;> rfl
    intro r hr
    by_cases he : r = root
    · subst r
      rw [Store.root?_setRoot_self] at hr
      cases w
      · contradiction
      · exact .inl ⟨rfl, rfl⟩
    · rw [Store.root?_setRoot_other _ _ he] at hr
      exact .inr ⟨hr, fun _ eq => he (congrArg Place.root eq).symm⟩
  | cons i path =>
    simp only [Store.put] at h
    split at h <;> try contradiction
    all_goals
      obtain ⟨v, _, hv⟩ := Option.map_eq_some_iff.mp h
      subst after
      refine ⟨rfl, ?_⟩
      intro r hr
      right
      refine ⟨?_, by intro _ eq; cases eq⟩
      by_cases he : r = root
      · subst r
        intro empty
        simp [empty] at *
      · rwa [Store.root?_setRoot_other _ _ he] at hr

private theorem RowEffect.step (h : RowEffect before store acc) (z : Access)
    (ha : after.acts = store.acts)
    (hk : ∀ r, after.root? r ≠ none → (z.kind = .write ∧ z.place.root = r) ∨
      (store.root? r ≠ none ∧ (z.kind = .consume → z.place ≠ ⟨r, []⟩))) :
    RowEffect before after (acc ++ [z]) := by
  refine ⟨ha.trans h.acts, ?_⟩
  intro r hr
  rcases hk r hr with hw | ⟨old, hc⟩
  · exact .inl ⟨z, by simp, hw⟩
  rcases h.kept r old with ⟨a, hm, hw⟩ | ⟨orig, hu⟩
  · exact .inl ⟨a, List.mem_append.mpr (.inl hm), hw⟩
  right
  refine ⟨orig, ?_⟩
  intro a hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hu a hm
  · rw [List.mem_singleton.mp hm]
    exact hc

private theorem RowEffect.put (h : RowEffect before store acc) (z : Access)
    (hp : store.put z.place w = some after)
    (hw : w.isSome = true → z.kind = .write) (hc : z.kind = .consume → w = none) :
    RowEffect before after (acc ++ [z]) := by
  obtain ⟨ha, hk⟩ := put_effect hp
  apply h.step z ha
  intro r hr
  rcases hk r hr with ⟨eq, some⟩ | ⟨old, ne⟩
  · exact .inl ⟨hw some, eq⟩
  · exact .inr ⟨old, fun he => ne (hc he)⟩

private theorem RowEffect.read (h : RowEffect before store acc) (z : Access)
    (hc : z.kind ≠ .consume) : RowEffect before store (acc ++ [z]) :=
  h.step z rfl fun _ hr => .inr ⟨hr, fun e => (hc e).elim⟩

private theorem accesses_append (es ds : List RowEvent) :
    RowEvent.accesses (es ++ ds) = RowEvent.accesses es ++ RowEvent.accesses ds := by
  simp only [RowEvent.accesses, List.filterMap_append]

private theorem accesses_write (z : Access) (v : Held) :
    RowEvent.accesses (RowEvent.ofWrite z z.place v) = [z] := by
  unfold RowEvent.ofWrite
  split <;> rfl

private theorem exec_effect (r : StrandReach) (row : Row P) :
    ∀ (s : Store) (es : List RowEvent), RowEffect before s (RowEvent.accesses es) →
      execRow r row s es = .ok store evs ctl → RowEffect before store (RowEvent.accesses evs) := by
  induction row with
  | read p k ih =>
    intro s es h hx
    simp only [execRow] at hx
    split at hx <;> try contradiction
    refine ih _ _ _ ?_ hx
    rw [accesses_append]
    exact h.read _ (by intro eq; cases eq)
  | consume p k _ ih =>
    intro s es h hx
    simp only [execRow] at hx
    split at hx <;> try contradiction
    refine ih _ _ _ ?_ hx
    rw [accesses_append]
    exact h.put (w := none) _ (by assumption) (by intro eq; contradiction) (by intro; rfl)
  | write p v next ih =>
    intro s es h hx
    simp only [execRow] at hx
    split at hx <;> try contradiction
    refine ih _ _ ?_ hx
    rw [accesses_append, accesses_write]
    exact h.put (w := some v) _ (by assumption) (by intro; rfl) (by intro eq; cases eq)
  | claim p u k ih =>
    intro s es h hx
    simp only [execRow] at hx
    split at hx <;> try contradiction
    split at hx
    · refine ih _ _ _ ?_ hx
      rw [accesses_append]
      exact h.read _ (by intro eq; cases eq)
    · split at hx <;> try contradiction
      refine ih _ _ _ ?_ hx
      rw [accesses_append]
      exact h.put _ (by assumption) (by intro; rfl) (by intro eq; cases eq)
  | outside => intro _ _ _ hx; cases hx
  | finish =>
    intro _ _ h hx
    simp only [execRow, RowResult.ok.injEq] at hx
    obtain ⟨rfl, rfl, _⟩ := hx
    exact h

omit [DecidableEq Ty] in
private theorem result_effect (h : R.result m st f = .ok store evs ctl) :
    RowEffect m.store store (RowEvent.accesses evs) :=
  exec_effect st.reach (Code.rowAt R.code f.point f.act) m.store []
    ⟨rfl, fun _ hr => .inr ⟨hr, by simp [RowEvent.accesses]⟩⟩ h

end

/-! ## The argument temporaries live for one edge -/

private def TransferOnly (b : Body Ty) (node : Node Ty) :=
  ∃ g, node.evs = [.transfer g b.params.length]

omit [DecidableEq Ty] in
private theorem matched_consume {entry : Store} {before : Nat → Option Store} {dest : List Place}
    {as : List Access} {ss : List (SAccess Ty)}
    (hm : accessesMatch tc val entry before act dest as ss = true) {x : String}
    (hc : (⟨.consume, [bindingLoc x], false, none⟩ : SAccess Ty) ∈ ss) :
    ∃ z ∈ as, z.kind = .consume ∧ z.place = Place.binding act x := by
  induction as generalizing ss before with
  | nil => cases ss <;> simp [accessesMatch] at hm hc
  | cons z zs ih =>
    cases ss with
    | nil => contradiction
    | cons y ys =>
      simp only [accessesMatch, Bool.and_eq_true] at hm
      rcases List.mem_cons.mp hc with he | he
      · subst y
        obtain ⟨_, _, hm1⟩ := any_witness hm.1
        simp only [accessMatches, Bool.and_eq_true] at hm1
        obtain ⟨l, hl, hw⟩ := List.any_eq_true.mp hm1.2
        rw [List.mem_singleton.mp hl] at hw
        exact ⟨z, .head _, beq_iff_eq.mp hm1.1.1.1,
          List.mem_singleton.mp (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hw).1)⟩
      · obtain ⟨a, ha, h⟩ := ih hm.2 he
        exact ⟨a, .tail _ ha, h⟩

private theorem transfer_consumes {pr : Nat → Query Ty → Bool} {entry : Store} {before : Nat → Option Store}
    {dest : List Place} {as : List Access}
    (hm : accessesMatch tc val entry before act dest as (nodeAccesses (ctxAt tc pr b j) a node.evs) = true)
    (ht : TransferOnly b node) {i : Nat} (hi : i < b.params.length) :
    ∃ z ∈ as, z.kind = .consume ∧ z.place = Place.binding act (tempName "arg" i) := by
  obtain ⟨g, he⟩ := ht
  apply matched_consume hm
  rw [he, nodeAccesses, nodeAccessesFrom, evAccesses]
  exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, .head _⟩))

private structure RowBindings (before after : Store) (act : ActId) (b : Body Ty) (node : Node Ty) : Prop where
  acts : after.acts = before.acts
  entry : ∀ a x, after.root? (.binding a (entryName x)) ≠ none →
    before.root? (.binding a (entryName x)) ≠ none ∨
      (a = act ∧ ∃ t, (x, t, BindMode.ref) ∈ b.params)
  arg : ∀ a i, after.root? (.binding a (tempName "arg" i)) ≠ none →
    a = act ∧ i < b.params.length ∧ HasTail node

private theorem row_bindings (frames : R.ReachableFrames) (hr : R.Reached m)
    (run : RunningFrame R.code R.env m s st f) (hn : R.nodeOf f.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (entries : Entries b m.store f.act)
    (args : ∀ act i, m.store.root? (.binding act (tempName "arg" i)) ≠ none →
      act = f.act ∧ i < b.params.length ∧ TransferOnly b node)
    (hres : R.result m st f = .ok store evs ctl) {before : Nat → Option Store}
    (hm : accessesMatch R.tc (R.val m f) m.store before f.act ctl.pendingDest (RowEvent.accesses evs)
      (nodeAccesses (ctxAt R.tc (R.pr fn) b j) a node.evs) = true) :
    RowBindings m.store store f.act b node := by
  have agree := running_agrees frames hr run hn hb ha
  simp only [frameAgrees, Bool.and_eq_true] at agree
  have ht := agree.1.2.1.2
  have effect := result_effect hres
  refine ⟨effect.acts, ?_, ?_⟩
  · intro act x hx
    rcases effect.kept _ hx with ⟨z, hz, hw, he⟩ | ⟨h, _⟩
    · rcases recorded_write hr hb hj ha entries ht hm hz hw with h | ⟨y, _, hy, _, dest⟩
      · exact absurd (h _ _ he) (entry_reserved x)
      · obtain ⟨heq, hname⟩ := Root.binding.inj (hy.symm.trans he)
        exact .inr ⟨heq.symm, (dest.entry_only hname).2⟩
    · exact .inl h
  · intro act i hi
    rcases effect.kept _ hi with ⟨z, hz, hw, he⟩ | ⟨old, kept⟩
    · rcases recorded_write hr hb hj ha entries ht hm hz hw with h | ⟨y, e, hy, mem, dest⟩
      · exact absurd (h _ _ he) (arg_reserved i)
      · obtain ⟨heq, hname⟩ := Root.binding.inj (hy.symm.trans he)
        obtain ⟨tail, lt⟩ := dest.arg_only hname
        exact ⟨heq.symm, lt, e, mem, tail⟩
    · obtain ⟨rfl, lt, ht'⟩ := args act i old
      obtain ⟨z, hz, hc, he⟩ := transfer_consumes hm ht' lt
      exact absurd he (kept z hz hc)

private structure TailFacts (b : Body Ty) (node : Node Ty) : Prop where
  last : ∀ e, node.evs.getLast? = some e → (Ev.isTailCall e || Ev.isScopeExit e) = true
  forward : node.back = none
  transfer : ∀ k ∈ node.succ, ∃ dst, b.nodes[k]? = some dst ∧ TransferOnly b dst

section
omit [DecidableEq Ty]

private theorem find_tail {es : List (Ev Ty)} (h : ∃ e ∈ es, Ev.isTailCall e = true) :
    ∃ pre e post, es = pre ++ e :: post ∧ Ev.isTailCall e = true ∧
      es.findIdx? Ev.isTailCall = some pre.length := by
  induction es with
  | nil => simp at h
  | cons x xs ih =>
    cases hx : Ev.isTailCall x with
    | true => exact ⟨[], x, xs, rfl, hx, by simp [List.findIdx?_cons, hx]⟩
    | false =>
      obtain ⟨e, he, ht⟩ := h
      rcases List.mem_cons.mp he with rfl | he
      · rw [hx] at ht
        contradiction
      obtain ⟨pre, y, post, heq, hy, hf⟩ := ih ⟨e, he, ht⟩
      exact ⟨x :: pre, y, post, congrArg (List.cons x) heq, hy, by simp [List.findIdx?_cons, hx, hf]⟩

private theorem tail_last (pre : List (Ev Ty)) {e : Ev Ty} {post : List (Ev Ty)}
    (ht : Ev.isTailCall e = true) (hs : post.all Ev.isScopeExit = true) (y : Ev Ty)
    (hy : (pre ++ e :: post).getLast? = some y) : (Ev.isTailCall y || Ev.isScopeExit y) = true := by
  have he : (pre ++ e :: post).getLast? = (e :: post).getLast? := by
    clear hy
    induction pre with
    | nil => rfl
    | cons x xs ih => cases xs <;> exact ih
  rw [he] at hy
  obtain ⟨pre', h⟩ := last_split hy
  have hm : y ∈ e :: post := by rw [h]; simp
  rcases List.mem_cons.mp hm with rfl | hm
  · simp [ht]
  · simp [List.all_eq_true.mp hs y hm]

end

private theorem tail_facts {prog : OwnProgram Ty} (hg : tailCallsTransfer prog = true)
    (typed : callsTyped tc prog = true) (hb : prog[fn]? = some b) (hj : b.nodes[j]? = some node)
    (ht : HasTail node) : TailFacts b node := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp hg b (List.mem_of_getElem? hb)) node
    (List.mem_of_getElem? hj)
  obtain ⟨pre, e, post, he, ht', hf⟩ := find_tail ht
  obtain ⟨ends, check⟩ := Bool.and_eq_true_iff.mp check
  have exits : post.all Ev.isScopeExit = true := by
    have hs : (node.evs.drop (pre.length + 1)).all Ev.isScopeExit = true := by
      simpa only [tailCallEnds, hf] using ends
    rw [he, ← List.drop_drop, List.drop_append_length] at hs
    exact hs
  simp only [hf, Bool.and_eq_true] at check
  refine ⟨?_, Option.isNone_iff_eq_none.mp check.1.1, ?_⟩
  · rw [he]
    exact tail_last pre ht' exits
  · intro k hk
    have hd := List.all_eq_true.mp check.2 k hk
    cases h : b.nodes[k]? with
    | none => simp [h] at hd
    | some dst =>
      refine ⟨dst, rfl, ?_⟩
      simp only [h] at hd
      split at hd <;> try contradiction
      rename_i g n hevs
      have hevt := typed_event typed hb h (e := .transfer g n) (by simp [hevs])
      have hn : n = b.params.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hevt).2
      exact ⟨g, hn ▸ hevs⟩

/-- A control returning to this function keeps its body. If an argument
slot was written, the next node must consume it. -/
private def Continues (R : Realized C P Ty) (fn : Nat) (b : Body Ty) (node : Node Ty) (p : P) : Prop :=
  ∃ k, R.nodeOf p = some (fn, k) ∧
    (HasTail node → ∃ dst, b.nodes[k]? = some dst ∧ TransferOnly b dst)

omit [DecidableEq Ty] [Code C P] in
private theorem next_continues (tails : HasTail node → TailFacts b node) {p : P}
    (h : (match R.nodeOf p with
      | some (g, k) => g == fn && (node.succ.contains k || node.back == some k)
      | none => false) = true) : Continues R fn b node p := by
  cases hp : R.nodeOf p with
  | none => simp [hp] at h
  | some pair =>
    obtain ⟨g, k⟩ := pair
    simp only [hp, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, he⟩ := h
    refine ⟨k, hp, ?_⟩
    intro ht
    have facts := tails ht
    apply facts.transfer k
    simpa [facts.forward] using he

/-! ## Reserved bindings across the stack

An entry binding is local to a live activation and names a reference
parameter of that frame's function. Only the top frame can have captured
arguments, and its next row must be a transfer. -/

private def SafeDest (dests : List Place) := ∀ d ∈ dests, Ordinary d.root

private structure Active (R : Realized C P Ty) (store : Store) (fs : List (Frame P)) : Prop where
  live : ∀ g ∈ fs, g.act ∈ store.acts
  distinct : (fs.map Frame.act).Nodup
  dest : ∀ g ∈ fs, SafeDest g.dests
  allocated : ∀ a x, store.root? (.binding a (entryName x)) ≠ none → a ∈ store.acts
  entries : ∀ g ∈ fs, ∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
    Entries b store g.act

private def Ready (R : Realized C P Ty) (store : Store) (fs : List (Frame P)) :=
  ∀ a i, store.root? (.binding a (tempName "arg" i)) ≠ none →
    ∀ f rest, fs = f :: rest → ∀ fn j b node, R.nodeOf f.point = some (fn, j) →
      R.prog[fn]? = some b → b.nodes[j]? = some node →
        a = f.act ∧ i < b.params.length ∧ TransferOnly b node

private structure Stack (R : Realized C P Ty) (store : Store) (fs : List (Frame P)) : Prop where
  active : Active R store fs
  ready : Ready R store fs

/-- A release can remove a reserved binding. A write to an ordinary
destination cannot introduce one. -/
private structure Preserves (before after : Store) : Prop where
  acts : after.acts = before.acts
  kept : ∀ a x, ¬Written x → after.root? (.binding a x) ≠ none → before.root? (.binding a x) ≠ none

section
omit [DecidableEq Ty] [Code C P]
variable {before after : Store} {fs : List (Frame P)} {p : P}

private theorem Preserves.refl (s : Store) : Preserves s s :=
  ⟨rfl, fun _ _ _ h => h⟩

private theorem Preserves.trans (h : Preserves before store) (h' : Preserves store after) :
    Preserves before after :=
  ⟨h'.acts.trans h.acts, fun a x hx hr => h.kept a x hx (h'.kept a x hx hr)⟩

private theorem Preserves.put {q : Place} {w : Option Held}
    (hp : store.put q w = some after) (hw : w.isSome = true → Ordinary q.root) :
    Preserves store after := by
  obtain ⟨ha, hk⟩ := put_effect hp
  refine ⟨ha, ?_⟩
  intro a x hx hr
  rcases hk _ hr with ⟨eq, hs⟩ | ⟨h, _⟩
  · exact (hx (hw hs _ _ eq)).elim
  · exact h

private theorem Stack.keep (h : Stack R store fs) (hp : Preserves store after) : Stack R after fs := by
  refine ⟨⟨?_, h.active.distinct, h.active.dest, ?_, ?_⟩, ?_⟩
  · rw [hp.acts]
    exact h.active.live
  · intro a x hx
    rw [hp.acts]
    exact h.active.allocated a x (hp.kept _ _ (entry_reserved x) hx)
  · intro g hg fn j b hn hb x v hv
    have he := hp.kept _ _ (entry_reserved x) (by rw [hv]; simp)
    cases hroot : store.root? (.binding g.act (entryName x)) with
    | none => exact (he hroot).elim
    | some y => exact h.active.entries g hg fn j b hn hb x y hroot
  · intro a i hi
    exact h.ready a i (hp.kept a _ (arg_reserved i) hi)

private theorem Active.row (h : Active R before (f :: fs))
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (row : RowBindings before store f.act b node) : Active R store (f :: fs) := by
  refine ⟨?_, h.distinct, h.dest, ?_, ?_⟩
  · rw [row.acts]
    exact h.live
  · intro a x hx
    rw [row.acts]
    rcases row.entry a x hx with old | ⟨rfl, _⟩
    · exact h.allocated a x old
    · exact h.live f (.head _)
  · intro g hg fn' j' b' hn' hb' x v hv
    rcases row.entry g.act x (by rw [hv]; simp) with old | ⟨eq, param⟩
    · cases he : before.root? (.binding g.act (entryName x)) with
      | none => exact (old he).elim
      | some y => exact h.entries g hg fn' j' b' hn' hb' x y he
    · rcases List.mem_cons.mp hg with rfl | hg
      · rw [hn] at hn'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn')
        rw [hb] at hb'
        obtain rfl := Option.some.inj hb'
        exact param
      · have hd := (List.nodup_cons.mp (show (f.act :: fs.map Frame.act).Nodup from h.distinct)).1
        exact (hd (List.mem_map.mpr ⟨g, hg, eq⟩)).elim

private theorem Active.resume (h : Active R store (f :: fs))
    (hn : R.nodeOf f.point = some (fn, j)) {k : Nat} (hp : R.nodeOf p = some (fn, k)) :
    Active R store ({f with point := p} :: fs) := by
  refine ⟨?_, h.distinct, ?_, h.allocated, ?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact h.live f (.head _)
    · exact h.live g (.tail _ hg)
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact h.dest f (.head _)
    · exact h.dest g (.tail _ hg)
  · intro g hg fn' j' b' hg' hb'
    rcases List.mem_cons.mp hg with rfl | hg
    · change R.nodeOf p = _ at hg'
      rw [hp] at hg'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hg')
      exact h.entries f (.head _) fn j b' hn hb'
    · exact h.entries g (.tail _ hg) fn' j' b' hg' hb'

private theorem Active.advance (h : Active R store (f :: fs))
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (row : RowBindings before store f.act b node) (next : Continues R fn b node p) :
    Stack R store ({f with point := p} :: fs) := by
  obtain ⟨k, hp, ht⟩ := next
  refine ⟨h.resume hn hp, ?_⟩
  intro a i hi g rest he fn' j' b' node' hn' hb' hj'
  obtain ⟨ha, lt, tail⟩ := row.arg a i hi
  obtain ⟨dst, hd, transfer⟩ := ht tail
  obtain ⟨rfl, rfl⟩ := List.cons.inj he
  change R.nodeOf p = _ at hn'
  rw [hp] at hn'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn')
  rw [hb] at hb'
  obtain rfl := Option.some.inj hb'
  rw [hd] at hj'
  obtain rfl := Option.some.inj hj'
  exact ⟨ha, lt, transfer⟩

private theorem drop_root {a : ActId} {x : String}
    (hr : (store.dropActivation act).root? (.binding a x) ≠ none) :
    a ≠ act ∧ (store.dropActivation act).root? (.binding a x) = store.root? (.binding a x) := by
  unfold Store.root? Store.dropActivation at hr ⊢
  by_cases he : a = act
  · subst a
    rw [own_find?_filter_of_drops _ _ (by
      rintro ⟨r, v⟩ hz
      have eq : r = .binding act x := beq_iff_eq.mp hz
      subst r
      simp)] at hr
    exact (hr rfl).elim
  · refine ⟨he, ?_⟩
    rw [own_find?_filter_of_keeps _ _ (by
      rintro ⟨r, v⟩ hz
      have eq : r = .binding a x := beq_iff_eq.mp hz
      subst r
      exact bne_iff_ne.mpr he)]

private theorem Active.pop (h : Active R store (f :: fs))
    (row : RowBindings before store f.act b node) (ht : ¬HasTail node) :
    Stack R (store.dropActivation f.act) fs := by
  have hd := List.nodup_cons.mp (show (f.act :: fs.map Frame.act).Nodup from h.distinct)
  refine ⟨⟨?_, hd.2, fun g hg => h.dest g (.tail _ hg), ?_, ?_⟩, ?_⟩
  · intro g hg
    exact List.mem_filter.mpr ⟨h.live g (.tail _ hg),
      bne_iff_ne.mpr (fun he => hd.1 (List.mem_map.mpr ⟨g, hg, he⟩))⟩
  · intro a x hx
    obtain ⟨ne, he⟩ := drop_root hx
    rw [he] at hx
    exact List.mem_filter.mpr ⟨h.allocated a x hx, bne_iff_ne.mpr ne⟩
  · intro g hg fn j b hn hb x v hv
    have he := (drop_root (store := store) (act := f.act) (a := g.act) (x := entryName x)
      (by rw [hv]; simp)).2
    exact h.entries g (.tail _ hg) fn j b hn hb x v (he.symm.trans hv)
  · intro a i hi
    rw [(drop_root hi).2] at hi
    exact (ht (row.arg a i hi).2.2).elim

private theorem bind_effect (store : Store) (act : ActId) (args : List (String × Held)) :
    (bindArgs store act args).acts = act :: store.acts ∧
    ∀ a x, (bindArgs store act args).root? (.binding a x) ≠ none →
      store.root? (.binding a x) ≠ none ∨ (a = act ∧ x ∈ args.map Prod.fst) := by
  let I := fun s : Store => s.acts = act :: store.acts ∧
    ∀ a x, s.root? (.binding a x) ≠ none →
      store.root? (.binding a x) ≠ none ∨ (a = act ∧ x ∈ args.map Prod.fst)
  apply Joins.fold_inv I (init := store.beginActivation act)
    (xs := args) (f := fun s nv => s.setRoot (.binding act nv.1) (some nv.2))
    ⟨rfl, fun _ _ h => .inl h⟩
  intro s hs nv hn
  refine ⟨hs.1, ?_⟩
  intro a x hx
  by_cases he : Root.binding a x = .binding act nv.1
  · obtain ⟨rfl, rfl⟩ := Root.binding.inj he
    exact .inr ⟨rfl, List.mem_map.mpr ⟨nv, hn, rfl⟩⟩
  · rw [Store.root?_setRoot_other _ _ he] at hx
    exact hs.2 a x hx

private structure Callee (R : Realized C P Ty) (entry : P) (args : List (String × Held)) : Prop where
  noArg : ∀ i, tempName "arg" i ∉ args.map Prod.fst
  entries : ∀ fn j b, R.nodeOf entry = some (fn, j) → R.prog[fn]? = some b →
    ∀ x, entryName x ∈ args.map Prod.fst → ∃ t, (x, t, BindMode.ref) ∈ b.params

private theorem callee_names {g : Nat} {args : List (String × Held)}
    (names : namesFormed R.prog = true) (hn : R.nodeOf p = some (g, 0))
    (hb : args.map Prod.fst = ((R.prog[g]?).map Body.boundNames).getD []) :
    Callee R p args := by
  cases hg : R.prog[g]? with
  | none =>
    simp only [hg, Option.map_none, Option.getD_none] at hb
    constructor
    · simp [hb]
    · intro fn j b h
      rw [hn] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [hg]
  | some cb =>
    simp only [hg, Option.map_some, Option.getD_some] at hb
    have bound : ∀ x ∈ args.map Prod.fst, Written x ∨
        ∃ y t, (y, t, BindMode.ref) ∈ cb.params ∧ entryName y = x := by
      intro x hx
      rw [hb, Body.boundNames] at hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨⟨y, t, mode⟩, hm, rfl⟩ := List.mem_map.mp hx
        exact .inl (param_written names (List.mem_of_getElem? hg) hm)
      · obtain ⟨⟨y, t, mode⟩, hm, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hm, he⟩ := List.mem_filter.mp hm
        have eq : mode = .ref := beq_iff_eq.mp he
        subst mode
        exact .inr ⟨y, t, hm, rfl⟩
    constructor
    · intro i hi
      rcases bound _ hi with h | ⟨y, _, _, he⟩
      · exact arg_reserved i h
      · have ht := congrArg tag he
        simp [tag_entry, tag_arg] at ht
    · intro fn j b hn' hb' x hx
      rw [hn] at hn'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn')
      rw [hg] at hb'
      obtain rfl := Option.some.inj hb'
      rcases bound _ hx with h | ⟨y, t, hm, he⟩
      · exact (entry_reserved x h).elim
      · exact ⟨t, entry_inj he ▸ hm⟩

/-- A call's initial bindings never include argument temporaries. -/
theorem no_argument {g : Nat} {args : List (String × Held)}
    (names : namesFormed R.prog = true) (hn : R.nodeOf p = some (g, 0))
    (hb : args.map Prod.fst = ((R.prog[g]?).map Body.boundNames).getD []) :
    ∀ i, tempName "arg" i ∉ args.map Prod.fst :=
  (callee_names (R := R) names hn hb).noArg

private theorem Active.push (h : Active R store fs) {g : Frame P} {args : List (String × Held)}
    (fresh : g.act ∉ store.acts) (dest : SafeDest g.dests) (callee : Callee R g.point args)
    (empty : ∀ a i, store.root? (.binding a (tempName "arg" i)) = none) :
    Stack R (bindArgs store g.act args) (g :: fs) := by
  obtain ⟨ha, hk⟩ := bind_effect store g.act args
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [ha]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .head _
    · exact .tail _ (h.live y hy)
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, h.distinct⟩
    intro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    exact fresh (he ▸ h.live y hy)
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact dest
    · exact h.dest y hy
  · intro a x hx
    rw [ha]
    rcases hk a _ hx with old | ⟨rfl, _⟩
    · exact .tail _ (h.allocated a x old)
    · exact .head _
  · intro y hy fn j b hn hb x v hv
    rcases hk y.act (entryName x) (by rw [hv]; simp) with old | ⟨eq, hm⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (fresh (h.allocated _ x old)).elim
      cases he : store.root? (.binding y.act (entryName x)) with
      | none => exact (old he).elim
      | some w => exact h.entries y hy fn j b hn hb x w he
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact callee.entries fn j b hn hb x hm
      · exact (fresh (eq ▸ h.live y hy)).elim
  · intro a i hi
    rcases hk a _ hi with old | ⟨_, hm⟩
    · exact (old (empty a i)).elim
    · exact (callee.noArg i hm).elim

end

/-! ## What each admitted control may change -/

private def Route (R : Realized C P Ty) (fn : Nat) (b : Body Ty) (node : Node Ty) : Control P → Prop
  | .goto p | .scopeExit _ _ p => Continues R fn b node p
  | .call entry args dest resume =>
    ¬HasTail node ∧ Continues R fn b node resume ∧ Callee R entry args ∧ SafeDest dest
  | .ret _ => ¬HasTail node
  | .create .shared _ _ d p => Continues R fn b node p ∧ Ordinary d.root
  | _ => False

omit [DecidableEq Ty] in
private theorem not_tail (tails : HasTail node → TailFacts b node) {e : Ev Ty}
    (he : node.evs.getLast? = some e) (hn : (Ev.isTailCall e || Ev.isScopeExit e) = false) : ¬HasTail node :=
  fun ht => Bool.false_ne_true (hn.symm.trans ((tails ht).last e he))

private theorem route (hseq : R.prog.sequential = true) (hg : tailCallsTransfer R.prog = true)
    (hr : R.Reached m)
    (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (hf : nodeFormed (ctxAt R.tc (R.pr fn) b j) a node.evs = true)
    (entries : Entries b store f.act)
    (ht : node.transfers = false → refsTyped R.tc store (R.rootTy st.frames store) b f.act
      (afterEvents (ctxAt R.tc (R.pr fn) b j) a node.evs) = true)
    (hc : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a node.evs
      store f.act ctl = true) : Route R fn b node ctl := by
  have hnc : ctl.concurrent = false := by
    cases hcon : ctl.concurrent with
    | false => rfl
    | true =>
      obtain ⟨e, he, hce⟩ := controlMatches_concurrent hc hcon
      have := OwnProgram.sequential_node hseq hb hj e (Ev.mem_of_getLast? he)
      rw [hce] at this
      cases this
  obtain ⟨_, _, _, typed, _, _, _, _, names, _⟩ := hr.1
  have tails := tail_facts hg typed hb hj
  have hs := event_names names (List.mem_of_getElem? hb) node (List.mem_of_getElem? hj)
  have next (p : P) (h : (match R.nodeOf p with
      | some (g, k) => g == fn &&
        ((b.nodes[j]?).map fun nd => nd.succ.contains k || nd.back == some k).getD false
      | none => false) = true) : Continues R fn b node p := by
    simp only [hj, Option.map_some, Option.getD_some] at h
    exact next_continues tails h
  unfold controlMatches at hc
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = pair at hc
  obtain ⟨ls, ends⟩ := pair
  cases ctl
  case goto p =>
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i g n hl
      obtain ⟨pre, he⟩ := last_split hl
      have ty := typed_event typed hb hj (e := .transfer g n) (by simp [he])
      have eq : g = fn := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ty).1
      subst g
      exact ⟨0, beq_iff_eq.mp h, fun ht' => (not_tail tails hl rfl ht').elim⟩
    · exact next p (Bool.and_eq_true_iff.mp h).2
  case scopeExit es rs p => exact next p (Bool.and_eq_true_iff.mp hc).2
  case call entry args dest resume =>
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i g actual ws d hl
      obtain ⟨pre, he⟩ := last_split hl
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨not_tail tails hl rfl, next resume h.2, callee_names names h.1.1.1 h.1.1.2, ?_⟩
      intro q hq
      rw [h.1.2] at hq
      obtain ⟨x, hx, rfl⟩ : ∃ x, d = some x ∧ Place.binding f.act x = q := by
        cases d with
        | none => cases hq
        | some x => exact ⟨x, rfl, (List.mem_singleton.mp hq).symm⟩
      have hw := hs (.call g actual ws d false) (by simp [he]) x (by simp [Ev.names, hx])
      intro act y eq
      exact (Root.binding.inj eq).2 ▸ hw
    · rename_i p g actual ws hl
      obtain ⟨pre, he⟩ := last_split hl
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨not_tail tails hl rfl, next resume h.1.2, callee_names names h.1.1.1 h.1.1.2, ?_⟩
      intro q hq
      have hd := h.2
      cases dest with
      | nil => cases hq
      | cons d ds =>
        cases ds with
        | cons => contradiction
        | nil =>
          obtain rfl := List.mem_singleton.mp hq
          have hnt := no_transfer hf he (by intro _ _ eq; cases eq)
          exact update_dest hr hb hj ha entries (ht hnt) he hd
    · contradiction
  case ret =>
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i src ref hl
      exact not_tail tails hl rfl
    · contradiction
  case create kind walk v d p =>
    cases kind <;> try contradiction
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i x src t hl
      obtain ⟨pre, he⟩ := last_split hl
      have hw := hs (.share x src t) (by simp [he]) x (by simp [Ev.names])
      have eq : d = Place.binding f.act x :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
      refine ⟨next p (Bool.and_eq_true_iff.mp h).2, ?_⟩
      subst d
      intro act y hy
      exact (Root.binding.inj hy).2 ▸ hw
    · contradiction
  all_goals first
    | contradiction
    | simp [Control.concurrent] at hnc

/-- The same row facts are used before committing a control and in
preservation by a step which can commit it. -/
private structure RowFacts (R : Realized C P Ty) (m : Machine P) (f : Frame P)
    (fn j : Nat) (store : Store) (ctl : Control P) (b : Body Ty) (node : Node Ty) (a : AState Ty) : Prop where
  body : R.prog[fn]? = some b
  atNode : b.nodes[j]? = some node
  state : R.stateAt fn j = some a
  formed : nodeFormed (ctxAt R.tc (R.pr fn) b j) a node.evs = true
  control : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a node.evs
    store f.act ctl = true
  bindings : RowBindings m.store store f.act b node
  route : Route R fn b node ctl

private theorem row_facts (hseq : R.prog.sequential = true) (row : RowEventsAgree)
    (frames : R.ReachableFrames) (hg : tailCallsTransfer R.prog = true)
    (hr : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (hn : R.nodeOf f.point = some (fn, j)) (hs : Stack R m.store st.frames)
    (hres : R.result m st f = .ok store evs ctl) :
    ∃ b node a, RowFacts R m f fn j store ctl b node a := by
  obtain ⟨fn', j', hn', hstep⟩ := realizes_at hr.1 run
  rw [hn] at hn'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn')
  unfold Realized.result at hres
  rw [hres] at hstep
  obtain ⟨c, a, node, hat, hacts, _⟩ := stepRealizes_ok hstep
  have hf := nodeFormed_of_programFormed hr.1.2.1 hat
  obtain ⟨b, hb, hi, hj, rfl⟩ := nodeAt?_some hat
  have ha := Realized.stateAt_of hb hi
  obtain ⟨rest, he⟩ := run.2.2.2.2.2
  have entries := hs.active.entries f (by rw [he]; exact .head _) fn j b hn hb
  obtain ⟨hmatch, hc⟩ := Bool.and_eq_true_iff.mp hacts
  have hm := (Bool.and_eq_true_iff.mp hmatch).2
  have bindings := row_bindings frames hr run hn hb hj ha entries
    (fun act i h => hs.ready act i h f rest he fn j b node hn hb hj) hres hm
  have active := hs.active
  rw [he] at active
  have post := (active.row hn hb bindings).entries f (.head _) fn j b hn hb
  exact ⟨b, node, a, hb, hj, ha, hf, hc, bindings,
    route (st := st) hseq hg hr hb hj ha hf post
      (fun hnt => (agree_after row frames hr run hn hb hj ha hres hnt).2.2) hc⟩

/-! ## Pending releases and lifecycle writes -/

-- Scope exits queue releases and those can end objects without a receiver.
-- Only Control.tail queues a drop, and Route implements transfers by goto.
private def SafePending (ps : List Pending) : Prop :=
  ∀ p ∈ ps, match p with
    | .release .. => True
    | .endOfLife _ r => r = none
    | .drop _ => False

private def Valid (R : Realized C P Ty) (m : Machine P) : Prop :=
  m.ended = none → ∀ st, m.strands = [st] →
    st.id = [] ∧ st.redirect = [] ∧ SafePending st.pending ∧ Stack R m.store st.frames

section
omit [DecidableEq Ty] [Code C P]
variable {m' : Machine P} {ps : List Pending} {x : Strand P}

private theorem SafePending.append {qs : List Pending} (h : SafePending ps) (h' : SafePending qs) :
    SafePending (ps ++ qs) := by
  intro p hr
  exact (List.mem_append.mp hr).elim (h p) (h' p)

private theorem valid_set (hs : m.strands = [x]) (hid : st.id = x.id) (hd : st.redirect = [])
    (root : st.id = []) (hp : SafePending st.pending) (h : Stack R m.store st.frames) :
    Valid R (m.setStrand st) := by
  intro _ y hy
  have eq : st = y := by simpa [Machine.setStrand, hs, hid] using hy
  subst y
  exact ⟨root, hd, hp, h⟩

private theorem emit_store (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).store = m.store := by unfold Machine.emit; split <;> rfl

private theorem after_row (m : Machine P) (s : StrandId) (store : Store) (es : List RowEvent) :
    (m.afterRow s store es).store = store ∧ (m.afterRow s store es).origins = m.origins ∧
      (m.afterRow s store es).strands = m.strands := by
  have he : (m.afterRow s store es).store = store ∧ (m.afterRow s store es).origins = m.origins := by
    unfold Machine.afterRow Machine.noteClaims
    refine Joins.fold_inv (fun y : Machine P => y.store = store ∧ y.origins = m.origins) ?_ ?_
    · unfold Machine.emit
      split <;> exact ⟨rfl, rfl⟩
    · intro y hy a _
      split <;> (try split) <;> exact hy
  exact ⟨he.1, he.2, by simp only [Machine.afterRow, Machine.noteClaims_strands, Machine.emit_strands]⟩

private theorem lifecycle_preserves {hs : List ObjId} {d : Place} {v : Held}
    (hd : Ordinary d.root) (h : lifecycleWrite m s hs d v = .ok m') :
    Preserves m.store m'.store := by
  simp only [lifecycleWrite] at h
  split at h
  · rename_i store _ hp
    cases h
    rw [emit_store]
    exact Preserves.put hp (fun _ => hd)
  · cases h

private theorem create_preserves {hs : List ObjId} {o : ObjId} {w : Owned → List ObjId}
    {v : Owned} {d : Place} (hd : Ordinary d.root)
    (h : create m s hs o .shared w v d = .ok m') : Preserves m.store m'.store := by
  unfold create at h
  have hw := lifecycle_preserves hd h
  rw [emit_store] at hw
  refine Preserves.trans ?_ hw
  refine ⟨rfl, ?_⟩
  intro a x _ hx
  change (m.store.setRoot (.state o) (some (.owned v))).root? (.binding a x) ≠ none at hx
  rwa [Store.root?_setRoot_other _ _ (by intro h; cases h)] at hx

private theorem handle_end {o : ObjId} (h : endHandle m s o none = .ok (m', ps)) :
    m'.store = m.store ∧ SafePending ps := by
  simp only [endHandle] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨emit_store _ _ _, by simp [SafePending]⟩)

private theorem handles_end {os : List ObjId} (h : endHandles m s os = .ok (m', ps)) :
    m'.store = m.store ∧ SafePending ps := by
  induction os generalizing m m' ps with
  | nil => cases h; exact ⟨rfl, by simp [SafePending]⟩
  | cons o os ih =>
    cases h1 : endHandle m s o none with
    | error _ => simp [endHandles, h1] at h
    | ok res =>
      obtain ⟨m1, p⟩ := res
      cases h2 : endHandles m1 s os with
      | error _ => simp [endHandles, h1, h2] at h
      | ok res =>
        obtain ⟨m2, q⟩ := res
        simp only [endHandles, h1, h2] at h
        cases h
        obtain ⟨hs, hp⟩ := handle_end h1
        obtain ⟨hs', hq⟩ := ih h2
        exact ⟨hs'.trans hs, hp.append hq⟩

private theorem release_keeps {w : Owned → List ObjId} {p : Place}
    (h : release w m s p = .ok (m', ps)) : Preserves m.store m'.store ∧ SafePending ps := by
  simp only [release] at h
  split at h
  · rename_i v store _ hp
    have kept := Preserves.put hp (by intro he; contradiction)
    cases v with
    | ref | range =>
      cases h
      rw [emit_store]
      exact ⟨kept, by simp [SafePending]⟩
    | owned v =>
      obtain ⟨he, hn⟩ := handles_end h
      rw [he]
      refine ⟨?_, hn⟩
      split <;> simp only [emit_store] <;> exact kept
  · cases h

private theorem life_keeps {o : ObjId} (h : endOfLife m s o none = .ok (m', ps)) :
    m'.store = m.store ∧ SafePending ps := by
  simp only [endOfLife] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨emit_store _ _ _, by simp [SafePending]⟩)

private theorem pending_keeps {p : Pending} {eff : List Effect}
    (hs : m.strands = [x]) (hid : st.id = x.id) (hd : st.redirect = [])
    (root : st.id = []) (hp : SafePending (p :: st.pending)) (stack : Stack R m.store st.frames)
    (h : pendingStep m st p = .next m' eff) : Valid R m' := by
  have ht : SafePending st.pending := fun q hm => hp q (.tail _ hm)
  cases p with
  | release q w =>
    cases hr : release w m st.id q with
    | error _ => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨m2, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      obtain ⟨kept, clean⟩ := release_keeps hr
      exact valid_set ((release_strands hr).trans hs) hid hd root (clean.append ht) (stack.keep kept)
  | drop act => exact (show False from hp _ (.head _)).elim
  | endOfLife o r =>
    have he : r = none := hp _ (.head _)
    subst r
    cases hr : endOfLife m st.id o none with
    | error _ => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨m2, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      obtain ⟨kept, clean⟩ := life_keeps hr
      exact valid_set ((endOfLife_strands hr).trans hs) hid hd root (clean.append ht) (kept.symm ▸ stack)

private theorem reached_dest (hd : st.redirect = []) (p : Place) : st.reached p = p := by
  unfold Strand.reached Strand.reach
  split <;> rw [show st.redirect = [] from hd] <;> rfl

end

section
omit [DecidableEq Ty] [Code C P]
variable {x : Strand P} {m' : Machine P} {eff e : List Effect} {accs : List Access}
  {env : Env} {callers : List (Frame P)} {before : Store}

private theorem valid_ended {v : Held} :
    Valid R (({m with ended := some v} : Machine P).emit s [.ended]) := by
  intro he
  unfold Machine.emit at he
  split at he <;> contradiction

private theorem returned {hs : List ObjId} (ds : List Place) (vs : List Owned)
    (hd : SafeDest ds) (stack : Stack R m.store callers)
    (h : writePairs m s hs (ds.zip (vs.map Held.owned)) = .ok m') :
    Stack R m'.store callers := by
  induction vs generalizing m ds with
  | nil => cases ds <;> cases h <;> exact stack
  | cons v vs ih =>
    cases ds with
    | nil => cases h; exact stack
    | cons d ds =>
      change writePairs m s hs ((d, .owned v) :: ds.zip (vs.map Held.owned)) = .ok m' at h
      cases hw : lifecycleWrite m s hs d (.owned v) with
      | error _ => simp [writePairs, hw] at h
      | ok z =>
        simp only [writePairs, hw] at h
        exact ih (m := z) (ds := ds) (fun p hp => hd p (.tail _ hp))
          (stack.keep (lifecycle_preserves (hd d (.head _)) hw)) h

private theorem return_keeps (hs : m.strands = [x]) (hid : st.id = x.id)
    (hd : st.redirect = []) (root : st.id = []) (hp : SafePending st.pending)
    (ha : Active R m.store (f :: callers)) (row : RowBindings before m.store f.act b node)
    (ht : ¬HasTail node) {r : List Owned}
    (h : applyControl env m st f callers (.ret r) accs eff = .next m' e) : Valid R m' := by
  have hset : ∀ (m0 : Machine P) (y : Strand P), m0.strands = m.strands → y.id = st.id →
      y.redirect = st.redirect → y.pending = st.pending → Stack R m0.store y.frames →
      Valid R (m0.setStrand y) := by
    intro m0 y h0 hy hr hpend stack
    exact valid_set (h0.trans hs) (hy.trans hid) (hr.trans hd) (hy.trans root) (hpend.symm ▸ hp) stack
  have dest := ha.dest f (.head _)
  cases callers with
  | nil =>
    have empty : Stack R m.store [] := by
      refine ⟨⟨by simp, by simp, by simp, ha.allocated, by simp⟩, ?_⟩
      intro _ _ _ _ _ he
      cases he
    simp only [applyControl, root, List.isEmpty_nil, Bool.true_and, ↓reduceIte] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact valid_ended)
      | (cases h; exact hset _ _ rfl rfl rfl rfl empty)
  | cons g rest =>
    have popped := ha.pop row ht
    have pairs : (if !f.dests.isEmpty then (f.dests.map st.reached).zip (r.map Held.owned)
                  else []) = (f.dests.map st.reached).zip (r.map Held.owned) := by
      cases f.dests <;> rfl
    have safe : SafeDest (f.dests.map st.reached) := by
      intro p hp
      obtain ⟨d, hmem, rfl⟩ := List.mem_map.mp hp
      rw [reached_dest hd]
      exact dest d hmem
    simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, pairs] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i m2 hw
      have hs' : m2.strands = m.strands := by
        rw [writePairs_strands hw]
        simp only [Machine.dropActivation, Machine.dropActivations, Machine.emit_strands]
      have stack := returned (f.dests.map st.reached) r safe (callers := g :: rest)
        (by simp only [Machine.dropActivation, Machine.dropActivations, List.foldl_cons,
          List.foldl_nil, emit_store]; exact popped) hw
      cases h
      exact hset _ _ hs' rfl rfl rfl stack
    · cases h

private theorem control_keeps (hs : m.strands = [x]) (hid : st.id = x.id)
    (hd : st.redirect = []) (root : st.id = []) (hp : SafePending st.pending)
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (ha : Active R m.store (f :: callers)) (row : RowBindings before m.store f.act b node)
    (fresh : (f.origin, (m.counts f.origin).acts) ∉ m.store.acts)
    (route : Route R fn b node ctl)
    (h : applyControl env m st f callers ctl accs eff = .next m' e) : Valid R m' := by
  have hset : ∀ (m0 : Machine P) (y : Strand P), m0.strands = m.strands → y.id = st.id →
      y.redirect = st.redirect → SafePending y.pending → Stack R m0.store y.frames →
      Valid R (m0.setStrand y) := by
    intro m0 y h0 hy hr hpend stack
    exact valid_set (h0.trans hs) (hy.trans hid) (hr.trans hd) (hy.trans root) hpend stack
  cases ctl
  case goto p =>
    simp only [applyControl] at h
    cases h
    exact hset _ _ rfl rfl rfl hp (ha.advance hn hb row route)
  case scopeExit es rs p =>
    have stack := ha.advance hn hb row (p := p) route
    have clean (qs : Releases) :
        SafePending (st.pending ++ qs.map fun (q, w) => Pending.release q w) := by
      apply hp.append
      intro p hm
      obtain ⟨⟨q, w⟩, _, rfl⟩ := List.mem_map.mp hm
      exact True.intro
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; refine hset _ _ ?_ rfl rfl (clean _) ?_
         · simp only [Machine.emit_strands]
         · simp only [emit_store]; exact stack)
      | (cases h; exact hset _ _ rfl rfl rfl (clean _) stack)
  case call entry args dest resume =>
    obtain ⟨ht, next, callee, safe⟩ := route
    obtain ⟨_, hr, _⟩ := next
    have empty (a : ActId) (i : Nat) :
        m.store.root? (.binding a (tempName "arg" i)) = none := by
      exact Classical.byContradiction fun hx => ht (row.arg a i hx).2.2
    let g : Frame P := { point := entry, act := (f.origin, (m.counts f.origin).acts),
                         dests := dest, origin := f.origin }
    have stack := (ha.resume hn hr).push (g := g) fresh safe callee empty
    simp only [applyControl] at h
    cases h
    refine hset _ _ (by simp only [Machine.setCounts, Machine.emit_strands]) rfl rfl hp ?_
    simp only [Machine.setCounts, emit_store]
    exact stack
  case ret r => exact return_keeps hs hid hd root hp ha row route h
  case create kind w v d p =>
    cases kind
    case shared =>
      obtain ⟨next, ordinary⟩ := route
      simp only [applyControl] at h
      split at h
      · rename_i m2 hc
        have he := create_strands hc
        rw [reached_dest hd] at hc
        have stack := (ha.advance hn hb row next).keep (create_preserves ordinary hc)
        cases h
        exact hset _ _ he rfl rfl hp stack
      · cases h
    all_goals cases route
  all_goals cases route

end

/-! ## Every prefix of the execution -/

private theorem valid_start (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) :
    Valid R (Machine.start R.code) := by
  have names : namesFormed R.prog = true := real.2.2.2.2.2.2.2.2.1
  have point : R.nodeOf (Code.entry R.code) = some (0, 0) := real.2.2.2.2.2.2.2.2.2.2.1
  have callee := callee_names (R := R) names point (StartState.names real)
  -- a binding of the start with a name of the machine's is an argument
  have argument : ∀ a x, ¬ Written x → (Machine.start R.code : Machine P).store.root? (.binding a x) ≠ none →
      a = (Code.entryStart (P := P) R.code).act ∧ x ∈ (Code.entryStart (P := P) R.code).args.map Prod.fst := by
    intro a x reserved held
    cases get : (Machine.start R.code : Machine P).store.root? (.binding a x) with
    | none => exact absurd get held
    | some h =>
      rcases Machine.start_root?_some get with here | ⟨_, _, _, eq, _⟩
      · rcases here.binding rfl with ⟨act, arg⟩ | ⟨_, v, _, mem⟩
        · exact ⟨act, List.mem_map_of_mem (f := Prod.fst) arg⟩
        · exact absurd ((StartState.realized real).named x v mem) reserved
      · cases eq
  intro _ st he
  simp only [Machine.start, Machine.startAt, List.cons.injEq] at he
  obtain rfl := he.1
  refine ⟨rfl, rfl, by simp [SafePending], ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact EntryStart.act_mem _
  · simp
  · simp [SafeDest]
  · intro a x h
    obtain ⟨rfl, _⟩ := argument a _ (entry_reserved x) h
    exact EntryStart.act_mem _
  · intro g hg fn j b hn hb
    obtain rfl := List.mem_singleton.mp hg
    intro x h hx
    exact callee.entries fn j b hn hb x (argument _ _ (entry_reserved x) (by rw [hx]; simp)).2
  · intro a i h
    exact absurd (argument a _ (arg_reserved i) h).2 (callee.noArg i)

private theorem valid_reached (hseq : R.prog.sequential = true) (wf : ReachableWellFormed)
    (row : RowEventsAgree) (frames : R.ReachableFrames)
    (hg : tailCallsTransfer R.prog = true) (hr : R.Reached m) : Valid R m := by
  refine reaches_invariant (Valid R) (valid_start hr.1) ?_ hr.2.2.1
  intro y y' src hy ih step
  have reached : R.Reached y := ⟨hr.1, hr.2.1, hy, hr.2.2.2⟩
  obtain ⟨x, hsts, mode, _⟩ := reached_shape hseq hr.1 hy
  cases src
  case host => exact (RunShape.no_production hsts mode step).elim
  case terminate =>
    obtain ⟨_, hend, _⟩ := stepAt_terminate step
    intro he
    rw [hend] at he
    contradiction
  rename_i s
  change stepBy R.code R.env y s = some y' at step
  obtain ⟨z, e, hss⟩ := stepBy_next step
  have eq : y' = commit z e := by
    unfold stepBy at step
    simp only [hss] at step
    split at step
    · exact (Option.some.inj step).symm
    · cases step
  subst y'
  change Valid R z
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have hstx := RunShape.strand_eq hsts hs
  subst x
  obtain ⟨root, hd, clean, stack⟩ := ih hend st hsts
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    rw [hp] at clean
    exact pending_keeps (st := {st with steps := st.steps + 1, pending := rest})
      hsts rfl hd root clean stack hss
  | nil =>
    rw [stepStrand_row hend hs hcomp hexh hp mode] at hss
    have hreach : ({st with steps := st.steps + 1} : Strand P).reach = st.reach := rfl
    unfold rowStep at hss
    rw [hreach] at hss
    cases hfr : st.frames with
    | nil => simp [hfr] at hss
    | cons f callers =>
      have run : RunningFrame R.code R.env y s st f := ⟨hy, hend, hs, hp, mode, callers, hfr⟩
      obtain ⟨fn, j, hn, _⟩ := realizes_at hr.1 run
      cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) y.store [] with
      | stuck why => simp [hfr, hex] at hss
      | ok store evs ctl =>
        simp only [hfr, hex] at hss
        obtain ⟨b, node, a, facts⟩ := row_facts hseq row frames hg reached run hn stack hex
        rw [hfr] at stack
        have active := stack.active.row hn facts.body facts.bindings
        obtain ⟨hstore, horig, hstr⟩ := after_row y st.id store evs
        refine control_keeps (m := y.afterRow st.id store evs) (before := y.store)
          (st := {st with steps := st.steps + 1, frames := f :: callers})
          (hstr.trans hsts) rfl hd root clean hn facts.body ?_ ?_ ?_ facts.route hss
        · rw [hstore]
          exact active
        · rw [hstore]
          exact facts.bindings
        · rw [hstore, facts.bindings.acts]
          have eqc : (y.afterRow st.id store evs).counts f.origin = y.counts f.origin := by
            simp only [Machine.counts, horig]
          rw [eqc]
          intro mem
          exact Nat.lt_irrefl _ ((wf C P R.code R.env y hy).2.2.2.2.2.1 _ mem)

end Kernel.ReleaseOwners

namespace Kernel
open ReleaseOwners

/-- Clauses 4 and 5 of release exactly once. The successful row already
accounts for every exiting owner, including at an entry return or when
the input order does not let the control commit. -/
theorem scopeAndReturn {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty) :
    R.ScopeAndReturn := by
  intro hseq wf row _ frames _ _ graph m premises st f fn j runs store evs ctl result
  have hr := Realized.reached_of_premises premises
  obtain ⟨_, ⟨s, run⟩, hn⟩ := runs
  obtain ⟨x, hsts, _, _⟩ := reached_shape hseq hr.1 hr.2.2.1
  have eq := RunShape.strand_eq hsts run.2.2.1
  subst x
  have hg := Bool.and_eq_true_iff.mp graph
  have tails := (Bool.and_eq_true_iff.mp hg.1).2
  have stack := (valid_reached hseq wf row frames tails hr run.2.1 st hsts).2.2.2
  obtain ⟨b, node, a, facts⟩ := row_facts hseq row frames tails hr run hn stack result
  constructor
  · intro ends rel n he
    subst ctl
    exact exit_releases row frames hg.2 hr run hn facts.body facts.atNode facts.state facts.formed
      result facts.control
  · intro h he
    subst ctl
    have ht : ¬HasTail node := facts.route
    refine return_quiet row frames graph hr run hn facts.body facts.atNode facts.state facts.formed
      result facts.control ?_
    intro i _
    exact Classical.byContradiction fun hi => ht (facts.bindings.arg _ i hi).2.2

end Kernel
