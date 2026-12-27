import Whitefoot.OwnProofs.Handles
import Whitefoot.OwnProofs.CallCover
import Whitefoot.OwnProofs.StartStore
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.ExitExclusive
import Whitefoot.OwnProofs.NodeAcceptance
import Std.Data.String.ToNat

/-!
# Part L4, block H, part 2 (#1037) — scope exits and returns

The store in both clauses is the one after the row, even when the input
order prevents its control from committing. At that point `ownersLive`
allows a root awaiting a release of a part, and an argument temporary
awaiting a self transfer.
-/

namespace Kernel.ReleaseOwners

variable {kw : ReadWidths}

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
  | ret => exact flat _ _ leaf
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
    (rootSel store act (.binding x)) q (ov_places_reach mem)
  have he : p = Place.binding act x := ov_reach_one.mp hp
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
  obtain ⟨_, hend, hs, hp, hm, rest, he⟩ := run
  have stack := (frames m hr).2 hend s st hs
  rw [Strand.awaited_run hm, hp, he] at stack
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
    {ends : List String} {next : P} (hres : R.result m st f = .ok store evs (.scopeExit ends rs next))
    (hc : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a node.evs store
      f.act (.scopeExit ends rs next) = true)
    (r : Root) (he : r ∈ ends.map (Root.binding f.act)) (v : Owned) (hv : store.root? r = some (.owned v))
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
    (hg : programReleasesOwners R.tc R.pr R.prog = true) (copies : ReturnedCopiesOwnNothing R)
    (hr : R.Reached m) (run : RunningFrame R.code R.env m s st f) (hn : R.nodeOf f.point = some (fn, j))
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
      simp only [hd, Bool.or_eq_true] at hp
      rcases hp with hp | copy
      case inr =>
        have quiet := copies _ _ _ _ _ _ _ _ _ _ run hn hb hres x t v hd hv
        simp [copyOwnsNothing, copy, hw] at quiet
      have law : LawfulCells R.tc := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlaw⟩ := hr.1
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

omit [DecidableEq Ty] in
private theorem rooted_ordinary {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {frames : List (Frame P)} {t : Ty} {r : Root} (hn : namesFormed prog = true)
    (hc : ∀ x t, nodeOf.caller x = some t → machineName x = false)
    (ht : stackRootTy prog nodeOf frames store r = some t) : Ordinary r := by
  intro act x hx
  rw [hx] at ht
  simp only [stackRootTy] at ht
  cases hf : frames.find? (·.act == act) with
  | none =>
    simp only [hf, NodeMap.callerTy] at ht
    split at ht
    · exact hc x t ht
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
      simp only [hi, hx, Bool.not_true, Bool.false_or, argTyped, bindingTyped, bindingWord, he] at hty
      rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hty).1 with part | word
      · exact typed_ordinary hn hc part
      · obtain ⟨z, _, T, _, eq, _, _, root, _⟩ := wordTyped_iff.mp (Bool.and_eq_true_iff.mp word).2
        rw [eq]
        exact rooted_ordinary hn hc root
    | range base es =>
      have mem : q ∈ es := by simpa [he, Held.targets] using hq
      simp only [hi, hx, Bool.not_true, Bool.false_or, argTyped, bindingTyped, bindingWord, he, Bool.and_false,
        Bool.or_false] at hty
      have held := (Bool.and_eq_true_iff.mp hty).1
      cases hel : tc.elem t with
      | none => simp [hel] at held
      | some u =>
        simp only [hel] at held
        exact typed_ordinary hn hc (List.all_eq_true.mp held q mem)

/-- A row check rules out a residual dereference. Thus even a cover can be
written at a reserved root only if the static location names it directly. The
location may select in a store `w` that holds `store`'s entry binding for a
reference parameter it is rooted at. -/
private theorem place_root {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {frames : List (Frame P)} (hn : namesFormed prog = true)
    (hcaller : ∀ x t, nodeOf.caller x = some t → machineName x = false)
    (entries : Entries b store act)
    (ht : refsTyped tc store (stackRootTy prog nodeOf frames store) b act a = true)
    {l : Loc Ty} {p : Place} {w : Store} (nd : l.known.hasDeref = false)
    (reached : ∀ x, l.root = .refParam x → b.inRow x = true) (hc : l.stored tc val w act p = true)
    (hentry : ∀ x, l.root = .refParam x →
      w.root? (.binding act (entryName x)) = store.root? (.binding act (entryName x))) :
    Ordinary p.root ∨ ∃ x, l.root = .binding x ∧ p.root = .binding act x := by
  obtain ⟨r, hroot, hrp⟩ := storedStart nd hc
  rw [(ov_covers_iff.mp hrp).1]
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
    have hx := reached x h
    rw [h] at hroot
    have heq : heldTargets store (.binding act (entryName x)) =
        ovPlaces (rootSel w act (.refParam x)) := by
      simp only [heldTargets, rootSel, hentry x h]
      cases store.root? (.binding act (entryName x)) with
      | none => rfl
      | some v => cases v <;> rfl
    rw [← heq] at hroot
    exact .inl (entry_ordinary hn hcaller entries ht hx hroot)

/-- A binding of the entry's caller has no name of the machine's. -/
private theorem caller_names (hr : R.Reached m) :
    ∀ x t, R.nodeOf.caller x = some t → machineName x = false := by
  intro x t typed
  have entry := StartState.realized hr.1
  obtain ⟨v, mem⟩ := entry.typed x t typed
  exact entry.named x v mem

/-- A parameter at the root of a location an entry of the row covers is one
the row reaches. -/
private theorem under_reached {tc : TypeCells Ty} {pr : Query Ty → Bool} {b : Body Ty} {l : Loc Ty} {write : Bool}
    (hu : underRow tc pr b.row write l = true) (x : String) (h : l.root = .refParam x) : b.inRow x = true := by
  have param : ∀ {w : Bool} {p : RPlace Ty} {e : RowEntry}, entryCovers tc pr x w p e = true →
      (e.path.param == x) = true := by
    intro w p e hw
    unfold entryCovers at hw
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).1).1).1
  rcases underRow_param hu h with ⟨e, he, hw⟩ | ⟨_, _, _, e, he, hw⟩
  · exact List.any_eq_true.mpr ⟨e, he, param hw⟩
  · exact List.any_eq_true.mpr ⟨e, he, param hw⟩

private theorem selected_root {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {frames : List (Frame P)} (hn : namesFormed prog = true)
    (hcaller : ∀ x t, nodeOf.caller x = some t → machineName x = false) (entries : Entries b store act)
    (ht : refsTyped tc store (stackRootTy prog nodeOf frames store) b act a = true)
    {pr : Query Ty → Bool} {l : Loc Ty} {p : Place} {w : Store}
    (hu : underRow tc pr b.row true l = true) (hc : l.stored tc val w act p = true)
    (hentry : ∀ x, l.root = .refParam x →
      w.root? (.binding act (entryName x)) = store.root? (.binding act (entryName x))) :
    Ordinary p.root ∨ ∃ x, l.root = .binding x ∧ p.root = .binding act x := by
  refine place_root hn hcaller entries ht ?_ (under_reached hu) hc hentry
  unfold underRow at hu
  simpa using (Bool.and_eq_true_iff.mp hu).1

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

private theorem good_in {K : Machine P → Prop} (hr : R.ReachedWith K m) (hb : R.prog[fn]? = some b)
    (hj : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) : Joins.Good (Joins.Allowed Written) a := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := hr.1
  obtain ⟨_, pass⟩ := Joins.final_pass_for hr.1.1 hr.1.2.1 hb
    (by simp [Joins.Allowed]) (formation_names names (List.mem_of_getElem? hb))
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hj
  have hi := Realized.ins_of_stateAt hb ha
  rw [(pass.atNode lt).before] at hi
  exact Option.some.inj (Option.some.inj hi) ▸ (pass.goodAt lt).1

private theorem good_before {K : Machine P → Prop} (hr : R.ReachedWith K m) (hb : R.prog[fn]? = some b)
    (hj : b.nodes[j]? = some node)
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
      (fun l => concretizesB R.tc (R.val m f) store f.act l d && l.stored R.tc (R.val m f) store f.act d) = true) :
    Ordinary d.root := by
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
  rcases selected_root names (caller_names hr) entries ht hrow (Bool.and_eq_true_iff.mp hs).2 (fun _ _ => rfl) with h | ⟨x, hx, heq⟩
  · exact h
  · intro act y hy
    rw [heq] at hy
    obtain ⟨_, rfl⟩ := Root.binding.inj hy
    exact hg.resolve_root hp hl _ hx

omit [DecidableEq Ty] in
/-- Each entry of a callee's row is substituted at the argument its parameter
takes [EFF-5]. -/
private theorem substituted {cb : Body Ty} {args : List (Arg Ty)} {off i : Nat} {p : RPlace Ty} {e : RowEntry}
    (he : e ∈ cb.row) (ha : args[i]? = some (.ref p)) {y : String × Ty × BindMode}
    (hp : cb.params[i + off]? = some y) (name : y.1 = e.path.param) :
    (i, e.cat, e.path.subst p) ∈ substRow cb args off := by
  obtain ⟨x, t, md⟩ := y
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp ha).1, ?_⟩
  simp only [ha, hp]
  exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simpa using name.symm⟩, rfl⟩

/-- The places a host call names are in no reserved binding: its outcome's is
one the source names or an update's target, and each place the host writes is
at or below one a reference argument selects [HOST-2]. -/
private theorem host_dests (hr : R.Reached m) (hb : R.prog[fn]? = some b)
    (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (entries : Entries b store f.act) {o : AState Ty}
    (ht : refsTyped R.tc store (R.rootTy st.frames store) b f.act o = true)
    {name : String} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {n : P}
    (hc : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a node.evs
      store f.act (.host name args waits dest writes n) = true)
    (passed : callArgsMatch (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) store f.act a node.evs evs
      (.host name args waits dest writes n) = true) : ∀ q ∈ dest :: writes, Ordinary q.root := by
  obtain ⟨_, _, _, _, _, cover, _, _, names, _⟩ := hr.1
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · obtain ⟨_, last⟩ := controlMatches_host hc
    rcases last with ⟨g, eargs, ws, x, hl, _, rfl⟩ | ⟨p, g, eargs, ws, hl, _, hd⟩
    · obtain ⟨pre, he⟩ := last_split hl
      intro act y eq
      obtain ⟨_, rfl⟩ := Root.binding.inj eq
      exact event_names names (List.mem_of_getElem? hb) node (List.mem_of_getElem? hj)
        (.call g eargs ws [x] false) (by simp [he]) x (by simp [Ev.names])
    · obtain ⟨pre, he⟩ := last_split hl
      exact update_dest hr hb hj ha entries ht he hd
  obtain ⟨e, g, ws, cb, eargs, lead, vs, hl, called, body, _, _, all⟩ := HostCalls.host_passes hc passed
  obtain ⟨pre, he⟩ := last_split hl
  rw [all.written] at hq
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
  obtain ⟨r, inRow, cat, i, v, index, held, sel, _⟩ := HostCalls.write_target hy
  obtain ⟨x, target, eq⟩ := heldRowPlaces_target sel
  rw [eq]
  change Ordinary x.root
  obtain ⟨ts, targets, mem⟩ : ∃ ts, v.targets = some ts ∧ x ∈ ts := by
    cases h : v.targets with
    | none => simp [h] at target
    | some ts => exact ⟨ts, rfl, by simpa [h] using target⟩
  have past : (lead.map Held.owned).length ≤ i := by
    refine Nat.le_of_not_lt fun lt => ?_
    rw [List.getElem?_append_left lt, List.getElem?_map] at held
    obtain ⟨w, _, eq⟩ := Option.map_eq_some_iff.mp held
    rw [← eq] at targets
    cases targets
  rw [List.getElem?_append_right past, List.length_map] at held
  rw [List.length_map] at past
  obtain ⟨p, actual, l, hloc, holds⟩ := HostCalls.argsMatch_ref all.matched held targets
  obtain ⟨param, name⟩ : ∃ y, cb.params[i - lead.length + lead.length]? = some y ∧ y.1 = r.path.param := by
    obtain ⟨lt, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp index
    refine ⟨cb.params[i], ?_, by simpa using hit⟩
    rw [Nat.sub_add_cancel past]
    exact List.getElem?_eq_getElem lt
  have row : e.calledRow R.prog = some (substRow cb eargs lead.length, ws) := by
    rcases all.kind with ⟨⟨ws', d, rfl⟩, rfl⟩ | ⟨p', ws', w, t, rfl, rfl, _⟩ <;>
      (simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at called
       obtain ⟨_, rfl⟩ := called
       simp [Ev.calledRow, body])
  unfold rowsCover at cover
  have hu := check_at (R := R) _ (Bool.and_eq_true_iff.mp cover).2 hb hj ha (pre := pre) (e := e) (post := []) he
  have under := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hu).1).2
  simp only [row] at under
  have here := List.all_eq_true.mp under _ (substituted inRow actual name.1 name.2)
  have state : stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs =
      afterEvents (ctxAt R.tc (R.pr fn) b j) a pre := by
    unfold stateBeforeLast
    rw [he, drop_last]
    rfl
  rw [state] at hloc
  have one := List.all_eq_true.mp here (l.extend (r.path.steps.map RowStep.toStepR))
    (by rw [RowComparison.resolve_row_subst]; exact List.mem_map_of_mem hloc)
  have root : (l.extend (r.path.steps.map RowStep.toStepR)).root = l.root := by cases l <;> rfl
  -- The judgment refuses a location that crosses a measure at a written parameter.
  have through : l.throughMeasure = false := by
    have passes : PassesArgs R.prog e cb eargs lead.length := by
      rcases all.kind with ⟨⟨ws', d, rfl⟩, rfl⟩ | ⟨p', ws', w, t, rfl, rfl, _⟩
      · exact .inl ⟨_, _, _, _, rfl, rfl, body⟩
      · exact .inr ⟨_, _, _, rfl, rfl, body⟩
    exact passes.noMeasure_at (measuresUnwritten_of_accepted hr.1.1 hb hj (Realized.ins_of_stateAt hb ha) he)
      actual name.1 (List.any_eq_true.mpr ⟨r, inRow, by simp [cat, name.2]⟩) hloc
  simp only [argLocHolds, Bool.and_eq_true, Bool.not_eq_true'] at holds
  obtain ⟨⟨⟨nd, _⟩, plain⟩, _⟩ := holds
  rw [through, Bool.false_or] at plain
  rcases place_root names (caller_names hr) entries ht nd
      (fun z hz => under_reached (underRow_of_entry one) z (root.trans hz))
      (List.all_eq_true.mp plain x mem) (fun _ _ => rfl) with ok | ⟨z, hz, eq⟩
  · exact ok
  · intro act y hy
    rw [eq] at hy
    obtain ⟨_, rfl⟩ := Root.binding.inj hy
    have ref : Arg.ref p ∈ eargs := List.mem_of_getElem? actual
    have written : Joins.Allowed Written p.root := fun x' hx => by
      refine event_names names (List.mem_of_getElem? hb) node (List.mem_of_getElem? hj) e (by simp [he]) x' ?_
      have : x' ∈ (Arg.ref p).names := by simp [Arg.names, hx, SRoot.name?]
      rcases all.kind with ⟨⟨ws', d, rfl⟩, _⟩ | ⟨p', ws', w, t, rfl, _⟩ <;>
        simp only [Ev.names, List.mem_append, List.mem_flatMap] <;>
        first
          | exact .inl ⟨_, ref, this⟩
          | exact .inr ⟨_, ref, this⟩
          | exact .inl (.inl ⟨_, ref, this⟩)
          | exact .inl (.inr ⟨_, ref, this⟩)
    exact (good_before hr hb hj ha he).resolve_root written hloc _ hz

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

private theorem targets_cons {k : AccessKind} {ls : List (Loc Ty)} {mark : Bool} {pl : Option (RPlace Ty)}
    {key : Option KeyRead} : Targets ok (⟨k, ls, mark, pl, key⟩ :: xs) kind ↔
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
    Targets (Ty := Ty) ok (ls.map fun i => ⟨.write, [bindingLoc (name i)], false, none, none⟩) := by
  intro z hz _ l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  rw [List.mem_singleton.mp hl]
  intro x hx
  exact SRoot.binding.inj hx ▸ h i hi

private theorem targets_binding {x : String} :
    Joins.Allowed ok (bindingLoc (Ty := Ty) x).root ↔ ok x := by
  simp [Joins.Allowed, bindingLoc, Loc.root]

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

attribute [local simp] targets_nil targets_cons targets_append targets_flatMap targets_binding

omit [DecidableEq Ty] in
private theorem targets_resolve (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    Targets ok (resolveAccesses kw c a p) :=
  fun _ h kind => by rw [resolveAccesses_read h] at kind; cases kind

omit [DecidableEq Ty] in
private theorem targets_valueRead (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Targets ok (valueRead kw c a p) :=
  fun _ h kind => by rw [valueRead_read h] at kind; cases kind

attribute [local simp] targets_resolve targets_valueRead

omit [DecidableEq Ty] in
private theorem targets_leaf (c : Ctx Ty) (a : AState Ty) (l : Leaf Ty) :
    Targets ok (leafAccesses kw c a l) := by
  cases l with
  | lit => simp [leafAccesses]
  | use p mode => cases mode <;> simp [leafAccesses]

attribute [local simp] targets_leaf

omit [DecidableEq Ty] in
private theorem targets_args (c : Ctx Ty) (a : AState Ty) (args : List (Arg Ty)) :
    Targets ok (args.flatMap fun
      | .own l => leafAccesses kw c a l
      | .ref p => resolveAccesses kw c a p) := by
  rw [targets_flatMap]
  intro arg _
  cases arg <;> simp

private theorem typed_event {prog : OwnProgram Ty} (ht : callsTyped tc prog = true)
    (hb : prog[fn]? = some b) (hj : b.nodes[j]? = some node) {e : Ev Ty} (he : e ∈ node.evs) :
    evTyped tc prog fn b e = true :=
  (callsTyped_at ht hb (List.mem_of_getElem? hj) he).1

private theorem tail_length {prog : OwnProgram Ty} (hb : prog[fn]? = some b)
    {g : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {d : List String}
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
    Targets (Ty := Ty) (Destination b e) (bs.map fun (x, _) => ⟨.write, [bindingLoc x], false, none, none⟩) :=
  targets_bindings (name := Prod.fst) fun i hi => .source (hs _ (List.mem_map.mpr ⟨i, hi, rfl⟩))

omit [DecidableEq Ty] in
private theorem targets_covered {e : Ev Ty} (k : Nat) (cov : List Nat) (take : Bool) :
    Targets (Ty := Ty) (Destination b e)
      (if take then cov.map fun i => ⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ else []) := by
  split
  · exact targets_bindings (name := coverName k) fun i _ => .covered k i
  · exact targets_nil

private theorem targets_transfer {prog : OwnProgram Ty} (hn : namesFormed prog = true)
    (hb : c.body ∈ prog) (g n k : Nat) :
    Targets (Destination c.body (.transfer g n)) (evAccesses kw c a k (.transfer g n)) := by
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
    Targets (Destination c.body e) (evAccesses kw c a k e) := by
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
  | read | test | branch | ret | share | scopeExit | storeRef | start | join | joinOne | input | handle
  | atomicEnd =>
    simp [evAccesses]

end

private theorem access_event (c : Ctx Ty) {k : Nat} {es : List (Ev Ty)} {z : SAccess Ty}
    (hz : z ∈ nodeAccessesFrom kw c k a es) :
    ∃ pre e post i, es = pre ++ e :: post ∧ z ∈ evAccesses kw c (afterEvents c a pre) i e := by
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
      (nodeAccesses kw (ctxAt R.tc (R.pr fn) b j) a node.evs) = true)
    {acc : Access} (hac : acc ∈ RowEvent.accesses evs) (hw : acc.kind = .write) :
    Ordinary acc.place.root ∨
      ∃ x e, acc.place.root = .binding f.act x ∧ e ∈ node.evs ∧ Destination b e x := by
  obtain ⟨_, _, _, typed, _, rows, _, _, names, _⟩ := hr.1
  let c := ctxAt R.tc (R.pr fn) b j
  have hat : nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) := by
    simp only [nodeAt?, hb, Realized.ins_of_stateAt hb ha, Option.bind_some, id, hj] <;> rfl
  obtain ⟨z, hz, hk, l, hl, hu, now, _, hc⟩ :=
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
  have dest := event_targets (kw := kw) (c := c) names typed hb hj hg k e mem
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

/-! No name the machine reserves with `$` begins with `%`, and neither does a
name the source writes. So a binding whose name begins with `%`, as those of an
unbound result and of the outcome a branch reads do, is in no row's writes. -/

/-- A name that begins with `$` does not begin with `%`. -/
private theorem dollar_apart (x : String) : ("$" ++ x).startsWith "%" = false := by
  cases h : ("$" ++ x).startsWith "%" with
  | false => rfl
  | true =>
    rw [String.startsWith_string_iff, String.toList_append] at h
    obtain ⟨t, eq⟩ := h
    rw [show "$".toList = ['$'] by decide, show "%".toList = ['%'] by decide] at eq
    simp at eq

private theorem written_apart {x : String} (h : Written x) : x.startsWith "%" = false :=
  (Bool.or_eq_false_iff.mp h).2

private theorem percent_reserved {x : String} (h : x.startsWith "%" = true) : ¬Written x := fun written =>
  Bool.false_ne_true ((written_apart written).symm.trans h)

private theorem temp_apart (kind : String) (k : Nat) : (tempName kind k).startsWith "%" = false := by
  change ("$" ++ kind ++ toString k).startsWith "%" = false
  rw [String.append_assoc]
  exact dollar_apart _

private theorem entry_apart (x : String) : (entryName x).startsWith "%" = false := by
  change ("$in" ++ x).startsWith "%" = false
  rw [show "$in" = "$" ++ "in" by decide, String.append_assoc]
  exact dollar_apart _

omit [DecidableEq Ty] in
private theorem Destination.apart {e : Ev Ty} {x : String} (h : Destination b e x) : x.startsWith "%" = false := by
  cases h with
  | source written => exact written_apart written
  | old k => exact temp_apart "old" k
  | covered k i => exact temp_apart _ i
  | entry _ _ => exact entry_apart _
  | arg _ _ => exact temp_apart "arg" _

private theorem entry_inj {x y : String} (h : entryName x = entryName y) : x = y :=
  (String.append_right_inj "$in").mp h

/-- Each argument in a preparation has its own temporary. -/
theorem arg_inj {i j : Nat} (h : tempName "arg" i = tempName "arg" j) : i = j :=
  Nat.repr_inj.mp ((String.append_right_inj ("$" ++ "arg")).mp h)

/-- The binding of a discarded result is no argument temporary. -/
theorem discarded_ne_arg (i : Nat) : "%spawn-result" ≠ tempName "arg" i := by
  intro eq
  have h := congrArg (fun x : String => x.toList[0]?) eq
  change _ = ("$" ++ "arg" ++ toString i).toList[0]? at h
  simp only [String.toList_append, show "$".toList = ['$'] by decide,
    show "%spawn-result".toList[0]? = some '%' by decide] at h
  cases h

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
theorem ordinary_write_names {C P : Type} [Code C P] (d : RowRun C P Ty)
    {pre post : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} {l : Loc Ty}
    (events : d.node.evs = pre ++ e :: post)
    (access : sa ∈ evAccesses d.widths d.context (pre.foldl (fun a ev => (evStep d.context a ev).1) d.input)
      pre.length e) (write : sa.kind = .write) (loc : l ∈ sa.locs) :
    (∀ x, l.root ≠ .binding (entryName x)) ∧
    ∀ i, l.root = .binding (tempName "arg" i) → ∃ fn args writes dest, e = .call fn args writes dest true := by
  obtain ⟨_, _, _, typed, _, _, _, _, names, _⟩ := d.reached.1
  have mem : e ∈ d.node.evs := by simp [events]
  have good := good_before d.reached d.body d.atWhole d.state (d.whole_split events)
  have targets := event_targets (kw := d.widths) (c := d.context) names typed d.body d.atWhole good pre.length e (d.mem_whole mem)
  have allowed := targets sa access write l loc
  refine ⟨fun x hx => ?_, fun i hi => tail_event ((allowed _ hi).arg_only rfl).1⟩
  exact List.any_eq_false.mp d.ordinary e mem ((allowed _ hx).entry_only rfl).1

/-- Only the final suffix of a self-tail event writes arguments, in argument order. -/
theorem tail_write_index (c : Ctx Ty) (a : AState Ty) (k fn : Nat) (args : List (Arg Ty))
    (writes : List (RPlace Ty)) (dest : List String) {offset i : Nat} {sa : SAccess Ty} {l : Loc Ty}
    (atAccess : (evAccesses kw c a k (.call fn args writes dest true))[offset]? = some sa)
    (write : sa.kind = .write) (loc : l ∈ sa.locs) (binding : l.root = .binding (tempName "arg" i)) :
    let operands := args.flatMap fun | .own v => leafAccesses kw c a v | .ref p => resolveAccesses kw c a p
    offset = operands.length + i ∧ i < args.length := by
  let operands := args.flatMap fun | .own v => leafAccesses kw c a v | .ref p => resolveAccesses kw c a p
  change (operands ++ (List.range args.length).map (fun j =>
    (⟨.write, [bindingLoc (tempName "arg" j)], false, none, none⟩ : SAccess Ty)))[offset]? = some sa at atAccess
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

attribute [local simp] targets_nil targets_cons targets_append targets_flatMap

omit [DecidableEq Ty] in
private theorem consumes_resolve (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    Targets ok (resolveAccesses kw c a p) .consume :=
  fun _ h kind => by rw [resolveAccesses_read h] at kind; cases kind

omit [DecidableEq Ty] in
private theorem consumes_valueRead (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    Targets ok (valueRead kw c a p) .consume :=
  fun _ h kind => by rw [valueRead_read h] at kind; cases kind

attribute [local simp] consumes_resolve consumes_valueRead

omit [DecidableEq Ty] in
private theorem consumes_leaf (h : Joins.Good (Joins.Allowed Written) a) (l : Leaf Ty)
    (names : ∀ x ∈ l.names, Written x) : Targets Written (leafAccesses kw c a l) .consume := by
  cases l with
  | lit => simp [leafAccesses]
  | use p mode =>
    have hp : Joins.Allowed Written p.root := fun x hx => names x (by simp [Leaf.names, SRoot.name?, hx])
    cases mode <;> simp [leafAccesses]
    exact fun _ hl => h.resolve_root hp hl

omit [DecidableEq Ty] in
private theorem consumes_args (h : Joins.Good (Joins.Allowed Written) a) (args : List (Arg Ty))
    (names : ∀ x ∈ args.flatMap Arg.names, Written x) :
    Targets Written (args.flatMap fun | .own l => leafAccesses kw c a l | .ref p => resolveAccesses kw c a p) .consume := by
  rw [targets_flatMap]
  intro arg mem
  cases arg with
  | ref => simp
  | own l =>
    exact consumes_leaf h l fun x hx => names x (List.mem_flatMap.mpr ⟨_, mem, hx⟩)

omit [DecidableEq Ty] in
private theorem consumes_binders {α : Type} (xs : List α) (name : α → String) :
    Targets (Ty := Ty) ok (xs.map fun x => ⟨.write, [bindingLoc (name x)], false, none, none⟩) .consume := by
  intro sa mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  intro h
  cases h

attribute [local simp] consumes_binders

private theorem event_consumes (good : Joins.Good (Joins.Allowed Written) a) (k : Nat) (e : Ev Ty)
    (names : ∀ x ∈ e.names, Written x) (ordinary : e.isTransfer = false) :
    Targets Written (evAccesses kw c a k e) .consume := by
  have root (p : RPlace Ty) (mem : ∀ x ∈ p.root.name?.toList, x ∈ e.names) : Joins.Allowed Written p.root :=
    fun x hx => names x (mem x (by simp [hx, SRoot.name?]))
  have leaves (ls : List (Leaf Ty)) (mem : ∀ x ∈ ls.flatMap Leaf.names, x ∈ e.names) :
      Targets Written (ls.flatMap (leafAccesses kw c a)) .consume := by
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
    simpa only [evAccesses] using leaves (s.flatMap Src.leaves) (fun y hy => List.mem_append.mpr (.inl hy))
  | select l _ _ _ | destructure l _ _ =>
    have h := consumes_leaf (kw := kw) (c := c) good l fun x hx => names x (by simp [Ev.names, hx])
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
theorem ordinary_consume_names {C P : Type} [Code C P] (d : RowRun C P Ty)
    {pre post : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} {l : Loc Ty}
    (events : d.node.evs = pre ++ e :: post)
    (access : sa ∈ evAccesses d.widths d.context (pre.foldl (fun a ev => (evStep d.context a ev).1) d.input)
      pre.length e) (consume : sa.kind = .consume) (loc : l ∈ sa.locs) :
    ∀ x, l.root ≠ .binding (entryName x) := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have mem : e ∈ d.node.evs := by simp [events]
  have good := good_before d.reached d.body d.atWhole d.state (d.whole_split events)
  have allowed := event_consumes (kw := d.widths) (c := d.context) good pre.length e
    (event_names names (List.mem_of_getElem? d.body) d.whole (List.mem_of_getElem? d.atWhole) e (d.mem_whole mem))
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
    (hc : (⟨.consume, [bindingLoc x], false, none, none⟩ : SAccess Ty) ∈ ss) :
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
    (hm : accessesMatch tc val entry before act dest as (nodeAccesses kw (ctxAt tc pr b j) a node.evs) = true)
    (ht : TransferOnly b node) {i : Nat} (hi : i < b.params.length) :
    ∃ z ∈ as, z.kind = .consume ∧ z.place = Place.binding act (tempName "arg" i) := by
  obtain ⟨g, he⟩ := ht
  apply matched_consume hm
  rw [he, nodeAccesses, nodeAccessesFrom, evAccesses]
  exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, .head _⟩))

/-- What a step leaves of the acts `Z` names: each live one stays live, and
no name the machine reserves appears in one. -/
private structure Away (Z : ActId → Prop) (before after : Store) : Prop where
  acts : ∀ a, Z a → a ∈ before.acts → a ∈ after.acts
  kept : ∀ a x, Z a → ¬Written x → after.root? (.binding a x) ≠ none → before.root? (.binding a x) ≠ none

private theorem Away.refl (Z : ActId → Prop) (s : Store) : Away Z s s :=
  ⟨fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem Away.trans {Z : ActId → Prop} {s t u : Store} (h : Away Z s t) (h' : Away Z t u) : Away Z s u :=
  ⟨fun a hz ha => h'.acts a hz (h.acts a hz ha), fun a x hz hx hr => h.kept a x hz hx (h'.kept a x hz hx hr)⟩

private theorem Away.mono {Z Z' : ActId → Prop} {s t : Store} (h : Away Z s t) (hz : ∀ a, Z' a → Z a) :
    Away Z' s t :=
  ⟨fun a ha => h.acts a (hz a ha), fun a x ha => h.kept a x (hz a ha)⟩

private structure RowBindings (before after : Store) (act : ActId) (b : Body Ty) (node : Node Ty) : Prop where
  acts : after.acts = before.acts
  entry : ∀ a x, after.root? (.binding a (entryName x)) ≠ none →
    before.root? (.binding a (entryName x)) ≠ none ∨
      (a = act ∧ ∃ t, (x, t, BindMode.ref) ∈ b.params)
  arg : ∀ i, after.root? (.binding act (tempName "arg" i)) ≠ none → i < b.params.length ∧ HasTail node
  percent : ∀ x, x.startsWith "%" = true → after.root? (.binding act x) ≠ none →
    before.root? (.binding act x) ≠ none
  away : Away (· ≠ act) before after

private theorem row_bindings (frames : R.ReachableFrames) (hr : R.Reached m)
    (run : RunningFrame R.code R.env m s st f) (hn : R.nodeOf f.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (entries : Entries b m.store f.act)
    (args : ∀ i, m.store.root? (.binding f.act (tempName "arg" i)) ≠ none →
      i < b.params.length ∧ TransferOnly b node)
    (hres : R.result m st f = .ok store evs ctl) {before : Nat → Option Store}
    (hm : accessesMatch R.tc (R.val m f) m.store before f.act ctl.pendingDest (RowEvent.accesses evs)
      (nodeAccesses kw (ctxAt R.tc (R.pr fn) b j) a node.evs) = true) :
    RowBindings m.store store f.act b node := by
  have agree := running_agrees frames hr run hn hb ha
  simp only [frameAgrees, Bool.and_eq_true] at agree
  have ht := agree.1.2.1.2
  have effect := result_effect hres
  refine ⟨effect.acts, ?_, ?_, ?_, ?_, ?_⟩
  · intro act x hx
    rcases effect.kept _ hx with ⟨z, hz, hw, he⟩ | ⟨h, _⟩
    · rcases recorded_write hr hb hj ha entries ht hm hz hw with h | ⟨y, _, hy, _, dest⟩
      · exact absurd (h _ _ he) (entry_reserved x)
      · obtain ⟨heq, hname⟩ := Root.binding.inj (hy.symm.trans he)
        exact .inr ⟨heq.symm, (dest.entry_only hname).2⟩
    · exact .inl h
  · intro i hi
    rcases effect.kept _ hi with ⟨z, hz, hw, he⟩ | ⟨old, kept⟩
    · rcases recorded_write hr hb hj ha entries ht hm hz hw with h | ⟨y, e, hy, mem, dest⟩
      · exact absurd (h _ _ he) (arg_reserved i)
      · obtain ⟨_, hname⟩ := Root.binding.inj (hy.symm.trans he)
        obtain ⟨tail, lt⟩ := dest.arg_only hname
        exact ⟨lt, e, mem, tail⟩
    · obtain ⟨lt, ht'⟩ := args i old
      obtain ⟨z, hz, hc, he⟩ := transfer_consumes hm ht' lt
      exact absurd he (kept z hz hc)
  · intro x hx hr'
    rcases effect.kept _ hr' with ⟨z, hz, hw, he⟩ | ⟨old, _⟩
    · rcases recorded_write hr hb hj ha entries ht hm hz hw with h | ⟨y, _, hy, _, dest⟩
      · exact absurd (h _ _ he) (percent_reserved hx)
      · obtain ⟨_, rfl⟩ := Root.binding.inj (hy.symm.trans he)
        exact absurd (dest.apart.symm.trans hx) Bool.false_ne_true
    · exact old
  · intro act _ hl
    rw [effect.acts]
    exact hl
  · intro act x ne hx hr'
    rcases effect.kept _ hr' with ⟨z, hz, hw, he⟩ | ⟨old, _⟩
    · rcases recorded_write hr hb hj ha entries ht hm hz hw with h | ⟨y, _, hy, _, _⟩
      · exact absurd (h _ _ he) hx
      · exact (ne (Root.binding.inj (hy.symm.trans he)).1.symm).elim
    · exact old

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

/-! ## Reserved bindings across a stack

An entry binding is local to a live activation and names a reference
parameter of that frame's function. No activation has a binding whose name
begins with `%`. Only the top frame of a strand can have
captured arguments, and its next row must be a transfer. A strand names only
its own activations, so the steps of the others leave these facts as they
are. -/

private def SafeDest (dests : List Place) := ∀ d ∈ dests, Ordinary d.root

private structure Active (R : Realized C P Ty) (store : Store) (fs : List (Frame P)) : Prop where
  live : ∀ g ∈ fs, g.act ∈ store.acts
  distinct : (fs.map Frame.act).Nodup
  dest : ∀ g ∈ fs, SafeDest g.dests
  entries : ∀ g ∈ fs, ∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
    Entries b store g.act
  below : ∀ f rest, fs = f :: rest → ∀ g ∈ rest, ∀ i, store.root? (.binding g.act (tempName "arg" i)) = none
  percent : ∀ g ∈ fs, ∀ x, x.startsWith "%" = true → store.root? (.binding g.act x) = none

private def Ready (R : Realized C P Ty) (store : Store) (fs : List (Frame P)) :=
  ∀ f rest, fs = f :: rest → ∀ i, store.root? (.binding f.act (tempName "arg" i)) ≠ none →
    ∀ fn j b node, R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → b.nodes[j]? = some node →
      i < b.params.length ∧ TransferOnly b node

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

private theorem Stack.nil : Stack R store [] :=
  ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp⟩, fun _ _ he => by cases he⟩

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

private theorem Preserves.away (h : Preserves store after) (Z : ActId → Prop) : Away Z store after :=
  ⟨fun _ _ ha => by rw [h.acts]; exact ha, fun a x _ => h.kept a x⟩

private theorem Stack.keep (h : Stack R store fs) (hp : Away (· ∈ fs.map Frame.act) store after) :
    Stack R after fs := by
  have mem (g : Frame P) (hg : g ∈ fs) : g.act ∈ fs.map Frame.act := List.mem_map.mpr ⟨g, hg, rfl⟩
  refine ⟨⟨?_, h.active.distinct, h.active.dest, ?_, ?_, ?_⟩, ?_⟩
  · exact fun g hg => hp.acts g.act (mem g hg) (h.active.live g hg)
  · intro g hg fn j b hn hb x v hv
    have he := hp.kept g.act _ (mem g hg) (entry_reserved x) (by rw [hv]; simp)
    cases hroot : store.root? (.binding g.act (entryName x)) with
    | none => exact (he hroot).elim
    | some y => exact h.active.entries g hg fn j b hn hb x y hroot
  · intro f rest he g hg i
    have hm : g ∈ fs := by rw [he]; exact .tail _ hg
    exact Classical.byContradiction fun hx =>
      hp.kept g.act _ (mem g hm) (arg_reserved i) hx (h.active.below f rest he g hg i)
  · exact fun g hg x is => Classical.byContradiction fun hx =>
      hp.kept g.act _ (mem g hg) (percent_reserved is) hx (h.active.percent g hg x is)
  · intro f rest he i hi
    have hm : f ∈ fs := by rw [he]; exact .head _
    exact h.ready f rest he i (hp.kept f.act _ (mem f hm) (arg_reserved i) hi)

private theorem Active.row (h : Active R before (f :: fs))
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (row : RowBindings before store f.act b node) : Active R store (f :: fs) := by
  have apart (g : Frame P) (hg : g ∈ fs) : g.act ≠ f.act := fun eq =>
    (List.nodup_cons.mp (show (f.act :: fs.map Frame.act).Nodup from h.distinct)).1
      (List.mem_map.mpr ⟨g, hg, eq⟩)
  refine ⟨?_, h.distinct, h.dest, ?_, ?_, ?_⟩
  · rw [row.acts]
    exact h.live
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
      · exact (apart g hg eq).elim
  · intro _ _ he g hg i
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    exact Classical.byContradiction fun hx =>
      row.away.kept g.act _ (apart g hg) (arg_reserved i) hx (h.below _ _ rfl g hg i)
  · intro g hg x is
    refine Classical.byContradiction fun hx => ?_
    rcases List.mem_cons.mp hg with rfl | mem
    · exact row.percent x is hx (h.percent _ hg x is)
    · exact row.away.kept g.act _ (apart g mem) (percent_reserved is) hx (h.percent g hg x is)

/-- The running frame goes on at another point of its function. -/
private theorem Active.resume (h : Active R store (f :: fs))
    (hn : R.nodeOf f.point = some (fn, j)) {g : Frame P} (ha : g.act = f.act) (hd : g.dests = f.dests)
    {k : Nat} (hp : R.nodeOf g.point = some (fn, k)) : Active R store (g :: fs) := by
  refine ⟨?_, by rw [List.map_cons, ha]; exact h.distinct, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with eq | hy
    · rw [eq, ha]
      exact h.live f (.head _)
    · exact h.live y (.tail _ hy)
  · intro y hy
    rcases List.mem_cons.mp hy with eq | hy
    · rw [eq, hd]
      exact h.dest f (.head _)
    · exact h.dest y (.tail _ hy)
  · intro y hy fn' j' b' hy' hb'
    rcases List.mem_cons.mp hy with eq | hy
    · rw [eq, hp] at hy'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hy')
      rw [eq, ha]
      exact h.entries f (.head _) fn j b' hn hb'
    · exact h.entries y (.tail _ hy) fn' j' b' hy' hb'
  · intro _ _ he y hy i
    obtain ⟨_, rfl⟩ := List.cons.inj he
    exact h.below f _ rfl y hy i
  · intro y hy x is
    rcases List.mem_cons.mp hy with eq | hy
    · rw [eq, ha]
      exact h.percent f (.head _) x is
    · exact h.percent y (.tail _ hy) x is

private theorem Active.advance (h : Active R store (f :: fs))
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (row : RowBindings before store f.act b node) {g : Frame P} (ha : g.act = f.act)
    (hd : g.dests = f.dests) (next : Continues R fn b node g.point) : Stack R store (g :: fs) := by
  obtain ⟨k, hp, ht⟩ := next
  refine ⟨h.resume hn ha hd hp, ?_⟩
  intro _ _ he i hi fn' j' b' node' hn' hb' hj'
  obtain ⟨eq, _⟩ := List.cons.inj he
  rw [← eq] at hi hn'
  rw [ha] at hi
  obtain ⟨lt, tail⟩ := row.arg i hi
  obtain ⟨dst, hdst, transfer⟩ := ht tail
  rw [hp] at hn'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn')
  rw [hb] at hb'
  obtain rfl := Option.some.inj hb'
  rw [hdst] at hj'
  obtain rfl := Option.some.inj hj'
  exact ⟨lt, transfer⟩

/-- A row that captured no arguments leaves its frame ready where it is, as a
strand that waits at a join or an atomic statement's begin stays. -/
private theorem Active.wait (h : Active R store (f :: fs)) (hn : R.nodeOf f.point = some (fn, j))
    (row : RowBindings before store f.act b node) (quiet : ¬HasTail node) {g : Frame P}
    (ha : g.act = f.act) (hd : g.dests = f.dests) (hp : g.point = f.point) : Stack R store (g :: fs) := by
  refine ⟨h.resume hn ha hd (by rw [hp]; exact hn), ?_⟩
  intro _ _ he i hi
  obtain ⟨eq, _⟩ := List.cons.inj he
  rw [← eq, ha] at hi
  exact (quiet (row.arg i hi).2).elim

/-- A strand that waited at a node ending with another event than a transfer
goes on from it with no captured argument. -/
private theorem Stack.leave (h : Stack R store (f :: fs)) (hn : R.nodeOf f.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node) {e : Ev Ty}
    (hl : node.evs.getLast? = some e) (he : e.isTransfer = false) {g : Frame P} (ha : g.act = f.act)
    (hd : g.dests = f.dests) {k : Nat} (hp : R.nodeOf g.point = some (fn, k)) : Stack R store (g :: fs) := by
  refine ⟨h.active.resume hn ha hd hp, ?_⟩
  intro _ _ eq i hi
  obtain ⟨eq, _⟩ := List.cons.inj eq
  rw [← eq, ha] at hi
  obtain ⟨_, n, only⟩ := h.ready f fs rfl i hi fn j b node hn hb hj
  rw [only] at hl
  simp only [List.getLast?_singleton, Option.some.injEq] at hl
  rw [← hl] at he
  simp [Ev.isTransfer] at he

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

private theorem drop_away (store : Store) (act : ActId) :
    Away (· ≠ act) store (store.dropActivation act) := by
  refine ⟨fun a ne ha => List.mem_filter.mpr ⟨ha, bne_iff_ne.mpr ne⟩, ?_⟩
  intro a x _ _ hx
  rw [(drop_root hx).2] at hx
  exact hx

private theorem drops_away : ∀ (acts : List ActId) (store : Store),
    Away (· ∉ acts) store (acts.foldl Store.dropActivation store)
  | [], store => Away.refl _ store
  | act :: acts, store =>
    ((drop_away store act).mono fun _ hn eq => hn (by rw [eq]; exact .head _)).trans
      ((drops_away acts _).mono fun _ hn h => hn (.tail _ h))

private theorem Active.pop (h : Active R store (f :: fs)) : Stack R (store.dropActivation f.act) fs := by
  have hd := List.nodup_cons.mp (show (f.act :: fs.map Frame.act).Nodup from h.distinct)
  refine ⟨⟨?_, hd.2, fun g hg => h.dest g (.tail _ hg), ?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    exact List.mem_filter.mpr ⟨h.live g (.tail _ hg),
      bne_iff_ne.mpr (fun he => hd.1 (List.mem_map.mpr ⟨g, hg, he⟩))⟩
  · intro g hg fn j b hn hb x v hv
    have he := (drop_root (store := store) (act := f.act) (a := g.act) (x := entryName x)
      (by rw [hv]; simp)).2
    exact h.entries g (.tail _ hg) fn j b hn hb x v (he.symm.trans hv)
  · intro g₀ rest he g hg i
    have hm : g ∈ fs := by rw [he]; exact .tail _ hg
    refine Classical.byContradiction fun hx => ?_
    rw [(drop_root hx).2] at hx
    exact hx (h.below f fs rfl g hm i)
  · intro g hg x is
    refine Classical.byContradiction fun hx => ?_
    rw [(drop_root hx).2] at hx
    exact hx (h.percent g (.tail _ hg) x is)
  · intro g₀ rest he i hi
    have hm : g₀ ∈ fs := by rw [he]; exact .head _
    rw [(drop_root hi).2] at hi
    exact (hi (h.below f fs rfl g₀ hm i)).elim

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

private theorem bind_away (store : Store) (act : ActId) (args : List (String × Held)) :
    Away (· ≠ act) store (bindArgs store act args) := by
  obtain ⟨ha, hk⟩ := bind_effect store act args
  refine ⟨fun a _ hl => by rw [ha]; exact .tail _ hl, fun a x ne _ hx => ?_⟩
  exact (hk a x hx).resolve_right fun h => ne h.1

private structure Callee (R : Realized C P Ty) (entry : P) (args : List (String × Held)) : Prop where
  noArg : ∀ i, tempName "arg" i ∉ args.map Prod.fst
  entries : ∀ fn j b, R.nodeOf entry = some (fn, j) → R.prog[fn]? = some b →
    ∀ x, entryName x ∈ args.map Prod.fst → ∃ t, (x, t, BindMode.ref) ∈ b.params
  percent : ∀ x ∈ args.map Prod.fst, x.startsWith "%" = false

private theorem callee_names {g : Nat} {args : List (String × Held)}
    (names : namesFormed R.prog = true) (hn : R.nodeOf p = some (g, 0))
    (hb : args.map Prod.fst = ((R.prog[g]?).map Body.boundNames).getD []) :
    Callee R p args := by
  cases hg : R.prog[g]? with
  | none =>
    simp only [hg, Option.map_none, Option.getD_none] at hb
    refine ⟨?_, ?_, ?_⟩
    · simp [hb]
    · intro fn j b h
      rw [hn] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [hg]
    · simp [hb]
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
    refine ⟨?_, ?_, ?_⟩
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
    · intro x hx
      rcases bound _ hx with h | ⟨y, _, _, rfl⟩
      · exact written_apart h
      · exact entry_apart y

/-- A call's initial bindings never include argument temporaries. -/
theorem no_argument {g : Nat} {args : List (String × Held)}
    (names : namesFormed R.prog = true) (hn : R.nodeOf p = some (g, 0))
    (hb : args.map Prod.fst = ((R.prog[g]?).map Body.boundNames).getD []) :
    ∀ i, tempName "arg" i ∉ args.map Prod.fst :=
  (callee_names (R := R) names hn hb).noArg

/-- A new activation at the top of a stack, no frame of which has captured
arguments: a call's frame above its callers, or the one frame of a strand a
start begins. -/
private theorem Active.push (h : Active R store fs) {g : Frame P} {args : List (String × Held)}
    (fresh : g.act ∉ store.acts) (bound : ∀ x, store.root? (.binding g.act x) = none)
    (dest : SafeDest g.dests) (callee : Callee R g.point args)
    (empty : ∀ y ∈ fs, ∀ i, store.root? (.binding y.act (tempName "arg" i)) = none) :
    Stack R (bindArgs store g.act args) (g :: fs) := by
  obtain ⟨ha, hk⟩ := bind_effect store g.act args
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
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
  · intro y hy fn j b hn hb x v hv
    rcases hk y.act (entryName x) (by rw [hv]; simp) with old | ⟨eq, hm⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (old (bound _)).elim
      cases he : store.root? (.binding y.act (entryName x)) with
      | none => exact (old he).elim
      | some w => exact h.entries y hy fn j b hn hb x w he
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact callee.entries fn j b hn hb x hm
      · exact (fresh (eq ▸ h.live y hy)).elim
  · intro _ _ he y hy i
    obtain ⟨_, eq⟩ := List.cons.inj he
    rw [← eq] at hy
    refine Classical.byContradiction fun hx => ?_
    rcases hk y.act _ hx with old | ⟨same, _⟩
    · exact old (empty y hy i)
    · exact fresh (same ▸ h.live y hy)
  · intro y hy x is
    refine Classical.byContradiction fun hx => ?_
    rcases hk y.act x hx with old | ⟨eq, hm⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact old (bound _)
      · exact old (h.percent y hy x is)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Bool.false_ne_true ((callee.percent x hm).symm.trans is)
      · exact fresh (eq ▸ h.live y hy)
  · intro _ _ he i hi
    obtain ⟨eq, _⟩ := List.cons.inj he
    rw [← eq] at hi
    rcases hk g.act _ hi with old | ⟨_, hm⟩
    · exact (old (bound _)).elim
    · exact (callee.noArg i hm).elim

end

/-! ## What each admitted control may change -/

private def Route (R : Realized C P Ty) (fn : Nat) (b : Body Ty) (node : Node Ty) : Control P → Prop
  | .goto p | .scopeExit _ _ p => Continues R fn b node p
  | .call entry args dest resume =>
    ¬HasTail node ∧ Continues R fn b node resume ∧ Callee R entry args ∧ SafeDest dest
  | .ret _ => ¬HasTail node
  | .create .shared _ _ d p | .share _ d p => Continues R fn b node p ∧ Ordinary d.root
  | .start entry args dest p _ =>
    ¬HasTail node ∧ Continues R fn b node p ∧ Callee R entry args ∧ SafeDest dest.toList
  | .join _ | .joinOne .. | .atomicBegin .. => ¬HasTail node
  | .atomicEnd p => Continues R fn b node p
  | .input d p => Continues R fn b node p ∧ Ordinary d.root
  | .host _ _ _ d ws p => ¬HasTail node ∧ Continues R fn b node p ∧ SafeDest (d :: ws)
  | .endExecution .. => True
  | _ => False

omit [DecidableEq Ty] in
private theorem not_tail (tails : HasTail node → TailFacts b node) {e : Ev Ty}
    (he : node.evs.getLast? = some e) (hn : (Ev.isTailCall e || Ev.isScopeExit e) = false) : ¬HasTail node :=
  fun ht => Bool.false_ne_true (hn.symm.trans ((tails ht).last e he))

private theorem route (hg : tailCallsTransfer R.prog = true)
    (hr : R.Reached m)
    (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (hf : nodeFormed (ctxAt R.tc (R.pr fn) b j) a node.evs = true)
    (entries : Entries b store f.act)
    (ht : node.transfers = false → refsTyped R.tc store (R.rootTy st.frames store) b f.act
      (afterEvents (ctxAt R.tc (R.pr fn) b j) a node.evs) = true)
    (hc : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a node.evs
      store f.act ctl = true)
    (passed : callArgsMatch (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) store f.act a node.evs evs ctl = true) :
    Route R fn b node ctl := by
  obtain ⟨_, _, _, typed, _, _, _, _, names, _⟩ := hr.1
  have tails := tail_facts hg typed hb hj
  have hs := event_names names (List.mem_of_getElem? hb) node (List.mem_of_getElem? hj)
  have next (p : P) (h : (match R.nodeOf p with
      | some (g, k) => g == fn &&
        ((b.nodes[j]?).map fun nd => nd.succ.contains k || nd.back == some k).getD false
      | none => false) = true) : Continues R fn b node p := by
    simp only [hj, Option.map_some, Option.getD_some] at h
    exact next_continues tails h
  have goes {p : P} (h : GoesOnAt (ctxAt R.tc (R.pr fn) b j) fn R.nodeOf p) : Continues R fn b node p := by
    obtain ⟨k, hk, e⟩ := h.at_node (node := node) hj
    refine next_continues tails ?_
    rw [hk]
    show (fn == fn && _) = true
    rw [beq_self_eq_true, Bool.true_and]
    exact e
  have whole := hc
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
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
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
  case start entry args dest p walk =>
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i g actual d hl
      obtain ⟨pre, he⟩ := last_split hl
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨not_tail tails hl rfl, next p h.2, callee_names names h.1.1.1 h.1.1.2.1, ?_⟩
      intro q hq
      rw [h.1.2] at hq
      obtain ⟨x, hx, rfl⟩ : ∃ x, d = some x ∧ Place.binding f.act x = q := by
        cases d with
        | none => cases hq
        | some x => exact ⟨x, rfl, (List.mem_singleton.mp hq).symm⟩
      have hw := hs (.start g actual d) (by simp [he]) x (by simp [Ev.names, hx])
      intro act y eq
      exact (Root.binding.inj eq).2 ▸ hw
    · contradiction
  case join p =>
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i hl
      exact not_tail tails hl rfl
    · contradiction
  case joinOne d p =>
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i x hl
      exact not_tail tails hl rfl
    · contradiction
  case share o d p =>
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i x q hl
      obtain ⟨pre, he⟩ := last_split hl
      have hw := hs (.handle x q) (by simp [he]) x (by simp [Ev.names])
      have eq : d = Place.binding f.act x :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
      refine ⟨next p (Bool.and_eq_true_iff.mp h).2, ?_⟩
      subst d
      intro act y hy
      exact (Root.binding.inj hy).2 ▸ hw
    · contradiction
  case atomicBegin o hd p =>
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i x q gd hl
      exact not_tail tails hl rfl
    · contradiction
  case atomicEnd p =>
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · exact next p h
    · contradiction
  case input d p =>
    obtain ⟨x, t, hl, rfl, on⟩ := controlMatches_input whole
    obtain ⟨pre, he⟩ := last_split hl
    have hw := hs (.input x t) (by simp [he]) x (by simp [Ev.names])
    refine ⟨goes on, ?_⟩
    intro act y hy
    exact (Root.binding.inj hy).2 ▸ hw
  case host name args waits d ws p =>
    obtain ⟨on, last⟩ := controlMatches_host whole
    obtain ⟨e, hl, plain, still⟩ : ∃ e, node.evs.getLast? = some e ∧
        (Ev.isTailCall e || Ev.isScopeExit e) = false ∧ ∀ g n, e ≠ .transfer g n := by
      rcases last with ⟨_, _, _, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩ <;>
        exact ⟨_, hl, rfl, fun _ _ eq => by cases eq⟩
    obtain ⟨pre, he⟩ := last_split hl
    exact ⟨not_tail tails hl plain, goes on,
      host_dests hr hb hj ha entries (ht (no_transfer hf he still)) whole passed⟩
  case endExecution => exact True.intro
  all_goals contradiction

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

private theorem row_facts (row : RowEventsAgree)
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
  obtain ⟨c, a, node, hat, hacts, leaves⟩ := stepRealizes_ok hstep
  have hf := nodeFormed_of_programFormed hr.1.2.1 hat
  obtain ⟨b, hb, hi, hj, rfl⟩ := nodeAt?_some hat
  have ha := Realized.stateAt_of hb hi
  obtain ⟨rest, he⟩ := run.2.2.2.2.2
  have entries := hs.active.entries f (by rw [he]; exact .head _) fn j b hn hb
  obtain ⟨hmatch, hc⟩ := Bool.and_eq_true_iff.mp hacts
  have hm := (Bool.and_eq_true_iff.mp hmatch).2
  have bindings := row_bindings frames hr run hn hb hj ha entries
    (fun i h => hs.ready f rest he i h fn j b node hn hb hj) hres hm
  have active := hs.active
  rw [he] at active
  have post := (active.row hn hb bindings).entries f (.head _) fn j b hn hb
  exact ⟨b, node, a, hb, hj, ha, hf, hc, bindings,
    route (st := st) hg hr hb hj ha hf post
      (fun hnt => (agree_after row frames hr run hn hb hj ha hres hnt).2.2) hc
      (stepLeaves_parts leaves).callArgsMatch⟩

/-! ## Pending releases and lifecycle writes -/

-- Scope exits queue releases and those can end objects without a receiver.
private def SafePending (ps : List Pending) : Prop :=
  ∀ p ∈ ps, match p with
    | .release .. => True
    | .endOfLife _ r => r = none
    | .drop _ => False

/-- What a strand owes. Only its last return queues the drop of an
activation, one of its own, after the release of a result no binding
receives [WAIT-3]; no frame is left then. -/
private def Owes (y : Strand P) : Prop :=
  ∀ p ∈ y.pending, SafePending [p] ∨ (y.frames = [] ∧ ∃ a : ActId, p = .drop a ∧ a.1 = y.id)

/-- What holds of each strand between its steps. -/
private structure Sound (R : Realized C P Ty) (store : Store) (y : Strand P) : Prop where
  owes : Owes y
  to : SafeDest y.resultTo.toList
  stack : Stack R store y.frames

private def Valid (R : Realized C P Ty) (m : Machine P) : Prop :=
  m.ended = none → ∀ y ∈ m.strands, Sound R m.store y

section
omit [DecidableEq Ty] [Code C P]
variable {m' : Machine P} {ps : List Pending} {x y : Strand P} {after : Store}

private theorem SafePending.append {qs : List Pending} (h : SafePending ps) (h' : SafePending qs) :
    SafePending (ps ++ qs) := by
  intro p hr
  exact (List.mem_append.mp hr).elim (h p) (h' p)

private theorem SafePending.one (h : SafePending ps) {p : Pending} (hp : p ∈ ps) : SafePending [p] := by
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact h p hp

private theorem owes (h : SafePending y.pending) : Owes y := fun _ hp => .inl (h.one hp)

private theorem Sound.keep (h : Sound R store y) (hp : Away (· ∈ y.frames.map Frame.act) store after) :
    Sound R after y := ⟨h.owes, h.to, h.stack.keep hp⟩

/-- A step that changes only acts of one strand keeps what holds of every
other strand, whose frames run acts of its own. -/
private theorem Sound.other {i : StrandId} (h : Sound R store y) (own : ∀ g ∈ y.frames, g.act.1 = y.id)
    (ne : y.id ≠ i) (hp : Away (fun a => a.1 ≠ i) store after) : Sound R after y := by
  refine h.keep (hp.mono ?_)
  intro a ha
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
  rw [own g hg]
  exact ne

private theorem valid_set (others : ∀ z ∈ m.strands, z.id ≠ st.id → Sound R m.store z)
    (own : Sound R m.store st) : Valid R (m.setStrand st) := by
  intro _ z hz
  rcases Strands.mem_setL (xs := m.strands) (st := st) hz with ⟨eq, _⟩ | ⟨hz, ne⟩
  · rw [eq]
    exact own
  · exact others z hz ne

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

/-- A write below a binding of one strand changes no act of another. -/
private theorem lifecycle_away {hs : List ObjId} {d : Place} {v : Held} {i : StrandId}
    (hd : ∀ a x, d.root = .binding a x → a.1 = i) (h : lifecycleWrite m s hs d v = .ok m') :
    Away (fun a => a.1 ≠ i) m.store m'.store := by
  simp only [lifecycleWrite] at h
  split at h
  · rename_i store _ hp
    cases h
    rw [emit_store]
    obtain ⟨ha, hk⟩ := put_effect hp
    refine ⟨fun a _ hl => by show a ∈ store.acts; rw [ha]; exact hl, ?_⟩
    intro a x ne _ hx
    rcases hk _ hx with ⟨eq, _⟩ | ⟨old, _⟩
    · exact (ne (hd a x eq)).elim
    · exact old
  · cases h

private theorem share_preserves {hs : List ObjId} {o : ObjId} {d : Place} (hd : Ordinary d.root)
    (h : share m s hs o d = .ok m') : Preserves m.store m'.store := by
  simp only [share] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (have hw := lifecycle_preserves hd h
       rw [emit_store] at hw
       exact hw)

private theorem begin_store {o : ObjId} (h : beginStatement m s o = .ok m') : m'.store = m.store := by
  simp only [beginStatement] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact emit_store _ _ _)

private theorem begins_store {os : List ObjId} (h : beginStatements m s os = .ok m') : m'.store = m.store :=
  beginStatements_keeps (R := fun x => x.store = m.store) (fun _ kept one => (begin_store one).trans kept) rfl h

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

private theorem complete_keeps : ∀ (os : List ObjId) {m m' : Machine P} {ps : List Pending},
    completeStatement m s os = .ok (m', ps) → m'.store = m.store ∧ SafePending ps
  | [], _, _, _, h => by cases h; exact ⟨rfl, by simp [SafePending]⟩
  | o :: os, m, m', ps, h => by
    simp only [completeStatement] at h
    split at h
    · cases h
    · rename_i m1 p1 h1
      split at h
      · cases h
      · rename_i m2 p2 h2
        cases h
        obtain ⟨hs, hp⟩ := handle_end h1
        obtain ⟨hs', hq⟩ := complete_keeps os h2
        rw [emit_store] at hs
        exact ⟨hs'.trans hs, hp.append hq⟩

private theorem pending_keeps {p : Pending} {eff : List Effect}
    (old : ∀ z ∈ m.strands, Sound R m.store z) (own : Strands.FramesOwn m.strands)
    (mine : Sound R m.store st)
    (hp : SafePending [p] ∨ (st.frames = [] ∧ ∃ a : ActId, p = .drop a ∧ a.1 = st.id))
    (h : pendingStep m st p = .next m' eff) : Valid R m' := by
  have queue {ps : List Pending} (clean : SafePending ps) :
      Owes ({st with pending := ps ++ st.pending} : Strand P) := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact .inl (clean.one hq)
    · exact mine.owes q hq
  cases p with
  | release q w =>
    cases hr : release w m st.id q with
    | error _ => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨m2, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      obtain ⟨kept, clean⟩ := release_keeps hr
      refine valid_set ?_ ⟨queue clean, mine.to, mine.stack.keep (kept.away _)⟩
      intro z hz _
      rw [release_strands hr] at hz
      exact (old z hz).keep (kept.away _)
  | drop act =>
    obtain ⟨noFrame, a, eq, fst⟩ := hp.resolve_left fun h => (show False from h _ (.head _))
    injection eq with eq
    rw [← eq] at fst
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      have store_eq : ((m.emit st.id (activationEnd m act)).dropActivation act).store =
          m.store.dropActivation act := by
        rw [Machine.dropActivation_store, emit_store]
      refine valid_set ?_ ⟨mine.owes, mine.to, ?_⟩
      · intro z hz ne
        rw [Machine.dropActivation_strands, Machine.emit_strands] at hz
        rw [store_eq]
        exact (old z hz).other (fun g hg => (own z hz g hg).1) ne
          ((drop_away m.store act).mono fun b hb eq => hb (by rw [eq]; exact fst))
      · change Stack R _ st.frames
        rw [noFrame]
        exact Stack.nil
  | endOfLife o r =>
    have he : r = none := by
      rcases hp with h | ⟨_, _, h, _⟩
      · exact h _ (.head _)
      · cases h
    subst r
    cases hr : endOfLife m st.id o none with
    | error _ => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨m2, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      obtain ⟨kept, clean⟩ := life_keeps hr
      refine valid_set ?_ ⟨queue clean, mine.to, by rw [kept]; exact mine.stack⟩
      intro z hz _
      rw [endOfLife_strands hr] at hz
      rw [kept]
      exact old z hz

private theorem reached_dest (hd : st.redirect = []) (p : Place) : st.reached p = p := by
  unfold Strand.reached Strand.reach
  split <;> rw [show st.redirect = [] from hd] <;> rfl

end

section
omit [DecidableEq Ty] [Code C P]
variable {m' : Machine P} {eff e : List Effect} {accs : List Access}
  {env : Env} {callers : List (Frame P)} {before : Store}

private theorem valid_ended {v : Held} :
    Valid R (({m with ended := some v} : Machine P).emit s [.ended]) := by
  intro he
  unfold Machine.emit at he
  split at he <;> contradiction

private theorem writes_preserve {hs : List ObjId} (ds : List Place) (vs : List Held)
    (hd : SafeDest ds) (h : writePairs m s hs (ds.zip vs) = .ok m') :
    Preserves m.store m'.store := by
  induction vs generalizing m ds with
  | nil => cases ds <;> cases h <;> exact Preserves.refl _
  | cons v vs ih =>
    cases ds with
    | nil => cases h; exact Preserves.refl _
    | cons d ds =>
      change writePairs m s hs ((d, v) :: ds.zip vs) = .ok m' at h
      cases hw : lifecycleWrite m s hs d v with
      | error _ => simp [writePairs, hw] at h
      | ok z =>
        simp only [writePairs, hw] at h
        exact (lifecycle_preserves (hd d (.head _)) hw).trans
          (ih (m := z) (ds := ds) (fun p hp => hd p (.tail _ hp)) h)

/-- The bindings a join writes are those the joined strands' starts named. -/
private theorem results_preserve {r : StrandReach} (hr : ∀ d : Place, d.redirectBy r.redirect = d) :
    ∀ (ids : List StrandId) {m m' : Machine P}, (∀ z ∈ m.strands, SafeDest z.resultTo.toList) →
      joinResults m s r ids = .ok m' → Preserves m.store m'.store
  | [], _, _, _, h => by simp only [joinResults] at h; cases h; exact Preserves.refl _
  | i :: ids, m, m', to, h => by
    simp only [joinResults] at h
    split at h
    · rename_i z hz
      have hm : z ∈ m.strands := List.mem_of_find?_eq_some hz
      split at h
      · rename_i d v hd _
        split at h
        · rename_i m1 hw
          have safe : Ordinary (d.redirectBy r.redirect).root := by
            rw [hr]
            exact to z hm d (by rw [hd]; exact .head _)
          exact (lifecycle_preserves safe hw).trans
            (results_preserve hr ids (by rw [lifecycleWrite_strands hw]; exact to) h)
        · cases h
      · cases h
      · exact results_preserve hr ids to h
    · exact results_preserve hr ids to h

private theorem last_away (hf : f.act.1 = st.id) :
    Away (fun a => a.1 ≠ st.id) m.store (m.lastReturn st.id f.act).store := by
  rcases Machine.lastReturn_cases m st.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact Away.refl _ _
  · rw [Machine.dropActivation_store, emit_store]
    exact (drop_away m.store f.act).mono fun a ne eq => ne (by rw [eq]; exact hf)

private theorem return_keeps (own : Strands.FramesOwn m.strands)
    (others : ∀ z ∈ m.strands, z.id ≠ st.id → Sound R m.store z) (hf : f.act.1 = st.id)
    (hd : st.redirect = []) (to : SafeDest st.resultTo.toList) (hp : SafePending st.pending)
    (ha : Active R m.store (f :: callers)) {r : List Owned}
    (h : applyControl env m st f callers (.ret r) accs eff = .next m' e) : Valid R m' := by
  have hset : ∀ (m0 : Machine P) (y : Strand P), m0.strands = m.strands → y.id = st.id →
      Away (fun a => a.1 ≠ st.id) m.store m0.store → y.resultTo = st.resultTo → Owes y →
      Stack R m0.store y.frames → Valid R (m0.setStrand y) := by
    intro m0 y h0 hy away hr hpend stack
    refine valid_set ?_ ⟨hpend, by rw [hr]; exact to, stack⟩
    intro z hz ne
    rw [h0] at hz
    rw [hy] at ne
    exact (others z hz ne).other (fun g hg => (own z hz g hg).1) ne away
  have dest := ha.dest f (.head _)
  cases callers with
  | nil =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact valid_ended)
      | (rename_i hw
         have away := lifecycle_away (i := st.id) (fun a x eq => by
           rw [← (Root.binding.inj (show Root.binding f.act "%spawn-result" = .binding a x from eq)).1]
           exact hf) hw
         have same := lifecycleWrite_strands hw
         cases h
         refine hset _ _ same rfl away rfl ?_ Stack.nil
         intro p hm
         rcases List.mem_cons.mp hm with rfl | hm
         · refine .inl fun q hq => ?_
           rw [List.mem_singleton.mp hq]
           exact True.intro
         · exact .inr ⟨rfl, f.act, List.mem_singleton.mp hm, hf⟩)
      | (cases h
         exact hset _ _ (Machine.lastReturn_strands _ _ _) rfl (last_away hf) rfl (owes hp) Stack.nil)
  | cons g rest =>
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
      have kept := writes_preserve (f.dests.map st.reached) _ safe hw
      rw [Machine.dropActivation_store, emit_store] at kept
      cases h
      exact hset _ _ hs' rfl
        (((drop_away m.store f.act).mono fun a ne eq => ne (by rw [eq]; exact hf)).trans (kept.away _))
        rfl (owes hp) (ha.pop.keep (kept.away _))
    · cases h

private theorem control_keeps (inv : FrameStep.Inv m) (own : Strands.FramesOwn m.strands)
    (others : ∀ z ∈ m.strands, z.id ≠ st.id → Sound R m.store z)
    (hf : Strands.OwnFrame st.id f) (hfs : st.frames = f :: callers)
    (hd : st.redirect = []) (to : SafeDest st.resultTo.toList) (hp : SafePending st.pending)
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (ha : Active R m.store (f :: callers)) (row : RowBindings before m.store f.act b node)
    (route : Route R fn b node ctl)
    (h : applyControl env m st f callers ctl accs eff = .next m' e) : Valid R m' := by
  have hset : ∀ (m0 : Machine P) (y : Strand P), m0.strands = m.strands → y.id = st.id →
      Away (fun a => a.1 ≠ st.id) m.store m0.store → y.resultTo = st.resultTo → Owes y →
      Stack R m0.store y.frames → Valid R (m0.setStrand y) := by
    intro m0 y h0 hy away hr hpend stack
    refine valid_set ?_ ⟨hpend, by rw [hr]; exact to, stack⟩
    intro z hz ne
    rw [h0] at hz
    rw [hy] at ne
    exact (others z hz ne).other (fun g hg => (own z hz g hg).1) ne away
  -- The names of an activation no store holds yet are free.
  have free (a : ActId) (fresh : a ∉ m.store.acts) (x : String) : m.store.root? (.binding a x) = none := by
    cases hr : m.store.root? (.binding a x) with
    | none => rfl
    | some v => exact (fresh (inv.bound a x (by rw [hr]; rfl))).elim
  have empty (ht : ¬HasTail node) : ∀ y ∈ f :: callers, ∀ i,
      m.store.root? (.binding y.act (tempName "arg" i)) = none := by
    intro y hy i
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Classical.byContradiction fun hx => ht (row.arg i hx).2
    · exact ha.below _ _ rfl y hy i
  cases ctl
  case goto p =>
    simp only [applyControl] at h
    cases h
    exact hset _ _ rfl rfl (Away.refl _ _) rfl (owes hp) (ha.advance hn hb row rfl rfl route)
  case scopeExit es rs p =>
    have stack := ha.advance hn hb row (g := {f with point := p}) rfl rfl route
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
      | (cases h; exact hset _ _ rfl rfl (Away.refl _ _) rfl (owes (clean _)) stack)
      | (cases h
         refine hset _ _ ?_ rfl ?_ rfl (owes (clean _)) ?_
         · simp only [Machine.emit_strands]
         · simp only [emit_store]; exact Away.refl _ _
         · simp only [emit_store]; exact stack)
  case call entry args dest resume =>
    obtain ⟨ht, next, callee, safe⟩ := route
    obtain ⟨_, hr, _⟩ := next
    let g : Frame P := { point := entry, act := (f.origin, (m.counts f.origin).acts),
                         dests := dest, origin := f.origin }
    have fresh : g.act ∉ m.store.acts := fun mem => Nat.lt_irrefl _ (inv.acts _ mem).1
    have resumed := ha.resume hn (g := {f with point := resume}) rfl rfl hr
    have stack := resumed.push (g := g) fresh (free _ fresh) safe callee (by
      intro y hy i
      rcases List.mem_cons.mp hy with rfl | hy
      · exact empty ht f (.head _) i
      · exact empty ht y (.tail _ hy) i)
    simp only [applyControl] at h
    cases h
    refine hset _ _ (by simp only [Machine.setCounts, Machine.emit_strands]) rfl ?_ rfl (owes hp) ?_
    · simp only [Machine.setCounts, emit_store]
      exact (bind_away m.store g.act args).mono fun a ne eq => ne (by rw [eq]; exact hf.2)
    · simp only [Machine.setCounts, emit_store]
      exact stack
  case ret r => exact return_keeps own others hf.1 hd to hp ha h
  case create kind w v d p =>
    cases kind
    case shared =>
      obtain ⟨next, ordinary⟩ := route
      simp only [applyControl] at h
      split at h
      · rename_i m2 hc
        have he := create_strands hc
        rw [reached_dest hd] at hc
        have kept := create_preserves ordinary hc
        have stack := (ha.advance hn hb row (g := {f with point := p}) rfl rfl next).keep (kept.away _)
        cases h
        exact hset _ _ he rfl (kept.away _) rfl (owes hp) stack
      · cases h
    all_goals cases route
  case start entry args dest p walk =>
    obtain ⟨ht, next, callee, safe⟩ := route
    let child : StrandId := f.origin ++ [(m.counts f.origin).started]
    let g : Frame P := { point := entry, act := (child, 0), origin := child }
    have fresh : g.act ∉ m.store.acts := fun mem =>
      Nat.lt_irrefl _ ((inv.acts _ mem).2 f.origin _ (List.prefix_refl _))
    have away (fs : List (Frame P)) (live : ∀ y ∈ fs, y.act ∈ m.store.acts) :
        Away (· ∈ fs.map Frame.act) m.store (bindArgs m.store g.act args) := by
      refine (bind_away m.store g.act args).mono ?_
      intro a hm eq
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact fresh (by rw [← eq]; exact live y hy)
    have bare : Active R m.store [] := (Stack.nil (R := R)).active
    have began := bare.push (g := g) (args := args) fresh (free _ fresh) (by simp [g, SafeDest]) callee (by simp)
    have stack := ha.advance hn hb row (g := {f with point := p, children := f.children ++ [child]})
      rfl rfl next
    simp only [applyControl] at h
    cases h
    refine valid_set ?_ ⟨owes hp, to, ?_⟩
    · intro z hz ne
      rw [Machine.emit_strands, Strands.setCounts_strands] at hz
      rw [emit_store]
      rcases List.mem_append.mp hz with hz | hz
      · have old := others z hz ne
        exact old.keep (away _ old.stack.active.live)
      · rw [List.mem_singleton.mp hz]
        exact ⟨fun q hq => by simp at hq, safe, began⟩
    · rw [emit_store]
      exact stack.keep (away _ stack.active.live)
  case join p =>
    simp only [applyControl] at h
    cases h
    exact hset _ _ rfl rfl (Away.refl _ _) rfl (owes hp)
      (ha.wait hn row route (g := {f with children := []}) rfl rfl rfl)
  case joinOne d p =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact hset _ _ rfl rfl (Away.refl _ _) rfl (owes hp) (ha.wait hn row route rfl rfl rfl)
    · cases h
  case share o d p =>
    obtain ⟨next, ordinary⟩ := route
    simp only [applyControl] at h
    split at h
    · rename_i m2 hc
      have he := OwnStep.share_strands hc
      rw [reached_dest hd] at hc
      have kept := share_preserves ordinary hc
      have stack := (ha.advance hn hb row (g := {f with point := p}) rfl rfl next).keep (kept.away _)
      cases h
      exact hset _ _ he rfl (kept.away _) rfl (owes hp) stack
    · cases h
  case atomicBegin o hd p =>
    simp only [applyControl] at h
    split at h
    · cases h
    split at h
    · rename_i m2 hc
      have he := OwnStep.begins_strands hc
      have same := begins_store hc
      cases h
      refine hset _ _ he rfl (by rw [same]; exact Away.refl _ _) rfl (owes hp) ?_
      rw [same]
      change Stack R m.store st.frames
      rw [hfs]
      exact ha.wait hn row route rfl rfl rfl
    · cases h
  case atomicEnd p =>
    have stack := ha.advance hn hb row (g := {f with point := p}) rfl rfl route
    simp only [applyControl] at h
    split at h
    · rename_i m2 pend hc
      have he := OwnStep.complete_strands _ hc
      obtain ⟨same, clean⟩ := complete_keeps _ hc
      cases h
      exact hset _ _ he rfl (by rw [same]; exact Away.refl _ _) rfl (owes (clean.append hp))
        (by rw [same]; exact stack)
    · cases h
  case input d p =>
    obtain ⟨next, ordinary⟩ := route
    simp only [applyControl] at h
    split at h
    · rename_i m2 hw
      have he := lifecycleWrite_strands hw
      rw [reached_dest hd] at hw
      have kept := lifecycle_preserves ordinary hw
      have stack := (ha.advance hn hb row (g := {f with point := p}) rfl rfl next).keep (kept.away _)
      cases h
      exact hset _ _ (by rw [Strands.setCounts_strands]; exact he) rfl (kept.away _) rfl (owes hp) stack
    · cases h
  case host name args waits d ws p =>
    obtain ⟨_, next, safe⟩ := route
    have stack := ha.advance hn hb row (g := {f with point := p}) rfl rfl next
    cases waits with
    | true =>
      simp only [applyControl, ↓reduceIte] at h
      split at h
      · cases h
      · cases h
        refine hset _ _ ?_ rfl ?_ rfl (owes hp) ?_
        · rw [Machine.emit_strands, Strands.setCounts_strands]
        · rw [emit_store]; exact Away.refl _ _
        · rw [emit_store]; exact stack
    | false =>
      have same : ws.map st.reached = ws := by
        conv => rhs; rw [← List.map_id ws]
        exact List.map_congr_left fun q _ => reached_dest hd q
      simp only [applyControl, Bool.false_eq_true, ↓reduceIte, same] at h
      split at h
      · cases h
      · rename_i m2 hw
        split at h
        · rename_i m3 hv
          have he := (lifecycleWrite_strands hv).trans (writePairs_strands hw)
          rw [Machine.emit_strands, Strands.setCounts_strands] at he
          have first := writes_preserve ws _ (fun q hq => safe q (.tail _ hq)) hw
          rw [emit_store] at first
          rw [reached_dest hd] at hv
          have kept : Preserves m.store m3.store :=
            Preserves.trans first (lifecycle_preserves (safe d (.head _)) hv)
          cases h
          exact hset _ _ he rfl (kept.away _) rfl (owes hp) (stack.keep (kept.away _))
        · cases h
  case endExecution name args status dest =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      intro he
      change (Machine.emit _ _ _).ended = none at he
      unfold Machine.emit at he
      split at he <;> contradiction
  all_goals cases route

end

/-! ## The steps of a waiting strand -/

section
omit [DecidableEq Ty]
variable {m' : Machine P} {eff : List Effect} {callers : List (Frame P)}

private theorem goto_frames {next : P} (hfr : st.frames = f :: callers) :
    (st.goto next).frames = {f with point := next} :: callers ∧ (st.goto next).id = st.id ∧
      (st.goto next).resultTo = st.resultTo ∧ (st.goto next).pending = st.pending := by
  unfold Strand.goto
  rw [hfr]
  exact ⟨rfl, rfl, rfl, rfl⟩

omit [Code C P] in
private theorem goto_sound {next : P} (hfr : st.frames = f :: callers) (owe : SafePending st.pending)
    (to : SafeDest st.resultTo.toList) (stack : Stack R store ({f with point := next} :: callers)) :
    Sound R store (st.goto next) := by
  obtain ⟨g1, _, g3, g4⟩ := goto_frames (next := next) hfr
  exact ⟨owes (by rw [g4]; exact owe), by rw [g3]; exact to, by rw [g1]; exact stack⟩

/-- A join writes the bindings of the joined starts and drops the joined
strands' first acts, which are done and run no frame. -/
private theorem joining_keeps (old : ∀ z ∈ m.strands, Sound R m.store z) (own : Strands.FramesOwn m.strands)
    (distinct : (m.strands.map (·.id)).Nodup) (done : ∀ z ∈ m.strands, z.completed = true → z.frames = [])
    (hd : st.redirect = []) (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted R.env = false) (hp : st.pending = [])
    {ids : List StrandId} {next : P} (hmode : st.mode = .joining ids [] next)
    (hfr : st.frames = f :: callers) (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hj : b.nodes[j]? = some node) {x : Ev Ty} (hl : node.evs.getLast? = some x) (hxt : x.isTransfer = false)
    {k : Nat} (hk : R.nodeOf next = some (fn, k))
    (h : stepStrand R.code R.env m s = .next m' eff) : Valid R m' := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hred : ∀ d : Place, d.redirectBy ({st with steps := st.steps + 1} : Strand P).reach.redirect = d :=
    fun d => reached_dest (st := ({st with steps := st.steps + 1} : Strand P)) hd d
  simp only [stepStrand, hend, hs, hc, hx, hp, hmode, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  rename_i waits
  split at h
  · rename_i m₃ h₃
    simp only [reduceCells_nil] at h₃
    cases h₃
    split at h
    · rename_i m₄ h₄
      have same := Strands.joinResults_strands _ _ _ h₄
      rw [Machine.emit_strands] at same
      have kept := results_preserve hred ids (by
        intro z hz
        rw [Machine.emit_strands] at hz
        exact (old z hz).to) h₄
      rw [emit_store] at kept
      have ended (z : Strand P) (hz : z ∈ m.strands) (hi : z.id ∈ ids) : z.completed = true := by
        have found := strand?_of_nodup distinct hz
        have hw := List.find?_eq_none.mp waits z.id hi
        simpa [found] using hw
      have away (z : Strand P) (hz : z ∈ m.strands) : Away (· ∈ z.frames.map Frame.act) m.store
          ((ids.map fun i => ((i, 0) : ActId)).foldl Store.dropActivation m₄.store) := by
        refine (kept.away _).trans ((drops_away _ _).mono ?_)
        intro a hm hi
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
        obtain ⟨i, hmi, eq⟩ := List.mem_map.mp hi
        have hid : z.id ∈ ids := by
          rw [← (own z hz g hg).1, ← eq]
          exact hmi
        rw [done z hz (ended z hz hid)] at hg
        cases hg
      have stack := (old st mem).stack
      have left := (away st mem)
      rw [hfr] at stack left
      cases h
      refine valid_set ?_ (goto_sound hfr ?_ (old st mem).to ?_)
      · intro z hz _
        simp only [Machine.dropActivations, Machine.emit_strands, same] at hz
        simp only [Machine.dropActivations, emit_store]
        exact (old z hz).keep (away z hz)
      · simp [SafePending]
      · simp only [Machine.dropActivations, emit_store]
        exact (stack.keep left).leave hn hb hj hl hxt rfl rfl hk
    · cases h
  · cases h

omit [Code C P] in
/-- A strand that waits at an atomic statement's begin changes no store
until the statement's block runs. -/
private theorem atomic_keeps (old : ∀ z ∈ m.strands, Sound R m.store z) (mine : Sound R m.store st)
    (hp : st.pending = []) (hfr : st.frames = f :: callers) (hn : R.nodeOf f.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node) {x : Ev Ty}
    (hl : node.evs.getLast? = some x) (hxt : x.isTransfer = false) {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : P} {k : Nat} (hk : R.nodeOf next = some (fn, k))
    (h : atomicStep m st o hd seen next = .next m' eff) : Valid R m' := by
  have rest (ks : List EvKind) (z : Strand P) (hz : z ∈ (m.emit st.id ks).strands) :
      Sound R (m.emit st.id ks).store z := by
    rw [Machine.emit_strands] at hz
    rw [emit_store]
    exact old z hz
  simp only [atomicStep] at h
  split at h
  · split at h
    · cases h
      exact valid_set (fun z hz _ => rest _ z hz)
        ⟨mine.owes, mine.to, by rw [emit_store]; exact mine.stack⟩
    · cases h
  · split at h
    · cases h
    split at h
    · cases h
    · cases h
      refine valid_set (fun z hz _ => rest _ z hz) (goto_sound hfr ?_ mine.to ?_)
      · simp [SafePending, hp]
      · rw [emit_store]
        have stack := mine.stack
        rw [hfr] at stack
        exact stack.leave hn hb hj hl hxt rfl rfl hk
    · split at h
      · cases h
        exact valid_set (fun z hz _ => old z hz) ⟨mine.owes, mine.to, mine.stack⟩
      · cases h

end

/-! ## Every prefix of the execution -/

private theorem valid_start (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) :
    Valid R (Machine.start R.code) := by
  have names : namesFormed R.prog = true := real.2.2.2.2.2.2.2.2.1
  have point : R.nodeOf (Code.entry R.code) = some (0, 0) := real.2.2.2.2.2.2.2.2.2.1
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
  rw [List.mem_singleton.mp (show st ∈ [_] from he)]
  refine ⟨fun p hp => (List.not_mem_nil hp).elim, by simp [SafeDest], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact EntryStart.act_mem _
  · simp
  · simp [SafeDest]
  · intro g hg fn j b hn hb
    obtain rfl := List.mem_singleton.mp hg
    intro x h hx
    exact callee.entries fn j b hn hb x (argument _ _ (entry_reserved x) (by rw [hx]; simp)).2
  · intro _ _ eq g hg
    obtain ⟨_, rfl⟩ := List.cons.inj eq
    cases hg
  · intro g hg x percent
    obtain rfl := List.mem_singleton.mp hg
    refine Classical.byContradiction fun held => ?_
    have reserved : ¬ Written x := fun written => by
      rw [written_apart written] at percent
      cases percent
    rw [callee.percent x (argument _ x reserved held).2] at percent
    cases percent
  · intro _ _ _ i h
    exact absurd (argument _ _ (arg_reserved i) h).2 (callee.noArg i)

/-- The places a strand that waits for the host is to be written at are in no
reserved binding. -/
private def WaitsSafe (m : Machine P) : Prop :=
  ∀ y ∈ m.strands, ∀ k d ws n v, y.mode = .host k d ws n v → SafeDest (d :: ws)

/-- What the host writes and answers changes no reserved binding. -/
private theorem produced_sound {m' : Machine P} {k : Nat} {v : Held} {hs : List ObjId} {vs : List Held}
    {ds : List Place} (hd : st.redirect = []) (safe : SafeDest ds)
    (h : produce m s hs k v ((ds.map st.reached).zip vs) = .ok m') : Preserves m.store m'.store := by
  have same : ds.map st.reached = ds := by
    conv => rhs; rw [← List.map_id ds]
    exact List.map_congr_left fun q _ => reached_dest hd q
  rw [same] at h
  obtain ⟨u, written, rfl⟩ := HostCalls.produce_step h
  have kept := writes_preserve ds vs safe written
  rw [emit_store] at kept
  exact kept

private theorem valid_waits (row : RowEventsAgree) (frames : R.ReachableFrames)
    (hg : tailCallsTransfer R.prog = true) (hr : R.Reached m) : Valid R m ∧ WaitsSafe m := by
  refine hr.invariant (fun m => Valid R m ∧ WaitsSafe m) ⟨valid_start hr.1, ?_⟩ ?_
  · intro y hy k d ws n v mode
    rw [List.mem_singleton.mp (show y ∈ [_] from hy)] at mode
    have at_ : (Mode.run : Mode P) = .host k d ws n v := mode
    cases at_
  intro y y' src reached _ ⟨ih, waits⟩ step
  have hy := reached.2.2.1
  obtain ⟨shape, own⟩ := reached_inv1 hr.1 hy
  have inv := FrameStep.inv_reaches hy (FrameStep.inv_start R.code)
  cases src
  case host s =>
    obtain ⟨st, k, d, ws, n, z, hend, hs, _, mode, made, rfl⟩ := Strands.stepAt_host step
    have mem : st ∈ y.strands := List.mem_of_find?_eq_some hs
    have safe := waits st mem _ _ _ _ _ mode
    have kept := produced_sound (shape.2.2 st mem).redirect (fun q hq => safe q (.tail _ hq)) made
    have same := Strands.produce_strands made
    have old := ih hend
    constructor
    · have mine := (old st mem).keep (kept.away _)
      have now : Valid R (z.setStrand
          { st with mode := .host k d ws n (some (R.env.inputs.hostOutcome st.origin k)) }) := by
        refine valid_set ?_ ⟨mine.owes, mine.to, mine.stack⟩
        intro w hw _
        rw [same] at hw
        exact (old w hw).keep (kept.away _)
      exact now
    · intro w hw k' d' ws' n' v' mode'
      change w ∈ (z.setStrand _).strands at hw
      rcases Strands.mem_setL (xs := z.strands) hw with ⟨eq, _⟩ | ⟨hw, _⟩
      · rw [eq] at mode'
        have at_ : (Mode.host k d ws n _ : Mode P) = .host k' d' ws' n' v' := mode'
        cases at_
        exact safe
      · rw [same] at hw
        exact waits w hw _ _ _ _ _ mode'
  case terminate =>
    obtain ⟨_, hend, _, hstr, _⟩ := stepAt_terminate step
    refine ⟨fun he => ?_, ?_⟩
    · rw [hend] at he
      contradiction
    · intro w hw
      rw [hstr] at hw
      exact waits w hw
  rename_i s
  change stepBy R.code R.env y s = some y' at step
  refine ⟨?_, ?_⟩
  rotate_left
  · intro w hw k d ws n v mode
    have here : w.atHost := by simp [Strand.atHost, mode]
    rcases HostCalls.step_waits hr.1 hy step (fun x hx hh => HostCalls.idle hr.1 hy hx hh) hw here with
      ⟨hw, _⟩ | ⟨st, f, callers, store, evs, name, args, dest, writes, next, made, eq⟩
    · exact waits w hw _ _ _ _ _ mode
    · rw [eq] at mode
      have at_ : (Mode.host _ dest writes next none : Mode P) = .host k d ws n v := mode
      cases at_
      obtain ⟨fn, j, hn, _⟩ := realizes_at hr.1 made.running
      obtain ⟨_, _, _, facts⟩ := row_facts row frames hg reached made.running hn
        (ih made.running.2.1 st (List.mem_of_find?_eq_some made.running.2.2.1)).stack made.row
      obtain ⟨_, _, safe⟩ := facts.route
      exact safe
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
  have mem : st ∈ y.strands := List.mem_of_find?_eq_some hs
  have old := ih hend
  have mine := old st mem
  have form := shape.2.2 st mem
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    have first := mine.owes p (by rw [hp]; exact .head _)
    have later : Owes ({st with steps := st.steps + 1, pending := rest} : Strand P) :=
      fun q hq => mine.owes q (by rw [hp]; exact .tail _ hq)
    exact pending_keeps (st := {st with steps := st.steps + 1, pending := rest})
      old own ⟨later, mine.to, mine.stack⟩ first hss
  | nil =>
    rcases form.mode with mode | ⟨g, rest, ids, next, hfr, mode, wait⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, mode, _, wait⟩ | ⟨g, rest, k, d, ws, v, hfr, mode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp mode] at hss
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
          obtain ⟨b, node, a, facts⟩ := row_facts row frames hg reached run hn mine.stack hex
          have stack := mine.stack
          rw [hfr] at stack
          have active := stack.active.row hn facts.body facts.bindings
          obtain ⟨hstore, _, hstr⟩ := after_row y st.id store evs
          have hf := own st mem f (by rw [hfr]; exact .head _)
          have now : FrameStep.Inv (y.afterRow st.id store evs) :=
            ((FrameStep.Rel.refl (s := st.id) inv).row (y := st.id) hex).now
          refine control_keeps (m := y.afterRow st.id store evs) (before := y.store)
            (st := {st with steps := st.steps + 1, frames := f :: callers})
            now (by rw [hstr]; exact own) ?_ hf rfl form.redirect mine.to ?_ hn facts.body ?_ ?_
            facts.route hss
          · intro w hw ne
            rw [hstr] at hw
            rw [hstore]
            exact (old w hw).other (fun g hg => (own w hw g hg).1) ne
              (facts.bindings.away.mono fun a ha eq => ha (by rw [eq]; exact hf.1))
          · change SafePending st.pending
            rw [hp]
            simp [SafePending]
          · rw [hstore]
            exact active
          · rw [hstore]
            exact facts.bindings
    · obtain ⟨fn, j, b, node, hn, hb, hj, ⟨k, hk, _⟩, last, _⟩ := wait
      have plain : ∃ x, node.evs.getLast? = some x ∧ x.isTransfer = false := by
        rcases last with ⟨hl, _⟩ | ⟨_, _, _, hl, _⟩ <;> exact ⟨_, hl, rfl⟩
      obtain ⟨x, hl, hxt⟩ := plain
      exact joining_keeps old own shape.1 (fun z hz => (shape.2.2 z hz).done) form.redirect hend hs hcomp
        hexh hp mode hfr hn hb hj hl hxt hk hss
    · obtain ⟨fn, j, b, node, hn, hb, hj, ⟨k, hk, _⟩, _, _, _, hl⟩ := wait
      simp only [stepStrand, hend, hs, hcomp, hexh, hp, mode, Bool.false_eq_true, ↓reduceIte] at hss
      refine atomic_keeps (callers := rest) old ?_ ?_ ?_ hn hb hj hl rfl hk hss
      · exact ⟨owes (by simp [SafePending]), mine.to, mine.stack⟩
      · simp
      · exact hfr
    · obtain ⟨w, m₁, rfl, written, rfl⟩ := HostCalls.resume_step hend hs hcomp hexh hp mode hss
      have same := lifecycleWrite_strands written
      rw [Machine.emit_strands] at same
      rw [reached_dest form.redirect] at written
      have kept := lifecycle_preserves (waits st mem _ _ _ _ _ mode d (.head _)) written
      rw [emit_store] at kept
      have stack := mine.stack
      rw [hfr] at stack
      refine valid_set ?_ (goto_sound hfr ?_ mine.to (stack.keep (kept.away _)))
      · intro z hz _
        rw [same] at hz
        exact (old z hz).keep (kept.away _)
      · change SafePending st.pending
        rw [hp]
        simp [SafePending]

private theorem valid_reached (row : RowEventsAgree) (frames : R.ReachableFrames)
    (hg : tailCallsTransfer R.prog = true) (hr : R.Reached m) : Valid R m :=
  (valid_waits row frames hg hr).1

end Kernel.ReleaseOwners

namespace Kernel
open ReleaseOwners

/-- Clauses 4 and 5 of release exactly once, of a row at a machine the run
reaches. The successful row already accounts for every exiting owner,
including at an entry return or when the input order does not let the control
commit. -/
theorem rowReleases {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    (row : RowEventsAgree) (frames : R.ReachableFrames)
    (graph : programReleasesOwners R.tc R.pr R.prog = true) (copies : ReturnedCopiesOwnNothing R)
    {m : Machine P} (hr : R.Reached m)
    {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat} (run : RunningFrame R.code R.env m s st f)
    (hn : R.nodeOf f.point = some (fn, j)) {store : Store} {evs : List RowEvent} {ctl : Control P}
    (result : R.result m st f = .ok store evs ctl) :
    (∀ (ends : List String) (rel : List (Place × (Owned → List ObjId))) (n : P),
      ctl = .scopeExit ends rel n → ∀ r ∈ ends.map (Root.binding f.act), ∀ v, store.root? r = some (.owned v) →
        v.releaseWork = true → (⟨r, []⟩ : Place) ∈ rel.map (·.1)) ∧
    (∀ h, ctl = .ret h → ∀ x v, store.root? (.binding f.act x) = some (.owned v) →
      v.releaseWork = false) := by
  have hg := Bool.and_eq_true_iff.mp graph
  have tails := (Bool.and_eq_true_iff.mp hg.1).2
  have stack := (valid_reached row frames tails hr run.2.1 st (List.mem_of_find?_eq_some run.2.2.1)).stack
  obtain ⟨b, node, a, facts⟩ := row_facts row frames tails hr run hn stack result
  constructor
  · intro ends rel n he
    subst ctl
    exact exit_releases row frames hg.2 hr run hn facts.body facts.atNode facts.state facts.formed
      result facts.control
  · intro h he
    subst ctl
    have ht : ¬HasTail node := facts.route
    refine return_quiet row frames graph copies hr run hn facts.body facts.atNode facts.state facts.formed
      result facts.control ?_
    intro i _
    exact Classical.byContradiction fun hi => ht (facts.bindings.arg i hi).2

/-- The running activation has no binding whose name begins with `%`, neither
before a row nor in the store the row leaves. -/
theorem noPercent {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    (row : RowEventsAgree) (frames : R.ReachableFrames)
    (graph : programReleasesOwners R.tc R.pr R.prog = true)
    {m : Machine P} (hr : R.Reached m)
    {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat} (run : RunningFrame R.code R.env m s st f)
    (hn : R.nodeOf f.point = some (fn, j)) {store : Store} {evs : List RowEvent} {ctl : Control P}
    (result : R.result m st f = .ok store evs ctl) {x : String} (is : x.startsWith "%" = true) :
    m.store.root? (.binding f.act x) = none ∧ store.root? (.binding f.act x) = none := by
  have tails := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp graph).1).2
  have stack := (valid_reached row frames tails hr run.2.1 st (List.mem_of_find?_eq_some run.2.2.1)).stack
  obtain ⟨b, node, a, facts⟩ := row_facts row frames tails hr run hn stack result
  obtain ⟨rest, eq⟩ := run.2.2.2.2.2
  have active := stack.active
  rw [eq] at active
  exact ⟨active.percent f List.mem_cons_self x is,
    (active.row hn facts.body facts.bindings).percent f List.mem_cons_self x is⟩

/-- The scope and return part of release exactly once. -/
theorem scopeAndReturn {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty) :
    R.ScopeAndReturn :=
  fun _ row _ frames _ _ graph copies _ premises _ _ _ _ ⟨_, ⟨_, run⟩, hn⟩ _ _ _ result =>
    rowReleases row frames graph copies (Realized.reached_of_premises premises) run hn result

end Kernel
