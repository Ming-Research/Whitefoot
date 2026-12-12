import Whitefoot.OwnProofs.Handles
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.Joins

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

private def Complete (rs : List (Loc Ty × Ty)) : Prop :=
  ∀ l t, (l, t) ∈ rs → ∃ x, Under x l ∧ ∃ u, (bindingLoc x, u) ∈ rs

private theorem empty : Complete ([] : List (Loc Ty × Ty)) := by
  simp [Complete]

private theorem whole (x : String) (t : Ty) : Complete [(bindingLoc x, t)] := by
  intro l u h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
  exact ⟨x, ⟨[], rfl, by simp⟩, _, List.mem_singleton_self _⟩

private theorem append {rs ss : List (Loc Ty × Ty)} (h : Complete rs) (g : Complete ss) :
    Complete (rs ++ ss) := by
  intro l t ht
  rcases List.mem_append.mp ht with h₁ | h₂
  · obtain ⟨x, hx, u, hu⟩ := h _ _ h₁
    exact ⟨x, hx, u, List.mem_append.mpr (.inl hu)⟩
  · obtain ⟨x, hx, u, hu⟩ := g _ _ h₂
    exact ⟨x, hx, u, List.mem_append.mpr (.inr hu)⟩

private theorem flat {α : Type} (xs : List α) (f : α → List (Loc Ty × Ty))
    (h : ∀ x, Complete (f x)) : Complete (xs.flatMap f) := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => exact append (h x) ih

private theorem bindings {α : Type} (xs : List α) (f : α → Option (Loc Ty × Ty))
    (h : ∀ i l t, f i = some (l, t) → ∃ x, l = bindingLoc x) : Complete (xs.filterMap f) := by
  intro l t hm
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hm
  obtain ⟨x, rfl⟩ := h i l t hi
  exact ⟨x, ⟨[], rfl, by simp⟩, t, hm⟩

variable [DecidableEq Ty]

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
      simp only [siblingReleases.go, hw, List.mem_append, List.not_mem_nil, false_or] at h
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

private theorem siblings (c : Ctx Ty) (p : RPlace Ty) : Complete (siblingReleases c p) := by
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
    · exact empty
    split
    · rename_i t _ _
      intro l u h
      refine ⟨x, ?_, t, List.mem_append.mpr (.inr (List.mem_singleton_self _))⟩
      rcases List.mem_append.mp h with h | h
      · exact sibling_paths c x t [] p.steps (by simp) hd _ h
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact ⟨[], rfl, by simp⟩
    · exact empty
  · exact empty

private theorem leaf (c : Ctx Ty) (l : Leaf Ty) : Complete (leafSiblings c l) := by
  cases l with
  | lit => exact empty
  | use p sp => cases sp <;> first | exact empty | exact siblings c p

private theorem event_releases (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty) :
    Complete (evTempReleases c a k e) := by
  cases e <;> simp only [evTempReleases] <;> try exact empty
  all_goals try exact flat _ _ (leaf c)
  all_goals try exact flat _ _ (fun arg => by cases arg <;> first | exact empty | exact leaf c _)
  all_goals
    first
    | split
      · exact append (flat _ _ (leaf c)) (whole _ _)
      · exact flat _ _ (leaf c)
    | apply append (leaf c _)
      split
      · apply bindings
        intro i l t h
        obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
        exact ⟨_, (Prod.mk.inj he).1.symm⟩
      · exact empty

private theorem node_complete (c : Ctx Ty) (k : Nat) (a : AState Ty) (es : List (Ev Ty)) :
    Complete (nodeReleasesFrom c k a es).1 := by
  induction es generalizing k a with
  | nil => exact empty
  | cons e es ih =>
    cases es with
    | cons e' es =>
      have h := append (event_releases c a k e) (ih (k + 1) (evStep c a e).1)
      cases e <;> simp only [nodeReleasesFrom] <;> exact h
    | nil =>
      cases e <;> simp only [nodeReleasesFrom] <;> try exact append (event_releases _ _ _ _) empty
      intro l t h
      obtain ⟨⟨x, u⟩, hx, he⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨x, ⟨[], rfl, by simp⟩, u, List.mem_map.mpr ⟨(x, u), hx, rfl⟩⟩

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

private theorem whole_root (h : releasesMatch tc val store act ls rs = true) (hc : Complete ls)
    (q : Place) (hq : q ∈ rs.map Prod.fst) : (⟨q.root, []⟩ : Place) ∈ rs.map Prod.fst := by
  obtain ⟨l, t, hl, hq'⟩ := (matched h).1 q hq
  obtain ⟨x, ⟨ss, rfl, hd⟩, u, hu⟩ := hc _ _ hl
  have hm : q ∈ selPlaces tc val store act ⟨.binding x, ss⟩ := List.contains_iff_mem.mp hq'
  rw [ov_selPlaces, ov_conc_fold] at hm
  obtain ⟨p, hp, hpq⟩ := ov_fold_covers_nd ss (fun s hs e => hd (e ▸ hs))
    (rootSel store act (.binding x)) q hm
  have he : p = Place.binding act x := ov_mem_one.mp hp
  obtain ⟨r, hr, hr'⟩ := (matched h).2 _ _ hu
  have he' : r = Place.binding act x := List.mem_singleton.mp (List.contains_iff_mem.mp hr')
  rw [(ov_covers_iff.mp hpq).1, he]
  rw [he'] at hr
  exact hr

/-! ## The state left by a successful row -/

private def afterEvents (c : Ctx Ty) (a : AState Ty) (es : List (Ev Ty)) :=
  es.foldl (fun s e => (evStep c s e).1) a

private theorem pass_after (c : Ctx Ty) (a : AState Ty) (es : List (Ev Ty)) :
    (passEvents c a es).1 = afterEvents c a es := by
  unfold passEvents afterEvents
  generalize ([] : List OwnRejection) = rs
  induction es generalizing a rs with
  | nil => rfl
  | cons e es ih => exact ih _ _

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
  simp only [Bool.and_eq_true] at hf
  have hd := hf.1.1.1.1.1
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

private theorem exit_last (c : Ctx Ty) (k : Nat) (a : AState Ty) (es : List (Ev Ty)) (x : String)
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
    frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames) b f.act [] [] a = true := by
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
    fitsIn R.tc store b f.act ctl.pendingDest.toList o = true ∧
    ownersLive store b f.act ctl.pendingDest.toList ctl.releasedPlaces o = true := by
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
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hag).1).1)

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
  have ho := (agree_after row frames hr run hn hb hj ha hres hnt).2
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
    exact whole_root hc.1.2 hcomp q hq

/-! ## Returns -/

private theorem check_at (ok : Nat → Body Ty → Ctx Ty → AState Ty → Ev Ty → Bool)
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
  have hh := law.2.2.2.2 t ht
  cases v <;> first | rfl | simp [fitsTyExcept, fitsF, ht, hh] at hv

private theorem return_last {c : Ctx Ty} {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {h : Option Owned} {es : List (Ev Ty)}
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
    {h : Option Owned} (hres : R.result m st f = .ok store evs (.ret h))
    (hc : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a node.evs store
      f.act (.ret h) = true)
    (noArgs : ∀ i < b.params.length, store.root? (.binding f.act (tempName "arg" i)) = none)
    (x : String) (v : Owned) (hv : store.root? (.binding f.act x) = some (.owned v)) :
    v.releaseWork = false := by
  obtain ⟨pre, src, ref, he⟩ := return_last hc
  have hnt := no_transfer hf he (by intro _ _ h; cases h)
  obtain ⟨fit, owners⟩ := agree_after row frames hr run hn hb hj ha hres hnt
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
private theorem ordinary_decl {prog : Program Ty} (hn : namesFormed prog = true)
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

private theorem typed_ordinary {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {frames : List (Frame P)} {t : Ty} {p : Place} (hn : namesFormed prog = true)
    (ht : typedAt tc store (stackRootTy prog nodeOf frames) t p = true) : Ordinary p.root := by
  intro act x hx
  unfold typedAt at ht
  rw [hx] at ht
  simp only [stackRootTy] at ht
  cases hf : frames.find? (·.act == act) with
  | none => simp [hf] at ht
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

private theorem entry_ordinary {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {frames : List (Frame P)} (hn : namesFormed prog = true) (entries : Entries b store act)
    (ht : refsTyped tc store (stackRootTy prog nodeOf frames) b act a = true)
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
      simp only [hi, hx, Bool.not_true, Bool.false_or, he] at hty
      exact typed_ordinary hn (Bool.and_eq_true_iff.mp hty).1
    | range base es =>
      have mem : q ∈ es := by simpa [he, Held.targets] using hq
      simp only [hi, hx, Bool.not_true, Bool.false_or, he] at hty
      have held := (Bool.and_eq_true_iff.mp hty).1
      cases hel : tc.elem t with
      | none => simp [hel] at held
      | some u =>
        simp only [hel] at held
        exact typed_ordinary hn (List.all_eq_true.mp held q mem)

/-- A row check rules out a residual dereference. Thus even a cover can
reach a reserved root only if the static location names it directly. -/
private theorem selected_root {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {frames : List (Frame P)} (hn : namesFormed prog = true) (entries : Entries b store act)
    (ht : refsTyped tc store (stackRootTy prog nodeOf frames) b act a = true)
    {pr : Query Ty → Bool} {l : Loc Ty} {p : Place}
    (hu : underRow tc pr b.row true l = true) (hc : concretizesB tc val store act l p = true) :
    Ordinary p.root ∨ ∃ x, l.root = .binding x ∧ p.root = .binding act x := by
  have hsel : ∃ q ∈ selPlaces tc val store act l.known, q.covers p = true := by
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
        ovPlaces (rootSel store act (.refParam x)) := by
      simp only [heldTargets, rootSel]
      cases store.root? (.binding act (entryName x)) with
      | none => rfl
      | some v => cases v <;> rfl
    rw [← heq] at hroot
    exact .inl (entry_ordinary hn entries ht hx hroot)

/-! ## Names written in the source -/

private abbrev Written (x : String) := machineName x = false

omit [DecidableEq Ty] in
private theorem event_names {prog : Program Ty} (hn : namesFormed prog = true) (hb : b ∈ prog) :
    ∀ n ∈ b.nodes, ∀ e ∈ n.evs, ∀ x ∈ e.names, Written x := by
  intro n hn' e he x hx
  have hall := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hn b hb)).2
  have hm : x ∈ b.nodes.flatMap (·.evs.flatMap Ev.names) :=
    List.mem_flatMap.mpr ⟨n, hn', List.mem_flatMap.mpr ⟨e, he, hx⟩⟩
  simpa [Written] using List.all_eq_true.mp hall x (List.mem_append.mpr (.inr hm))

private theorem good_in (hr : R.Reached m) (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) : Joins.Good Written a := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := hr.1
  obtain ⟨_, pass⟩ := Joins.final_pass_for hr.1.1 hr.1.2.1 hb
    (event_names names (List.mem_of_getElem? hb))
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hj
  have hi := Realized.ins_of_stateAt hb ha
  rw [(pass.atNode lt).before] at hi
  exact Option.some.inj (Option.some.inj hi) ▸ (pass.goodAt lt).1

private theorem good_before (hr : R.Reached m) (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) {pre post : List (Ev Ty)} (he : node.evs = pre ++ post) :
    Joins.Good Written (afterEvents (ctxAt R.tc (R.pr fn) b j) a pre) := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := hr.1
  have formed := Joins.bindings_formed hr.1.2.1 hb (event_names names (List.mem_of_getElem? hb))
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hj
  have hall := formed j lt
  rw [hj, Option.getD_some, he] at hall
  exact Joins.fold_inv (Joins.Good Written) (good_in hr hb hj ha)
    (fun _ hs e h => hs.event _ e (hall e (List.mem_append.mpr (.inl h))))

omit [DecidableEq Ty] in
private theorem resolved_name (ha : Joins.Good Written a) {p : RPlace Ty}
    (hn : Joins.Allowed Written p.root) {l : Loc Ty} (hl : l ∈ resolve a p) :
    Joins.Allowed Written l.root := by
  unfold resolve at hl
  split at hl
  · split at hl
    · rename_i h hh
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
      have he := (ha.holders.paths h (List.mem_of_find?_eq_some hh) y hy).2
      cases y <;> exact he
    · rw [List.mem_singleton.mp hl]
      exact hn
  · rw [List.mem_singleton.mp hl]
    exact hn

/-- An update saves a destination resolved at the call site. Its callee
can write it later, when the caller's reference bindings may have changed. -/
private theorem update_dest (hr : R.Reached m) (hb : R.prog[fn]? = some b)
    (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (entries : Entries b m.store f.act)
    (ht : refsTyped R.tc m.store (R.rootTy st.frames) b f.act a = true)
    {pre : List (Ev Ty)} {p : RPlace Ty} {callee : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    (he : node.evs = pre ++ [.update p callee args ws]) {d : Place}
    (hd : (resolve (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) p).any
      (fun l => concretizesB R.tc (R.val m f) m.store f.act l d) = true) : Ordinary d.root := by
  obtain ⟨_, _, _, _, _, cover, _, _, names, _⟩ := hr.1
  have hnames := event_names names (List.mem_of_getElem? hb) node (List.mem_of_getElem? hj)
    (.update p callee args ws) (by simp [he])
  have hp : Joins.Allowed Written p.root := fun x hx => hnames x (by simp [Ev.names, hx, SRoot.name?])
  have hg := good_before hr hb hj ha he
  unfold rowsCover at cover
  have hu := check_at (R := R) _ cover hb hj ha (pre := pre) (e := .update p callee args ws)
    (post := []) he
  obtain ⟨l, hl, hs⟩ := List.any_eq_true.mp hd
  unfold stateBeforeLast at hl
  rw [he, drop_last] at hl
  have hrow := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hu).2 l hl
  rcases selected_root names entries ht hrow hs with h | ⟨x, hx, heq⟩
  · exact h
  · intro act y hy
    rw [heq] at hy
    obtain ⟨_, rfl⟩ := Root.binding.inj hy
    exact resolved_name hg hp hl _ hx

/-! ## Which events can write a reserved binding -/

private def isTail : Ev Ty → Bool
  | .call _ _ _ _ true => true
  | _ => false

private def HasTail (node : Node Ty) := ∃ e ∈ node.evs, isTail e = true

private inductive Destination (b : Body Ty) (node : Node Ty) : String → Prop
  | source {x} : Written x → Destination b node x
  | old (k) : Destination b node (tempName "old" k)
  | covered (k i) : Destination b node (coverName k i)
  | entry {x t} : (x, t, BindMode.ref) ∈ b.params → Destination b node (entryName x)
  | arg {i} : HasTail node → i < b.params.length → Destination b node (tempName "arg" i)

/-- Consumption removes a value. Only an actual write can introduce one. -/
private def Targets (ok : String → Prop) (xs : List (SAccess Ty)) : Prop :=
  ∀ z ∈ xs, z.kind = .write → ∀ l ∈ z.locs, Joins.Allowed ok l.root

section
omit [DecidableEq Ty]
variable {ok : String → Prop} {xs ys : List (SAccess Ty)}

private theorem targets_nil : Targets (Ty := Ty) ok [] := by simp [Targets]

private theorem targets_cons {k : AccessKind} {ls : List (Loc Ty)} :
    Targets ok (⟨k, ls⟩ :: xs) ↔
    (k = .write → ∀ l ∈ ls, Joins.Allowed ok l.root) ∧ Targets ok xs := by
  simp [Targets]

private theorem targets_append : Targets ok (xs ++ ys) ↔ Targets ok xs ∧ Targets ok ys := by
  constructor
  · exact fun h => ⟨fun z hz => h z (List.mem_append.mpr (.inl hz)),
      fun z hz => h z (List.mem_append.mpr (.inr hz))⟩
  · intro h z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact h.1 z hm
    · exact h.2 z hm

private theorem targets_flatMap {α : Type} {ls : List α} {g : α → List (SAccess Ty)} :
    Targets ok (ls.flatMap g) ↔ ∀ i ∈ ls, Targets ok (g i) := by
  constructor
  · exact fun h i hi z hz => h z (List.mem_flatMap.mpr ⟨i, hi, hz⟩)
  · intro h z hz
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hz
    exact h i hi z hm

private theorem targets_bindings {α : Type} {ls : List α} {name : α → String}
    (h : ∀ i ∈ ls, ok (name i)) :
    Targets (Ty := Ty) ok (ls.map fun i => ⟨.write, [bindingLoc (name i)]⟩) := by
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

private theorem param_written {prog : Program Ty} (hn : namesFormed prog = true)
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

private theorem targets_resolve (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    Targets ok (resolveAccesses c a p) := by
  have he : ∃ d ss, writtenSteps c p = (d, ss) :=
    ⟨(writtenSteps c p).1, (writtenSteps c p).2, rfl⟩
  obtain ⟨d, ss, he⟩ := he
  simp only [resolveAccesses, he, targets_append, targets_flatMap]
  constructor
  · split <;> simp
  · intro n _
    split <;> simp [wordRead] <;> split <;> simp [wordRead]

attribute [local simp] targets_resolve

private theorem targets_leaf (c : Ctx Ty) (a : AState Ty) (l : Leaf Ty) :
    Targets ok (leafAccesses c a l) := by
  cases l with
  | lit => simp [leafAccesses]
  | use p mode => cases mode <;> simp [leafAccesses]

attribute [local simp] targets_leaf

private theorem targets_args (c : Ctx Ty) (a : AState Ty) (args : List (Arg Ty)) :
    Targets ok (args.flatMap fun
      | .own l => leafAccesses c a l
      | .ref p => resolveAccesses c a p) := by
  apply targets_flatMap.mpr
  intro arg _
  cases arg <;> simp

private theorem typed_event {prog : Program Ty} (ht : callsTyped tc prog = true)
    (hb : prog[fn]? = some b) (hj : b.nodes[j]? = some node) {e : Ev Ty} (he : e ∈ node.evs) :
    evTyped tc prog fn b e = true := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hb
  have h := List.all_eq_true.mp ht fn (List.mem_range.mpr lt)
  simp only [hb] at h
  exact List.all_eq_true.mp (List.all_eq_true.mp h node (List.mem_of_getElem? hj)) e he

private theorem tail_length {prog : Program Ty} (hb : prog[fn]? = some b)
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
private theorem targets_resolved (hg : Joins.Good Written a) {p : RPlace Ty}
    (hp : Joins.Allowed Written p.root) :
    ∀ l ∈ resolve a p, Joins.Allowed (Destination b node) l.root :=
  fun _ hl x hx => .source (resolved_name hg hp hl x hx)

omit [DecidableEq Ty] in
private theorem targets_binders {bs : List (String × Nat)} (hs : ∀ x ∈ bs.map Prod.fst, Written x) :
    Targets (Ty := Ty) (Destination b node) (bs.map fun (x, _) => ⟨.write, [bindingLoc x]⟩) :=
  targets_bindings (name := Prod.fst) fun i hi => .source (hs _ (List.mem_map.mpr ⟨i, hi, rfl⟩))

omit [DecidableEq Ty] in
private theorem targets_covered (k : Nat) (cov : List Nat) (take : Bool) :
    Targets (Ty := Ty) (Destination b node)
      (if take then cov.map fun i => ⟨.write, [bindingLoc (coverName k i)]⟩ else []) := by
  split
  · exact targets_bindings (name := coverName k) fun i _ => .covered k i
  · exact targets_nil

private theorem targets_transfer {prog : Program Ty} (hn : namesFormed prog = true)
    (hb : c.body ∈ prog) (g n k : Nat) :
    Targets (Destination c.body node) (evAccesses c a k (.transfer g n)) := by
  simp only [evAccesses, targets_flatMap]
  intro i _
  cases h : c.body.params[i]? with
  | none => simp
  | some p =>
    obtain ⟨x, t, mode⟩ := p
    have hm := List.mem_of_getElem? h
    have hx : Destination c.body node x := .source (param_written hn hb hm)
    cases mode with
    | own => simp [hx]
    | ref => simp [hx, Destination.entry (node := node) hm]

attribute [local simp] targets_args targets_covered

private theorem event_targets {prog : Program Ty} (hn : namesFormed prog = true)
    (ht : callsTyped c.tc prog = true) (hb : prog[fn]? = some c.body)
    (hj : c.body.nodes[j]? = some node) (hg : Joins.Good Written a)
    (k : Nat) (e : Ev Ty) (he : e ∈ node.evs) :
    Targets (Destination c.body node) (evAccesses c a k e) := by
  have hs := event_names hn (List.mem_of_getElem? hb) node (List.mem_of_getElem? hj) e he
  have typed := typed_event ht hb hj he
  cases e with
  | init x _ | formRef x _ =>
    simp [evAccesses, Destination.source (b := c.body) (node := node) (hs x (by simp [Ev.names]))]
  | formRange x p lo hi =>
    simp only [evAccesses]
    split <;> simp [Destination.source (b := c.body) (node := node) (hs x (by simp [Ev.names]))]
  | assign p s =>
    have hp : Joins.Allowed Written p.root := fun x hx => hs x (by simp [Ev.names, hx, SRoot.name?])
    simp only [evAccesses, targets_append]
    refine ⟨⟨⟨by simp, targets_resolve ..⟩, ?_⟩, ?_⟩
    · split <;> simp [Destination.old]
    · simpa using targets_resolved (b := c.body) (node := node) (hg.leaves c s.leaves) hp
  | update p g args ws =>
    cases h : targetConsumed c p <;> simp [evAccesses, h]
  | swap p q =>
    have hp : Joins.Allowed Written p.root := fun x hx => hs x (by simp [Ev.names, hx, SRoot.name?])
    have hq : Joins.Allowed Written q.root := fun x hx => hs x (by simp [Ev.names, hx, SRoot.name?])
    simpa [evAccesses] using And.intro (targets_resolved (b := c.body) (node := node) hg hp)
      (targets_resolved (b := c.body) (node := node) hg hq)
  | selectRef _ _ bs | select _ _ bs _ =>
    have h := targets_binders (b := c.body) (node := node) (bs := bs)
      (fun x hx => hs x (by simp [Ev.names, hx]))
    simp [evAccesses, h]
  | destructure l bs cov =>
    have h := targets_binders (b := c.body) (node := node) (bs := bs)
      (fun x hx => hs x (by simp [Ev.names, hx]))
    simp [evAccesses, h]
  | call g args ws d tail =>
    cases tail with
    | false => simp [evAccesses]
    | true =>
      have len := tail_length hb typed
      have ht' : HasTail node := ⟨_, he, rfl⟩
      simp only [evAccesses, if_true, targets_append]
      refine ⟨targets_args .., targets_bindings (name := tempName "arg") ?_⟩
      intro i hi
      exact .arg ht' (len ▸ List.mem_range.mp hi)
  | pop p x =>
    have hp : Joins.Allowed Written p.root := fun y hy => hs y (by simp [Ev.names, hy, SRoot.name?])
    have hx : Destination c.body node x := .source (hs x (by simp [Ev.names]))
    simp only [evAccesses, targets_append]
    refine ⟨targets_resolve .., ?_⟩
    simp [wordRead, hx]
    intro l hl
    have h := targets_resolved (b := c.body) (node := node) hg hp l hl
    cases l <;> exact h
  | transfer g n => exact targets_transfer hn (List.mem_of_getElem? hb) g n k
  | read | test | branch | ret | share | scopeExit | storeRef => simp [evAccesses]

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

private theorem recorded_write (hr : R.Reached m)
    (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (entries : Entries b m.store f.act)
    (ht : refsTyped R.tc m.store (R.rootTy st.frames) b f.act a = true)
    (hm : accessesMatch R.tc (R.val m f) m.store f.act (RowEvent.accesses evs)
      (nodeAccesses (ctxAt R.tc (R.pr fn) b j) a node.evs) = true)
    {acc : Access} (hac : acc ∈ RowEvent.accesses evs) (hw : acc.kind = .write) :
    Ordinary acc.place.root ∨
      ∃ x, acc.place.root = .binding f.act x ∧ Destination b node x := by
  obtain ⟨_, _, _, typed, _, rows, _, _, names, _⟩ := hr.1
  let c := ctxAt R.tc (R.pr fn) b j
  have hat : nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) := by
    simp only [nodeAt?, hb, Realized.ins_of_stateAt hb ha, Option.bind_some, id, hj] <;> rfl
  obtain ⟨z, hz, hk, l, hl, hu, hc⟩ :=
    matchedNodeWrite hat rows hm hac (by simp [Access.writes, hw])
  rcases selected_root names entries ht hu hc with h | ⟨x, hx, he⟩
  · exact .inl h
  obtain ⟨pre, e, post, k, hevs, hacc⟩ := access_event c hz
  have hg := good_before hr hb hj ha hevs
  have dest := event_targets (c := c) names typed hb hj hg k e (by simp [hevs])
  exact .inr ⟨x, he, dest z hacc (hk.symm.trans hw) l hl x hx⟩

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

private theorem arg_inj {i j : Nat} (h : tempName "arg" i = tempName "arg" j) : i = j :=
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

private theorem Destination.arg_only {x : String} {i : Nat} (h : Destination b node x)
    (he : x = tempName "arg" i) : HasTail node ∧ i < b.params.length := by
  have ht := congrArg tag he
  cases h with
  | source hw => exact absurd (he ▸ hw) (arg_reserved i)
  | arg ht' hi => exact ⟨ht', arg_inj he ▸ hi⟩
  | old | entry | covered => simp at ht

private theorem Destination.entry_only {x y : String} (h : Destination b node x)
    (he : x = entryName y) : ∃ t, (y, t, BindMode.ref) ∈ b.params := by
  have ht := congrArg tag he
  cases h with
  | source hw => exact absurd (he ▸ hw) (entry_reserved y)
  | entry hm => exact ⟨_, entry_inj he ▸ hm⟩
  | old | arg | covered => simp at ht

end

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
        contradiction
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
  | consume p k ih =>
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

private theorem result_effect (h : R.result m st f = .ok store evs ctl) :
    RowEffect m.store store (RowEvent.accesses evs) :=
  exec_effect st.reach (Code.rowAt R.code f.point f.act) m.store []
    ⟨rfl, fun _ hr => .inr ⟨hr, by simp [RowEvent.accesses]⟩⟩ h

end

/-! ## The argument temporaries live for one edge -/

private def TransferOnly (b : Body Ty) (node : Node Ty) :=
  ∃ g, node.evs = [.transfer g b.params.length]

omit [DecidableEq Ty] in
private theorem matched_consume {as : List Access} {ss : List (SAccess Ty)}
    (hm : accessesMatch tc val store act as ss = true) {x : String}
    (hc : (⟨.consume, [bindingLoc x]⟩ : SAccess Ty) ∈ ss) :
    ∃ z ∈ as, z.kind = .consume ∧ z.place = Place.binding act x := by
  induction as generalizing ss with
  | nil => cases ss <;> simp [accessesMatch] at hm hc
  | cons z zs ih =>
    cases ss with
    | nil => contradiction
    | cons y ys =>
      simp only [accessesMatch, Bool.and_eq_true] at hm
      rcases List.mem_cons.mp hc with he | he
      · subst y
        obtain ⟨l, hl, hw⟩ := List.any_eq_true.mp hm.1.2
        rw [List.mem_singleton.mp hl] at hw
        exact ⟨z, .head _, beq_iff_eq.mp hm.1.1,
          List.mem_singleton.mp (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hw).1)⟩
      · obtain ⟨a, ha, h⟩ := ih hm.2 he
        exact ⟨a, .tail _ ha, h⟩

private theorem transfer_consumes {pr : Nat → Query Ty → Bool} {as : List Access}
    (hm : accessesMatch tc val store act as (nodeAccesses (ctxAt tc pr b j) a node.evs) = true)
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
    (hres : R.result m st f = .ok store evs ctl)
    (hm : accessesMatch R.tc (R.val m f) m.store f.act (RowEvent.accesses evs)
      (nodeAccesses (ctxAt R.tc (R.pr fn) b j) a node.evs) = true) :
    RowBindings m.store store f.act b node := by
  have agree := running_agrees frames hr run hn hb ha
  simp only [frameAgrees, Bool.and_eq_true] at agree
  have ht := agree.1.2.1.2
  have effect := result_effect hres
  refine ⟨effect.acts, ?_, ?_⟩
  · intro act x hx
    rcases effect.kept _ hx with ⟨z, hz, hw, he⟩ | ⟨h, _⟩
    · rcases recorded_write hr hb hj ha entries ht hm hz hw with h | ⟨y, hy, dest⟩
      · exact absurd (h _ _ he) (entry_reserved x)
      · obtain ⟨heq, hname⟩ := Root.binding.inj (hy.symm.trans he)
        exact .inr ⟨heq.symm, dest.entry_only hname⟩
    · exact .inl h
  · intro act i hi
    rcases effect.kept _ hi with ⟨z, hz, hw, he⟩ | ⟨old, kept⟩
    · rcases recorded_write hr hb hj ha entries ht hm hz hw with h | ⟨y, hy, dest⟩
      · exact absurd (h _ _ he) (arg_reserved i)
      · obtain ⟨heq, hname⟩ := Root.binding.inj (hy.symm.trans he)
        obtain ⟨tail, lt⟩ := dest.arg_only hname
        exact ⟨heq.symm, lt, tail⟩
    · obtain ⟨rfl, lt, ht'⟩ := args act i old
      obtain ⟨z, hz, hc, he⟩ := transfer_consumes hm ht' lt
      exact absurd he (kept z hz hc)

private def isExit (e : Ev Ty) : Bool :=
  match e with
  | .scopeExit _ => true
  | _ => false

private structure TailFacts (b : Body Ty) (node : Node Ty) : Prop where
  last : ∀ e, node.evs.getLast? = some e → (isTail e || isExit e) = true
  forward : node.back = none
  transfer : ∀ k ∈ node.succ, ∃ dst, b.nodes[k]? = some dst ∧ TransferOnly b dst

section
omit [DecidableEq Ty]

private theorem find_tail {es : List (Ev Ty)} (h : ∃ e ∈ es, isTail e = true) :
    ∃ pre e post, es = pre ++ e :: post ∧ isTail e = true ∧
      es.findIdx? isTail = some pre.length := by
  induction es with
  | nil => simp at h
  | cons x xs ih =>
    cases hx : isTail x with
    | true => exact ⟨[], x, xs, rfl, hx, by simp [List.findIdx?_cons, hx]⟩
    | false =>
      obtain ⟨e, he, ht⟩ := h
      rcases List.mem_cons.mp he with rfl | he
      · contradiction
      obtain ⟨pre, y, post, heq, hy, hf⟩ := ih ⟨e, he, ht⟩
      exact ⟨x :: pre, y, post, congrArg (List.cons x) heq, hy, by simp [List.findIdx?_cons, hx, hf]⟩

private theorem tail_last (pre : List (Ev Ty)) {e : Ev Ty} {post : List (Ev Ty)}
    (ht : isTail e = true) (hs : post.all isExit = true) (y : Ev Ty)
    (hy : (pre ++ e :: post).getLast? = some y) : (isTail y || isExit y) = true := by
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

private theorem tail_facts {prog : Program Ty} (hg : tailCallsTransfer prog = true)
    (typed : callsTyped tc prog = true) (hb : prog[fn]? = some b) (hj : b.nodes[j]? = some node)
    (ht : HasTail node) : TailFacts b node := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp hg b (List.mem_of_getElem? hb)) node
    (List.mem_of_getElem? hj)
  obtain ⟨pre, e, post, he, ht', hf⟩ := find_tail ht
  have idx : node.evs.findIdx? (fun e => match e with
    | .call _ _ _ _ true => true
    | _ => false) = some pre.length := hf
  simp only [idx, Bool.and_eq_true] at check
  have exits : post.all isExit = true := by
    have hs := check.1.1.1
    rw [he, ← List.drop_drop, List.drop_append_length] at hs
    exact hs
  refine ⟨?_, Option.isNone_iff_eq_none.mp check.1.1.2, ?_⟩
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

end Kernel.ReleaseOwners
