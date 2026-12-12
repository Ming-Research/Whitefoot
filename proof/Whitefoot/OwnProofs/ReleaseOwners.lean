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

end Kernel.ReleaseOwners
