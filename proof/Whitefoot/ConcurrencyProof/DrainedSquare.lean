module

public import Whitefoot.ConcurrencyProof.CleanupOrder
public import Whitefoot.ConcurrencyProof.CleanupReached
public import Whitefoot.ConcurrencyProof.MemberSteps
public import Whitefoot.ConcurrencyProof.OwedEnds
public import Whitefoot.ConcurrencyProof.RecountSide

/-! # Two steps whose labels let them be exchanged as drained steps (#1964)

The labels allow two steps that use one object where one of them only adds or
ends a handle (`DrainedLabel.MayExchange`). `RecountSide.carry` takes each
step where the other was, and `square` closes the square: the two orders lead
to machines alike but for the ends of life owed of the objects both steps use.
Which strand owes such an end the order decides, and nothing else
(`sameOwners`), since a shared one of these objects keeps a handle. So the
machines have equivalent drained forms (`Machine.SameButOwners.drained`).

`exchange`, `before` and `after` are what `DrainedStepsExchange` and the two
halves of `DrainedStepsPass` say, of steps of machines an execution reaches
instead of drained steps.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.DrainedSquare

open RecountSide StepSquare

variable {C P : Type}

/-! ## The events of a strand and of its cleanups -/

theorem scope_next (m : Machine P) (owed : Option (ObjId × Bool)) (rs : List Root) :
    CleanupOrder.nextOf m owed (.scopeEnd rs) = none := by
  cases owed with
  | none => rfl
  | some x =>
    obtain ⟨o, b⟩ := x
    cases b <;> rfl

/-- Alike events split alike, and the cleanups among them are the same, their
window records left out. -/
theorem split_alike (m : Machine P) {l l' : List Event} (h : EventsAlike l l') : ∀ owed : Option (ObjId × Bool),
    EventsAlike (m.splitCleanup owed (unrecorded l)).1 (m.splitCleanup owed (unrecorded l')).1 ∧
      (m.splitCleanup owed (unrecorded l)).2 = (m.splitCleanup owed (unrecorded l')).2 := by
  induction h using EventsAlike.induct with
  | empty => exact fun _ => ⟨.refl _, rfl⟩
  | left some_ ih =>
    intro owed
    rw [unrecorded_window some_]
    exact ih owed
  | right some_ ih =>
    intro owed
    rw [unrecorded_window some_]
    exact ih owed
  | @both e e' l l' _ real real' shape _ ih =>
    intro owed
    have key : e.clear.key = e'.clear.key := congrArg Prod.fst shape
    have roots := fun r => congrFun (congrArg Prod.snd shape) r
    rw [unrecorded_cons real, unrecorded_cons real', CleanupOrder.split_cons, CleanupOrder.split_cons]
    rcases Event.key_cases key with same | ⟨rs, rs', k, k'⟩
    · rw [same]
      cases CleanupOrder.nextOf m owed e.clear.kind with
      | none => exact ⟨FrameReads.alike_cons rfl (fun _ => rfl) (ih none).1, (ih none).2⟩
      | some σ => exact ⟨(ih σ).1, congrArg (e.clear.kind :: ·) (ih σ).2⟩
    · rw [k, k', scope_next, scope_next]
      exact ⟨FrameReads.alike_cons key roots (ih none).1, (ih none).2⟩

theorem flat_filter {f : StrandId → List EvKind} : ∀ T : List StrandId,
    (T.filter fun s => !(f s).isEmpty).flatMap f = T.flatMap f
  | [] => rfl
  | x :: T => by
    rw [List.flatMap_cons, List.filter_cons]
    split
    · rw [List.flatMap_cons, flat_filter T]
    · rename_i no
      have none : f x = [] := by simpa using no
      rw [none, List.nil_append, flat_filter T]

theorem flat_support {f : StrandId → List EvKind} (k : EvKind) {T T' : List StrandId} (nd : T.Nodup) (nd' : T'.Nodup)
    (same : ∀ s, f s ≠ [] → (s ∈ T ↔ s ∈ T')) : (T.flatMap f).count k = (T'.flatMap f).count k := by
  rw [← flat_filter T, ← flat_filter T']
  refine CleanupOrder.flat_perm k ((List.perm_ext_iff_of_nodup (nd.filter _) (nd'.filter _)).mpr fun s => ?_)
  rw [List.mem_filter, List.mem_filter]
  constructor
  · rintro ⟨mem, ne⟩
    exact ⟨(same s (by simpa using ne)).mp mem, ne⟩
  · rintro ⟨mem, ne⟩
    exact ⟨(same s (by simpa using ne)).mpr mem, ne⟩

/-- The cleanups' events are those of each strand's cleanups. -/
theorem cleanups_same {m n : Machine P}
    (parts : ∀ s, (m.splitCleanup none (unrecorded (strandEvents m.trace s))).2 =
      (n.splitCleanup none (unrecorded (strandEvents n.trace s))).2) (k : EvKind) :
    m.cleanupEvents.count k = n.cleanupEvents.count k := by
  unfold Machine.cleanupEvents
  have nodup := fun l : List StrandId => SelectProof.nodup_eraseDups l.length l (Nat.le_refl _)
  have seen : ∀ (m : Machine P) (s : StrandId),
      (m.splitCleanup none (unrecorded (strandEvents m.trace s))).2 ≠ [] → s ∈ (m.trace.toList.map (·.strand)).eraseDups := by
    intro m s ne
    cases found : strandEvents m.trace s with
    | nil =>
      rw [found] at ne
      exact absurd (by simp only [unrecorded_nil, Machine.splitCleanup]) ne
    | cons e es =>
      have he : e ∈ strandEvents m.trace s := by
        rw [found]
        exact List.mem_cons_self
      obtain ⟨mem, source⟩ := List.mem_filter.mp he
      have source : e.source = .strand s := by simpa using source
      rw [List.mem_eraseDups]
      exact List.mem_map.mpr ⟨e, mem, CleanupReached.source_strand source⟩
  rw [show (fun s => (m.splitCleanup none (unrecorded (strandEvents m.trace s))).2) =
    fun s => (n.splitCleanup none (unrecorded (strandEvents n.trace s))).2 from funext parts]
  exact flat_support k (nodup _) (nodup _) fun s ne =>
    ⟨fun _ => seen n s ne, fun _ => seen m s (by rw [parts]; exact ne)⟩

/-! ## The ends of life owed -/

section Owed
variable {m : Machine P} {o : ObjId} {r : Option Place}

/-- An end of life owed is due. -/
theorem due_of_owed [Code C P] {c : C} {env : Env} (reach : Reaches c env (Machine.start c) m) {t : Strand P}
    (ht : t ∈ m.strands) (mem : Pending.endOfLife o r ∈ t.pending) :
    ∃ ob, m.obj? o = some ob ∧ ob.live = true ∧ ob.handles = 0 := by
  have balance := ((Reachability.reached reach).2.2.2.2.2 o).2
  have one : 0 < Reachability.due t.pending o := by
    unfold Reachability.due
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem, by simp⟩)
  have le := Reachability.due_le ht o
  cases look : m.obj? o with
  | none =>
    exfalso
    rw [look] at balance
    change Reachability.total m.strands o + 0 ≤ 0 at balance
    omega
  | some ob =>
    rw [look] at balance
    change Reachability.total m.strands o + (if ob.handles = 0 then 0 else 1) ≤
      (if ob.live = true then 1 else 0) at balance
    have both : ob.live = true ∧ ob.handles = 0 := by
      split at balance <;> split at balance <;>
        first
        | (exfalso; omega)
        | exact ⟨by assumption, by assumption⟩
    exact ⟨ob, rfl, both⟩

/-- An end of life owed of a frozen or one-word object has no receiver. -/
theorem owed_end (g : m.Cleanable) (un : m.unshared o = true)
    (mem : Pending.endOfLife o r ∈ CleanupOrder.owedAll m) : r = none := by
  have owes := CleanupOrder.owed_first g mem un (by simp [Machine.cleans])
  rcases (CleanupOrder.goodView g).owed o _ owes with ⟨ob, walk, e⟩ | ⟨ob, walk, h, e⟩
  · simpa using owes.symm.trans e.owed
  · have := owes.symm.trans e.owed
    simp at this

end Owed

/-- A record as `Machine.ownRecord` reads it, without ends of life that are
cleanups. -/
theorem own_strip {m : Machine P} {O : ObjId → Bool} {a : Strand P}
    (gone : ∀ q ∈ a.pending, keeps O q = false → m.cleanupEntry q = true) :
    m.ownRecord (strip O a) = m.ownRecord a := by
  have same : (a.pending.filter (keeps O)).filter (fun x => !m.cleanupEntry x) =
      a.pending.filter fun x => !m.cleanupEntry x := by
    rw [List.filter_filter]
    refine List.filter_congr fun q hq => ?_
    cases k : keeps O q with
    | true => simp
    | false => simp [gone q hq k]
  unfold Machine.ownRecord strip
  dsimp only
  rw [same]

section Owners
variable [Code C P] {c : C} {env : Env} {x y : Machine P} {O : ObjId → Bool}

/-- What is owed at one of two reached machines, alike but for the ends of life
owed of some objects, is a cleanup owed at the other too. -/
theorem owed_over (premises : CleanupPremises c env) (reachX : Reaches c env.unordered (Machine.start c) x)
    (reachY : Reaches c env.unordered (Machine.start c) y) (objects : ∀ o, x.obj? o = y.obj? o)
    (strands : ∀ s, AlikeOwing O (x.strand? s) (y.strand? s)) {q : Pending} (mem : q ∈ CleanupOrder.owedAll x)
    (entry : x.cleanupEntry q = true) : q ∈ CleanupOrder.owedAll y := by
  have gx := cleanable_of_reaches premises reachX
  have gy := cleanable_of_reaches premises reachY
  obtain ⟨t, ht, hq⟩ := CleanupOrder.mem_owedAll.mp mem
  cases k : keeps O q with
  | true =>
    have both : (x.strand? t.id).map (strip O) = (y.strand? t.id).map (strip O) := strands t.id
    rw [strand?_of_nodup gx.distinct.strands ht, Option.map_some] at both
    obtain ⟨u, hu, same⟩ := Option.map_eq_some_iff.mp both.symm
    have there : q ∈ (strip O u).pending := by
      rw [same]
      exact List.mem_filter.mpr ⟨hq, k⟩
    exact CleanupOrder.mem_owedAll.mpr ⟨u, List.mem_of_find?_eq_some hu, (List.mem_filter.mp there).1⟩
  | false =>
    cases q with
    | release | drop => cases k
    | endOfLife o r =>
      have un : x.unshared o = true := entry
      obtain rfl := owed_end gx un mem
      obtain ⟨ob, look, live, zero⟩ := due_of_owed reachX ht hq
      obtain ⟨u, hu, r, mem'⟩ := OwedEnds.owed_reaches reachY o ⟨ob, (objects o).symm.trans look, live, zero⟩
      have mem' := CleanupOrder.mem_owedAll.mpr ⟨u, hu, mem'⟩
      have un' : y.unshared o = true := by
        unfold Machine.unshared at un ⊢
        rwa [← objects]
      obtain rfl := owed_end gy un' mem'
      exact mem'

/-- Reached machines alike but for the ends of life owed of some objects, of
which the shared ones have a handle, differ only in who owes each cleanup. -/
theorem sameOwners (premises : CleanupPremises c env) (reachX : Reaches c env.unordered (Machine.start c) x)
    (reachY : Reaches c env.unordered (Machine.start c) y) (h : AlikeBut (AlikeOwing O) x y)
    (kept : ∀ o ob, O o = true → x.obj? o = some ob → ob.kind = .shared → 0 < ob.handles) : x.SameButOwners y := by
  have entry := CleanupOrder.entry_congr h.objects
  have gone : ∀ {m : Machine P}, Reaches c env.unordered (Machine.start c) m → (∀ o, x.obj? o = m.obj? o) →
      ∀ t ∈ m.strands, ∀ q ∈ t.pending, keeps O q = false → m.cleanupEntry q = true := by
    intro m reach same t ht q hq k
    cases q with
    | release | drop => cases k
    | endOfLife o r =>
      have hO : O o = true := by simpa [keeps] using k
      obtain ⟨ob, look, _, zero⟩ := due_of_owed reach ht hq
      refine CleanupOrder.unshared_iff.mpr ⟨ob, look, fun shared => ?_⟩
      have := kept o ob hO ((same o).trans look) shared
      omega
  have goneX := gone reachX fun _ => rfl
  have goneY := gone reachY h.objects
  have parts := fun s => split_alike y (h.events s) none
  have split : ∀ es, x.splitCleanup none es = y.splitCleanup none es :=
    fun es => splitCleanup_congr h.objects es none
  exact {
    acts := h.acts
    bindingEnds := h.bindingEnds
    strands := fun s => by
      have both : (x.strand? s).map (strip O) = (y.strand? s).map (strip O) := h.strands s
      have own : ∀ st, y.ownRecord st = x.ownRecord st := fun st => by
        unfold Machine.ownRecord
        rw [entry]
      cases hx : x.strand? s with
      | none =>
        cases hy : y.strand? s with
        | none => rfl
        | some b =>
          rw [hx, hy] at both
          cases both
      | some a =>
        cases hy : y.strand? s with
        | none =>
          rw [hx, hy] at both
          cases both
        | some b =>
          rw [hx, hy] at both
          have same : strip O a = strip O b := Option.some.inj both
          refine congrArg some ?_
          rw [← own_strip (goneX a (List.mem_of_find?_eq_some hx)),
            ← own_strip (goneY b (List.mem_of_find?_eq_some hy)), own, same]
    counts := h.counts
    members := h.members
    record := h.record
    ended := h.ended
    shared := h.shared
    hostDone := h.hostDone
    ends := h.ends
    events := fun s => by
      unfold Machine.ownEvents
      rw [split]
      exact (parts s).1
    store := h.store
    objects := h.objects
    walks := h.walks
    owed := fun q => by
      rw [List.mem_filter, List.mem_filter]
      constructor
      · rintro ⟨mem, k⟩
        exact ⟨owed_over premises reachX reachY h.objects h.strands mem k, by rw [← entry]; exact k⟩
      · rintro ⟨mem, k⟩
        exact ⟨owed_over premises reachY reachX (fun o => (h.objects o).symm) (fun s => (h.strands s).symm) mem k,
          by rw [entry]; exact k⟩
    cleanups := cleanups_same fun s => by
      rw [split]
      exact (parts s).2 }

end Owners

/-! ## The shared objects whose last handle a step ends -/

/-- The shared object whose last handle an event of a step to `m` ends. -/
def lastOf (m : Machine P) (e : Event) : Option ObjId :=
  match e.kind with
  | .handleEnd o => if (m.obj? o).any (fun ob => ob.kind == .shared && ob.handles == 0) then some o else none
  | _ => none

theorem lastOf_same {m n : Machine P} {e : Event} (h : ∀ o, e.kind = .handleEnd o →
    (m.obj? o).any (fun ob => ob.kind == .shared && ob.handles == 0) =
      (n.obj? o).any fun ob => ob.kind == .shared && ob.handles == 0) : lastOf m e = lastOf n e := by
  cases k : e.kind with
  | handleEnd o => simp only [lastOf, k, h o k]
  | _ => simp only [lastOf, k]

theorem lastOf_window {m : Machine P} {e : Event} (h : e.kind.records = true) : lastOf m e = none := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> first | rfl | cases h

theorem lastOf_clear (m : Machine P) (e : Event) : lastOf m e.clear = lastOf m e := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> rfl

theorem last_lists {m n : Machine P} {l l' : List Event} (h : EventsAlike l l') :
    (∀ o, (∃ e ∈ l', e.kind = .handleEnd o) →
      (m.obj? o).any (fun ob => ob.kind == .shared && ob.handles == 0) =
        (n.obj? o).any fun ob => ob.kind == .shared && ob.handles == 0) →
    l.filterMap (lastOf m) = l'.filterMap (lastOf n) := by
  induction h using EventsAlike.induct with
  | empty => exact fun _ => rfl
  | left some_ ih =>
    intro same
    rw [List.filterMap_cons, lastOf_window some_]
    exact ih same
  | right some_ ih =>
    intro same
    rw [List.filterMap_cons, lastOf_window some_]
    exact ih fun o ⟨e, he, k⟩ => same o ⟨e, List.mem_cons_of_mem _ he, k⟩
  | @both e e' l l' _ _ _ shape _ ih =>
    intro same
    have ih := ih fun o ⟨e, he, k⟩ => same o ⟨e, List.mem_cons_of_mem _ he, k⟩
    have al : e.Alike e' := Event.alike_of_shape shape
    have head : lastOf m e = lastOf n e' := by
      rw [lastOf_same (m := m) (n := n) fun o k =>
        same o ⟨e', List.mem_cons_self, al.symm.kind k (by simp)⟩]
      rcases al with eq | ⟨rs, rs', k, k', _⟩
      · rw [← lastOf_clear n e, ← lastOf_clear n e', eq]
      · simp only [lastOf, k, k']
    rw [List.filterMap_cons, List.filterMap_cons, head, ih]

theorem last_same {m m' n n' : Machine P} (events : EventsAlike (stepEvents m m') (stepEvents n n'))
    (same : ∀ o, (∃ e ∈ stepEvents n n', e.kind = .handleEnd o) →
      (m'.obj? o).any (fun ob => ob.kind == .shared && ob.handles == 0) =
        (n'.obj? o).any fun ob => ob.kind == .shared && ob.handles == 0) :
    lastSharedEnds m m' = lastSharedEnds n n' := last_lists events same

theorem any_same {x y : Option Obj}
    (h : x.map (fun x => (x.kind, x.live, x.handles)) = y.map fun x => (x.kind, x.live, x.handles)) :
    x.any (fun ob => ob.kind == .shared && ob.handles == 0) =
      y.any fun ob => ob.kind == .shared && ob.handles == 0 := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => cases h
  | some a =>
    cases y with
    | none => cases h
    | some b =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [Option.any_some, Option.any_some, h.1, h.2.2]

theorem any_false {x : Option Obj} (h : ∀ ob, x = some ob → ob.kind = .shared → 0 < ob.handles) :
    x.any (fun ob => ob.kind == .shared && ob.handles == 0) = false := by
  cases x with
  | none => rfl
  | some a =>
    rw [Option.any_some, Bool.and_eq_false_iff]
    by_cases k : a.kind = .shared
    · have := h a rfl k
      exact .inr (beq_eq_false_iff_ne.mpr (by omega))
    · exact .inl (beq_eq_false_iff_ne.mpr k)

theorem ends_pos {m n : Machine P} {o : ObjId} :
    0 < stepEnds m n o ↔ ∃ e ∈ stepEvents m n, e.kind = .handleEnd o := by
  unfold stepEnds
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨e, he, k⟩
    exact ⟨e, he, eq_of_beq k⟩
  · rintro ⟨e, he, k⟩
    exact ⟨e, he, by rw [k]; exact beq_self_eq_true _⟩

/-- A shared object whose handles a step ends and whose last handle it does not
end has one after it. -/
theorem left_one {m n : Machine P} {o : ObjId} {ob : Obj} (no : o ∉ lastSharedEnds m n) (ends : 0 < stepEnds m n o)
    (look : n.obj? o = some ob) (shared : ob.kind = .shared) : 0 < ob.handles := by
  refine Nat.pos_of_ne_zero fun zero => no ?_
  obtain ⟨e, he, k⟩ := ends_pos.mp ends
  refine List.mem_filterMap.mpr ⟨e, he, ?_⟩
  rw [k]
  show (if (n.obj? o).any (fun ob => ob.kind == .shared && ob.handles == 0) = true then some o else none) = some o
  rw [look, Option.any_some, shared, zero]
  rfl

/-! ## Alike events use the same objects -/

theorem use_alike {l l' : List Event} (al : EventsAlike l l') {o : ObjId}
    (h : ∃ e ∈ l, ∃ v, e.kind.objectUse = some (o, v)) : ∃ e ∈ l', ∃ v, e.kind.objectUse = some (o, v) := by
  obtain ⟨e, he, v, k⟩ := h
  obtain ⟨e', he', al'⟩ := al.symm.mem he (EvKind.records_of_use k)
  exact ⟨e', he', v, al'.objectUse.trans k⟩

theorem lives_alike {m m' n n' : Machine P} (al : EventsAlike (stepEvents n n') (stepEvents m m')) {o : ObjId}
    (h : HandleRoom.Lives m m' o) : HandleRoom.Lives n n' o := by
  intro e he
  constructor
  · intro k
    obtain ⟨e', he', al'⟩ := al.symm.mem he (congrArg EvKind.records k)
    exact (h e' he').1 (al'.kind k (by simp))
  · intro b k
    obtain ⟨e', he', al'⟩ := al.symm.mem he (congrArg EvKind.records k)
    exact (h e' he').2 b (al'.kind k (by simp))

theorem ends_alike {m m' n n' : Machine P} (al : EventsAlike (stepEvents n n') (stepEvents m m')) (o : ObjId) :
    stepEnds n n' o = stepEnds m m' o :=
  alike_count (endsCounted o) al

theorem hosts_alike {l l' : List Event} (al : EventsAlike l l') :
    (l.filter Event.host).length = (l'.filter Event.host).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact alike_count hostCounted al

/-! ## Two steps beside each other -/

section
variable [Code C P] {c : C} {env : Env} {a b : StepSource} {m x y w p p' u u' n : Machine P}

/-- Steps the labels let pass are beside each other, and each object both use
one of them only adds or ends a handle of. -/
theorem beside_of {la lb : List ObjId} (reach : Reaches c env.unordered (Machine.start c) p)
    (other : stepAt c env.unordered p b = some p') (sides : (u = p ∧ n = p') ∨ (u = p' ∧ n = p))
    (step : stepAt c env.unordered u a = some u') (live : a ≠ .terminate)
    (h : (⟨stepLabelOf p p' b, lb⟩ : DrainedLabel).MayPass ⟨stepLabelOf u u' a, la⟩) :
    IndependentReads.Beside c env.unordered a b p p' u u' n ∧ UsedApart (stepEvents u u') (stepEvents p p') := by
  have inside : ∀ e ∈ stepEvents u u', e.ending = false →
      e ∈ (DrainedLabel.beforeEnd ⟨stepLabelOf u u' a, la⟩).events :=
    fun e he q => List.mem_filter.mpr ⟨he, by simp [q]⟩
  have calm : ∀ {e : Event} {z : ObjId × Bool}, e.kind.objectUse = some z → e.ending = false := by
    intro e z k
    cases kk : e.kind <;> simp [EvKind.objectUse, Event.ending, kk] at k ⊢
  have read : ∀ {e : Event} {z : Access}, e.kind = .access z → e.ending = false := by
    intro e z k
    simp [Event.ending, k]
  obtain ⟨⟨ne, places, uses, words⟩, sA, sB⟩ := h
  have use : UsedApart (stepEvents p p') (stepEvents u u') := fun e he e' he' o v v' k k' =>
    (uses e he e' (inside e' he' (calm k')) o v v' k k').1
  refine ⟨{
    reach := reach
    other := other
    sides := sides
    step := step
    live := live
    ne := fun e => ne e.symm
    apart := fun e he e' he' z z' k k' ov => ?_
    births := fun e he e' he' o v v' k k' => ?_
    spares := ⟨sB.1, fun e he => ?_⟩
    joinsNot := fun e he k => (sA.2 e (inside e he (by simp [Event.ending, k]))).2.1 k
    names := fun e he act ha name hn => ?_
    words := fun e he e' he' z z' o k k' r r' => (words e' he' e (inside e he (read k)) z' z o k' k r' r).symm },
    use.symm⟩
  · have ov' : z'.overlaps z = true := by
      simpa only [Access.overlaps, Place.overlaps, Bool.or_comm] using ov
    exact (places e' he' e (inside e he (read k)) z' z k' k ov').symm
  · have both := use.symm e he e' he' o v v' k k'
    simp only [EvKind.useApart, Bool.and_eq_true, Bool.not_eq_true'] at both
    constructor
    · intro q
      rw [q] at both
      simp [EvKind.boundsLife] at both
    · intro q
      rw [q] at both
      simp [EvKind.boundsLife] at both
  · obtain ⟨start, join, ends, guard, acts, scopes⟩ := sB.2 e he
    exact ⟨start, join, ends, guard, acts, fun e' he' rs k =>
      scopes e' (inside e' he' (by simp [Event.ending, k])) rs k⟩
  · have q : e.ending = false := by
      cases k : e.kind <;> simp [Event.names, Event.ending, k] at hn ⊢
    exact (sA.2 e (inside e he q)).2.2.2.2.1 act ha name hn

open Classical in
/-- Whether both lists of events use an object. -/
noncomputable def shares (l l' : List Event) (o : ObjId) : Bool := decide (Both l l' o)

open Classical in
theorem shares_iff {l l' : List Event} {o : ObjId} : shares l l' o = true ↔ Both l l' o := by
  unfold shares
  exact decide_eq_true_iff

/-- Two steps of one machine whose labels let them be exchanged are taken in
either order, to machines alike but for the ends of life owed of the objects
both use. -/
theorem square (frame : FrameRepeatsRecounted) (stay : EventsStayWithTheirStrand) (premises : HandlePremises c env)
    {la lb : List ObjId} (reach : Reaches c env.unordered (Machine.start c) m)
    (ha : stepAt c env.unordered m a = some x) (hb : stepAt c env.unordered m b = some w)
    (liveA : a ≠ .terminate) (liveB : b ≠ .terminate)
    (may : (⟨stepLabelOf m x a, la⟩ : DrainedLabel).MayExchange ⟨stepLabelOf m w b, lb⟩)
    (turn : ∀ i, i < ((stepEvents m x).filter Event.host).length + ((stepEvents m w).filter Event.host).length →
      terminatesBy env.unordered (m.hostDone + i) = false) :
    UsedApart (stepEvents m x) (stepEvents m w) ∧
      ∃ y y', Side (AlikeOwing (shares (stepEvents m x) (stepEvents m w))) c env a m x w y' ∧
        Side (AlikeOwing (shares (stepEvents m x) (stepEvents m w))) c env b m w x y ∧
        AlikeBut (AlikeOwing (shares (stepEvents m x) (stepEvents m w))) y y' := by
  obtain ⟨besideA, useA⟩ := beside_of (n := w) reach hb (.inl ⟨rfl, rfl⟩) ha liveA
    (DrainedLabel.mayExchange_iff.mp may.symm).1
  obtain ⟨besideB, useB⟩ := beside_of (n := x) reach ha (.inl ⟨rfl, rfl⟩) hb liveB
    (DrainedLabel.mayExchange_iff.mp may).1
  obtain ⟨y', A⟩ := carry frame premises besideA useA (O := shares (stepEvents m x) (stepEvents m w))
    (fun _ h => shares_iff.mpr h) fun i hi => by
      rw [turn i (by omega), hostDone_step reach hb, Nat.add_assoc,
        turn (((stepEvents m w).filter Event.host).length + i) (by omega)]
  obtain ⟨y, B⟩ := carry frame premises besideB useB (O := shares (stepEvents m x) (stepEvents m w))
    (fun _ h => shares_iff.mpr h.symm) fun i hi => by
      rw [turn i (by omega), hostDone_step reach ha, Nat.add_assoc,
        turn (((stepEvents m x).filter Event.host).length + i) (by omega)]
  exact ⟨useA, y, y', A, B, closes stay A B (fun _ _ h => h.map (strip _) fun _ => rfl)
    (fun _ _ h => Eq.symm h) besideA.ne besideA.apart besideA.births (fun o ob look => either_order A B useA o ob look) besideA.spares besideB.spares⟩

/-- An object both of two steps use has a handle after either of them. -/
theorem counted_after (premises : HandlePremises c env) {E : Option (Strand P) → Option (Strand P) → Prop}
    (A : Side E c env a m x w y) (liveA : a ≠ .terminate) {l : List Event} (use : UsedApart (stepEvents m x) l)
    {o : ObjId} (both : Both (stepEvents m x) l o) : 0 < w.outstanding o := by
  obtain ⟨e, he, v, k⟩ := use_alike A.events.symm both.1
  exact HandleRoom.uses_here premises A.reachN A.stepN liveA (lives_alike A.events (use.lives both)) he k

/-- A step ends the last handles of the same shared objects before the other as
after it, where each object both use has a handle after both. -/
theorem last_beside {E E' : Option (Strand P) → Option (Strand P) → Prop} {y' : Machine P}
    (premises : CleanupPremises c env) (A : Side E c env a m x w y') (B : Side E' c env b m w x y)
    (liveA : a ≠ .terminate) (same : ∀ o, y.obj? o = y'.obj? o) (use : UsedApart (stepEvents m x) (stepEvents m w))
    (pos : ∀ o, Both (stepEvents m x) (stepEvents m w) o → ∀ ob, y.obj? o = some ob → ob.kind = .shared →
      0 < ob.handles) : lastSharedEnds x y = lastSharedEnds m w := by
  refine last_same B.events fun o ⟨e, he, k⟩ => ?_
  by_cases both : Both (stepEvents m x) (stepEvents m w) o
  · rw [any_false (pos o both), any_false fun ob look _ => ?_]
    have := counted_after premises.handles A liveA use both
    rwa [outstanding_some look] at this
  · rw [same o]
    refine any_same (IndependentReads.recordKept A.reachN A.stepN fun e' he' v k' => both ?_).1
    exact ⟨use_alike A.events ⟨e', he', v, k'⟩, e, he, false, by rw [k]; rfl⟩

theorem kind_after (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m a = some x) {o : ObjId}
    {ob : Obj} (look : m.obj? o = some ob) : ∃ ob', x.obj? o = some ob' ∧ ob'.kind = ob.kind := by
  refine ⟨_, ((frameFromEvents C P c env m x a reach step).1 o ob look).1, ?_⟩
  have fold : ∀ (es : List Event) (ob : Obj), (es.foldl (Obj.after o) ob).kind = ob.kind := by
    intro es
    induction es with
    | nil => exact fun _ => rfl
    | cons e es ih => exact fun ob => (ih _).trans (after_parts o e ob).1
  exact fold _ ob

/-- The second of two steps in a row is taken before the first, up to who owes
the ends of life. -/
theorem taken_before (frame : FrameRepeatsRecounted) (premises : CleanupPremises c env)
    (reach : Reaches c env.unordered (Machine.start c) m) (ha : stepAt c env.unordered m a = some x)
    (hb : stepAt c env.unordered x b = some y) (liveB : b ≠ .terminate)
    (may : (drainedLabelOf m x a).MayPass (drainedLabelOf x y b)) :
    ∃ w, Side (AlikeOwing fun _ => true) c env b x y m w := by
  obtain ⟨beside, use⟩ := beside_of (n := m) reach ha (.inr ⟨rfl, rfl⟩) hb liveB may
  refine carry frame premises.handles beside use (fun _ _ => rfl) fun i hi => ?_
  have later := IndependentReads.hostOpen (reach.tail ha) hb liveB hi
  rw [later]
  exact IndependentReads.terminates_mono (by rw [hostDone_step reach ha]; omega) later

/-- `DrainedStepsExchange` of steps of machines an execution reaches. -/
theorem exchange (frame : FrameRepeatsRecounted) (stay : EventsStayWithTheirStrand) (premises : CleanupPremises c env)
    (reach : Reaches c env.unordered (Machine.start c) m) (ha : stepAt c env.unordered m a = some x)
    (hb : stepAt c env.unordered x b = some y) (liveA : a ≠ .terminate) (liveB : b ≠ .terminate)
    (may : (drainedLabelOf m x a).MayExchange (drainedLabelOf x y b)) :
    ∃ w y', stepAt c env.unordered m b = some w ∧ stepAt c env.unordered w a = some y' ∧
      (drainedLabelOf m w b).Alike (drainedLabelOf x y b) ∧ (drainedLabelOf w y' a).Alike (drainedLabelOf m x a) ∧
      w.ended = y.ended ∧ y.SameButOwners y' := by
  have reachX := reach.tail ha
  obtain ⟨w, S⟩ := taken_before frame premises reach ha hb liveB (DrainedLabel.mayExchange_iff.mp may).1
  have may' : (⟨stepLabelOf m x a, lastSharedEnds m x⟩ : DrainedLabel).MayExchange
      ⟨stepLabelOf m w b, lastSharedEnds x y⟩ := DrainedLabel.MayExchange.congr
    (x := drainedLabelOf m x a) (y := drainedLabelOf x y b) (.refl _) ⟨S.label.symm, rfl⟩ may
  have hosts := hosts_alike S.events
  obtain ⟨use, y₂, y', A, B, al⟩ := square frame stay premises.handles reach ha S.stepN liveA liveB may' fun i hi => by
    by_cases first : i < ((stepEvents m x).filter Event.host).length
    · exact IndependentReads.hostOpen reach ha liveA first
    · have := IndependentReads.hostOpen reachX hb liveB
        (i := i - ((stepEvents m x).filter Event.host).length) (by omega)
      rw [hostDone_step reach ha, Nat.add_assoc, Nat.add_sub_cancel' (Nat.le_of_not_lt first)] at this
      exact this
  obtain rfl : y = y₂ := Option.some.inj (hb.symm.trans B.stepN)
  have pos : ∀ o, Both (stepEvents m x) (stepEvents m w) o → ∀ ob, y.obj? o = some ob → ob.kind = .shared →
      0 < ob.handles := by
    intro o both ob look shared
    have hereX := counted_after premises.handles B liveB use.symm both.symm
    have after := HandleRoom.count_after reachX hb hereX fun ends => by
      rw [outstanding_some look]
      obtain ⟨⟨e, he, v, k⟩, _⟩ := both
      obtain ⟨e', he', k'⟩ := ends_pos.mp ends
      exact left_one (may.1.2.2.1 e he e' he' o v false k (by rw [k']; rfl)).2.2 ends look shared
    rwa [outstanding_some look] at after
  have lastB := last_beside premises A B liveA al.objects use pos
  have lastA := last_beside premises B A liveB (fun o => (al.objects o).symm) use.symm
    fun o both ob look => pos o both.symm ob ((al.objects o).trans look)
  exact ⟨w, y', S.stepN, A.stepN, ⟨S.label, lastB.symm⟩, ⟨A.label, lastA⟩, S.ended,
    sameOwners premises (reachX.tail hb) (A.reachN.tail A.stepN) al
      fun o ob hO look shared => pos o (shares_iff.mp hO) ob look shared⟩

/-- The first half of `DrainedStepsPass`, of steps of machines an execution
reaches. -/
theorem before (frame : FrameRepeatsRecounted) (stay : EventsStayWithTheirStrand) (premises : CleanupPremises c env)
    (reach : Reaches c env.unordered (Machine.start c) m) (ha : stepAt c env.unordered m a = some x)
    (hb : stepAt c env.unordered x b = some y) (liveA : a ≠ .terminate) (liveB : b ≠ .terminate)
    (may : (drainedLabelOf m x a).MayPass (drainedLabelOf x y b)) :
    ∃ w, stepAt c env.unordered m b = some w ∧ (drainedLabelOf m w b).Alike (drainedLabelOf x y b) ∧
      w.ended = y.ended := by
  by_cases ends : ∃ o, 0 < stepEnds x y o
  · obtain ⟨o, ends⟩ := ends
    obtain ⟨w, _, step, _, label, _, ended, _⟩ := exchange frame stay premises reach ha hb liveA liveB
      (DrainedLabel.mayExchange_iff.mpr ⟨may, HandleRoom.ends_calm (reach.tail ha) hb liveB ends⟩)
    exact ⟨w, step, label, ended⟩
  · obtain ⟨w, S⟩ := taken_before frame premises reach ha hb liveB may
    exact ⟨w, S.stepN, ⟨S.label, last_same S.events fun o h => absurd ⟨o, ends_pos.mpr h⟩ ends⟩, S.ended⟩

/-- The second half of `DrainedStepsPass`, of steps of machines an execution
reaches. -/
theorem after (frame : FrameRepeatsRecounted) (stay : EventsStayWithTheirStrand) (premises : CleanupPremises c env)
    (reach : Reaches c env.unordered (Machine.start c) m) (ha : stepAt c env.unordered m a = some x)
    (hb : stepAt c env.unordered m b = some w) (liveA : a ≠ .terminate) (liveB : b ≠ .terminate)
    (may : (drainedLabelOf m x a).MayPass (drainedLabelOf m w b))
    (turn : ∀ i, i < ((stepEvents m x).filter Event.host).length + ((stepEvents m w).filter Event.host).length →
      terminatesBy env.unordered (m.hostDone + i) = false)
    (leaves : ∀ o ob, m.obj? o = some ob → ob.kind = .shared → 0 < stepEnds m x o → 0 < stepEnds m w o →
      stepEnds m x o + stepEnds m w o < ob.handles) :
    ∃ y, stepAt c env.unordered x b = some y ∧ (drainedLabelOf x y b).Alike (drainedLabelOf m w b) ∧
      y.ended = w.ended := by
  have reachX := reach.tail ha
  by_cases ends : ∃ o, 0 < stepEnds m w o
  · obtain ⟨_, ends⟩ := ends
    obtain ⟨use, y, y', A, B, al⟩ := square frame stay premises.handles reach ha hb liveA liveB
      (DrainedLabel.mayExchange_iff.mpr ⟨may, HandleRoom.ends_calm reach hb liveB ends⟩) turn
    refine ⟨y, B.stepN, ⟨B.label, last_beside premises A B liveA al.objects use ?_⟩, B.ended⟩
    intro o both ob look shared
    have mine := use.lives both
    have theirs := use.symm.lives both.symm
    have theirs' : HandleRoom.Lives x y o := lives_alike B.events theirs
    have hereX := counted_after premises.handles B liveB use.symm both.symm
    have hereW := counted_after premises.handles A liveA use both
    have endsB := ends_alike B.events o
    suffices after : 0 < y.outstanding o by rwa [outstanding_some look] at after
    refine HandleRoom.count_after reachX B.stepN hereX fun eb => ?_
    have ownB := HandleRoom.ends_own reachX B.stepN liveB theirs' eb
    have ownW := HandleRoom.ends_own reach hb liveB theirs (by omega)
    obtain ⟨obm, lookM⟩ : ∃ obm, m.obj? o = some obm := by
      cases lookM : m.obj? o with
      | none => simp [Machine.outstanding, lookM] at ownW; omega
      | some obm => exact ⟨obm, rfl⟩
    have countM := outstanding_some lookM
    by_cases ea : 0 < stepEnds m x o
    · have ownA := HandleRoom.ends_own reach ha liveA mine ea
      obtain ⟨obx, lookX, kindX⟩ := kind_after reach ha lookM
      obtain ⟨oby, lookY, kindY⟩ := kind_after reachX B.stepN lookX
      obtain rfl := Option.some.inj (look.symm.trans lookY)
      have := leaves o obm lookM (kindX.symm.trans (kindY.symm.trans shared)) ea (by omega)
      omega
    · obtain ⟨obx, lookX, _, balance⟩ := (Guards.stepLog reach ha).2.2 o obm lookM
      have none : ((stepEvents m x).map (·.kind)).countP (Guards.ends o) = stepEnds m x o := HandleRoom.ends_countP
      have countX := outstanding_some lookX
      omega
  · obtain ⟨beside, use⟩ := beside_of (n := x) reach ha (.inl ⟨rfl, rfl⟩) hb liveB may
    obtain ⟨y, S⟩ := carry frame premises.handles beside use (O := fun _ => true) (fun _ _ => rfl) fun i hi => by
      rw [turn i (by omega), hostDone_step reach ha, Nat.add_assoc,
        turn (((stepEvents m x).filter Event.host).length + i) (by omega)]
    exact ⟨y, S.stepN, ⟨S.label, last_same S.events fun o h => absurd ⟨o, ends_pos.mpr h⟩ ends⟩, S.ended⟩

end

end Kernel.DrainedSquare
