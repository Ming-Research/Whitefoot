module

public import Whitefoot.ConcurrencyProof.CleanupBeside
public import Whitefoot.ConcurrencyProof.CleanupSettle
public import Whitefoot.ConcurrencyProof.CleanupsAfterStep
public import Whitefoot.ConcurrencyProof.CleanupsDone
public import Whitefoot.ConcurrencyProof.DrainedSquare
public import Whitefoot.ConcurrencyProof.HostWaits
public import Whitefoot.ConcurrencyProof.StepReadings

/-!
# A step before or after the cleanups

`stepBesideCleanup` proves `StepBesideCleanup`. Machine `n` is a reached
machine `m` with some of its owed cleanups done (`CleanupsDone.Total`), and a
source whose next step is no cleanup steps at both, to `n'` and `m'`
(`Both`). The one comparison of the two steps (`MoreHandles.Fewer.step`) says
that `n'` lacks of `m'` what `n` lacks of `m`. The cleanups that lead from the
view of `m` to that of `n` lead from the view of `m'` to one that differs from
it in the same way (`CleanupsAfterStep.follow`), which is the view of `n'`
(`Both.viewed`). So the drains of `m'` and `n'` end two paths of cleanups from
one view, in one view (`CleanupOrder.View.commuting`), whichever strand owes
each cleanup. `cleanupProjects` follows, by `CleanupParts.projects`.
-/

@[expose] public section


namespace Kernel
namespace CleanupThenStep

open CleanupOrder CleanupReached CleanedMachines CleanupsDone StepReadings

variable {C P : Type} {a m n m' n' : Machine P} {o : ObjId} {E : ObjId → Bool} {g : MoreHandles.Gone}
  {T V : Array Event}

/-! ## What two compared machines hold -/

theorem find_gone {G : Root → Bool} {r : Root} (h : G r = true) : ∀ l : List (Root × Held),
    (l.filter fun x => G x.1).find? (·.1 == r) = l.find? (·.1 == r)
  | [] => rfl
  | x :: l => by
    by_cases e : x.1 = r
    · rw [List.filter_cons_of_pos (by rw [e]; exact h), List.find?_cons_of_pos (by simp [e]),
        List.find?_cons_of_pos (by simp [e])]
    · rw [List.find?_cons_of_neg (l := l) (by simp [e]), ← find_gone h l]
      by_cases gone : G x.1 = true
      · rw [List.filter_cons_of_pos (p := fun x : Root × Held => G x.1) gone, List.find?_cons_of_neg (by simp [e])]
      · rw [List.filter_cons_of_neg (p := fun x : Root × Held => G x.1) gone]

/-- Two stores that agree at the gone roots hold the same at each. -/
theorem root?_kept {G : Root → Bool} {r : Root} (h : G r = true) {s t : Store}
    (same : MoreHandles.goneRoots G s = MoreHandles.goneRoots G t) : s.root? r = t.root? r := by
  have found : s.roots.find? (·.1 == r) = t.roots.find? (·.1 == r) :=
    (find_gone h s.roots).symm.trans ((congrArg (fun l => l.find? (·.1 == r)) same).trans (find_gone h t.roots))
  exact congrArg (Option.map fun x : Root × Held => x.2) found

theorem count_split (G : Root → Bool) (o : ObjId) : ∀ l : List (Root × Held),
    (l.flatMap fun x => x.2.handleList).count o =
      ((l.filter fun x => !G x.1).flatMap fun x => x.2.handleList).count o +
        ((l.filter fun x => G x.1).flatMap fun x => x.2.handleList).count o
  | [] => rfl
  | x :: l => by
    have ih := count_split G o l
    rw [List.flatMap_cons, List.count_append]
    by_cases gone : G x.1 = true
    · rw [List.filter_cons_of_neg (by simp [gone]), List.filter_cons_of_pos (p := fun x : Root × Held => G x.1) gone,
        List.flatMap_cons, List.count_append]
      omega
    · rw [List.filter_cons_of_pos (by simp [gone]), List.filter_cons_of_neg (p := fun x : Root × Held => G x.1) gone,
        List.flatMap_cons, List.count_append]
      omega

/-- The store of the second machine holds the handles of the first's and those
that are gone. -/
theorem stored_less (h : MoreHandles.Fewer g T V a m)
    (less : g.less o = (g.kept.flatMap fun x => x.2.handleList).count o) :
    (storeHandles m.store).count o = (storeHandles a.store).count o + g.less o := by
  rw [less, ← h.kept, h.store]
  exact count_split g.root o m.store.roots

theorem fewer_shares (h : MoreHandles.Fewer g T V a m) (o : ObjId) :
    (a.obj? o).any (fun ob => ob.kind == .shared) = (m.obj? o).any fun ob => ob.kind == .shared := by
  rcases (h.obj o).out with ⟨ha, hb⟩ | ⟨x, y, ha, hb, l⟩ <;> rw [ha, hb]
  have kind : x.kind = y.kind := l.1
  simp [kind]

/-- A shared object has as many handles at both. -/
theorem fewer_last (h : MoreHandles.Fewer g T V a m) (o : ObjId) :
    (a.obj? o).any (fun ob => ob.kind == .shared && ob.handles == 0) =
      (m.obj? o).any fun ob => ob.kind == .shared && ob.handles == 0 := by
  rcases (h.obj o).out with ⟨ha, hb⟩ | ⟨x, y, ha, hb, l⟩ <;> rw [ha, hb]
  obtain ⟨kind, _, handles, _, _, shared⟩ := l
  by_cases s : y.kind = .shared
  · have zero := (shared s).1
    simp [kind, handles, zero]
  · have no : (y.kind == ObjKind.shared) = false := beq_eq_false_iff_ne.mpr s
    simp [kind, no]

/-! ## What is owed before and after a step -/

theorem owed_out {p : Pending} (h : (view a).owed o = some p) :
    a.unshared o = true ∧ p ∈ owedAll a ∧ a.cleans o p = true := by
  have h : (if a.unshared o = true then (owedAll a).find? (a.cleans o) else none) = some p := h
  split at h
  · rename_i un
    exact ⟨un, List.mem_of_find?_eq_some h, List.find?_some h⟩
  · cases h

section
variable [Code C P] {c : C} {env : Env} {src : StepSource} (sound : Sound a)
  (step : stepAt c env a src = some n) (open_ : src ≠ .terminate) (head : a.sourceCleans src = false)
include sound step open_ head

/-- A step that is no cleanup leaves each cleanup owed. -/
theorem owed_stays (good : n.Cleanable) {p : Pending} (h : (view a).owed o = some p) :
    (view n).owed o = some p := by
  obtain ⟨un, mem, cl⟩ := owed_out h
  have life := (sound.other.step step).life
  obtain ⟨ob, found, _⟩ := unshared_iff.mp un
  have un' : n.unshared o = true := (unshared_kept life found).trans un
  refine owed_first good (StepQueue.stays step sound.frame sound.safe.ids open_ head mem (cleans_entry un cl)) un' ?_
  cases p with
  | drop => exact cl
  | endOfLife => exact cl
  | release q w =>
    have e : a.cleanupObject? q = some o := by simpa [Machine.cleans] using cl
    obtain ⟨ob', hob, dead, zero, place⟩ := ReplayCleanup.cleanup_some e
    have pr := life o
    rw [hob] at pr
    cases hb : n.obj? o with
    | none =>
      rw [hb] at pr
      exact pr.elim
    | some b =>
      rw [hb] at pr
      have pr : b.kind = ob'.kind ∧ (ob'.handles = 0 → b.handles = 0) ∧ (ob'.live = false → b.live = false) ∧
        (b.live = false → ob'.live = false ∨ ob'.handles = 0) := pr
      have clean := ReplayCleanup.cleanup_clean hb (pr.2.2.1 dead) (pr.2.1 zero)
      rw [pr.1, ← place] at clean
      simp [Machine.cleans, clean]

/-- Such a step queues no release of a frozen or one-word object's root. -/
theorem release_back (good : a.Cleanable) {q : Place} {w : Owned → List ObjId} (un : n.unshared o = true)
    (mem : Pending.release q w ∈ owedAll n) (clean : n.cleanupObject? q = some o) :
    (view a).owed o = some (.release q w) := by
  obtain ⟨ob, found, kind⟩ := unshared_iff.mp un
  have root : IsRoot q.root o := unshared_root clean found kind
  have old := StepQueue.brings step sound.safe.ids open_ head root mem
  obtain ⟨clean', un'⟩ := release_cleans sound.other old root
  exact owed_first good old un' (by simp [Machine.cleans, clean'])

end

/-- The end of life of a frozen or one-word object that has lost its last
handle is owed. -/
theorem due_owed (sound : Sound n) (good : n.Cleanable) {ob : Obj} (found : n.obj? o = some ob)
    (kind : ob.kind ≠ .shared) (zero : ob.handles = 0) (live : ob.live = true) :
    (view n).owed o = some (.endOfLife o none) := by
  obtain ⟨t, ht, r, mem⟩ := sound.owed o ⟨ob, found, live, zero⟩
  have un : n.unshared o = true := unshared_iff.mpr ⟨ob, found, kind⟩
  have all : Pending.endOfLife o r ∈ owedAll n := mem_owedAll.mpr ⟨t, ht, mem⟩
  obtain rfl := sound.sole o r all un
  exact owed_first good all un (by simp [Machine.cleans])

theorem obj_is {b c : Obj} {l : Nat} {d : Bool} (kind : c.kind = b.kind) (claims : c.claims = b.claims)
    (handles : b.handles = c.handles + l) (ended : c.ended = b.ended + l) (live : c.live = (b.live && !d)) :
    c = CleanupsAfterStep.cut l d b := by
  obtain ⟨k₁, h₁, e₁, l₁, c₁⟩ := b
  obtain ⟨k₂, h₂, e₂, l₂, c₂⟩ := c
  dsimp only at kind claims handles ended live
  subst kind claims handles ended live
  simp [CleanupsAfterStep.cut, less]

/-- A strand's own record is what the comparison reads of it. -/
theorem own_strip (names : Names E a) (sound : Sound a) (entry : g.entry = cleansUp E) (s : StrandId) :
    (a.strand? s).map a.ownRecord = (a.strand? s).map (MoreHandles.strip g) := by
  cases found : a.strand? s with
  | none => rfl
  | some t =>
    have queue : (t.pending.filter fun p => !a.cleanupEntry p) = t.pending.filter fun p => !g.entry p :=
      List.filter_congr fun p hp => by
        rw [entry, entry_is sound.other names (mem_owedAll.mpr ⟨t, List.mem_of_find?_eq_some found, hp⟩)]
    exact congrArg (fun l => some ({ t with steps := 0, windows := [], pending := l } : Strand P)) queue

/-! ## A step at both machines -/

/-- Source `src` takes `m` to `m'` and, some cleanups of `m` done in `n`, `n`
to `n'`; the machines before and after compare alike. -/
structure Both [Code C P] (c : C) (env : Env) (src : StepSource) (E : ObjId → Bool) (g : MoreHandles.Gone)
    (m n m' n' : Machine P) : Prop where
  total : Total E m n g
  after : MoreHandles.Fewer g n.trace m.trace n' m'
  stepM : stepAt c env m src = some m'
  stepN : stepAt c env n src = some n'
  open_ : src ≠ .terminate
  headM : m.sourceCleans src = false
  headN : n.sourceCleans src = false
  soundM : Sound m
  goodM : m.Cleanable
  soundM' : Sound m'
  goodM' : m'.Cleanable
  names : Names E m'
  rooted : ∀ t ∈ n.strands, Rooted n.trace t

namespace Both

variable [Code C P] {c : C} {env : Env} {src : StepSource} (b : Both c env src E g m n m' n')
  {w : CleanupOrder.View}
include b

theorem soundN' : Sound n' := b.total.sound.step b.open_ b.stepN

/-- The step gives an object that was no handle that the cleanups took, and
leaves the roots they released. -/
theorem kept : CleanupsAfterStep.Kept (view m) (view m') (view n) where
  some_ := by
    intro x a h
    have h : m.obj? x = some a := h
    have p := (b.soundM.other.step b.stepM).life x
    rw [h] at p
    cases hb : m'.obj? x with
    | none =>
      rw [hb] at p
      exact p.elim
    | some b' =>
      rw [hb] at p
      have kind : b'.kind = a.kind := p.1
      exact ⟨b', hb, kind⟩
  walk := fun x a h => walk_kept b.soundM b.stepM h
  zero := by
    intro x a b' k ha hb hk zero
    have ha : m.obj? x = some a := ha
    have hb : m'.obj? x = some b' := hb
    have hk : n.obj? x = some k := hk
    have one := b.total.fewer.obj x
    have two := b.after.obj x
    have p := (b.total.sound.other.step b.stepN).life x
    rw [ha, hk] at one
    rw [hb] at two
    rw [hk] at p
    cases hn : n'.obj? x with
    | none =>
      rw [hn] at p
      exact p.elim
    | some k' =>
      rw [hn] at p two
      have h₁ : a.handles = k.handles + g.less x := one.2.2.1
      have h₂ : b'.handles = k'.handles + g.less x := two.2.2.1
      have h₃ : k'.handles = 0 := p.2.1 zero
      omega
  root := by
    intro r h hr gone
    have hr : m.store.root? r = some h := hr
    have gone : n.store.root? r = none := gone
    have out : g.root r = true := by
      cases e : g.root r with
      | true => rfl
      | false =>
        rw [b.total.fewer.store, MoreHandles.root?_without _ e, hr] at gone
        cases gone
    exact (root?_kept out (b.after.kept.trans b.total.fewer.kept.symm)).trans hr

theorem start : CleanupsAfterStep.Beside (view m) (view m') (view m) (view m') := by
  refine .start (goodView b.goodM') (fun o p h => owed_stays b.soundM b.stepM b.open_ b.headM b.goodM' h)
    (fun o p k h => ?_) fun o ob h k z l none_ => ?_
  · obtain ⟨un, mem, cl⟩ := owed_out h
    exact release_back b.soundM b.stepM b.open_ b.headM b.goodM un mem (by simpa [Machine.cleans] using cl)
  · rw [due_owed b.soundM' b.goodM' h k z l] at none_
    cases none_

section
variable (B : CleanupsAfterStep.Beside (view m) (view m') (view n) w)
include B

theorem objs (y : ObjId) : n'.obj? y = w.obj y := by
  obtain ⟨l, d, hv, hw, fresh⟩ := B.obj y
  have hv : n.obj? y = (m.obj? y).map (CleanupsAfterStep.cut l d) := hv
  have hw : w.obj y = (m'.obj? y).map (CleanupsAfterStep.cut l d) := hw
  have fresh : m.obj? y = none → l = 0 ∧ d = false := fresh
  have one := b.total.fewer.obj y
  have two := b.after.obj y
  rw [hw]
  cases hm : m.obj? y with
  | none =>
    obtain ⟨rfl, rfl⟩ := fresh hm
    have unborn : MoreHandles.Unborn g y := Classical.byContradiction fun no => by
      obtain ⟨_, found, _⟩ := unshared_iff.mp (b.total.born y no)
      cases hm.symm.trans found
    cases hb : m'.obj? y with
    | none =>
      rw [hb] at two
      cases hn : n'.obj? y with
      | none => rfl
      | some k =>
        rw [hn] at two
        exact two.elim
    | some b' =>
      rw [hb] at two
      cases hn : n'.obj? y with
      | none =>
        rw [hn] at two
        exact two.elim
      | some k =>
        rw [hn] at two
        obtain ⟨kind, claims, handles, ended, live, _⟩ := two
        rw [unborn.1] at handles ended
        rw [unborn.2.1] at live
        exact congrArg some (obj_is kind claims handles ended live)
  | some a =>
    rw [hm] at hv one
    have hv : n.obj? y = some (CleanupsAfterStep.cut l d a) := hv
    rw [hv] at one
    obtain ⟨_, _, _, ended, live, _⟩ := one
    have ended : a.ended + l = a.ended + g.less y := ended
    have lives : (a.live && !d) = (a.live && !g.dead y) := live
    obtain rfl : l = g.less y := by omega
    have p := (b.soundM.other.step b.stepM).life y
    rw [hm] at p
    cases hb : m'.obj? y with
    | none =>
      rw [hb] at p
      exact p.elim
    | some b' =>
      rw [hb] at p two
      have p : b'.kind = a.kind ∧ (a.handles = 0 → b'.handles = 0) ∧ (a.live = false → b'.live = false) ∧
        (b'.live = false → a.live = false ∨ a.handles = 0) := p
      cases hn : n'.obj? y with
      | none =>
        rw [hn] at two
        exact two.elim
      | some k =>
        rw [hn] at two
        obtain ⟨kind, claims, handles, ended', live', _⟩ := two
        refine congrArg some (obj_is kind claims handles ended' ?_)
        rw [live']
        cases alive : b'.live with
        | false => rfl
        | true =>
          have was : a.live = true := by
            cases e : a.live with
            | true => rfl
            | false =>
              have no := p.2.2.1 e
              rw [alive] at no
              cases no
          rw [was] at lives
          exact lives.symm

theorem roots (r : Root) : n'.store.root? r = w.root r := by
  rcases B.root r with ⟨hv, hw⟩ | ⟨hv, hw, was⟩
  · have hv : n.store.root? r = m.store.root? r := hv
    have hw : w.root r = m'.store.root? r := hw
    rw [hw]
    cases e : g.root r with
    | false => rw [b.after.store, MoreHandles.root?_without _ e]
    | true =>
      have gone : m.store.root? r = none := by
        rw [← hv, b.total.fewer.store, MoreHandles.root?_gone _ e]
      have same := root?_kept e (b.after.kept.trans b.total.fewer.kept.symm)
      rw [same, gone, b.after.store, MoreHandles.root?_gone _ e]
  · have hv : n.store.root? r = none := hv
    have was : m.store.root? r ≠ none := was
    rw [hw]
    cases e : g.root r with
    | false =>
      rw [b.total.fewer.store, MoreHandles.root?_without _ e] at hv
      exact absurd hv was
    | true => rw [b.after.store, MoreHandles.root?_gone _ e]

theorem walked (y : ObjId) : n'.walk? y = w.walk y := by
  rw [(B.walks y).2]
  exact b.after.view fun k => k.walk? y

/-- The machine after the later step is one the cleanups can be done of. -/
theorem good : n'.Cleanable := by
  have sound := b.soundN'
  have objs := b.objs B
  have roots := b.roots B
  have distinct : n'.Distinct :=
    { roots := sound.safe.1.1, acts := sound.safe.1.2, objects := sound.safe.objectKeys, strands := sound.safe.ids }
  have inv : CleanupReached.Inv n' := by
    have inv : CleanupReached.Inv n := ⟨b.rooted, b.total.good.done⟩
    have step := b.stepN
    have open_ := b.open_
    cases src with
    | strand s => exact inv.strand b.total.sound.safe.ids b.total.good.recorded step
    | host s => exact inv.host step
    | terminate => exact absurd rfl open_
  have live : StoredHandlesLive n' := by
    intro x hx y hy
    obtain ⟨ob, found, alive⟩ := B.good.live x.1 x.2
      ((roots x.1).symm.trans (Store.root?_of_mem distinct.roots hx)) y hy
    exact ⟨ob, (objs y).trans found, alive⟩
  have objects : ∀ (o : ObjId) (ob : Obj), n'.obj? o = some ob → ob.kind ≠ .shared → ob.live = true →
      ∃ walk v, n'.walk? o = some walk ∧ n'.store.root? (ob.kind.root o) = some (.owned v) ∧
        (walk v).Perm v.handles := by
    intro o ob found kind alive
    obtain ⟨walk, v, walks, root, perm⟩ := B.good.objects o ob ((objs o).symm.trans found) kind alive
    exact ⟨walk, v, (b.walked B o).trans walks, (roots _).trans root, perm⟩
  refine cleanable_of inv sound.safe sound.other.owes distinct (fun o ob found alive => ?_) (fun r h found root => ?_)
    ⟨live, objects, fun t ht p hp entry => ?_⟩ sound.frame.record
  · -- The handles counted.
    have two := b.after.obj o
    rw [found] at two
    cases hm : m'.obj? o with
    | none =>
      rw [hm] at two
      exact two.elim
    | some b' =>
      rw [hm] at two
      have handles : b'.handles = ob.handles + g.less o := two.2.2.1
      have lives : ob.live = (b'.live && !g.dead o) := two.2.2.2.2.1
      have alive' : b'.live = true := by
        rw [alive] at lives
        cases e : b'.live with
        | true => rfl
        | false =>
          rw [e] at lives
          cases lives
      have counted := b.goodM'.counted o b' hm alive'
      have held := stored_less b.after (b.total.less o)
      show (storeHandles n'.store).count o ≤ ob.handles
      omega
  · -- No shared handle inside a frozen or one-word object.
    have out : g.root r = false := by
      cases e : g.root r with
      | false => rfl
      | true =>
        rw [b.after.store, MoreHandles.root?_gone _ e] at found
        cases found
    rw [b.after.store, MoreHandles.root?_without _ out] at found
    have no := b.goodM'.noShared r h found root
    unfold Machine.holdsShared at no ⊢
    refine List.any_eq_false.mpr fun y hy => ?_
    have no := List.any_eq_false.mp no y hy
    rw [fewer_shares b.after y]
    exact no
  · -- What the owed cleanups own.
    refine ⟨live, ?_⟩
    have all : p ∈ owedAll n' := mem_owedAll.mpr ⟨t, ht, hp⟩
    cases p with
    | drop => trivial
    | endOfLife o d =>
      have un : n'.unshared o = true := entry
      obtain ⟨ob, found, zero, alive⟩ := sound.due all
      obtain ⟨ob', found', kind⟩ := unshared_iff.mp un
      obtain rfl := Option.some.inj (found.symm.trans found')
      obtain ⟨walk, v, walks, root, _⟩ := objects o ob found kind alive
      exact ⟨sound.sole o d all un, ob, walk, found, alive, zero, walks, by rw [root]; simp⟩
    | release q k =>
      obtain ⟨o, un, cl⟩ := entry_cleans entry
      have clean : n'.cleanupObject? q = some o := by simpa [Machine.cleans] using cl
      have old := release_back b.total.sound b.stepN b.open_ b.headN b.total.good un all clean
      have owes := B.owed o _ old
      rcases B.good.owed o _ owes with ⟨ob, _, at'⟩ | ⟨ob, walk, h, at'⟩
      · cases owes.symm.trans at'.owed
      · have same := Option.some.inj (owes.symm.trans at'.owed)
        injection same with place same
        subst place same
        have root : n'.store.root? (ob.kind.root o) = some h := (roots _).trans at'.root
        refine ⟨fun u hu => ?_, fun _ _ _ _ _ no => ?_⟩
        · have same : some h = some (.owned u) := root.symm.trans hu
          obtain rfl := Option.some.inj same
          exact at'.perm
        · have no : n'.store.root? (ob.kind.root o) = none := no
          rw [no] at root
          cases root

omit B in
theorem events : ∃ es es' : List Event, m'.trace.toList = m.trace.toList ++ es ∧
    n'.trace.toList = n.trace.toList ++ es' ∧ EventsAlike es es' := by
  obtain ⟨es, es', hn, hm, same⟩ := b.after.trace
  exact ⟨es'.toList, es.toList, by rw [hm, Array.toList_append], by rw [hn, Array.toList_append],
    eventsAlike_iff.mpr (congrArg (List.map Event.shape) same.symm)⟩

/-- What the cleanups lead to from the machine after the earlier step is the
view of the machine after the later one. -/
theorem viewed : w = view n' := by
  have good := b.good B
  have objs := b.objs B
  refine CleanupOrder.View.same (fun r => (b.roots B r).symm) (fun y => (objs y).symm)
    (fun y => (b.walked B y).symm) (fun y => ?_) fun k => ?_
  · cases owes : w.owed y with
    | none =>
      cases new : (view n').owed y with
      | none => rfl
      | some p =>
        obtain ⟨un, mem, cl⟩ := owed_out new
        rcases (goodView good).owed y p new with ⟨ob, _, at'⟩ | ⟨ob, walk, _, at'⟩
        · have found : n'.obj? y = some ob := at'.obj
          exact absurd owes (B.due y ob ((objs y).symm.trans found) at'.kind at'.zero at'.live)
        · obtain rfl := Option.some.inj (new.symm.trans at'.owed)
          have old := release_back b.total.sound b.stepN b.open_ b.headN b.total.good un mem
            (by simpa [Machine.cleans] using cl)
          rw [B.owed y _ old] at owes
          cases owes
    | some p =>
      rcases B.good.owed y p owes with ⟨ob, _, at'⟩ | ⟨ob, walk, _, at'⟩
      · rw [due_owed b.soundN' good ((objs y).trans at'.obj) at'.kind at'.zero at'.live, ← owes, at'.owed]
      · obtain rfl := Option.some.inj (owes.symm.trans at'.owed)
        exact (owed_stays b.total.sound b.stepN b.open_ b.headN good (B.release y _ _ owes)).symm
  · obtain ⟨es, es', hm, hn, _⟩ := b.events
    have one : (view m').seen k = (view m).seen k :=
      (after_events b.soundM.frame.record b.soundM.other b.goodM.lives b.stepM b.open_ b.headM hm).2 k
    have two : (view n').seen k = (view n).seen k :=
      (after_events b.total.sound.frame.record b.total.sound.other b.total.good.lives b.stepN b.open_ b.headN hn).2 k
    have sum := B.seen k
    omega

end

theorem same : m'.SameBesideCleanup n' := by
  have h := b.after
  refine ⟨fun x => ?_, fun r => ?_, fun s => ?_, fun y => (h.counts y).symm, fun x => ?_,
    (h.view fun k => k.record).symm, (h.view fun k => k.ended).symm, (h.view fun k => k.shared).symm,
    (h.view fun k => k.hostDone).symm, (h.view fun k => k.ends).symm, fun s => ?_⟩
  · rw [h.store]
    exact Iff.rfl
  · rw [show n'.endedBindings = m'.endedBindings from h.view fun k => k.endedBindings]
  · rw [own_strip b.names b.soundM' b.total.entry, own_strip (fewer_names h b.names) b.soundN' b.total.entry]
    exact (h.look s).symm
  · rw [show n'.members = m'.members from h.view fun k => k.members]
  · obtain ⟨es, es', hm, hn, alike⟩ := b.events
    rw [(after_events b.soundM.frame.record b.soundM.other b.goodM.lives b.stepM b.open_ b.headM hm).1 s,
      (after_events b.total.sound.frame.record b.total.sound.other b.total.good.lives b.stepN b.open_ b.headN hn).1 s]
    exact FrameReads.alike_append (b.total.same.events s) (eventsAlike_iff.mpr (by
      rw [shapes, shapes, unrecorded_unrecorded, unrecorded_unrecorded]
      exact eventsAlike_iff.mp (alike.source (.strand s))))

/-- The cleanups can be done of the machine after the later step. -/
theorem cleanable : n'.Cleanable := by
  obtain ⟨os, path⟩ := b.total.path
  obtain ⟨w, path', B⟩ := CleanupsAfterStep.follow b.kept path (goodView b.goodM) b.start
  exact b.good B

/-- The machines after both have equivalent drained forms. -/
theorem drained : Machine.AlikeButCleanup m'.drain n'.drain := by
  obtain ⟨os, path⟩ := b.total.path
  obtain ⟨w, path', B⟩ := CleanupsAfterStep.follow b.kept path (goodView b.goodM) b.start
  have viewed := b.viewed B
  subst viewed
  have first := drain_drains b.goodM'
  have second := drain_drains (b.good B)
  obtain ⟨_, steps₁⟩ := first.steps
  obtain ⟨_, steps₂⟩ := second.steps
  have one := (Confluence.finalsAgree CleanupOrder.View.commuting (goodView b.goodM') steps₁
    (path'.append steps₂) (clear_done first.clear) (clear_done second.clear)).1
  exact alike_of (first.same.symm.trans (b.same.trans second.same)) one first.clear second.clear

end Both

/-! ## The labels -/

/-- The activations `Machine.stepActs` names beside those that begin or end,
`stay` saying whether a frame's stays. -/
def actsOf (stay : Frame P → Bool) (pending : List Pending) (mode : Mode P) (frames : List (Frame P)) :
    List ActId :=
  match pending, mode, frames with
  | .drop act :: _, _, _ => [act]
  | [], .joining ids _ _, _ => ids.map fun t => (t, 0)
  | [], .run, f :: _ => if stay f then [] else [f.act]
  | _, _, _ => []

/-- Whether strand `s` runs a frame's activation still at `n`. -/
def stayed (n : Machine P) (s : StrandId) (f : Frame P) : Bool :=
  n.ended.isNone && n.store.acts.contains f.act &&
    match n.strand? s with
    | some x => x.frames.any (·.act == f.act)
    | none => false

theorem stepActs_is {s : StrandId} {x : Strand P} (look : a.strand? s = some x) :
    a.stepActs n s = ((a.store.acts ++ n.store.acts).filter fun act =>
      a.store.acts.contains act != n.store.acts.contains act) ++ actsOf (stayed n s) x.pending x.mode x.frames := by
  unfold Machine.stepActs
  rw [look]
  dsimp only
  generalize x.pending = ps
  generalize x.mode = md
  generalize x.frames = fs
  rcases ps with _ | ⟨p, ps⟩
  · cases md <;> cases fs <;> rfl
  · cases p <;> cases md <;> cases fs <;> rfl

theorem acts_head (stay : Frame P → Bool) (p : Pending) (ps qs : List Pending) (md : Mode P) (fs : List (Frame P)) :
    actsOf stay (p :: ps) md fs = actsOf stay (p :: qs) md fs := by
  cases p <;> cases md <;> cases fs <;> rfl

/-- What a strand's next step tests of a guard, from its store, queue and
mode. -/
def guardOf (t : Store) (pending : List Pending) (mode : Mode P) : Option GuardReads :=
  match pending, mode with
  | [], .atomic o h seen _ =>
    if h.words.length ≤ seen.length then
      some { objects := h.held o, words := h.words,
             reads := match evalTest (h.held o) (h.test (seen.map (·.1))) t [] with
               | .ok (_, reads) => reads
               | .error _ => [] }
    else none
  | _, _ => none

theorem guardReads_is {s : StrandId} {x : Strand P} (look : a.strand? s = some x) :
    a.guardReads s = guardOf a.store x.pending x.mode := by
  unfold Machine.guardReads
  rw [look]
  dsimp only
  generalize x.pending = ps
  generalize x.mode = md
  rcases ps with _ | ⟨p, ps⟩
  · cases md <;> rfl
  · cases md <;> rfl

theorem reads_same {x y : Except String (Bool × List Access)} (h : MoreHandles.TestRes g x y)
    (shown : ∀ v reads, y = .ok (v, reads) → ∀ r ∈ reads, g.root r.place.root = false) :
    (match (generalizing := false) x with
      | .ok (_, reads) => reads
      | .error _ => []) =
    match (generalizing := false) y with
      | .ok (_, reads) => reads
      | .error _ => [] := by
  cases h with
  | ok => rfl
  | error => rfl
  | needs e y names =>
    cases y with
    | error => rfl
    | ok r =>
      obtain ⟨v, reads⟩ := r
      obtain ⟨x, hx, gone⟩ := names v reads rfl
      rw [shown v reads rfl x hx] at gone
      cases gone

namespace Both

variable [Code C P] {c : C} {env : Env} {src : StepSource} (b : Both c env src E g m n m' n')
include b

theorem acts (lined : ∀ x y, n.strand? src.concerns = some x → m.strand? src.concerns = some y →
    MoreHandles.Lined g x y) : n.stepActs n' src.concerns = m.stepActs m' src.concerns := by
  have before : n.store.acts = m.store.acts := by
    rw [b.total.fewer.store]
    rfl
  have after : n'.store.acts = m'.store.acts := by
    rw [b.after.store]
    rfl
  rcases b.total.fewer.lookup src.concerns with ⟨hx, hy⟩ | ⟨y, k, _, ps, hx, hy, _⟩
  · unfold Machine.stepActs
    rw [hx, hy, before, after]
  · have stay : stayed n' src.concerns = stayed m' src.concerns := by
      funext f
      unfold stayed
      rw [show n'.ended = m'.ended from b.after.view fun k => k.ended, after]
      rcases b.after.lookup src.concerns with ⟨hx, hy⟩ | ⟨y, k, _, ps, hx, hy, _⟩
      · rw [hx, hy]
      · rw [hx, hy]
    rw [stepActs_is hx, stepActs_is hy, before, after, stay]
    refine congrArg (List.append _) ?_
    show actsOf _ ps y.mode y.frames = actsOf _ y.pending y.mode y.frames
    rcases lined _ _ hx hy with ⟨px, py⟩ | ⟨p, qs, rs, px, py, _⟩
    · have px : ps = [] := px
      rw [px, py]
    · have px : ps = p :: qs := px
      rw [px, py]
      exact acts_head _ _ _ _ _ _

theorem guards {s : StrandId} (lined : ∀ x y, n.strand? s = some x → m.strand? s = some y →
    MoreHandles.Lined g x y) (clear : MoreHandles.SourceClear c g n m (.strand s)) :
    n.guardReads s = m.guardReads s := by
  rcases b.total.fewer.lookup s with ⟨hx, hy⟩ | ⟨y, k, _, ps, hx, hy, _⟩
  · unfold Machine.guardReads
    rw [hx, hy]
  · rw [guardReads_is hx, guardReads_is hy]
    show guardOf n.store ps y.mode = guardOf m.store y.pending y.mode
    rcases lined _ _ hx hy with ⟨px, py⟩ | ⟨p, qs, rs, px, py, _⟩
    · have px : ps = [] := px
      rw [px, py]
      cases mode : y.mode with
      | atomic o h seen next =>
        have cl : MoreHandles.StrandClear c g n m y := clear y hy
        unfold MoreHandles.StrandClear at cl
        rw [py, mode] at cl
        have cl : MoreHandles.AtomicClear g m o h seen := cl
        unfold guardOf
        dsimp only
        by_cases le : h.words.length ≤ seen.length
        · rw [ite_eq_left le, ite_eq_left le]
          have ans := MoreHandles.test (g := g) (h.held o) (h.test (seen.map (·.1))) m.store []
          rw [← b.total.fewer.store] at ans
          have same := reads_same ans (cl.2 (List.getElem?_eq_none le))
          exact congrArg (fun reads => some ({ objects := h.held o, words := h.words, reads } : GuardReads)) same
        · rw [ite_eq_right le, ite_eq_right le]
      | _ => rfl
    · have px : ps = p :: qs := px
      rw [px, py]
      cases y.mode <;> rfl

/-- The two steps show the same. -/
theorem labels (lined : ∀ x y, n.strand? src.concerns = some x → m.strand? src.concerns = some y →
    MoreHandles.Lined g x y) (clear : MoreHandles.SourceClear c g n m src) :
    (drainedLabelOf n n' src).Alike (drainedLabelOf m m' src) := by
  obtain ⟨es, es', hm, hn, alike⟩ := b.events
  have events : EventsAlike (stepEvents n n') (stepEvents m m') := by
    rw [StepCounts.stepEvents_append hn, StepCounts.stepEvents_append hm]
    exact alike.symm
  refine ⟨⟨rfl, ?_, ?_, fun act => ?_⟩, ?_⟩
  · exact events
  · cases src with
    | strand s => exact b.guards lined clear
    | host s => rfl
    | terminate => rfl
  · show act ∈ n.stepActs n' src.concerns ↔ act ∈ m.stepActs m' src.concerns
    rw [b.acts lined]
  · exact DrainedSquare.last_same events fun o _ => fewer_last b.after o

end Both

/-! ## The statement -/

/-- An object the cleanups or the step may make is none the cleanups done
spoke of. -/
theorem unborn_new (sound : Sound m) (h : Total E m n g) (o : ObjId) (new : ¬ o.2 < (m.counts o.1).creations) :
    MoreHandles.Unborn g o := by
  refine Classical.byContradiction fun no => new ?_
  obtain ⟨ob, found, _⟩ := unshared_iff.mp (h.born o no)
  exact StepReadings.numbered sound found

end CleanupThenStep

open CleanupOrder CleanupReached CleanedMachines CleanupsDone CleanupThenStep in
/-- What `StepBesideCleanup` says of one step, and that the cleanups can be
done of the machine it leads to after them. -/
theorem CleanupThenStep.beside {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource}
    (premises : CleanupPremises c env) (reached : Reaches c env.unordered (Machine.start c) m)
    (chain : m.CleanedReaches n) (idle : m.sourceCleans src = false) (open_ : src ≠ .terminate) :
    (∀ m', stepAt c env.unordered m src = some m' →
      ∃ n', stepAt c env.unordered n src = some n' ∧
        (drainedLabelOf n n' src).Alike (drainedLabelOf m m' src) ∧
        Machine.AlikeButCleanup m'.drain n'.drain ∧ n'.Cleanable) ∧
    ∀ n', stepAt c env.unordered n src = some n' → ∃ m', stepAt c env.unordered m src = some m' := by
  have sound := Sound.reached premises reached
  have good := cleanable_of_reaches premises reached
  have tidy := tidy_reaches reached
  have inv := CleanupReached.inv_reaches reached
  have line : ∀ {E : ObjId → Bool} {g : MoreHandles.Gone}, Names E m → Total E m n g → ∀ s, src = .strand s →
      ∀ x y, n.strand? s = some x → m.strand? s = some y → MoreHandles.Lined g x y := by
    intro E g names h s e x y hx hy
    subst e
    exact h.lined tidy good sound names idle x y hx hy
  constructor
  · intro m' step
    have reached' := reaches_append reached (.step m m' m' src step (.refl m'))
    have life := (sound.other.step step).life
    have names : Names m'.unshared m := fun o ob found => unshared_kept life found
    obtain ⟨⟨g, h⟩, rooted⟩ := total_of sound good names inv.roots chain
    have lined := line names h
    have clear : MoreHandles.SourceClear c g n m src := by
      cases src with
      | terminate => exact absurd rfl open_
      | host s => exact True.intro
      | strand s =>
        refine CleanupBeside.clear premises reached h.fewer ⟨h.zero, fun o => Nat.le_of_eq (h.less o)⟩
          h.good.owned.live h.good.counted (fun y p ps hy owes => ?_) step
        rcases h.fewer.lookup s with ⟨_, none_⟩ | ⟨z, k, _, qs, hx, hz, _⟩
        · cases none_.symm.trans hy
        · rcases lined s rfl _ _ hx hy with ⟨_, e⟩ | ⟨p', _, _, _, e, _, shown, _⟩
          · rw [owes] at e
            cases e
          · rw [owes] at e
            injection e with e _
            rw [e]
            exact shown
    obtain ⟨n', stepN, after⟩ := (h.fewer.step (unborn_new sound h) c env src open_ lined).2 m' step clear
    have headN : n.sourceCleans src = false := by
      cases src with
      | strand s => exact h.idle_after names (lined s rfl)
      | host s => rfl
      | terminate => rfl
    have both : Both c env.unordered src m'.unshared g m n m' n' :=
      { total := h, after := after, stepM := step, stepN := stepN, open_ := open_, headM := idle, headN := headN,
        soundM := sound, goodM := good, soundM' := Sound.reached premises reached',
        goodM' := cleanable_of_reaches premises reached', names := fun _ _ _ => rfl, rooted := rooted }
    refine ⟨n', stepN, both.labels ?_ clear, both.drained, both.cleanable⟩
    cases src with
    | terminate => exact absurd rfl open_
    | strand s => exact lined s rfl
    | host s =>
      -- The strand at the host call owes nothing at either machine.
      intro x y hx hy
      obtain ⟨z, _, _, _, _, _, _, _, here, _, _, _, _, _, _, _, _, mode⟩ := StepQueue.host_shape step
      obtain rfl := Option.some.inj (here.symm.trans hy)
      have mem : z ∈ m.strands := List.mem_of_find?_eq_some here
      have empty : z.pending = [] := HostWaits.waits_reaches reached z mem (by rw [mode]; exact True.intro)
      have still : z ∈ n.strands := h.idle z mem fun p hp => by
        rw [empty] at hp
        cases hp
      have id : z.id = s := StepWalk.found_id here
      have same : x = z := Option.some.inj (hx.symm.trans (by
        have look := strand?_of_nodup h.sound.safe.ids still
        rw [id] at look
        exact look))
      exact .inl ⟨by rw [same]; exact empty, empty⟩
  · intro n' step
    have names : Names m.unshared m := fun _ _ _ => rfl
    obtain ⟨⟨g, h⟩, _⟩ := total_of sound good names inv.roots chain
    obtain ⟨m', stepM, _⟩ := (h.fewer.step (unborn_new sound h) c env src open_ (line names h)).1 n' step
    exact ⟨m', stepM⟩

/-- A step that is no cleanup is taken before the cleanups of any objects
exactly when it is taken after them. -/
theorem stepBesideCleanup : StepBesideCleanup := by
  intro C P _ c env m n src premises reached _ chain idle open_
  obtain ⟨after, before⟩ := CleanupThenStep.beside premises reached chain idle open_
  refine ⟨fun m' step => ?_, before⟩
  obtain ⟨n', stepN, label, drained, _⟩ := after m' step
  exact ⟨n', stepN, label, drained⟩

theorem cleanupProjects : CleanupProjects := CleanupParts.projects cleanupsSettle stepBesideCleanup

end Kernel
