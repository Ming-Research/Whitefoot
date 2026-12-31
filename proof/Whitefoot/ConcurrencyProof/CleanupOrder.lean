module

public import Whitefoot.ConcurrencyProof.CleanupMachines
public import Whitefoot.Confluence
public import Whitefoot.OwnProofs.StrandLocal
public import Whitefoot.SyntaxProof.Select

/-!
# Cleanups in any order

Any order of the cleanups of frozen and one-word objects ends in equivalent
machines (`machinesSettle`, the first half of `CleanupsSettle`), whichever
strands owe them (`Machine.SameButOwners.drained`).

The argument is a confluence. `View` is what a machine shows of its cleanups
without regard to who owes them: what each root holds, each object's record
and walk, the one cleanup step owed of each object, and how often each kind of
event is among the cleanups' events. `View.step` does the owed step of one
object. From a view of a machine the cleanups can be done of (`View.Good`) two
steps of different objects are taken in either order to the same view
(`commuting`): the values two releases consume together hold no more handles
of an object than it counts, and an object of which a cleanup is owed has no
handle left. So all paths that leave nothing owed end in one view
(`Confluence.finalsAgree`).

`cleaned` is the step of the machine: the first owed cleanup of any strand's
queue is defined, is the view's step of that object, and keeps
`Machine.Cleanable` and all that the comparison reads beside the view
(`Machine.SameBesideCleanup`). Each step lowers `View.weight`, twice for an
object that lives and once for an owed release, which bounds the drain.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

@[expose] public section


namespace Kernel

variable {P : Type}

/-! ## Machines that differ in who owes each cleanup -/

/-- A strand's record without its count of steps, the window changes it
carries and the cleanup of frozen and one-word objects it owes. -/
def Machine.ownRecord (m : Machine P) (st : Strand P) : Strand P :=
  { st with steps := 0, windows := [], pending := st.pending.filter fun x => !m.cleanupEntry x }

/-- What the cleanup of frozen and one-word objects leaves as it is: all that
`Machine.AlikeButCleanup` compares but the store, the objects, the cleanup
each strand owes and the events of the cleanup. -/
structure Machine.SameBesideCleanup (m n : Machine P) : Prop where
  acts : ∀ a, a ∈ m.store.acts ↔ a ∈ n.store.acts
  bindingEnds : ∀ r, r ∈ m.endedBindings ↔ r ∈ n.endedBindings
  strands : ∀ s, (m.strand? s).map m.ownRecord = (n.strand? s).map n.ownRecord
  counts : ∀ o, m.counts o = n.counts o
  members : ∀ x, x ∈ m.members ↔ x ∈ n.members
  record : m.record = n.record
  ended : m.ended = n.ended
  shared : m.shared = n.shared
  hostDone : m.hostDone = n.hostDone
  ends : m.ends = n.ends
  events : ∀ s, EventsAlike (m.ownEvents s) (n.ownEvents s)

/-- Two machines hold the same state and owe the same cleanups of frozen and
one-word objects, but which strand owes each, and where in its queue, may
differ, as may which strand did those that are done. -/
structure Machine.SameButOwners (m n : Machine P) : Prop extends Machine.SameBesideCleanup m n where
  store : SameStore m.store n.store
  objects : ∀ o, m.obj? o = n.obj? o
  walks : ∀ o, m.walk? o = n.walk? o
  owed : ∀ x, x ∈ (m.strands.flatMap (·.pending)).filter m.cleanupEntry ↔
    x ∈ (n.strands.flatMap (·.pending)).filter n.cleanupEntry
  cleanups : ∀ k, m.cleanupEvents.count k = n.cleanupEvents.count k

theorem Machine.SameBesideCleanup.refl (m : Machine P) : m.SameBesideCleanup m :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ => EventsAlike.refl _⟩

theorem Machine.SameBesideCleanup.symm {m n : Machine P} (h : m.SameBesideCleanup n) : n.SameBesideCleanup m :=
  ⟨fun a => (h.acts a).symm, fun r => (h.bindingEnds r).symm, fun s => (h.strands s).symm,
    fun o => (h.counts o).symm, fun x => (h.members x).symm, h.record.symm, h.ended.symm, h.shared.symm,
    h.hostDone.symm, h.ends.symm, fun s => (h.events s).symm⟩

theorem Machine.SameBesideCleanup.trans {m n k : Machine P} (h : m.SameBesideCleanup n)
    (g : n.SameBesideCleanup k) : m.SameBesideCleanup k :=
  ⟨fun a => (h.acts a).trans (g.acts a), fun r => (h.bindingEnds r).trans (g.bindingEnds r),
    fun s => (h.strands s).trans (g.strands s), fun o => (h.counts o).trans (g.counts o),
    fun x => (h.members x).trans (g.members x), h.record.trans g.record, h.ended.trans g.ended,
    h.shared.trans g.shared, h.hostDone.trans g.hostDone, h.ends.trans g.ends,
    fun s => (h.events s).trans (g.events s)⟩

namespace CleanupOrder

/-! ## The view of the cleanups -/

/-- An object's record after `k` of its handles end. -/
def less (ob : Obj) (k : Nat) : Obj := { ob with handles := ob.handles - k, ended := ob.ended + k }

theorem less_zero (ob : Obj) : less ob 0 = ob := by
  cases ob
  simp [less]

theorem less_less (ob : Obj) (k l : Nat) : less (less ob k) l = less ob (k + l) := by
  simp [less, Nat.sub_sub, Nat.add_assoc]

/-- The event of the allocations a release frees. -/
def freed : Held → List EvKind
  | .owned v => if v.allocations == 0 then [] else [.free v.allocations]
  | _ => []

/-- The kinds of the events of the release of a place that holds `h`. -/
def releaseEvents (p : Place) (walk : Owned → List ObjId) (h : Held) : List EvKind :=
  .access { kind := .consume, place := p } :: (freed h ++ (ReplayOwed.walked walk h).map .handleEnd)

/-- What a machine shows of its cleanups of frozen and one-word objects,
whichever strand owes each. -/
structure View where
  root : Root → Option Held
  obj : ObjId → Option Obj
  walk : ObjId → Option (Owned → List ObjId)
  /-- The step owed of an object's cleanup. -/
  owed : ObjId → Option Pending
  /-- How often a kind of event is among the events of the cleanups. -/
  seen : EvKind → Nat

theorem View.same {w w' : View} (root : ∀ r, w.root r = w'.root r) (obj : ∀ x, w.obj x = w'.obj x)
    (walk : ∀ x, w.walk x = w'.walk x) (owed : ∀ x, w.owed x = w'.owed x) (seen : ∀ k, w.seen k = w'.seen k) :
    w = w' := by
  cases w
  cases w'
  simp only [View.mk.injEq]
  exact ⟨funext root, funext obj, funext walk, funext owed, funext seen⟩

/-- Ending the handles `os` ends the last handle of `x`. -/
def Lasts (obj : ObjId → Option Obj) (os : List ObjId) (x : ObjId) : Prop :=
  x ∈ os ∧ (obj x).map Obj.handles = some (os.count x)

instance (obj : ObjId → Option Obj) (os : List ObjId) (x : ObjId) : Decidable (Lasts obj os x) :=
  inferInstanceAs (Decidable (_ ∧ _))

namespace View

/-- The view after the end of life of `o`, whose record was `ob`. -/
def afterEnd (w : View) (o : ObjId) (ob : Obj) (walk : Owned → List ObjId) : View where
  root := w.root
  obj x := if x = o then some { ob with live := false } else w.obj x
  walk := w.walk
  owed x := if x = o then some (.release ⟨ob.kind.root o, []⟩ walk) else w.owed x
  seen k := w.seen k + [EvKind.endOfLife o false].count k

/-- The view after the release of the place `p`, which held `h`, as the
cleanup of `o`. -/
def afterRelease (w : View) (o : ObjId) (p : Place) (walk : Owned → List ObjId) (h : Held) : View where
  root r := if r = p.root then none else w.root r
  obj x := (w.obj x).map fun ob => less ob ((ReplayOwed.walked walk h).count x)
  walk := w.walk
  owed x := if x = o then none
    else if Lasts w.obj (ReplayOwed.walked walk h) x then some (.endOfLife x none) else w.owed x
  seen k := w.seen k + (releaseEvents p walk h).count k

/-- The view after the owed step of the cleanup of `o`. -/
def step (w : View) (o : ObjId) : Option View :=
  match w.owed o with
  | some (.endOfLife _ _) => (w.obj o).bind fun ob => (w.walk o).map fun walk => w.afterEnd o ob walk
  | some (.release p walk) => (w.root p.root).map fun h => w.afterRelease o p walk h
  | _ => none

/-- The end of life of `o` is owed, and its cleanup is defined. -/
structure EndOwed (w : View) (o : ObjId) (ob : Obj) (walk : Owned → List ObjId) : Prop where
  owed : w.owed o = some (.endOfLife o none)
  obj : w.obj o = some ob
  zero : ob.handles = 0
  kind : ob.kind ≠ .shared
  live : ob.live = true
  walks : w.walk o = some walk

/-- The release of the root of `o`, which holds `h`, is owed, and its walk
lists the handles of `h`. -/
structure ReleaseOwed (w : View) (o : ObjId) (ob : Obj) (walk : Owned → List ObjId) (h : Held) : Prop where
  owed : w.owed o = some (.release ⟨ob.kind.root o, []⟩ walk)
  obj : w.obj o = some ob
  zero : ob.handles = 0
  kind : ob.kind ≠ .shared
  dead : ob.live = false
  root : w.root (ob.kind.root o) = some h
  perm : (ReplayOwed.walked walk h).Perm h.handleList

/-- What the cleanups rely on, of a view. -/
structure Good (w : View) : Prop where
  counted : ∃ s : Store, HandleCount.Unique s ∧ (∀ r, s.root? r = w.root r) ∧
    ∀ x ob, w.obj x = some ob → ob.live = true → (storeHandles s).count x ≤ ob.handles
  live : ∀ r h, w.root r = some h → ∀ x ∈ h.handleList, ∃ ob, w.obj x = some ob ∧ ob.live = true
  inner : ∀ r h, w.root r = some h → (∃ o, r = .frozen o ∨ r = .word o) →
    ∀ x ∈ h.handleList, ∃ ob, w.obj x = some ob ∧ ob.kind ≠ .shared
  objects : ∀ o ob, w.obj o = some ob → ob.kind ≠ .shared → ob.live = true →
    ∃ walk v, w.walk o = some walk ∧ w.root (ob.kind.root o) = some (.owned v) ∧ (walk v).Perm v.handles
  owed : ∀ o p, w.owed o = some p → (∃ ob walk, w.EndOwed o ob walk) ∨ ∃ ob walk h, w.ReleaseOwed o ob walk h

variable {w w' : View} {a b o : ObjId} {oa ob : Obj} {wa wb : Owned → List ObjId} {h ha hb : Held} {p q : Place}

theorem step_end (e : w.EndOwed o ob wa) : w.step o = some (w.afterEnd o ob wa) := by
  simp only [step, e.owed, e.obj, e.walks, Option.bind_some, Option.map_some]

theorem step_release (e : w.ReleaseOwed o ob wa h) :
    w.step o = some (w.afterRelease o ⟨ob.kind.root o, []⟩ wa h) := by
  simp only [step, e.owed, e.root, Option.map_some]

theorem Good.cases (g : w.Good) (e : w.step o = some w') :
    (∃ ob walk, w.EndOwed o ob walk ∧ w' = w.afterEnd o ob walk) ∨
      ∃ ob walk h, w.ReleaseOwed o ob walk h ∧ w' = w.afterRelease o ⟨ob.kind.root o, []⟩ walk h := by
  cases owes : w.owed o with
  | none => simp [step, owes] at e
  | some x =>
    rcases g.owed o x owes with ⟨ob, walk, at'⟩ | ⟨ob, walk, h, at'⟩
    · rw [step_end at'] at e
      exact .inl ⟨ob, walk, at', (Option.some.inj e).symm⟩
    · rw [step_release at'] at e
      exact .inr ⟨ob, walk, h, at', (Option.some.inj e).symm⟩

theorem Good.defined (g : w.Good) {x : Pending} (owes : w.owed o = some x) : ∃ w', w.step o = some w' := by
  rcases g.owed o x owes with ⟨ob, walk, at'⟩ | ⟨ob, walk, h, at'⟩
  · exact ⟨_, step_end at'⟩
  · exact ⟨_, step_release at'⟩

/-! ## What a good view counts -/

theorem root_ne {k k' : ObjKind} (ne : a ≠ b) : k.root a ≠ k'.root b := by
  intro e
  cases k <;> cases k' <;> simp [ObjKind.root] at e <;> exact ne e

/-- The values of two roots hold together no more handles of a live object
than it counts. -/
theorem Good.pair (g : w.Good) {r r' : Root} (ne : r' ≠ r) (hr : w.root r = some ha) (hr' : w.root r' = some hb)
    {x : ObjId} (hx : w.obj x = some ob) (lv : ob.live = true) :
    ha.handleList.count x + hb.handleList.count x ≤ ob.handles := by
  obtain ⟨s, unique, same, bound⟩ := g.counted
  have first := HandleCount.set_count unique r none x
  have second := HandleCount.set_count (HandleCount.unique_set unique r none) r' none x
  rw [same, hr] at first
  rw [Store.root?_setRoot_other _ _ ne, same, hr'] at second
  simp only [HandleCount.heldCount] at first second
  have most := bound x ob hx lv
  omega

theorem Good.single (g : w.Good) {r : Root} (hr : w.root r = some ha)
    {x : ObjId} (hx : w.obj x = some ob) (lv : ob.live = true) : ha.handleList.count x ≤ ob.handles := by
  obtain ⟨s, unique, same, bound⟩ := g.counted
  have first := HandleCount.set_count unique r none x
  rw [same, hr] at first
  simp only [HandleCount.heldCount] at first
  have most := bound x ob hx lv
  omega

/-- No value holds a handle of an object that has none. -/
theorem Good.apart (g : w.Good) (hx : w.obj o = some ob) (zero : ob.handles = 0) {r : Root}
    (hr : w.root r = some h) : o ∉ h.handleList := by
  intro mem
  obtain ⟨ob', found, lv⟩ := g.live r h hr o mem
  obtain rfl := Option.some.inj (hx.symm.trans found)
  have most := g.single hr hx lv
  have one : 0 < h.handleList.count o := List.count_pos_iff.mpr mem
  omega

theorem ReleaseOwed.out (e : w.ReleaseOwed b ob wb h) (g : w.Good) (hx : w.obj o = some oa)
    (zero : oa.handles = 0) : o ∉ ReplayOwed.walked wb h := fun mem =>
  g.apart hx zero e.root (e.perm.mem_iff.mp mem)

/-! ## The fields of a stepped view -/

theorem afterEnd_obj (x : ObjId) :
    (w.afterEnd o ob wa).obj x = if x = o then some { ob with live := false } else w.obj x := rfl

theorem afterEnd_owed (x : ObjId) :
    (w.afterEnd o ob wa).owed x = if x = o then some (.release ⟨ob.kind.root o, []⟩ wa) else w.owed x := rfl

theorem afterRelease_root (r : Root) :
    (w.afterRelease o p wa h).root r = if r = p.root then none else w.root r := rfl

theorem afterRelease_obj (x : ObjId) :
    (w.afterRelease o p wa h).obj x =
      (w.obj x).map fun ob => less ob ((ReplayOwed.walked wa h).count x) := rfl

theorem afterRelease_owed (x : ObjId) :
    (w.afterRelease o p wa h).owed x = if x = o then none
      else if Lasts w.obj (ReplayOwed.walked wa h) x then some (.endOfLife x none) else w.owed x := rfl

theorem afterRelease_out (x : ObjId) (out : x ∉ ReplayOwed.walked wa h) :
    (w.afterRelease o p wa h).obj x = w.obj x := by
  rw [afterRelease_obj, List.count_eq_zero.mpr out]
  cases w.obj x <;> simp [less_zero]

theorem EndOwed.afterEnd (e : w.EndOwed b ob wb) (ne : b ≠ a) : (w.afterEnd a oa wa).EndOwed b ob wb :=
  ⟨by rw [afterEnd_owed, ite_eq_right ne]; exact e.owed, by rw [afterEnd_obj, ite_eq_right ne]; exact e.obj,
    e.zero, e.kind, e.live, e.walks⟩

theorem ReleaseOwed.afterEnd (e : w.ReleaseOwed b ob wb h) (ne : b ≠ a) :
    (w.afterEnd a oa wa).ReleaseOwed b ob wb h :=
  ⟨by rw [afterEnd_owed, ite_eq_right ne]; exact e.owed, by rw [afterEnd_obj, ite_eq_right ne]; exact e.obj,
    e.zero, e.kind, e.dead, e.root, e.perm⟩

theorem EndOwed.afterRelease (e : w.EndOwed b ob wb) (ne : b ≠ a) (out : b ∉ ReplayOwed.walked wa ha) :
    (w.afterRelease a p wa ha).EndOwed b ob wb :=
  ⟨by rw [afterRelease_owed, ite_eq_right ne, ite_eq_right fun l => out l.1]; exact e.owed,
    by rw [afterRelease_out _ out]; exact e.obj, e.zero, e.kind, e.live, e.walks⟩

theorem ReleaseOwed.afterRelease (e : w.ReleaseOwed b ob wb h) (ne : b ≠ a)
    (out : b ∉ ReplayOwed.walked wa ha) (apart : ob.kind.root b ≠ p.root) :
    (w.afterRelease a p wa ha).ReleaseOwed b ob wb h :=
  ⟨by rw [afterRelease_owed, ite_eq_right ne, ite_eq_right fun l => out l.1]; exact e.owed,
    by rw [afterRelease_out _ out]; exact e.obj, e.zero, e.kind, e.dead,
    by rw [afterRelease_root, ite_eq_right apart]; exact e.root, e.perm⟩

/-! ## Two steps in either order -/

theorem end_end (ne : a ≠ b) :
    (w.afterEnd a oa wa).afterEnd b ob wb = (w.afterEnd b ob wb).afterEnd a oa wa := by
  refine View.same (fun _ => rfl) (fun x => ?_) (fun _ => rfl) (fun x => ?_) (fun k => ?_)
  · simp only [afterEnd_obj]
    by_cases e : x = a
    · subst e
      simp [ne]
    · simp [e]
  · simp only [afterEnd_owed]
    by_cases e : x = a
    · subst e
      simp [ne]
    · simp [e]
  · simp only [View.afterEnd]
    omega

theorem end_release (ne : a ≠ b) (out : a ∉ ReplayOwed.walked wb h) :
    (w.afterEnd a oa wa).afterRelease b p wb h = (w.afterRelease b p wb h).afterEnd a oa wa := by
  have none : (ReplayOwed.walked wb h).count a = 0 := List.count_eq_zero.mpr out
  refine View.same (fun _ => rfl) (fun x => ?_) (fun _ => rfl) (fun x => ?_) (fun k => ?_)
  · simp only [afterRelease_obj, afterEnd_obj]
    by_cases e : x = a
    · subst e
      simp [none, less_zero]
    · simp [e]
  · simp only [afterRelease_owed, afterEnd_owed]
    by_cases e : x = a
    · subst e
      rw [ite_eq_right ne, ite_eq_right fun l => out l.1, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right e, ite_eq_right e]
      have same : Lasts (w.afterEnd a oa wa).obj (ReplayOwed.walked wb h) x ↔
          Lasts w.obj (ReplayOwed.walked wb h) x := by
        unfold Lasts
        rw [afterEnd_obj, ite_eq_right e]
      by_cases l : Lasts w.obj (ReplayOwed.walked wb h) x
      · rw [ite_eq_left l, ite_eq_left (same.mpr l)]
      · rw [ite_eq_right l, ite_eq_right fun l' => l (same.mp l')]
  · simp only [View.afterEnd, View.afterRelease]
    omega

theorem lasts_iff {obj : ObjId → Option Obj} {os : List ObjId} {x : ObjId} (hx : obj x = some ob) :
    Lasts obj os x ↔ 0 < os.count x ∧ ob.handles = os.count x := by
  unfold Lasts
  rw [hx, ← List.count_pos_iff, Option.map_some, Option.some.injEq]

theorem either {α : Type} {p q p' q' : Prop} [Decidable p] [Decidable q] [Decidable p'] [Decidable q']
    (same : p ∨ q ↔ p' ∨ q') (e o : α) :
    (if p then e else if q then e else o) = if p' then e else if q' then e else o := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hp' : p' <;> by_cases hq' : q' <;> simp_all

theorem release_release (ne : a ≠ b) (outA : b ∉ ReplayOwed.walked wa ha) (outB : a ∉ ReplayOwed.walked wb hb)
    (bound : ∀ x ob, w.obj x = some ob → x ∈ ReplayOwed.walked wa ha ∨ x ∈ ReplayOwed.walked wb hb →
      (ReplayOwed.walked wa ha).count x + (ReplayOwed.walked wb hb).count x ≤ ob.handles) :
    (w.afterRelease a p wa ha).afterRelease b q wb hb = (w.afterRelease b q wb hb).afterRelease a p wa ha := by
  refine View.same (fun r => ?_) (fun x => ?_) (fun _ => rfl) (fun x => ?_) (fun k => ?_)
  · simp only [afterRelease_root]
    by_cases e : r = p.root <;> by_cases e' : r = q.root <;> simp [e, e']
  · simp only [afterRelease_obj]
    cases w.obj x with
    | none => rfl
    | some ob => simp only [Option.map_some, less_less, Nat.add_comm]
  · simp only [afterRelease_owed]
    by_cases e : x = a
    · subst e
      rw [ite_eq_right ne, ite_eq_right fun l => outB l.1, ite_eq_left rfl, ite_eq_left rfl]
    · by_cases e' : x = b
      · subst e'
        rw [ite_eq_left rfl, ite_eq_right e, ite_eq_right fun l => outA l.1, ite_eq_left rfl]
      · rw [ite_eq_right e, ite_eq_right e, ite_eq_right e', ite_eq_right e']
        refine either ?_ _ _
        cases hx : w.obj x with
        | none =>
          have no : ∀ os, ¬ Lasts w.obj os x := fun os l => by simp [Lasts, hx] at l
          have noA : ¬ Lasts (w.afterRelease a p wa ha).obj (ReplayOwed.walked wb hb) x := fun l => by
            simp [Lasts, afterRelease_obj, hx] at l
          have noB : ¬ Lasts (w.afterRelease b q wb hb).obj (ReplayOwed.walked wa ha) x := fun l => by
            simp [Lasts, afterRelease_obj, hx] at l
          simp [no, noA, noB]
        | some ob =>
          have objA : (w.afterRelease a p wa ha).obj x = some (less ob ((ReplayOwed.walked wa ha).count x)) := by
            rw [afterRelease_obj, hx, Option.map_some]
          have objB : (w.afterRelease b q wb hb).obj x = some (less ob ((ReplayOwed.walked wb hb).count x)) := by
            rw [afterRelease_obj, hx, Option.map_some]
          rw [lasts_iff objA, lasts_iff objB, lasts_iff hx, lasts_iff hx]
          simp only [less]
          have most := bound x ob hx
          rw [← List.count_pos_iff, ← List.count_pos_iff] at most
          omega
  · simp only [View.afterRelease]
    omega

/-! ## What a step keeps of a view -/

theorem Good.afterEnd (g : w.Good) (e : w.EndOwed a oa wa) : (w.afterEnd a oa wa).Good := by
  have apart : ∀ {r h}, w.root r = some h → ∀ x ∈ h.handleList, x ≠ a := fun hr x hx same =>
    g.apart e.obj e.zero hr (same ▸ hx)
  refine ⟨?_, fun r h hr x hx => ?_, fun r h hr un x hx => ?_, fun o ob ho un lv => ?_, fun o x owes => ?_⟩
  · obtain ⟨s, unique, same, bound⟩ := g.counted
    refine ⟨s, unique, same, fun x ob hx lv => ?_⟩
    rw [afterEnd_obj] at hx
    split at hx
    · cases hx
      simp at lv
    · exact bound x ob hx lv
  · obtain ⟨ob, ho, lv⟩ := g.live r h hr x hx
    exact ⟨ob, by rw [afterEnd_obj, ite_eq_right (apart hr x hx)]; exact ho, lv⟩
  · obtain ⟨ob, ho, k⟩ := g.inner r h hr un x hx
    exact ⟨ob, by rw [afterEnd_obj, ite_eq_right (apart hr x hx)]; exact ho, k⟩
  · rw [afterEnd_obj] at ho
    split at ho
    · cases ho
      simp at lv
    · exact g.objects o ob ho un lv
  · by_cases same : o = a
    · subst same
      obtain ⟨walk, v, hw, hv, perm⟩ := g.objects o oa e.obj e.kind e.live
      obtain rfl := Option.some.inj (e.walks.symm.trans hw)
      exact .inr ⟨{ oa with live := false }, wa, .owned v,
        ⟨by rw [afterEnd_owed, ite_eq_left rfl], by rw [afterEnd_obj, ite_eq_left rfl], e.zero, e.kind, rfl, hv,
          perm⟩⟩
    · rw [afterEnd_owed, ite_eq_right same] at owes
      rcases g.owed o x owes with ⟨ob, walk, at'⟩ | ⟨ob, walk, h, at'⟩
      · exact .inl ⟨ob, walk, at'.afterEnd same⟩
      · exact .inr ⟨ob, walk, h, at'.afterEnd same⟩

/-- An object with a handle in a frozen or one-word object's value. -/
theorem ReleaseOwed.handle (e : w.ReleaseOwed a oa wa ha) (g : w.Good) {x : ObjId}
    (mem : x ∈ ReplayOwed.walked wa ha) : ∃ ob, w.obj x = some ob ∧ ob.live = true ∧ ob.kind ≠ .shared ∧
      (ReplayOwed.walked wa ha).count x ≤ ob.handles := by
  have hx := e.perm.mem_iff.mp mem
  obtain ⟨ob, ho, lv⟩ := g.live _ _ e.root x hx
  have un : ∃ o, oa.kind.root a = .frozen o ∨ oa.kind.root a = .word o := by
    have k := e.kind
    cases hk : oa.kind with
    | shared => exact absurd hk k
    | frozen => exact ⟨a, .inl rfl⟩
    | word => exact ⟨a, .inr rfl⟩
  obtain ⟨ob', ho', k⟩ := g.inner _ _ e.root un x hx
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  exact ⟨ob, ho, lv, k, by rw [e.perm.count_eq]; exact g.single e.root ho lv⟩

theorem Good.afterRelease (g : w.Good) (e : w.ReleaseOwed a oa wa ha) :
    (w.afterRelease a ⟨oa.kind.root a, []⟩ wa ha).Good := by
  have kept : ∀ {x ob}, (w.afterRelease a ⟨oa.kind.root a, []⟩ wa ha).obj x = some ob →
      ∃ was, w.obj x = some was ∧ ob = less was ((ReplayOwed.walked wa ha).count x) := by
    intro x ob hx
    rw [afterRelease_obj] at hx
    obtain ⟨was, hw, same⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨was, hw, same.symm⟩
  have still : ∀ {r h}, (w.afterRelease a ⟨oa.kind.root a, []⟩ wa ha).root r = some h → w.root r = some h := by
    intro r h hr
    rw [afterRelease_root] at hr
    split at hr
    · cases hr
    · exact hr
  have moved : ∀ {x ob}, w.obj x = some ob → (w.afterRelease a ⟨oa.kind.root a, []⟩ wa ha).obj x =
      some (less ob ((ReplayOwed.walked wa ha).count x)) := by
    intro x ob hx
    rw [afterRelease_obj, hx, Option.map_some]
  refine ⟨?_, fun r h hr x hx => ?_, fun r h hr un x hx => ?_, fun o ob ho un lv => ?_, fun o x owes => ?_⟩
  · obtain ⟨s, unique, same, bound⟩ := g.counted
    refine ⟨s.setRoot (oa.kind.root a) none, HandleCount.unique_set unique _ _, fun r => ?_, fun x ob hx lv => ?_⟩
    · rw [afterRelease_root]
      by_cases at' : r = oa.kind.root a
      · subst at'
        rw [Store.root?_setRoot_self, ite_eq_left rfl]
      · rw [Store.root?_setRoot_other _ _ at', ite_eq_right at', same]
    · obtain ⟨was, hw, rfl⟩ := kept hx
      have most := bound x was hw lv
      have left := HandleCount.set_count unique (oa.kind.root a) none x
      rw [same, e.root] at left
      simp only [HandleCount.heldCount] at left
      rw [e.perm.count_eq]
      simp only [less]
      omega
  · obtain ⟨ob, ho, lv⟩ := g.live r h (still hr) x hx
    exact ⟨_, moved ho, lv⟩
  · obtain ⟨ob, ho, k⟩ := g.inner r h (still hr) un x hx
    exact ⟨_, moved ho, k⟩
  · obtain ⟨was, hw, rfl⟩ := kept ho
    obtain ⟨walk, v, walks, root, perm⟩ := g.objects o was hw un lv
    have ne : o ≠ a := by
      intro same
      subst same
      obtain rfl := Option.some.inj (e.obj.symm.trans hw)
      have d := e.dead
      simp only [less] at lv
      rw [d] at lv
      cases lv
    refine ⟨walk, v, walks, ?_, perm⟩
    rw [afterRelease_root, ite_eq_right (root_ne ne)]
    exact root
  · have ne : o ≠ a := by
      intro same
      rw [afterRelease_owed, ite_eq_left same] at owes
      cases owes
    by_cases last : Lasts w.obj (ReplayOwed.walked wa ha) o
    · obtain ⟨ob, ho, lv, k, _⟩ := e.handle g last.1
      obtain ⟨walk, v, walks, _⟩ := g.objects o ob ho k lv
      have all := last.2
      rw [ho, Option.map_some, Option.some.injEq] at all
      refine .inl ⟨_, walk, ⟨by rw [afterRelease_owed, ite_eq_right ne, ite_eq_left last], moved ho, ?_, k, lv, walks⟩⟩
      simp only [less]
      omega
    · rw [afterRelease_owed, ite_eq_right ne, ite_eq_right last] at owes
      rcases g.owed o x owes with ⟨ob, walk, at'⟩ | ⟨ob, walk, h, at'⟩
      · exact .inl ⟨ob, walk, at'.afterRelease ne (e.out g at'.obj at'.zero)⟩
      · exact .inr ⟨ob, walk, h, at'.afterRelease ne (e.out g at'.obj at'.zero) (root_ne ne)⟩

theorem Good.step (g : w.Good) (e : w.step o = some w') : w'.Good := by
  rcases g.cases e with ⟨ob, walk, at', rfl⟩ | ⟨ob, walk, h, at', rfl⟩
  · exact g.afterEnd at'
  · exact g.afterRelease at'

/-- The steps of the cleanups of two objects may be taken in either order. -/
theorem commuting : Confluence.Commuting View.step Eq View.Good where
  refl _ := rfl
  symm _ _ h := h.symm
  trans _ _ _ h g := h.trans g
  bisim m m' n a _ _ e h := by
    subst e
    exact ⟨n, h, rfl⟩
  goodStep _ _ _ g h := g.step h
  diamond w ma mb a b g ne sa sb := by
    rcases g.cases sa with ⟨oa, wa, ea, rfl⟩ | ⟨oa, wa, ha, ea, rfl⟩ <;>
      rcases g.cases sb with ⟨ob, wb, eb, rfl⟩ | ⟨ob, wb, hb, eb, rfl⟩
    · exact ⟨_, _, step_end (eb.afterEnd ne.symm), step_end (ea.afterEnd ne), end_end ne⟩
    · have out := eb.out g ea.obj ea.zero
      exact ⟨_, _, step_release (eb.afterEnd ne.symm), step_end (ea.afterRelease ne out), end_release ne out⟩
    · have out := ea.out g eb.obj eb.zero
      exact ⟨_, _, step_end (eb.afterRelease ne.symm out), step_release (ea.afterEnd ne),
        (end_release ne.symm out).symm⟩
    · have outA := ea.out g eb.obj eb.zero
      have outB := eb.out g ea.obj ea.zero
      refine ⟨_, _, step_release (eb.afterRelease ne.symm outA (root_ne ne.symm)),
        step_release (ea.afterRelease ne outB (root_ne ne)), release_release ne outA outB fun x ob hx mem => ?_⟩
      have lv : ob.live = true := by
        rcases mem with mem | mem
        · obtain ⟨ob', h', lv, _⟩ := ea.handle g mem
          obtain rfl := Option.some.inj (hx.symm.trans h')
          exact lv
        · obtain ⟨ob', h', lv, _⟩ := eb.handle g mem
          obtain rfl := Option.some.inj (hx.symm.trans h')
          exact lv
      rw [ea.perm.count_eq, eb.perm.count_eq]
      exact g.pair (root_ne ne.symm) ea.root eb.root hx lv

/-! ## The number of steps -/

/-- How many steps of its cleanup an object has before it at most. -/
def weight (w : View) (x : ObjId) : Nat :=
  match w.obj x with
  | some ob => if ob.live then 2 else if (w.owed x).isSome then 1 else 0
  | none => 0

theorem weight_le (x : ObjId) : w.weight x ≤ 2 := by
  unfold weight
  split
  · split
    · exact Nat.le_refl _
    · split <;> omega
  · omega

theorem Good.lighter (g : w.Good) (e : w.step o = some w') :
    w'.weight o < w.weight o ∧ (∀ x, w'.weight x ≤ w.weight x) ∧ ∀ x, (w'.obj x).isSome = (w.obj x).isSome := by
  rcases g.cases e with ⟨ob, walk, at', rfl⟩ | ⟨ob, walk, h, at', rfl⟩
  · have here : (w.afterEnd o ob walk).weight o = 1 ∧ w.weight o = 2 := by
      constructor
      · simp [weight, afterEnd_obj, afterEnd_owed]
      · simp [weight, at'.obj, at'.live]
    refine ⟨by omega, fun x => ?_, fun x => ?_⟩
    · by_cases same : x = o
      · subst same
        omega
      · simp [weight, afterEnd_obj, afterEnd_owed, same]
    · rw [afterEnd_obj]
      by_cases same : x = o
      · subst same
        simp [at'.obj]
      · simp [same]
  · have out := at'.out g at'.obj at'.zero
    have here : (w.afterRelease o ⟨ob.kind.root o, []⟩ walk h).weight o = 0 ∧ w.weight o = 1 := by
      constructor
      · simp [weight, afterRelease_out _ out, afterRelease_owed, at'.obj, at'.dead]
      · simp [weight, at'.obj, at'.dead, at'.owed]
    refine ⟨by omega, fun x => ?_, fun x => ?_⟩
    · by_cases same : x = o
      · subst same
        omega
      · by_cases mem : x ∈ ReplayOwed.walked walk h
        · obtain ⟨was, hw, lv, _⟩ := at'.handle g mem
          have two : w.weight x = 2 := by simp [weight, hw, lv]
          rw [two]
          exact weight_le x
        · have owes : (w.afterRelease o ⟨ob.kind.root o, []⟩ walk h).owed x = w.owed x := by
            rw [afterRelease_owed, ite_eq_right same, ite_eq_right fun l => mem l.1]
          simp only [weight, afterRelease_out _ mem, owes]
          exact Nat.le_refl _
    · rw [afterRelease_obj, Option.isSome_map]

/-- The weight of a list of objects. -/
def total (w : View) (I : List ObjId) : Nat := (I.map w.weight).sum

theorem total_le (I : List ObjId) : w.total I ≤ 2 * I.length := by
  unfold total
  induction I with
  | nil => simp
  | cons x I ih =>
    have here := weight_le (w := w) x
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem total_mono (less : ∀ x, w'.weight x ≤ w.weight x) (I : List ObjId) : w'.total I ≤ w.total I := by
  unfold total
  induction I with
  | nil => simp
  | cons x I ih =>
    have here := less x
    simp only [List.map_cons, List.sum_cons]
    omega

theorem total_lt (one : w'.weight o < w.weight o) (less : ∀ x, w'.weight x ≤ w.weight x) :
    ∀ {I : List ObjId}, o ∈ I → w'.total I < w.total I
  | x :: I, mem => by
    have here := less x
    have rest := total_mono less I
    unfold total at rest ⊢
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with same | mem'
    · subst same
      omega
    · have fewer := total_lt one less mem'
      unfold total at fewer
      omega

end View

/-! ## Lists of owed steps -/

section Lists

variable {α : Type} {A B : List Pending} {x : Pending} {pend : List Pending} {f f' : Pending → Bool}

theorem same_find : ∀ {A : List Pending}, (∀ q ∈ A, f' q = f q) → A.find? f' = A.find? f ∧ A.countP f' = A.countP f
  | [], _ => ⟨rfl, rfl⟩
  | q :: A, h => by
    have rest := same_find (A := A) fun q' hq => h q' (List.mem_cons_of_mem _ hq)
    have here := h q List.mem_cons_self
    constructor
    · simp only [List.find?_cons, here, rest.1]
    · simp only [List.countP_cons, here, rest.2]

theorem none_find (h : ∀ q ∈ A, f q = false) : A.find? f = none ∧ A.countP f = 0 := by
  constructor
  · exact List.find?_eq_none.mpr fun q hq => by simp [h q hq]
  · induction A with
    | nil => rfl
    | cons q A ih =>
      rw [List.countP_cons, ih fun q' hq => h q' (List.mem_cons_of_mem _ hq), h q List.mem_cons_self]
      rfl

/-- What a queue shows of an object whose cleanup the step in the middle is
no part of. -/
theorem kept_find (hA : ∀ q ∈ A, f' q = f q) (hB : ∀ q ∈ B, f' q = f q) (hx : f x = false)
    (hp : ∀ q ∈ pend, f' q = false) :
    (A ++ (pend ++ B)).find? f' = (A ++ x :: B).find? f ∧ (A ++ (pend ++ B)).countP f' = (A ++ x :: B).countP f := by
  constructor
  · rw [List.find?_append, List.find?_append, List.find?_append, (same_find hA).1, (same_find hB).1,
      (none_find hp).1, List.find?_cons, hx]
    rfl
  · rw [List.countP_append, List.countP_append, List.countP_append, (same_find hA).2, (same_find hB).2,
      (none_find hp).2, List.countP_cons, hx]
    simp

/-- What a queue shows of an object of whose cleanup only the new entries in
the middle are part. -/
theorem new_find (hA : ∀ q ∈ A, f' q = false) (hB : ∀ q ∈ B, f' q = false) :
    (A ++ (pend ++ B)).find? f' = pend.find? f' ∧ (A ++ (pend ++ B)).countP f' = pend.countP f' := by
  constructor
  · rw [List.find?_append, List.find?_append, (none_find hA).1, (none_find hB).1]
    cases pend.find? f' <;> rfl
  · rw [List.countP_append, List.countP_append, (none_find hA).2, (none_find hB).2]
    simp

theorem alone (most : (A ++ x :: B).countP f ≤ 1) (hx : f x = true) :
    (∀ q ∈ A, f q = false) ∧ ∀ q ∈ B, f q = false := by
  rw [List.countP_append, List.countP_cons, hx] at most
  simp only [ite_true] at most
  have none : ∀ {L : List Pending}, L.countP f = 0 → ∀ q ∈ L, f q = false := by
    intro L zero q hq
    cases e : f q with
    | false => rfl
    | true =>
      have pos : 0 < L.countP f := List.countP_pos_iff.mpr ⟨q, hq, e⟩
      omega
  exact ⟨none (by omega), none (by omega)⟩

/-- Of a list with one entry at most of a kind, a member of the kind is the one
found. -/
theorem find_only {L : List Pending} (most : L.countP f ≤ 1) (mem : x ∈ L) (hx : f x = true) :
    L.find? f = some x := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem mem
  rw [List.find?_append, (none_find (alone most hx).1).1, List.find?_cons, hx]
  rfl

theorem within_back {G : α → Prop} {r : α} (hr : G r) {l : List α} (hl : ∀ q ∈ l, ¬ G q) {a : List α} :
    ∀ (m b : List α), b ++ r :: a = m ++ l → ∃ a', m = b ++ r :: a'
  | [], b, e => by
    have mem : r ∈ b ++ r :: a := List.mem_append_right _ List.mem_cons_self
    rw [e] at mem
    exact absurd hr (hl r mem)
  | q :: m, [], e => by
    injection e with e _
    exact ⟨m, by rw [e]; rfl⟩
  | q :: m, c :: b, e => by
    injection e with e e'
    obtain ⟨a', h⟩ := within_back hr hl m b e'
    exact ⟨a', by rw [e, h]; rfl⟩

/-- An entry only the middle of a list may hold stands in the middle. -/
theorem within {G : α → Prop} {r : α} (hr : G r) {l m a : List α} (hl : ∀ q ∈ l, ¬ G q) :
    ∀ (k b : List α), (∀ q ∈ k, ¬ G q) → b ++ r :: a = k ++ (m ++ l) →
      ∃ b' a', m = b' ++ r :: a' ∧ b = k ++ b'
  | [], b, _, e => by
    obtain ⟨a', h⟩ := within_back hr hl m b e
    exact ⟨b, a', h, rfl⟩
  | q :: k, [], hk, e => by
    injection e with e _
    exact absurd (e ▸ hr) (hk q List.mem_cons_self)
  | q :: k, c :: b, hk, e => by
    injection e with e e'
    obtain ⟨b', a', h, h'⟩ := within hr hl k b (fun q' hq => hk q' (List.mem_cons_of_mem _ hq)) e'
    exact ⟨b', a', h, by rw [e, h']; rfl⟩

end Lists

/-! ## What a release and an end of life make -/

/-- An event of a strand's own step. -/
def event (s g : StrandId) (k : EvKind) : Event := { strand := s, kind := k, origin := g }

theorem note_quiet : ∀ (ks : List EvKind) (l : List Root), (∀ k ∈ ks, ∀ l, Machine.noteBindingEvent l k = l) →
    ks.foldl Machine.noteBindingEvent l = l
  | [], _, _ => rfl
  | k :: ks, l, h => by
    rw [List.foldl_cons, h k List.mem_cons_self]
    exact note_quiet ks l fun k' hk => h k' (List.mem_cons_of_mem _ hk)

theorem emit_quiet {m : Machine P} (rec : m.record = true) (s : StrandId) (ks : List EvKind)
    (quiet : ∀ k ∈ ks, ∀ l, Machine.noteBindingEvent l k = l)
    (windows : ks.foldl Machine.noteMemberWindow m.memberWindows = m.memberWindows) :
    m.emit s ks = { m with trace := m.trace ++ (ks.map (event s (m.originOf s))).toArray } := by
  unfold Machine.emit
  rw [ite_eq_left rec]
  simp only [Machine.noteBindings, note_quiet ks _ quiet, windows]
  rfl

theorem endOne {n : Machine P} {o : ObjId} {ob : Obj} (rec : n.record = true) (s : StrandId)
    (ho : n.obj? o = some ob) (pos : ob.handles ≠ 0) :
    endHandle n s o none = .ok ({ n with
      objects := (n.setObj o (less ob 1)).objects
      trace := n.trace ++ ([EvKind.handleEnd o].map (event s (n.originOf s))).toArray },
      if ob.handles - 1 = 0 then [.endOfLife o none] else []) := by
  have out := emit_quiet (m := n.setObj o (less ob 1)) rec s [.handleEnd o]
    (by intro k hk l; rw [List.mem_singleton.mp hk]; rfl) rfl
  have more : ¬ (ob.handles == 0) = true := by simpa using pos
  unfold endHandle
  rw [ho]
  dsimp only
  rw [ite_eq_right more]
  by_cases z : ob.handles - 1 = 0
  · have z' : (ob.handles - 1 == 0) = true := by simp [z]
    rw [ite_eq_left z', ite_eq_left z, ite_self]
    exact congrArg (fun m => Except.ok (m, [Pending.endOfLife o none])) out
  · have z' : ¬ (ob.handles - 1 == 0) = true := by simp [z]
    rw [ite_eq_right z', ite_eq_right z]
    exact congrArg (fun m => Except.ok (m, ([] : List Pending))) out

/-- Whether an owed step is the end of life of `x`. -/
def endsLife (x : ObjId) : Pending → Bool
  | .endOfLife o _ => o == x
  | _ => false

/-- What ending the handles `os` makes of a machine's objects and trace, and
the ends of life it queues. -/
structure Gone (n : Machine P) (s : StrandId) (os : List ObjId) (objs : List (ObjId × Obj)) (tr : Array Event)
    (pend : List Pending) : Prop where
  trace : tr.toList = n.trace.toList ++ (os.map EvKind.handleEnd).map (event s (n.originOf s))
  ids : objs.map (·.1) = n.objects.map (·.1)
  obj : ∀ x, ({ n with objects := objs } : Machine P).obj? x = (n.obj? x).map fun ob => less ob (os.count x)
  only : ∀ q ∈ pend, ∃ x, q = .endOfLife x none
  owes : ∀ x, pend.countP (endsLife x) = if Lasts n.obj? os x then 1 else 0

theorem endMany (s : StrandId) : ∀ (os : List ObjId) (n : Machine P), n.record = true →
    (∀ x, os.count x ≤ n.outstanding x) →
    ∃ objs tr pend, endHandles n s os = .ok ({ n with objects := objs, trace := tr }, pend) ∧
      Gone n s os objs tr pend
  | [], n, _, _ => by
    refine ⟨n.objects, n.trace, [], rfl, by simp, rfl, fun x => ?_, by simp, fun x => by simp [Lasts]⟩
    show n.obj? x = _
    cases n.obj? x <;> simp [less_zero]
  | o :: os, n, rec, bound => by
    have some' : os.count o + 1 ≤ n.outstanding o := by
      have h := bound o
      rwa [List.count_cons_self] at h
    obtain ⟨ob, ho, pos⟩ := HandleCount.counted_object (m := n) (o := o) (by omega)
    have holds : n.outstanding o = ob.handles := by simp [Machine.outstanding, ho]
    have first := endOne rec s ho pos
    obtain ⟨m, hm⟩ : ∃ m : Machine P, m = { n with
      objects := (n.setObj o (less ob 1)).objects
      trace := n.trace ++ ([EvKind.handleEnd o].map (event s (n.originOf s))).toArray } := ⟨_, rfl⟩
    rw [← hm] at first
    have objM : ∀ x, m.obj? x = if x = o then some (less ob 1) else n.obj? x := by
      intro x
      have h := ReplayOwed.obj_set n o (less ob 1) x
      subst hm
      refine Eq.trans (show _ = (n.setObj o (less ob 1)).obj? x from rfl) (h.trans ?_)
      by_cases e : x = o
      · subst e
        simp [ho]
      · cases n.obj? x <;> simp [e]
    have countOther : ∀ x, x ≠ o → (o :: os).count x = os.count x := by
      intro x e
      have e' : ¬ o = x := fun h => e h.symm
      simp [e']
    have boundM : ∀ x, os.count x ≤ m.outstanding x := by
      intro x
      unfold Machine.outstanding
      rw [objM]
      by_cases e : x = o
      · subst e
        rw [ite_eq_left rfl]
        show os.count x ≤ ob.handles - 1
        omega
      · rw [ite_eq_right e]
        have h := bound x
        rwa [countOther x e] at h
    have recM : m.record = true := by
      subst hm
      exact rec
    obtain ⟨objs, tr, pend, rest, g⟩ := endMany s os m recM boundM
    refine ⟨objs, tr, (if ob.handles - 1 = 0 then [.endOfLife o none] else []) ++ pend, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold endHandles
      rw [first]
      dsimp only
      rw [rest]
      subst hm
      rfl
    · rw [g.trace]
      subst hm
      show (n.trace ++ ([EvKind.handleEnd o].map (event s (n.originOf s))).toArray).toList ++ _ = _
      rw [FrameStep.trace_toList_append, List.append_assoc]
      rfl
    · refine g.ids.trans ?_
      subst hm
      exact (Settled.setObj n o (less ob 1)).objects
    · intro x
      have h := g.obj x
      rw [objM] at h
      have same : ({ n with objects := objs } : Machine P).obj? x = ({ m with objects := objs } : Machine P).obj? x := rfl
      rw [same, h]
      by_cases e : x = o
      · subst e
        rw [ite_eq_left rfl, ho, List.count_cons_self]
        simp only [Option.map_some, less_less, Nat.add_comm]
      · rw [ite_eq_right e, countOther x e]
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · split at hq
        · exact ⟨o, List.mem_singleton.mp hq⟩
        · cases hq
      · exact g.only q hq
    · intro x
      rw [List.countP_append, g.owes]
      by_cases e : x = o
      · subst e
        have a := View.lasts_iff (os := os) (show m.obj? x = some (less ob 1) by rw [objM, ite_eq_left rfl])
        have b := View.lasts_iff (os := x :: os) ho
        rw [List.count_cons_self] at b
        have a' : Lasts m.obj? os x ↔ 0 < os.count x ∧ ob.handles - 1 = os.count x := a
        have one : (if ob.handles - 1 = 0 then [Pending.endOfLife x none] else []).countP (endsLife x) =
            if ob.handles - 1 = 0 then 1 else 0 := by
          split <;> simp [endsLife]
        rw [one]
        by_cases l : Lasts n.obj? (x :: os) x
        · have all := (b.mp l).2
          rw [ite_eq_left l]
          by_cases l' : Lasts m.obj? os x
          · have more := (a'.mp l').1
            rw [ite_eq_left l', ite_eq_right (by omega)]
          · have no : ¬ (0 < os.count x ∧ ob.handles - 1 = os.count x) := fun t => l' (a'.mpr t)
            rw [ite_eq_right l', ite_eq_left (by omega)]
        · have no : ¬ (0 < os.count x + 1 ∧ ob.handles = os.count x + 1) := fun t => l (b.mpr t)
          have l' : ¬ Lasts m.obj? os x := fun t => no (by have := a'.mp t; omega)
          rw [ite_eq_right l, ite_eq_right l', ite_eq_right (by omega)]
      · have none : (if ob.handles - 1 = 0 then [Pending.endOfLife o none] else []).countP (endsLife x) = 0 := by
          have e' : ¬ o = x := fun h => e h.symm
          split <;> simp [endsLife, e']
        have same : Lasts m.obj? os x ↔ Lasts n.obj? (o :: os) x := by
          unfold Lasts
          rw [objM, ite_eq_right e, countOther x e]
          simp [e]
        rw [none, Nat.zero_add]
        by_cases l : Lasts n.obj? (o :: os) x
        · rw [ite_eq_left l, ite_eq_left (same.mpr l)]
        · rw [ite_eq_right l, ite_eq_right fun l' => l (same.mp l')]

theorem lifeMakes {n : Machine P} {o : ObjId} {ob : Obj} {walk : Owned → List ObjId} (rec : n.record = true)
    (s : StrandId) (ho : n.obj? o = some ob) (lv : ob.live = true) (hw : n.walk? o = some walk) :
    endOfLife n s o none = .ok ({ n with
      objects := (n.setObj o { ob with live := false }).objects
      trace := n.trace ++ ([EvKind.endOfLife o false].map (event s (n.originOf s))).toArray },
      [.release ⟨ob.kind.root o, []⟩ walk]) := by
  have out := emit_quiet (m := n.setObj o { ob with live := false }) rec s [.endOfLife o false]
    (by intro k hk l; rw [List.mem_singleton.mp hk]; rfl) rfl
  have found : ((n.setObj o { ob with live := false }).emit s [.endOfLife o false]).walk? o = some walk := by
    rw [ReplayOwed.emit_walk]
    exact hw
  simp only [endOfLife, ho, lv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, found]
  exact congrArg (fun m => Except.ok (m, [Pending.release ⟨ob.kind.root o, []⟩ walk])) out

theorem releaseMakes {n : Machine P} {r : Root} {walk : Owned → List ObjId} {h : Held} (rec : n.record = true)
    (s : StrandId) (hr : n.store.root? r = some h)
    (bound : ∀ x, (ReplayOwed.walked walk h).count x ≤ n.outstanding x) :
    ∃ t₀ objs tr pend, release walk n s ⟨r, []⟩ =
        .ok ({ n with store := n.store.setRoot r none, objects := objs, trace := tr }, pend) ∧
      t₀.toList = n.trace.toList ++
        ((.access { kind := .consume, place := ⟨r, []⟩ } :: freed h).map (event s (n.originOf s))) ∧
      Gone { n with trace := t₀ } s (ReplayOwed.walked walk h) objs tr pend := by
  have one := emit_quiet (m := ({ n with store := n.store.setRoot r none } : Machine P)) rec s
    [.access { kind := .consume, place := ⟨r, []⟩ }] (by intro k hk l; rw [List.mem_singleton.mp hk]; rfl) rfl
  have nothing : ∀ t₀ : Array Event, Gone ({ n with trace := t₀ } : Machine P) s [] n.objects t₀ [] := by
    intro t₀
    refine ⟨by simp, rfl, fun x => ?_, by simp, fun x => by simp [Lasts]⟩
    show n.obj? x = (n.obj? x).map _
    cases n.obj? x <;> simp [less_zero]
  cases h with
  | ref p ks =>
    refine ⟨n.trace ++ ([EvKind.access { kind := .consume, place := ⟨r, []⟩ }].map
      (event s (n.originOf s))).toArray, n.objects, _, [], ?_, ?_, nothing _⟩
    · simp only [release, Store.get?_root, hr, Store.put_root]
      exact congrArg (fun m => Except.ok (m, ([] : List Pending))) one
    · rw [FrameStep.trace_toList_append]
      rfl
  | range b es ks =>
    refine ⟨n.trace ++ ([EvKind.access { kind := .consume, place := ⟨r, []⟩ }].map
      (event s (n.originOf s))).toArray, n.objects, _, [], ?_, ?_, nothing _⟩
    · simp only [release, Store.get?_root, hr, Store.put_root]
      exact congrArg (fun m => Except.ok (m, ([] : List Pending))) one
    · rw [FrameStep.trace_toList_append]
      rfl
  | owned v =>
    have go : release walk n s ⟨r, []⟩ = endHandles
        (if v.allocations == 0 then
          ({ n with store := n.store.setRoot r none } : Machine P).emit s [.access { kind := .consume, place := ⟨r, []⟩ }]
        else (({ n with store := n.store.setRoot r none } : Machine P).emit s
          [.access { kind := .consume, place := ⟨r, []⟩ }]).emit s [.free v.allocations]) s (walk v) := by
      simp only [release, Store.get?_root, hr, Store.put_root]
    rw [go, one]
    by_cases z : v.allocations = 0
    · obtain ⟨objs, tr, pend, ran, g⟩ := endMany s (walk v) ({ n with
        store := n.store.setRoot r none
        trace := n.trace ++ ([EvKind.access { kind := .consume, place := ⟨r, []⟩ }].map
          (event s (n.originOf s))).toArray } : Machine P) rec bound
      refine ⟨_, objs, tr, pend, ?_, ?_, ⟨g.trace, g.ids, g.obj, g.only, g.owes⟩⟩
      · rw [ite_eq_left (by simp [z])]
        exact ran
      · rw [FrameStep.trace_toList_append]
        simp [freed, z]
    · have two := emit_quiet (m := ({ n with
        store := n.store.setRoot r none
        trace := n.trace ++ ([EvKind.access { kind := .consume, place := ⟨r, []⟩ }].map
          (event s (n.originOf s))).toArray } : Machine P)) rec s
        [.free v.allocations] (by intro k hk l; rw [List.mem_singleton.mp hk]; rfl) rfl
      obtain ⟨objs, tr, pend, ran, g⟩ := endMany s (walk v) ({ n with
        store := n.store.setRoot r none
        trace := (n.trace ++ ([EvKind.access { kind := .consume, place := ⟨r, []⟩ }].map
          (event s (n.originOf s))).toArray) ++ ([EvKind.free v.allocations].map
          (event s (n.originOf s))).toArray } : Machine P) rec bound
      refine ⟨_, objs, tr, pend, ?_, ?_, ⟨g.trace, g.ids, g.obj, g.only, g.owes⟩⟩
      · rw [ite_eq_right (by simp [z])]
        exact (congrArg (fun m => endHandles m s (walk v)) two).trans ran
      · rw [FrameStep.trace_toList_append, FrameStep.trace_toList_append]
        simp [freed, z]

/-! ## Reading a strand's events as cleanups -/

/-- The cleanup an event of kind `k` belongs to, after events that left `owed`
(`Machine.splitCleanup`). -/
def nextOf (m : Machine P) (owed : Option (ObjId × Bool)) (k : EvKind) : Option (Option (ObjId × Bool)) :=
  match owed, k with
  | _, .endOfLife o _ => if m.unshared o then some (some (o, false)) else none
  | some (o, false), .access a =>
    if a.kind == .consume && m.cleanupObject? a.place == some o then some (some (o, true)) else none
  | some (o, true), .free _ => some (some (o, true))
  | some (o, true), .handleEnd _ => some (some (o, true))
  | _, _ => none

theorem split_cons (m : Machine P) (owed : Option (ObjId × Bool)) (e : Event) (es : List Event) :
    m.splitCleanup owed (e :: es) =
      match nextOf m owed e.kind with
      | some owed' => ((m.splitCleanup owed' es).1, e.kind :: (m.splitCleanup owed' es).2)
      | none => (e :: (m.splitCleanup none es).1, (m.splitCleanup none es).2) := by
  obtain ⟨s, k, g, h⟩ := e
  rcases owed with _ | ⟨o, _ | _⟩ <;> cases k <;> rfl

/-- A strand's record has no part in how events are read. -/
theorem split_set (m : Machine P) (st : Strand P) : ∀ (es : List Event) (owed : Option (ObjId × Bool)),
    (m.setStrand st).splitCleanup owed es = m.splitCleanup owed es
  | [], owed => by simp [Machine.splitCleanup]
  | e :: es, owed => by
    rw [split_cons, split_cons, show nextOf (m.setStrand st) owed e.kind = nextOf m owed e.kind from rfl]
    cases nextOf m owed e.kind <;> simp only [split_set m st es]

theorem next_life {m : Machine P} {o : ObjId} (un : m.unshared o = true) (owed : Option (ObjId × Bool)) (b : Bool) :
    nextOf m owed (.endOfLife o b) = some (some (o, false)) := by
  rcases owed with _ | ⟨x, _ | _⟩ <;> simp [nextOf, un]

theorem next_from {m : Machine P} {owed : Option (ObjId × Bool)} {k : EvKind} {σ : Option (ObjId × Bool)}
    (h : nextOf m owed k = some σ) :
    (∃ o b, k = .endOfLife o b ∧ σ = some (o, false)) ∨ ∃ o b, owed = some (o, b) ∧ σ = some (o, true) := by
  rcases owed with _ | ⟨x, _ | _⟩ <;> cases k <;> simp only [nextOf, reduceCtorEq] at h
  all_goals first
    | (split at h
       · cases h
         exact .inl ⟨_, _, rfl, rfl⟩
       · cases h)
    | (split at h
       · cases h
         exact .inr ⟨_, _, rfl, rfl⟩
       · cases h)
    | (cases h
       exact .inr ⟨_, _, rfl, rfl⟩)

/-- A cleanup's reading depends on the object's record alone. -/
theorem cleanupObject_is {m n : Machine P} {o : ObjId} (same : m.obj? o = n.obj? o) (p : Place) :
    (m.cleanupObject? p == some o) = (n.cleanupObject? p == some o) := by
  unfold Machine.cleanupObject?
  cases p.root with
  | binding | constant => rfl
  | state x | frozen x | word x =>
    by_cases e : x = o
    · subst e
      simp only [same]
    · have no : ∀ c : Bool, ((if c = true then some x else none) == some o) = false := by
        intro c
        cases c <;> simp [e]
      rw [no, no]

theorem next_same {m n : Machine P} (un : ∀ o, m.unshared o = n.unshared o) {owed : Option (ObjId × Bool)}
    (same : ∀ o b, owed = some (o, b) → m.obj? o = n.obj? o) (k : EvKind) : nextOf m owed k = nextOf n owed k := by
  rcases owed with _ | ⟨x, _ | _⟩ <;> cases k <;> simp only [nextOf, un]
  simp only [cleanupObject_is (same x false rfl)]

theorem split_same {m n : Machine P} (un : ∀ o, m.unshared o = n.unshared o) :
    ∀ (es : List Event) (owed : Option (ObjId × Bool)),
      (∀ e ∈ es, ∀ o b, e.kind = .endOfLife o b → m.obj? o = n.obj? o) →
      (∀ o b, owed = some (o, b) → m.obj? o = n.obj? o) → m.splitCleanup owed es = n.splitCleanup owed es
  | [], _, _, _ => by simp only [Machine.splitCleanup]
  | e :: es, owed, ends, same => by
    have rest := fun e' he => ends e' (List.mem_cons_of_mem e he)
    rw [split_cons, split_cons, next_same un same]
    cases next : nextOf n owed e.kind with
    | none =>
      dsimp only
      rw [split_same un es none rest (by simp)]
    | some σ =>
      dsimp only
      rw [split_same un es σ rest ?_]
      intro o b eq
      rcases next_from next with ⟨x, b', hk, rfl⟩ | ⟨x, b', ho, rfl⟩
      · cases eq
        exact ends e List.mem_cons_self _ _ hk
      · cases eq
        exact same _ _ ho

theorem split_append (m : Machine P) : ∀ (es : List Event) (owed : Option (ObjId × Bool)),
    ∃ σ, ∀ es', m.splitCleanup owed (es ++ es') =
      ((m.splitCleanup owed es).1 ++ (m.splitCleanup σ es').1, (m.splitCleanup owed es).2 ++ (m.splitCleanup σ es').2)
  | [], owed => ⟨owed, fun es' => by simp [Machine.splitCleanup]⟩
  | e :: es, owed => by
    cases next : nextOf m owed e.kind with
    | none =>
      obtain ⟨σ, h⟩ := split_append m es none
      refine ⟨σ, fun es' => ?_⟩
      rw [List.cons_append, split_cons, split_cons, next]
      simp only [h es', List.cons_append]
    | some owed' =>
      obtain ⟨σ, h⟩ := split_append m es owed'
      refine ⟨σ, fun es' => ?_⟩
      rw [List.cons_append, split_cons, split_cons, next]
      simp only [h es', List.cons_append]

/-- The last event of a list, where it is an end of life, stays its last once
the window records are left out. -/
theorem last_unrecorded {l : List Event} {o : ObjId} {b : Bool}
    (last : l.getLast?.map (·.kind) = some (.endOfLife o b)) :
    (unrecorded l).getLast?.map (·.kind) = some (.endOfLife o b) := by
  obtain ⟨e, found, kind⟩ := Option.map_eq_some_iff.mp last
  obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp found
  rw [unrecorded_append, unrecorded_cons (congrArg EvKind.records kind), unrecorded_nil, List.getLast?_concat]
  exact congrArg some (congrArg EvKind.clear kind)

/-- Events a cleanup makes hold no window record. -/
theorem unrecorded_made {ks : List EvKind} (plain : ∀ k ∈ ks, k.plain = true) (s g : StrandId) :
    unrecorded (ks.map (event s g)) = ks.map (event s g) := by
  refine unrecorded_of_plain fun e he => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  exact plain k hk

theorem releaseEvents_plain (p : Place) (walk : Owned → List ObjId) (h : Held) :
    ∀ k ∈ releaseEvents p walk h, k.plain = true := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · rfl
  rcases List.mem_append.mp hk with hk | hk
  · cases h with
    | owned v =>
      simp only [freed] at hk
      split at hk
      · cases hk
      · rw [List.mem_singleton.mp hk]
        rfl
    | ref | range => cases hk
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
    rfl

/-- An end of life is a cleanup's event after any events. -/
theorem split_end {m : Machine P} {o : ObjId} (un : m.unshared o = true) (s g : StrandId) (old : List Event) :
    m.splitCleanup none (old ++ [EvKind.endOfLife o false].map (event s g)) =
      ((m.splitCleanup none old).1, (m.splitCleanup none old).2 ++ [.endOfLife o false]) := by
  obtain ⟨σ, h⟩ := split_append m old none
  have one : m.splitCleanup σ ([EvKind.endOfLife o false].map (event s g)) = ([], [.endOfLife o false]) := by
    rw [List.map_singleton, split_cons]
    show (match nextOf m σ (.endOfLife o false) with
      | some owed' => _
      | none => _) = _
    rw [next_life un]
    simp [Machine.splitCleanup, event]
  rw [h, one, List.append_nil]

theorem split_ends {m : Machine P} {o : ObjId} (s g : StrandId) : ∀ ks : List EvKind,
    (∀ k ∈ ks, (∃ a, k = .free a) ∨ ∃ x, k = .handleEnd x) →
    m.splitCleanup (some (o, true)) (ks.map (event s g)) = ([], ks)
  | [], _ => by simp [Machine.splitCleanup]
  | k :: ks, all => by
    have rest := split_ends (m := m) (o := o) s g ks fun k' hk => all k' (List.mem_cons_of_mem _ hk)
    have next : nextOf m (some (o, true)) k = some (some (o, true)) := by
      rcases all k List.mem_cons_self with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    rw [List.map_cons, split_cons]
    show (match nextOf m (some (o, true)) k with
      | some owed' => _
      | none => _) = _
    rw [next]
    simp [rest, event]

/-- The events of the release of an object's root right after its end of life
are the cleanup's. -/
theorem split_release {m : Machine P} {o : ObjId} {p : Place} {walk : Owned → List ObjId} {h : Held}
    (un : m.unshared o = true) (clean : m.cleanupObject? p = some o) (s g : StrandId) (old : List Event)
    (last : old.getLast?.map (·.kind) = some (.endOfLife o false)) :
    m.splitCleanup none (old ++ (releaseEvents p walk h).map (event s g)) =
      ((m.splitCleanup none old).1, (m.splitCleanup none old).2 ++ releaseEvents p walk h) := by
  obtain ⟨e, found, kind⟩ := Option.map_eq_some_iff.mp last
  obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp found
  obtain ⟨σ, split⟩ := split_append m init none
  have life : ∀ es, m.splitCleanup σ (e :: es) = ((m.splitCleanup (some (o, false)) es).1,
      .endOfLife o false :: (m.splitCleanup (some (o, false)) es).2) := by
    intro es
    rw [split_cons, kind, next_life un]
  have tail : ∀ k ∈ freed h ++ (ReplayOwed.walked walk h).map .handleEnd,
      (∃ a, k = EvKind.free a) ∨ ∃ x, k = EvKind.handleEnd x := by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · cases h with
      | owned v =>
        simp only [freed] at hk
        split at hk
        · cases hk
        · exact .inl ⟨_, List.mem_singleton.mp hk⟩
      | ref | range => cases hk
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
      exact .inr ⟨x, rfl⟩
  have new : m.splitCleanup (some (o, false)) ((releaseEvents p walk h).map (event s g)) =
      ([], releaseEvents p walk h) := by
    unfold releaseEvents
    rw [List.map_cons, split_cons]
    show (match nextOf m (some (o, false)) (.access { kind := .consume, place := p }) with
      | some owed' => _
      | none => _) = _
    have next : nextOf m (some (o, false)) (.access { kind := .consume, place := p }) = some (some (o, true)) := by
      simp [nextOf, clean]
    rw [next]
    dsimp only
    rw [split_ends s g _ tail] <;> rfl
  rw [List.append_assoc, split, split]
  show (_ ++ (m.splitCleanup σ (e :: (releaseEvents p walk h).map (event s g))).1,
    _ ++ (m.splitCleanup σ (e :: (releaseEvents p walk h).map (event s g))).2) = _
  rw [life, life, new]
  simp [Machine.splitCleanup]

/-! ## The events of a step beside the others -/

theorem events_new {t t' : Array Event} {s g : StrandId} {ks : List EvKind}
    (h : t'.toList = t.toList ++ ks.map (event s g)) (x : StrandId) :
    strandEvents t' x = strandEvents t x ++ if x = s then ks.map (event s g) else [] := by
  unfold strandEvents
  rw [h, List.filter_append]
  congr 1
  split
  · rename_i e
    subst e
    refine List.filter_eq_self.mpr fun a ha => ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    simp [event, Event.source]
  · rename_i e
    refine List.filter_eq_nil_iff.mpr fun a ha => ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    have e' : ¬ s = x := fun h => e h.symm
    simp [event, Event.source, e']

theorem flat_apart {f f' : StrandId → List EvKind} : ∀ {T : List StrandId}, (∀ x ∈ T, f' x = f x) →
    T.flatMap f' = T.flatMap f
  | [], _ => rfl
  | x :: T, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flat_apart fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem flat_one {f f' : StrandId → List EvKind} {s : StrandId} {ks : List EvKind}
    (here : f' s = f s ++ ks) (other : ∀ x, x ≠ s → f' x = f x) (k : EvKind) :
    ∀ {T : List StrandId}, T.Nodup → s ∈ T → (T.flatMap f').count k = (T.flatMap f).count k + ks.count k
  | x :: T, nd, mem => by
    obtain ⟨out, nd⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons, List.flatMap_cons, List.count_append, List.count_append]
    by_cases e : x = s
    · subst e
      rw [here, List.count_append, flat_apart (f := f) fun y hy => other y fun e => out (e ▸ hy)]
      omega
    · have rest := flat_one here other k nd ((List.mem_cons.mp mem).resolve_left fun h => e h.symm)
      rw [other x e, rest]
      omega

theorem flat_perm {f : StrandId → List EvKind} (k : EvKind) {T T' : List StrandId} (h : T.Perm T') :
    (T.flatMap f).count k = (T'.flatMap f).count k := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.flatMap_cons, List.flatMap_cons, List.count_append, List.count_append, ih]
  | swap x y l =>
    simp only [List.flatMap_cons, List.count_append]
    omega
  | trans _ _ a b => exact a.trans b

/-- A strand's events of a cleanup add to the cleanups' events by kind. -/
theorem cleanup_count {n n' : Machine P} {s g : StrandId} {ks : List EvKind} (nonempty : ks ≠ [])
    (h : n'.trace.toList = n.trace.toList ++ ks.map (event s g))
    (here : (n'.splitCleanup none (unrecorded (strandEvents n'.trace s))).2 =
      (n.splitCleanup none (unrecorded (strandEvents n.trace s))).2 ++ ks)
    (other : ∀ x, x ≠ s → (n'.splitCleanup none (unrecorded (strandEvents n'.trace x))).2 =
      (n.splitCleanup none (unrecorded (strandEvents n.trace x))).2) (k : EvKind) :
    n'.cleanupEvents.count k = n.cleanupEvents.count k + ks.count k := by
  unfold Machine.cleanupEvents
  have nodup := fun l : List StrandId => SelectProof.nodup_eraseDups l.length l (Nat.le_refl _)
  have names : ∀ x, x ∈ (n'.trace.toList.map (·.strand)).eraseDups ↔
      x = s ∨ x ∈ (n.trace.toList.map (·.strand)).eraseDups := by
    intro x
    rw [List.mem_eraseDups, List.mem_eraseDups, h, List.map_append, List.mem_append]
    constructor
    · rintro (old | new)
      · exact .inr old
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp new
        obtain ⟨k', _, rfl⟩ := List.mem_map.mp he
        exact .inl rfl
    · rintro (rfl | old)
      · obtain ⟨k', ks', rfl⟩ := List.exists_cons_of_ne_nil nonempty
        exact .inr (by simp [event])
      · exact .inl old
  by_cases mem : s ∈ (n.trace.toList.map (·.strand)).eraseDups
  · have same : (n'.trace.toList.map (·.strand)).eraseDups.Perm (n.trace.toList.map (·.strand)).eraseDups :=
      (List.perm_ext_iff_of_nodup (nodup _) (nodup _)).mpr fun x => by
        rw [names]
        exact ⟨fun h => h.elim (fun e => e ▸ mem) id, .inr⟩
    rw [flat_perm k same]
    exact flat_one here other k (nodup _) mem
  · have same : (n'.trace.toList.map (·.strand)).eraseDups.Perm
        (s :: (n.trace.toList.map (·.strand)).eraseDups) :=
      (List.perm_ext_iff_of_nodup (nodup _) (List.nodup_cons.mpr ⟨mem, nodup _⟩)).mpr fun x => by
        rw [names, List.mem_cons]
    have none : strandEvents n.trace s = [] := by
      refine List.filter_eq_nil_iff.mpr fun e he own => mem ?_
      rw [List.mem_eraseDups]
      refine List.mem_map.mpr ⟨e, he, ?_⟩
      have src : e.source = .strand s := by simpa using own
      unfold Event.source at src
      split at src
      · split at src <;> cases src
      · exact StepSource.strand.inj src
    rw [flat_perm k same, List.flatMap_cons, List.count_append, here, none,
      flat_apart (f := fun x => (n.splitCleanup .none (unrecorded (strandEvents n.trace x))).2)
        fun x hx => other x fun e => mem (e ▸ hx)]
    simp only [unrecorded_nil, Machine.splitCleanup, List.nil_append]
    omega

/-! ## The view of a machine -/

/-- Every step the strands owe. -/
def owedAll (n : Machine P) : List Pending := n.strands.flatMap (·.pending)

/-- What a machine shows of its cleanups. -/
def view (n : Machine P) : View where
  root := n.store.root?
  obj := n.obj?
  walk := n.walk?
  owed x := if n.unshared x = true then (owedAll n).find? (n.cleans x) else none
  seen k := n.cleanupEvents.count k

theorem unshared_iff {n : Machine P} {x : ObjId} :
    n.unshared x = true ↔ ∃ ob, n.obj? x = some ob ∧ ob.kind ≠ .shared := by
  unfold Machine.unshared
  cases n.obj? x <;> simp

/-- An entry that is a cleanup is the cleanup of an object. -/
theorem entry_cleans {n : Machine P} {q : Pending} (h : n.cleanupEntry q = true) :
    ∃ x, n.unshared x = true ∧ n.cleans x q = true := by
  cases q with
  | drop a => simp [Machine.cleanupEntry] at h
  | endOfLife o r => exact ⟨o, h, by simp [Machine.cleans]⟩
  | release p w =>
    simp only [Machine.cleanupEntry] at h
    cases e : n.cleanupObject? p with
    | none => simp [e] at h
    | some x => exact ⟨x, by simpa [e] using h, by simp [Machine.cleans, e]⟩

theorem cleans_entry {n : Machine P} {q : Pending} {x : ObjId} (un : n.unshared x = true)
    (h : n.cleans x q = true) : n.cleanupEntry q = true := by
  cases q with
  | drop a => simp [Machine.cleans] at h
  | endOfLife o r =>
    have e : o = x := by simpa [Machine.cleans] using h
    subst e
    exact un
  | release p w =>
    have e : n.cleanupObject? p = some x := by simpa [Machine.cleans] using h
    simp [Machine.cleanupEntry, e, un]

theorem mem_owedAll {n : Machine P} {q : Pending} : q ∈ owedAll n ↔ ∃ st ∈ n.strands, q ∈ st.pending :=
  List.mem_flatMap

theorem unshared_root {n : Machine P} {x : ObjId} {ob : Obj} {p : Place} (h : n.cleanupObject? p = some x)
    (hx : n.obj? x = some ob) (un : ob.kind ≠ .shared) : p.root = .frozen x ∨ p.root = .word x := by
  obtain ⟨ob', found, _, _, rfl⟩ := ReplayCleanup.cleanup_some h
  obtain rfl := Option.some.inj (hx.symm.trans found)
  cases k : ob.kind with
  | shared => exact absurd k un
  | frozen => exact .inl rfl
  | word => exact .inr rfl

theorem goodView {n : Machine P} (g : n.Cleanable) : (view n).Good := by
  refine ⟨⟨n.store, g.distinct.roots, fun _ => rfl, fun x ob hx lv => ?_⟩, fun r h hr x hx => ?_,
    fun r h hr un x hx => ?_, g.owned.objects, fun o q owes => ?_⟩
  · exact g.counted x ob hx lv
  · exact g.owned.live _ (StrandLocal.mem_of_root? hr) x hx
  · obtain ⟨ob, ho, _⟩ := g.owned.live _ (StrandLocal.mem_of_root? hr) x hx
    refine ⟨ob, ho, fun k => ?_⟩
    have no := List.any_eq_false.mp (g.noShared r h hr un) x hx
    simp [ho, k] at no
  · have owes' : (if n.unshared o = true then (owedAll n).find? (n.cleans o) else none) = some q := owes
    split at owes'
    · rename_i un
      have cl : n.cleans o q = true := List.find?_some owes'
      obtain ⟨st, hst, hq⟩ := mem_owedAll.mp (List.mem_of_find?_eq_some owes')
      have res := (g.owned.queued st hst q hq (cleans_entry un cl)).2
      cases q with
      | drop a => simp [Machine.cleans] at cl
      | endOfLife x r =>
        have e : x = o := by simpa [Machine.cleans] using cl
        subst e
        obtain ⟨rfl, ob, walk, ho, lv, zero, hw, _⟩ := res
        obtain ⟨ob', ho', k⟩ := unshared_iff.mp un
        obtain rfl := Option.some.inj (ho.symm.trans ho')
        exact .inl ⟨ob, walk, owes, ho, zero, k, lv, hw⟩
      | release p walk =>
        have e : n.cleanupObject? p = some o := by simpa [Machine.cleans] using cl
        obtain ⟨ob, ho, dead, zero, rfl⟩ := ReplayCleanup.cleanup_some e
        obtain ⟨ob', ho', k⟩ := unshared_iff.mp un
        obtain rfl := Option.some.inj (ho.symm.trans ho')
        obtain ⟨perm, root⟩ := res
        cases value : n.store.root? (ob.kind.root o) with
        | none => exact absurd value (root o ob ho dead rfl)
        | some h =>
          refine .inr ⟨ob, walk, h, owes, ho, zero, k, dead, value, ?_⟩
          cases h with
          | owned v => exact perm v value
          | ref | range => exact List.Perm.refl _
    · cases owes'

/-! ## One step of a cleanup -/

/-- What the first owed cleanup step of strand `st` does, `n₀` being the machine
before its queue is set and `w` the view after the step. -/
structure Moved (n : Machine P) (st : Strand P) (o : ObjId) (x : Pending) (ks : List EvKind)
    (pend : List Pending) (n₀ : Machine P) (w : View) : Prop where
  shape : n₀ = { n with store := n₀.store, objects := n₀.objects, trace := n₀.trace }
  acts : n₀.store.acts = n.store.acts
  ids : n₀.objects.map (·.1) = n.objects.map (·.1)
  trace : n₀.trace.toList = n.trace.toList ++ ks.map (event st.id (n.originOf st.id))
  nonempty : ks ≠ []
  run : ∀ rest, ∃ e, pendingStep n { st with pending := rest } x =
    .next (n₀.setStrand { st with pending := pend ++ rest }) e
  others : ∀ y, n₀.obj? y = n.obj? y ∨ ∃ ob ob', n.obj? y = some ob ∧ n₀.obj? y = some ob' ∧
    ob.live = true ∧ ob.kind ≠ .shared ∧ ob'.kind = ob.kind
  step : (view n).step o = some w
  root : ∀ r, n₀.store.root? r = w.root r
  obj : ∀ y, n₀.obj? y = w.obj y
  walk : ∀ y, n.walk? y = w.walk y
  seen : ∀ k, n.cleanupEvents.count k + ks.count k = w.seen k
  plain : ∀ k ∈ ks, k.plain = true
  split : n₀.splitCleanup none
      (unrecorded (strandEvents n.trace st.id) ++ ks.map (event st.id (n.originOf st.id))) =
    ((n₀.splitCleanup none (unrecorded (strandEvents n.trace st.id))).1,
      (n₀.splitCleanup none (unrecorded (strandEvents n.trace st.id))).2 ++ ks)
  /-- What is owed of each object's cleanup: only what the step brings, or what
  was owed. -/
  owes : ∀ y, n.unshared y = true →
    ((∀ A B, owedAll n = A ++ x :: B → ∀ q ∈ A ++ B, n.cleans y q = false) ∧
      pend.countP (n₀.cleans y) ≤ 1 ∧ pend.find? (n₀.cleans y) = w.owed y) ∨
    (n.cleans y x = false ∧ (∀ q ∈ pend, n₀.cleans y q = false) ∧ (view n).owed y = w.owed y)
  entries : ∀ q ∈ pend, n₀.cleanupEntry q = true
  brings : ∀ y r, x = .endOfLife y r → pend ≠ []
  /-- A release it brings is of the root of the object whose life it ended. -/
  follows : ∀ q w', Pending.release q w' ∈ pend → pend = [.release q w'] ∧ n₀.cleanupObject? q = some o ∧
    ks = [.endOfLife o false]
  counted : ∀ y ob', n₀.obj? y = some ob' → ob'.live = true → ∃ ob, n.obj? y = some ob ∧ ob.live = true ∧
    ob.handles + (storeHandles n₀.store).count y = ob'.handles + (storeHandles n.store).count y
  lives : ∀ y b, EvKind.endOfLife y b ∈ ks → ∃ ob, n₀.obj? y = some ob ∧ ob.live = false

/-- The first owed cleanup of a strand's queue. -/
structure First (n : Machine P) (st : Strand P) (before : List Pending) (x : Pending)
    (after : List Pending) : Prop where
  mem : st ∈ n.strands
  queue : st.pending = before ++ x :: after
  plain : ∀ q ∈ before, n.cleanupEntry q = false
  entry : n.cleanupEntry x = true

theorem First.owed {n : Machine P} {st : Strand P} {before after : List Pending} {x : Pending}
    (h : First n st before x after) : x ∈ owedAll n :=
  mem_owedAll.mpr ⟨st, h.mem, by rw [h.queue]; exact List.mem_append_right _ List.mem_cons_self⟩

theorem owed_first {n : Machine P} (g : n.Cleanable) {q : Pending} {o : ObjId} (mem : q ∈ owedAll n)
    (un : n.unshared o = true) (cl : n.cleans o q = true) : (view n).owed o = some q := by
  show (if n.unshared o = true then (owedAll n).find? (n.cleans o) else none) = some q
  rw [ite_eq_left un]
  exact find_only (g.once o un) mem cl

/-- An object of whose cleanup nothing is owed is none of an entry's. -/
theorem owed_none {n : Machine P} {o : ObjId} (un : n.unshared o = true) (no : (view n).owed o = none)
    {q : Pending} (mem : q ∈ owedAll n) : n.cleans o q = false := by
  have no' : (if n.unshared o = true then (owedAll n).find? (n.cleans o) else none) = none := no
  rw [ite_eq_left un] at no'
  simpa using List.find?_eq_none.mp no' q mem

/-- The end of life of an object, as `Moved`. -/
theorem moved_end {n : Machine P} (g : n.Cleanable) {st : Strand P} {o : ObjId} {ob : Obj}
    {walk : Owned → List ObjId} (mem : Pending.endOfLife o none ∈ owedAll n)
    (at' : (view n).EndOwed o ob walk) :
    ∃ n₀, Moved n st o (.endOfLife o none) [.endOfLife o false] [.release ⟨ob.kind.root o, []⟩ walk] n₀
      ((view n).afterEnd o ob walk) := by
  have ho : n.obj? o = some ob := at'.obj
  have un : n.unshared o = true := unshared_iff.mpr ⟨ob, ho, at'.kind⟩
  have made := lifeMakes g.recorded st.id ho at'.live at'.walks
  obtain ⟨n₀, hn⟩ : ∃ m : Machine P, m = { n with
      objects := (n.setObj o { ob with live := false }).objects
      trace := n.trace ++ ([EvKind.endOfLife o false].map (event st.id (n.originOf st.id))).toArray } := ⟨_, rfl⟩
  rw [← hn] at made
  have obj : ∀ y, n₀.obj? y = if y = o then some { ob with live := false } else n.obj? y := by
    intro y
    have h := ReplayOwed.obj_set n o { ob with live := false } y
    subst hn
    refine Eq.trans (show _ = (n.setObj o { ob with live := false }).obj? y from rfl) (h.trans ?_)
    by_cases e : y = o
    · subst e
      simp [ho]
    · cases n.obj? y <;> simp [e]
  have store : n₀.store = n.store := by rw [hn]
  have here : n₀.obj? o = some { ob with live := false } := by rw [obj, ite_eq_left rfl]
  have un₀ : n₀.unshared o = true := unshared_iff.mpr ⟨_, here, at'.kind⟩
  have clean : n₀.cleanupObject? ⟨ob.kind.root o, []⟩ = some o :=
    ReplayCleanup.cleanup_clean (ob := { ob with live := false }) here rfl at'.zero
  have released : ∀ y, n₀.cleans y (.release ⟨ob.kind.root o, []⟩ walk) = (o == y) := by
    intro y
    simp only [Machine.cleans, clean]
    by_cases e : o = y <;> simp [e]
  refine ⟨n₀, ?_⟩
  refine {
    shape := by rw [hn]
    acts := by rw [store]
    ids := by rw [hn]; exact (Settled.setObj n o { ob with live := false }).objects
    trace := by rw [hn]; exact FrameStep.trace_toList_append _ _
    nonempty := by simp
    run := fun rest => ⟨[], by simp only [pendingStep, made]⟩
    others := fun y => ?_
    step := View.step_end at'
    root := fun r => by rw [store]; rfl
    obj := fun y => by rw [obj]; rfl
    walk := fun _ => rfl
    seen := fun _ => rfl
    plain := fun k hk => by rw [List.mem_singleton.mp hk]; rfl
    split := split_end un₀ _ _ _
    owes := fun y uy => ?_
    entries := fun q hq => ?_
    brings := fun _ _ _ => by simp
    follows := fun q w' hq => ?_
    counted := fun y ob' hy lv => ?_
    lives := fun y b hy => ?_ }
  · by_cases e : y = o
    · subst e
      exact .inr ⟨ob, _, ho, here, at'.live, at'.kind, rfl⟩
    · exact .inl (by rw [obj, ite_eq_right e])
  · by_cases e : y = o
    · subst e
      refine .inl ⟨fun A B split q hq => ?_, ?_, ?_⟩
      · have most := g.once y un
        rw [show n.strands.flatMap (·.pending) = A ++ .endOfLife y none :: B from split] at most
        have apart := alone most (by simp [Machine.cleans])
        rcases List.mem_append.mp hq with hq | hq
        · exact apart.1 q hq
        · exact apart.2 q hq
      · simp [released]
      · simp [released, View.afterEnd_owed]
    · have e' : ¬ o = y := fun h => e h.symm
      refine .inr ⟨by simp [Machine.cleans, e'], fun q hq => ?_, ?_⟩
      · rw [List.mem_singleton.mp hq, released]
        simp [e']
      · rw [View.afterEnd_owed, ite_eq_right e]
  · rw [List.mem_singleton.mp hq]
    exact cleans_entry un₀ (by simp [released])
  · have e := List.mem_singleton.mp hq
    refine ⟨by rw [e], ?_, rfl⟩
    injection e with e _
    rw [e]
    exact clean
  · rw [obj] at hy
    split at hy
    · cases hy
      simp at lv
    · exact ⟨ob', hy, lv, by rw [store]⟩
  · have e := List.mem_singleton.mp hy
    injection e with e _
    subst e
    exact ⟨_, here, rfl⟩

/-- The release of an object's root, as `Moved`. -/
theorem moved_release {n : Machine P} (g : n.Cleanable) {st : Strand P} {o : ObjId} {ob : Obj}
    {walk : Owned → List ObjId} {h : Held}
    (mem : Pending.release ⟨ob.kind.root o, []⟩ walk ∈ owedAll n)
    (last : (strandEvents n.trace st.id).getLast?.map (·.kind) = some (.endOfLife o false))
    (at' : (view n).ReleaseOwed o ob walk h) :
    ∃ pend n₀, Moved n st o (.release ⟨ob.kind.root o, []⟩ walk)
      (releaseEvents ⟨ob.kind.root o, []⟩ walk h) pend n₀
      ((view n).afterRelease o ⟨ob.kind.root o, []⟩ walk h) := by
  have good := goodView g
  have ho : n.obj? o = some ob := at'.obj
  have un : n.unshared o = true := unshared_iff.mpr ⟨ob, ho, at'.kind⟩
  have value : n.store.root? (ob.kind.root o) = some h := at'.root
  have out := at'.out good at'.obj at'.zero
  have zero : ∀ y, y ∉ ReplayOwed.walked walk h → (ReplayOwed.walked walk h).count y = 0 :=
    fun y => List.count_eq_zero.mpr
  obtain ⟨t₀, objs, tr, pend, made, first, gone⟩ := releaseMakes g.recorded st.id value fun y => by
    by_cases hy : y ∈ ReplayOwed.walked walk h
    · obtain ⟨ob', found, _, _, most⟩ := at'.handle good hy
      have found' : n.obj? y = some ob' := found
      simpa [Machine.outstanding, found'] using most
    · rw [zero y hy]
      exact Nat.zero_le _
  obtain ⟨n₀, hn⟩ : ∃ m : Machine P, m = { n with
      store := n.store.setRoot (ob.kind.root o) none, objects := objs, trace := tr } := ⟨_, rfl⟩
  rw [← hn] at made
  have obj : ∀ y, n₀.obj? y = (n.obj? y).map fun b => less b ((ReplayOwed.walked walk h).count y) := by
    intro y
    subst hn
    exact gone.obj y
  have still : ∀ y, y ∉ ReplayOwed.walked walk h → n₀.obj? y = n.obj? y := by
    intro y hy
    rw [obj, zero y hy]
    cases n.obj? y <;> simp [less_zero]
  have clean₀ : n₀.cleanupObject? ⟨ob.kind.root o, []⟩ = some o :=
    ReplayCleanup.cleanup_clean ((still o out).trans ho) at'.dead at'.zero
  have un₀ : n₀.unshared o = true := unshared_iff.mpr ⟨ob, (still o out).trans ho, at'.kind⟩
  have store : n₀.store = n.store.setRoot (ob.kind.root o) none := by rw [hn]
  have acts : (n.store.setRoot (ob.kind.root o) none).acts = n.store.acts := rfl
  have cleanEnd : ∀ y q, q ∈ pend → n₀.cleans y q = endsLife y q := by
    intro y q hq
    obtain ⟨x, rfl⟩ := gone.only q hq
    rfl
  have lasts : ∀ y, pend.countP (n₀.cleans y) =
      if Lasts n.obj? (ReplayOwed.walked walk h) y then 1 else 0 := by
    intro y
    rw [(same_find fun q hq => cleanEnd y q hq).2]
    exact gone.owes y
  have run : ∀ rest, ∃ e, pendingStep n { st with pending := rest } (.release ⟨ob.kind.root o, []⟩ walk) =
      .next (n₀.setStrand { st with pending := pend ++ rest }) e := by
    intro rest
    simp only [pendingStep, made]
    exact ⟨_, rfl⟩
  refine ⟨pend, n₀, {
    shape := by rw [hn]
    acts := by rw [store]; exact acts
    ids := by rw [hn]; exact gone.ids
    trace := ?_
    nonempty := by simp [releaseEvents]
    run := run
    others := fun y => ?_
    step := View.step_release at'
    root := fun r => ?_
    obj := fun y => by rw [obj]; rfl
    walk := fun _ => rfl
    seen := fun _ => rfl
    plain := releaseEvents_plain _ _ _
    split := split_release un₀ clean₀ _ _ _ (last_unrecorded last)
    owes := fun y uy => ?_
    entries := fun q hq => ?_
    brings := fun _ _ e => by cases e
    follows := fun q w' hq => ?_
    counted := fun y ob' hy lv => ?_
    lives := fun y b hy => ?_ }⟩
  · have t : n₀.trace.toList = tr.toList := by rw [hn]
    rw [t, gone.trace]
    show t₀.toList ++ _ = _
    rw [first, List.append_assoc]
    simp [releaseEvents, Machine.originOf, Machine.strand?]
  · by_cases hy : y ∈ ReplayOwed.walked walk h
    · obtain ⟨ob', found, lv, k, _⟩ := at'.handle good hy
      have found' : n.obj? y = some ob' := found
      exact .inr ⟨ob', less ob' ((ReplayOwed.walked walk h).count y), found', by rw [obj, found']; rfl, lv, k, rfl⟩
    · exact .inl (still y hy)
  · rw [store, View.afterRelease_root]
    by_cases e : r = ob.kind.root o
    · subst e
      rw [Store.root?_setRoot_self, ite_eq_left rfl]
    · rw [Store.root?_setRoot_other _ _ e, ite_eq_right e]
      rfl
  · by_cases e : y = o
    · subst e
      refine .inl ⟨fun A B split q hq => ?_, ?_, ?_⟩
      · have most := g.once y un
        rw [show n.strands.flatMap (·.pending) = A ++ .release ⟨ob.kind.root y, []⟩ walk :: B from split] at most
        have clean : n.cleanupObject? ⟨ob.kind.root y, []⟩ = some y :=
          ReplayCleanup.cleanup_clean ho at'.dead at'.zero
        have apart := alone most (by simp [Machine.cleans, clean])
        rcases List.mem_append.mp hq with hq | hq
        · exact apart.1 q hq
        · exact apart.2 q hq
      · rw [lasts, ite_eq_right fun l => out l.1]
        exact Nat.zero_le _
      · rw [View.afterRelease_owed, ite_eq_left rfl]
        refine List.find?_eq_none.mpr fun q hq cl => ?_
        have none := lasts y
        rw [ite_eq_right fun l => out l.1] at none
        have pos : 0 < pend.countP (n₀.cleans y) := List.countP_pos_iff.mpr ⟨q, hq, cl⟩
        omega
    · by_cases l : Lasts n.obj? (ReplayOwed.walked walk h) y
      · obtain ⟨ob', found, lv, k, most⟩ := at'.handle good l.1
        have found' : n.obj? y = some ob' := found
        have one := lasts y
        rw [ite_eq_left l] at one
        refine .inl ⟨fun A B split q hq => ?_, by omega, ?_⟩
        · have no : (view n).owed y = none := by
            cases owes : (view n).owed y with
            | none => rfl
            | some z =>
              have pos : 0 < (ReplayOwed.walked walk h).count y := List.count_pos_iff.mpr l.1
              rcases good.owed y z owes with ⟨ob'', _, a⟩ | ⟨ob'', _, _, a⟩
              · obtain rfl := Option.some.inj (found.symm.trans a.obj)
                have z := a.zero
                omega
              · obtain rfl := Option.some.inj (found.symm.trans a.obj)
                have z := a.zero
                omega
          refine owed_none uy no ?_
          rw [split]
          rcases List.mem_append.mp hq with hq | hq
          · exact List.mem_append_left _ hq
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
        · rw [View.afterRelease_owed, ite_eq_right e, ite_eq_left (show Lasts (view n).obj _ y from l)]
          have pos : 0 < pend.countP (n₀.cleans y) := by omega
          obtain ⟨q, hq, cl⟩ := List.countP_pos_iff.mp pos
          rw [find_only (by omega) hq cl]
          obtain ⟨x, rfl⟩ := gone.only q hq
          have ex : x = y := by simpa [Machine.cleans] using cl
          rw [ex]
      · refine .inr ⟨?_, fun q hq => ?_, ?_⟩
        · have clean : n.cleanupObject? ⟨ob.kind.root o, []⟩ = some o :=
            ReplayCleanup.cleanup_clean ho at'.dead at'.zero
          have e' : ¬ o = y := fun h => e h.symm
          simp [Machine.cleans, clean, e']
        · have none := lasts y
          rw [ite_eq_right l] at none
          cases cl : n₀.cleans y q with
          | false => rfl
          | true =>
            have pos : 0 < pend.countP (n₀.cleans y) := List.countP_pos_iff.mpr ⟨q, hq, cl⟩
            omega
        · rw [View.afterRelease_owed, ite_eq_right e, ite_eq_right (show ¬ Lasts (view n).obj _ y from l)]
  · obtain ⟨x, rfl⟩ := gone.only q hq
    have pos : 0 < pend.countP (n₀.cleans x) := List.countP_pos_iff.mpr ⟨_, hq, by simp [Machine.cleans]⟩
    rw [lasts] at pos
    have l : Lasts n.obj? (ReplayOwed.walked walk h) x := by
      by_cases l : Lasts n.obj? (ReplayOwed.walked walk h) x
      · exact l
      · rw [ite_eq_right l] at pos
        omega
    obtain ⟨ob', found, lv, k, _⟩ := at'.handle good l.1
    have found' : n.obj? x = some ob' := found
    exact unshared_iff.mpr ⟨less ob' ((ReplayOwed.walked walk h).count x), by rw [obj, found']; rfl, k⟩
  · obtain ⟨x, e⟩ := gone.only _ hq
    cases e
  · rw [obj] at hy
    obtain ⟨was, hw, rfl⟩ := Option.map_eq_some_iff.mp hy
    refine ⟨was, hw, lv, ?_⟩
    have left := HandleCount.set_count g.distinct.roots (ob.kind.root o) none y
    rw [value] at left
    simp only [HandleCount.heldCount] at left
    have most := good.single at'.root hw lv
    rw [store, at'.perm.count_eq]
    simp only [less]
    omega
  · exfalso
    simp only [releaseEvents, List.mem_cons, List.mem_append, List.mem_map, reduceCtorEq, false_or, and_false,
      exists_false, or_false] at hy
    cases h with
    | owned v =>
      simp only [freed] at hy
      split at hy <;> simp at hy
    | ref | range => simp [freed] at hy

/-! ## What a step leaves of the machine -/

section Kept

variable {n n₀ : Machine P} {st : Strand P} {o : ObjId} {x : Pending} {ks : List EvKind} {pend : List Pending}
  {w : View}

theorem Moved.unshared (h : Moved n st o x ks pend n₀ w) (y : ObjId) : n₀.unshared y = n.unshared y := by
  unfold Machine.unshared
  rcases h.others y with e | ⟨ob, ob', e, e', _, _, k⟩
  · rw [e]
  · rw [e, e']
    simp [k]

/-- An object whose life had ended is as it was. -/
theorem Moved.dead (h : Moved n st o x ks pend n₀ w) {y : ObjId} {ob : Obj} (hy : n.obj? y = some ob)
    (dead : ob.live = false) : n₀.obj? y = n.obj? y := by
  rcases h.others y with e | ⟨ob', _, e, _, lv, _⟩
  · exact e
  · obtain rfl := Option.some.inj (hy.symm.trans e)
    rw [dead] at lv
    cases lv

/-- The root of a frozen or one-word object is no shared object's state. -/
theorem state_none {m : Machine P} {p : Place} {y : ObjId} (hp : p.root = .state y) {ob : Obj}
    (hy : m.obj? y = some ob) (un : ob.kind ≠ .shared) : m.cleanupObject? p = none := by
  cases e : m.cleanupObject? p with
  | none => rfl
  | some z =>
    obtain ⟨ob', found, _, _, rfl⟩ := ReplayCleanup.cleanup_some e
    cases k : ob'.kind with
    | shared =>
      rw [k] at hp
      have same : z = y := Root.state.inj hp
      subst same
      obtain rfl := Option.some.inj (hy.symm.trans found)
      exact absurd k un
    | frozen =>
      rw [k] at hp
      cases hp
    | word =>
      rw [k] at hp
      cases hp

/-- A release that was owed is the cleanup of the object it was of. -/
theorem Moved.release (h : Moved n st o x ks pend n₀ w) (g : n.Cleanable) {p : Place} {walk : Owned → List ObjId}
    (mem : Pending.release p walk ∈ owedAll n) : n₀.cleanupObject? p = n.cleanupObject? p := by
  obtain ⟨st', hst, hq⟩ := mem_owedAll.mp mem
  obtain ⟨b, a, split⟩ := List.append_of_mem hq
  have held : ∀ y, p.root = .frozen y ∨ p.root = .word y → n₀.obj? y = n.obj? y := by
    intro y hy
    obtain ⟨ob, found, dead, _⟩ := ReplayCleanup.cleanup_some (g.follows st' hst b a p walk y split hy).1
    exact h.dead found dead
  cases hr : p.root with
  | binding a' name => rw [ReplayCleanup.cleanup_binding hr, ReplayCleanup.cleanup_binding hr]
  | constant c => simp [Machine.cleanupObject?, hr]
  | state y =>
    rcases h.others y with e | ⟨ob, ob', e, e', _, k, k'⟩
    · simp [Machine.cleanupObject?, hr, e]
    · rw [state_none hr e k, state_none hr e' (by rw [k']; exact k)]
  | frozen y => simp [Machine.cleanupObject?, hr, held y (.inl hr)]
  | word y => simp [Machine.cleanupObject?, hr, held y (.inr hr)]

theorem Moved.cleans (h : Moved n st o x ks pend n₀ w) (g : n.Cleanable) {q : Pending} (mem : q ∈ owedAll n)
    (y : ObjId) : n₀.cleans y q = n.cleans y q := by
  cases q with
  | drop a => rfl
  | endOfLife o' r => rfl
  | release p walk => simp only [Machine.cleans, h.release g mem]

theorem Moved.entry (h : Moved n st o x ks pend n₀ w) (g : n.Cleanable) {q : Pending} (mem : q ∈ owedAll n) :
    n₀.cleanupEntry q = n.cleanupEntry q := by
  have un : n₀.unshared = n.unshared := funext h.unshared
  cases q with
  | drop a => rfl
  | endOfLife o' r => exact h.unshared o'
  | release p walk => simp only [Machine.cleanupEntry, h.release g mem, un]

/-- Events there were are read as they were. -/
theorem Moved.old (h : Moved n st o x ks pend n₀ w) (g : n.Cleanable) (s : StrandId) :
    n₀.splitCleanup none (unrecorded (strandEvents n.trace s)) =
      n.splitCleanup none (unrecorded (strandEvents n.trace s)) := by
  refine split_same h.unshared _ _ (fun e he y b kind => ?_) (by simp)
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he
  have he := (List.mem_filter.mp he).1
  have kind : e.kind = .endOfLife y b := EvKind.of_clear kind (by simp)
  obtain ⟨ob, found, dead⟩ := g.lives s e he y b kind
  exact h.dead found dead

theorem Moved.strands (h : Moved n st o x ks pend n₀ w) : n₀.strands = n.strands := by
  rw [h.shape]

end Kept

theorem replaced_mid {L₁ L₂ : List (Strand P)} {st st' : Strand P}
    (nd : ((L₁ ++ st :: L₂).map (·.id)).Nodup) (same : st'.id = st.id) :
    (L₁ ++ st :: L₂).map (fun y => if y.id == st'.id then st' else y) = L₁ ++ st' :: L₂ := by
  rw [List.map_append, List.map_cons] at nd
  obtain ⟨_, two, cross⟩ := List.nodup_append.mp nd
  have out := (List.nodup_cons.mp two).1
  have keep : ∀ L : List (Strand P), (∀ y ∈ L, y.id ≠ st.id) →
      L.map (fun y => if y.id == st'.id then st' else y) = L := by
    intro L apart
    refine (List.map_congr_left fun y hy => ?_).trans (List.map_id _)
    have ne : ¬ y.id = st.id := apart y hy
    simp [same, ne]
  rw [List.map_append, List.map_cons,
    keep L₁ fun y hy => cross _ (List.mem_map_of_mem hy) _ List.mem_cons_self,
    keep L₂ fun y hy e => out (e ▸ List.mem_map_of_mem hy)]
  simp [same]

/-- The step the drain takes at strand `st` where the strand's first cleanup is
`x`, done to a machine whose queue is not set. -/
theorem cleanFirst_runs {n n₀ : Machine P} {st : Strand P} {before after pend : List Pending} {x : Pending}
    {e : List Effect} (f : First n st before x after) (look : n₀.strand? st.id = some st)
    (run : pendingStep n { st with pending := after } x =
      .next (n₀.setStrand { st with pending := pend ++ after }) e) :
    n.cleanFirst st = some (n₀.setStrand { st with pending := before ++ (pend ++ after) }) := by
  have front : (before ++ x :: after).takeWhile (fun p => !n.cleanupEntry p) = before := by
    rw [List.takeWhile_append_of_pos fun q hq => by simp [f.plain q hq], List.takeWhile_cons]
    simp [f.entry]
  unfold Machine.cleanFirst
  dsimp only
  rw [f.queue, front, List.drop_left]
  dsimp only
  rw [run]
  dsimp only
  have got := FrameStep.strand?_setStrand_self n₀ (st := { st with pending := pend ++ after }) rfl look
  rw [got]
  exact congrArg some (setStrand_twice n₀ rfl)

/-- What one step of a cleanup gives: the first owed cleanup step of `st`, of
object `o`, brings `pend` in its place in the queue. -/
structure Cleaned (n : Machine P) (st : Strand P) (before : List Pending) (x : Pending) (after pend : List Pending)
    (o : ObjId) (n₁ : Machine P) : Prop where
  first : n.cleanFirst st = some n₁
  view : (view n).step o = some (view n₁)
  same : n.SameBesideCleanup n₁
  good : n₁.Cleanable
  strands : ∃ L₁ L₂, n.strands = L₁ ++ st :: L₂ ∧
    n₁.strands = L₁ ++ { st with pending := before ++ (pend ++ after) } :: L₂
  look : ∀ s, n₁.strand? s = (n.strand? s).map fun a =>
    if s = st.id then { st with pending := before ++ (pend ++ after) } else a
  entry : ∀ q ∈ owedAll n, n₁.cleanupEntry q = n.cleanupEntry q
  entries : ∀ q ∈ pend, n₁.cleanupEntry q = true
  brings : ∀ y r, x = .endOfLife y r → pend ≠ []
  ids : n₁.objects.map (·.1) = n.objects.map (·.1)

theorem filter_none {f : Pending → Bool} {L : List Pending} (h : ∀ q ∈ L, f q = true) :
    L.filter (fun q => !f q) = [] :=
  List.filter_eq_nil_iff.mpr fun q hq => by simp [h q hq]

theorem filter_as {f f' : Pending → Bool} {L : List Pending} (h : ∀ q ∈ L, f' q = f q) :
    L.filter (fun q => !f' q) = L.filter fun q => !f q :=
  List.filter_congr fun q hq => by rw [h q hq]

/-- A step of a cleanup whose effect is `Moved`. -/
theorem Moved.cleaned {n n₀ : Machine P} {st : Strand P} {before after pend : List Pending} {x : Pending}
    {o : ObjId} {ks : List EvKind} {w : View} (g : n.Cleanable) (f : First n st before x after)
    (h : Moved n st o x ks pend n₀ w) :
    ∃ n₁, Cleaned n st before x after pend o n₁ := by
  have look : n.strand? st.id = some st := strand?_of_nodup g.distinct.strands f.mem
  have look₀ : n₀.strand? st.id = some st := by
    unfold Machine.strand?
    rw [h.strands]
    exact look
  obtain ⟨e, run⟩ := h.run after
  have first := cleanFirst_runs f look₀ run
  obtain ⟨new, hnew⟩ : ∃ z : Strand P, z = { st with pending := before ++ (pend ++ after) } := ⟨_, rfl⟩
  have newId : new.id = st.id := by rw [hnew]
  have newQueue : new.pending = before ++ (pend ++ after) := by rw [hnew]
  rw [← hnew] at first
  obtain ⟨L₁, L₂, strands⟩ := List.append_of_mem f.mem
  have ids := g.distinct.strands
  rw [strands] at ids
  have strands₁ : (n₀.setStrand new).strands = L₁ ++ new :: L₂ := by
    show n₀.strands.map (fun y => if y.id == new.id then new else y) = _
    rw [h.strands, strands]
    exact replaced_mid ids newId
  have others : ∀ y ∈ L₁ ++ L₂, y.id ≠ st.id ∧ y ∈ n.strands := by
    intro y hy
    rw [List.map_append, List.map_cons] at ids
    obtain ⟨_, two, cross⟩ := List.nodup_append.mp ids
    have out := (List.nodup_cons.mp two).1
    rw [strands]
    rcases List.mem_append.mp hy with hy | hy
    · exact ⟨cross _ (List.mem_map_of_mem hy) _ List.mem_cons_self, List.mem_append_left _ hy⟩
    · exact ⟨fun e => out (e ▸ List.mem_map_of_mem hy),
        List.mem_append_right _ (List.mem_cons_of_mem _ hy)⟩
  have split : owedAll n = (L₁.flatMap (·.pending) ++ before) ++ x :: (after ++ L₂.flatMap (·.pending)) := by
    unfold owedAll
    rw [strands, List.flatMap_append, List.flatMap_cons, f.queue]
    simp [List.append_assoc]
  have split₁ : owedAll (n₀.setStrand new) =
      (L₁.flatMap (·.pending) ++ before) ++ (pend ++ (after ++ L₂.flatMap (·.pending))) := by
    unfold owedAll
    rw [strands₁, List.flatMap_append, List.flatMap_cons, newQueue]
    simp [List.append_assoc]
  have wasOwed : ∀ q ∈ (L₁.flatMap (·.pending) ++ before) ++ (after ++ L₂.flatMap (·.pending)), q ∈ owedAll n := by
    intro q hq
    rw [split]
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
  have classes : ∀ y, n₀.unshared y = true →
      (if (n₀.setStrand new).unshared y = true then (owedAll (n₀.setStrand new)).find? ((n₀.setStrand new).cleans y)
        else none) = w.owed y ∧ (owedAll (n₀.setStrand new)).countP ((n₀.setStrand new).cleans y) ≤ 1 := by
    intro y un₀
    have un : n.unshared y = true := (h.unshared y).symm.trans un₀
    rw [ite_eq_left (show (n₀.setStrand new).unshared y = true from un₀), split₁]
    show ((L₁.flatMap (·.pending) ++ before) ++ (pend ++ (after ++ L₂.flatMap (·.pending)))).find? (n₀.cleans y) =
        w.owed y ∧
      ((L₁.flatMap (·.pending) ++ before) ++ (pend ++ (after ++ L₂.flatMap (·.pending)))).countP (n₀.cleans y) ≤ 1
    have same : ∀ q ∈ (L₁.flatMap (·.pending) ++ before) ++ (after ++ L₂.flatMap (·.pending)),
        n₀.cleans y q = n.cleans y q := fun q hq => h.cleans g (wasOwed q hq) y
    rcases h.owes y un with ⟨apart, most, found⟩ | ⟨no, none, found⟩
    · have out := fun q hq => (same q hq).trans (apart _ _ split q hq)
      obtain ⟨a, b⟩ := new_find (pend := pend) (fun q hq => out q (List.mem_append_left _ hq))
        fun q hq => out q (List.mem_append_right _ hq)
      exact ⟨a.trans found, by rw [b]; exact most⟩
    · obtain ⟨a, b⟩ := kept_find (fun q hq => same q (List.mem_append_left _ hq))
        (fun q hq => same q (List.mem_append_right _ hq)) no none
      rw [← split] at a b
      refine ⟨a.trans ?_, by rw [b]; exact g.once y un⟩
      rw [← found]
      show _ = if n.unshared y = true then (owedAll n).find? (n.cleans y) else .none
      rw [ite_eq_left un]
  have trace₁ : (n₀.setStrand new).trace = n₀.trace := rfl
  have here : n₀.splitCleanup none (unrecorded (strandEvents n₀.trace st.id)) =
      ((n.splitCleanup none (unrecorded (strandEvents n.trace st.id))).1,
        (n.splitCleanup none (unrecorded (strandEvents n.trace st.id))).2 ++ ks) := by
    rw [events_new h.trace, ite_eq_left rfl, unrecorded_append, unrecorded_made h.plain, h.split, h.old g]
  have elsewhere : ∀ s, s ≠ st.id → n₀.splitCleanup none (unrecorded (strandEvents n₀.trace s)) =
      n.splitCleanup none (unrecorded (strandEvents n.trace s)) := by
    intro s ne
    rw [events_new h.trace, ite_eq_right ne, List.append_nil, h.old g]
  have own : ∀ s, (n₀.setStrand new).ownEvents s = n.ownEvents s := by
    intro s
    show ((n₀.setStrand new).splitCleanup none (unrecorded (strandEvents n₀.trace s))).1 =
      (n.splitCleanup none (unrecorded (strandEvents n.trace s))).1
    rw [split_set]
    by_cases e : s = st.id
    · rw [e, here]
    · rw [elsewhere s e]
  have counts : ∀ k, (n₀.setStrand new).cleanupEvents.count k = n.cleanupEvents.count k + ks.count k := by
    intro k
    have same : (n₀.setStrand new).cleanupEvents = n₀.cleanupEvents := by
      unfold Machine.cleanupEvents
      simp only [split_set] <;> rfl
    rw [same]
    exact cleanup_count (n := n) (n' := n₀) h.nonempty h.trace (congrArg Prod.snd here)
      (fun s ne => congrArg Prod.snd (elsewhere s ne)) k
  have viewed : view (n₀.setStrand new) = w := by
    refine View.same h.root h.obj (fun y => ?_) (fun y => ?_) (fun k => (counts k).trans (h.seen k))
    · refine Eq.trans ?_ (h.walk y)
      show n₀.walk? y = n.walk? y
      unfold Machine.walk?
      rw [show n₀.walks = n.walks from by rw [h.shape]]
    · show (if n₀.unshared y = true then _ else none) = w.owed y
      by_cases un₀ : n₀.unshared y = true
      · exact (classes y un₀).1
      · rw [ite_eq_right un₀]
        cases owes : w.owed y with
        | none => rfl
        | some z =>
          have good := (goodView g).step h.step
          exfalso
          rcases good.owed y z owes with ⟨ob, _, a⟩ | ⟨ob, _, _, a⟩
          · exact un₀ (unshared_iff.mpr ⟨ob, (h.obj y).trans a.obj, a.kind⟩)
          · exact un₀ (unshared_iff.mpr ⟨ob, (h.obj y).trans a.obj, a.kind⟩)
  have step : (view n).step o = some (view (n₀.setStrand new)) := by
    rw [viewed]
    exact h.step
  have good := (goodView g).step step
  have distinct := (cleanFirst_distinct first g.distinct).1
  have entry : ∀ q ∈ owedAll n, (n₀.setStrand new).cleanupEntry q = n.cleanupEntry q := fun q hq => h.entry g hq
  have queueOwed : ∀ q, q ∈ before ∨ q ∈ after → q ∈ owedAll n := by
    intro q hq
    refine mem_owedAll.mpr ⟨st, f.mem, ?_⟩
    rw [f.queue]
    rcases hq with hq | hq
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
  have live₁ : StoredHandlesLive (n₀.setStrand new) := fun r hr y hy =>
    good.live r.1 r.2 (Store.root?_of_mem distinct.roots hr) y hy
  have looked : ∀ s, (n₀.setStrand new).strand? s = (n.strand? s).map fun a => if s = st.id then new else a := by
    intro s
    rw [look_setStrand, newId]
    unfold Machine.strand?
    rw [h.strands]
  refine ⟨n₀.setStrand new, first, step, ?_, ?_, ⟨L₁, L₂, strands, by rw [← hnew]; exact strands₁⟩,
    by rw [← hnew]; exact looked, entry, fun q hq => h.entries q hq, h.brings, h.ids⟩
  · -- What the comparison reads beside the view.
    have rest := h.shape
    refine ⟨fun a => ?_, fun r => ?_, fun s => ?_, fun y => ?_, fun y => ?_, ?_, ?_, ?_, ?_, ?_, fun s => ?_⟩
    · show a ∈ n.store.acts ↔ a ∈ n₀.store.acts
      rw [h.acts]
    · show r ∈ n.endedBindings ↔ r ∈ n₀.endedBindings
      rw [show n₀.endedBindings = n.endedBindings from by rw [rest]]
    · rw [looked]
      cases found : n.strand? s with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Option.some.injEq]
        have ha : a ∈ n.strands := List.mem_of_find?_eq_some found
        by_cases e : s = st.id
        · subst e
          obtain rfl := Option.some.inj (look.symm.trans found)
          rw [ite_eq_left rfl]
          have queues : st.pending.filter (fun q => !n.cleanupEntry q) =
              new.pending.filter fun q => !(n₀.setStrand new).cleanupEntry q := by
            rw [newQueue, f.queue, List.filter_append, List.filter_append, List.filter_append, List.filter_cons,
              filter_none (f := (n₀.setStrand new).cleanupEntry) (L := pend) fun q hq => h.entries q hq,
              filter_as (f := n.cleanupEntry) (L := before) fun q hq => entry q (queueOwed q (.inl hq)),
              filter_as (f := n.cleanupEntry) (L := after) fun q hq => entry q (queueOwed q (.inr hq))]
            simp [f.entry]
          show ({ st with steps := 0, windows := [], pending := st.pending.filter fun q => !n.cleanupEntry q } : Strand P) =
            { new with steps := 0, windows := [], pending := new.pending.filter fun q => !(n₀.setStrand new).cleanupEntry q }
          rw [queues]
          generalize new.pending.filter (fun q => !(n₀.setStrand new).cleanupEntry q) = rest'
          rw [hnew] <;> rfl
        · rw [ite_eq_right e]
          unfold Machine.ownRecord
          rw [filter_as (f := n.cleanupEntry) (f' := (n₀.setStrand new).cleanupEntry) (L := a.pending) fun q hq =>
            entry q (mem_owedAll.mpr ⟨a, ha, hq⟩)]
    · show n.counts y = n₀.counts y
      unfold Machine.counts
      rw [show n₀.origins = n.origins from by rw [rest]]
    · show y ∈ n.members ↔ y ∈ n₀.members
      rw [show n₀.members = n.members from by rw [rest]]
    · exact (congrArg Machine.record rest).symm
    · exact (congrArg Machine.ended rest).symm
    · exact (congrArg Machine.shared rest).symm
    · exact (congrArg Machine.hostDone rest).symm
    · exact (congrArg Machine.ends rest).symm
    · rw [own]
      exact EventsAlike.refl _
  · -- What the cleanups rely on.
    refine ⟨distinct, fun y ob' hy lv => ?_, fun r v hr un => ?_, ⟨live₁, good.objects, ?_⟩, fun y un => ?_, ?_, ?_,
      ?_, ?_⟩
    · obtain ⟨ob, hob, lv', sum⟩ := h.counted y ob' hy lv
      have was := g.counted y ob hob lv'
      show (storeHandles n₀.store).count y ≤ ob'.handles
      omega
    · refine List.any_eq_false.mpr fun y hy => ?_
      obtain ⟨ob, ho, k⟩ := good.inner r v hr un y hy
      have ho' : (n₀.setStrand new).obj? y = some ob := ho
      simp [ho', k]
    · intro t ht q hq entered
      obtain ⟨y, un, cl⟩ := entry_cleans entered
      have owes : (view (n₀.setStrand new)).owed y = some q := by
        show (if (n₀.setStrand new).unshared y = true then
          (owedAll (n₀.setStrand new)).find? ((n₀.setStrand new).cleans y) else none) = some q
        rw [ite_eq_left un]
        exact find_only (classes y un).2 (mem_owedAll.mpr ⟨t, ht, hq⟩) cl
      refine ⟨live₁, ?_⟩
      rcases good.owed y q owes with ⟨ob, walk, a⟩ | ⟨ob, walk, v, a⟩
      · obtain rfl := Option.some.inj (owes.symm.trans a.owed)
        obtain ⟨_, v, _, root, _⟩ := good.objects y ob a.obj a.kind a.live
        refine ⟨rfl, ob, walk, a.obj, a.live, a.zero, a.walks, fun no => ?_⟩
        have root' : (n₀.setStrand new).store.root? (ob.kind.root y) = some (.owned v) := root
        rw [no] at root'
        cases root'
      · obtain rfl := Option.some.inj (owes.symm.trans a.owed)
        have root' : (n₀.setStrand new).store.root? (ob.kind.root y) = some v := a.root
        refine ⟨fun u hu => ?_, fun _ _ _ _ _ no => ?_⟩
        · have same : some v = some (.owned u) := root'.symm.trans hu
          obtain rfl := Option.some.inj same
          exact a.perm
        · have no' : (n₀.setStrand new).store.root? (ob.kind.root y) = none := no
          rw [no'] at root'
          cases root'
    · exact (classes y un).2
    · -- Where the release of a frozen or one-word object's root stands.
      intro t ht b a p walk y queue root
      have ht' : t ∈ L₁ ++ new :: L₂ := strands₁ ▸ ht
      have other : t ∈ L₁ ++ L₂ → (n₀.setStrand new).cleanupObject? p = some y ∧
          (∀ q ∈ b, (n₀.setStrand new).cleanupEntry q = false) ∧
          (strandEvents (n₀.setStrand new).trace t.id).getLast?.map (·.kind) = some (.endOfLife y false) := by
        intro mem
        obtain ⟨ne, was⟩ := others t mem
        obtain ⟨clean, plain, last⟩ := g.follows t was b a p walk y queue root
        have owed : ∀ q ∈ t.pending, q ∈ owedAll n := fun q hq => mem_owedAll.mpr ⟨t, was, hq⟩
        refine ⟨(h.release g (owed _ (by rw [queue]; exact List.mem_append_right _ List.mem_cons_self))).trans clean,
          fun q hq => (entry q (owed q (by rw [queue]; exact List.mem_append_left _ hq))).trans (plain q hq), ?_⟩
        rw [trace₁, events_new h.trace, ite_eq_right ne, List.append_nil]
        exact last
      rcases List.mem_append.mp ht' with ht' | ht'
      · exact other (List.mem_append_left _ ht')
      rcases List.mem_cons.mp ht' with ht' | ht'
      · subst ht'
        -- The release is one the step brings.
        let G : Pending → Prop := fun q => ∃ p walk y, q = .release p walk ∧ (p.root = .frozen y ∨ p.root = .word y)
        have front : ∀ q ∈ before, ¬ G q := by
          rintro q hq ⟨p', walk', y', rfl, root'⟩
          obtain ⟨b', a', cut⟩ := List.append_of_mem hq
          have clean := (g.follows st f.mem b' (a' ++ x :: after) p' walk' y'
            (by rw [f.queue, cut]; simp [List.append_assoc]) root').1
          have no := f.plain _ hq
          obtain ⟨ob, found, _, _, place⟩ := ReplayCleanup.cleanup_some clean
          have un : n.unshared y' = true := by
            refine unshared_iff.mpr ⟨ob, found, fun k => ?_⟩
            rw [place, k] at root'
            rcases root' with root' | root' <;> cases root'
          simp [Machine.cleanupEntry, clean, un] at no
        have back : ∀ q ∈ after, ¬ G q := by
          rintro q hq ⟨p', walk', y', rfl, root'⟩
          obtain ⟨b', a', cut⟩ := List.append_of_mem hq
          have plain := (g.follows st f.mem (before ++ x :: b') a' p' walk' y'
            (by rw [f.queue, cut]; simp [List.append_assoc]) root').2.1
          have no := plain x (List.mem_append_right _ List.mem_cons_self)
          rw [f.entry] at no
          cases no
        rw [newQueue] at queue
        obtain ⟨b', a', middle, rfl⟩ := within (G := G) ⟨p, walk, y, rfl, root⟩ back before b front queue.symm
        obtain ⟨only, clean, kinds⟩ := h.follows p walk (by rw [middle]; exact List.mem_append_right _ List.mem_cons_self)
        have empty : b' = [] := by
          rw [only] at middle
          cases b' with
          | nil => rfl
          | cons c b' =>
            injection middle with _ rest
            cases b' <;> cases rest
        subst empty
        have same : o = y := by
          obtain ⟨ob, _, _, _, place⟩ := ReplayCleanup.cleanup_some clean
          rw [place] at root
          cases k : ob.kind <;> rw [k] at root <;> rcases root with root | root <;> cases root <;> rfl
        subst same
        refine ⟨clean, fun q hq => ?_, ?_⟩
        · rw [List.append_nil] at hq
          exact (entry q (queueOwed q (.inl hq))).trans (f.plain q hq)
        · rw [trace₁, events_new h.trace, newId, ite_eq_left rfl, kinds]
          simp [event]
      · exact other (List.mem_append_right _ ht')
    · -- A completed strand owes nothing.
      intro t ht completed
      have ht' : t ∈ L₁ ++ new :: L₂ := strands₁ ▸ ht
      rcases List.mem_append.mp ht' with ht' | ht'
      · exact g.done t (others t (List.mem_append_left _ ht')).2 completed
      rcases List.mem_cons.mp ht' with ht' | ht'
      · subst ht'
        have was : st.completed = true := by rw [hnew] at completed; exact completed
        have none := g.done st f.mem was
        rw [f.queue] at none
        exact absurd none (by simp)
      · exact g.done t (others t (List.mem_append_right _ ht')).2 completed
    · exact (congrArg Machine.record h.shape).trans g.recorded
    · intro s e he y b kind
      obtain ⟨he, own⟩ := List.mem_filter.mp he
      have he' : e ∈ n.trace.toList ++ ks.map (event st.id (n.originOf st.id)) := h.trace ▸ he
      rcases List.mem_append.mp he' with he' | he'
      · obtain ⟨ob, found, dead⟩ := g.lives s e (List.mem_filter.mpr ⟨he', own⟩) y b kind
        exact ⟨ob, (h.dead found dead).trans found, dead⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he'
        exact h.lives y b (show EvKind.endOfLife y b ∈ ks from kind ▸ hk)

/-- The first owed cleanup step of a strand's queue is defined, does the step
of the view, and keeps what the cleanups rely on. -/
theorem cleaned {n : Machine P} {st : Strand P} {before after : List Pending} {x : Pending} (g : n.Cleanable)
    (f : First n st before x after) : ∃ o pend n₁, Cleaned n st before x after pend o n₁ := by
  obtain ⟨o, un, cl⟩ := entry_cleans f.entry
  have owes := owed_first g f.owed un cl
  rcases (goodView g).owed o x owes with ⟨ob, walk, at'⟩ | ⟨ob, walk, h, at'⟩
  · obtain rfl := Option.some.inj (owes.symm.trans at'.owed)
    obtain ⟨n₀, moved⟩ := moved_end (st := st) g f.owed at'
    obtain ⟨n₁, done⟩ := moved.cleaned g f
    exact ⟨o, _, n₁, done⟩
  · obtain rfl := Option.some.inj (owes.symm.trans at'.owed)
    have root : (⟨ob.kind.root o, []⟩ : Place).root = .frozen o ∨ (⟨ob.kind.root o, []⟩ : Place).root = .word o :=
      unshared_root (ReplayCleanup.cleanup_clean (m := n) at'.obj at'.dead at'.zero) at'.obj at'.kind
    have last := (g.follows st f.mem before after _ walk o f.queue root).2.2
    obtain ⟨pend, n₀, moved⟩ := moved_release (st := st) g f.owed last at'
    obtain ⟨n₁, done⟩ := moved.cleaned g f
    exact ⟨o, pend, n₁, done⟩

/-! ## The drain -/

/-- A queue with a cleanup in it has a first one. -/
theorem first_of {n : Machine P} {st : Strand P} (mem : st ∈ n.strands)
    (any : st.pending.any n.cleanupEntry = true) : ∃ before x after, First n st before x after := by
  have cut : ∀ L : List Pending, L.any n.cleanupEntry = true →
      ∃ before x after, L = before ++ x :: after ∧ (∀ q ∈ before, n.cleanupEntry q = false) ∧
        n.cleanupEntry x = true := by
    intro L
    induction L with
    | nil => simp
    | cons q L ih =>
      intro any
      cases e : n.cleanupEntry q with
      | true => exact ⟨[], q, L, rfl, by simp, e⟩
      | false =>
        rw [List.any_cons, e, Bool.false_or] at any
        obtain ⟨before, x, after, rfl, plain, entry⟩ := ih any
        refine ⟨q :: before, x, after, rfl, fun q' hq => ?_, entry⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact e
        · exact plain q' hq
  obtain ⟨before, x, after, queue, plain, entry⟩ := cut _ any
  exact ⟨before, x, after, mem, queue, plain, entry⟩

/-- A cleanup done at a strand is of a first entry of its queue. -/
theorem first_at {n n₁ : Machine P} {s : StrandId} (h : n.cleanAt s = some n₁) :
    ∃ st before x after, n.strand? s = some st ∧ st.id = s ∧ First n st before x after ∧
      n.cleanFirst st = some n₁ := by
  obtain ⟨st, look, clean⟩ := Option.bind_eq_some_iff.mp h
  have mem : st ∈ n.strands := List.mem_of_find?_eq_some look
  have id : st.id = s := by simpa using List.find?_some look
  have any : st.pending.any n.cleanupEntry = true := by
    cases e : st.pending.any n.cleanupEntry with
    | true => rfl
    | false =>
      exfalso
      have plain := List.any_eq_false.mp e
      have front : st.pending.takeWhile (fun p => !n.cleanupEntry p) = st.pending := by
        have h := List.takeWhile_append_of_pos (p := fun p => !n.cleanupEntry p) (l₁ := st.pending) (l₂ := [])
          fun q hq => by simpa using plain q hq
        simpa using h
      unfold Machine.cleanFirst at clean
      dsimp only at clean
      rw [front, List.drop_length] at clean
      cases clean
  obtain ⟨before, x, after, f⟩ := first_of mem any
  exact ⟨st, before, x, after, look, id, f, clean⟩

/-- A cleanup step wherever it stands, as `cleaned`. -/
theorem cleaned_at {n n₁ : Machine P} {s : StrandId} (g : n.Cleanable) (h : n.cleanAt s = some n₁) :
    ∃ st before x after pend o, n.strand? s = some st ∧ st.id = s ∧ First n st before x after ∧
      Cleaned n st before x after pend o n₁ := by
  obtain ⟨st, before, x, after, look, id, f, clean⟩ := first_at h
  obtain ⟨o, pend, n₂, done⟩ := cleaned g f
  obtain rfl := Option.some.inj (clean.symm.trans done.first)
  exact ⟨st, before, x, after, pend, o, look, id, f, done⟩

/-- No strand owes a cleanup of a frozen or one-word object. -/
def Clear (n : Machine P) : Prop := ∀ st ∈ n.strands, ∀ x ∈ st.pending, n.cleanupEntry x = false

theorem clear_view {n : Machine P} (h : Clear n) (o : ObjId) : (view n).owed o = none := by
  show (if n.unshared o = true then (owedAll n).find? (n.cleans o) else none) = none
  split
  · rename_i un
    refine List.find?_eq_none.mpr fun q hq cl => ?_
    obtain ⟨st, hst, mem⟩ := mem_owedAll.mp hq
    have no := h st hst q mem
    rw [cleans_entry un cl] at no
    cases no
  · rfl

theorem clear_done {n : Machine P} (h : Clear n) (o : ObjId) : (view n).step o = none := by
  simp only [View.step, clear_view h o]

theorem owed_listed {n : Machine P} (g : n.Cleanable) {o : ObjId} {w : View} (h : (view n).step o = some w) :
    o ∈ n.objects.map (·.1) := by
  have found : ∃ ob, n.obj? o = some ob := by
    rcases (goodView g).cases h with ⟨ob, _, a, _⟩ | ⟨ob, _, _, a, _⟩
    · exact ⟨ob, a.obj⟩
    · exact ⟨ob, a.obj⟩
  obtain ⟨ob, found⟩ := found
  obtain ⟨y, hy, _⟩ := Option.map_eq_some_iff.mp found
  have id : y.1 = o := by simpa using List.find?_some hy
  exact List.mem_map.mpr ⟨y, List.mem_of_find?_eq_some hy, id⟩

/-- What the drain does of a machine: cleanups, each whole, to a machine that
owes none. -/
structure Drains (n k : Machine P) : Prop where
  path : n.CleanedReaches k
  steps : ∃ os, Confluence.Path View.step (view n) os (view k)
  same : n.SameBesideCleanup k
  good : k.Cleanable
  clear : Clear k

theorem drainFor_drains : ∀ (fuel : Nat) (n : Machine P), n.Cleanable →
    (view n).total (n.objects.map (·.1)) ≤ fuel → Drains n (n.drainFor fuel) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
    intro n g bound
    cases found : n.strands.find? fun st => st.pending.any n.cleanupEntry with
    | none =>
      have clear : Clear n := by
        intro st hst q hq
        have no := List.find?_eq_none.mp found st hst
        have no' : st.pending.any n.cleanupEntry = false := by simpa only [Bool.not_eq_true] using no
        simpa using List.any_eq_false.mp no' q hq
      have stay : n.drainFor fuel = n := by
        cases fuel with
        | zero => rfl
        | succ fuel => simp only [Machine.drainFor, Machine.cleanOne, found, Option.bind_none]
      rw [stay]
      exact ⟨.refl n, ⟨[], .nil _⟩, .refl n, g, clear⟩
    | some st =>
      have mem : st ∈ n.strands := List.mem_of_find?_eq_some found
      have any : st.pending.any n.cleanupEntry = true := by
        have h := List.find?_some found
        exact h
      obtain ⟨before, x, after, f⟩ := first_of mem any
      obtain ⟨o, pend, n₁, done⟩ := cleaned g f
      have look : n.strand? st.id = some st := strand?_of_nodup g.distinct.strands mem
      have at₁ : n.cleanAt st.id = some n₁ := by
        unfold Machine.cleanAt
        rw [look]
        exact done.first
      have one : n.cleanOne = some n₁ := by
        unfold Machine.cleanOne
        rw [found]
        exact done.first
      obtain ⟨light, lighter, _⟩ := (goodView g).lighter done.view
      have fewer := View.total_lt light lighter (owed_listed g done.view)
      rw [← done.ids] at fewer bound
      have front : st.pending.find? n.cleanupEntry = some x := by
        rw [f.queue, List.find?_append, (none_find f.plain).1, List.find?_cons, f.entry]
        rfl
      have finish : ∀ {k : Machine P} (rest : Nat), rest < fuel → n.cleanObject st.id = some k → k.Cleanable →
          (view k).total (k.objects.map (·.1)) ≤ rest → n.drainFor fuel = k.drainFor rest →
          (∃ os, Confluence.Path View.step (view n) os (view k)) → n.SameBesideCleanup k →
          Drains n (n.drainFor fuel) := by
        intro k rest less whole good small eq steps same
        have all := ih rest less k good small
        rw [eq]
        obtain ⟨os, steps⟩ := steps
        obtain ⟨os', steps'⟩ := all.steps
        exact ⟨.step _ _ _ st.id whole all.path, ⟨os ++ os', steps.append steps'⟩, same.trans all.same, all.good,
          all.clear⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
        have go : n.drainFor (fuel + 1) = n₁.drainFor fuel := by simp only [Machine.drainFor, one]
        cases x with
        | drop a => exact absurd f.entry (by simp [Machine.cleanupEntry])
        | release p walk =>
          refine finish fuel (Nat.lt_succ_self _) ?_ done.good (by omega) go
            ⟨[o], .cons _ _ _ _ _ done.view (.nil _)⟩ done.same
          unfold Machine.cleanObject
          rw [look]
          show (match st.pending.find? n.cleanupEntry with
            | some (.endOfLife _ _) => (n.cleanAt st.id).bind (·.cleanAt st.id)
            | _ => n.cleanAt st.id) = _
          rw [front]
          exact at₁
        | endOfLife y r =>
          -- The release the end of life brings is the next cleanup of the same strand.
          obtain ⟨L₁, L₂, strands, strands₁⟩ := done.strands
          obtain ⟨new, hnew⟩ : ∃ z : Strand P, z = { st with pending := before ++ (pend ++ after) } := ⟨_, rfl⟩
          rw [← hnew] at strands₁
          have mem₁ : new ∈ n₁.strands := by
            rw [strands₁]
            exact List.mem_append_right _ List.mem_cons_self
          have any₁ : new.pending.any n₁.cleanupEntry = true := by
            obtain ⟨q, pend', brought⟩ := List.exists_cons_of_ne_nil (done.brings y r rfl)
            refine List.any_eq_true.mpr ⟨q, ?_, done.entries q (by rw [brought]; exact List.mem_cons_self)⟩
            rw [hnew, brought]
            exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
          have found₁ : n₁.strands.find? (fun st => st.pending.any n₁.cleanupEntry) = some new := by
            have before₁ : ∀ t ∈ L₁, t.pending.any n₁.cleanupEntry = false := by
              intro t ht
              have none : ¬ t.pending.any n.cleanupEntry = true := by
                rw [strands] at found
                have ids := g.distinct.strands
                rw [strands] at ids
                intro any
                obtain ⟨A, B, cut, plain⟩ := (List.find?_eq_some_iff_append.mp found).2
                -- `st` occurs once, so the strands before it are those passed over.
                have same : A = L₁ := by
                  have pos : ∀ (A L₁ : List (Strand P)) {B L₂ : List (Strand P)}, L₁ ++ st :: L₂ = A ++ st :: B →
                      ((L₁ ++ st :: L₂).map (·.id)).Nodup → A = L₁ := by
                    intro A
                    induction A with
                    | nil =>
                      intro L₁ B L₂ e nd
                      cases L₁ with
                      | nil => rfl
                      | cons c L₁ =>
                        injection e with e _
                        subst e
                        simp at nd
                    | cons a A ih =>
                      intro L₁ B L₂ e nd
                      cases L₁ with
                      | nil =>
                        injection e with e e'
                        subst e
                        subst e'
                        simp at nd
                      | cons c L₁ =>
                        injection e with e e'
                        rw [e, ih L₁ e' (by simp only [List.cons_append, List.map_cons, List.nodup_cons] at nd; exact nd.2)]
                  exact pos A L₁ cut ids
                have no := plain t (same ▸ ht)
                rw [any] at no
                cases no
              refine List.any_eq_false.mpr fun q hq => ?_
              have no := List.any_eq_false.mp (by simpa only [Bool.not_eq_true] using none) q hq
              have owed : q ∈ owedAll n := mem_owedAll.mpr ⟨t, by rw [strands]; exact List.mem_append_left _ ht, hq⟩
              rw [done.entry q owed]
              exact no
            rw [strands₁, List.find?_append, List.find?_eq_none.mpr fun t ht => by simp [before₁ t ht],
              List.find?_cons, any₁]
            rfl
          obtain ⟨before₂, x₂, after₂, f₂⟩ := first_of mem₁ any₁
          obtain ⟨o₂, pend₂, n₂, done₂⟩ := cleaned done.good f₂
          have one₂ : n₁.cleanOne = some n₂ := by
            unfold Machine.cleanOne
            rw [found₁]
            exact done₂.first
          have at₂ : n₁.cleanAt st.id = some n₂ := by
            unfold Machine.cleanAt
            have look₁ := strand?_of_nodup done.good.distinct.strands mem₁
            have id : new.id = st.id := by rw [hnew]
            rw [id] at look₁
            rw [look₁]
            exact done₂.first
          obtain ⟨light₂, lighter₂, _⟩ := (goodView done.good).lighter done₂.view
          have fewer₂ := View.total_lt light₂ lighter₂ (owed_listed done.good done₂.view)
          rw [← done₂.ids] at fewer₂ fewer bound
          cases fuel with
          | zero => omega
          | succ fuel =>
            have go₂ : n₁.drainFor (fuel + 1) = n₂.drainFor fuel := by simp only [Machine.drainFor, one₂]
            refine finish fuel (by omega) ?_ done₂.good (by omega) (go.trans go₂)
              ⟨[o, o₂], .cons _ _ _ _ _ done.view (.cons _ _ _ _ _ done₂.view (.nil _))⟩ (done.same.trans done₂.same)
            unfold Machine.cleanObject
            rw [look]
            show (match st.pending.find? n.cleanupEntry with
              | some (.endOfLife _ _) => (n.cleanAt st.id).bind (·.cleanAt st.id)
              | _ => n.cleanAt st.id) = _
            rw [front]
            show (n.cleanAt st.id).bind (·.cleanAt st.id) = _
            rw [at₁]
            exact at₂

theorem drain_drains {n : Machine P} (g : n.Cleanable) : Drains n n.drain := by
  refine drainFor_drains _ n g (Nat.le_trans (View.total_le _) ?_)
  rw [List.length_map]
  exact Nat.le_refl _

/-! ## Equivalent drained forms -/

/-- Where nothing is owed, the comparison of the views and of the rest is
`Machine.AlikeButCleanup`. -/
theorem alike_of {m n : Machine P} (same : m.SameBesideCleanup n) (viewed : view m = view n) (cm : Clear m)
    (cn : Clear n) : Machine.AlikeButCleanup m n := by
  have whole : ∀ (k : Machine P), Clear k → ∀ s, (k.strand? s).map k.ownRecord = (k.strand? s).map Strand.untimed := by
    intro k ck s
    cases found : k.strand? s with
    | none => rfl
    | some st =>
      have all : st.pending.filter (fun x => !k.cleanupEntry x) = st.pending :=
        List.filter_eq_self.mpr fun x hx => by simp [ck st (List.mem_of_find?_eq_some found) x hx]
      simp only [Option.map_some, Machine.ownRecord, all, Strand.untimed]
  exact ⟨fun r => congrFun (congrArg View.root viewed) r, same.acts, same.bindingEnds,
    fun o => congrFun (congrArg View.obj viewed) o, fun o => congrFun (congrArg View.walk viewed) o,
    fun s => (whole m cm s).symm.trans ((same.strands s).trans (whole n cn s)), same.counts, same.members,
    same.record, same.ended, same.shared, same.hostDone, same.ends, same.events,
    fun k => congrFun (congrArg View.seen viewed) k⟩

theorem entry_congr {m n : Machine P} (h : ∀ o, m.obj? o = n.obj? o) : m.cleanupEntry = n.cleanupEntry := by
  have un : m.unshared = n.unshared := funext fun o => by simp only [Machine.unshared, h]
  have roots : m.cleanupObject? = n.cleanupObject? := funext fun p => by simp only [Machine.cleanupObject?, h]
  funext x
  cases x <;> simp only [Machine.cleanupEntry, un, roots]

theorem cleans_congr {m n : Machine P} (h : ∀ o, m.obj? o = n.obj? o) : m.cleans = n.cleans := by
  have roots : m.cleanupObject? = n.cleanupObject? := funext fun p => by simp only [Machine.cleanupObject?, h]
  funext o x
  cases x <;> simp only [Machine.cleans, roots]

/-- Machines that differ in who owes each cleanup have one view. -/
theorem view_of {m n : Machine P} (gn : n.Cleanable) (h : m.SameButOwners n) :
    view m = view n := by
  have un : m.unshared = n.unshared := funext fun o => by simp only [Machine.unshared, h.objects]
  refine View.same h.store h.objects h.walks (fun o => ?_) h.cleanups
  show (if m.unshared o = true then (owedAll m).find? (m.cleans o) else none) =
    if n.unshared o = true then (owedAll n).find? (n.cleans o) else none
  by_cases uo : m.unshared o = true
  · have uo' : n.unshared o = true := un ▸ uo
    rw [ite_eq_left uo, ite_eq_left uo']
    have cl : m.cleans = n.cleans := cleans_congr h.objects
    have shared : ∀ q, n.cleans o q = true → (q ∈ owedAll m ↔ q ∈ owedAll n) := by
      intro q hq
      have there := h.owed q
      have em : m.cleanupEntry q = true := cleans_entry uo (by rw [cl]; exact hq)
      have en : n.cleanupEntry q = true := cleans_entry uo' hq
      rw [List.mem_filter, List.mem_filter, em, en] at there
      simpa [owedAll] using there
    rw [cl]
    cases found : (owedAll m).find? (n.cleans o) with
    | some q =>
      have hq := List.find?_some found
      exact (find_only (gn.once o uo') ((shared q hq).mp (List.mem_of_find?_eq_some found)) hq).symm
    | none =>
      refine (List.find?_eq_none.mpr fun q mem hq => ?_).symm
      exact List.find?_eq_none.mp found q ((shared q hq).mpr mem) hq
  · rw [ite_eq_right uo, ite_eq_right (by rw [← un]; exact uo)]

theorem owners_of_alike {m n : Machine P} (gm : m.Cleanable) (gn : n.Cleanable) (h : Machine.AlikeButCleanup m n) :
    m.SameButOwners n := by
  have entry := entry_congr h.objects
  have move : ∀ {a b : Machine P}, a.Cleanable →
      (∀ s, (a.strand? s).map Strand.untimed = (b.strand? s).map Strand.untimed) →
      ∀ x, x ∈ owedAll a → x ∈ owedAll b := by
    intro a b ga same x hx
    obtain ⟨st, hst, mem⟩ := mem_owedAll.mp hx
    have there := same st.id
    rw [strand?_of_nodup ga.distinct.strands hst, Option.map_some] at there
    obtain ⟨st', look, eq⟩ := Option.map_eq_some_iff.mp there.symm
    have queue : st'.pending = st.pending := by
      have h := congrArg Strand.pending eq
      exact h
    exact mem_owedAll.mpr ⟨st', List.mem_of_find?_eq_some look, by rw [queue]; exact mem⟩
  refine { acts := h.acts, bindingEnds := h.bindingEnds, strands := fun s => ?_, counts := h.counts,
           members := h.members, record := h.record, ended := h.ended, shared := h.shared, hostDone := h.hostDone,
           ends := h.ends, events := h.events, store := h.store, objects := h.objects, walks := h.walks,
           owed := fun x => ?_, cleanups := h.cleanups }
  · have own : ∀ k : Machine P, k.ownRecord = fun st =>
        ({ st.untimed with pending := st.untimed.pending.filter fun x => !k.cleanupEntry x } : Strand P) := fun _ => rfl
    have both := congrArg (Option.map fun u : Strand P =>
      ({ u with pending := u.pending.filter fun x => !n.cleanupEntry x } : Strand P)) (h.strands s)
    rw [Option.map_map, Option.map_map] at both
    rw [own m, own n, entry]
    exact both
  · rw [List.mem_filter, List.mem_filter, entry]
    exact and_congr_left fun _ => ⟨move gm h.strands x, move gn (fun s => (h.strands s).symm) x⟩

end CleanupOrder

open CleanupOrder

/-- *Whoever cleans up.* Two machines the cleanups can be done of that differ
only in which strand owes each cleanup, and which did those that are done,
have equivalent drained forms. -/
theorem Machine.SameButOwners.drained {m n : Machine P} (h : m.SameButOwners n) (gm : m.Cleanable)
    (gn : n.Cleanable) : Machine.AlikeButCleanup m.drain n.drain := by
  have dm := drain_drains gm
  have dn := drain_drains gn
  obtain ⟨_, pm⟩ := dm.steps
  obtain ⟨_, pn⟩ := dn.steps
  rw [view_of gn h] at pm
  have final := (Confluence.finalsAgree View.commuting (goodView gn) pm pn (clear_done dm.clear)
    (clear_done dn.clear)).1
  exact alike_of ((dm.same.symm.trans h.toSameBesideCleanup).trans dn.same) final dm.clear dn.clear

/-- The cleanups of machines among themselves. -/
theorem machinesSettle (P : Type) : MachinesSettle P := by
  refine ⟨fun n n₁ s g clean => ?_, fun n n' g g' alike => ?_, fun n g => ?_, fun n n₁ t g clean s idle => ?_⟩
  · obtain ⟨st, before, x, after, pend, o, _, _, _, done⟩ := cleaned_at g clean
    refine ⟨done.good, ?_⟩
    have dn := drain_drains g
    have d₁ := drain_drains done.good
    obtain ⟨_, pn⟩ := dn.steps
    obtain ⟨_, p₁⟩ := d₁.steps
    have final := (Confluence.finalsAgree View.commuting (goodView g) pn (.cons _ _ _ _ _ done.view p₁)
      (clear_done dn.clear) (clear_done d₁.clear)).1
    exact alike_of ((dn.same.symm.trans done.same).trans d₁.same) final dn.clear d₁.clear
  · exact (owners_of_alike g g' alike).drained g g'
  · exact ⟨(drain_drains g).path, (drain_drains g).clear⟩
  · -- One step of a cleanup, wherever it stands, leaves what each strand owes next.
    have one : ∀ {n n₁ : Machine P}, n.Cleanable → n.cleanAt t = some n₁ → n.cleansNext s = false →
        n₁.Cleanable ∧ n₁.cleansNext s = false ∧
          (n₁.strand? s).map (·.pending.head?) = (n.strand? s).map (·.pending.head?) := by
      intro n n₁ g clean idle
      obtain ⟨st, before, x, after, pend, o, look, id, f, done⟩ := cleaned_at g clean
      refine ⟨done.good, ?_⟩
      have looked := done.look s
      cases found : n.strand? s with
      | none =>
        rw [found] at looked
        simp only [Option.map_none] at looked
        simp [Machine.cleansNext, looked]
      | some a =>
        rw [found, Option.map_some] at looked
        have ha : a ∈ n.strands := List.mem_of_find?_eq_some found
        have entry : ∀ q ∈ a.pending, n₁.cleanupEntry q = n.cleanupEntry q := fun q hq =>
          done.entry q (mem_owedAll.mpr ⟨a, ha, hq⟩)
        by_cases e : s = st.id
        · rw [ite_eq_left e] at looked
          have same : a = st := by
            have look' : n.strand? s = some st := by rw [e, id]; exact look
            exact Option.some.inj (found.symm.trans look')
          subst same
          cases before with
          | nil =>
            exfalso
            have active : a.completed = false := by
              cases c : a.completed with
              | false => rfl
              | true =>
                have none := g.done a ha c
                rw [f.queue] at none
                cases none
            unfold Machine.cleansNext at idle
            simp [found, active, f.queue, f.entry] at idle
          | cons q before =>
            have plain := f.plain q List.mem_cons_self
            have there := entry q (by rw [f.queue]; exact List.mem_append_left _ List.mem_cons_self)
            simp [Machine.cleansNext, looked, f.queue, there, plain]
        · rw [ite_eq_right e] at looked
          refine ⟨?_, by rw [looked, Option.map_some]⟩
          unfold Machine.cleansNext at idle ⊢
          rw [found] at idle
          rw [looked]
          cases queue : a.pending with
          | nil => simp [queue]
          | cons q rest =>
            have there := entry q (by rw [queue]; exact List.mem_cons_self)
            simpa [queue, there] using idle
    unfold Machine.cleanObject at clean
    obtain ⟨st, _, clean⟩ := Option.bind_eq_some_iff.mp clean
    split at clean
    · obtain ⟨k, first, second⟩ := Option.bind_eq_some_iff.mp clean
      obtain ⟨gk, idle', head⟩ := one g first idle
      obtain ⟨_, idle₁, head₁⟩ := one gk second idle'
      exact ⟨idle₁, head₁.trans head⟩
    · obtain ⟨_, idle₁, head₁⟩ := one g clean idle
      exact ⟨idle₁, head₁⟩

end Kernel
