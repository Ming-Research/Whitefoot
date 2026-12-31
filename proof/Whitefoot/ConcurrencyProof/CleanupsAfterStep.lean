module

public import Whitefoot.ConcurrencyProof.CleanupOrder

/-!
# The cleanups of one view done in another

A step that is no cleanup takes a view `V₀` to `W₀`. The cleanups that lead
from `V₀` to `V` lead from `W₀` too (`follow`), object by object, to a view
that differs from `W₀` as `V` does from `V₀` (`Beside`). The step may leave
fewer or more handles of an object, but not of one the cleanups leave without
a handle: no step hands out a handle of it. So each last handle the cleanups
end at `V₀` is the last at `W₀` too.

Nothing here formalizes a sentence of the specification: it is proof machinery
for part L12's simulation (`StepBesideCleanup`).
-/

@[expose] public section


namespace Kernel
namespace CleanupsAfterStep

open CleanupOrder

/-- An object's record after `l` of its handles, and its life where `d` holds,
have ended. -/
def cut (l : Nat) (d : Bool) (ob : Obj) : Obj := { less ob l with live := ob.live && !d }

theorem cut_zero (ob : Obj) : cut 0 false ob = ob := by
  cases ob
  simp [cut, less]

theorem cut_kind (l : Nat) (d : Bool) (ob : Obj) : (cut l d ob).kind = ob.kind := rfl

theorem cut_dead (l : Nat) (d : Bool) (ob : Obj) : ({ cut l d ob with live := false } : Obj) = cut l true ob := by
  simp [cut, less]

theorem cut_less (l k : Nat) (d : Bool) (ob : Obj) : less (cut l d ob) k = cut (l + k) d ob := by
  simp [cut, less, Nat.sub_sub, Nat.add_assoc]

/-- What the step beside the cleanups from `V₀` to `V` keeps, `W₀` being the
view after it: of an object there was, its kind and its walk, and its count of
handles where the cleanups leave it none; and what the roots the cleanups
release hold. -/
structure Kept (V₀ W₀ V : CleanupOrder.View) : Prop where
  some_ : ∀ x a, V₀.obj x = some a → ∃ b, W₀.obj x = some b ∧ b.kind = a.kind
  walk : ∀ x a, V₀.obj x = some a → W₀.walk x = V₀.walk x
  zero : ∀ x a b c, V₀.obj x = some a → W₀.obj x = some b → V.obj x = some c → c.handles = 0 →
    b.handles = a.handles
  root : ∀ r h, V₀.root r = some h → V.root r = none → W₀.root r = some h

/-- View `w` differs from `W₀` as `v` does from `V₀`, and the cleanups owed at
`v` are owed at `w`. -/
structure Beside (V₀ W₀ v w : CleanupOrder.View) : Prop where
  good : w.Good
  owed : ∀ o p, v.owed o = some p → w.owed o = some p
  release : ∀ o p k, w.owed o = some (.release p k) → v.owed o = some (.release p k)
  due : ∀ o ob, w.obj o = some ob → ob.kind ≠ .shared → ob.handles = 0 → ob.live = true → w.owed o ≠ none
  obj : ∀ o, ∃ l d, v.obj o = (V₀.obj o).map (cut l d) ∧ w.obj o = (W₀.obj o).map (cut l d) ∧
    (V₀.obj o = none → l = 0 ∧ d = false)
  root : ∀ r, (v.root r = V₀.root r ∧ w.root r = W₀.root r) ∨
    v.root r = none ∧ w.root r = none ∧ V₀.root r ≠ none
  walks : ∀ o, v.walk o = V₀.walk o ∧ w.walk o = W₀.walk o
  seen : ∀ k, w.seen k + V₀.seen k = v.seen k + W₀.seen k

variable {V₀ W₀ V v v' w : CleanupOrder.View} {o : ObjId} {os : List ObjId}

theorem Beside.start (good : W₀.Good) (owed : ∀ o p, V₀.owed o = some p → W₀.owed o = some p)
    (release : ∀ o p k, W₀.owed o = some (.release p k) → V₀.owed o = some (.release p k))
    (due : ∀ o ob, W₀.obj o = some ob → ob.kind ≠ .shared → ob.handles = 0 → ob.live = true → W₀.owed o ≠ none) :
    Beside V₀ W₀ V₀ W₀ where
  good := good
  owed := owed
  release := release
  due := due
  obj := fun o => by
    refine ⟨0, false, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
    · cases V₀.obj o <;> simp [cut_zero]
    · cases W₀.obj o <;> simp [cut_zero]
  root := fun _ => .inl ⟨rfl, rfl⟩
  walks := fun _ => ⟨rfl, rfl⟩
  seen := fun k => Nat.add_comm _ _

/-! ## What the further cleanups keep -/

theorem step_root (g : v.Good) (e : v.step o = some v') {r : Root} (none_ : v.root r = none) : v'.root r = none := by
  rcases g.cases e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact none_
  · rw [View.afterRelease_root, none_]
    split <;> rfl

theorem step_zero (g : v.Good) (e : v.step o = some v') {x : ObjId} {a : Obj} (h : v.obj x = some a)
    (zero : a.handles = 0) : ∃ b, v'.obj x = some b ∧ b.handles = 0 := by
  rcases g.cases e with ⟨ob, _, at', rfl⟩ | ⟨_, _, _, _, rfl⟩
  · rw [View.afterEnd_obj]
    split
    · exact ⟨_, rfl, at'.zero⟩
    · exact ⟨a, h, zero⟩
  · rw [View.afterRelease_obj, h]
    exact ⟨_, rfl, by simp [less, zero]⟩

theorem path_root (path : Confluence.Path View.step v os v') : v.Good → ∀ {r}, v.root r = none → v'.root r = none := by
  induction path with
  | nil => exact fun _ _ h => h
  | cons _ _ _ _ _ first _ ih => exact fun g _ h => ih (g.step first) (step_root g first h)

theorem path_zero (path : Confluence.Path View.step v os v') : v.Good → ∀ {x a}, v.obj x = some a → a.handles = 0 →
    ∃ b, v'.obj x = some b ∧ b.handles = 0 := by
  induction path with
  | nil => exact fun _ _ _ h zero => ⟨_, h, zero⟩
  | cons _ _ _ _ _ first _ ih =>
    intro g x a h zero
    obtain ⟨b, hb, zb⟩ := step_zero g first h zero
    exact ih (g.step first) hb zb

/-! ## One cleanup step -/

section
variable (k : Kept V₀ W₀ V) (b : Beside V₀ W₀ v w)
include k b

/-- An object there is in `v` is in `w`, of the same kind, and was in `V₀`. -/
theorem Beside.both {x : ObjId} {a : Obj} (h : v.obj x = some a) :
    ∃ a₀ b₀ c l d, V₀.obj x = some a₀ ∧ W₀.obj x = some b₀ ∧ w.obj x = some c ∧ a = cut l d a₀ ∧ c = cut l d b₀ ∧
      c.kind = a.kind := by
  obtain ⟨l, d, hv, hw, _⟩ := b.obj x
  rw [h] at hv
  obtain ⟨a₀, ha, eq⟩ := Option.map_eq_some_iff.mp hv.symm
  obtain ⟨b₀, hb, kind⟩ := k.some_ x a₀ ha
  rw [hb] at hw
  refine ⟨a₀, b₀, cut l d b₀, l, d, ha, hb, hw, eq.symm, rfl, ?_⟩
  rw [← eq, cut_kind, cut_kind, kind]

theorem Beside.walk_same {x : ObjId} {a : Obj} (h : v.obj x = some a) : w.walk x = v.walk x := by
  obtain ⟨a₀, _, _, _, _, ha, _⟩ := b.both k h
  rw [(b.walks x).1, (b.walks x).2, k.walk x a₀ ha]

theorem Beside.stepEnd {ob : Obj} {walk : Owned → List ObjId} (at' : v.EndOwed o ob walk) :
    ∃ w', w.step o = some w' ∧ Beside V₀ W₀ (v.afterEnd o ob walk) w' := by
  have owes := b.owed o _ at'.owed
  obtain ⟨ob', walk', there⟩ : ∃ ob' walk', w.EndOwed o ob' walk' := by
    rcases b.good.owed o _ owes with h | ⟨_, _, _, h⟩
    · exact h
    · cases owes.symm.trans h.owed
  obtain ⟨_, _, c, _, _, _, _, hc, _, _, kind⟩ := b.both k at'.obj
  obtain rfl := Option.some.inj (hc.symm.trans there.obj)
  obtain rfl : walk = walk' :=
    Option.some.inj ((at'.walks.symm.trans (b.walk_same k at'.obj).symm).trans there.walks)
  have place : (⟨c.kind.root o, []⟩ : Place) = ⟨ob.kind.root o, []⟩ := by rw [kind]
  refine ⟨_, View.step_end there, {
    good := b.good.step (View.step_end there)
    owed := fun x p h => ?_
    release := fun x p r h => ?_
    due := fun x y hx un zero live => ?_
    obj := fun x => ?_
    root := b.root
    walks := b.walks
    seen := fun e => ?_ }⟩
  · rw [View.afterEnd_owed] at h ⊢
    by_cases e : x = o
    · rw [ite_eq_left e] at h ⊢
      rw [place]
      exact h
    · rw [ite_eq_right e] at h ⊢
      exact b.owed x p h
  · rw [View.afterEnd_owed] at h ⊢
    by_cases e : x = o
    · rw [ite_eq_left e] at h ⊢
      rw [← place]
      exact h
    · rw [ite_eq_right e] at h ⊢
      exact b.release x p r h
  · rw [View.afterEnd_obj] at hx
    rw [View.afterEnd_owed]
    by_cases e : x = o
    · rw [ite_eq_left e]
      simp
    · rw [ite_eq_right e] at hx ⊢
      exact b.due x y hx un zero live
  · obtain ⟨l, d, hv, hw, new⟩ := b.obj x
    rw [View.afterEnd_obj, View.afterEnd_obj]
    by_cases e : x = o
    · subst e
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rw [at'.obj] at hv
      rw [there.obj] at hw
      obtain ⟨a₀, ha, rfl⟩ := Option.map_eq_some_iff.mp hv.symm
      obtain ⟨b₀, hb, rfl⟩ := Option.map_eq_some_iff.mp hw.symm
      refine ⟨l, true, ?_, ?_, fun no => ?_⟩
      · rw [ha, Option.map_some, cut_dead]
      · rw [hb, Option.map_some, cut_dead]
      · rw [ha] at no
        cases no
    · rw [ite_eq_right e, ite_eq_right e]
      exact ⟨l, d, hv, hw, new⟩
  · have old := b.seen e
    simp only [View.afterEnd]
    omega

theorem Beside.stepRelease (g : v.Good) {ob : Obj} {walk : Owned → List ObjId} {h : Held}
    (at' : v.ReleaseOwed o ob walk h)
    (gone : V.root (ob.kind.root o) = none)
    (zeros : ∀ x a, (v.afterRelease o ⟨ob.kind.root o, []⟩ walk h).obj x = some a → a.handles = 0 →
      ∃ c, V.obj x = some c ∧ c.handles = 0) :
    ∃ w', w.step o = some w' ∧ Beside V₀ W₀ (v.afterRelease o ⟨ob.kind.root o, []⟩ walk h) w' := by
  have owes := b.owed o _ at'.owed
  obtain ⟨ob', walk', h', there⟩ : ∃ ob' walk' h', w.ReleaseOwed o ob' walk' h' := by
    rcases b.good.owed o _ owes with ⟨_, _, h⟩ | h
    · cases owes.symm.trans h.owed
    · exact h
  have same := Option.some.inj (owes.symm.trans there.owed)
  injection same with place walks
  subst walks
  have root' : ob'.kind.root o = ob.kind.root o := (congrArg Place.root place).symm
  -- The root holds at both what it held before the step.
  have held : V₀.root (ob.kind.root o) = some h ∧ w.root (ob.kind.root o) = some h := by
    rcases b.root (ob.kind.root o) with ⟨hv, hw⟩ | ⟨hv, _⟩
    · have old : V₀.root (ob.kind.root o) = some h := hv.symm.trans at'.root
      exact ⟨old, hw.trans (k.root _ h old gone)⟩
    · cases hv.symm.trans at'.root
  obtain rfl : h = h' := by
    have r := there.root
    rw [root', held.2] at r
    exact Option.some.inj r
  have step := View.step_release there
  rw [← place] at step
  -- The handles the value held are of objects both views have.
  have listed : ∀ x, x ∈ ReplayOwed.walked walk h → ∃ a, v.obj x = some a ∧ a.live = true := fun x hx =>
    g.live _ h at'.root x (at'.perm.mem_iff.mp hx)
  have most : ∀ x c, w.obj x = some c → c.live = true → (ReplayOwed.walked walk h).count x ≤ c.handles := by
    intro x c hc live
    rw [there.perm.count_eq x]
    exact b.good.single there.root hc live
  have out : ∀ x p, w.owed x = some p → x ∉ ReplayOwed.walked walk h := by
    intro x p hp
    rcases b.good.owed x p hp with ⟨c, _, e⟩ | ⟨c, _, _, e⟩
    · exact there.out b.good e.obj e.zero
    · exact there.out b.good e.obj e.zero
  -- What ends an object's last handle at `v` ends it at `w`.
  have lasts : ∀ x, Lasts v.obj (ReplayOwed.walked walk h) x → Lasts w.obj (ReplayOwed.walked walk h) x := by
    intro x last
    obtain ⟨a, ha, _⟩ := listed x last.1
    obtain ⟨a₀, b₀, c, l, d, ha₀, hb₀, hc, rfl, rfl, _⟩ := b.both k ha
    have count := ((View.lasts_iff ha).mp last).2
    have after : (v.afterRelease o ⟨ob.kind.root o, []⟩ walk h).obj x =
        some (less (cut l d a₀) ((ReplayOwed.walked walk h).count x)) := by
      rw [View.afterRelease_obj, ha, Option.map_some]
    obtain ⟨z, hz, zero⟩ := zeros x _ after (by
      show (cut l d a₀).handles - _ = 0
      omega)
    have eq := k.zero x a₀ b₀ z ha₀ hb₀ hz zero
    refine (View.lasts_iff hc).mpr ⟨((View.lasts_iff ha).mp last).1, ?_⟩
    simp only [cut, less] at count ⊢
    omega
  refine ⟨_, step, {
    good := b.good.step step
    owed := fun x p hp => ?_
    release := fun x p r hp => ?_
    due := fun x y hx un zero live => ?_
    obj := fun x => ?_
    root := fun r => ?_
    walks := b.walks
    seen := fun e => ?_ }⟩
  · rw [View.afterRelease_owed] at hp ⊢
    by_cases e : x = o
    · rw [ite_eq_left e] at hp
      cases hp
    · rw [ite_eq_right e] at hp ⊢
      by_cases last : Lasts v.obj (ReplayOwed.walked walk h) x
      · rw [ite_eq_left last] at hp
        rw [ite_eq_left (lasts x last)]
        exact hp
      · rw [ite_eq_right last] at hp
        have old := b.owed x p hp
        rw [ite_eq_right fun last' : Lasts w.obj (ReplayOwed.walked walk h) x => out x p old last'.1]
        exact old
  · rw [View.afterRelease_owed] at hp ⊢
    by_cases e : x = o
    · rw [ite_eq_left e] at hp
      cases hp
    · rw [ite_eq_right e] at hp ⊢
      by_cases last : Lasts w.obj (ReplayOwed.walked walk h) x
      · rw [ite_eq_left last] at hp
        cases hp
      · rw [ite_eq_right last] at hp
        rw [ite_eq_right fun last' => last (lasts x last')]
        exact b.release x p r hp
  · rw [View.afterRelease_obj] at hx
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
    have live : c.live = true := live
    have zero : c.handles - (ReplayOwed.walked walk h).count x = 0 := zero
    rw [View.afterRelease_owed]
    by_cases e : x = o
    · subst e
      obtain rfl := Option.some.inj (hc.symm.trans there.obj)
      rw [there.dead] at live
      cases live
    · rw [ite_eq_right e]
      by_cases last : Lasts w.obj (ReplayOwed.walked walk h) x
      · rw [ite_eq_left last]
        simp
      · rw [ite_eq_right last]
        refine b.due x c hc un ?_ live
        have le := most x c hc live
        have no : ¬ (0 < (ReplayOwed.walked walk h).count x ∧ c.handles = (ReplayOwed.walked walk h).count x) :=
          fun l => last ((View.lasts_iff hc).mpr l)
        omega
  · obtain ⟨l, d, hv, hw, new⟩ := b.obj x
    refine ⟨l + (ReplayOwed.walked walk h).count x, d, ?_, ?_, fun none_ => ?_⟩
    · rw [View.afterRelease_obj, hv]
      cases V₀.obj x with
      | none => rfl
      | some a => simp only [Option.map_some, cut_less]
    · rw [View.afterRelease_obj, hw]
      cases W₀.obj x with
      | none => rfl
      | some a => simp only [Option.map_some, cut_less]
    · obtain ⟨rfl, rfl⟩ := new none_
      have no : x ∉ ReplayOwed.walked walk h := by
        intro hx
        obtain ⟨a, ha, _⟩ := listed x hx
        rw [hv, none_] at ha
        cases ha
      rw [List.count_eq_zero.mpr no]
      exact ⟨rfl, rfl⟩
  · rw [View.afterRelease_root, View.afterRelease_root]
    by_cases e : r = ob.kind.root o
    · refine .inr ⟨ite_eq_left e, ite_eq_left e, ?_⟩
      rw [e, held.1]
      simp
    · have e : ¬ r = (⟨ob.kind.root o, []⟩ : Place).root := e
      rw [ite_eq_right e, ite_eq_right e]
      exact b.root r
  · have old := b.seen e
    simp only [View.afterRelease]
    omega

end

/-! ## All of them -/

/-- The cleanups that lead from `v` to `V` lead from `w` to a view beside
`V`. -/
theorem follow (k : Kept V₀ W₀ V) (path : Confluence.Path View.step v os V) :
    v.Good → ∀ {w}, Beside V₀ W₀ v w → ∃ w', Confluence.Path View.step w os w' ∧ Beside V₀ W₀ V w' := by
  induction path with
  | nil => exact fun _ w b => ⟨w, .nil w, b⟩
  | cons v v₁ V o os first rest ih =>
    intro g w b
    have g₁ := g.step first
    rcases g.cases first with ⟨ob, walk, at', eq⟩ | ⟨ob, walk, h, at', eq⟩
    · obtain ⟨w₁, one, b₁⟩ := b.stepEnd k at'
      rw [← eq] at b₁
      obtain ⟨w', more, done⟩ := ih k g₁ b₁
      exact ⟨w', .cons _ _ _ _ _ one more, done⟩
    · have gone : V.root (ob.kind.root o) = none := path_root rest g₁ (by
        rw [eq]
        exact ite_eq_left rfl)
      obtain ⟨w₁, one, b₁⟩ := b.stepRelease k g at' gone fun x a hx zero =>
        path_zero rest g₁ (by rw [eq]; exact hx) zero
      rw [← eq] at b₁
      obtain ⟨w', more, done⟩ := ih k g₁ b₁
      exact ⟨w', .cons _ _ _ _ _ one more, done⟩

end CleanupsAfterStep
end Kernel
