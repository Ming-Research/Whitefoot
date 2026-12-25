import Whitefoot.ExpansionLimitStatements
import Whitefoot.TypeProof.ExpansionTable
import Whitefoot.TypeProof.GraphPaths

/-! # The search decides the limit on generic expansion

The search keeps three facts of the vectors it has found: each has a trace
from the start, none occurs twice, and no target holds more than its
allowance. Its table numbers each vector's arguments, so equal numbers are
equal vectors. The allowances bound their number, and with it the search,
without a premise of finiteness. When every found vector is expanded,
induction on a trace shows that every arriving vector is found. -/

namespace Kernel.L3.ExpansionLimit

open Modules (DeclRef Site)
open WrittenGraph (Template distinct atKey paths mem_distinct mem_atKey paths_spec)
open GeneratedProof (joinWalk)

variable {es : List Application} {g d : DeclRef} {start xs ys : List Argument}
  {limit : DeclRef → Nat}

/-! ## Lists -/

theorem nodup_distinct {α : Type} [DecidableEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    (distinct l).Nodup
  | _, [], _ => by simp [distinct]
  | 0, _ :: _, h => absurd h (by simp)
  | n + 1, a :: as, h => by
    rw [distinct, List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun ha => ?_, nodup_distinct n _ ?_⟩
    · rw [List.mem_eraseDups, List.mem_filter] at ha
      simp at ha
    · exact Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega)

theorem distinct_nodup {α : Type} [DecidableEq α] (l : List α) : (distinct l).Nodup :=
  nodup_distinct l.length l (Nat.le_refl _)

theorem same_length {α : Type} {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (same : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.length = ys.length :=
  Nat.le_antisymm (hx.length_le_of_subset fun a h => (same a).mp h)
    (hy.length_le_of_subset fun a h => (same a).mpr h)

theorem split_length {α : Type} (q : α → Bool) (l : List α) :
    l.length = (l.filter q).length + (l.filter fun x => !q x).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : q a <;> simp [h, ih] <;> omega

theorem bounded_length {n : Nat} : ∀ (ds : List DeclRef) (found : List Found),
    (∀ y ∈ found, y.decl ∈ ds) → (∀ d, (vectorsAt d found).length ≤ n) →
    found.length ≤ ds.length * n
  | [], found, mem, _ => by
    cases found with
    | nil => simp
    | cons y _ => exact absurd (mem y List.mem_cons_self) (by simp)
  | d :: ds, found, mem, each => by
    have rest := bounded_length (n := n) ds (found.filter fun y => !decide (y.decl = d))
      (fun y hy => by
        obtain ⟨hy, ne⟩ := List.mem_filter.mp hy
        have ne : y.decl ≠ d := by simpa using ne
        exact (List.mem_cons.mp (mem y hy)).resolve_left ne)
      (fun e => Nat.le_trans (List.Sublist.length_le
        (List.Sublist.filter _ List.filter_sublist)) (each e))
    have split := split_length (fun y : Found => decide (y.decl = d)) found
    have here := each d
    unfold vectorsAt at here
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem holds_iff {α : Type} [DecidableEq α] {xs : List α} {x : α} : holds xs x = true ↔ x ∈ xs :=
  decide_eq_true_iff

/-! ## Traces and paths -/

theorem walk_reverse {α : Type} {step back : α → α → Prop} (flip : ∀ x y, step x y → back y x)
    {x y : α} (h : Walk step x y) : Walk back y x := by
  induction h with
  | refl => exact .refl _
  | next x y _ s _ ih => exact joinWalk ih (.next y x x (flip x y s) (.refl x))

theorem trace_nil {p : List Application} (h : Trace es g start p d ys) (empty : p = []) :
    d = g ∧ ys = start := by
  cases h with
  | start => exact ⟨rfl, rfl⟩
  | step => cases empty

theorem trace_target {p : List Application} (h : Trace es g start p d ys) (ne : p ≠ []) :
    ∃ e ∈ es, e.dst = d := by
  cases h with
  | start => exact absurd rfl ne
  | step _ e _ _ _ he _ => exact ⟨e, he, rfl⟩

theorem trace_walk {p : List Application} (h : Trace es g start p d ys) : Walk (Step es) g d := by
  induction h with
  | start => exact .refl _
  | step _ e _ _ _ he _ ih => exact walkEnd ih ⟨e, he, rfl, rfl⟩

theorem trace_mono {es' : List Application} {p : List Application}
    (keep : ∀ e ∈ es, Walk (Step es) g e.src → e ∈ es') (h : Trace es g start p d ys) :
    Trace es' g start p d ys := by
  induction h with
  | start => exact .start
  | step p e xs ys prior he hs ih => exact .step p e xs ys ih (keep e he (trace_walk prior)) hs

theorem walk_mono {es' : List Application} {x y : DeclRef}
    (keep : ∀ e ∈ es, Walk (Step es) x e.src → e ∈ es') (h : Walk (Step es) x y) :
    Walk (Step es') x y := by
  -- The walk grows at its end, so its writers stay reached.
  have grow : ∀ {u v}, Walk (Step es) u v → Walk (Step es) x u → Walk (Step es') x u →
      Walk (Step es') x v := by
    intro u v h
    induction h with
    | refl => exact fun _ b => b
    | next u w v s _ ih =>
      intro old new
      obtain ⟨e, he, rfl, rfl⟩ := s
      exact ih (walkEnd old ⟨e, he, rfl, rfl⟩) (walkEnd new ⟨e, keep e he old, rfl, rfl⟩)
  exact grow h (.refl x) (.refl x)

theorem step_mono {es' : List Application} {x y : DeclRef} (sub : ∀ e ∈ es, e ∈ es')
    (h : Walk (Step es) x y) : Walk (Step es') x y :=
  walk_mono (fun e he _ => sub e he) h

private def Back (es : List Application) (x y : DeclRef) : Prop := ∃ e ∈ es, e.dst = x ∧ e.src = y

theorem mem_reached {x : DeclRef} : x ∈ reached es g ↔ Walk (Step es) g x := by
  have edges : ∀ x y, (x, y) ∈ es.map (fun e => (e.dst, e.src)) ↔ Back es x y := by
    intro x y
    simp only [List.mem_map, Prod.mk.injEq, Back]
  have spec := paths_spec (q := g) (route := fun _ _ => True) [g] edges trivial
    (fun _ _ _ _ _ => trivial) x
  constructor
  · intro h
    obtain ⟨⟨⟨q, y⟩, p⟩, hp, rfl⟩ := List.mem_map.mp h
    have hq : q = g := by
      have all := paths_spec (q := q) (route := fun _ _ => True) [g] edges trivial
        (fun _ _ _ _ _ => trivial) y
      exact List.mem_singleton.mp (all.1 p hp).1
    subst hq
    exact walk_reverse (fun _ _ ⟨e, he, a, b⟩ => ⟨e, he, b, a⟩) (spec.1 p hp).2.1
  · intro h
    obtain ⟨p, hp⟩ := spec.2 List.mem_cons_self
      (walk_reverse (fun _ _ ⟨e, he, a, b⟩ => ⟨e, he, b, a⟩) h)
    exact List.mem_map.mpr ⟨_, hp, rfl⟩

theorem mem_searched {e : Application} :
    e ∈ searched es g ↔ e ∈ es ∧ Walk (Step es) g e.src := by
  rw [searched, mem_distinct, List.mem_filter, holds_iff, mem_reached]

theorem searched_nodup : (searched es g).Nodup := distinct_nodup _

theorem trace_searched {p : List Application} :
    Trace (searched es g) g start p d ys ↔ Trace es g start p d ys :=
  ⟨trace_mono fun _ he _ => (mem_searched.mp he).1,
    trace_mono fun _ he h => mem_searched.mpr ⟨he, h⟩⟩

theorem leads_searched {e : Application} : Leads (searched es g) g d e ↔ Leads es g d e := by
  constructor
  · rintro ⟨he, front, back⟩
    have sub : ∀ e ∈ searched es g, e ∈ es := fun _ h => (mem_searched.mp h).1
    exact ⟨sub e he, step_mono sub front, step_mono sub back⟩
  · rintro ⟨he, front, back⟩
    refine ⟨mem_searched.mpr ⟨he, front⟩, walk_mono (fun e h w => mem_searched.mpr ⟨h, w⟩) front,
      walk_mono (fun e' h w => mem_searched.mpr ⟨h, ?_⟩) back⟩
    exact joinWalk (walkEnd front ⟨e, he, rfl, rfl⟩) w

/-! ## Allowances -/

theorem mem_targets : d ∈ targets es ↔ ∃ e ∈ es, e.dst = d := by
  rw [targets, mem_distinct, List.mem_map]

private theorem table_value {xs : List DeclRef} {f : DeclRef → Nat} (h : d ∈ xs) :
    allowance (xs.map fun x => (x, f x)) d = f d := by
  have all : ∀ v ∈ atKey (xs.map fun x => (x, f x)) d, v = f d := by
    intro v hv
    obtain ⟨x, _, eq⟩ := List.mem_map.mp (mem_atKey.mp hv)
    cases eq
    rfl
  have some : f d ∈ atKey (xs.map fun x => (x, f x)) d :=
    mem_atKey.mpr (List.mem_map.mpr ⟨d, h, rfl⟩)
  unfold allowance
  cases e : atKey (xs.map fun x => (x, f x)) d with
  | nil => rw [e] at some; cases some
  | cons v _ => exact all v (by rw [e]; exact List.mem_cons_self)

/-- The sources `allowances` counts for a target are those that reach it. -/
theorem mem_sources {x : DeclRef} (h : d ∈ targets es) :
    x ∈ atKey ((paths (es.map fun e => (e.src, e.dst)) (targets es)).map Prod.fst) d ↔
      Walk (Step es) x d := by
  have edges : ∀ x y, (x, y) ∈ es.map (fun e => (e.src, e.dst)) ↔ Step es x y := by
    intro x y
    simp only [List.mem_map, Prod.mk.injEq, Step]
  have spec := paths_spec (q := d) (route := fun _ _ => True) (targets es) edges trivial
    (fun _ _ _ _ _ => trivial) x
  rw [mem_atKey, List.mem_map]
  constructor
  · rintro ⟨⟨_, p⟩, hp, rfl⟩
    exact (spec.1 p hp).2.1
  · intro w
    obtain ⟨p, hp⟩ := spec.2 h w
    exact ⟨_, hp, rfl⟩

theorem allowance_eq (own : ∀ e ∈ es, Walk (Step es) g e.src) (once : es.Nodup)
    (h : d ∈ targets es) : ∃ ws : List Application, ws.Nodup ∧ (∀ e, e ∈ ws ↔ Leads es g d e) ∧
      allowance (allowances es) d = factor * ws.length := by
  refine ⟨es.filter fun e => holds
    (atKey ((paths (es.map fun e => (e.src, e.dst)) (targets es)).map Prod.fst) d) e.dst,
    List.Pairwise.filter _ once, ?_, ?_⟩
  · intro e
    rw [List.mem_filter, holds_iff, mem_sources h]
    exact ⟨fun ⟨he, w⟩ => ⟨he, own e he, w⟩, fun ⟨he, _, w⟩ => ⟨he, w⟩⟩
  · unfold allowances
    exact table_value (f := fun d => factor * (es.filter fun e => holds
      (atKey ((paths (es.map fun e => (e.src, e.dst)) (targets es)).map Prod.fst) d) e.dst).length) h

theorem allowance_le (d : DeclRef) : allowance (allowances es) d ≤ factor * es.length := by
  unfold allowance
  cases e : atKey (allowances es) d with
  | nil => exact Nat.zero_le _
  | cons v _ =>
    have hv : v ∈ atKey (allowances es) d := by rw [e]; exact List.mem_cons_self
    have mem := mem_atKey.mp hv
    unfold allowances at mem
    dsimp only at mem
    obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
    cases eq
    exact Nat.mul_le_mul_left _ (List.length_filter_le _ _)

/-! ## What the search keeps -/

structure Good (es : List Application) (g : DeclRef) (start : List Argument) (limit : DeclRef → Nat)
    (s : State) : Prop where
  trace : ∀ x ∈ s.found, x.path ≠ [] ∧ Trace es g start x.path x.decl x.args
  once : (s.found.map Found.key).Nodup
  within : ∀ d, (vectorsAt d s.found).length ≤ limit d
  sound : Sound s.table.rows
  named : ∀ x ∈ s.found, Named s.table.rows x.numbers x.args

/-- Every image of a vector over one application is found. -/
def Served (es : List Application) (x : Found) (found : List Found) : Prop :=
  ∀ e ∈ es, e.src = x.decl → ∀ ys, substituteList x.args e.args = some ys →
    (e.dst, ys) ∈ found.map Found.key

theorem Served.append {x : Found} {found : List Found} (h : Served es x found) (more : List Found) :
    Served es x (found ++ more) := by
  intro e he hs ys sub
  rw [List.map_append]
  exact List.mem_append_left _ (h e he hs ys sub)

structure Witness (es : List Application) (g : DeclRef) (start : List Argument) (limit : DeclRef → Nat)
    (b : Excess) : Prop where
  bound : b.allowance = limit b.target
  count : b.found.length = b.allowance + 1
  once : (b.found.map Found.args).Nodup
  trace : ∀ y ∈ b.found, y.path ≠ [] ∧ Trace es g start y.path b.target y.args

theorem vectorsAt_append (found : List Found) (x : Found) :
    vectorsAt d (found ++ [x]) = vectorsAt d found ++ if x.decl = d then [x] else [] := by
  unfold vectorsAt
  rw [List.filter_append]
  by_cases h : x.decl = d <;> simp [h]

private theorem fresh_once {found : List Found} {x : Found} (once : (found.map Found.key).Nodup)
    (fresh : ∀ y ∈ found, y.key ≠ x.key) : ((found ++ [x]).map Found.key).Nodup := by
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨once, by simp, ?_⟩
  intro a ha b hb eq
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  have hb : b = x.key := by simpa using hb
  exact fresh y hy (eq.trans hb)

theorem args_once {found : List Found} (once : (found.map Found.key).Nodup) (d : DeclRef) :
    ((vectorsAt d found).map Found.args).Nodup := by
  induction found with
  | nil => simp [vectorsAt]
  | cons x found ih =>
    rw [List.map_cons, List.nodup_cons] at once
    have rest := ih once.2
    unfold vectorsAt at rest ⊢
    by_cases h : x.decl = d
    · have pos : (x :: found).filter (fun y => decide (y.decl = d)) =
          x :: found.filter (fun y => decide (y.decl = d)) := by simp [h]
      rw [pos, List.map_cons, List.nodup_cons]
      refine ⟨fun mem => ?_, rest⟩
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
      obtain ⟨hy, hd⟩ := List.mem_filter.mp hy
      have hd : y.decl = d := by simpa using hd
      exact once.1 (List.mem_map.mpr ⟨y, hy, by simp only [Found.key, hd, h, eq]⟩)
    · have neg : (x :: found).filter (fun y => decide (y.decl = d)) =
          found.filter (fun y => decide (y.decl = d)) := by simp [h]
      rw [neg]
      exact rest

section Attempt

variable {x : Found} {e : Application} {s : State}

/-- The numbers an application gives its image, and the table after it. -/
private theorem numbered (inv : Good es g start limit s) (nx : Named s.table.rows x.numbers x.args)
    (sub : substituteList x.args e.args = some ys) {r : Numbered × Table}
    (eq : internList true (x.args.zip x.numbers) e.args s.table = r) :
    Sound r.2.rows ∧ (∃ l, r.2.rows = s.table.rows ++ l) ∧ Named r.2.rows (r.1.map Prod.snd) ys := by
  obtain ⟨numbers, args⟩ := zip_numbers nx
  have grown := internList_grown true (x.args.zip x.numbers) e.args s.table
  obtain ⟨sound, named, value⟩ := internList_spec (subst := true) e.args s.table ys
    (by show substituteList _ _ = _; rw [args]; exact sub) inv.sound numbers
  rw [eq] at grown sound named value
  refine ⟨sound, grown.rows, ?_⟩
  rw [value] at named
  exact named

private theorem fresh_good (inv : Good es g start limit s) (tx : Trace es g start x.path x.decl x.args)
    (he : e ∈ es) (hs : e.src = x.decl) (sub : substituteList x.args e.args = some ys)
    {t : Table} {ns : List Nat} (sound : Sound t.rows) (more : ∃ l, t.rows = s.table.rows ++ l)
    (nys : Named t.rows ns ys)
    (fresh : ¬ (s.found.any fun y => decide (y.decl = e.dst ∧ y.numbers = ns)) = true) :
    (∀ y ∈ s.found ++ [⟨e.dst, ys, ns, e :: x.path⟩],
      y.path ≠ [] ∧ Trace es g start y.path y.decl y.args) ∧
    ((s.found ++ [(⟨e.dst, ys, ns, e :: x.path⟩ : Found)]).map Found.key).Nodup ∧
    ∀ y ∈ s.found ++ [⟨e.dst, ys, ns, e :: x.path⟩], Named t.rows y.numbers y.args := by
  obtain ⟨l, more⟩ := more
  have old : ∀ y ∈ s.found, Named t.rows y.numbers y.args := by
    intro y hy
    rw [more]
    exact (inv.named y hy).append l
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with hy | new
    · exact inv.trace y hy
    · rw [List.mem_singleton.mp new]
      exact ⟨by simp, .step x.path e x.args ys (by rw [hs]; exact tx) he sub⟩
  · apply fresh_once inv.once
    intro y hy eq
    apply fresh
    obtain ⟨hd, ha⟩ := Prod.mk.inj eq
    refine List.any_eq_true.mpr ⟨y, hy, decide_eq_true ⟨hd, ?_⟩⟩
    have named := old y hy
    rw [show y.args = ys from ha] at named
    exact named.unique sound nys
  · intro y hy
    rcases List.mem_append.mp hy with hy | new
    · exact old y hy
    · rw [List.mem_singleton.mp new]
      exact nys

theorem attempt_ok {t : State} (inv : Good es g start limit s)
    (tx : Trace es g start x.path x.decl x.args) (nx : Named s.table.rows x.numbers x.args)
    (he : e ∈ es) (hs : e.src = x.decl) (h : attempt limit x e s = .ok t) :
    Good es g start limit t ∧ (∃ more, t.found = s.found ++ more) ∧
      (∃ l, t.table.rows = s.table.rows ++ l) ∧
      ∀ ys, substituteList x.args e.args = some ys → (e.dst, ys) ∈ t.found.map Found.key := by
  unfold attempt at h
  split at h
  · rename_i none
    cases h
    exact ⟨⟨inv.trace, inv.once, inv.within, inv.sound, inv.named⟩, ⟨[], (List.append_nil _).symm⟩,
      ⟨[], (List.append_nil _).symm⟩, fun _ eq => by rw [none] at eq; cases eq⟩
  · rename_i ys sub
    dsimp only at h
    generalize table : internList true (x.args.zip x.numbers) e.args s.table = r at h
    obtain ⟨sound, more, nys⟩ := numbered inv nx sub table
    have same : ∀ zs, substituteList x.args e.args = some zs → zs = ys := by
      intro zs eq
      rw [sub] at eq
      exact (Option.some.inj eq).symm
    split at h
    · rename_i old
      cases h
      have kept : ∀ y ∈ s.found, Named r.2.rows y.numbers y.args := by
        obtain ⟨l, more⟩ := more
        intro y hy
        rw [more]
        exact (inv.named y hy).append l
      refine ⟨⟨inv.trace, inv.once, inv.within, sound, kept⟩, ⟨[], (List.append_nil _).symm⟩, more,
        fun zs eq => ?_⟩
      obtain ⟨y, hy, hit⟩ := List.any_eq_true.mp old
      obtain ⟨hd, hn⟩ := of_decide_eq_true hit
      have named := kept y hy
      rw [hn] at named
      rw [same zs eq]
      exact List.mem_map.mpr ⟨y, hy, by simp only [Found.key, hd, named.terms nys]⟩
    · rename_i fresh
      obtain ⟨trace, once, named⟩ := fresh_good inv tx he hs sub sound more nys fresh
      split at h
      · rename_i room
        cases h
        refine ⟨⟨trace, once, fun d => ?_, sound, named⟩, ⟨_, rfl⟩, more, fun zs eq => ?_⟩
        · by_cases hd : e.dst = d
          · subst hd
            exact room
          · have w := inv.within d
            dsimp only
            rw [vectorsAt_append]
            simpa [hd] using w
        · rw [same zs eq, List.map_append]
          exact List.mem_append_right _ (by simp [Found.key])
      · cases h

theorem attempt_error {b : Excess} (inv : Good es g start limit s)
    (tx : Trace es g start x.path x.decl x.args) (nx : Named s.table.rows x.numbers x.args)
    (he : e ∈ es) (hs : e.src = x.decl) (h : attempt limit x e s = .error b) : Witness es g start limit b := by
  unfold attempt at h
  split at h
  · cases h
  · rename_i ys sub
    dsimp only at h
    generalize table : internList true (x.args.zip x.numbers) e.args s.table = r at h
    obtain ⟨sound, more, nys⟩ := numbered inv nx sub table
    split at h
    · cases h
    · rename_i fresh
      obtain ⟨trace, once, _⟩ := fresh_good inv tx he hs sub sound more nys fresh
      split at h
      · cases h
      · rename_i full
        cases h
        refine ⟨rfl, ?_, args_once once _, ?_⟩
        · have w := inv.within e.dst
          have len : (vectorsAt e.dst (s.found ++ [⟨e.dst, ys, r.1.map Prod.snd, e :: x.path⟩])).length =
              (vectorsAt e.dst s.found).length + 1 := by
            rw [vectorsAt_append]
            simp
          show (vectorsAt e.dst (s.found ++ [⟨e.dst, ys, r.1.map Prod.snd, e :: x.path⟩])).length = limit e.dst + 1
          omega
        · intro y hy
          obtain ⟨mem, hd⟩ := List.mem_filter.mp hy
          have hd : y.decl = e.dst := by simpa using hd
          have t := trace y mem
          rw [hd] at t
          exact t

end Attempt

/-! The equations of the search, one for each outcome of its next step. -/

section Equations

variable {x : Found} {e : Application} {l : List Application} {s t : State} {b : Excess} {n i : Nat}

private theorem attempts_ok (h : attempt limit x e s = .ok t) :
    attempts limit x (e :: l) s = attempts limit x l t := by
  simp only [attempts, h]

private theorem attempts_error (h : attempt limit x e s = .error b) :
    attempts limit x (e :: l) s = .error b := by
  simp only [attempts, h]

private theorem walk_last (h : s.found[i]? = none) : walk limit es (n + 1) i s = .ok s := by
  simp only [walk, h]

private theorem walk_ok (h : s.found[i]? = some x) (step : expand limit es x s = .ok t) :
    walk limit es (n + 1) i s = walk limit es n (i + 1) t := by
  simp only [walk, h, step]

private theorem walk_error (h : s.found[i]? = some x) (step : expand limit es x s = .error b) :
    walk limit es (n + 1) i s = .error b := by
  simp only [walk, h, step]

private theorem search_ok (h : expand (allowance (allowances (searched es g))) (searched es g)
      (startVector g start) (initial start) = .ok t) :
    search es g start = walk (allowance (allowances (searched es g))) (searched es g)
      (capacity (searched es g) + 1) 0 t := by
  simp only [search, h]

private theorem search_error (h : expand (allowance (allowances (searched es g))) (searched es g)
      (startVector g start) (initial start) = .error b) : search es g start = .error b := by
  simp only [search, h]

end Equations

theorem attempts_spec {x : Found} (tx : Trace es g start x.path x.decl x.args) :
    ∀ (l : List Application) (s : State), (∀ e ∈ l, e ∈ es ∧ e.src = x.decl) →
      Named s.table.rows x.numbers x.args → Good es g start limit s →
      (∀ t, attempts limit x l s = .ok t →
        Good es g start limit t ∧ (∃ more, t.found = s.found ++ more) ∧
        ∀ e ∈ l, ∀ ys, substituteList x.args e.args = some ys → (e.dst, ys) ∈ t.found.map Found.key) ∧
      ∀ b, attempts limit x l s = .error b → Witness es g start limit b
  | [], s, _, _, inv => by
    have eq : attempts limit x [] s = .ok s := rfl
    refine ⟨fun t h => ?_, fun b h => ?_⟩ <;> rw [eq] at h
    · cases h
      exact ⟨inv, ⟨[], (List.append_nil _).symm⟩, fun _ he => by cases he⟩
    · cases h
  | e :: l, s, sub, nx, inv => by
    obtain ⟨he, hs⟩ := sub e List.mem_cons_self
    cases step : attempt limit x e s with
    | error b =>
      refine ⟨fun t h => ?_, fun c h => ?_⟩ <;> rw [attempts_error step] at h
      · cases h
      · cases h
        exact attempt_error inv tx nx he hs step
    | ok t =>
      obtain ⟨good, ⟨more, grown⟩, ⟨rows, table⟩, served⟩ := attempt_ok inv tx nx he hs step
      obtain ⟨ok, error⟩ := attempts_spec tx l t (fun e h => sub e (List.mem_cons_of_mem _ h))
        (by rw [table]; exact nx.append rows) good
      refine ⟨fun u h => ?_, fun c h => ?_⟩ <;> rw [attempts_ok step] at h
      · obtain ⟨good', ⟨more', grown'⟩, served'⟩ := ok u h
        refine ⟨good', ⟨more ++ more', by rw [grown', grown, List.append_assoc]⟩, ?_⟩
        intro e' he' ys eq
        rcases List.mem_cons.mp he' with rfl | later
        · rw [grown', List.map_append]
          exact List.mem_append_left _ (served ys eq)
        · exact served' e' later ys eq
      · exact error c h

theorem expand_spec {x : Found} (tx : Trace es g start x.path x.decl x.args) {s : State}
    (nx : Named s.table.rows x.numbers x.args) (inv : Good es g start limit s) :
    (∀ t, expand limit es x s = .ok t →
      Good es g start limit t ∧ (∃ more, t.found = s.found ++ more) ∧ Served es x t.found) ∧
    ∀ b, expand limit es x s = .error b → Witness es g start limit b := by
  have spec := attempts_spec tx (es.filter fun e => decide (e.src = x.decl))
    ⟨s.found, s.table, { s.cost with keys := s.cost.keys + 1 }⟩
    (fun e h => by simpa using List.mem_filter.mp h) nx
    ⟨inv.trace, inv.once, inv.within, inv.sound, inv.named⟩
  refine ⟨fun t h => ?_, spec.2⟩
  obtain ⟨good, grown, served⟩ := spec.1 t h
  exact ⟨good, grown, fun e he hs => served e (List.mem_filter.mpr ⟨he, by simpa using hs⟩)⟩

theorem walk_spec {bound : Nat} (small : ∀ s, Good es g start limit s → s.found.length ≤ bound) :
    ∀ (n i : Nat) (s : State), Good es g start limit s → i ≤ s.found.length → bound < i + n →
      (∀ j y, j < i → s.found[j]? = some y → Served es y s.found) →
      (∀ t, walk limit es n i s = .ok t →
        Good es g start limit t ∧ (∃ more, t.found = s.found ++ more) ∧
        ∀ y ∈ t.found, Served es y t.found) ∧
      ∀ b, walk limit es n i s = .error b → Witness es g start limit b
  | 0, i, s, inv, le, lt, _ => by
    exfalso
    have := small s inv
    omega
  | n + 1, i, s, inv, le, lt, done => by
    cases next : s.found[i]? with
    | none =>
      refine ⟨fun t h => ?_, fun b h => ?_⟩ <;> rw [walk_last next] at h
      · cases h
        refine ⟨inv, ⟨[], (List.append_nil _).symm⟩, fun y hy => ?_⟩
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
        have hlen := List.getElem?_eq_none_iff.mp next
        obtain ⟨hj', _⟩ := List.getElem?_eq_some_iff.mp hj
        exact done j y (by omega) hj
      · cases h
    | some x =>
      have mem : x ∈ s.found := List.mem_of_getElem? next
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp next
      obtain ⟨ok, error⟩ := expand_spec (inv.trace x mem).2 (inv.named x mem) inv
      cases step : expand limit es x s with
      | error b =>
        refine ⟨fun t h => ?_, fun c h => ?_⟩ <;> rw [walk_error next step] at h
        · cases h
        · cases h
          exact error b step
      | ok t =>
        obtain ⟨good, ⟨more, grown⟩, served⟩ := ok t step
        have len : s.found.length ≤ t.found.length := by rw [grown]; simp
        obtain ⟨ok', error'⟩ := walk_spec small n (i + 1) t good (by omega) (by omega) (by
          intro j y hj hy
          by_cases last : j = i
          · subst last
            rw [grown, List.getElem?_append_left hi, next] at hy
            cases hy
            exact served
          · rw [grown, List.getElem?_append_left (by omega)] at hy
            rw [grown]
            exact (done j y (by omega) hy).append more)
        refine ⟨fun u h => ?_, fun c h => ?_⟩ <;> rw [walk_ok next step] at h
        · obtain ⟨good', ⟨more', grown'⟩, all⟩ := ok' u h
          exact ⟨good', ⟨more ++ more', by rw [grown', grown, List.append_assoc]⟩, all⟩
        · exact error' c h

theorem complete {found : List Found} (root : Served es (startVector g start) found)
    (all : ∀ y ∈ found, Served es y found) {p : List Application}
    (h : Trace es g start p d ys) : p = [] ∨ (d, ys) ∈ found.map Found.key := by
  induction h with
  | start => exact .inl rfl
  | step p e xs ys prior he sub ih =>
    right
    rcases ih with empty | mem
    · obtain ⟨hs, hx⟩ := trace_nil prior empty
      subst hx
      exact root e he hs ys sub
    · obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
      obtain ⟨hd, ha⟩ := Prod.mk.inj eq
      exact all y hy e he hd.symm ys (by rw [ha]; exact sub)

theorem good_length (cap : ∀ d, limit d ≤ factor * es.length) {s : State}
    (h : Good es g start limit s) : s.found.length ≤ capacity es :=
  bounded_length (targets es) s.found
    (fun y hy => mem_targets.mpr (trace_target (h.trace y hy).2 (h.trace y hy).1))
    fun d => Nat.le_trans (h.within d) (cap d)

private theorem start_named (g : DeclRef) (start : List Argument) :
    Sound (initial start).table.rows ∧
      Named (initial start).table.rows (startVector g start).numbers start := by
  obtain ⟨sound, named, value⟩ := internList_spec (subst := false) (env := []) start {} start
    ⟨rfl, rfl⟩ sound_nil (fun _ h => by cases h)
  rw [value] at named
  exact ⟨sound, named⟩

private theorem good_initial : Good es g start limit (initial start) :=
  ⟨fun _ h => (by cases h), by simp [initial], fun _ => by simp [vectorsAt, initial],
    (start_named g start).1, fun _ h => (by cases h)⟩

theorem search_spec (es : List Application) (g : DeclRef) (start : List Argument) :
    (∀ s, search es g start = .ok s →
      Good (searched es g) g start (allowance (allowances (searched es g))) s ∧
      ∀ p d ys, Trace (searched es g) g start p d ys → p ≠ [] → (d, ys) ∈ s.found.map Found.key) ∧
    ∀ b, search es g start = .error b →
      Witness (searched es g) g start (allowance (allowances (searched es g))) b := by
  have root : Trace (searched es g) g start [] g start := .start
  obtain ⟨ok, error⟩ := expand_spec (limit := allowance (allowances (searched es g)))
    (x := startVector g start) (s := initial start) root (start_named g start).2 good_initial
  cases first : expand (allowance (allowances (searched es g))) (searched es g)
      (startVector g start) (initial start) with
  | error b =>
    refine ⟨fun s h => ?_, fun c h => ?_⟩ <;> rw [search_error first] at h
    · cases h
    · cases h
      exact error b first
  | ok t =>
    obtain ⟨good, _, served⟩ := ok t first
    obtain ⟨ok', error'⟩ := walk_spec (bound := capacity (searched es g))
      (fun _ => good_length allowance_le)
      (capacity (searched es g) + 1) 0 t good (Nat.zero_le _) (by omega)
      (fun _ _ h => absurd h (Nat.not_lt_zero _))
    refine ⟨fun s h => ?_, fun c h => ?_⟩ <;> rw [search_ok first] at h
    · obtain ⟨good', ⟨more, grown⟩, all⟩ := ok' s h
      refine ⟨good', fun p d ys tr ne => (complete ?_ all tr).resolve_left ne⟩
      rw [grown]
      exact served.append more
    · exact error' c h

/-! ## The limit -/

private theorem own_reached : ∀ e ∈ searched es g, Walk (Step (searched es g)) g e.src := by
  intro e he
  obtain ⟨_, w⟩ := mem_searched.mp he
  exact walk_mono (fun e h w => mem_searched.mpr ⟨h, w⟩) w

/-- The allowance the search uses, on the whole graph. -/
theorem allowed {p : List Application} (h : Trace (searched es g) g start p d ys) (ne : p ≠ []) :
    ∃ ws : List Application, ws.Nodup ∧ (∀ e, e ∈ ws ↔ Leads es g d e) ∧
      allowance (allowances (searched es g)) d = factor * ws.length := by
  obtain ⟨ws, once, mem, eq⟩ := allowance_eq (g := g) own_reached searched_nodup
    (mem_targets.mpr (trace_target h ne))
  exact ⟨ws, once, fun e => (mem e).trans leads_searched, eq⟩

theorem within_of_ok {s : State} (h : search es g start = .ok s) : WithinLimit es g start := by
  obtain ⟨good, all⟩ := (search_spec es g start).1 s h
  intro d vs ws hv arrive hw leads
  cases vs with
  | nil => exact Nat.zero_le _
  | cons v rest =>
    obtain ⟨p, ne, tr⟩ := arrive v List.mem_cons_self
    obtain ⟨us, hu, mem, eq⟩ := allowed (trace_searched.mpr tr) ne
    have same := same_length hu hw fun e => (mem e).trans (leads e).symm
    have cover : (v :: rest) ⊆ (vectorsAt d s.found).map Found.args := by
      intro w hw
      obtain ⟨p, ne, tr⟩ := arrive w hw
      obtain ⟨y, hy, key⟩ := List.mem_map.mp (all p d w (trace_searched.mpr tr) ne)
      obtain ⟨hd, ha⟩ := Prod.mk.inj key
      exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, by simpa using hd⟩, ha⟩
    have le := hv.length_le_of_subset cover
    have within := good.within d
    rw [List.length_map] at le
    rw [eq, same] at within
    exact Nat.le_trans le within

theorem witness_excess {b : Excess} (h : search es g start = .error b) :
    ∃ ws : List Application, ws.Nodup ∧ (∀ e, e ∈ ws ↔ Leads es g b.target e) ∧
      b.allowance = factor * ws.length := by
  have w := (search_spec es g start).2 b h
  cases e : b.found with
  | nil =>
    have := w.count
    rw [e] at this
    simp at this
  | cons y rest =>
    have t := w.trace y (by rw [e]; exact List.mem_cons_self)
    obtain ⟨ws, once, mem, eq⟩ := allowed t.2 t.1
    exact ⟨ws, once, mem, w.bound.trans eq⟩

theorem ok_of_within (h : WithinLimit es g start) : ∃ s, search es g start = .ok s := by
  cases r : search es g start with
  | ok s => exact ⟨s, rfl⟩
  | error b =>
    exfalso
    have w := (search_spec es g start).2 b r
    obtain ⟨ws, once, mem, eq⟩ := witness_excess r
    have le := h b.target (b.found.map Found.args) ws w.once (by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
      exact ⟨y.path, (w.trace y hy).1, trace_searched.mp (w.trace y hy).2⟩) once mem
    rw [List.length_map, w.count, eq] at le
    omega

/-- The limit at `g` reads only the applications whose writers `g` reaches. -/
theorem within_reached {es' : List Application}
    (keep : ∀ e ∈ es, Walk (Step es) g e.src → e ∈ es')
    (back : ∀ e ∈ es', Walk (Step es') g e.src → e ∈ es)
    (h : WithinLimit es g start) : WithinLimit es' g start := by
  have leads : ∀ {xs ys : List Application}, (∀ e ∈ xs, Walk (Step xs) g e.src → e ∈ ys) →
      ∀ {d e}, Leads xs g d e → Leads ys g d e := by
    rintro xs ys sub d e ⟨he, front, rest⟩
    exact ⟨sub e he front, walk_mono sub front,
      walk_mono (fun a ha w => sub a ha (joinWalk (walkEnd front ⟨e, he, rfl, rfl⟩) w)) rest⟩
  intro d vs ws hv arrive hw mem
  refine h d vs ws hv (fun v hv => ?_) hw fun e => ?_
  · obtain ⟨p, ne, t⟩ := arrive v hv
    exact ⟨p, ne, trace_mono back t⟩
  · exact (mem e).trans ⟨leads back, leads keep⟩

theorem within_congr {es' : List Application} (same : ∀ e, e ∈ es' ↔ e ∈ es) :
    WithinLimit es' g start ↔ WithinLimit es g start :=
  ⟨within_reached (fun e h _ => (same e).mp h) fun e h _ => (same e).mpr h,
    within_reached (fun e h _ => (same e).mpr h) fun e h _ => (same e).mp h⟩

theorem ok_iff : (∃ s, search es g start = .ok s) ↔ WithinLimit es g start :=
  ⟨fun ⟨_, h⟩ => within_of_ok h, ok_of_within⟩

/-! ## Costs -/

def costOf : Except Excess State → Cost
  | .ok s => s.cost
  | .error b => b.cost

/-- What the counters bound after some applications, for a table that held
`base` rows when nothing had been tried. -/
structure Spent (out size base : Nat) (c : Cost) : Prop where
  tried : c.tried ≤ c.keys * out
  nodes : c.nodes ≤ c.tried * size
  rows : c.rows ≤ (base + c.nodes) * (base + c.nodes)
  vectors : c.vectors ≤ c.tried * c.tried

/-- What a state that goes on also keeps. -/
structure Counted (base : Nat) (s : State) : Prop where
  read : s.cost.rows = s.table.read
  table : s.table.rows.length ≤ base + s.cost.nodes
  found : s.found.length ≤ s.cost.tried

private theorem square_grows {a r n k : Nat} (h : r ≤ a * a) (len : n ≤ a) :
    r + k * (n + k) ≤ (a + k) * (a + k) := by
  have most : k * (n + k) ≤ k * (a + k) := Nat.mul_le_mul_left _ (by omega)
  have split : (a + k) * (a + k) = a * (a + k) + k * (a + k) := Nat.add_mul _ _ _
  have less : a * a ≤ a * (a + k) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem attempt_cost {base : Nat} {x : Found} {e : Application} {s : State}
    (counted : Counted base s) (rows : s.cost.rows ≤ (base + s.cost.nodes) * (base + s.cost.nodes))
    (vectors : s.cost.vectors ≤ s.cost.tried * s.cost.tried) :
    let c := costOf (attempt limit x e s)
    c.keys = s.cost.keys ∧ c.tried = s.cost.tried + 1 ∧ c.nodes = s.cost.nodes + nodesList e.args ∧
      c.rows ≤ (base + c.nodes) * (base + c.nodes) ∧ c.vectors ≤ c.tried * c.tried ∧
      ∀ t, attempt limit x e s = .ok t → Counted base t := by
  have more : (s.cost.tried + 1) * (s.cost.tried + 1) =
      s.cost.tried * s.cost.tried + s.cost.tried + (s.cost.tried + 1) := by
    rw [Nat.succ_mul, Nat.mul_succ]
  have wider : (base + s.cost.nodes) * (base + s.cost.nodes) ≤
      (base + (s.cost.nodes + nodesList e.args)) * (base + (s.cost.nodes + nodesList e.args)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have read := counted.read
  have table := counted.table
  have found := counted.found
  have grown := internList_grown true (x.args.zip x.numbers) e.args s.table
  have reads : (internList true (x.args.zip x.numbers) e.args s.table).2.read ≤
      (base + (s.cost.nodes + nodesList e.args)) * (base + (s.cost.nodes + nodesList e.args)) := by
    refine Nat.le_trans grown.read ?_
    rw [← Nat.add_assoc]
    exact square_grows (by rw [← read]; exact rows) table
  have size := grown.size
  unfold attempt
  split
  · refine ⟨rfl, rfl, rfl, ?_, ?_, fun t h => ?_⟩
    · show s.table.read ≤ (base + (s.cost.nodes + nodesList e.args)) * _
      rw [← read]
      exact Nat.le_trans rows wider
    · show s.cost.vectors + 0 ≤ (s.cost.tried + 1) * (s.cost.tried + 1)
      omega
    · cases h
      refine ⟨rfl, ?_, ?_⟩
      · show s.table.rows.length ≤ base + (s.cost.nodes + nodesList e.args)
        omega
      · show s.found.length ≤ s.cost.tried + 1
        omega
  · dsimp only
    have compared : s.cost.vectors + s.found.length ≤ (s.cost.tried + 1) * (s.cost.tried + 1) := by
      omega
    have held : (internList true (x.args.zip x.numbers) e.args s.table).2.rows.length ≤
        base + (s.cost.nodes + nodesList e.args) := by omega
    split
    · refine ⟨rfl, rfl, rfl, reads, compared, fun t h => ?_⟩
      cases h
      exact ⟨rfl, held, Nat.le_succ_of_le found⟩
    · split
      · refine ⟨rfl, rfl, rfl, reads, compared, fun t h => ?_⟩
        cases h
        refine ⟨rfl, held, ?_⟩
        show (s.found ++ [_]).length ≤ s.cost.tried + 1
        rw [List.length_append]
        exact Nat.succ_le_succ found
      · exact ⟨rfl, rfl, rfl, reads, compared, fun t h => by cases h⟩

theorem attempts_cost {size base : Nat} {x : Found} : ∀ (l : List Application) (s : State),
    (∀ e ∈ l, nodesList e.args ≤ size) → Counted base s →
    s.cost.nodes ≤ s.cost.tried * size →
    s.cost.rows ≤ (base + s.cost.nodes) * (base + s.cost.nodes) →
    s.cost.vectors ≤ s.cost.tried * s.cost.tried →
    let c := costOf (attempts limit x l s)
    c.keys = s.cost.keys ∧ c.tried ≤ s.cost.tried + l.length ∧ c.nodes ≤ c.tried * size ∧
      c.rows ≤ (base + c.nodes) * (base + c.nodes) ∧ c.vectors ≤ c.tried * c.tried ∧
      ∀ t, attempts limit x l s = .ok t → Counted base t
  | [], s, _, counted, nodes, rows, vectors =>
    ⟨rfl, Nat.le_refl _, nodes, rows, vectors, fun t h => by cases h; exact counted⟩
  | e :: l, s, sizes, counted, nodes, rows, vectors => by
    obtain ⟨k, tr, no, ro, ve, next⟩ := attempt_cost (limit := limit) (x := x) (e := e) counted rows vectors
    have small := sizes e List.mem_cons_self
    have step_nodes : (costOf (attempt limit x e s)).nodes ≤ (costOf (attempt limit x e s)).tried * size := by
      rw [no, tr, Nat.succ_mul]
      omega
    dsimp only
    cases step : attempt limit x e s with
    | error b =>
      rw [step] at k tr ro ve step_nodes
      rw [attempts_error step]
      refine ⟨k, ?_, step_nodes, ro, ve, fun t h => by cases h⟩
      rw [tr, List.length_cons]
      omega
    | ok t =>
      rw [step] at k tr ro ve step_nodes
      have k : t.cost.keys = s.cost.keys := k
      have tr : t.cost.tried = s.cost.tried + 1 := tr
      obtain ⟨keys, tried, rest⟩ := attempts_cost (x := x) (size := size) (base := base) l t
        (fun e h => sizes e (List.mem_cons_of_mem _ h)) (next t step) step_nodes ro ve
      rw [attempts_ok step]
      refine ⟨keys.trans k, ?_, rest⟩
      rw [tr] at tried
      rw [List.length_cons]
      omega

theorem expand_cost {out size base : Nat} {x : Found} {s : State}
    (outs : ∀ r, (es.filter fun e => decide (e.src = r)).length ≤ out)
    (sizes : ∀ e ∈ es, nodesList e.args ≤ size) (counted : Counted base s)
    (spent : Spent out size base s.cost) :
    (costOf (expand limit es x s)).keys = s.cost.keys + 1 ∧
      Spent out size base (costOf (expand limit es x s)) ∧
      ∀ t, expand limit es x s = .ok t → Counted base t := by
  obtain ⟨keys, tried, nodes, rows, vectors, next⟩ := attempts_cost (limit := limit) (x := x)
    (size := size) (base := base) (es.filter fun e => decide (e.src = x.decl))
    ⟨s.found, s.table, { s.cost with keys := s.cost.keys + 1 }⟩
    (fun e h => sizes e (List.mem_filter.mp h).1) ⟨counted.read, counted.table, counted.found⟩
    spent.nodes spent.rows spent.vectors
  have k : (costOf (expand limit es x s)).keys = s.cost.keys + 1 := keys
  have t : (costOf (expand limit es x s)).tried ≤
      s.cost.tried + (es.filter fun e => decide (e.src = x.decl)).length := tried
  refine ⟨k, ⟨?_, nodes, rows, vectors⟩, next⟩
  rw [k, Nat.succ_mul]
  exact Nat.le_trans t (Nat.add_le_add spent.tried (outs x.decl))

theorem walk_cost {out size base bound : Nat}
    (outs : ∀ r, (es.filter fun e => decide (e.src = r)).length ≤ out)
    (sizes : ∀ e ∈ es, nodesList e.args ≤ size)
    (small : ∀ s, Good es g start limit s → s.found.length ≤ bound) :
    ∀ (n i : Nat) (s : State), Good es g start limit s → i ≤ s.found.length →
      s.cost.keys = i + 1 → Counted base s → Spent out size base s.cost →
      (costOf (walk limit es n i s)).keys ≤ bound + 1 ∧
        Spent out size base (costOf (walk limit es n i s))
  | 0, i, s, inv, le, keys, _, spent => by
    have := small s inv
    refine ⟨?_, spent⟩
    show s.cost.keys ≤ bound + 1
    omega
  | n + 1, i, s, inv, le, keys, counted, spent => by
    have len := small s inv
    cases next : s.found[i]? with
    | none =>
      rw [walk_last next]
      refine ⟨?_, spent⟩
      show s.cost.keys ≤ bound + 1
      omega
    | some x =>
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp next
      obtain ⟨more, spent', counted'⟩ := expand_cost (limit := limit) (x := x) outs sizes counted spent
      cases step : expand limit es x s with
      | error b =>
        rw [step] at more spent'
        rw [walk_error next step]
        exact ⟨by omega, spent'⟩
      | ok t =>
        rw [step] at more spent'
        have mem := List.mem_of_getElem? next
        obtain ⟨good, ⟨tail, grown⟩, _⟩ :=
          (expand_spec (inv.trace x mem).2 (inv.named x mem) inv).1 t step
        have longer : s.found.length ≤ t.found.length := by rw [grown]; simp
        have eq : t.cost.keys = s.cost.keys + 1 := more
        rw [walk_ok next step]
        exact walk_cost outs sizes small n (i + 1) t good (by omega) (by omega) (counted' t step) spent'

theorem search_cost {out size : Nat}
    (outs : ∀ r, ((searched es g).filter fun e => decide (e.src = r)).length ≤ out)
    (sizes : ∀ e ∈ searched es g, nodesList e.args ≤ size) :
    (costOf (search es g start)).keys ≤ capacity (searched es g) + 1 ∧
      Spent out size (nodesList start) (costOf (search es g start)) := by
  have grown := internList_grown false [] start {}
  have counted : Counted (nodesList start) (initial start) := by
    refine ⟨rfl, ?_, Nat.zero_le _⟩
    show (internList false [] start {}).2.rows.length ≤ nodesList start + 0
    have size : (internList false [] start {}).2.rows.length ≤ 0 + nodesList start := grown.size
    omega
  have none : Spent out size (nodesList start) (initial start).cost := by
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_, Nat.zero_le _⟩
    show (internList false [] start {}).2.read ≤ (nodesList start + 0) * (nodesList start + 0)
    have read : (internList false [] start {}).2.read ≤
        0 + nodesList start * (0 + nodesList start) := grown.read
    rw [Nat.zero_add, Nat.zero_add] at read
    exact read
  obtain ⟨keys, spent, next⟩ := expand_cost (limit := allowance (allowances (searched es g)))
    (x := startVector g start) (s := initial start) outs sizes counted none
  have keys : (costOf (expand (allowance (allowances (searched es g))) (searched es g)
    (startVector g start) (initial start))).keys = 1 := keys
  have root : Trace (searched es g) g start [] g start := .start
  have specs := expand_spec (limit := allowance (allowances (searched es g)))
    (x := startVector g start) (s := initial start) root (start_named g start).2 good_initial
  cases first : expand (allowance (allowances (searched es g))) (searched es g)
      (startVector g start) (initial start) with
  | error b =>
    rw [first] at keys spent
    rw [search_error first]
    exact ⟨by omega, spent⟩
  | ok t =>
    rw [first] at keys spent
    rw [search_ok first]
    exact walk_cost outs sizes (fun _ => good_length allowance_le) _ 0 t (specs.1 t first).1
      (Nat.zero_le _) keys (next t first) spent

/-! ## The judgment -/

theorem refusal_none {ts judged : List Template} : refusal ts judged = none ↔ Within ts judged := by
  unfold refusal Within
  dsimp only
  rw [List.findSome?_eq_none_iff]
  constructor
  · rintro h ⟨g, sc⟩ ht
    have r := h (g, sc) ht
    dsimp only at r ⊢
    cases s : search ((openEdges ts).map Prod.fst) g (parameters sc) with
    | ok s' => exact within_of_ok (es := applications ts) s
    | error b =>
      rw [s] at r
      cases r
  · rintro h ⟨g, sc⟩ ht
    obtain ⟨s, eq⟩ := ok_of_within (h (g, sc) ht)
    have eq : search ((openEdges ts).map Prod.fst) g (parameters sc) = .ok s := eq
    dsimp only
    rw [eq]

theorem site_mem {written : List (Application × Site)} {e : Application} (h : e ∈ written.map Prod.fst) :
    (e, (atKey written e).headD default) ∈ written := by
  obtain ⟨⟨a, s⟩, mem, rfl⟩ := List.mem_map.mp h
  have hit : s ∈ atKey written a := mem_atKey.mpr mem
  show (a, (atKey written a).headD default) ∈ written
  cases eq : atKey written a with
  | nil => rw [eq] at hit; cases hit
  | cons t rest => exact mem_atKey.mp (by rw [eq]; exact List.mem_cons_self)

theorem trace_mem {p : List Application} (h : Trace es g start p d ys) : ∀ e ∈ p, e ∈ es := by
  induction h with
  | start => exact fun _ h => by cases h
  | step p e _ _ _ he _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact he
    · exact ih a ha

end L3.ExpansionLimit

open L3.ExpansionLimit

theorem expansionWalkExact : ExpansionWalkExact := by
  refine ⟨fun es g start => ⟨ok_iff, fun s h => ?_, fun es' same => ?_⟩, fun _ _ => refusal_none⟩
  · obtain ⟨good, all⟩ := (search_spec es g start).1 s h
    refine ⟨good.once, fun d ys => ⟨fun mem => ?_, fun ⟨p, ne, t⟩ => all p d ys (trace_searched.mpr t) ne⟩⟩
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨y.path, (good.trace y hy).1, trace_searched.mp (good.trace y hy).2⟩
  · rw [ok_iff, ok_iff]
    exact within_congr same

theorem expansionRefusalWitness : ExpansionRefusalWitness := by
  intro ts judged r h
  unfold refusal at h
  dsimp only at h
  obtain ⟨⟨g, sc⟩, ht, hit⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hit
  cases result : search ((openEdges ts).map Prod.fst) g (parameters sc) with
  | ok s =>
    rw [result] at hit
    cases hit
  | error b =>
    rw [result] at hit
    cases hit
    have w := (search_spec (applications ts) g (parameters sc)).2 b result
    refine ⟨(g, sc), ht, rfl, witness_excess result, ?_, ?_, ?_⟩
    · show (b.found.map _).length = b.allowance + 1
      rw [List.length_map]
      exact w.count
    · show ((b.found.map _).map Prod.fst).Nodup
      rw [List.map_map]
      exact w.once
    · intro route hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      obtain ⟨ne, tr⟩ := w.trace x hx
      have tr := trace_searched.mp tr
      dsimp only
      refine ⟨by simpa using ne, ?_, ?_⟩
      · have ids : ((x.path.reverse.map fun e =>
            (e, (L3.WrittenGraph.atKey (openEdges ts) e).headD default)).map Prod.fst).reverse = x.path := by
          rw [List.map_map]
          have fn : (Prod.fst ∘ fun e : Application =>
              (e, (L3.WrittenGraph.atKey (openEdges ts) e).headD default)) = id := rfl
          rw [fn, List.map_id, List.reverse_reverse]
        rw [ids]
        exact tr
      · intro e he
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
        exact site_mem (trace_mem tr a (List.mem_reverse.mp ha))

theorem expansionWalkBounded : ExpansionWalkBounded := by
  intro es g start out size
  dsimp only
  intro outs sizes cost h
  obtain ⟨keys, spent⟩ := search_cost (start := start) outs sizes
  have eq : costOf (search es g start) = cost := by
    rcases h with ⟨s, hs, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [hs]; rfl
    · rw [hb]; rfl
  rw [eq] at keys spent
  refine ⟨?_, spent.tried, spent.nodes, spent.rows, spent.vectors⟩
  unfold capacity at keys
  rw [Nat.mul_comm (targets (searched es g)).length] at keys
  omega

theorem expansionLocal : ExpansionLocal := by
  intro es es' g start same
  have keep : ∀ e, e.src ∈ reached es g → (e ∈ es ↔ e ∈ es') := by
    intro e he
    have h : e ∈ (es.filter fun e => holds (reached es g) e.src) ↔
        e ∈ (es'.filter fun e => holds (reached es g) e.src) := by rw [same]
    simpa [List.mem_filter, holds_iff.mpr he] using h
  have front : ∀ x, x ∈ reached es' g ↔ x ∈ reached es g := by
    intro x
    rw [mem_reached, mem_reached]
    constructor
    · intro w
      -- Every application of the other graph at a reached writer is in this one.
      have grow : ∀ {u v}, L3.Walk (Step es') u v → L3.Walk (Step es) g u → L3.Walk (Step es) g v := by
        intro u v h
        induction h with
        | refl => exact id
        | next u w v s _ ih =>
          intro old
          obtain ⟨e, he, rfl, rfl⟩ := s
          exact ih (Kernel.L3.walkEnd old ⟨e, (keep e (mem_reached.mpr old)).mpr he, rfl, rfl⟩)
      exact grow w (.refl g)
    · exact walk_mono fun e he w => (keep e (mem_reached.mpr w)).mp he
  have own : searched es' g = searched es g := by
    unfold searched
    dsimp only
    rw [same]
    congr 1
    apply List.filter_congr
    intro e _
    exact Bool.eq_iff_iff.mpr (holds_iff.trans ((front e.src).trans holds_iff.symm))
  unfold search
  rw [own]

end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

namespace Kernel.L3.ExpansionLimit
export Kernel.L3 (walkEnd)
end Kernel.L3.ExpansionLimit
