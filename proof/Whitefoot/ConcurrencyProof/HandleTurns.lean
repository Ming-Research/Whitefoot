import Whitefoot.ConcurrencyProof.FrameReach
import Whitefoot.ConcurrencyProof.HandleStores
import Whitefoot.ConcurrencyProof.StepKeeps

/-! # Where a step puts and takes the handles of places and results (#1949)

`Neat` says what each strand's record keeps at every machine an execution
reaches (`neat`): the strands it has still to join are each named once, the
activation it began with belongs to its last frame, and the places it
accumulates into are of first activations. With it a return ends no binding
that holds a handle (`Gone.joined`), since those it does not check belong to
no running frame, and a result stays to be joined until a join takes it
(`results_lose`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel
namespace HandleSteps

open FrameReach FrameStep StepUses
open Lineage (Reserved)
open Strands (setL strandAt)

variable {C P : Type}

/-! ## Records -/

theorem dropLast_split {α : Type} {e : α} :
    ∀ {N L : List α}, e ∈ (N ++ L).dropLast → e ∈ N ∨ e ∈ L.dropLast
  | [], _, h => .inr h
  | a :: N, L, h => by
    cases c : N ++ L with
    | nil =>
      rw [List.cons_append, c] at h
      cases h
    | cons b t =>
      rw [List.cons_append, c] at h
      have h : e ∈ a :: (b :: t).dropLast := h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl List.mem_cons_self
      · rw [← c] at h
        exact (dropLast_split h).imp_left (List.mem_cons_of_mem _)

theorem dropLast_cons {α : Type} {e a : α} {L : List α} (h : e ∈ L.dropLast) : e ∈ (a :: L).dropLast := by
  cases L with
  | nil => cases h
  | cons b t => exact List.mem_cons_of_mem _ h

/-- What the records of a machine keep. -/
structure Neat (m : Machine P) : Prop where
  /-- Two frames of a strand started no strand in common. -/
  apart : ∀ y ∈ m.strands, (FrameReach.keys y).Pairwise fun e e' => ∀ i ∈ e.2, i ∉ e'.2
  /-- A strand that another joins is no longer one its frames have to join. -/
  joins : ∀ y ∈ m.strands, ∀ i, y.mode.joins i = true → ∀ e ∈ FrameReach.keys y, i ∉ e.2
  /-- Only a strand's last frame runs the activation it began with. -/
  last : ∀ y ∈ m.strands, ∀ e ∈ (FrameReach.keys y).dropLast, e.1 ≠ (y.id, 0)
  /-- A strand accumulates into a binding of the first activation of one that
  has a record. -/
  copies : ∀ y ∈ m.strands, ∀ d ∈ y.redirect, ∃ w n, d.2.root = .binding (w, 0) n ∧
    ∃ z ∈ m.strands, z.id = w
  /-- Only a strand that has completed has a result. -/
  result : ∀ y ∈ m.strands, y.completed = false → y.result = none

theorem neat_start [Code C P] (c : C) : Neat (Machine.start c : Machine P) := by
  have one : ∀ y ∈ (Machine.start c : Machine P).strands,
      y = { id := [], frames := [{ point := Code.entry c, act := ([], 0), origin := [] }] } :=
    fun y hy => List.mem_singleton.mp hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [one y hy]
    exact List.pairwise_singleton _ _
  · intro y hy i h
    rw [one y hy] at h
    cases h
  · intro y hy e h
    rw [one y hy] at h
    cases h
  · intro y hy d h
    rw [one y hy] at h
    cases h
  · intro y hy _
    rw [one y hy]

section
variable {m n : Machine P} {x X : Strand P} {new gone : List ActId} {B : List (Strand P)}

theorem born_new (w : Struct m) (hB : ∀ z ∈ B, Born m x.redirect z) {i : StrandId}
    (mem : i ∈ B.map (·.id)) (old : ∃ y ∈ m.strands, y.id = i) : False := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
  obtain ⟨y, hy, e⟩ := old
  exact (hB z hz).fresh (e ▸ w.inv.ids y hy)

/-- The first activation of a strand that has a record is numbered. -/
theorem first_allocated (w : Struct m) (hx : x ∈ m.strands) : Allocated m (x.id, 0) :=
  ⟨w.inv.first _, w.inv.ids x hx⟩

theorem bare_apart : ∀ {N : List FrameReach.Key}, (∀ e ∈ N, e.2 = []) →
    N.Pairwise fun e e' => ∀ i ∈ e.2, i ∉ e'.2
  | [], _ => .nil
  | a :: _, bare => by
    refine List.pairwise_cons.mpr ⟨fun _ _ i hi => ?_,
      bare_apart fun e he => bare e (List.mem_cons_of_mem _ he)⟩
    rw [bare a List.mem_cons_self] at hi
    cases hi

theorem neat_turn (w : Struct m) (k : Neat m) (hx : x ∈ m.strands) (turn : Turn m x X new gone B)
    (id : X.id = x.id) :
    ((FrameReach.keys X).Pairwise fun e e' => ∀ i ∈ e.2, i ∉ e'.2) ∧
      (∀ i, X.mode.joins i = true → ∀ e ∈ FrameReach.keys X, i ∉ e.2) ∧
      ∀ e ∈ (FrameReach.keys X).dropLast, e.1 ≠ (X.id, 0) := by
  have p1 := k.apart x hx
  have p2 := k.joins x hx
  have p3 := k.last x hx
  have old : ∀ {i : StrandId} {e : FrameReach.Key}, e ∈ FrameReach.keys x → i ∈ e.2 →
      ∃ y ∈ m.strands, y.id = i :=
    fun he hi => w.kids x hx _ (.inr ⟨_, he, hi⟩)
  have still : ∀ {md : Mode P}, md = .run → ∀ i, md.joins i = true →
      ∀ e ∈ FrameReach.keys X, i ∉ e.2 := by
    rintro _ rfl i h
    cases h
  rw [id]
  cases turn with
  | same hk _ hm =>
    rw [hk]
    exact ⟨p1, fun i h => p2 i ((hm i).symm.trans h), p3⟩
  | drop hk _ hm =>
    rw [hk, hm]
    exact ⟨p1, p2, p3⟩
  | joined _ hk _ _ _ hm =>
    refine ⟨by rw [hk]; exact p1, still hm, by rw [hk]; exact p3⟩
  | push _ _ hk hK bare _ fresh _ hm =>
    refine ⟨?_, still hm, ?_⟩
    · rw [hK, ← hk]
      refine List.pairwise_append.mpr ⟨?_, p1, ?_⟩
      · exact bare_apart bare
      · intro a ha b _ i hi
        rw [bare a ha] at hi
        cases hi
    · intro e he
      rw [hK, ← hk] at he
      rcases dropLast_split he with h | h
      · intro eq
        exact (fresh e h).1 (eq ▸ first_allocated w hx)
      · exact p3 e h
  | pop _ _ hk hK _ _ hm =>
    refine ⟨?_, still hm, ?_⟩
    · rw [hk] at p1
      rw [hK]
      exact (List.pairwise_cons.mp p1).2
    · rw [hK]
      rw [hk] at p3
      exact fun e he => p3 e (dropLast_cons he)
  | discard _ _ _ hK _ hm =>
    refine ⟨by rw [hK]; exact .nil, still hm, ?_⟩
    rw [hK]
    intro e he
    cases he
  | @tail a b A _ _ hk hK _ no _ hm =>
    refine ⟨?_, still hm, ?_⟩
    · rw [hk] at p1
      rw [hK]
      exact List.pairwise_cons.mpr ⟨fun _ _ i hi => (by cases hi), (List.pairwise_cons.mp p1).2⟩
    · intro e he
      rw [hK] at he
      rcases dropLast_split (N := [(b, [])]) he with h | h
      · cases List.mem_singleton.mp h
        intro eq
        exact no ((show b = (x.id, 0) from eq) ▸ first_allocated w hx)
      · rw [hk] at p3
        exact p3 e (dropLast_cons h)
  | @link a ks ks' A _ _ _ hk hK _ _ from' _ born apart =>
    have top : (a, ks) ∈ FrameReach.keys x := by rw [hk]; exact List.mem_cons_self
    have low : ∀ e ∈ A, e ∈ FrameReach.keys x := fun e he => by rw [hk]; exact List.mem_cons_of_mem _ he
    rw [hk] at p1
    have clear : ∀ {i : StrandId}, (i ∈ ks' ∨ X.mode.joins i = true) → ∀ e ∈ A, i ∉ e.2 := by
      intro i hi e he mem
      rcases from' i hi with was | new'
      · exact (List.pairwise_cons.mp p1).1 e he i was mem
      · exact born_new w born new' (old (low e he) mem)
    refine ⟨?_, ?_, ?_⟩
    · rw [hK]
      exact List.pairwise_cons.mpr ⟨fun e he i hi => clear (.inl hi) e he, (List.pairwise_cons.mp p1).2⟩
    · intro i hi e he
      rw [hK] at he
      rcases List.mem_cons.mp he with rfl | he
      · intro mem
        obtain ⟨was, no⟩ := apart i hi mem
        obtain ⟨y, hy, e⟩ := old top was
        exact no (e ▸ w.inv.ids y hy)
      · exact clear (.inr hi) e he
    · intro e he
      rw [hK] at he
      rw [hk] at p3
      cases A with
      | nil => cases he
      | cons b t =>
        have he : e ∈ (a, ks') :: (b :: t).dropLast := he
        rcases List.mem_cons.mp he with rfl | he
        · exact p3 (a, ks) List.mem_cons_self
        · exact p3 e (dropLast_cons he)

theorem Neat.step (w : Struct m) (k : Neat m) (hx : x ∈ m.strands)
    (h : Moved m n.strands n.store x X new gone B) : Neat n := by
  have born := Struct.moved_born h
  obtain ⟨t1, t2, t3⟩ := neat_turn w k hx h.turn h.id
  have grow : ∀ y ∈ m.strands, ∃ y' ∈ n.strands, y'.id = y.id := by
    intro y hy
    by_cases e : y.id = x.id
    · exact ⟨X, h.has, h.id.trans e.symm⟩
    · exact ⟨y, h.rest y hy e, rfl⟩
  have copied : ∀ d ∈ x.redirect, ∃ w n', d.2.root = .binding (w, 0) n' ∧ ∃ z ∈ n.strands, z.id = w := by
    intro d hd
    obtain ⟨v, n', e, z, hz, ez⟩ := k.copies x hx d hd
    obtain ⟨z', hz', e'⟩ := grow z hz
    exact ⟨v, n', e, z', hz', e'.trans ez⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases h.strands y hy with rfl | ⟨old, _⟩ | new'
    · exact t1
    · exact k.apart y old
    · rw [(born y new').keys]
      exact List.pairwise_singleton _ _
  · intro y hy i hi
    rcases h.strands y hy with rfl | ⟨old, _⟩ | new'
    · exact t2 i hi
    · exact k.joins y old i hi
    · rw [(born y new').mode] at hi
      cases hi
  · intro y hy e he
    rcases h.strands y hy with rfl | ⟨old, _⟩ | new'
    · exact t3 e he
    · exact k.last y old e he
    · rw [(born y new').keys] at he
      cases he
  · intro y hy d hd
    rcases h.strands y hy with rfl | ⟨old, _⟩ | new'
    · rw [h.redirect] at hd
      exact copied d hd
    · obtain ⟨v, n', e, z, hz, ez⟩ := k.copies y old d hd
      obtain ⟨z', hz', e'⟩ := grow z hz
      exact ⟨v, n', e, z', hz', e'.trans ez⟩
    · rcases (born y new').redirect d hd with was | ⟨n', e⟩
      · exact copied d was
      · exact ⟨y.id, n', e, y, hy, rfl⟩
  · intro y hy live
    rcases h.strands y hy with rfl | ⟨old, _⟩ | new'
    · cases r : y.result with
      | none => rfl
      | some v =>
        rcases h.result v r with was | ⟨_, done⟩
        · rw [k.result x hx h.live] at was
          cases was
        · rw [live] at done
          cases done
    · exact k.result y old live
    · exact (born y new').result

end

section
variable [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource} {x : Strand P} {o : ObjId}

/-- Every machine an execution reaches keeps its records so. -/
theorem neat (reach : Reaches c env (Machine.start c) m) : Neat m := by
  refine reaches_invariant (c := c) (env := env) Neat (neat_start c) ?_ reach
  intro a b s path k step
  have w := struct_reaches path
  rcases taken w.inv w.nd w.org step with ⟨hs, _⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
  · exact { apart := by rw [hs]; exact k.apart
            joins := by rw [hs]; exact k.joins
            last := by rw [hs]; exact k.last
            copies := by rw [hs]; exact k.copies
            result := by rw [hs]; exact k.result }
  · exact Neat.step w k (List.mem_of_find?_eq_some look) moved

/-! ## The steps that change no record -/

/-- The host's termination leaves the strands and the store. -/
theorem terminated (step : stepAt c env m .terminate = some n) :
    n.strands = m.strands ∧ n.store = m.store := by
  simp only [stepAt] at step
  split at step
  · unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact ⟨rfl, rfl⟩
  · cases step

/-- Where an event of a step comes from that uses an object or joins a strand. -/
theorem src_of (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) {e : Event}
    (mem : e ∈ stepEvents m n) (busy : Idle e.kind → ∃ i, e.kind = .join i) :
    ∃ s x before, src = .strand s ∧ m.strand? s = some x ∧
      StepUses.Src c m x (FirstHandle n) before e.kind := by
  rcases sources reach step with ⟨s, x, eq, look, es, tr, each⟩ | ⟨_, _, es, tr, each⟩
  · rw [StepCounts.stepEvents_append tr] at mem
    obtain ⟨pre, post, split⟩ := List.append_of_mem mem
    exact ⟨s, x, _, eq, look, (each pre e post split).src⟩
  · rw [StepCounts.stepEvents_append tr] at mem
    obtain ⟨idle, _, join⟩ := each e mem
    obtain ⟨i, eq⟩ := busy idle
    exact absurd eq (join i)

/-- A step joins a strand only from a record that was joining it. -/
theorem join_source (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {e : Event} (mem : e ∈ stepEvents m n) {i : StrandId} (kind : e.kind = .join i) :
    ∃ s x ids cells next, src = .strand s ∧ m.strand? s = some x ∧ x.pending = [] ∧
      x.mode = .joining ids cells next ∧ i ∈ ids := by
  obtain ⟨s, x, before, eq, look, from'⟩ := src_of reach step mem fun _ => ⟨i, kind⟩
  rw [kind] at from'
  cases from' with
  | idle _ _ join =>
    obtain ⟨owes, joins⟩ := join i rfl
    cases mode : x.mode with
    | joining ids cells next =>
      rw [mode] at joins
      exact ⟨s, x, _, _, _, eq, look, owes, mode, List.contains_iff_mem.mp (show ids.contains i = true from joins)⟩
    | _ =>
      rw [mode] at joins
      exact absurd joins (by simp [Mode.joins])

/-- A strand that joins runs rows after its step. -/
theorem joined_runs {s : StrandId} (step : stepAt c env m (.strand s) = some n) (look : m.strand? s = some x)
    (owes : x.pending = []) {ids : List StrandId} {cells : List Cell} {next : P}
    (mode : x.mode = .joining ids cells next) : ∃ X, n.strand? s = some X ∧ X.mode = .run := by
  obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env m s = some n)
  obtain ⟨hend, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = x' := Option.some.inj (look.symm.trans look')
  have hs := ReplaySteps.joining_strands hend look active room owes mode raw
  have fields := goto_fields ({ x with steps := x.steps + 1, mode := .run } : Strand P) next
  rw [ReplaySteps.commitOf step raw]
  refine ⟨({ x with steps := x.steps + 1, mode := .run } : Strand P).goto next, ?_, fields.2.2.2⟩
  show strandAt b.strands s = _
  rw [hs]
  exact Strands.strandAt_setL_self look
    (StepWalk.goto_id ({ x with steps := x.steps + 1, mode := .run } : Strand P) next).symm

/-! ## Places -/

/-- An activation whose binding holds a handle ends in a step only at the join
of the strand it began: a return checks each binding of its frame, but for
the copies it accumulates into, which are of another strand's first
activation, and a strand's first activation outlives its last return. -/
theorem Gone.joined (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (live : src ≠ .terminate) {p : Place} (h : Gone m src.concerns o p) :
    ∃ t k, p.root = .binding (t, 0) k ∧ ∃ e ∈ stepEvents m n, e.kind = .join t := by
  obtain ⟨act, k, t, root, ⟨x, look, shape⟩, checked, i⟩ := h
  obtain ⟨idle, run⟩ := checked x look
  rcases shape with ⟨rest, owes⟩ | ⟨_, ids, cells, next, mode, w, hw, rfl⟩ | ⟨_, mode, f, rest, frames, rfl⟩
  · rw [idle] at owes
    cases owes
  · exact ⟨w, k, root, StepKeeps.joinEvents reach step live look mode hw⟩
  · exfalso
    obtain ⟨last, held⟩ := run mode
    obtain ⟨w, mem, work⟩ := i.work
    have copied : (x.redirect.map (·.2)).any (·.root == Root.binding f.act k) = true := by
      cases no : (x.redirect.map (·.2)).any (·.root == Root.binding f.act k) with
      | true => rfl
      | false =>
        refine absurd (List.any_eq_true.mpr ⟨w, List.mem_filterMap.mpr ⟨_, mem, ?_⟩, work⟩)
          (Bool.eq_false_iff.mp held)
        simp only [root]
        rw [no]
        simp
    obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp copied
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    have s := struct_reaches reach
    have k' := neat reach
    have hx := List.mem_of_find?_eq_some look
    obtain ⟨v, n', e, z, hz, ez⟩ := k'.copies x hx d hd
    have act : f.act = (v, 0) := (Root.binding.inj ((beq_iff_eq.mp eq).symm.trans e)).1
    have own : f.act ∈ owned x := by simp [owned, FrameReach.keys, FrameReach.key, frames]
    have same : x.id = z.id := (s.apart x hx z hz f.act own).2 (by rw [act, ez])
    have act : f.act = (x.id, 0) := by rw [act, same, ez]
    cases rest with
    | nil => exact last f frames (by rw [act, StepWalk.found_id look])
    | cons g rest =>
      refine k'.last x hx (FrameReach.key f) ?_ act
      simp only [FrameReach.keys, frames, List.map_cons]
      exact List.mem_cons_self

/-- The activation whose binding holds a handle has not ended. -/
theorem held_act (reach : Reaches c env (Machine.start c) m) {p : Place} (h : m.heldAt o (.place p) = true)
    {act : ActId} {k : String} (root : p.root = .binding act k) : act ∈ m.store.acts := by
  have i : In m.store p o := of_decide_eq_true h
  obtain ⟨w, mem, _⟩ := i.work
  refine (inv_reaches reach (inv_start c)).bound act k ?_
  rw [← root, Store.root?_of_mem (FrameReads.roots_nodup reach) mem]
  rfl

/-- A place that holds a handle after a step held one before it, or the step
wrote it or began the activation whose binding it is. -/
theorem places_gain (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {p : Place} (h : n.heldAt o (.place p) = true) :
    m.heldAt o (.place p) = true ∨ m.puts n src o (.place p) = true := by
  have i : In n.store p o := of_decide_eq_true h
  rcases (placed reach step o).gain p i with old | ⟨a, mem, w, covers⟩ | ⟨act, k, root, fresh⟩
  · exact .inl (decide_eq_true old)
  · refine .inr ?_
    obtain ⟨e, he, kind⟩ := List.mem_map.mp mem
    simp only [Machine.puts, Bool.or_eq_true]
    refine .inl (List.any_eq_true.mpr ⟨e, he, ?_⟩)
    simp [kind, w, covers]
  · refine .inr ?_
    have now := held_act (reach.tail step) h root
    simp only [Machine.puts, Bool.or_eq_true, root]
    refine .inr ?_
    simp [fresh, now]

/-- A place that held a handle before a step holds one after it, or the step
wrote or consumed it, or joined the strand whose binding it is. -/
theorem places_lose (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {p : Place} (h : m.heldAt o (.place p) = true) :
    n.heldAt o (.place p) = true ∨ m.takes n src o (.place p) = true := by
  have i : In m.store p o := of_decide_eq_true h
  by_cases live : src = .terminate
  · subst live
    refine .inl (decide_eq_true ?_)
    rw [(terminated step).2]
    exact i
  rcases (placed reach step o).lose p i with still | ⟨a, mem, w, covers⟩ | gone
  · exact .inl (decide_eq_true still)
  · refine .inr ?_
    obtain ⟨e, he, kind⟩ := List.mem_map.mp mem
    simp only [Machine.takes, Bool.or_eq_true]
    refine .inl (List.any_eq_true.mpr ⟨e, he, ?_⟩)
    simp [kind, w, covers]
  · refine .inr ?_
    obtain ⟨t, k, root, e, he, kind⟩ := gone.joined reach step live
    simp only [Machine.takes, Bool.or_eq_true, root]
    refine .inr ?_
    simp only [beq_self_eq_true, Bool.true_and]
    exact List.any_eq_true.mpr ⟨e, he, by simp [kind]⟩

/-! ## Results -/

theorem kid_iff {i : StrandId} : m.joinsLater i = true ↔
    ∃ p ∈ m.strands, p.mode.joins i = true ∨ ∃ e ∈ FrameReach.keys p, i ∈ e.2 := by
  unfold Machine.joinsLater
  rw [List.any_eq_true]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  rw [Bool.or_eq_true, List.any_eq_true]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨FrameReach.key f, List.mem_map_of_mem hf, List.contains_iff_mem.mp h⟩
  · rintro ⟨_, he, h⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact ⟨f, hf, List.contains_iff_mem.mpr h⟩

theorem kids_of {y : Strand P} {i : StrandId} (h : y.mode.joins i = true ∨ ∃ e ∈ FrameReach.keys y, i ∈ e.2) :
    i ∈ StrandOrigins.kidsOf y.frames y.mode := by
  unfold StrandOrigins.kidsOf
  rcases h with j | ⟨_, he, hi⟩
  · refine List.mem_append_right _ ?_
    cases mode : y.mode with
    | joining ids cells next =>
      rw [mode] at j
      exact List.contains_iff_mem.mp j
    | _ =>
      rw [mode] at j
      cases j
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, hi⟩)

theorem result_iff {s : StrandId} : m.heldAt o (.result s) = true ↔
    m.joinsLater s = true ∧ ∃ y v, m.strand? s = some y ∧ y.result = some v ∧ o ∈ v.handleList := by
  simp only [Machine.heldAt, Bool.and_eq_true]
  refine and_congr_right fun _ => ?_
  cases m.strand? s with
  | none => simp
  | some y =>
    cases r : y.result with
    | none => simp [r]
    | some v => simp [r]

theorem same_results (hs : n.strands = m.strands) (s : StrandId) :
    n.heldAt o (.result s) = m.heldAt o (.result s) := by
  simp only [Machine.heldAt, Machine.joinsLater, Machine.strand?, hs]

/-- A result of a strand other than the one that steps was held before. -/
theorem results_gain (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {s : StrandId} (ne : s ≠ src.concerns) (h : n.heldAt o (.result s) = true) :
    m.heldAt o (.result s) = true := by
  have w := struct_reaches reach
  rcases taken w.inv w.nd w.org step with ⟨hs, _⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
  · rw [← same_results hs]
    exact h
  have born := Struct.moved_born moved
  have hx := List.mem_of_find?_eq_some look
  obtain ⟨joins, y, v, found, result, has⟩ := result_iff.mp h
  have idy := StepWalk.found_id found
  have hy : y ∈ m.strands := by
    rcases moved.strands y (List.mem_of_find?_eq_some found) with rfl | ⟨old, _⟩ | new'
    · exact absurd (idy.symm.trans (moved.id.trans (StepWalk.found_id look))) ne
    · exact old
    · rw [(born y new').result] at result
      cases result
  refine result_iff.mpr ⟨kid_iff.mpr ?_, y, v, idy ▸ strand?_of_nodup w.nd hy, result, has⟩
  obtain ⟨p, hp, kid⟩ := kid_iff.mp joins
  rcases moved.strands p hp with rfl | ⟨old, _⟩ | new'
  · rcases moved.turn.kids kid with was | new'
    · exact ⟨x, hx, was⟩
    · exact (born_new w born new' ⟨y, hy, idy⟩).elim
  · exact ⟨p, old, kid⟩
  · rw [(born p new').mode, (born p new').keys] at kid
    rcases kid with j | ⟨e, he, hi⟩
    · cases j
    · cases List.mem_singleton.mp he
      cases hi

/-- A strand has still to join each one it had to, or was joining it. -/
theorem kept_kids {X : Strand P} {new gone : List ActId} {B : List (Strand P)} (turn : Turn m x X new gone B)
    {i : StrandId} (h : x.mode.joins i = true ∨ ∃ e ∈ FrameReach.keys x, i ∈ e.2) :
    (X.mode.joins i = true ∨ ∃ e ∈ FrameReach.keys X, i ∈ e.2) ∨ x.mode.joins i = true := by
  rcases h with j | ⟨e, he, hi⟩
  · exact .inr j
  refine .inl ?_
  cases turn with
  | same hk _ _ => exact .inr ⟨e, hk ▸ he, hi⟩
  | drop hk _ _ => exact .inr ⟨e, hk ▸ he, hi⟩
  | joined _ hk _ _ _ _ => exact .inr ⟨e, hk ▸ he, hi⟩
  | push _ _ hk hK _ _ _ _ _ =>
    exact .inr ⟨e, by rw [hK, ← hk]; exact List.mem_append_right _ he, hi⟩
  | pop _ _ hk hK _ _ _ =>
    rw [hk] at he
    rcases List.mem_cons.mp he with rfl | he
    · cases hi
    · exact .inr ⟨e, hK ▸ he, hi⟩
  | discard _ _ hk _ _ _ =>
    rw [hk] at he
    cases List.mem_singleton.mp he
    cases hi
  | tail _ _ hk hK _ _ _ _ =>
    rw [hk] at he
    rcases List.mem_cons.mp he with rfl | he
    · cases hi
    · exact .inr ⟨e, by rw [hK]; exact List.mem_cons_of_mem _ he, hi⟩
  | link _ _ hk hK _ to _ _ _ _ =>
    rw [hk] at he
    rcases List.mem_cons.mp he with rfl | he
    · rcases to i hi with stays | j
      · exact .inr ⟨_, by rw [hK]; exact List.mem_cons_self, stays⟩
      · exact .inl j
    · exact .inr ⟨e, by rw [hK]; exact List.mem_cons_of_mem _ he, hi⟩

/-- A result still to be joined stays one, the same, until a step joins its
strand. -/
theorem results_lose (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {s : StrandId} (h : m.heldAt o (.result s) = true) :
    (n.heldAt o (.result s) = true ∧ n.strand? s = m.strand? s) ∨ ∃ e ∈ stepEvents m n, e.kind = .join s := by
  by_cases live : src = .terminate
  · subst live
    have hs := (terminated step).1
    exact .inl ⟨by rw [same_results hs]; exact h, by simp only [Machine.strand?, hs]⟩
  have w := struct_reaches reach
  rcases taken w.inv w.nd w.org step with ⟨hs, _⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
  · exact .inl ⟨by rw [same_results hs]; exact h, by simp only [Machine.strand?, hs]⟩
  have hx := List.mem_of_find?_eq_some look
  obtain ⟨joins, y, v, found, result, has⟩ := result_iff.mp h
  have idy := StepWalk.found_id found
  have hy := List.mem_of_find?_eq_some found
  have ne : y.id ≠ x.id := by
    intro e
    obtain rfl := found_unique w.nd hy hx e
    rw [(neat reach).result y hy moved.live] at result
    cases result
  have found' : n.strand? s = some y :=
    idy ▸ strand?_of_nodup (strandIds_nodup (reach.tail step)) (moved.rest y hy ne)
  obtain ⟨p, hp, kid⟩ := kid_iff.mp joins
  have still : (∃ q ∈ n.strands, q.mode.joins s = true ∨ ∃ e ∈ FrameReach.keys q, s ∈ e.2) →
      n.heldAt o (.result s) = true ∧ n.strand? s = m.strand? s := fun k =>
    ⟨result_iff.mpr ⟨kid_iff.mpr k, y, v, found', result, has⟩, found'.trans found.symm⟩
  by_cases e : p.id = x.id
  · obtain rfl := found_unique w.nd hp hx e
    rcases kept_kids moved.turn kid with stays | j
    · exact .inl (still ⟨X, moved.has, stays⟩)
    · cases mode : p.mode with
      | joining ids cells next =>
        rw [mode] at j
        exact .inr (StepKeeps.joinEvents reach step live look mode (List.contains_iff_mem.mp j))
      | _ =>
        rw [mode] at j
        cases j
  · exact .inl (still ⟨p, moved.rest p hp e, kid⟩)

/-- A step that joins a strand ends the first activation of each strand it
joins, and leaves its own record's frames. -/
theorem join_turn (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {s : StrandId} (h : ∃ e ∈ stepEvents m n, e.kind = .join s) :
    ∃ (x X : Strand P) (ids : List StrandId), m.strand? src.concerns = some x ∧
      Moved m n.strands n.store x X [] (ids.map fun i => ((i, 0) : ActId)) [] ∧
        FrameReach.keys X = FrameReach.keys x ∧ X.mode = .run ∧ x.mode.joins s = true ∧ s ∈ ids := by
  obtain ⟨e, he, kind⟩ := h
  obtain ⟨t, x, js, cells, next, rfl, look, owes, mode, mem⟩ := join_source reach step he kind
  obtain ⟨X', look', run⟩ := joined_runs step look owes mode
  have w := struct_reaches reach
  have was : x.mode.joins s = true := by
    rw [mode]
    exact List.contains_iff_mem.mpr mem
  rcases taken w.inv w.nd w.org step with ⟨hs, _⟩ | ⟨x₁, X, new, gone, B, look₁, moved, _⟩
  · have same : m.strand? t = some X' := by
      simp only [Machine.strand?, hs] at look'
      exact look'
    obtain rfl : x = X' := Option.some.inj (look.symm.trans same)
    rw [mode] at run
    cases run
  · obtain rfl : x = x₁ := Option.some.inj (look.symm.trans look₁)
    have here : n.strand? t = some X := by
      have := strand?_of_nodup (strandIds_nodup (reach.tail step)) moved.has
      rw [moved.id, StepWalk.found_id look] at this
      exact this
    obtain rfl : X = X' := Option.some.inj (here.symm.trans look')
    have turn := moved.turn
    cases turn with
    | same _ _ hm =>
      have j := (hm s).trans was
      rw [run] at j
      cases j
    | drop _ _ hm =>
      rw [run, mode] at hm
      cases hm
    | @joined ids _ hk _ all _ _ => exact ⟨x, X, ids, look, moved, hk, run, was, (all s).mp was⟩
    | push r => rw [mode] at r; cases r
    | pop r => rw [mode] at r; cases r
    | discard r => rw [mode] at r; cases r
    | tail r => rw [mode] at r; cases r
    | link r => rw [mode] at r; cases r

/-- A joined strand's result is no longer one to be joined. -/
theorem joined_result (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {s : StrandId} (h : ∃ e ∈ stepEvents m n, e.kind = .join s) : n.heldAt o (.result s) = false := by
  refine Bool.eq_false_iff.mpr fun held => ?_
  obtain ⟨x, X, ids, look, moved, hk, run, was, _⟩ := join_turn reach step h
  have w := struct_reaches reach
  have hx := List.mem_of_find?_eq_some look
  obtain ⟨p, hp, kid⟩ := kid_iff.mp (result_iff.mp held).1
  rcases moved.strands p hp with rfl | ⟨old, ne⟩ | new'
  · rcases kid with j | ⟨e, he, hi⟩
    · rw [run] at j
      cases j
    · exact (neat reach).joins x hx s was e (hk ▸ he) hi
  · exact ne ((StepKeeps.kidsApart reach (i := s) (strand?_of_nodup w.nd old) look (kids_of kid)
      (kids_of (.inl was))).trans (StepWalk.found_id look).symm)
  · cases new'

/-- The bindings of a joined strand's first activation hold no handle. -/
theorem joined_places (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {s : StrandId} (h : ∃ e ∈ stepEvents m n, e.kind = .join s) {p : Place} {k : String}
    (root : p.root = .binding (s, 0) k) : n.heldAt o (.place p) = false := by
  refine Bool.eq_false_iff.mpr fun held => ?_
  obtain ⟨x, X, ids, _, moved, _, _, _, mem⟩ := join_turn reach step h
  have there := held_act (reach.tail step) held root
  rcases (moved.acts _).mp there with a | a | ⟨_, a⟩
  · cases a
  · cases a
  · exact a (List.mem_map.mpr ⟨s, mem, rfl⟩)

/-! ## Statements -/

/-- A step leaves the record of each strand but the one it concerns. -/
theorem others_stay (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {s : StrandId} (ne : s ≠ src.concerns) {y : Strand P} (look : m.strand? s = some y) :
    n.strand? s = some y := by
  have w := struct_reaches reach
  rcases taken w.inv w.nd w.org step with ⟨hs, _⟩ | ⟨x, X, new, gone, B, lookx, moved, _⟩
  · simp only [Machine.strand?, hs]
    exact look
  · have id := StepWalk.found_id look
    have stays := moved.rest y (List.mem_of_find?_eq_some look) fun e =>
      ne (id.symm.trans (e.trans (StepWalk.found_id lookx)))
    exact id ▸ strand?_of_nodup (strandIds_nodup (reach.tail step)) stays

theorem statement_iff {s : StrandId} : m.heldAt o (.statement s) = true ↔
    ∃ y, m.strand? s = some y ∧ HeldLive.Holds y o := by
  simp only [Machine.heldAt, HeldLive.Holds]
  cases m.strand? s with
  | none => simp
  | some y => simp

theorem terminated_statement (step : stepAt c env m .terminate = some n) (s : StrandId) :
    n.heldAt o (.statement s) = m.heldAt o (.statement s) := by
  simp only [Machine.heldAt, Machine.strand?, (terminated step).1]

/-- What the step keeps of the record it sets. -/
theorem concerned (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (live : src ≠ .terminate) : StepKeeps.Kept m n src.concerns :=
  StepKeeps.kept (inv_reaches reach (inv_start c)).record
    (fun x look => (StepKeeps.sound reach _ x look).fit) step live

/-- A statement a strand has begun after a step it had begun before, or the
step begins it. -/
theorem statements_gain (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {s : StrandId} (h : n.heldAt o (.statement s) = true) : m.heldAt o (.statement s) = true ∨
      (s = src.concerns ∧ ∃ e ∈ stepEvents m n, e.kind = .atomicBegin o) := by
  by_cases live : src = .terminate
  · subst live
    rw [terminated_statement step] at h
    exact .inl h
  obtain ⟨y, look, holds⟩ := statement_iff.mp h
  by_cases e : s = src.concerns
  · obtain ⟨x, X, lookx, lookX, k⟩ := concerned reach step live
    rw [← e] at lookx lookX
    obtain rfl : X = y := Option.some.inj (lookX.symm.trans look)
    rcases k.stated o holds with was | begun
    · exact .inl (statement_iff.mpr ⟨x, lookx, was⟩)
    · exact .inr ⟨e, begun⟩
  · have w := struct_reaches reach
    rcases taken w.inv w.nd w.org step with ⟨hs, _⟩ | ⟨x, X, new, gone, B, lookx, moved, _⟩
    · simp only [Machine.strand?, hs] at look
      exact .inl (statement_iff.mpr ⟨y, look, holds⟩)
    have id := StepWalk.found_id look
    rcases moved.strands y (List.mem_of_find?_eq_some look) with rfl | ⟨old, _⟩ | new'
    · exact absurd (id.symm.trans (moved.id.trans (StepWalk.found_id lookx))) e
    · exact .inl (statement_iff.mpr ⟨y, id ▸ strand?_of_nodup w.nd old, holds⟩)
    · have born := Struct.moved_born moved y new'
      rcases holds with held | begun
      · rw [born.holding] at held
        cases held
      · rw [born.mode] at begun
        cases begun

/-- A statement a strand had begun stays begun, or the step completes it. -/
theorem statements_lose (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {s : StrandId} (h : m.heldAt o (.statement s) = true) : n.heldAt o (.statement s) = true ∨
      (s = src.concerns ∧ ∃ e ∈ stepEvents m n, e.kind = .atomicEnd o) := by
  by_cases live : src = .terminate
  · subst live
    rw [terminated_statement step]
    exact .inl h
  obtain ⟨y, look, holds⟩ := statement_iff.mp h
  by_cases e : s = src.concerns
  · obtain ⟨x, X, lookx, lookX, k⟩ := concerned reach step live
    rw [← e] at lookx lookX
    obtain rfl : x = y := Option.some.inj (lookx.symm.trans look)
    rcases k.marks o holds with still | ended
    · exact .inl (statement_iff.mpr ⟨X, lookX, still⟩)
    · exact .inr ⟨e, ended⟩
  · exact .inl (statement_iff.mpr ⟨y, others_stay reach step e look, holds⟩)

end

end HandleSteps
end Kernel
