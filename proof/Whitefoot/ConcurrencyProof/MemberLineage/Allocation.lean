module

public import Whitefoot.ConcurrencyProof.MemberLineage.Frames

/-! # Allocation across a whole overlap step

The row and the update of the site count precede the batch. Only the
in-order choice emits the parameter binding events after the batch.
Neither changes the starting child number.
-/

@[expose] public section


namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u v w : Machine P}
  {st t : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {o x : StrandId} {len site : Nat} {take : Bool} {extra : List (Strand P)}

def siteStep (u : Machine P) (o : StrandId) : Machine P :=
  u.setCounts o { u.counts o with sites := (u.counts o).sites + 1 }

theorem siteCounts (u : Machine P) (o x : StrandId) :
    (siteStep u o).counts x =
      if x = o then { u.counts o with sites := (u.counts o).sites + 1 } else u.counts x :=
  countsSet _ _ _ _

theorem Executing.base (r : Executing c env last m n u st f fs ctl) :
    ((siteStep u f.origin).counts f.origin).started = (m.counts f.origin).started := by
  simp [siteCounts, r.quiet.count]

theorem Executing.allocate (r : Executing c env last m n u st f fs ctl)
    (a : Allocation Any f.origin len site 0 take (siteStep u f.origin) v)
    (post : Quiet Any f.origin [] v w) {eff : List Effect}
    (eq : n = commit (w.setStrand t) eff) :
    Allocation Any f.origin len site 0 take m n := by
  have pre := r.quiet
  rw [r.origin] at pre
  have before := pre.store r.turn.state.roots
  have after := post.store a.roots
  have trace : Trace Any f.origin [] m (siteStep u f.origin) :=
    pre.trace.trans (.same rfl)
  have acts : ∀ b, b ∈ n.store.acts ↔ b ∈ m.store.acts ∨
      (b.2 = 0 ∧ Fresh f.origin (m.counts f.origin).started len b.1) := by
    intro b
    rw [eq]
    change b ∈ w.store.acts ↔ _
    rw [after.2, a.acts, r.base]
    change (b ∈ u.store.acts ∨ _) ↔ _
    rw [before.2]
  have members : ∀ d, d ∈ n.members ↔ d ∈ m.members ∨
      Recorded f.origin (m.counts f.origin).started len site 0 take d := by
    intro d
    rw [eq]
    change d ∈ w.members ↔ _
    rw [post.members, a.records, r.base]
    change (d ∈ u.members ∨ _) ↔ _
    rw [pre.members]
  refine ⟨by rw [eq]; exact after.1,
    by rw [eq]; exact (trace.trans a.trace).trans post.trace, acts, members, ?_, ?_⟩
  · intro x
    rw [eq]
    change (w.counts x).acts = _
    rw [post.count, a.numbers, siteCounts]
    split
    · subst x; simp [pre.count]
    · rw [pre.count]
  · intro x
    rw [eq]
    change (w.counts x).started = _
    rw [post.count, a.started, siteCounts]
    by_cases e : x = f.origin
    · subst x; simp [pre.count]
    · simp [e, pre.count]

theorem Allocation.growth {N : StrandId → Prop} (a : Allocation N o len site 0 take m n)
    (upd : Update m n t extra) : Growth m n :=
  upd.growth (fun x => by simp [a.numbers]) (fun x => by rw [a.started]; omega)

theorem Allocation.keep {N : StrandId → Prop} (a : Allocation N o len site 0 take m n) (s : StrandId) :
    Survives m n s :=
  fun b _ live => (a.acts b).mpr (.inl live)

theorem Allocation.live {N : StrandId → Prop} (a : Allocation N o len site 0 take m n)
    (fresh : Fresh o (m.counts o).started len x) : (x, 0) ∈ n.store.acts :=
  (a.acts _).mpr (.inr ⟨rfl, fresh⟩)

theorem Allocation.next {N : StrandId → Prop} (a : Allocation N o len site 0 take m n) :
    (m.counts o).started + len ≤ (n.counts o).started := by
  simp [a.started]

theorem Allocation.newRecord {N : StrandId → Prop} (a : Allocation N o len site 0 take m n) {k : MemberKey}
    (mem : (x, k) ∈ n.members) (absent : (x, k) ∉ m.members) :
    Fresh o (m.counts o).started len x ∧ k = ⟨o, site, k.index, take⟩ ∧
      k.index < len ∧ x = o ++ [(m.counts o).started + k.index] := by
  obtain ⟨i, hi, eq⟩ := ((a.records _).mp mem).resolve_left absent
  simp only [Prod.mk.injEq, Nat.zero_add] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact ⟨⟨i, hi, rfl⟩, rfl, hi, rfl⟩

theorem Executing.batch (r : Executing c env last m n u st f fs ctl)
    (a : Allocation Any f.origin len site 0 take m n) (upd : Update m n t extra)
    (same : Continues st t) (sound : Sound n t) (added : Added c env last m n st extra) :
    Advance c env last m n st.id := by
  refine r.turn.finish upd same (fun d hd => (a.records d).mpr (.inl hd)) (a.growth upd)
    a.roots sound (fun x _ _ => a.keep x) added ?_
  rw [r.origin]
  exact ⟨[], a.trace, .batch a.acts, by simp, by simp [Clear]⟩

theorem firstFrame {s : StrandId} (positive : 0 < (m.counts f.origin).acts)
    (own : Owner m s f.origin) (live : (f.origin, 0) ∈ m.store.acts)
    (first : First f) : FrameAt m s f := by
  obtain ⟨act, dest, kids⟩ := first
  exact ⟨own, by rw [act], by rw [act]; exact positive, by rw [act]; exact live,
    by simp [dest], by simp [kids]⟩

theorem singleton (pt : P) (positive : 0 < (m.counts x).acts)
    (used : Reserved m x) (live : (x, 0) ∈ m.store.acts) :
    Stack m x [{ point := pt, act := (x, 0), origin := x }] := by
  refine ⟨by simp, ?_⟩
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact firstFrame positive ⟨used, self _, fun _ _ h => h⟩ live ⟨rfl, rfl, rfl⟩

end Kernel.Lineage
