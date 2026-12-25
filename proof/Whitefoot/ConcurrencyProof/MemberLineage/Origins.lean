import Whitefoot.ConcurrencyProof.MemberLineage.Locality

/-! # Which strand owns an activation

The child counter bounds every edge of an allocated origin, including
edges for members executed in order. Only some origins have strands.
The owner of a frame is the longest strand prefix of its origin.
-/

namespace Kernel.Lineage

variable {P : Type} {m n : Machine P} {x y z s t o : StrandId}
  {st : Strand P} {a : ActId} {i base len : Nat}

theorem self (x : StrandId) : x <+: x := ⟨[], by simp⟩

theorem shorter (hx : x <+: z) (hy : y <+: z) (le : x.length ≤ y.length) : x <+: y := by
  apply List.prefix_iff_eq_take.mpr
  rw [List.prefix_iff_eq_take.mp hy, List.take_take, Nat.min_eq_left le]
  exact List.prefix_iff_eq_take.mp hx

theorem equal (h : x <+: y) (le : y.length ≤ x.length) : x = y := by
  exact (List.prefix_iff_eq_take.mp h).trans (List.take_of_length_le le)

theorem lastChild {i : Nat} (h : x <+: y ++ [i]) : x <+: y ∨ x = y ++ [i] := by
  by_cases le : x.length ≤ y.length
  · exact .inl (shorter h ⟨[i], rfl⟩ le)
  · exact .inr (equal h (by simp; omega))

def Fresh (o : StrandId) (base len : Nat) (x : StrandId) : Prop :=
  ∃ j, j < len ∧ x = o ++ [base + j]

theorem Fresh.child (h : Fresh o base len x) : ∃ i, x = o ++ [i] := by
  obtain ⟨j, _, eq⟩ := h
  exact ⟨_, eq⟩

theorem Fresh.first : Fresh o base (len + 1) (o ++ [base]) :=
  ⟨0, Nat.zero_lt_succ _, rfl⟩

theorem Fresh.cons : Fresh o base (len + 1) x ↔
    x = o ++ [base] ∨ Fresh o (base + 1) len x := by
  constructor
  · rintro ⟨_ | j, h, eq⟩
    · exact .inl eq
    · exact .inr ⟨j, by omega, by rw [eq, show base + j.succ = base + 1 + j by omega]⟩
  · rintro (rfl | ⟨j, h, eq⟩)
    · exact .first
    · exact ⟨j + 1, by omega, by rw [eq, show base + (j + 1) = base + 1 + j by omega]⟩

theorem Fresh.later (h : Fresh o (base+1) len x) : x ≠ o ++ [base] := by
  obtain ⟨j, _, rfl⟩ := h
  intro eq
  have : base + 1 + j = base := (List.cons.inj (List.append_cancel_left eq)).1
  omega

theorem lengthLe (h : x <+: y) : x.length ≤ y.length := by
  obtain ⟨r, rfl⟩ := h
  simp

theorem sameEdge {j : Nat} (eq : x ++ [i] = y ++ [j]) : x = y ∧ i = j := by
  have len := congrArg List.length eq
  simp at len
  have pre : x <+: y ++ [j] := ⟨[i], eq⟩
  have same : x = y := equal (shorter pre ⟨[j], rfl⟩ (Nat.le_of_eq len)) (Nat.le_of_eq len.symm)
  subst y
  exact ⟨rfl, (List.cons.inj (List.append_cancel_left eq)).1⟩

def Present (m : Machine P) (x : StrandId) : Prop :=
  ∃ st, m.strand? x = some st

/-- Every edge on an existing origin's path has already been counted. -/
def Reserved (m : Machine P) (x : StrandId) : Prop :=
  ∀ o i, o ++ [i] <+: x → i < (m.counts o).started

theorem Reserved.above (h : Reserved m x) (pre : y <+: x) : Reserved m y :=
  fun o i sub => h o i (List.IsPrefix.trans sub pre)

theorem Reserved.excludes (h : Reserved m x)
    (new : Fresh o (m.counts o).started len y) : ¬ y <+: x := by
  obtain ⟨i, _, rfl⟩ := new
  intro pre
  have := h _ _ pre
  omega

/-- The strand of the frame and the frame's origin can differ by
arbitrarily many in-order launches. -/
structure Owner (m : Machine P) (s o : StrandId) : Prop where
  used : Reserved m o
  under : s <+: o
  longest : ∀ x, Present m x → x <+: o → x <+: s

theorem Owner.unique (h : Owner m s o) (k : Owner m t o)
    (hs : Present m s) (ht : Present m t) : s = t :=
  equal (k.longest s hs h.under) (lengthLe (h.longest t ht k.under))

/-- An outstanding join names immediate children of the current origin. -/
def Child (m : Machine P) (o x : StrandId) : Prop :=
  Present m x ∧ ∃ i, x = o ++ [i]

theorem Child.parent (h : Child m o x) (owner : Owner m s o) (hy : Present m y)
    (pre : y <+: x) : y <+: s ∨ y = x := by
  obtain ⟨_, i, rfl⟩ := h
  exact (lastChild pre).imp (owner.longest y hy) id

/-- What cannot be undone by any step, including a join. A new strand
cannot start on an already reserved path. -/
structure Growth (m n : Machine P) : Prop where
  numbers : ∀ x, (m.counts x).acts ≤ (n.counts x).acts
  started : ∀ x, (m.counts x).started ≤ (n.counts x).started
  present : ∀ x, Present m x → Present n x
  old : ∀ x, Reserved m x → Present n x → Present m x

theorem Growth.reserved (g : Growth m n) (h : Reserved m x) : Reserved n x :=
  fun o i pre => Nat.lt_of_lt_of_le (h o i pre) (g.started o)

theorem Growth.owner (g : Growth m n) (h : Owner m s o) : Owner n s o :=
  ⟨g.reserved h.used, h.under, fun x hx pre =>
    h.longest x (g.old x (h.used.above pre) hx) pre⟩

theorem Growth.child (g : Growth m n) (h : Child m o x) : Child n o x :=
  ⟨g.present _ h.1, h.2⟩

theorem Growth.fresh (g : Growth m n) (used : Reserved m o)
    (next : (m.counts o).started + len ≤ (n.counts o).started)
    (new : Fresh o (m.counts o).started len x) : Reserved n x := by
  obtain ⟨i, hi, rfl⟩ := new
  intro y j pre
  rcases lastChild pre with sub | eq
  · exact g.reserved used y j sub
  · obtain ⟨rfl, rfl⟩ := sameEdge eq
    omega

theorem Growth.inOrder (g : Growth m n) (h : Owner m s o)
    (next : (m.counts o).started + len ≤ (n.counts o).started)
    (new : Fresh o (m.counts o).started len x) (absent : ¬ Present n x) :
    Owner n s x := by
  refine ⟨g.fresh h.used next new, List.IsPrefix.trans h.under ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := new.child
    exact ⟨[i], rfl⟩
  · intro y hy pre
    obtain ⟨i, rfl⟩ := new.child
    rcases lastChild pre with sub | rfl
    · exact (g.owner h).longest y hy sub
    · contradiction

/-- A frame carries the destinations and outstanding children saved at
this origin, even while another frame is on top. -/
structure FrameAt (m : Machine P) (s : StrandId) (f : Frame P) : Prop where
  owner : Owner m s f.origin
  origin : f.act.1 = f.origin
  number : f.act.2 < (m.counts f.origin).acts
  live : f.act ∈ m.store.acts
  dest : ∀ p ∈ f.dests, Local f.origin p
  children : ∀ x ∈ f.children, Child m f.origin x

variable {f : Frame P} {fs : List (Frame P)}

theorem FrameAt.act (h : FrameAt m s f) : Owner m s f.act.1 := h.origin.symm ▸ h.owner

theorem FrameAt.move (h : FrameAt m s f) (g : Growth m n) (live : f.act ∈ n.store.acts) :
    FrameAt n s f :=
  ⟨g.owner h.owner, h.origin, Nat.lt_of_lt_of_le h.number (g.numbers _), live,
    h.dest, fun x hx => g.child (h.children x hx)⟩

theorem FrameAt.point (h : FrameAt m s f) (p : P) : FrameAt m s { f with point := p } :=
  ⟨h.owner, h.origin, h.number, h.live, h.dest, h.children⟩

theorem FrameAt.withChildren (h : FrameAt m s f) {xs : List StrandId}
    (ok : ∀ x ∈ xs, Child m f.origin x) : FrameAt m s { f with children := xs } :=
  ⟨h.owner, h.origin, h.number, h.live, h.dest, ok⟩

def Survives (m n : Machine P) (s : StrandId) : Prop :=
  ∀ a : ActId, Owner m s a.1 → a ∈ m.store.acts → a ∈ n.store.acts

structure Stack (m : Machine P) (s : StrandId) (fs : List (Frame P)) : Prop where
  nodup : (fs.map Frame.act).Nodup
  frame : ∀ f ∈ fs, FrameAt m s f

theorem Stack.move (h : Stack m s fs) (g : Growth m n) (keep : Survives m n s) :
    Stack n s fs :=
  ⟨h.nodup, fun f hf =>
    let ok := h.frame f hf
    ok.move g (keep f.act ok.act ok.live)⟩

theorem Stack.head (h : Stack m s (f :: fs)) : FrameAt m s f :=
  h.frame f List.mem_cons_self

theorem Stack.tail (h : Stack m s (f :: fs)) : Stack m s fs :=
  ⟨(List.nodup_cons.mp h.nodup).2, fun g hg => h.frame g (List.mem_cons_of_mem _ hg)⟩

theorem Stack.cons (h : Stack m s fs) (ok : FrameAt m s f) (new : f.act ∉ fs.map Frame.act) :
    Stack m s (f :: fs) := by
  refine ⟨List.nodup_cons.mpr ⟨new, h.nodup⟩, ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | tail
  · exact ok
  · exact h.frame x tail

theorem Stack.change (h : Stack m s (f :: fs)) {f' : Frame P}
    (ok : FrameAt m s f') (act : f'.act = f.act) : Stack m s (f' :: fs) :=
  h.tail.cons ok (act.symm ▸ (List.nodup_cons.mp h.nodup).1)

theorem Stack.point (h : Stack m s (f :: fs)) (p : P) : Stack m s ({ f with point := p } :: fs) :=
  h.change (h.head.point p) rfl

theorem Stack.pop (h : Stack m s (f :: fs)) (g : Growth m n)
    (kept : ∀ a, a ≠ f.act → a ∈ m.store.acts → a ∈ n.store.acts) : Stack n s fs := by
  refine ⟨h.tail.nodup, ?_⟩
  intro x hx
  have ok := h.tail.frame x hx
  refine ok.move g (kept _ ?_ ok.live)
  intro eq
  exact (List.nodup_cons.mp h.nodup).1 (List.mem_map.mpr ⟨x, hx, eq⟩)

def Active (m : Machine P) (x : StrandId) : Prop :=
  ∃ t, m.strand? x = some t ∧ t.completed = false

theorem Active.present (h : Active m x) : Present m x :=
  ⟨_, h.choose_spec.1⟩

def Clear (m : Machine P) (ids : List StrandId) : Prop :=
  ∀ x ∈ ids, ¬ Active m x

def Protected (m n : Machine P) (y : StrandId) : Prop :=
  ∀ a : ActId, y <+: a.1 → (a ∈ m.store.acts ↔ a ∈ n.store.acts) ∧
    ∀ e ∈ stepEvents m n, ∀ acc, e.kind = .access acc →
      ∀ name, acc.place.overlaps (Place.binding a name) = false

theorem countsSet (m : Machine P) (o : StrandId) (c : Counts) (x : StrandId) :
    (m.setCounts o c).counts x = if x = o then c else m.counts x := by
  by_cases eq : x = o
  · subst x; simp [Machine.setCounts, Machine.counts]
  have filter : ∀ l : List (StrandId × Counts),
      (l.filter (·.1 != o)).find? (·.1 == x) = l.find? (·.1 == x) := by
    intro l
    induction l with
    | nil => rfl
    | cons d ds ih =>
      by_cases h : d.1 = o
      · have miss : (d.1 == x) = false := by simp [h, Ne.symm eq]
        have drop : (d.1 != o) = false := by simp [h]
        rw [List.filter_cons, ite_eq_right (by simp [drop])]
        rw [List.find?_cons, miss]
        exact ih
      · have keep : (d.1 != o) = true := by simp [h]
        rw [List.filter_cons, ite_eq_left keep]
        simp only [List.find?_cons, ih]
  simp [Machine.setCounts, Machine.counts, eq, Ne.symm eq, filter]

theorem mapped (t : Strand P) (x : StrandId) (xs : List (Strand P)) :
    (xs.map fun a => if a.id == t.id then t else a).find? (·.id == x) =
      (xs.find? (·.id == x)).map (fun a => if x = t.id then t else a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons, ih]
    by_cases same : a.id = t.id
    · by_cases hit : t.id = x
      · simp [same, hit]
      · have miss : (t.id == x) = false := by simp [hit]
        simp [same, miss]
    · by_cases hit : a.id = x
      · subst x; simp [same]
      · have miss : (a.id == x) = false := by simp [hit]
        simp [same, miss]

/-- No step leaves an ended machine, so every machine on a path to an
unended endpoint is unended. This excludes the host's termination. -/
theorem openOfReaches {C : Type} [Code C P] {c : C} {env : Env} {u v : Machine P} (path : Reaches c env u v) (running : v.ended = none) :
    u.ended = none := by
  cases h : u.ended with
  | none => rfl
  | some _ =>
    rw [reaches_from_ended path (by simp [h]), h] at running
    cases running

end Kernel.Lineage

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

theorem Kernel.Lineage.foundId : type_of% @Kernel.Machine.strand?_id := @Kernel.Machine.strand?_id
