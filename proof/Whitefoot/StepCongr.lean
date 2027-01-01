module

public import Whitefoot.Alike
public import Whitefoot.Forget

/-!
# One step of a strand from two related machines

The step function reads a machine only through lookups, and changes it only
through a few operations. A relation of two machines under which every such
read agrees, and which each operation keeps, is therefore kept by a whole
step: from two related machines a strand takes the same step, to related
machines, with the same effects, or stops in both for the same reason.

`Congr` lists the reads and the operations; the theorems below compare the
two machines at each operation of a step once, for every such relation.
`ForgetProof.lean` instantiates it for machines that differ in their traces
between host events and in their strands' counts of steps,
`ConcurrencyProof/AlikeProof.lean` for machines that differ in the order of
their lists, and `ConcurrencyProof/DeterminismSteps.lean` for a machine and
itself, which gives what a step keeps of one machine. The host's production
composes operations of a strand's step and is compared here too
(`Congr.production`).

Two stores are related by `T`, which gives at least that they hold the same
values and activations (`StoreLike`), and two records of one strand by their
counts of steps and by the window changes they carry alone (`Steps`).

A row's step may also make a window record, which reads the machine and the
records made before. `Rows` says what a relation asks of the records two codes
with the same rows make: that of a relation under which the machines hold the
same records follows from what they hold (`exactRows`), and one that leaves
records out keeps whatever two rows record (`looseRows`). `Unrecorded.lean`
compares a code with the one that records nothing.
-/

@[expose] public section


namespace Kernel.StepCongr

/-- The window changes a strand carries. -/
abbrev Carried := List (ActId × List WindowExtent)

variable {C D P : Type} {s t : Store} {T : Store → Store → Prop} {ok : Nat → Nat → Prop}
variable {wk : Carried → Carried → Prop}

/-! ## Two stores -/

/-- Two stores hold the same bindings, whatever the order of their lists. -/
structure StoreLike (s t : Store) : Prop where
  roots : s.roots.Perm t.roots
  root? : ∀ r, s.root? r = t.root? r
  acts : ∀ a, a ∈ s.acts ↔ a ∈ t.acts

theorem StoreLike.get (h : StoreLike s t) (p : Place) : s.get? p = t.get? p := by
  simp only [Store.get?, h.root?]

theorem StoreLike.windowHolders (h : StoreLike s t) (act : ActId) :
    s.windowHolders act = t.windowHolders act := by
  simp only [Store.windowHolders]
  apply congrArg (List.map (Root.binding act))
  let cmp := fun a b : String => decide (a ≤ b)
  have sorted := List.pairwise_mergeSort (le := cmp)
    (fun a b c ab bc => decide_eq_true (Std.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
    (fun a b => by simpa [cmp] using (Std.le_total (a := a) (b := b)))
  have unique : ∀ {xs ys : List String}, xs.Perm ys →
      xs.Pairwise (fun a b => cmp a b = true) →
      ys.Pairwise (fun a b => cmp a b = true) → xs = ys := by
    intro xs
    induction xs with
    | nil => intro ys perm _ _; cases perm.nil_eq; rfl
    | cons x xs ih =>
      intro ys perm left right
      cases ys with
      | nil => cases perm.symm.nil_eq
      | cons y ys =>
        have xy : x = y := by
          rcases List.mem_cons.mp (perm.subset List.mem_cons_self) with eq | hx
          · exact eq
          rcases List.mem_cons.mp (perm.symm.subset List.mem_cons_self) with eq | hy
          · exact eq.symm
          exact Std.le_antisymm (of_decide_eq_true ((List.pairwise_cons.mp left).1 y hy))
            (of_decide_eq_true ((List.pairwise_cons.mp right).1 x hx))
        subst y
        exact congrArg (List.cons x) (ih perm.cons_inv left.tail right.tail)
  refine unique ?_ (sorted _) (sorted _)
  exact (List.mergeSort_perm _ _).trans ((h.roots.filterMap _).trans (List.mergeSort_perm _ _).symm)

private theorem top_le (origin : StrandId) (as : List ActId) (k : Nat) :
    as.foldr (fun a n => if a.1 == origin then max a.2 n else n) 0 ≤ k ↔
      ∀ a ∈ as, a.1 = origin → a.2 ≤ k := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.forall_mem_cons, ← ih, List.foldr_cons]
    by_cases same : a.1 = origin
    · rw [ite_eq_left (beq_iff_eq.mpr same), Nat.max_le]
      exact ⟨fun h => ⟨fun _ => h.1, h.2⟩, fun h => ⟨h.1 same, h.2⟩⟩
    · rw [ite_eq_right (fun h => same (beq_iff_eq.mp h))]
      exact ⟨fun h => ⟨fun e => (same e).elim, h⟩, fun h => h.2⟩

theorem StoreLike.windowStarter (h : StoreLike s t) (id : StrandId) (member : Bool) (o : StrandId) :
    s.windowStarter id member o = t.windowStarter id member o := by
  let top := fun (xs : List ActId) =>
    xs.foldr (fun a n => if a.1 == o.dropLast then max a.2 n else n) 0
  have le (k : Nat) : top s.acts ≤ k ↔ top t.acts ≤ k := by
    simp only [top, top_le, h.acts]
  have eq : top s.acts = top t.acts := Nat.le_antisymm ((le _).mpr (Nat.le_refl _)) ((le _).mp (Nat.le_refl _))
  dsimp only [top] at eq
  simp only [Store.windowStarter, eq]

theorem StoreLike.windows [Code C P] (h : StoreLike s t) {u v : Store} (post : StoreLike u v)
    (code : C) (st : Strand P) (f : Frame P) (fs : List (Frame P)) (ctl : Control P) :
    windowBoundary code s u st f fs ctl = windowBoundary code t v st f fs ctl := by
  have extents : u.windowExtent = v.windowExtent := by
    funext p
    simp only [Store.windowExtent, post.get]
  have operands : windowOperand s st = windowOperand t st := by
    funext act op name
    simp only [windowOperand, h.get]
  have changes : windowChange u st = windowChange v st := by
    funext p
    simp only [windowChange, extents]
  cases fs <;> simp only [windowBoundary, windowApplication, operands, changes, h.windowStarter, funext h.windowHolders]

theorem StoreLike.holds (h : StoreLike s t) (p : Place) : s.holds p = t.holds p := by
  simp only [Store.holds, h.get]

theorem StoreLike.rootExists (h : StoreLike s t) (r : Root) : s.rootExists r = t.rootExists r := by
  cases r with
  | binding act _ =>
    rw [Bool.eq_iff_iff]
    simpa [Store.rootExists] using h.acts act
  | _ => rfl

theorem StoreLike.placeExists (h : StoreLike s t) (p : Place) : s.placeExists p = t.placeExists p := by
  simp only [Store.placeExists, h.rootExists, h.holds, h.get]

theorem StoreLike.defined (h : StoreLike s t) (a : Access) (hs : List ObjId) :
    a.defined s hs = a.defined t hs := by
  simp only [Access.defined, h.placeExists, h.holds]

theorem any_of_perm {α : Type} {l l' : List α} (h : l.Perm l') (f : α → Bool) : l.any f = l'.any f := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, p⟩ => ⟨x, h.mem_iff.mp hx, p⟩, fun ⟨x, hx, p⟩ => ⟨x, h.mem_iff.mpr hx, p⟩⟩

theorem StoreLike.held (h : StoreLike s t) (act : ActId) (copies : List Place) (f : Held → Bool) :
    (s.held act copies).any f = (t.held act copies).any f :=
  any_of_perm (h.roots.filterMap _) f

theorem StoreLike.activation (h : StoreLike s t) (act : ActId) (f : Held → Bool) :
    (s.activation act).any f = (t.activation act).any f :=
  any_of_perm (h.roots.filterMap _) f

theorem StoreLike.test (h : StoreLike s t) (hs : List ObjId) (x : Test) (acc : List Access) :
    evalTest hs x s acc = evalTest hs x t acc := by
  induction x generalizing acc with
  | read p k ih =>
    simp only [evalTest, h.defined, h.get]
    split
    · rfl
    · exact ih _ _
    · rfl
  | result => rfl
  | outside => rfl

/-- What a step asks of a relation of stores: it gives the same contents, and
the two operations a step builds every store with keep it. -/
structure StoreCongr (T : Store → Store → Prop) : Prop where
  like : ∀ {s t : Store}, T s t → StoreLike s t
  setRoot : ∀ {s t : Store}, T s t → ∀ (r : Root) (h : Option Held), T (s.setRoot r h) (t.setRoot r h)
  begins : ∀ {s t : Store}, T s t → ∀ act : ActId, T (s.beginActivation act) (t.beginActivation act)

theorem equalStores : StoreCongr (fun s t : Store => s = t) where
  like h := h ▸ ⟨.refl _, fun _ => rfl, fun _ => Iff.rfl⟩
  setRoot h _ _ := h ▸ rfl
  begins h _ := h ▸ rfl

/-- Two results of a write of a store. -/
inductive Puts (T : Store → Store → Prop) : Option Store → Option Store → Prop
  | none : Puts T none none
  | some {s t : Store} (h : T s t) : Puts T (some s) (some t)

theorem Puts.out {x y : Option Store} (p : Puts T x y) :
    (x = .none ∧ y = .none) ∨ ∃ s t, T s t ∧ x = .some s ∧ y = .some t := by
  cases p with
  | none => exact .inl ⟨rfl, rfl⟩
  | some h => exact .inr ⟨_, _, h, rfl, rfl⟩

theorem Puts.map {α : Type} {f g : α → Store} (h : ∀ v, T (f v) (g v)) (x : Option α) :
    Puts T (x.map f) (x.map g) := by
  cases x with
  | none => exact .none
  | some v => exact .some (h v)

theorem StoreCongr.put (c : StoreCongr T) (h : T s t) (p : Place) (w : Option Held) :
    Puts T (s.put p w) (t.put p w) := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil => exact .some (c.setRoot h r w)
  | cons i is =>
    have hr := (c.like h).root? r
    simp only [Store.put, hr]
    split
    · exact .map (fun _ => c.setRoot h _ _) _
    · exact .map (fun _ => c.setRoot h _ _) _
    · exact .none

theorem StoreCongr.bind (c : StoreCongr T) (h : T s t) (act : ActId) (args : List (String × Held)) :
    T (bindArgs s act args) (bindArgs t act args) := by
  have fold : ∀ (l : List (String × Held)) {s t : Store}, T s t →
      T (l.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) s)
        (l.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) t) := by
    intro l
    induction l with
    | nil => intro s t h; exact h
    | cons x xs ih => intro s t h; exact ih (c.setRoot h _ _)
  exact fold args (c.begins h act)

/-- Two results of a row: related stores, with the same record and control. -/
inductive RowLike (T : Store → Store → Prop) : RowResult P → RowResult P → Prop
  | stuck (why : String) : RowLike T (.stuck why) (.stuck why)
  | ok {s t : Store} (h : T s t) (evs : List RowEvent) (ctl : Control P) :
      RowLike T (.ok s evs ctl) (.ok t evs ctl)

theorem RowLike.out {x y : RowResult P} (p : RowLike T x y) :
    (∃ why, x = .stuck why ∧ y = .stuck why) ∨
      ∃ s t evs ctl, T s t ∧ x = .ok s evs ctl ∧ y = .ok t evs ctl := by
  cases p with
  | stuck why => exact .inl ⟨why, rfl, rfl⟩
  | ok h evs ctl => exact .inr ⟨_, _, evs, ctl, h, rfl, rfl⟩

theorem StoreCongr.row (c : StoreCongr T) (h : T s t) (r : StrandReach) (row : Row P)
    (acc : List RowEvent) : RowLike T (execRow r row s acc) (execRow r row t acc) := by
  induction row generalizing s t acc with
  | read p k ih =>
    simp only [execRow, (c.like h).defined, (c.like h).get]
    split
    · exact ih _ h _
    · exact .stuck _
  | consume p k mark ih =>
    simp only [execRow, (c.like h).defined, (c.like h).get]
    rcases (c.put h (p.redirectBy r.redirect) none).out with
      ⟨e, e'⟩ | ⟨_, _, hT, e, e'⟩ <;> simp only [e, e']
    all_goals
      generalize ({ kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark } :
        Access).defined t r.writeHolding = d
      generalize t.get? (p.redirectBy r.redirect) = g
      cases d <;> cases g <;> first | exact .stuck _ | exact ih _ hT _
  | write p v next ih =>
    simp only [execRow, (c.like h).defined]
    rcases (c.put h (p.redirectBy r.redirect) (some v)).out with
      ⟨e, e'⟩ | ⟨_, _, hT, e, e'⟩ <;> simp only [e, e']
    all_goals
      generalize ({ kind := .write, place := p.redirectBy r.redirect } :
        Access).defined t r.writeHolding = d
      cases d <;> first | exact .stuck _ | exact ih hT _
  | claim p update k ih =>
    simp only [execRow, (c.like h).defined, (c.like h).get]
    split
    · split
      · exact ih _ h _
      · rename_i new _
        rcases (c.put h (p.redirectBy r.redirect) (some new)).out with
          ⟨e, e'⟩ | ⟨_, _, hT, e, e'⟩ <;> simp only [e, e']
        · exact .stuck _
        · exact ih _ hT _
    · exact .stuck _
  | outside why => exact .stuck why
  | finish ctl => exact .ok h acc ctl

/-! ## Two records of one strand -/

/-- One record of a strand with two counts of steps that `ok` relates and two
lists of window changes that `wk` does. -/
abbrev Steps (ok : Nat → Nat → Prop) (wk : Carried → Carried → Prop) (x y : Strand P) : Prop :=
  ∃ k ws, x = { y with steps := k, windows := ws } ∧ ok k y.steps ∧ wk ws y.windows

theorem Steps.goto {x y : Strand P} {p : P} (h : Steps ok wk x y) : Steps ok wk (x.goto p) (y.goto p) := by
  obtain ⟨k, ws, rfl, hk, hw⟩ := h
  have kept : (y.goto p).steps = y.steps ∧ (y.goto p).windows = y.windows := by
    unfold Strand.goto
    split <;> exact ⟨rfl, rfl⟩
  refine ⟨k, ws, ?_, by rw [kept.1]; exact hk, by rw [kept.2]; exact hw⟩
  cases hf : y.frames with
  | nil => simp only [Strand.goto, hf]
  | cons f fs => simp only [Strand.goto, hf]

/-- What two machines have for one strand. -/
inductive Lookup (ok : Nat → Nat → Prop) (wk : Carried → Carried → Prop) :
    Option (Strand P) → Option (Strand P) → Prop
  | absent : Lookup ok wk none none
  | found (st : Strand P) (k : Nat) (ws : Carried) (hk : ok k st.steps) (hw : wk ws st.windows) :
      Lookup ok wk (some { st with steps := k, windows := ws }) (some st)

theorem Lookup.out {x y : Option (Strand P)} (p : Lookup ok wk x y) :
    (x = none ∧ y = none) ∨
      ∃ (st : Strand P) (k : Nat) (ws : Carried), (ok k st.steps ∧ wk ws st.windows) ∧
        x = some { st with steps := k, windows := ws } ∧ y = some st := by
  cases p with
  | absent => exact .inl ⟨rfl, rfl⟩
  | found st k ws hk hw => exact .inr ⟨st, k, ws, ⟨hk, hw⟩, rfl, rfl⟩

/-! ## Events that hold no window record -/

/-- None of the kinds holds a window record. -/
def Plain (ks : List EvKind) : Prop := ∀ k ∈ ks, k.plain = true

theorem Plain.nil : Plain [] := fun _ h => by cases h

theorem Plain.cons {k : EvKind} {ks : List EvKind} (h : k.plain = true) (hs : Plain ks) : Plain (k :: ks) :=
  List.forall_mem_cons.mpr ⟨h, hs⟩

theorem Plain.append {ks ks' : List EvKind} (h : Plain ks) (h' : Plain ks') : Plain (ks ++ ks') :=
  fun k mem => (List.mem_append.mp mem).elim (h k) (h' k)

theorem Plain.map {α : Type} {f : α → EvKind} {l : List α} (h : ∀ x, (f x).plain = true) : Plain (l.map f) := by
  intro k mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  exact h x

theorem Plain.flatMap {α : Type} {f : α → List EvKind} {l : List α} (h : ∀ x, Plain (f x)) :
    Plain (l.flatMap f) := by
  intro k mem
  obtain ⟨x, _, mem⟩ := List.mem_flatMap.mp mem
  exact h x k mem

theorem Plain.ofWrite {a : Access} {p : Place} {v : Held} (h : a.deferred = []) : Plain (EvKind.ofWrite a p v) := by
  have own : (EvKind.access a).plain = true := by
    show a.deferred.isEmpty = true
    rw [h]
    rfl
  intro k mem
  obtain ⟨e, here, rfl⟩ := List.mem_map.mp mem
  unfold RowEvent.ofWrite at here
  split at here
  · rcases List.mem_cons.mp here with rfl | here
    · exact own
    · rw [List.mem_singleton.mp here]
      rfl
  · rw [List.mem_singleton.mp here]
    exact own

theorem Plain.binds (act : ActId) (args : List (String × Held)) : Plain (bindEvents act args) := by
  intro k mem
  obtain ⟨⟨n, v⟩, _, eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
  rfl

theorem Plain.family (acts : List ActId) (i : Nat) (cs : List Cell) : Plain (familyReads acts i cs) := by
  intro k mem
  obtain ⟨_, _, _, rfl⟩ := familyReads_mem mem
  rfl

/-- What a guard's test reads defers nothing. -/
theorem evalTest_plain {hs : List ObjId} {x : Test} {s : Store} {acc reads : List Access} {b : Bool}
    (h : evalTest hs x s acc = .ok (b, reads)) (old : ∀ a ∈ acc, a.deferred = []) : ∀ a ∈ reads, a.deferred = [] := by
  induction x generalizing acc with
  | read p k ih =>
    simp only [evalTest] at h
    split at h
    · cases h
    · refine ih _ h fun a mem => ?_
      rcases List.mem_append.mp mem with mem | mem
      · exact old a mem
      · rw [List.mem_singleton.mp mem]
    · cases h
  | result =>
    simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ old
  | outside => simp [evalTest] at h

theorem Plain.point (h : Atomic) (o : ObjId) {reads : List Access} (none_ : ∀ a ∈ reads, a.deferred = []) :
    Plain (h.effects o ++ reads.map EvKind.access) := by
  refine .append (fun k mem => ?_) fun k mem => ?_
  · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of mem
    rfl
  · obtain ⟨a, here, rfl⟩ := List.mem_map.mp mem
    show a.deferred.isEmpty = true
    rw [none_ a here]
    rfl

/-! ## Two machines -/

/-- What a step of strand `s` asks of a relation `R` of machines: that each
thing the step reads agree, and that each operation the step is made of keep
`R`: it appends events of `s` alone, sets the record of `s` alone, and
replaces an object by one of whose handles no fewer have ended. The events a
step appends but at its row hold no window record, and neither does the record
of a strand it starts; `Rows` says what a row's step asks. Whether the
execution has met exhaustion is no part of it: that test reads the counts of
steps, and a use says that it agrees. -/
structure Congr (s : StrandId) (R : Machine P → Machine P → Prop) (T : Store → Store → Prop)
    (ok : Nat → Nat → Prop) (wk : Carried → Carried → Prop) : Prop where
  stores : StoreCongr T
  next : ∀ {j k : Nat}, ok j k → ok (j + 1) (k + 1)
  store : ∀ {a b : Machine P}, R a b → T a.store b.store
  obj : ∀ {a b : Machine P}, R a b → ∀ o, a.obj? o = b.obj? o
  walk : ∀ {a b : Machine P}, R a b → ∀ o, a.walk? o = b.walk? o
  counts : ∀ {a b : Machine P}, R a b → ∀ x, a.counts x = b.counts x
  lookup : ∀ {a b : Machine P}, R a b → ∀ x, Lookup ok wk (a.strand? x) (b.strand? x)
  privateUses : ∀ {a b : Machine P}, R a b → ∀ g : GuardAttempt P,
    a.strands.any g.usesPrivate = b.strands.any g.usesPrivate
  busy : ∀ {a b : Machine P}, R a b → ∀ (x : StrandId) (o : ObjId),
    (a.strands.any fun y => y.id != x && y.holding.contains o) =
      (b.strands.any fun y => y.id != x && y.holding.contains o)
  ended : ∀ {a b : Machine P}, R a b → a.ended = b.ended
  shared : ∀ {a b : Machine P}, R a b → a.shared = b.shared
  hostDone : ∀ {a b : Machine P}, R a b → a.hostDone = b.hostDone
  ends : ∀ {a b : Machine P}, R a b → a.ends = b.ends
  withStore : ∀ {a b : Machine P} {t u : Store}, R a b → T t u →
    R { a with store := t } { b with store := u }
  finish : ∀ {a b : Machine P}, R a b → ∀ v : List Held, R { a with ended := some v } { b with ended := some v }
  setObj : ∀ {a b : Machine P}, R a b → ∀ {o : ObjId} {old : Obj}, b.obj? o = some old → ∀ v : Obj,
    old.ended ≤ v.ended → R (a.setObj o v) (b.setObj o v)
  newObj : ∀ {a b : Machine P}, R a b → ∀ (o : ObjId) (v : Obj) (w : Owned → List ObjId),
    R { a with objects := a.objects ++ [(o, v)], walks := a.walks ++ [(o, w)] }
      { b with objects := b.objects ++ [(o, v)], walks := b.walks ++ [(o, w)] }
  setCounts : ∀ {a b : Machine P}, R a b → ∀ (x : StrandId) (c : Counts), R (a.setCounts x c) (b.setCounts x c)
  note : ∀ {a b : Machine P}, R a b → ∀ (o : StrandId) (site : Nat) (pt : P),
    R (a.noteLaunch o site pt) (b.noteLaunch o site pt)
  push : ∀ {a b : Machine P}, R a b → ∀ st : Strand P, st.windows = [] →
    R { a with strands := a.strands ++ [st] } { b with strands := b.strands ++ [st] }
  key : ∀ {a b : Machine P}, R a b → ∀ x : StrandId × MemberKey,
    R { a with members := a.members ++ [x] } { b with members := b.members ++ [x] }
  set : ∀ {a b : Machine P}, R a b → ∀ {x y : Strand P}, Steps ok wk x y → y.id = s →
    R (a.setStrand x) (b.setStrand y)
  emit : ∀ {a b : Machine P}, R a b → ∀ ks : List EvKind, Plain ks → R (a.emit s ks) (b.emit s ks)
  emitEnds : ∀ {a b : Machine P}, R a b → ∀ acts : List ActId,
    R (a.emit s (acts.flatMap (activationEnd a))) (b.emit s (acts.flatMap (activationEnd b)))
  drops : ∀ {a b : Machine P}, R a b → ∀ acts : List ActId, R (a.dropActivations acts) (b.dropActivations acts)
  retryWindows : ∀ (g : GuardAttempt P) {ws vs}, wk ws vs →
    wk (g.survivingWindows ws) (g.survivingWindows vs)
  retire : ∀ {a b : Machine P}, R a b → ∀ g : GuardAttempt P, R (g.retire a) (g.retire b)
  commits : ∀ {a b : Machine P}, R a b → ∀ es : List Effect, R (commit a es) (commit b es)

variable {R : Machine P → Machine P → Prop} {a b : Machine P} {s : StrandId} (c : Congr s R T ok wk)
include c

theorem Congr.like (h : R a b) : StoreLike a.store b.store := c.stores.like (c.store h)

theorem Congr.origin (h : R a b) (x : StrandId) : a.originOf x = b.originOf x := by
  unfold Machine.originOf
  rcases (c.lookup h x).out with ⟨ha, hb⟩ | ⟨_, _, _, _, ha, hb⟩ <;> rw [ha, hb] <;> rfl

theorem Congr.liveWindows (h : R a b) (y : StrandId) : a.liveWindows y = b.liveWindows y := by
  have stacks : a.windowStack y = b.windowStack y := by
    funext t
    unfold Machine.windowStack
    rcases (c.lookup h t).out with ⟨ha, hb⟩ | ⟨_, _, _, _, ha, hb⟩ <;> rw [ha, hb] <;> rfl
  funext o
  simp only [Machine.liveWindows, stacks]

theorem Congr.emitEnd (h : R a b) (act : ActId) :
    R (a.emit s (activationEnd a act)) (b.emit s (activationEnd b act)) := by
  simpa using c.emitEnds h [act]

theorem Congr.lastReturn (h : R a b) (act : ActId) :
    R (a.lastReturn s act) (b.lastReturn s act) := by
  by_cases hc : act = (s, 0)
  · rw [Machine.lastReturn_first hc, Machine.lastReturn_first hc]
    exact h
  · rw [Machine.lastReturn_replaced hc, Machine.lastReturn_replaced hc]
    exact c.drops (c.emitEnd h act) [act]

theorem Congr.claims (h : R a b) (xs : List Access) : R (a.noteClaims xs) (b.noteClaims xs) := by
  unfold Machine.noteClaims
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [c.obj h]
    split
    · split
      · rename_i found
        exact c.setObj h found _ (Nat.le_refl _)
      · exact h
    · exact h

/-! ## Lifecycle operations -/

omit c in
/-- Two results of an operation that gives a machine. -/
inductive Write (R : Machine P → Machine P → Prop) :
    Except String (Machine P) → Except String (Machine P) → Prop
  | error (e : String) : Write R (.error e) (.error e)
  | ok {m n : Machine P} (h : R m n) : Write R (.ok m) (.ok n)

omit c in
/-- Two results of an operation that gives a machine and the steps owed. -/
inductive Work (R : Machine P → Machine P → Prop) : Except String (Machine P × List Pending) →
    Except String (Machine P × List Pending) → Prop
  | error (e : String) : Work R (.error e) (.error e)
  | ok {m n : Machine P} (h : R m n) (ps : List Pending) : Work R (.ok (m, ps)) (.ok (n, ps))

-- The operands at a use are expressions, such as the two calls of
-- endHandle. Give equations that rewrite both matches in their callers.
omit c in
theorem Write.out {x y : Except String (Machine P)} (p : Write R x y) :
    (∃ e, x = .error e ∧ y = .error e) ∨
    ∃ m n, R m n ∧ x = .ok m ∧ y = .ok n := by
  cases p with
  | error e => exact .inl ⟨e, rfl, rfl⟩
  | ok h => exact .inr ⟨_, _, h, rfl, rfl⟩

omit c in
theorem Work.out {x y : Except String (Machine P × List Pending)} (p : Work R x y) :
    (∃ e, x = .error e ∧ y = .error e) ∨
    ∃ m n ps, R m n ∧ x = .ok (m, ps) ∧ y = .ok (n, ps) := by
  cases p with
  | error e => exact .inl ⟨e, rfl, rfl⟩
  | ok h ps => exact .inr ⟨_, _, ps, h, rfl, rfl⟩

-- Where a step goes on from a write's result, the two results are split
-- one after the other. These close each of the four pairs.
omit c in
theorem Write.ok_ok {x y : Except String (Machine P)} (p : Write R x y) {m n : Machine P}
    (hx : x = .ok m) (hy : y = .ok n) : R m n := by
  subst hx hy
  cases p with
  | ok h => exact h

omit c in
theorem Write.ok_error {x y : Except String (Machine P)} (p : Write R x y) {m : Machine P}
    {e : String} (hx : x = .ok m) (hy : y = .error e) : False := by
  subst hx hy
  cases p

omit c in
theorem Write.error_ok {x y : Except String (Machine P)} (p : Write R x y) {n : Machine P}
    {e : String} (hx : x = .error e) (hy : y = .ok n) : False := by
  subst hx hy
  cases p

omit c in
theorem Write.error_error {x y : Except String (Machine P)} (p : Write R x y) {e e' : String}
    (hx : x = .error e) (hy : y = .error e') : e = e' := by
  subst hx hy
  cases p
  rfl

theorem Congr.write (h : R a b) (hs : List ObjId) (d : Place) (v : Held) :
    Write R (lifecycleWrite a s hs d v) (lifecycleWrite b s hs d v) := by
  simp only [lifecycleWrite, (c.like h).defined]
  rcases (c.stores.put (c.store h) d (some v)).out with
    ⟨e, e'⟩ | ⟨_, _, hT, e, e'⟩ <;> simp only [e, e']
  all_goals
    generalize ({ kind := .write, place := d } : Access).defined b.store hs = q
    cases q <;> first | exact .error _ | exact .ok (c.emit (c.withStore h hT) _ (by exact .ofWrite rfl))

theorem Congr.writePairs (h : R a b) (hs : List ObjId)
    (ps : List (Place × Held)) : Write R (writePairs a s hs ps) (writePairs b s hs ps) := by
  induction ps generalizing a b with
  | nil => exact .ok h
  | cons p ps ih =>
    obtain ⟨q, v⟩ := p
    simp only [Kernel.writePairs]
    rcases (c.write h hs q v).out with ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .error _
    · exact ih he

theorem Congr.create (h : R a b) (hs : List ObjId) (o : ObjId)
    (kind : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) :
    Write R (Kernel.create a s hs o kind w v d) (Kernel.create b s hs o kind w v d) := by
  have ha := c.withStore (c.newObj h o { kind, handles := 1 } w)
    (c.stores.setRoot (c.store h) (kind.root o) (some (.owned v)))
  exact c.write (c.emit ha [.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }]
      (by exact .cons rfl (.cons rfl .nil)))
    hs d (.owned (.handle o))

theorem Congr.share (h : R a b) (hs : List ObjId) (o : ObjId) (d : Place) :
    Write R (Kernel.share a s hs o d) (Kernel.share b s hs o d) := by
  simp only [Kernel.share, c.obj h]
  split
  · rename_i ob found
    split
    · exact c.write (c.emit (c.setObj h found { ob with handles := ob.handles + 1 } (Nat.le_refl _)) _ (by exact .cons rfl .nil)) _ _ _
    · exact .error _
  · exact .error _

theorem Congr.beginAtomic (h : R a b) (o : ObjId) :
    Write R (beginStatement a s o) (beginStatement b s o) := by
  simp only [beginStatement, c.obj h]
  split
  · rename_i ob found
    split
    · exact .ok (c.emit (c.setObj h found { ob with handles := ob.handles + 1 } (Nat.le_refl _)) _ (by exact .cons rfl .nil))
    · exact .error _
  · exact .error _

theorem Congr.beginAll (h : R a b) (os : List ObjId) :
    Write R (beginStatements a s os) (beginStatements b s os) := by
  induction os generalizing a b with
  | nil => exact .ok h
  | cons o os ih =>
    simp only [beginStatements]
    rcases (c.beginAtomic h o).out with
      ⟨_, ha, hb⟩ | ⟨_, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _
    · exact ih he

theorem Congr.endOne (h : R a b) (o : ObjId) (r : Option Place) :
    Work R (endHandle a s o r) (endHandle b s o r) := by
  simp only [endHandle, c.obj h]
  split
  · exact .error _
  · rename_i found
    split
    · exact .error _
    · split <;> exact .ok (c.emit (c.setObj h found _ (Nat.le_succ _)) _ (by exact .cons rfl .nil)) _

theorem Congr.endMany (h : R a b) (os : List ObjId) :
    Work R (endHandles a s os) (endHandles b s os) := by
  induction os generalizing a b with
  | nil => exact .ok h []
  | cons o os ih =>
    simp only [endHandles]
    rcases (c.endOne h o none).out with
      ⟨_, ha, hb⟩ | ⟨_, _, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _
    · rcases (ih he).out with
        ⟨_, hm, hn⟩ | ⟨_, _, _, hg, hm, hn⟩ <;> simp only [hm, hn]
      · exact .error _
      · exact .ok hg _

theorem Congr.complete (h : R a b) (os : List ObjId) :
    Work R (completeStatement a s os) (completeStatement b s os) := by
  induction os generalizing a b with
  | nil => exact .ok h []
  | cons o os ih =>
    simp only [completeStatement]
    rcases (c.endOne (c.emit h [.atomicEnd o] (by exact .cons rfl .nil)) o none).out with
      ⟨_, ha, hb⟩ | ⟨_, _, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _
    · rcases (ih he).out with
        ⟨_, hm, hn⟩ | ⟨_, _, _, hg, hm, hn⟩ <;> simp only [hm, hn]
      · exact .error _
      · exact .ok hg _

theorem Congr.life (h : R a b) (o : ObjId) (r : Option Place) :
    Work R (endOfLife a s o r) (endOfLife b s o r) := by
  cases ho : b.obj? o with
  | none => simp only [endOfLife, c.obj h, ho]; exact .error _
  | some ob =>
    have he := c.emit (c.setObj h ho { ob with live := false } (Nat.le_refl _)) [.endOfLife o r.isSome] (by exact .cons rfl .nil)
    simp only [endOfLife, c.obj h, ho, (c.like he).placeExists, (c.like he).get, c.walk he]
    split
    · exact .error _
    · split
      · split
        · exact .ok he _
        · exact .error _
      · rename_i d
        split
        · exact .error _
        · split
          · exact .error _
          · rename_i state _
            rcases (c.stores.put (c.stores.setRoot (c.store he) (ob.kind.root o) none) d
              (some state.received)).out with ⟨e, e'⟩ | ⟨_, _, hT, e, e'⟩ <;> simp only [e, e']
            · exact .error _
            · exact .ok (c.emit (c.withStore he hT) _ (by exact .cons rfl (.cons rfl .nil))) _

theorem Congr.release (h : R a b) (w : Owned → List ObjId) (p : Place) :
    Work R (Kernel.release w a s p) (Kernel.release w b s p) := by
  simp only [Kernel.release, (c.like h).get]
  rcases (c.stores.put (c.store h) p none).out with
    ⟨e, e'⟩ | ⟨_, _, hT, e, e'⟩ <;> simp only [e, e']
  · cases b.store.get? p <;> exact .error _
  · have hs := c.emit (c.withStore h hT) [.access { kind := .consume, place := p }] (by exact .cons rfl .nil)
    cases b.store.get? p with
    | none => exact .error _
    | some v =>
      cases v with
      | ref => exact .ok hs []
      | range => exact .ok hs []
      | owned v =>
        apply c.endMany
        split
        · exact hs
        · exact c.emit hs _ (by exact .cons rfl .nil)

theorem Congr.close (h : R a b) (hs : List ObjId) (p d : Place) :
    Work R (Kernel.close a s hs p d) (Kernel.close b s hs p d) := by
  simp only [Kernel.close, (c.like h).defined, (c.like h).get]
  rcases (c.stores.put (c.store h) p none).out with
    ⟨e, e'⟩ | ⟨_, _, hT, e, e'⟩ <;> simp only [e, e']
  all_goals
    generalize ({ kind := .consume, place := p } : Access).defined b.store hs = q
    generalize ({ kind := .write, place := d } : Access).admitted hs = u
    generalize b.store.get? p = g
    rcases g with _ | (v | _ | _)
    case some.owned =>
      cases q <;> cases u <;> cases v <;>
        first | exact .error _ | exact c.endOne (c.emit (c.withStore h hT) _ (by exact .cons rfl (.cons rfl .nil))) _ _
    all_goals cases q <;> cases u <;> exact .error _

/-! ## Starting and joining members -/

omit c in
/-- Two results of starting members: related machines and the same list. -/
def Together (R : Machine P → Machine P → Prop) {α : Type} (x y : Machine P × List α) : Prop :=
  R x.1 y.1 ∧ x.2 = y.2

omit c in
theorem Together.cons {α : Type} {x y : Machine P × List α} {v : α} (h : Together R x y) :
    Together R (x.1, v :: x.2) (y.1, v :: y.2) :=
  ⟨h.1, congrArg (List.cons v) h.2⟩

theorem Congr.start (h : R a b) (o : StrandId) (site : Nat) (cs : List Cell)
    (r : StrandReach) (i : Nat) (ms : List (P × List (String × Held))) :
    Together R (startMembers a s o site cs r i ms) (startMembers b s o site cs r i ms) := by
  induction ms generalizing a b i with
  | nil => exact ⟨h, rfl⟩
  | cons m ms ih =>
    obtain ⟨entry, args⟩ := m
    simp only [startMembers, c.counts h]
    apply Together.cons
    apply ih
    exact c.emit (c.setCounts (c.key (c.push (c.withStore h (c.stores.bind (c.store h) _ _)) _ (by rfl)) _) _ _) _
      (by exact .cons rfl (.binds _ _))

theorem Congr.inOrder (h : R a b) (o : StrandId) (site i : Nat)
    (ms : List (P × List (String × Held))) :
    Together R (inOrderMembers a o site i ms) (inOrderMembers b o site i ms) := by
  induction ms generalizing a b i with
  | nil => exact ⟨h, rfl⟩
  | cons m ms ih =>
    obtain ⟨entry, args⟩ := m
    simp only [inOrderMembers, c.counts h]
    apply Together.cons
    apply ih
    exact c.setCounts (c.key (c.withStore h (c.stores.bind (c.store h) _ _)) _) _ _

theorem Congr.reduce (h : R a b) (r : StrandReach)
    (acts : List ActId) (cl : CellPart) :
    Write R (reduceCell a s r acts cl) (reduceCell b s r acts cl) := by
  simp only [reduceCell, (c.like h).get]
  split
  · split
    · split
      · exact .error _
      · exact c.write (c.emit h _ (by exact .cons rfl (.map fun _ => rfl))) _ _ _
    · exact .error _
  · split
    · exact c.write (c.emit h _ (by exact .map fun _ => rfl)) _ _ _
    · exact .ok (c.emit h _ (by exact .map fun _ => rfl))

theorem Congr.reduceParts (h : R a b) (r : StrandReach) (acts : List ActId) (cs : List CellPart) :
    Write R (reduceParts a s r acts cs) (reduceParts b s r acts cs) := by
  induction cs generalizing a b with
  | nil => exact .ok h
  | cons cl cs ih =>
    simp only [Kernel.reduceParts]
    rcases (c.reduce h r acts cl).out with
      ⟨_, ha, hb⟩ | ⟨_, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _
    · apply ih; exact he

theorem Congr.reduceAll (h : R a b) (r : StrandReach)
    (acts : List ActId) (i : Nat) (cs : List Cell) :
    Write R (reduceCells a s r acts i cs) (reduceCells b s r acts i cs) := by
  unfold reduceCells
  rw [joinedParts_congr (fun act _ j => (c.like h).get (copyPlace act j)) cs i]
  exact c.reduceParts (c.emit h _ (by exact .family _ _ _)) r acts _

theorem Congr.results (h : R a b) (r : StrandReach) (ids : List StrandId) :
    Write R (joinResults a s r ids) (joinResults b s r ids) := by
  induction ids generalizing a b with
  | nil => exact .ok h
  | cons i ids ih =>
    simp only [joinResults]
    rcases (c.lookup h i).out with ⟨ha, hb⟩ | ⟨y, k, ws, _, ha, hb⟩ <;> simp only [ha, hb]
    · exact ih h
    · cases y.resultTo with
      | none => exact ih h
      | some d =>
        cases y.result with
        | none => exact .error _
        | some v =>
          rcases (c.write h r.writeHolding (d.redirectBy r.redirect) v).out with
            ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
          · exact .error _
          · exact ih he

theorem Congr.waiting (h : R a b) (ids : List StrandId) :
    waitingAtJoin a ids = waitingAtJoin b ids := by
  unfold waitingAtJoin
  congr 1
  funext i
  rcases (c.lookup h i).out with ⟨ha, hb⟩ | ⟨_, _, _, _, ha, hb⟩ <;> rw [ha, hb] <;> rfl

theorem Congr.child (h : R a b) (ids : List StrandId) (d : Place) :
    (ids.find? fun i => match a.strand? i with
      | some x => x.resultTo == some d
      | none => false) =
    (ids.find? fun i => match b.strand? i with
      | some x => x.resultTo == some d
      | none => false) := by
  congr 1
  funext i
  rcases (c.lookup h i).out with ⟨ha, hb⟩ | ⟨_, _, _, _, ha, hb⟩ <;> rw [ha, hb] <;> rfl

/-! ## The control of a row

The stepping strand may have any count on the left that `ok` relates to the
one on the right, and any changes carried that `wk` does. -/

omit c in
/-- Two results of a strand's step: related machines with the same effects,
or the same stop. -/
inductive StepLike (R : Machine P → Machine P → Prop) : StrandStep P → StrandStep P → Prop
  | next {m n : Machine P} (h : R m n) (es : List Effect) : StepLike R (.next m es) (.next n es)
  | stop (x : Stop) : StepLike R (.stop x) (.stop x)
  | completed : StepLike R .completed .completed
  | absent : StepLike R .absent .absent

theorem Congr.install (h : R a b) {x y : Strand P} {es : List Effect} (hs : Steps ok wk x y)
    (hid : y.id = s) : StepLike R (.next (a.setStrand x) es) (.next (b.setStrand y) es) :=
  .next (c.set h hs hid) es

omit c in
theorem goto_id (st : Strand P) (p : P) : (st.goto p).id = st.id := by
  unfold Strand.goto
  split <;> rfl

omit c in
theorem found_id {m : Machine P} {x : StrandId} {st : Strand P} (h : m.strand? x = some st) : st.id = x := by
  simpa using List.find?_some h

omit c in
theorem changeSteps_reach (st : Strand P) (k : Nat) (ws : Carried) :
    ({ st with steps := k, windows := ws } : Strand P).reach = st.reach := rfl

omit c in
theorem changeSteps_writes (st : Strand P) (k : Nat) (ws : Carried) :
    ({ st with steps := k, windows := ws } : Strand P).writes = st.writes := rfl

omit c in
theorem changeSteps_reached (st : Strand P) (k : Nat) (ws : Carried) :
    ({ st with steps := k, windows := ws } : Strand P).reached = st.reached := rfl

theorem Congr.states (h : R a b) (os : List ObjId) : guardStates a os = guardStates b os := by
  simp only [guardStates, (c.like h).root?]

omit c in
private theorem privateObject_iff (m : Machine P) (g : GuardAttempt P) :
    m.objects.any (fun e => g.privateObject e.1) = true ↔
      ∃ i, m.obj? i ≠ none ∧ g.privateObject i = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨i, v⟩, mem, hit⟩
    refine ⟨i, ?_, hit⟩
    unfold Machine.obj?
    cases hf : m.objects.find? (·.1 == i) with
    | none => exact absurd (by simp : (i == i) = true) (List.find?_eq_none.mp hf _ mem)
    | some => simp
  · rintro ⟨i, present, hit⟩
    unfold Machine.obj? at present
    cases hf : m.objects.find? (·.1 == i) with
    | none => simp [hf] at present
    | some pair =>
      have eq : pair.1 = i := by simpa using List.find?_some hf
      exact ⟨pair, List.mem_of_find?_eq_some hf, by rw [eq]; exact hit⟩

theorem Congr.settle (h : R a b) (order : List StrandId) (es : List Effect)
    (st : Strand P) (hid : st.id = s) (k : Nat) (ws : Carried)
    (hk : ok k st.steps) (hw : wk ws st.windows) (g : GuardAttempt P) (answer : Bool) :
    StepLike R (settleGuard order es a { st with steps := k, windows := ws } g answer)
      (settleGuard order es b st g answer) := by
  subst hid
  have acts : a.store.acts.any g.localAct = b.store.acts.any g.localAct := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, (c.like h).acts]
  have objects : a.objects.any (fun e => g.privateObject e.1) =
      b.objects.any (fun e => g.privateObject e.1) := by
    rw [Bool.eq_iff_iff, privateObject_iff, privateObject_iff]
    simp only [c.obj h]
  simp only [settleGuard, GuardAttempt.canRetire, c.states h, c.shared h, acts, objects, c.privateUses h]
  split
  · have point : Plain (g.header.effects g.target) := by
      intro e mem
      obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of mem
      rfl
    refine c.install (c.emit h _ point) ?_ ?_
    · exact ⟨k, ws, rfl, hk, hw⟩
    · rfl
  · split
    · refine c.install (c.retire h g) ?_ ?_
      · exact ⟨k, g.survivingWindows ws, rfl, hk, c.retryWindows g hw⟩
      · rfl
    · exact .stop _

theorem Congr.finishTest (h : R a b) (order : List StrandId) (es : List Effect)
    (st : Strand P) (hid : st.id = s) (k : Nat) (ws : Carried)
    (hk : ok k st.steps) (hw : wk ws st.windows) (g : GuardAttempt P) :
    StepLike R (finishGuard order es a { st with steps := k, windows := ws } g)
      (finishGuard order es b st g) := by
  subst hid
  simp only [finishGuard, (c.like h).test]
  split
  · exact .stop _
  · rename_i answer reads eq
    have plain : Plain (g.resultEvents reads) := by
      unfold GuardAttempt.resultEvents
      refine .append ?_ (.cons rfl (.cons rfl .nil))
      intro e mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      show x.deferred.isEmpty = true
      rw [evalTest_plain eq (fun _ hm => by cases hm) x hx]
      rfl
    have cleared := c.withStore h (c.stores.setRoot (c.store h) g.result none)
    exact c.settle (c.emit cleared _ plain) order es st rfl k ws hk hw g answer

theorem Congr.resume (h : R a b) (order : List StrandId) (es : List Effect)
    {x y : Strand P} (hs : Steps ok wk x y) (hid : y.id = s) (dests : List Place) :
    StepLike R (resumeCaller order es a x dests) (resumeCaller order es b y dests) := by
  obtain ⟨k, ws, rfl, hk, hw⟩ := hs
  simp only [resumeCaller]
  split
  · split
    · split
      · exact c.finishTest h _ _ _ hid _ _ hk hw _
      · exact .stop _
    · exact c.install h ⟨_, _, rfl, hk, hw⟩ hid
  · exact c.install h ⟨_, _, rfl, hk, hw⟩ hid

set_option maxHeartbeats 2000000 in
theorem Congr.control (h : R a b) (env : Env) (st : Strand P) (hid : st.id = s) (k : Nat) (ws : Carried)
    (hk : ok k st.steps) (hw : wk ws st.windows) (f : Frame P) (fs : List (Frame P)) (ctl : Control P) (xs : List Access)
    (es : List Effect) :
    StepLike R (applyControl env a { st with steps := k, windows := ws } f fs ctl xs es)
      (applyControl env b st f fs ctl xs es) := by
  subst hid
  have L := c.like h
  cases ctl with
  | goto => exact c.install h ⟨_, _, rfl, hk, hw⟩ rfl
  | call =>
    simp only [applyControl, c.counts h]
    exact c.install (c.setCounts (c.emit (c.withStore h (c.stores.bind (c.store h) _ _)) _ (by exact .binds _ _)) _ _)
      ⟨_, _, rfl, hk, hw⟩ rfl
  | ret results =>
    cases fs with
    | nil =>
      simp only [applyControl, L.held, List.isEmpty_nil, Bool.and_true, ↓reduceIte, changeSteps_writes]
      repeat' split
      all_goals first
        | exact .next (c.emit (c.finish h _) _ (by exact .cons rfl .nil)) _
        | exact c.install (c.lastReturn h _) ⟨_, _, rfl, hk, hw⟩ rfl
        | exact c.install h ⟨_, _, rfl, hk, hw⟩ rfl
        | (rename_i hx _ _ hy; exact c.install ((c.write h _ _ _).ok_ok hx hy) ⟨_, _, rfl, hk, hw⟩ rfl)
        | (rename_i hx _ _ hy; exact ((c.write h _ _ _).ok_error hx hy).elim)
        | (rename_i hx _ _ hy; exact ((c.write h _ _ _).error_ok hx hy).elim)
        | (rename_i hx _ _ hy; obtain rfl := (c.write h _ _ _).error_error hx hy; exact .stop _)
        | exact .stop _
    | cons g rest =>
      have hd := c.drops (c.emitEnd h f.act) [f.act]
      simp only [applyControl, L.held, List.isEmpty_cons, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals first
        | (rename_i hx _ _ hy
           refine c.resume (y := { st with frames := g :: rest })
            ((c.writePairs hd _ _).ok_ok hx hy) _ _ ?_ rfl _
           exact ⟨_, _, rfl, hk, hw⟩)
        | (rename_i hx _ _ hy; exact ((c.writePairs hd _ _).ok_error hx hy).elim)
        | (rename_i hx _ _ hy; exact ((c.writePairs hd _ _).error_ok hx hy).elim)
        | (rename_i hx _ _ hy; obtain rfl := (c.writePairs hd _ _).error_error hx hy; exact .stop _)
        | exact .stop _
  | tail entry args rel =>
    simp only [applyControl, c.counts h, changeSteps_writes, changeSteps_reached]
    repeat' split
    all_goals first
      | exact c.install (c.setCounts (c.emit (c.withStore h (c.stores.bind (c.store h) _ _)) _ (by exact .binds _ _)) _ _)
          ⟨_, _, rfl, hk, hw⟩ rfl
      | exact .stop _
  | start =>
    simp only [applyControl, c.counts h]
    exact c.install (c.emit (c.setCounts
      (c.push (c.withStore h (c.stores.bind (c.store h) _ _)) _ (by rfl)) _ _) _ (by exact .cons rfl (.binds _ _))) ⟨_, _, rfl, hk, hw⟩ rfl
  | join => exact c.install h ⟨_, _, rfl, hk, hw⟩ rfl
  | joinOne d =>
    simp only [applyControl]
    erw [c.child h f.children d]
    split
    · rename_i heq
      erw [heq]
      exact c.install h ⟨_, _, rfl, hk, hw⟩ rfl
    · rename_i heq
      erw [heq]
      exact .stop _
  | overlap ms cs =>
    let q := b.counts f.origin
    have hc := c.setCounts h f.origin { q with sites := q.sites + 1 }
    simp only [applyControl, c.counts h, changeSteps_reach]
    split
    · obtain ⟨hp, hi⟩ := c.start hc f.origin q.sites cs st.reach 0 ms
      refine c.install (c.note hp _ _ _) ?_ rfl
      rw [hi]
      exact ⟨_, _, rfl, hk, hw⟩
    · obtain ⟨hp, hi⟩ := c.inOrder hc f.origin q.sites 0 ms
      rw [hi]
      exact c.install (c.note (c.emit hp _ (by exact .flatMap fun ⟨_, _, _⟩ => .binds _ _)) _ _ _) ⟨_, _, rfl, hk, hw⟩ rfl
  | create kind w v d =>
    simp only [applyControl, c.counts h, changeSteps_writes, changeSteps_reached]
    rcases (c.create h st.writes (f.origin, (b.counts f.origin).creations) kind w v (st.reached d)).out with
      ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install (c.setCounts he _ _) ⟨_, _, rfl, hk, hw⟩ rfl
  | share o d =>
    simp only [applyControl, changeSteps_writes, changeSteps_reached]
    rcases (c.share h st.writes o (st.reached d)).out with
      ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install he ⟨_, _, rfl, hk, hw⟩ rfl
  | close p d =>
    simp only [applyControl, L.get, changeSteps_writes, changeSteps_reached]
    rcases (c.close h st.writes (st.reached p) (st.reached d)).out with
      ⟨_, hl, hr⟩ | ⟨_, _, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install he ⟨_, _, rfl, hk, hw⟩ rfl
  | scopeExit =>
    simp only [applyControl, changeSteps_writes, changeSteps_reached]
    split
    · split
      · exact c.install h ⟨_, _, rfl, hk, hw⟩ rfl
      · exact c.install (c.emit h _ (by exact .cons rfl .nil)) ⟨_, _, rfl, hk, hw⟩ rfl
    · exact .stop _
  | atomicBegin o hd =>
    simp only [applyControl, changeSteps_reach]
    by_cases ht : (!st.reach.holding.isEmpty) = true
    · erw [ite_eq_left ht, ite_eq_left ht]
      exact .stop _
    · erw [ite_eq_right ht, ite_eq_right ht]
      rcases (c.beginAll h (hd.held o)).out with
        ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
      · exact .stop _
      · exact c.install he ⟨_, _, rfl, hk, hw⟩ rfl
  | atomicEnd =>
    simp only [applyControl]
    rcases (c.complete h st.holding).out with
      ⟨_, hl, hr⟩ | ⟨_, _, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install he ⟨_, _, rfl, hk, hw⟩ rfl
  | host fn args waits d ws next =>
    -- The left result is split before the right one, each write before
    -- what follows it, so the names of the four results are in that order;
    -- each split names the result, what it holds and the equation.
    have hc := c.setCounts h f.origin
      { b.counts f.origin with hostCalls := (b.counts f.origin).hostCalls + 1 }
    simp only [applyControl, c.counts h, changeSteps_writes, changeSteps_reached]
    repeat' split
    all_goals first
      | exact c.install (c.emit hc _ (by exact .cons rfl .nil)) ⟨_, _, rfl, hk, hw⟩ rfl
      | (rename_i wx _ _ wy
         obtain rfl := (c.writePairs (c.emit hc _ (by exact .cons rfl .nil)) _ _).error_error wx wy
         exact .stop _)
      | (rename_i wx _ _ wy _ _ _
         exact ((c.writePairs (c.emit hc _ (by exact .cons rfl .nil)) _ _).error_ok wx wy).elim)
      | (rename_i wx _ _ _ _ _ wy
         exact ((c.writePairs (c.emit hc _ (by exact .cons rfl .nil)) _ _).ok_error wx wy).elim)
      | (rename_i wx _ _ lx _ _ wy _ _ ly
         have put := c.write ((c.writePairs (c.emit hc _ (by exact .cons rfl .nil)) _ _).ok_ok wx wy) st.writes (st.reached d)
           (env.inputs.hostOutcome f.origin (b.counts f.origin).hostCalls)
         first
           | exact c.install (put.ok_ok lx ly) ⟨_, _, rfl, hk, hw⟩ rfl
           | exact (put.ok_error lx ly).elim
           | exact (put.error_ok lx ly).elim
           | (obtain rfl := put.error_error lx ly; exact .stop _))
      | exact .stop _
  | input d =>
    simp only [applyControl, c.counts h, changeSteps_writes, changeSteps_reached]
    rcases (c.write h st.writes (st.reached d) (env.inputs.inputValue f.origin (b.counts f.origin).inputs)).out with
      ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install (c.setCounts he _ _) ⟨_, _, rfl, hk, hw⟩ rfl
  | endExecution fn args status _ =>
    simp only [applyControl, c.counts h]
    split
    · exact .stop _
    · exact .next (c.setCounts (c.emit (c.finish h _) _ (by exact .cons rfl (.cons rfl .nil))) _ _) _

omit c in
/-- What a step's row asks of a relation, of two codes with the same rows: the
events of the row with the window records each code gives them, and what each
leaves the strand to carry, keep the relation. -/
structure Rows (s : StrandId) (R : Machine P → Machine P → Prop) (T : Store → Store → Prop)
    (ok : Nat → Nat → Prop) (wk : Carried → Carried → Prop) [Code C P] [Code D P] (code : C) (code' : D) :
    Prop where
  rowAt : Code.rowAt (P := P) code = Code.rowAt code'
  records : ∀ {a b : Machine P} {t u : Store}, R a b → T t u → ∀ (st : Strand P), st.id = s →
    ∀ (k : Nat) (ws : Carried), ok k st.steps → wk ws st.windows →
    ∀ (f : Frame P) (callers : List (Frame P)) (ctl : Control P) (evs : List RowEvent),
      execRow st.reach (Code.rowAt code' f.point f.act) b.store [] = .ok u evs ctl →
      R (({ a with store := t } : Machine P).emit s
          ((rowStamp code a t { st with steps := k, windows := ws } f callers ctl).kinds evs))
        (({ b with store := u } : Machine P).emit s ((rowStamp code' b u st f callers ctl).kinds evs)) ∧
      wk (windowStrand { st with steps := k, windows := ws } callers ctl
          (windowBoundary code a.store t { st with steps := k, windows := ws } f callers ctl)).windows
        (windowStrand st callers ctl (windowBoundary code' b.store u st f callers ctl)).windows

omit c in
/-- Machines that hold the same window records make the same record at a
row. -/
theorem exactRows [Code C P] {R : Machine P → Machine P → Prop} (c : Congr s R T ok (fun ws vs => ws = vs))
    (emits : ∀ {a b : Machine P}, R a b → ∀ ks : List EvKind, R (a.emit s ks) (b.emit s ks))
    (member : ∀ {a b : Machine P}, R a b → a.windowMember = b.windowMember)
    (changed : ∀ {a b : Machine P}, R a b → a.memberWindows = b.memberWindows) (code : C) :
    Rows s R T ok (fun ws vs => ws = vs) code code where
  rowAt := rfl
  records {a b u v} h hT st _ k ws _ hw f callers ctl evs _ := by
    obtain rfl : ws = st.windows := hw
    have hb : windowBoundary code a.store u { st with steps := k, windows := st.windows } f callers ctl =
        windowBoundary code b.store v st f callers ctl :=
      (c.like h).windows (c.stores.like hT) code st f callers ctl
    have change : windowChange u st = windowChange v st := by
      funext p
      simp only [windowChange, Store.windowExtent, (c.stores.like hT).get]
    have change : windowChange u { st with steps := k, windows := st.windows } = windowChange v st := change
    have stamped : rowStamp code a u { st with steps := k, windows := st.windows } f callers ctl =
        rowStamp code b v st f callers ctl := by
      unfold rowStamp
      rw [hb, member h, changed h, c.liveWindows h st.id, funext (c.like h).windowHolders, change]
    rw [hb, stamped]
    exact ⟨emits (c.withStore h hT) _, rfl⟩

omit c in
/-- A relation that leaves window records out is kept whatever two rows
record. -/
theorem looseRows [Code C P] [Code D P] {code : C} {code' : D} {R : Machine P → Machine P → Prop}
    (c : Congr s R T ok wk) (any : ∀ ws vs, wk ws vs)
    (emits : ∀ {a b : Machine P}, R a b → ∀ (w v : WindowStamp) (evs : List RowEvent),
      R (a.emit s (w.kinds evs)) (b.emit s (v.kinds evs)))
    (same : Code.rowAt (P := P) code = Code.rowAt code') : Rows s R T ok wk code code' where
  rowAt := same
  records h hT _ _ _ _ _ _ _ _ _ evs _ := ⟨emits (c.withStore h hT) _ _ evs, any _ _⟩

theorem Congr.row [Code C P] [Code D P] {code : C} {code' : D} (rows : Rows s R T ok wk code code') (h : R a b)
    (env : Env) (st : Strand P) (hid : st.id = s) (k : Nat) (ws : Carried)
    (hk : ok k st.steps) (hw : wk ws st.windows) :
    StepLike R (rowStep code env a { st with steps := k, windows := ws }) (rowStep code' env b st) := by
  subst hid
  simp only [rowStep, changeSteps_reach]
  split
  · exact .stop _
  · rename_i f callers _
    rw [rows.rowAt]
    rcases (c.stores.row (c.store h) st.reach (Code.rowAt code' f.point f.act) []).out with
      ⟨_, e, e'⟩ | ⟨u, v, evs, ctl, hT, e, e'⟩ <;> simp only [e, e']
    · exact .stop _
    · obtain ⟨kept, carried⟩ := rows.records h hT st rfl k ws hk hw f callers ctl evs e'
      exact c.control (c.claims kept (RowEvent.accesses evs)) env
        (windowStrand st callers ctl (windowBoundary code' b.store v st f callers ctl)) rfl k _ hk carried
        f callers ctl _ _

theorem Congr.pending (h : R a b) (st : Strand P) (hid : st.id = s) (k : Nat) (ws : Carried)
    (hk : ok k st.steps) (hw : wk ws st.windows) (p : Pending) :
    StepLike R (pendingStep a { st with steps := k, windows := ws } p) (pendingStep b st p) := by
  subst hid
  cases p with
  | release p w =>
    simp only [pendingStep, (c.like h).get]
    rcases (c.release h w p).out with
      ⟨_, hl, hr⟩ | ⟨_, _, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install he ⟨_, _, rfl, hk, hw⟩ rfl
  | endOfLife o r =>
    simp only [pendingStep]
    rcases (c.life h o r).out with
      ⟨_, hl, hr⟩ | ⟨_, _, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install he ⟨_, _, rfl, hk, hw⟩ rfl
  | drop act =>
    simp only [pendingStep, (c.like h).activation]
    split
    · exact .stop _
    · exact c.install (c.drops (c.emitEnd h act) [act]) ⟨_, _, rfl, hk, hw⟩ rfl

theorem Congr.atomic (h : R a b) (st : Strand P) (hid : st.id = s) (k : Nat) (ws : Carried)
    (hk : ok k st.steps) (hw : wk ws st.windows) (o : ObjId) (hd : Atomic) (seen : List (Held × Nat)) (p : P) :
    StepLike R (atomicStep a { st with steps := k, windows := ws } o hd seen p) (atomicStep b st o hd seen p) := by
  subst hid
  simp only [atomicStep, (c.like h).defined, (c.like h).get, (c.like h).test, c.obj h, c.busy h,
    c.states h, c.shared h, c.counts h]
  split
  · split
    · exact c.install (c.emit h _ (by exact .cons rfl .nil)) ⟨_, _, rfl, hk, hw⟩ rfl
    · exact .stop _
  · split
    · exact .stop _
    · split
      · split
        · exact .stop _
        · split
          · exact .stop _
          · exact c.install h (Steps.goto ⟨_, _, rfl, hk, hw⟩) (goto_id _ _)
      · split
        · exact .stop _
        · rename_i eq
          have point := Plain.point hd o (evalTest_plain eq fun _ mem => by cases mem)
          exact c.install (c.emit h _ point) (Steps.goto ⟨_, _, rfl, hk, hw⟩) (goto_id _ _)
        · split
          · exact c.install h ⟨_, _, rfl, hk, hw⟩ rfl
          · exact .stop _

/-! ## A strand and its turn -/

set_option maxHeartbeats 1000000 in
/-- From two related machines that agree on exhaustion, a strand's next step
is the same: to related machines with the same effects, or the same stop. -/
theorem Congr.step [Code C P] [Code D P] {code : C} {code' : D} (rows : Rows s R T ok wk code code') (h : R a b)
    (env : Env) (hx : a.exhausted env = b.exhausted env) :
    StepLike R (stepStrand code env a s) (stepStrand code' env b s) := by
  simp only [stepStrand, c.ended h, hx]
  split
  · exact .stop _
  · rcases (c.lookup h s).out with ⟨ha, hb⟩ | ⟨st, k, ws, ⟨hk, hw⟩, ha, hb⟩
    · rw [ha, hb]
      exact .absent
    · have hk' := c.next hk
      have hid := found_id hb
      simp only [ha, hb, c.waiting h, changeSteps_reach, changeSteps_writes, changeSteps_reached]
      split
      · exact .completed
      · split
        · exact .stop _
        · split
          · rename_i p rest _
            exact c.pending h { st with steps := st.steps + 1, pending := rest } hid (k + 1) ws hk' hw p
          · split
            · exact c.row rows h env { st with steps := st.steps + 1 } hid (k + 1) ws hk' hw
            · rename_i ids cs p _
              split
              · exact .stop _
              · rcases (c.reduceAll (c.emit h (ids.map EvKind.join) (.map fun _ => rfl)) st.reach
                    (ids.map fun i => (i, 0)) 0 cs).out with
                  ⟨_, ht, hu⟩ | ⟨_, _, hr, ht, hu⟩
                · erw [ht, hu]
                  exact .stop _
                · erw [ht, hu]
                  rcases (c.results hr st.reach ids).out with
                    ⟨_, hm, hn⟩ | ⟨m, n, hj, hm, hn⟩ <;> simp only [hm, hn]
                  · exact .stop _
                  · exact c.install (c.drops (c.emitEnds hj (ids.map fun i => (i, 0))) _)
                      (Steps.goto ⟨_, _, rfl, hk', hw⟩) ((goto_id _ _).trans hid)
            · rename_i call dest _ p produced _
              cases produced with
              | none => exact .stop _
              | some v =>
                rcases (c.write (c.emit h [.hostResume call] (by exact .cons rfl .nil)) st.writes (st.reached dest) v).out with
                  ⟨_, ht, hu⟩ | ⟨_, _, he, ht, hu⟩ <;> simp only [ht, hu]
                · exact .stop _
                · exact c.install he (Steps.goto ⟨_, _, rfl, hk', hw⟩) ((goto_id _ _).trans hid)
            · exact c.atomic h { st with steps := st.steps + 1 } hid (k + 1) ws hk' hw _ _ _ _

theorem Congr.turn (h : R a b) (env : Env) (x : StrandId) (k : Nat) (e : Effect) :
    inTurn env a x k e = inTurn env b x k e := by
  cases e <;> simp only [inTurn, c.origin h, c.obj h, c.shared h, c.hostDone h, c.ends h]

theorem Congr.inTurn (h : R a b) (env : Env) (x : StrandId) (es : List Effect) :
    stepInTurn env a x es = stepInTurn env b x es := by
  simp only [stepInTurn, c.turn h]

/-- The inputs allow a strand's next step from both machines or from neither. -/
theorem Congr.by [Code C P] [Code D P] {code : C} {code' : D} (rows : Rows s R T ok wk code code') (h : R a b)
    (env : Env)
    (hx : a.exhausted env = b.exhausted env) :
    (stepBy code env a s = none ∧ stepBy code' env b s = none) ∨
      ∃ m n, R m n ∧ stepBy code env a s = some m ∧ stepBy code' env b s = some n := by
  have step := c.step rows h env hx
  simp only [stepBy, c.inTurn h]
  generalize stepStrand code env a s = y at step ⊢
  generalize stepStrand code' env b s = z at step ⊢
  cases step with
  | next hm es =>
    by_cases ht : stepInTurn env b s es = true
    · simp only [ht, ↓reduceIte]
      exact .inr ⟨_, _, c.commits hm es, rfl, rfl⟩
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      exact .inl (by simp)
  | stop | completed | absent => exact .inl ⟨rfl, rfl⟩

/-! ## The host's production of an outcome -/

omit c in
/-- What the host's production gives from the result of its writes: their
events marked as the host's, and the strand's record with the outcome. -/
def hostGives (m : Machine P) (x : Strand P) (md : Mode P) : Except String (Machine P) → Option (Machine P)
  | .ok u => some (commit ((u.markHost m.trace.size).setStrand { x with mode := md }) [.host])
  | .error _ => none

omit c in
theorem produceStep_of {env : Env} {m : Machine P} {x : Strand P} {call : Nat} {d : Place}
    {ws : List Place} {next : P} (hs : m.strand? s = some x) (hm : x.mode = .host call d ws next none) :
    produceStep env m s =
      if (!x.completed && stepInTurn env m s [.host]) = true then
        hostGives m x (.host call d ws next (some (env.inputs.hostOutcome x.origin call)))
          (writePairs (m.emit s [.hostProduce call (env.inputs.hostOutcome x.origin call)
              (((ws.map x.reached).zip (env.inputs.hostWrites x.origin call)).map Prod.snd)]) s x.writes
            ((ws.map x.reached).zip (env.inputs.hostWrites x.origin call)))
      else none := by
  simp only [produceStep, hs, hm, produce]
  split
  · generalize Kernel.writePairs _ _ _ _ = r
    cases r <;> rfl
  · rfl

omit c in
theorem produceStep_none {env : Env} {m : Machine P} {x : Strand P} (hs : m.strand? s = some x)
    (hm : ∀ call d ws next, x.mode ≠ .host call d ws next none) : produceStep env m s = none := by
  cases mode : x.mode with
  | host call d ws next given =>
    cases given with
    | none => exact absurd mode (hm _ _ _ _)
    | some => simp only [produceStep, hs, mode]
  | _ => simp only [produceStep, hs, mode]

/-- From two related machines the host produces the outcome of a strand's
call in both or in neither, to machines that end the same way: from related
ones, the events since the start are marked as the host's, and the strand's
record takes the outcome. -/
theorem Congr.production (h : R a b) (env : Env) :
    (produceStep env a s = none ∧ produceStep env b s = none) ∨
      ∃ (m n : Machine P) (st : Strand P) (k : Nat) (ws : Carried) (md : Mode P), R m n ∧
        (ok k st.steps ∧ wk ws st.windows) ∧
        b.strand? s = some st ∧
        produceStep env a s =
          some (commit ((m.markHost a.trace.size).setStrand { st with steps := k, windows := ws, mode := md }) [.host]) ∧
        produceStep env b s =
          some (commit ((n.markHost b.trace.size).setStrand { st with mode := md }) [.host]) := by
  rcases (c.lookup h s).out with ⟨ha, hb⟩ | ⟨st, k, ws, ⟨hk, hw⟩, ha, hb⟩
  · exact .inl ⟨by simp only [produceStep, ha], by simp only [produceStep, hb]⟩
  · by_cases hm : ∃ call d ps next, st.mode = .host call d ps next none
    · obtain ⟨call, d, ps, next, hm⟩ := hm
      have pa := produceStep_of (env := env) ha hm
      have pb := produceStep_of (env := env) hb hm
      rw [c.inTurn h] at pa
      by_cases ht : (!st.completed && stepInTurn env b s [.host]) = true
      · have pa := pa.trans (ite_eq_left ht)
        have pb := pb.trans (ite_eq_left ht)
        rcases (c.writePairs (c.emit h [.hostProduce call (env.inputs.hostOutcome st.origin call)
            (((ps.map st.reached).zip (env.inputs.hostWrites st.origin call)).map Prod.snd)] (by exact .cons rfl .nil)) st.writes
            ((ps.map st.reached).zip (env.inputs.hostWrites st.origin call))).out with
          ⟨_, hl, hr⟩ | ⟨m, n, he, hl, hr⟩
        · exact .inl ⟨pa.trans (congrArg (hostGives a { st with steps := k, windows := ws } _) hl),
            pb.trans (congrArg (hostGives b st _) hr)⟩
        · exact .inr ⟨m, n, st, k, ws, _, he, ⟨hk, hw⟩, hb,
            pa.trans (congrArg (hostGives a { st with steps := k, windows := ws } _) hl),
            pb.trans (congrArg (hostGives b st _) hr)⟩
      · exact .inl ⟨pa.trans (ite_eq_right ht), pb.trans (ite_eq_right ht)⟩
    · have hm : ∀ call d ps next, st.mode ≠ .host call d ps next none :=
        fun call d ps next e => hm ⟨call, d, ps, next, e⟩
      exact .inl ⟨produceStep_none ha hm, produceStep_none hb hm⟩

end Kernel.StepCongr
