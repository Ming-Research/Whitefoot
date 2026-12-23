import Whitefoot.Forget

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
between host events and in their strands' counts of steps, and
`AlikeProof.lean` for machines that differ in the order of their lists.

Two stores are related by `T`, which gives at least that they hold the same
values and activations (`StoreLike`), and two records of one strand by their
counts of steps alone (`Steps`).
-/

namespace Kernel.StepCongr

variable {C P : Type} {s t : Store} {T : Store → Store → Prop} {ok : Nat → Nat → Prop}

/-! ## Two stores -/

/-- Two stores hold the same bindings, whatever the order of their lists. -/
structure StoreLike (s t : Store) : Prop where
  roots : s.roots.Perm t.roots
  root? : ∀ r, s.root? r = t.root? r
  acts : ∀ a, a ∈ s.acts ↔ a ∈ t.acts

theorem StoreLike.get (h : StoreLike s t) (p : Place) : s.get? p = t.get? p := by
  simp only [Store.get?, h.root?]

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

/-- One record of a strand with two counts of steps that `ok` relates. -/
abbrev Steps (ok : Nat → Nat → Prop) (x y : Strand P) : Prop :=
  ∃ k, x = { y with steps := k } ∧ ok k y.steps

theorem Steps.goto {x y : Strand P} {p : P} (h : Steps ok x y) : Steps ok (x.goto p) (y.goto p) := by
  obtain ⟨k, rfl, hk⟩ := h
  cases hf : y.frames with
  | nil => exact ⟨k, by simp only [Strand.goto, hf], by simpa only [Strand.goto, hf] using hk⟩
  | cons f fs => exact ⟨k, by simp only [Strand.goto, hf], by simpa only [Strand.goto, hf] using hk⟩

/-- What two machines have for one strand. -/
inductive Lookup (ok : Nat → Nat → Prop) : Option (Strand P) → Option (Strand P) → Prop
  | absent : Lookup ok none none
  | found (st : Strand P) (k : Nat) (hk : ok k st.steps) :
      Lookup ok (some { st with steps := k }) (some st)

theorem Lookup.out {x y : Option (Strand P)} (p : Lookup ok x y) :
    (x = none ∧ y = none) ∨
      ∃ (st : Strand P) (k : Nat), ok k st.steps ∧ x = some { st with steps := k } ∧ y = some st := by
  cases p with
  | absent => exact .inl ⟨rfl, rfl⟩
  | found st k hk => exact .inr ⟨st, k, hk, rfl, rfl⟩

/-! ## Two machines -/

/-- What a step of a strand asks of a relation `R` of machines: that each
thing the step reads agree, and that each operation the step is made of keep
`R`. Whether the execution has met exhaustion is no part of it: that test
reads the counts of steps, and a use says that it agrees. -/
structure Congr (R : Machine P → Machine P → Prop) (T : Store → Store → Prop)
    (ok : Nat → Nat → Prop) : Prop where
  stores : StoreCongr T
  next : ∀ {j k : Nat}, ok j k → ok (j + 1) (k + 1)
  store : ∀ {a b : Machine P}, R a b → T a.store b.store
  obj : ∀ {a b : Machine P}, R a b → ∀ o, a.obj? o = b.obj? o
  walk : ∀ {a b : Machine P}, R a b → ∀ o, a.walk? o = b.walk? o
  counts : ∀ {a b : Machine P}, R a b → ∀ x, a.counts x = b.counts x
  lookup : ∀ {a b : Machine P}, R a b → ∀ x, Lookup ok (a.strand? x) (b.strand? x)
  busy : ∀ {a b : Machine P}, R a b → ∀ (x : StrandId) (o : ObjId),
    (a.strands.any fun y => y.id != x && y.holding.contains o) =
      (b.strands.any fun y => y.id != x && y.holding.contains o)
  ended : ∀ {a b : Machine P}, R a b → a.ended = b.ended
  shared : ∀ {a b : Machine P}, R a b → a.shared = b.shared
  hostDone : ∀ {a b : Machine P}, R a b → a.hostDone = b.hostDone
  ends : ∀ {a b : Machine P}, R a b → a.ends = b.ends
  withStore : ∀ {a b : Machine P} {s t : Store}, R a b → T s t →
    R { a with store := s } { b with store := t }
  finish : ∀ {a b : Machine P}, R a b → ∀ v : Held, R { a with ended := some v } { b with ended := some v }
  setObj : ∀ {a b : Machine P}, R a b → ∀ (o : ObjId) (v : Obj), R (a.setObj o v) (b.setObj o v)
  newObj : ∀ {a b : Machine P}, R a b → ∀ (o : ObjId) (v : Obj) (w : Owned → List ObjId),
    R { a with objects := a.objects ++ [(o, v)], walks := a.walks ++ [(o, w)] }
      { b with objects := b.objects ++ [(o, v)], walks := b.walks ++ [(o, w)] }
  setCounts : ∀ {a b : Machine P}, R a b → ∀ (x : StrandId) (c : Counts), R (a.setCounts x c) (b.setCounts x c)
  push : ∀ {a b : Machine P}, R a b → ∀ st : Strand P,
    R { a with strands := a.strands ++ [st] } { b with strands := b.strands ++ [st] }
  key : ∀ {a b : Machine P}, R a b → ∀ x : StrandId × MemberKey,
    R { a with members := a.members ++ [x] } { b with members := b.members ++ [x] }
  set : ∀ {a b : Machine P}, R a b → ∀ {x y : Strand P}, Steps ok x y → R (a.setStrand x) (b.setStrand y)
  emit : ∀ {a b : Machine P}, R a b → ∀ (x : StrandId) (ks : List EvKind), R (a.emit x ks) (b.emit x ks)
  emitEnds : ∀ {a b : Machine P}, R a b → ∀ (x : StrandId) (acts : List ActId),
    R (a.emit x (acts.flatMap (activationEnd a))) (b.emit x (acts.flatMap (activationEnd b)))
  drops : ∀ {a b : Machine P}, R a b → ∀ acts : List ActId, R (a.dropActivations acts) (b.dropActivations acts)
  commits : ∀ {a b : Machine P}, R a b → ∀ es : List Effect, R (commit a es) (commit b es)

variable {R : Machine P → Machine P → Prop} {a b : Machine P} (c : Congr R T ok)
include c

theorem Congr.like (h : R a b) : StoreLike a.store b.store := c.stores.like (c.store h)

theorem Congr.origin (h : R a b) (x : StrandId) : a.originOf x = b.originOf x := by
  unfold Machine.originOf
  rcases (c.lookup h x).out with ⟨ha, hb⟩ | ⟨_, _, _, ha, hb⟩ <;> rw [ha, hb] <;> rfl

theorem Congr.emitEnd (h : R a b) (x : StrandId) (act : ActId) :
    R (a.emit x (activationEnd a act)) (b.emit x (activationEnd b act)) := by
  simpa using c.emitEnds h x [act]

theorem Congr.lastReturn (h : R a b) (x : StrandId) (act : ActId) :
    R (a.lastReturn x act) (b.lastReturn x act) := by
  by_cases hc : act = (x, 0)
  · rw [Machine.lastReturn_first hc, Machine.lastReturn_first hc]
    exact h
  · rw [Machine.lastReturn_replaced hc, Machine.lastReturn_replaced hc]
    exact c.drops (c.emitEnd h x act) [act]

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
      · exact c.setObj h _ _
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

theorem Congr.write (h : R a b) (x : StrandId) (hs : List ObjId) (d : Place) (v : Held) :
    Write R (lifecycleWrite a x hs d v) (lifecycleWrite b x hs d v) := by
  simp only [lifecycleWrite, (c.like h).defined]
  rcases (c.stores.put (c.store h) d (some v)).out with
    ⟨e, e'⟩ | ⟨_, _, hT, e, e'⟩ <;> simp only [e, e']
  all_goals
    generalize ({ kind := .write, place := d } : Access).defined b.store hs = q
    cases q <;> first | exact .error _ | exact .ok (c.emit (c.withStore h hT) _ _)

theorem Congr.writePairs (h : R a b) (x : StrandId) (hs : List ObjId)
    (ps : List (Place × Held)) : Write R (writePairs a x hs ps) (writePairs b x hs ps) := by
  induction ps generalizing a b with
  | nil => exact .ok h
  | cons p ps ih =>
    obtain ⟨q, v⟩ := p
    simp only [Kernel.writePairs]
    rcases (c.write h x hs q v).out with ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .error _
    · exact ih he

theorem Congr.create (h : R a b) (x : StrandId) (hs : List ObjId) (o : ObjId)
    (kind : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) :
    Write R (Kernel.create a x hs o kind w v d) (Kernel.create b x hs o kind w v d) := by
  have ha := c.withStore (c.newObj h o { kind, handles := 1 } w)
    (c.stores.setRoot (c.store h) (kind.root o) (some (.owned v)))
  exact c.write (c.emit ha x [.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }])
    x hs d (.owned (.handle o))

theorem Congr.share (h : R a b) (x : StrandId) (hs : List ObjId) (o : ObjId) (d : Place) :
    Write R (Kernel.share a x hs o d) (Kernel.share b x hs o d) := by
  simp only [Kernel.share, c.obj h]
  split
  · split
    · exact c.write (c.emit (c.setObj h _ _) _ _) _ _ _ _
    · exact .error _
  · exact .error _

theorem Congr.beginAtomic (h : R a b) (x : StrandId) (o : ObjId) :
    Write R (beginStatement a x o) (beginStatement b x o) := by
  simp only [beginStatement, c.obj h]
  split
  · split
    · exact .ok (c.emit (c.setObj h _ _) _ _)
    · exact .error _
  · exact .error _

theorem Congr.endOne (h : R a b) (x : StrandId) (o : ObjId) (r : Option Place) :
    Work R (endHandle a x o r) (endHandle b x o r) := by
  simp only [endHandle, c.obj h]
  split
  · exact .error _
  · split
    · exact .error _
    · split <;> exact .ok (c.emit (c.setObj h _ _) _ _) _

theorem Congr.endMany (h : R a b) (x : StrandId) (os : List ObjId) :
    Work R (endHandles a x os) (endHandles b x os) := by
  induction os generalizing a b with
  | nil => exact .ok h []
  | cons o os ih =>
    simp only [endHandles]
    rcases (c.endOne h x o none).out with
      ⟨_, ha, hb⟩ | ⟨_, _, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _
    · rcases (ih he).out with
        ⟨_, hm, hn⟩ | ⟨_, _, _, hg, hm, hn⟩ <;> simp only [hm, hn]
      · exact .error _
      · exact .ok hg _

theorem Congr.complete (h : R a b) (x : StrandId) (os : List ObjId) :
    Work R (completeStatement a x os) (completeStatement b x os) := by
  induction os generalizing a b with
  | nil => exact .ok h []
  | cons o os ih =>
    simp only [completeStatement]
    rcases (c.endOne (c.emit h x [.atomicEnd o]) x o none).out with
      ⟨_, ha, hb⟩ | ⟨_, _, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _
    · rcases (ih he).out with
        ⟨_, hm, hn⟩ | ⟨_, _, _, hg, hm, hn⟩ <;> simp only [hm, hn]
      · exact .error _
      · exact .ok hg _

theorem Congr.life (h : R a b) (x : StrandId) (o : ObjId) (r : Option Place) :
    Work R (endOfLife a x o r) (endOfLife b x o r) := by
  cases ho : b.obj? o with
  | none => simp only [endOfLife, c.obj h, ho]; exact .error _
  | some ob =>
    have he := c.emit (c.setObj h o { ob with live := false }) x [.endOfLife o r.isSome]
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
              (some state)).out with ⟨e, e'⟩ | ⟨_, _, hT, e, e'⟩ <;> simp only [e, e']
            · exact .error _
            · exact .ok (c.emit (c.withStore he hT) _ _) _

theorem Congr.release (h : R a b) (w : Owned → List ObjId) (x : StrandId) (p : Place) :
    Work R (Kernel.release w a x p) (Kernel.release w b x p) := by
  simp only [Kernel.release, (c.like h).get]
  rcases (c.stores.put (c.store h) p none).out with
    ⟨e, e'⟩ | ⟨_, _, hT, e, e'⟩ <;> simp only [e, e']
  · cases b.store.get? p <;> exact .error _
  · have hs := c.emit (c.withStore h hT) x [.access { kind := .consume, place := p }]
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
        · exact c.emit hs _ _

theorem Congr.close (h : R a b) (x : StrandId) (hs : List ObjId) (p d : Place) :
    Work R (Kernel.close a x hs p d) (Kernel.close b x hs p d) := by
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
        first | exact .error _ | exact c.endOne (c.emit (c.withStore h hT) _ _) _ _ _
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

theorem Congr.start (h : R a b) (x o : StrandId) (site : Nat) (cs : List Cell)
    (r : StrandReach) (i : Nat) (ms : List (P × List (String × Held))) :
    Together R (startMembers a x o site cs r i ms) (startMembers b x o site cs r i ms) := by
  induction ms generalizing a b i with
  | nil => exact ⟨h, rfl⟩
  | cons m ms ih =>
    obtain ⟨entry, args⟩ := m
    simp only [startMembers, c.counts h]
    apply Together.cons
    apply ih
    exact c.emit (c.setCounts (c.key (c.push (c.withStore h (c.stores.bind (c.store h) _ _)) _) _) _ _) _ _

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

theorem Congr.reduce (h : R a b) (x : StrandId) (r : StrandReach)
    (acts : List ActId) (i : Nat) (cl : Cell) :
    Write R (reduceCell a x r acts i cl) (reduceCell b x r acts i cl) := by
  simp only [reduceCell, (c.like h).get]
  split
  · split
    · split
      · exact .error _
      · exact c.write (c.emit h _ _) _ _ _ _
    · exact .error _
  · split
    · exact c.write (c.emit h _ _) _ _ _ _
    · exact .ok (c.emit h _ _)

theorem Congr.reduceAll (h : R a b) (x : StrandId) (r : StrandReach)
    (acts : List ActId) (i : Nat) (cs : List Cell) :
    Write R (reduceCells a x r acts i cs) (reduceCells b x r acts i cs) := by
  induction cs generalizing a b i with
  | nil => exact .ok h
  | cons cl cs ih =>
    simp only [reduceCells]
    rcases (c.reduce h x r acts i cl).out with
      ⟨_, ha, hb⟩ | ⟨_, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _
    · apply ih; exact he

theorem Congr.results (h : R a b) (x : StrandId) (r : StrandReach) (ids : List StrandId) :
    Write R (joinResults a x r ids) (joinResults b x r ids) := by
  induction ids generalizing a b with
  | nil => exact .ok h
  | cons i ids ih =>
    simp only [joinResults]
    rcases (c.lookup h i).out with ⟨ha, hb⟩ | ⟨y, k, _, ha, hb⟩ <;> simp only [ha, hb]
    · exact ih h
    · cases y.resultTo with
      | none => exact ih h
      | some d =>
        cases y.result with
        | none => exact .error _
        | some v =>
          rcases (c.write h x r.writeHolding (d.redirectBy r.redirect) v).out with
            ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
          · exact .error _
          · exact ih he

theorem Congr.waiting (h : R a b) (ids : List StrandId) :
    waitingAtJoin a ids = waitingAtJoin b ids := by
  unfold waitingAtJoin
  congr 1
  funext i
  rcases (c.lookup h i).out with ⟨ha, hb⟩ | ⟨_, _, _, ha, hb⟩ <;> rw [ha, hb] <;> rfl

theorem Congr.child (h : R a b) (ids : List StrandId) (d : Place) :
    (ids.find? fun i => match a.strand? i with
      | some x => x.resultTo == some d
      | none => false) =
    (ids.find? fun i => match b.strand? i with
      | some x => x.resultTo == some d
      | none => false) := by
  congr 1
  funext i
  rcases (c.lookup h i).out with ⟨ha, hb⟩ | ⟨_, _, _, ha, hb⟩ <;> rw [ha, hb] <;> rfl

/-! ## The control of a row

The stepping strand may have any count on the left that `ok` relates to the
one on the right. -/

omit c in
/-- Two results of a strand's step: related machines with the same effects,
or the same stop. -/
inductive StepLike (R : Machine P → Machine P → Prop) : StrandStep P → StrandStep P → Prop
  | next {m n : Machine P} (h : R m n) (es : List Effect) : StepLike R (.next m es) (.next n es)
  | stop (x : Stop) : StepLike R (.stop x) (.stop x)
  | completed : StepLike R .completed .completed
  | absent : StepLike R .absent .absent

theorem Congr.install (h : R a b) {x y : Strand P} {es : List Effect} (hs : Steps ok x y) :
    StepLike R (.next (a.setStrand x) es) (.next (b.setStrand y) es) :=
  .next (c.set h hs) es

omit c in
theorem changeSteps_reach (st : Strand P) (k : Nat) :
    ({ st with steps := k } : Strand P).reach = st.reach := rfl

omit c in
theorem changeSteps_writes (st : Strand P) (k : Nat) :
    ({ st with steps := k } : Strand P).writes = st.writes := rfl

omit c in
theorem changeSteps_reached (st : Strand P) (k : Nat) (p : Place) :
    ({ st with steps := k } : Strand P).reached p = st.reached p := rfl

set_option maxHeartbeats 2000000 in
theorem Congr.control (h : R a b) (env : Env) (st : Strand P) (k : Nat) (hk : ok k st.steps)
    (f : Frame P) (fs : List (Frame P)) (ctl : Control P) (xs : List Access) (es : List Effect) :
    StepLike R (applyControl env a { st with steps := k } f fs ctl xs es)
      (applyControl env b st f fs ctl xs es) := by
  have L := c.like h
  cases ctl with
  | goto => exact c.install h ⟨_, rfl, hk⟩
  | call =>
    simp only [applyControl, c.counts h]
    exact c.install (c.setCounts (c.emit (c.withStore h (c.stores.bind (c.store h) _ _)) _ _) _ _)
      ⟨_, rfl, hk⟩
  | ret results =>
    cases fs with
    | nil =>
      simp only [applyControl, L.held, List.isEmpty_nil, Bool.and_true, ↓reduceIte, changeSteps_writes]
      repeat' split
      all_goals first
        | exact .next (c.emit (c.finish h _) _ _) _
        | exact c.install (c.lastReturn h _ _) ⟨_, rfl, hk⟩
        | exact c.install h ⟨_, rfl, hk⟩
        | (rename_i hx _ _ hy; exact c.install ((c.write h _ _ _ _).ok_ok hx hy) ⟨_, rfl, hk⟩)
        | (rename_i hx _ _ hy; exact ((c.write h _ _ _ _).ok_error hx hy).elim)
        | (rename_i hx _ _ hy; exact ((c.write h _ _ _ _).error_ok hx hy).elim)
        | (rename_i hx _ _ hy; obtain rfl := (c.write h _ _ _ _).error_error hx hy; exact .stop _)
        | exact .stop _
    | cons g rest =>
      have hd := c.drops (c.emitEnd h st.id f.act) [f.act]
      simp only [applyControl, L.held, List.isEmpty_cons, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals first
        | (rename_i hx _ _ hy; exact c.install ((c.writePairs hd _ _ _).ok_ok hx hy) ⟨_, rfl, hk⟩)
        | (rename_i hx _ _ hy; exact ((c.writePairs hd _ _ _).ok_error hx hy).elim)
        | (rename_i hx _ _ hy; exact ((c.writePairs hd _ _ _).error_ok hx hy).elim)
        | (rename_i hx _ _ hy; obtain rfl := (c.writePairs hd _ _ _).error_error hx hy; exact .stop _)
        | exact .stop _
  | tail entry args rel =>
    simp only [applyControl, c.counts h, changeSteps_writes, changeSteps_reached]
    repeat' split
    all_goals first
      | exact c.install (c.setCounts (c.emit (c.withStore h (c.stores.bind (c.store h) _ _)) _ _) _ _)
          ⟨_, rfl, hk⟩
      | exact .stop _
  | start =>
    simp only [applyControl, c.counts h]
    exact c.install (c.emit (c.setCounts
      (c.push (c.withStore h (c.stores.bind (c.store h) _ _)) _) _ _) _ _) ⟨_, rfl, hk⟩
  | join => exact c.install h ⟨_, rfl, hk⟩
  | joinOne d =>
    simp only [applyControl]
    erw [c.child h f.children d]
    split
    · rename_i heq
      erw [heq]
      exact c.install h ⟨_, rfl, hk⟩
    · rename_i heq
      erw [heq]
      exact .stop _
  | overlap ms cs =>
    let q := b.counts f.origin
    have hc := c.setCounts h f.origin { q with sites := q.sites + 1 }
    simp only [applyControl, c.counts h, changeSteps_reach]
    split
    · obtain ⟨hp, hi⟩ := c.start hc st.id f.origin q.sites cs st.reach 0 ms
      apply c.install hp
      rw [hi]
      exact ⟨_, rfl, hk⟩
    · obtain ⟨hp, hi⟩ := c.inOrder hc f.origin q.sites 0 ms
      rw [hi]
      exact c.install (c.emit hp _ _) ⟨_, rfl, hk⟩
  | create kind w v d =>
    simp only [applyControl, c.counts h, changeSteps_writes, changeSteps_reached]
    rcases (c.create h st.id st.writes (f.origin, (b.counts f.origin).creations) kind w v (st.reached d)).out with
      ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install (c.setCounts he _ _) ⟨_, rfl, hk⟩
  | share o d =>
    simp only [applyControl, changeSteps_writes, changeSteps_reached]
    rcases (c.share h st.id st.writes o (st.reached d)).out with
      ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install he ⟨_, rfl, hk⟩
  | close p d =>
    simp only [applyControl, L.get, changeSteps_writes, changeSteps_reached]
    rcases (c.close h st.id st.writes (st.reached p) (st.reached d)).out with
      ⟨_, hl, hr⟩ | ⟨_, _, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install he ⟨_, rfl, hk⟩
  | scopeExit =>
    simp only [applyControl, changeSteps_writes, changeSteps_reached]
    split
    · split
      · exact c.install h ⟨_, rfl, hk⟩
      · exact c.install (c.emit h _ _) ⟨_, rfl, hk⟩
    · exact .stop _
  | atomicBegin o =>
    simp only [applyControl, changeSteps_reach]
    by_cases ht : (!st.reach.holding.isEmpty) = true
    · erw [ite_eq_left ht, ite_eq_left ht]
      exact .stop _
    · erw [ite_eq_right ht, ite_eq_right ht]
      rcases (c.beginAtomic h st.id o).out with
        ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
      · exact .stop _
      · exact c.install he ⟨_, rfl, hk⟩
  | atomicEnd =>
    simp only [applyControl]
    rcases (c.complete h st.id st.holding).out with
      ⟨_, hl, hr⟩ | ⟨_, _, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install he ⟨_, rfl, hk⟩
  | host fn args waits d ws next =>
    -- The left result is split before the right one, each write before
    -- what follows it, so the names of the four results are in that order;
    -- each split names the result, what it holds and the equation.
    have hc := c.setCounts h f.origin
      { b.counts f.origin with hostCalls := (b.counts f.origin).hostCalls + 1 }
    simp only [applyControl, c.counts h, changeSteps_writes, changeSteps_reached]
    repeat' split
    all_goals first
      | exact c.install (c.emit hc _ _) ⟨_, rfl, hk⟩
      | (rename_i wx _ _ wy
         obtain rfl := (c.writePairs (c.emit hc _ _) _ _ _).error_error wx wy
         exact .stop _)
      | (rename_i wx _ _ wy _ _ _
         exact ((c.writePairs (c.emit hc _ _) _ _ _).error_ok wx wy).elim)
      | (rename_i wx _ _ _ _ _ wy
         exact ((c.writePairs (c.emit hc _ _) _ _ _).ok_error wx wy).elim)
      | (rename_i wx _ _ lx _ _ wy _ _ ly
         have hw := c.write ((c.writePairs (c.emit hc _ _) _ _ _).ok_ok wx wy) st.id st.writes (st.reached d)
           (env.inputs.hostOutcome f.origin (b.counts f.origin).hostCalls)
         first
           | exact c.install (hw.ok_ok lx ly) ⟨_, rfl, hk⟩
           | exact (hw.ok_error lx ly).elim
           | exact (hw.error_ok lx ly).elim
           | (obtain rfl := hw.error_error lx ly; exact .stop _))
      | exact .stop _
  | input d =>
    simp only [applyControl, c.counts h, changeSteps_writes, changeSteps_reached]
    rcases (c.write h st.id st.writes (st.reached d) (env.inputs.inputValue f.origin (b.counts f.origin).inputs)).out with
      ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install (c.setCounts he _ _) ⟨_, rfl, hk⟩
  | endExecution fn args status =>
    simp only [applyControl, c.counts h]
    split
    · exact .stop _
    · exact .next (c.setCounts (c.emit (c.finish h _) _ _) _ _) _

theorem Congr.row [Code C P] (h : R a b) (code : C) (env : Env) (st : Strand P) (k : Nat)
    (hk : ok k st.steps) : StepLike R (rowStep code env a { st with steps := k }) (rowStep code env b st) := by
  simp only [rowStep, changeSteps_reach]
  split
  · exact .stop _
  · rename_i f callers _
    rcases (c.stores.row (c.store h) st.reach (Code.rowAt code f.point f.act) []).out with
      ⟨_, e, e'⟩ | ⟨_, _, _, _, hT, e, e'⟩ <;> simp only [e, e']
    · exact .stop _
    · exact c.control (c.claims (c.emit (c.withStore h hT) _ _) _) env st k hk _ _ _ _ _

theorem Congr.pending (h : R a b) (st : Strand P) (k : Nat) (hk : ok k st.steps) (p : Pending) :
    StepLike R (pendingStep a { st with steps := k } p) (pendingStep b st p) := by
  cases p with
  | release p w =>
    simp only [pendingStep, (c.like h).get]
    rcases (c.release h w st.id p).out with
      ⟨_, hl, hr⟩ | ⟨_, _, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install he ⟨_, rfl, hk⟩
  | endOfLife o r =>
    simp only [pendingStep]
    rcases (c.life h st.id o r).out with
      ⟨_, hl, hr⟩ | ⟨_, _, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stop _
    · exact c.install he ⟨_, rfl, hk⟩
  | drop act =>
    simp only [pendingStep, (c.like h).activation]
    split
    · exact .stop _
    · exact c.install (c.drops (c.emitEnd h st.id act) [act]) ⟨_, rfl, hk⟩

theorem Congr.atomic (h : R a b) (st : Strand P) (k : Nat) (hk : ok k st.steps) (o : ObjId)
    (hd : Atomic) (seen : List (Held × Nat)) (p : P) :
    StepLike R (atomicStep a { st with steps := k } o hd seen p) (atomicStep b st o hd seen p) := by
  simp only [atomicStep, (c.like h).defined, (c.like h).get, (c.like h).test, c.obj h, c.busy h]
  split
  · split
    · exact c.install (c.emit h _ _) ⟨_, rfl, hk⟩
    · exact .stop _
  · split
    · exact .stop _
    · split
      · exact .stop _
      · exact c.install (c.emit h _ _) (Steps.goto ⟨_, rfl, hk⟩)
      · split
        · exact c.install h ⟨_, rfl, hk⟩
        · exact .stop _

/-! ## A strand and its turn -/

set_option maxHeartbeats 1000000 in
/-- From two related machines that agree on exhaustion, a strand's next step
is the same: to related machines with the same effects, or the same stop. -/
theorem Congr.step [Code C P] (h : R a b) (code : C) (env : Env) (x : StrandId)
    (hx : a.exhausted env = b.exhausted env) :
    StepLike R (stepStrand code env a x) (stepStrand code env b x) := by
  simp only [stepStrand, c.ended h, hx]
  split
  · exact .stop _
  · rcases (c.lookup h x).out with ⟨ha, hb⟩ | ⟨st, k, hk, ha, hb⟩
    · rw [ha, hb]
      exact .absent
    · have hk' := c.next hk
      simp only [ha, hb, c.waiting h, changeSteps_reach, changeSteps_writes, changeSteps_reached]
      split
      · exact .completed
      · split
        · exact .stop _
        · split
          · rename_i p rest _
            exact c.pending h { st with steps := st.steps + 1, pending := rest } (k + 1) hk' p
          · split
            · exact c.row h code env { st with steps := st.steps + 1 } (k + 1) hk'
            · rename_i ids cs p _
              split
              · exact .stop _
              · rcases (c.reduceAll (c.emit h x (ids.map EvKind.join)) x st.reach
                    (ids.map fun i => (i, 0)) 0 cs).out with
                  ⟨_, ht, hu⟩ | ⟨_, _, hr, ht, hu⟩
                · erw [ht, hu]
                  exact .stop _
                · erw [ht, hu]
                  rcases (c.results hr x st.reach ids).out with
                    ⟨_, hm, hn⟩ | ⟨m, n, hj, hm, hn⟩ <;> simp only [hm, hn]
                  · exact .stop _
                  · exact c.install (c.drops (c.emitEnds hj x (ids.map fun i => (i, 0))) _)
                      (Steps.goto ⟨_, rfl, hk'⟩)
            · rename_i call dest _ p produced _
              cases produced with
              | none => exact .stop _
              | some v =>
                rcases (c.write (c.emit h x [.hostResume call]) x st.writes (st.reached dest) v).out with
                  ⟨_, ht, hu⟩ | ⟨_, _, he, ht, hu⟩ <;> simp only [ht, hu]
                · exact .stop _
                · exact c.install he (Steps.goto ⟨_, rfl, hk'⟩)
            · exact c.atomic h { st with steps := st.steps + 1 } (k + 1) hk' _ _ _ _

theorem Congr.turn (h : R a b) (env : Env) (x : StrandId) (k : Nat) (e : Effect) :
    inTurn env a x k e = inTurn env b x k e := by
  cases e <;> simp only [inTurn, c.origin h, c.obj h, c.shared h, c.hostDone h, c.ends h]

theorem Congr.inTurn (h : R a b) (env : Env) (x : StrandId) (es : List Effect) :
    stepInTurn env a x es = stepInTurn env b x es := by
  simp only [stepInTurn, c.turn h]

/-- The inputs allow a strand's next step from both machines or from neither. -/
theorem Congr.by [Code C P] (h : R a b) (code : C) (env : Env) (x : StrandId)
    (hx : a.exhausted env = b.exhausted env) :
    (stepBy code env a x = none ∧ stepBy code env b x = none) ∨
      ∃ m n, R m n ∧ stepBy code env a x = some m ∧ stepBy code env b x = some n := by
  have step := c.step h code env x hx
  simp only [stepBy, c.inTurn h]
  generalize stepStrand code env a x = y at step ⊢
  generalize stepStrand code env b x = z at step ⊢
  cases step with
  | next hm es =>
    by_cases ht : stepInTurn env b x es = true
    · simp only [ht, ↓reduceIte]
      exact .inr ⟨_, _, c.commits hm es, rfl, rfl⟩
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      exact .inl (by simp)
  | stop | completed | absent => exact .inl ⟨rfl, rfl⟩

end Kernel.StepCongr
