module

public import Whitefoot.ReferenceCapture

/-! # Storage evidence along a reference history

A request identifies a binding and the path with its numbers already
substituted. It contains no result of selecting that path. Each edge accounts
for a request using only the preceding bindings and the row's operands.
The activation of the holder need not own the root of its path.
-/

@[expose] public section


namespace Kernel.ReferenceSelection

/-- A physical step of a formation. An array operand uses its subscript
cell and its current bound. A run operand uses the element list it received.
The descriptor list is for evaluating the resulting path in a view. -/
inductive Operand (st : Store) : Held → StepR String → Held → List Place → Prop
  | field (p : Place) (ks : List Place) (i : Nat) :
      Operand st (.ref p ks) (.field i) (.ref (p.below [i]) ks) []
  | payload (p : Place) (ks : List Place) (k i : Nat) :
      Operand st (.ref p ks) (.payload k i) (.ref (p.below [i]) ks) []
  | index (p : Place) (ks : List Place) (t : String) (sub : Subscript) (i n h c : Nat)
      (kind : (siteRangeKind t).isSome = true) (read : descriptor st p = some (n, h, c))
      (bound : i < n) (slot : sub.slot h c i = i) :
      Operand st (.ref p ks) (.index t (.at i)) (.ref (p.below (Layout.slotPath (sub.slot h c i))) ks) [p]
  | range (p : Place) (ks : List Place) (t : String) (sub : Subscript) (l u n h c : Nat)
      (kind : (siteRangeKind t).isSome = true) (read : descriptor st p = some (n, h, c))
      (order : l ≤ u) (bound : u ≤ n) (slots : ∀ i ∈ offsets l u, sub.slot h c i = i) :
      Operand st (.ref p ks) (.range t (.at l) (.at u)) (.range (p.run.advance l) (slotPlaces sub p h c (offsets l u)) ks) [p]
  | element (b : RunBase) (ps ks : List Place) (t : String) (i : Nat) (p : Place)
      (kind : (siteRangeKind t).isSome = true)
      (read : derefStep (.range b ps ks) (.index i) = some (.inl p)) :
      Operand st (.range b ps ks) (.index t (.at i)) (.ref p ks) []
  | slice (b : RunBase) (ps ks : List Place) (t : String) (l u : Nat)
      (kind : (siteRangeKind t).isSome = true) (run : b.keyed = false)
      (order : l ≤ u) (bound : u ≤ ps.length) :
      Operand st (.range b ps ks) (.range t (.at l) (.at u))
        (.range (b.advance l) ((ps.drop l).take (u - l)) ks) []

theorem Operand.keys {st : Store} {a b : Held} {s : StepR String} {ds : List Place}
    (op : Operand st a s b ds) : b.selectors = a.selectors := by
  cases op <;> rfl

inductive Operands (st : Store) : Held → List (StepR String) → Held → List Place → Prop
  | nil (h : Held) : Operands st h [] h []
  | cons {a b c : Held} {s : StepR String} {ss : List (StepR String)} {ds es : List Place}
      (head : Operand st a s b ds) (tail : Operands st b ss c es) : Operands st a (s :: ss) c (ds ++ es)

theorem Operands.keys {st : Store} {a b : Held} {ss : List (StepR String)} {ds : List Place}
    (ops : Operands st a ss b ds) : b.selectors = a.selectors := by
  induction ops with
  | nil => rfl
  | cons head _ ih => exact ih.trans head.keys

variable {st next : Store} {a b : Held} {x : Sel} {ds : List Place}

theorem Operand.hop {s : StepR String} (op : Operand st a s b ds) (start : Holds a x) :
    ∃ y, Holds b y ∧ Hop literal x s y ds ∧ Readable st ds := by
  cases op with
  | field p ks i =>
    cases start
    exact ⟨_, rfl, .field p i, by simp [Readable]⟩
  | payload p ks k i =>
    cases start
    exact ⟨_, rfl, .payload p k i, by simp [Readable]⟩
  | index p ks t sub i n h c kind read bound slot =>
    cases start
    rw [slot]
    exact ⟨_, rfl, .index p t (.at i) kind, by simp [Readable, read]⟩
  | range p ks t sub l u n h c kind read order bound slots =>
    cases start
    have eq : slotPlaces sub p h c (offsets l u) =
        (offsets l u).map (fun i => p.below (Layout.slotPath i)) := by
      exact List.map_congr_left fun i hi => by rw [slots i hi]
    rw [eq]
    exact ⟨_, rfl, .range p t (.at l) (.at u) kind, by simp [Readable, read]⟩
  | element base ps ks t i p kind read =>
    cases start
    simp [derefStep] at read
    exact ⟨_, rfl, .element base ps t (.at i) p kind read, by simp [Readable]⟩
  | slice base ps ks t l u kind run order bound =>
    cases start
    exact ⟨_, rfl, .slice base ps t (.at l) (.at u) kind run, by simp [Readable]⟩

theorem Operands.walk {ss : List (StepR String)} (ops : Operands st a ss b ds) (start : Holds a x) :
    ∃ y, Holds b y ∧ Walk literal x ss y ds ∧ Readable st ds := by
  induction ops generalizing x with
  | nil => exact ⟨_, start, .nil _, by simp [Readable]⟩
  | cons head _ ih =>
    obtain ⟨y, held, first, r⟩ := head.hop start
    obtain ⟨z, result, last, r'⟩ := ih held
    refine ⟨z, result, .cons first last, fun p hp => ?_⟩
    exact (List.mem_append.mp hp).elim (r p) (r' p)

/-- A binding required at a prefix. The path has the numbers read at
formation. The descriptor bases are those traversed by its operands. -/
structure Request where
  holder : Root
  home : Homes
  path : RPlace String
  bases : List Place

/-- The key sets a stored reference depends on are those of the entry copy
that its path starts at. No step of a path selects by keys. -/
def KeysAt (st : Store) (home : Homes) : SRoot → List Place → Prop
  | .refParam r, ks => ∃ h, st.root? (.binding (home.act (entryName r)) (entryName r)) = some h ∧ h.selectors = ks
  | _, ks => ks = []

/-- The stored value and the walk to it originate at the same binding.
A structural write may make the descriptors unavailable. -/
def Backed (st : Store) (d : Request) : Prop :=
  ∃ h x y, st.root? d.holder = some h ∧ Holds h y ∧
    RootAt st d.home d.path.root x ∧ Walk literal x d.path.steps y d.bases ∧
    KeysAt st d.home d.path.root h.selectors

/-- An actual argument and the saved copy with which its path starts. -/
inductive Argument (st : Store) : Request → Prop
  | received (home : Homes) (act : ActId) (r : String) (h : Held)
      (arg : st.root? (.binding act r) = some h)
      (copy : st.root? (.binding (home.act (entryName r)) (entryName r)) = some h)
      (ref : h.targets ≠ none) :
      Argument st ⟨.binding act r, home, ⟨.refParam r, []⟩, []⟩

theorem Argument.backed {d : Request} (input : Argument st d) : Backed st d := by
  cases input with
  | received home act r h arg copy ref =>
    cases h with
    | owned => exact absurd rfl ref
    | ref p ks => exact ⟨_, .one p, .one p, arg, rfl, .parameter r _ _ copy rfl, .nil _, _, copy, rfl⟩
    | range b ps ks => exact ⟨_, .elems b ps, .elems b ps, arg, rfl, .parameter r _ _ copy rfl, .nil _, _, copy, rfl⟩

/-- The home of the underlying binding, the value of the entry copy or the
opened object is kept when a holder changes. Other names may change freely. -/
def KeepsRoot (st next : Store) (before after : Homes) : SRoot → Prop
  | .binding r => before.act r = after.act r
  | .refParam r => next.root? (.binding (after.act (entryName r)) (entryName r)) =
      st.root? (.binding (before.act (entryName r)) (entryName r))
  | .constant _ => True
  | .state r => after.opened r = before.opened r

theorem RootAt.keep {before after : Homes} {r : SRoot}
    (a : RootAt st before r x) (keep : KeepsRoot st next before after r) : RootAt next after r x := by
  cases a with
  | localRoot r =>
    unfold KeepsRoot at keep
    rw [keep]
    exact .localRoot r
  | constant r => exact .constant r
  | parameter r h _ copy held => exact .parameter r h _ (Eq.trans keep copy) held
  | state r o opening => exact .state r o (Eq.trans keep opening)

theorem KeysAt.keep {before after : Homes} {r : SRoot} {ks : List Place}
    (keys : KeysAt st before r ks) (keep : KeepsRoot st next before after r) : KeysAt next after r ks := by
  cases r with
  | refParam r =>
    obtain ⟨h, copy, eq⟩ := keys
    exact ⟨h, Eq.trans keep copy, eq⟩
  | binding _ | constant _ | state _ => exact keys

/-- The data needed from a single edge for each still required binding.
A transfer reads the actual old holder. A projection reads a suffix only.
An ending scope or activation owes no evidence for discarded bindings. -/
inductive Change (st next : Store) (before : Request → Prop) : Request → Prop
  | argument {d : Request} (input : Argument next d) : Change st next before d
  | opened (holder : Root) (home : Homes) (r : String) (o : ObjId)
      (opening : home.opened r = some ⟨.state o, []⟩)
      (read : next.root? holder = some (.ref ⟨.state o, []⟩)) :
      Change st next before ⟨holder, home, ⟨.state r, []⟩, []⟩
  | transfer (old : Request) (holder : Root) (home : Homes) (prior : before old)
      (read : next.root? holder = st.root? old.holder)
      (keep : KeepsRoot st next old.home home old.path.root) :
      Change st next before ⟨holder, home, old.path, old.bases⟩
  | form (holder : Root) (home : Homes) (r : String) (ss : List (StepR String))
      (h : Held) (ds : List Place)
      (ops : Operands st (.ref (Place.binding (home.act r) r)) ss h ds)
      (written : next.root? holder = some h) :
      Change st next before ⟨holder, home, ⟨.binding r, ss⟩, ds⟩
  | project (old : Request) (holder : Root) (home : Homes) (ss : List (StepR String))
      (h result : Held) (ds : List Place) (prior : before old)
      (read : st.root? old.holder = some h) (ops : Operands st h ss result ds)
      (written : next.root? holder = some result) (keep : KeepsRoot st next old.home home old.path.root) :
      Change st next before ⟨holder, home, old.path.extend ss, old.bases ++ ds⟩

theorem Change.backed {before : Request → Prop} {d : Request} (edge : Change st next before d)
    (prior : ∀ old, before old → Backed st old) : Backed next d := by
  cases edge with
  | argument input => exact input.backed
  | opened holder home r o opening read =>
    exact ⟨_, .one ⟨.state o, []⟩, .one ⟨.state o, []⟩, read, rfl, .state r o opening, .nil _, rfl⟩
  | transfer old holder home used read keep =>
    obtain ⟨h, x, y, binding, held, root, walk, keys⟩ := prior old used
    exact ⟨h, x, y, read.trans binding, held, root.keep keep, walk, keys.keep keep⟩
  | form holder home r ss h ds ops written =>
    obtain ⟨y, held, walk, _⟩ := ops.walk (x := .one (Place.binding (home.act r) r)) rfl
    exact ⟨_, _, _, written, held, .localRoot r, walk, ops.keys⟩
  | project old holder home ss h result ds used read ops written keep =>
    obtain ⟨h', x, y, binding, held, root, walk, keys⟩ := prior old used
    cases Option.some.inj (binding.symm.trans read)
    obtain ⟨z, resultHeld, suffix, _⟩ := ops.walk held
    exact ⟨_, x, z, written, resultHeld, root.keep keep, walk.append suffix, by rw [ops.keys]; exact keys.keep keep⟩

end Kernel.ReferenceSelection
