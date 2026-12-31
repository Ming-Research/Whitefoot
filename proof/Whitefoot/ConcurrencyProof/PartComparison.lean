module

public import Whitefoot.ConcurrencyProof.PartRows

/-! # The ordered and isolated uses of the same member comparison

The caller supplies the relation on live temporaries and control, and checks
each step on a prefix of the actual member. The two alternatives only have
to supply initial values. The ordered member need not have an initial value
at an unused array slot.
-/

@[expose] public section


namespace Kernel.Varied

variable {C P : Type} [Code C P] {c : C} {env : Env} {y : StrandId}
  {inside : Machine P → Prop} {D : PartsAt}

abbrev StartsAt (P : Type) := Option Bool → Machine P

/-- Index none is the actual execution. Neither replacement supplies the
prefix facts. In particular a prefix never has to cross the return. -/
structure Comparison (c : C) (env : Env) (y : StrandId) (inside : Machine P → Prop)
    (D : PartsAt) (start : StartsAt P) where
  holds : Machine P → StartsAt P → Prop
  laws : ∀ x, D.listed x → x.family.Lawful (D.values x)
  strands : ∀ x z : Machine P, z.strands = x.strands → inside x → inside z
  free : ∀ x, StepsAlone c env y inside (start none) x → inside x →
    (∀ why, stepStrand c env x y ≠ .stop (.stuck why)) ∧
    ∀ st o hd seen next, x.strand? y = some st → st.mode ≠ .atomic o hd seen next
  alike : ∀ x k, holds x k → ∀ i, k i = { x with store := (k i).store }
  commits : ∀ x k es, holds x k → holds (commit x es) fun i => commit (k i) es
  step : ∀ x x' k es, StepsAlone c env y inside (start none) x → inside x →
    holds x k → k none = x → stepStrand c env x y = .next x' es →
    ∃ k' : StartsAt P, (∀ i, stepStrand c env (k i) y = .next (k' i) es) ∧ holds x' k' ∧
      ∀ p, D.listed p → Change (D.values p) p.family (D.read p k) (D.read p k')
  beginAt : holds (start none) start

def replace (m : Machine P) (s : Bool → Store) : StartsAt P
  | none => m
  | some j => {m with store := s j}

def inMember (y : StrandId) (rest : List (Frame P)) (m : Machine P) : Prop :=
  ∃ st, m.strand? y = some st ∧ rest.length < st.frames.length

variable {m u : Machine P} {s : Bool → Store}

/-- The two successful puts, including puts into a vacant element, give
the typed starts. Outside the target all temporaries must be gone on return. -/
theorem Comparison.ordered {x : CellPart} {T : Owned → Prop} {rest : List (Frame P)}
    (h : Comparison c env.inOrder y (inMember y rest) (orderedAt x T) (replace m s))
    (outside : ∀ a k, h.holds a k → ¬ inMember y rest a →
      Outside (· = x.cell) (k (some true)).store (k (some false)).store)
    (w : Bool → Option Held) (ok : ∀ j, x.family.Starts T (w j))
    (put : ∀ j, m.store.put x.cell (w j) = some (s j))
    (run : StepsAlone c env.inOrder y (inMember y rest) {m with store := s false} u)
    (back : ∃ st, u.strand? y = some st ∧ st.frames = rest) :
    ∃ v, StepsAlone c env.inOrder y (inMember y rest) {m with store := s true} v ∧
      (∃ st, v.strand? y = some st ∧ st.frames = rest) ∧ v.trace = u.trace ∧
      (∀ q, x.cell.overlaps q = false → v.store.get? q = u.store.get? q) ∧
      x.family.Leaves T (w false) (w true) (u.store.get? x.cell) (v.store.get? x.cell) := by
  have init (j : Bool) : (s j).get? x.cell = w j := StateProof.get?_put_self (put j)
  have typed : ∀ z, (orderedAt x T).listed z → ∀ j : Bool,
      z.family.Starts T ((s j).get? z.cell) := by
    rintro _ rfl j
    rw [init]
    exact ok j
  obtain ⟨k, runs, eq, rel, prog⟩ := follow_parts (idx := some) (base := none)
    (start := replace m s) h.laws typed h.strands h.free h.alike h.commits h.step h.beginAt false run
  subst u
  obtain ⟨st, present, returned⟩ := back
  have all (i : Option Bool) : (k i).strand? y = some st := by
    rw [h.alike _ _ rel (some false)] at present
    rw [h.alike _ _ rel i]
    exact present
  have done : ¬ inMember y rest (k none) := by
    rintro ⟨other, atY, longer⟩
    cases Option.some.inj (atY.symm.trans (all none))
    rw [returned] at longer
    exact (Nat.lt_irrefl _) longer
  refine ⟨_, runs (some true), ⟨st, all _, returned⟩, ?_, ?_, ?_⟩
  · rw [h.alike _ _ rel (some true), h.alike _ _ rel (some false)]
  · exact fun _ apart => (outside _ _ rel done).lookup (fun _ hit => hit.symm ▸ apart)
  · rw [← init false, ← init true]
    exact prog.leaves x rfl false true

def external (y : StrandId) (p : Place) : Prop :=
  ∀ a n, p.root = .binding a n → ¬ y <+: a.1

/-- Every prefix, including the one in which the member returns. Copy
access coverage and absence of atomic endings are separate source facts. -/
theorem Comparison.solo {cells : List Cell} {T : CellPart → Owned → Prop}
    (h : Comparison c env.solo y (fun _ => True) (copiesAt cells y T) (replace m s))
    (outside : ∀ a k, h.holds a k → (k (some true)).store.acts = (k (some false)).store.acts ∧
      ∀ p, external y p → (k (some true)).store.get? p = (k (some false)).store.get? p)
    (ok : ∀ x : CellPart, x.In cells → ∀ j, x.family.Starts (T x) ((s j).get? (x.copy (y, 0))))
    (run : StepsAlone c env.solo y (fun _ => True) {m with store := s false} u) :
    ∃ v, StepsAlone c env.solo y (fun _ => True) {m with store := s true} v ∧
      v = {u with store := v.store} ∧ v.store.acts = u.store.acts ∧
      (∀ p, external y p → v.store.get? p = u.store.get? p) ∧
      ∀ x : CellPart, x.In cells →
        let p := x.copy (y, 0)
        x.family.Leaves (T x) ((s false).get? p) ((s true).get? p) (u.store.get? p) (v.store.get? p) := by
  obtain ⟨k, runs, eq, rel, prog⟩ := follow_parts (idx := some) (base := none)
    (start := replace m s) h.laws ok h.strands h.free h.alike h.commits h.step h.beginAt false run
  subst u
  obtain ⟨acts, same⟩ := outside _ _ rel
  refine ⟨_, runs (some true), ?_, acts, same, fun x hx => prog.leaves x hx false true⟩
  rw [h.alike _ _ rel (some true), h.alike _ _ rel (some false)]

end Kernel.Varied
