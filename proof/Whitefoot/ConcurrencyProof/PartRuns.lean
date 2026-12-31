module

public import Whitefoot.ConcurrencyProof.CellRuns
public import Whitefoot.ConcurrencyProof.VariedParts
public import Whitefoot.ConcurrencyProof.MemberJoin

/-! # Comparing one member at several starts

The actual machine supplies the steps to classify. Its selected slot can be
vacant, so the typed starts are indexed separately. No induction enumerates
the keys of an array. The domain belongs to this comparison. -/

@[expose] public section


namespace Kernel.Varied

variable {P C I J : Type}

/-- One change at a position in a family of runs. The old value is required
in every run for an operation, including the actual run. -/
inductive Change (T : Owned → Prop) : Family → (I → Option Held) → (I → Option Held) → Prop where
  | same {f a} : Change T f a a
  | mark {v a} : Change T (.mark v) a (fun _ => some (.owned v))
  | add {e op a b} (d : Owned) : T d →
      (∀ i, ∃ u, a i = some (.owned u) ∧ b i = some (.owned (op u d))) →
      Change T (.op e op) a b

namespace Change

variable {T : Owned → Prop} {f : Family} {a b : I → Option Held}

theorem vacant {i : I} {e op} (step : Change T (.op e op) a b) (empty : a i = none) : b = a := by
  cases step with
  | same => rfl
  | add d _ each =>
    obtain ⟨_, old, _⟩ := each i
    exact absurd (empty.symm.trans old) (by simp)

theorem advance (step : Change T f a b) (laws : f.Lawful T) (idx : J → I)
    {start : J → Option Held} (prior : Shared T f start (a ∘ idx)) :
    Shared T f start (b ∘ idx) := by
  cases step with
  | same => exact prior
  | mark => exact Or.inl fun _ => rfl
  | @add e op a b d td each =>
    obtain ⟨c, tc, all⟩ := prior
    have law : (AccRow.mk op e).Lawful T := laws
    refine ⟨op c d, law.2.1 _ _ tc td, fun j => ?_⟩
    obtain ⟨u, tu, init, now⟩ := all j
    obtain ⟨w, old, last⟩ := each (idx j)
    have eq := Held.owned.inj (Option.some.inj (old.symm.trans now))
    refine ⟨u, tu, init, ?_⟩
    change b (idx j) = _
    rw [last, eq]
    exact congrArg (fun v => some (Held.owned v)) (law.2.2.1 u c d tu tc td)

end Change

theorem shared_start {T : Owned → Prop} {f : Family} (law : f.Lawful T)
    (a : J → Option Held) (ok : ∀ j, f.Starts T (a j)) : Shared T f a a := by
  cases f with
  | mark => exact Or.inr fun _ => rfl
  | op e op =>
    have h : (AccRow.mk op e).Lawful T := law
    refine ⟨e, h.1, fun j => ?_⟩
    have start := ok j
    cases val : a j with
    | none => rw [val] at start; contradiction
    | some w =>
      cases w with
      | owned u =>
        rw [val] at start
        have tu : T u := start
        have unit : op u e = u := (h.2.2.2.1 u e tu h.1).trans (h.2.2.2.2 u tu)
        exact ⟨u, tu, rfl, by rw [unit]⟩
      | _ => rw [val] at start; contradiction

theorem shared_leaves {T : Owned → Prop} {f : Family} {a b : J → Option Held}
    (shared : Shared T f a b) (i j : J) : f.Leaves T (a i) (a j) (b i) (b j) := by
  cases f with
  | mark v =>
    rcases shared with marked | same
    · exact Or.inl ⟨marked i, marked j⟩
    · exact Or.inr ⟨same i, same j⟩
  | op e op =>
    obtain ⟨d, td, all⟩ := shared
    obtain ⟨u, _, left, out⟩ := all i
    obtain ⟨v, _, right, out'⟩ := all j
    rw [left, right]
    exact ⟨d, td, out, out'⟩

/-- Positions and their domains at one launch. -/
structure PartsAt where
  listed : CellPart → Prop
  addr : CellPart → Place
  values : CellPart → Owned → Prop

def orderedAt (x : CellPart) (T : Owned → Prop) : PartsAt :=
  ⟨(· = x), CellPart.cell, fun _ => T⟩

def copiesAt (cells : List Cell) (y : StrandId) (T : CellPart → Owned → Prop) : PartsAt :=
  ⟨(·.In cells), fun x => x.copy (y, 0), T⟩

def PartsAt.read (D : PartsAt) (x : CellPart) (n : I → Machine P) (i : I) : Option Held :=
  (n i).store.get? (D.addr x)

/-- The typed runs share a contribution. An absent operation slot in the
actual run stays absent, and every start then retains its exact value. -/
structure Progress (D : PartsAt) (idx : J → I) (base : I) (start n : I → Machine P) : Prop where
  shared : ∀ x, D.listed x →
    Shared (D.values x) x.family (D.read x start ∘ idx) (D.read x n ∘ idx)
  empty : ∀ x, D.listed x → ∀ e op, x.family = .op e op → D.read x start base = none →
    D.read x n = D.read x start

variable {D : PartsAt} {idx : J → I} {base : I} {start n n' : I → Machine P}

theorem Progress.next (prev : Progress D idx base start n)
    (laws : ∀ x, D.listed x → x.family.Lawful (D.values x))
    (step : ∀ x, D.listed x → Change (D.values x) x.family (D.read x n) (D.read x n')) :
    Progress D idx base start n' := by
  refine ⟨fun x hx => (step x hx).advance (laws x hx) idx (prev.shared x hx), ?_⟩
  intro x hx e op fam vacant
  have same := prev.empty x hx e op fam vacant
  have move := step x hx
  rw [fam] at move
  exact (move.vacant ((congrFun same base).trans vacant)).trans same

theorem Progress.leaves (h : Progress D idx base start n) (x : CellPart) (hx : D.listed x) (i j : J) :
    x.family.Leaves (D.values x) (D.read x start (idx i)) (D.read x start (idx j))
      (D.read x n (idx i)) (D.read x n (idx j)) :=
  shared_leaves (h.shared x hx) i j

/-- The step classification supplies a single update at each position.
It need not track a cumulative contribution or know which start will run.
The relation R can include temporary bindings pending release. -/
theorem follow_parts [Code C P] {c : C} {env : Env} {s : StrandId}
    {inside : Machine P → Prop} {R : Machine P → (I → Machine P) → Prop}
    (laws : ∀ x, D.listed x → x.family.Lawful (D.values x))
    (typed : ∀ x, D.listed x → ∀ j, x.family.Starts (D.values x) (D.read x start (idx j)))
    (strands : ∀ x y : Machine P, y.strands = x.strands → inside x → inside y)
    (free : ∀ x, StepsAlone c env s inside (start base) x → inside x →
      (∀ why, stepStrand c env x s ≠ .stop (.stuck why)) ∧
      ∀ st o hd seen next, x.strand? s = some st → st.mode ≠ .atomic o hd seen next)
    (alike : ∀ x k, R x k → ∀ i, k i = { x with store := (k i).store })
    (commits : ∀ x k es, R x k → R (commit x es) fun i => Kernel.commit (k i) es)
    (step : ∀ x x' k es, StepsAlone c env s inside (start base) x → inside x →
      R x k → k base = x → stepStrand c env x s = .next x' es →
      ∃ k' : I → Machine P, (∀ i, stepStrand c env (k i) s = .next (k' i) es) ∧ R x' k' ∧
        ∀ p, D.listed p → Change (D.values p) p.family (D.read p k) (D.read p k'))
    (begin : R (start base) start) (j : J) {u : Machine P}
    (run : StepsAlone c env s inside (start (idx j)) u) :
    ∃ out : I → Machine P, (∀ i, StepsAlone c env s inside (start i) (out i)) ∧
      out (idx j) = u ∧ R (out base) out ∧ Progress D idx base start out := by
  have init : Progress D idx base start start :=
    ⟨fun x hx => shared_start (laws x hx) _ (typed x hx), fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨m, out, _, runs, atJ, atBase, rel, progress⟩ :=
    follow (T := fun x k => R x k ∧ Progress D idx base start k) strands free
      (fun x k h => alike x k h.1)
      (fun x k es h => ⟨commits x k es h.1, ⟨h.2.shared, h.2.empty⟩⟩)
      (fun x x' k es path here h eq raw => by
        obtain ⟨k', steps, rel, moves⟩ := step x x' k es path here h.1 eq raw
        exact ⟨k', steps, rel, h.2.next laws moves⟩)
      (.refl _) ⟨begin, init⟩ (base := base) rfl (idx j) rfl run
  exact ⟨out, runs, atJ, atBase.symm ▸ rel, progress⟩

/-- A member that returns in its first step. Its caller is outside the
comparison even when a subsequent step of that caller would be stuck. -/
theorem single [Code C P] {c : C} {env : Env} {s : StrandId} {inside : Machine P → Prop}
    (laws : ∀ x, D.listed x → x.family.Lawful (D.values x))
    (typed : ∀ x, D.listed x → ∀ j, x.family.Starts (D.values x) (D.read x start (idx j)))
    (strands : ∀ x y : Machine P, y.strands = x.strands → inside x → inside y)
    (here : inside (start base))
    (common : ∀ i, start i = { start base with store := (start i).store })
    (unguarded : ∀ st o hd seen next, (start base).strand? s = some st → st.mode ≠ .atomic o hd seen next)
    {es : List Effect} (raw : ∀ i, stepStrand c env (start i) s = .next (n i) es)
    (after : ∀ i, n i = { n base with store := (n i).store })
    (done : ¬ inside (n base))
    (moves : ∀ x, D.listed x → Change (D.values x) x.family (D.read x start) (D.read x n))
    (j : J) (turn : stepInTurn env (start (idx j)) s es = true) :
    (∀ i, stepBy c env (start i) s = some (commit (n i) es)) ∧ Progress D idx base start n := by
  have steps (i : I) : stepBy c env (start i) s = some (commit (n i) es) := by
    have allowed : stepInTurn env (start i) s es = true := by
      rw [common (idx j)] at turn
      rw [common i]
      exact turn
    simp only [stepBy, raw, allowed, ↓reduceIte]
  have outside : ¬ inside (commit (n base) es) := fun h => done (strands (commit (n base) es) _ rfl h)
  have first : ∀ x, StepsAlone c env s inside (start base) x → inside x → x = start base := by
    intro x path active
    cases path with
    | refl => rfl
    | step _ mid _ _ taken rest =>
      have eq := Option.some.inj (taken.symm.trans (steps base))
      subst mid
      cases rest with
      | refl => exact absurd active outside
      | step _ _ _ yes => exact absurd yes outside
  let R := fun (x : Machine P) (k : I → Machine P) =>
    (∀ i, k i = { x with store := (k i).store }) ∧
    (inside x → ∀ i, (k i).store = (start i).store) ∧ (¬ inside x → ∀ i, (k i).store = (n i).store)
  have run : StepsAlone c env s inside (start (idx j)) (commit (n (idx j)) es) :=
    .step _ _ _ (strands _ _ (by rw [common (idx j)]) here) (steps _) (.refl _)
  have free : ∀ x, StepsAlone c env s inside (start base) x → inside x →
      (∀ why, stepStrand c env x s ≠ .stop (.stuck why)) ∧
      ∀ st o hd seen next, x.strand? s = some st → st.mode ≠ .atomic o hd seen next := by
    intro x path active
    rw [first x path active]
    refine ⟨?_, unguarded⟩
    intro why eq
    rw [raw] at eq
    cases eq
  have keep : ∀ x k eff, R x k → R (commit x eff) fun i => commit (k i) eff := by
    intro x k eff h
    refine ⟨fun i => ?_, fun active => h.2.1 (strands (commit x eff) x rfl active),
      fun inactive => h.2.2 (fun hx => inactive (strands x (commit x eff) rfl hx))⟩
    have e := congrArg (fun m => commit m eff) (h.1 i)
    exact e
  obtain ⟨out, _, eq, rel, prog⟩ := follow_parts (R := R) laws typed strands free (fun _ _ h => h.1)
    keep (fun x x' k effects path active h _ action => by
      have same : k = start := by
        funext i
        exact (h.1 i).trans (by rw [first x path active, h.2.1 active i]; exact (common i).symm)
      subst k
      rw [first x path active, raw] at action
      cases action
      exact ⟨n, raw, ⟨after, fun active => absurd active done, fun _ _ => rfl⟩, moves⟩)
    ⟨common, fun _ _ => rfl, fun off => absurd here off⟩ j run
  have finished : ¬ inside (out base) := by
    intro active
    have other : inside (out (idx j)) := strands _ _ (by rw [rel.1 (idx j)]) active
    rw [eq] at other
    exact done (strands _ _ (by rw [after (idx j)]; rfl) other)
  have reads (x : CellPart) : D.read x out = D.read x n := by
    funext i
    unfold PartsAt.read
    rw [rel.2.2 finished i]
  refine ⟨steps, ⟨fun x hx => ?_, fun x hx e op fam empty => ?_⟩⟩
  · rw [← reads]; exact prog.shared x hx
  · rw [← reads]; exact prog.empty x hx e op fam empty

/-- Apply a contribution to the next segment without omitting absent marks. -/
theorem Progress.link (h : Progress D idx base start n) (x : CellPart) (hx : D.listed x) (i j : J)
    (initial : D.read x start (idx i) = x.family.initialCopy)
    {rest : List (Option Held)} {last : Option Held}
    (tail : x.family.CopyChain (D.values x) rest (D.read x n (idx j)) last) :
    x.family.CopyChain (D.values x) (D.read x n (idx i) :: rest) (D.read x start (idx j)) last := by
  have first := h.leaves x hx i j
  rw [initial] at first
  exact ⟨_, first, tail⟩

/-- The boundaries and the uses are supplied by the join comparison. -/
theorem segment_value [Code C P] {c : C} {env : Env} {T : CellDomain}
    {m a u next : Machine P} {s : StrandId} {st t : Strand P} {b : MemberSite P} {ids : List StrandId}
    (segments : JoinSegments c env T m s st b ids a u) (joined : JoinReduced c env T m s st b ids next t)
    (x : CellPart) (used : b.Uses c env x)
    (initial : m.store.get? (st.reached x.cell) = a.store.get? (st.reached x.cell)) :
    next.store.get? (st.reached x.cell) = u.store.get? (st.reached x.cell) := by
  apply joined.endpoint x used
  rw [initial]
  exact segments.chain x used

end Kernel.Varied
