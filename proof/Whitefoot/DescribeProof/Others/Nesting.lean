module

public import Whitefoot.ConcurrencyProof.SourceTails
public import Whitefoot.DescribeProof.Others.Open

/-!
# No atomic statement of an accepted source holds another

SHARE-2's judgment refuses an atomic statement whose block holds another
(`not_nested`). So the atomic statement around a statement is the innermost one
(`around_only`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the judgments of atomic statements.
-/

@[expose] public section


namespace Kernel.DescribeProof.AtomicPoints

open _root_.Kernel.DescribeProof.Formed

/-- No atomic statement of the body holds another. -/
def Flat (body : List Tree) : Prop := ∀ a b, AtomicAt body a → AtomicAt body b → ¬ Around body a b

private theorem nested_refused {T : TypeTable} {a : AtomicStmt} (h : atomicRejection T a = none) : a.nested = false := by
  unfold atomicRejection at h
  cases first : atomicInWaitingFunction a with
  | some r =>
    rw [first] at h
    cases h
  | none =>
    rw [first] at h
    have share : atomicStatement T a = none := h
    cases deep : a.nested with
    | false => rfl
    | true =>
      exfalso
      simp only [atomicStatement, deep, ↓reduceIte] at share
      repeat' split at share
      all_goals cases share

/-- A block of an atomic statement of an accepted source holds no atomic
statement [SHARE-2]. -/
theorem not_nested {prm : RowParams} {src : Source} {ty : SourceTyping} (accepts : sourceRejections prm src ty = [])
    {f : SourceFn} (hf : f ∈ src.fns) : Flat f.body := by
  intro a b outer inner around
  obtain ⟨s0, at', kind⟩ : ∃ s, stmtAt f.body a = some s ∧ s.stmt.prod = "atomic_stmt" := by
    unfold AtomicAt prodAt at outer
    cases eq : stmtAt f.body a with
    | none => simp [eq] at outer
    | some s => exact ⟨s, rfl, by simpa [eq] using outer⟩
  obtain ⟨t, there⟩ : ∃ t, stmtAt f.body b = some t := by
    unfold AtomicAt prodAt at inner
    cases eq : stmtAt f.body b with
    | none => simp [eq] at inner
    | some t => exact ⟨t, rfl⟩
  have below := SourceTails.inside there (mem_enclosing outer.odd around.2.1 around.2.2) at'
  obtain ⟨v, view, deep⟩ : ∃ v, atomicStmtAt prm src ty f a = some v ∧
      v.nested = ((positionsUnder f.body a).drop 1).any fun q =>
        (stmtAt f.body q).any (·.stmt.prod == "atomic_stmt") := by
    have is : (s0.stmt.prod != "atomic_stmt") = false := by simp [kind]
    unfold atomicStmtAt
    simp only [at', is, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  have no := nested_refused (SourceGuards.atomic_of_accepted accepts hf at' view)
  rw [deep, List.any_eq_false] at no
  exact no b below (atomicAt_iff.2 inner)

variable {body : List Tree}

/-- The atomic statement around a position is the one `atomicAround` finds. -/
theorem Flat.innermost (flat : Flat body) {a pos : SPos} (h : Around body a pos) : atomicAround body pos = some a := by
  obtain ⟨b, found⟩ := around_some h
  have other := around_of found
  rcases Nat.le_total a.length b.length with le | le
  · have pre := List.prefix_of_prefix_length_le h.2.1 other.2.1 le
    by_cases same : a = b
    · rw [same]
      exact found
    · exact absurd ⟨h.1, pre, same⟩ (flat a b h.1 other.1)
  · have pre := List.prefix_of_prefix_length_le other.2.1 h.2.1 le
    by_cases same : b = a
    · rw [← same]
      exact found
    · exact absurd ⟨other.1, pre, same⟩ (flat b a other.1 h.1)

/-- One atomic statement is open at a point. -/
theorem Flat.one (flat : Flat body) {a b pos : SPos} {phase : Nat} (h : Open body a pos phase)
    (other : Open body b pos phase) : a = b := by
  rcases h.2 with h | ⟨rfl, _, at'⟩
  · rcases other.2 with other | ⟨rfl, _, there⟩
    · exact Option.some.inj ((flat.innermost h).symm.trans (flat.innermost other))
    · exact absurd h (flat a b h.1 there)
  · rcases other.2 with other | ⟨rfl, _, _⟩
    · exact absurd other (flat b a other.1 at')
    · rfl

/-- A way out arrives at a statement. -/
theorem wayOut_stands {pos : SPos} {t : Arrival} (h : wayOut body pos = some t) :
    ∃ s, stmtAt body t.1.1 = some s := by
  have loops : ∀ {q : SPos} {label : Option String}, enclosingLoop body pos label = some q →
      Runnable body q ∧ q.length % 2 = 1 := by
    intro q label loop
    obtain ⟨_, u, atQ, kind⟩ := OwedJoins.enclosingLoop_mem loop
    refine ⟨⟨u, atQ, fun eq => ?_⟩, stmtAt_length _ _ _ atQ⟩
    rcases kind with kind | kind <;> rw [eq] at kind <;> exact absurd kind (by decide)
  have stands : ∀ {a : Arrival}, Formed.Good body a → ∃ s, stmtAt body a.1.1 = some s := fun good =>
    good.2.imp fun _ at' => at'.1
  unfold wayOut at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨s, _, h⟩ := h
  dsimp only at h
  split at h
  · obtain ⟨q, loop, h⟩ := Option.bind_eq_some_iff.1 h
    exact stands (following_good (loops loop).1 h)
  · split at h
    · obtain ⟨q, loop, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · cases h
        exact (loops loop).1.imp fun _ at' => at'.1
      · exact stands (enter_good (loops loop).2 h)
    · split at h
      · obtain ⟨⟨q, x⟩, init, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, u, v, atQ, form⟩ := OwedJoins.enclosingInit_mem init
        have run : Runnable body q := ⟨u, atQ, fun eq => by
          have none_ : valueForm? u.stmt = none := by simp [valueForm?, eq]
          rw [none_] at form
          cases form⟩
        exact stands (following_good run h)
      · cases h

/-- A way out of an atomic statement's block arrives where none is open. -/
theorem Flat.out_shut (flat : Flat body) {pos a : SPos} {t : Arrival} (h : wayOut body pos = some t)
    (leaves : leavesAtomic body pos t.1.1 t.1.2 = true) : ¬ Open body a t.1.1 t.1.2 := by
  intro o
  have around := wayOut_open h o
  have stays : leavesAtomic body pos t.1.1 t.1.2 = false := by
    obtain ⟨s, at'⟩ := wayOut_stands h
    exact no_leave (flat.innermost around) at' o
  rw [stays] at leaves
  cases leaves

end Kernel.DescribeProof.AtomicPoints
