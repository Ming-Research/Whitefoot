module

public import Whitefoot.DescribeProof.KnownReferents.Holds
public import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# The inputs of an evaluation that keeps fixed references (part L8, #2193)

A read may name a reference itself. A borrow, move or write has to go
through it. Cutting off a measure or a range step preserves this distinction,
since neither step can be the initial dereference. The index and both
endpoints are themselves operands, to which the same rules apply.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

variable {σ : StateSetting} {F : Fixes} {rd : ActReads σ} {A : Tree → Prop} {p b s : Tree}
  {bare : Bool} {steps : List Tree} {run : RunBorrow}

/-- An offset or an endpoint of a step is an operand. -/
def Offsets (A : Tree → Prop) (steps : List Tree) : Prop :=
  ∀ s ∈ steps, ∀ o a rest, s.kids = .leaf o :: a :: rest →
    (a.prod = "atom" → A a) ∧
    ∀ dots hi, rest.find? (·.prod == "range_tail") = some (.node "range_tail" [dots, hi]) → A a ∧ A hi

/-- A place may start with a fixed reference only if the first step is
through it, or the entire use is a bare read. -/
def Starts (F : Fixes) (rd : ActReads σ) (bare : Bool) (x : Tok) (steps : List Tree) : Prop :=
  ∀ r, rd.names.lookup x.text = some r → F.Whole r →
    (bare = true ∧ steps = []) ∨ (steps.take 1).any isReferentStep = true

def PathInput (F : Fixes) (rd : ActReads σ) (A : Tree → Prop) (bare : Bool) (p : Tree) : Prop :=
  ∀ x steps, p.kids = .node "pbase" [.leaf x] :: steps → Starts F rd bare x steps ∧ Offsets A steps

structure Inputs (F : Fixes) (rd : ActReads σ) (A : Tree → Prop) : Prop where
  refers : ∀ r R, rd.referent r = some R → ¬F.Whole R
  place : ∀ r rp, rd.place r = some rp → ¬F.Whole rp.root
  names : ∀ x r, rd.names.lookup x = some r → ∀ y, r ≠ referentName y
  measure : ∀ p b how, rd.measure p = some (b, how) →
    ∃ s, p.kids = b.kids ++ [s] ∧ isReferentStep s = false
  fixed : ∀ r, F.Whole r → rd.fixed r = true
  borrow : ∀ a amp p, A a → a.kids = [.node "borrow_expr" [amp, p]] → PathInput F rd A false p
  move : ∀ a w p, A a → a.kids = [.leaf w, p] → PathInput F rd A false p
  read : ∀ a p, A a → a.kids = [p] → PathInput F rd A true p

theorem measure_base {prm : RowParams} {src : Source} {how : MeasureRead} (h : measured? prm src p = some (b, how)) :
    ∃ s, p.kids = b.kids ++ [s] ∧ isReferentStep s = false := by
  unfold measured? at h
  obtain ⟨⟨base, s⟩, last, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  unfold namedLast? at last
  split at last
  · next l hl =>
    split at last
    · next u v hk =>
      cases last
      obtain ⟨ks, e⟩ := List.getLast?_eq_some_iff.1 hl
      refine ⟨s, ?_, show isReferentStep s = false by rw [isReferentStep, hk]⟩
      rw [Tree.kids, e, List.dropLast_concat]
    · cases last
  · cases last

theorem PathInput.base (h : PathInput F rd A bare p) (eq : p.kids = b.kids ++ [s]) (off : isReferentStep s = false) :
    PathInput F rd A false b := by
  intro x steps kids
  rw [kids, List.cons_append] at eq
  obtain ⟨start, offsets⟩ := h x _ eq
  refine ⟨fun r hr known => .inr ?_, fun t ht => offsets t (List.mem_append_left _ ht)⟩
  rcases start r hr known with ⟨_, none_⟩ | first
  · simp at none_
  · cases steps with
    | nil => simp [off] at first
    | cons _ _ => exact first

/-- The container a page selector is of starts as the place does. -/
theorem PathInput.of_measure {b : Tree} (how : MeasureRead) (h : PathInput F rd A false b) :
    PathInput F rd A false (how.owner b) := by
  cases how with
  | pages path size =>
    simp only [MeasureRead.owner]
    cases paged : pagedOwner? b with
    | none => exact h
    | some owner =>
      obtain ⟨rfl, s, o, f, last, kids, _⟩ := paged_shape paged
      obtain ⟨front, e⟩ := List.getLast?_eq_some_iff.1 last
      refine h.base (s := s) ?_ (by rw [isReferentStep, kids])
      show b.kids = b.kids.dropLast ++ [s]
      rw [e, List.dropLast_concat]
  | _ => exact h

/-- A selection of entries evaluates two places: that of the map, a part of the
whole, and that of the key set. -/
def EntriesInput (F : Fixes) (rd : ActReads σ) (A : Tree → Prop) (m set : Tree) : Prop :=
  PathInput F rd A false m ∧
  ∀ x steps, m.kids = .node "pbase" [.leaf x] :: steps → A (.node "atom" [set])

theorem PathInput.of_entries {key : Tree → Option KeyOffset} {m set : Tree} (h : PathInput F rd A bare p)
    (found : entriesBorrow? key p = some (m, set)) : EntriesInput F rd A m set := by
  unfold entriesBorrow? at found
  obtain ⟨⟨m', s, q⟩, last, found⟩ := Option.bind_eq_some_iff.1 found
  dsimp only at found
  split at found
  · cases found
    unfold placedLast? at last
    split at last
    · next l hl =>
      split at last
      · next o ks c hk =>
        cases last
        obtain ⟨front, e⟩ := List.getLast?_eq_some_iff.1 hl
        have eq : p.kids = (Tree.node p.prod p.kids.dropLast).kids ++ [s] := by
          rw [Tree.kids, e, List.dropLast_concat]
        refine ⟨h.base eq (by rw [isReferentStep, hk]), fun x steps kids => ?_⟩
        rw [kids, List.cons_append] at eq
        exact ((h x _ eq).2 s (List.mem_append_right _ List.mem_cons_self) o _ _ hk).1 rfl
      · cases last
    · cases last
  · cases found

/-- Taking a range retains the base and both endpoint evaluations. The
base must have a name for its acts to be defined. -/
def RunInput (F : Fixes) (rd : ActReads σ) (A : Tree → Prop) (run : RunBorrow) : Prop :=
  PathInput F rd A false run.base ∧
  ∀ x steps, run.base.kids = .node "pbase" [.leaf x] :: steps → A run.lo ∧ A run.hi

theorem PathInput.of_run (h : PathInput F rd A bare p) (found : runBorrow? p = some run) : RunInput F rd A run := by
  have base := RootTypes.run_base found
  unfold runBorrow? at found
  obtain ⟨last, hl, found⟩ := Option.bind_eq_some_iff.1 found
  have eq : p.kids = run.base.kids ++ [last] := by
    obtain ⟨ks, e⟩ := List.getLast?_eq_some_iff.1 hl
    rw [base, Tree.kids, e, List.dropLast_concat]
  split at found
  · next o lo rest hk =>
    obtain ⟨tail, ht, found⟩ := Option.bind_eq_some_iff.1 found
    split at found
    · next dots hi =>
      refine ⟨h.base eq (by rw [isReferentStep, hk]), fun x steps kids => ?_⟩
      rw [kids, List.cons_append] at eq
      have ends := ((h x _ eq).2 last (List.mem_append_right _ List.mem_cons_self) o lo rest hk).2 dots hi ht
      cases found
      exact ends
    · cases found
  · cases found

theorem PathInput.cut {x : Tok} {rest : List Tree} (h : PathInput F rd A bare p)
    (hk : p.kids = .node "pbase" [.leaf x] :: steps)
    (hd : steps.drop (steps.takeWhile fun s => !hasNode s.kids "range_tail").length = s :: rest) :
    PathInput F rd A bare (.node p.prod (p.kids.take ((steps.takeWhile fun s => !hasNode s.kids "range_tail").length + 1)
      ++ [s])) ∧ Offsets A rest := by
  let above := steps.takeWhile fun s => !hasNode s.kids "range_tail"
  have cut : steps = above ++ s :: rest := (RootTypes.cut_first _ _ hd).1
  have take : steps.take above.length = above := (congrArg (List.take above.length) cut).trans (RootTypes.take_own _ _)
  obtain ⟨start, offsets⟩ := h x steps hk
  rw [cut] at start offsets
  refine ⟨fun y ss kids => ?_, fun t ht => offsets t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))⟩
  rw [Tree.kids, hk, List.take_succ_cons, take, List.cons_append] at kids
  cases kids
  refine ⟨fun r hr known => .inr ?_, fun t ht => offsets t ?_⟩
  · rcases start r hr known with ⟨_, none_⟩ | first
    · simp at none_
    · generalize above = pre at first ⊢
      cases pre <;> exact first
  · rcases List.mem_append.1 ht with ht | ht
    · exact List.mem_append_left _ ht
    · exact List.mem_append_right _ (List.mem_cons.2 (.inl (List.mem_singleton.1 ht)))

/-- A place may give a root directly or identify a run's storage by a
reference with a known path. Both ways lead away from reference bindings. A root
it gives with no reference to go through is a binding, not what one refers to. -/
structure PathOutput (F : Fixes) (bare : Bool) (q : PlaceAt) : Prop where
  root : bare = false → ∀ r, q.root = some r → ¬F.Whole r
  place : ∀ rp, q.referent = some rp → ¬F.Whole rp.root
  through : ∀ y, q.through = some y → ∀ r, q.root = some r → ¬F.Whole r
  direct : q.through = none → ∀ r, q.root = some r → ∀ y, r ≠ referentName y

def RunOutput (F : Fixes) (src : RunSource) : Prop :=
  ∀ r path, src.place = some (r, path) → ¬F.Whole r

theorem run_output {q : PlaceAt} {ty : σ.Ty} {src : RunSource} (out : PathOutput F false q)
    (found : runSource rd run q ty = some src) : RunOutput F src := by
  have known : ∀ rp, q.referent.filter (fun r => !r.path.contains (.index "*")) = some rp → ¬F.Whole rp.root :=
    fun rp h => out.place rp (Option.filter_eq_some_iff.1 h).1
  unfold runSource at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  dsimp only at found
  split at found
  · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    cases found
    intro r path h
    obtain ⟨rp, hrp, eq⟩ := Option.map_eq_some_iff.1 h
    cases eq
    exact known rp hrp
  · split at found
    · next r hr =>
      cases found
      intro y path h
      cases h
      exact out.root rfl r hr
    · split at found
      · next rp hrp =>
        cases found
        intro y path h
        cases h
        exact known rp (Option.filter_eq_some_iff.1 hrp).1
      · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        cases found
        intro y path h
        cases h

end Kernel.DescribeProof.KnownReferents
