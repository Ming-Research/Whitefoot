module

public import Whitefoot.ConcurrencyProof.OwedEdges

/-!
# The points a statement's row goes on at

A row of a statement that binds no starting call goes on at points that owe
what the statement does (`Goes`): past the statement, into one of its blocks,
past the loop or the initializer a break, a continue or a delivery leaves, or
at a phase of its own. `Fits` says which phases a statement's point has: a join
point stands at a binding statement of a starting call, and a point at which
the activation is about to return owes nothing [WAIT-3].

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.OwedJoins

open DescribeProof.Formed

variable {body : List Tree} {pos x : SPos} {t : Tree} {phase : Nat}

/-- Where a walk arrives: at a statement, at the first join point of a site,
or at an end of a loop or an atomic statement. -/
def Lands (body : List Tree) (p : SPos × Nat) : Prop :=
  p.2 = 0 ∨ (p.2 = 5 ∧ ∃ t r, stmtAt body p.1 = some t ∧ spawnBinding? t = some r) ∨
    ((p.2 = 1 ∨ p.2 = 3 ∨ p.2 = 7) ∧ ∃ t, stmtAt body p.1 = some t ∧ t.stmt.prod ≠ "let_stmt")

theorem resume_lands : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat) (r : Arrival), b.length % 2 = 0 →
    resumeCore body fuel here b i = some r → Lands body r.1 := by
  intro fuel
  induction fuel with
  | zero => intro here b i r _ h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b i r even h
    rw [resumeCore] at h
    cases block : blockAt body b with
    | none => simp [block] at h
    | some ss =>
      simp only [block] at h
      generalize (if (i == 0 && isLoopBody body b) = true then [Passed.header b.dropLast] else []) = header at h
      generalize header ++ (leadingInvariants (ss.drop i) i).map (fun j => Passed.invariant (b ++ [j])) = passed at h
      have joined : ∀ (keyed : Option Nat) (o : Option Arrival),
          (if here = true then
            match joinsAt body b ss keyed with
            | s :: _ => some ((b ++ [s], 5), header)
            | [] => o
          else o) = some r → (o = some r → Lands body r.1) → Lands body r.1 := by
        intro keyed o h rest
        split at h
        · split at h
          · rename_i s _ joins
            cases h
            obtain ⟨t, y, ck, at', spawn, _⟩ := mem_joinsAt (joins ▸ List.mem_cons_self : s ∈ joinsAt body b ss keyed)
            refine .inr (.inl ⟨rfl, t, _, ?_, spawn⟩)
            show stmtAt body (b ++ [s]) = some t
            rw [stmtAt_snoc b body s even, block, Option.bind_some, at']
          · exact rest h
        · exact rest h
      cases key : firstRunnable (ss.drop i) i with
      | some n =>
        simp only [key] at h
        exact joined (some n) _ h fun eq => by
          cases eq
          exact .inl rfl
      | none =>
        simp only [key] at h
        refine joined none _ h fun h => ?_
        cases last : b.getLast? with
        | none => simp [last] at h
        | some n =>
          simp only [last] at h
          have own : ∀ {p : String} {ph : Nat} {more : List Passed},
              (stmtAt body b.dropLast).map (·.stmt.prod) = some p → p ≠ "let_stmt" → (ph = 1 ∨ ph = 3 ∨ ph = 7) →
                some ((b.dropLast, ph), more) = some r → Lands body r.1 := by
            intro p ph more is other phase eq
            cases eq
            obtain ⟨t, at', prod⟩ := Option.map_eq_some_iff.1 is
            exact .inr (.inr ⟨phase, t, at', by rw [prod]; exact other⟩)
          have above : (resumeCore body fuel true b.dropLast.dropLast (b.dropLast.getLast?.getD 0 + 1)).map
                (fun (t, more) => (t, passed ++ more)) = some r → Lands body r.1 := by
            intro h
            obtain ⟨o, inner, eq⟩ := Option.map_eq_some_iff.1 h
            subst eq
            refine ih true _ _ o ?_ inner
            simp only [List.length_dropLast]
            omega
          split at h
          · rename_i is
            split at h
            · obtain ⟨o, inner, eq⟩ := Option.map_eq_some_iff.1 h
              subst eq
              exact ih true b 0 o even inner
            · exact own is (by decide) (.inl rfl) h
          · rename_i is
            exact own is (by decide) (.inr (.inl rfl)) h
          · rename_i is
            exact own is (by decide) (.inr (.inr rfl)) h
          · exact above h
          · exact above h
          · cases h

/-- The two ways a statement can return through the completion of an
atomic block and reach the whole-activation join at phase 14. -/
def ReturnsAt (t : Tree) : Prop :=
  t.stmt.prod = "return_stmt" ∨ t.stmt.prod = "let_stmt" ∧ hasNode t.stmt.kids "propagate_let_rhs" = true

/-- What the phase of a point at a statement says of it. -/
structure Fits (body : List Tree) (pos : SPos) (phase : Nat) : Prop where
  starts : ∀ t r, stmtAt body pos = some t → spawnBinding? t = some r →
    phase = 0 ∨ phase = afterPartMove ∨ phase = 5 ∨ phase = 6
  joins : phase = 5 ∨ phase = 6 → ∃ t r, stmtAt body pos = some t ∧ spawnBinding? t = some r
  ends : phase = 4 ∨ phase = 9 ∨ phase = 14 → ∀ x, ¬ Owed body pos 0 x
  whole : phase = 14 → startsWhole body = true ∧ ∀ t, stmtAt body pos = some t → ReturnsAt t
  leaves : phase = 12 ∨ phase = 13 → ∀ t, stmtAt body pos = some t →
    t.stmt.prod = "return_stmt" ∨ t.stmt.prod = "let_stmt" → ReturnsAt t ∧ ∀ x, ¬ Owed body pos 0 x
  final : phase = 4 ∨ phase = 9 → ∀ t, stmtAt body pos = some t → ReturnsAt t

/-- A phase that says nothing of its statement but that it binds no starting
call. -/
def Quiet (phase : Nat) : Prop :=
  phase ≠ 4 ∧ phase ≠ 5 ∧ phase ≠ 6 ∧ phase ≠ 9 ∧ phase ≠ 10 ∧ phase ≠ 12 ∧ phase ≠ 13 ∧
    phase ≠ 14 ∧ phase ≠ 16

theorem Fits.quiet (other : ∀ t, stmtAt body pos = some t → spawnBinding? t = none) (quiet : Quiet phase) :
    Fits body pos phase := by
  obtain ⟨h4, h5, h6, h9, h10, h12, h13, h14, _⟩ := quiet
  refine ⟨fun t r at' start => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [other t at'] at start
    cases start
  all_goals omega

theorem Fits.begin (h : phase = 0 ∨ phase = afterPartMove) : Fits body pos phase := by
  have : phase = 0 ∨ phase = 11 := h
  refine ⟨fun t r at' start => h.elim .inl fun h => .inr (.inl h), fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  all_goals omega

theorem Fits.join (at' : stmtAt body pos = some t) {r : String × List Tree} (start : spawnBinding? t = some r)
    (h : phase = 5 ∨ phase = 6) : Fits body pos phase := by
  refine ⟨fun _ _ _ _ => .inr (.inr h), fun _ => ⟨t, r, at', start⟩, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  all_goals omega

/-- Where a walk arrives the phase fits. -/
theorem Lands.fits {p : SPos × Nat} (h : Lands body p) :
    Fits body p.1 p.2 ∧ p.2 ≠ 4 ∧ p.2 ≠ 9 ∧ p.2 ≠ 10 ∧ p.2 ≠ 16 := by
  rcases h with h | ⟨h, t, r, at', start⟩ | ⟨h, t, at', other⟩
  · exact ⟨.begin (.inl h), by omega, by omega, by omega, by omega⟩
  · exact ⟨.join at' start (.inl h), by omega, by omega, by omega, by omega⟩
  · refine ⟨.quiet (fun t' at'' => ?_) ?_, by omega, by omega, by omega, by omega⟩
    · rw [at'] at at''
      cases at''
      exact not_start other
    · unfold Quiet
      omega

/-- A point that owes what the statement at `pos` does, whose phase fits and is
none at which the activation has made its joins. -/
structure Goes (body : List Tree) (pos : SPos) (p : SPos × Nat) : Prop where
  owed : ∀ x, Owed body p.1 p.2 x ↔ Owed body pos 0 x
  fits : Fits body p.1 p.2
  runs : p.2 ≠ 4 ∧ p.2 ≠ 9 ∧ p.2 ≠ 10 ∧ p.2 ≠ 16

theorem statement_even (at' : stmtAt body pos = some t) : pos.dropLast.length % 2 = 0 := (snoc_of_statement at').2

theorem following_lands {a : Arrival} (at' : stmtAt body pos = some t) (h : followingWith body pos = some a) :
    Lands body a.1 := resume_lands _ _ _ _ _ (statement_even at') h

theorem goes_next {a : Arrival} (at' : stmtAt body pos = some t) (other : spawnBinding? t = none)
    (h : followingWith body pos = some a) : Goes body pos a.1 := by
  have lands := (following_lands at' h).fits
  exact ⟨fun x => (following_owed at' h).trans (after_other at' other), lands.1, lands.2⟩

theorem goes_enter {a : Arrival} {k : Nat} (at' : stmtAt body pos = some t) (h : enterWith body pos k = some a) :
    Goes body pos a.1 := by
  have even : (pos ++ [k]).length % 2 = 0 := by
    have := stmtAt_length _ _ _ at'
    simp only [List.length_append, List.length_singleton]
    omega
  have lands := (resume_lands _ _ _ _ _ even h).fits
  exact ⟨fun x => enter_owed at' h, lands.1, lands.2⟩

theorem goes_own (other : ∀ t, stmtAt body pos = some t → spawnBinding? t = none) (quiet : Quiet phase) :
    Goes body pos (pos, phase) :=
  ⟨fun _ => owed_plain quiet.2.1 quiet.2.2.1, .quiet other quiet, quiet.1, quiet.2.2.2.1, quiet.2.2.2.2.1,
    quiet.2.2.2.2.2.2.2.2⟩

/-- At the completion of an atomic statement on a way out of its block. -/
theorem goes_leaving (other : ∀ t, stmtAt body pos = some t → spawnBinding? t = none) (h : phase = 12 ∨ phase = 13)
    (ends : ∀ t, stmtAt body pos = some t → t.stmt.prod = "return_stmt" ∨ t.stmt.prod = "let_stmt" →
      ReturnsAt t ∧ ∀ x, ¬ Owed body pos 0 x) : Goes body pos (pos, phase) := by
  refine ⟨fun _ => owed_plain (by omega) (by omega), ⟨fun t r at' start => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun _ => ends, fun h => ?_⟩, by show phase ≠ 4; omega, by show phase ≠ 9; omega, by show phase ≠ 10; omega,
    by show phase ≠ 16; omega⟩
  · rw [other t at'] at start
    cases start
  all_goals
    have h : (phase = 5 ∨ phase = 6) ∨ (phase = 4 ∨ phase = 9 ∨ phase = 14) ∨ phase = 14 := by
      first
        | exact .inl h
        | exact .inr (.inl h)
        | exact .inr (.inr h)
        | exact .inr (.inl (h.imp_right .inl))
    omega

/-- An edge that stays in the atomic block around its statement, or one of a
break, a continue or a delivery. -/
theorem goes_through {a : Arrival} {from' : Nat} (at' : stmtAt body pos = some t) (other : spawnBinding? t = none)
    (h : Goes body pos a.1) (kind : leavesAtomic body pos a.1.1 a.1.2 = false ∨
      t.stmt.prod ≠ "return_stmt" ∧ t.stmt.prod ≠ "let_stmt") :
    Goes body pos (throughCompletion body pos from' a).1 := by
  unfold throughCompletion
  split
  · rename_i leaves
    have leaves := (Bool.and_eq_true_iff.1 leaves).2
    rcases kind with stays | kind
    · rw [stays] at leaves
      cases leaves
    · refine goes_leaving (fun t' at'' => ?_) (.inl rfl) fun t' at'' is => ?_
      · rw [at'] at at''
        cases at''
        exact other
      · rw [at'] at at''
        cases at''
        exact absurd is (fun is => is.elim kind.1 kind.2)
  · exact h

/-- A binding statement of a call holds no value form. -/
theorem value_not_start {v : Tree} (h : valueForm? t.stmt = some v) : spawnBinding? t = none := by
  cases found : spawnBinding? t with
  | none => rfl
  | some r =>
    exfalso
    unfold spawnBinding? at found
    dsimp only at found
    split at found
    · cases found
    split at found
    · rename_i kids
      simp [valueForm?, kids, Tree.prod] at h
    · cases found

/-- What owes the same as the statement `q` whose loop or initializer the
statement at `pos` leaves goes where `q`'s does. -/
theorem Goes.up {q : SPos} {p : SPos × Nat} (h : Goes body q p)
    (same : ∀ x, Owed body pos 0 x ↔ Owed body q 0 x) : Goes body pos p :=
  ⟨fun x => (h.owed x).trans (same x).symm, h.fits, h.runs⟩

theorem goes_break {q : SPos} {a : Arrival} (at' : stmtAt body pos = some t)
    (prod : t.stmt.prod = "break_stmt" ∨ t.stmt.prod = "continue_stmt")
    (loop : enclosingLoop body pos (labelOf t.stmt.kids) = some q) (h : followingWith body q = some a) :
    Goes body pos a.1 := by
  obtain ⟨_, u, atQ, kind⟩ := enclosingLoop_mem loop
  refine (goes_next atQ (not_start ?_) h).up fun x => loop_owed at' prod loop
  rcases kind with kind | kind <;> rw [kind] <;> decide

theorem goes_continue {q : SPos} {a : Arrival} (at' : stmtAt body pos = some t)
    (prod : t.stmt.prod = "break_stmt" ∨ t.stmt.prod = "continue_stmt")
    (loop : enclosingLoop body pos (labelOf t.stmt.kids) = some q)
    (h : enterWith body q 0 = some a ∨ a.1 = (q, 3)) : Goes body pos a.1 := by
  obtain ⟨_, u, atQ, kind⟩ := enclosingLoop_mem loop
  rcases h with h | h
  · exact (goes_enter atQ h).up fun x => loop_owed at' prod loop
  · rw [h]
    refine (goes_own (fun u' atQ' => ?_) (by unfold Quiet; omega)).up fun x => loop_owed at' prod loop
    rw [atQ] at atQ'
    cases atQ'
    exact not_start (by rcases kind with kind | kind <;> rw [kind] <;> decide)

theorem goes_give {q : SPos} {y : String} {a : Arrival} (at' : stmtAt body pos = some t)
    (prod : t.stmt.prod = "give_stmt") (init : enclosingInit body pos = some (q, y))
    (h : followingWith body q = some a) : Goes body pos a.1 := by
  obtain ⟨_, u, v, atQ, form⟩ := enclosingInit_mem init
  exact (goes_next atQ (value_not_start form) h).up fun x => init_owed at' prod init

end Kernel.OwedJoins
