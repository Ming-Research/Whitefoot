module

public import Whitefoot.PlaceWalk
public import Whitefoot.OwnProofs.RowSteps

/-!
# The accesses of a row, each with the store it is made in (GRAM-13, EXEC-2)

`Seen` follows the reads a row begins with, which leave the store as it is. The
row of a statement also consumes, writes and claims. `Runs` follows all its
accesses, each under the name the row gives the place (`Act`). `N` finds the
storage of a name and `V` the value a write leaves, so the row of a member is
followed in the names of its source (`Runs.member`). A row that an execution ran
is followed to its control (`exec_runs`), and what is left of it after any part
is too (`Ends.rest`).
-/

@[expose] public section


namespace Kernel.RowRuns

open PlaceWalk (Goes Seen)

variable {Q : Type} {N : Place → Place} {V : Held → Held}

/-- One access of a row: whether it writes, the place the row names and the
store before it. -/
structure Act where
  writes : Bool
  place : Place
  store : Store

/-- What the machine records of an access: whether it writes and the storage. -/
def Act.seen (N : Place → Place) (x : Act) : Bool × Place := (x.writes, N x.place)

/-- From one row and store to another after the accesses `l`. -/
inductive Runs (N : Place → Place) (V : Held → Held) : Row Q → Store → List Act → Row Q → Store → Prop
  | refl (r : Row Q) (s : Store) : Runs N V r s [] r s
  | read {p : Place} {k : Held → Row Q} {s t : Store} {h : Held} {l : List Act} {r : Row Q}
      (got : s.get? (N p) = some h) (rest : Runs N V (k h) s l r t) :
      Runs N V (.read p k) s (⟨false, p, s⟩ :: l) r t
  | consume {p : Place} {k : Held → Row Q} {mark : Bool} {s u t : Store} {h : Held} {l : List Act} {r : Row Q}
      (got : s.get? (N p) = some h) (put : s.put (N p) none = some u) (rest : Runs N V (k h) u l r t) :
      Runs N V (.consume p k mark) s (⟨true, p, s⟩ :: l) r t
  | write {p : Place} {v : Held} {next : Row Q} {s u t : Store} {l : List Act} {r : Row Q}
      (put : s.put (N p) (some (V v)) = some u) (rest : Runs N V next u l r t) :
      Runs N V (.write p v next) s (⟨true, p, s⟩ :: l) r t
  | claim {p : Place} {update : Held → Option Held} {k : Held → Row Q} {s u t : Store} {h : Held} {l : List Act}
      {r : Row Q} (got : s.get? (N p) = some h)
      (put : (match update h with | none => some s | some v => s.put (N p) (some (V v))) = some u)
      (rest : Runs N V (k h) u l r t) : Runs N V (.claim p update k) s (⟨true, p, s⟩ :: l) r t

/-- The row goes on to its control. -/
def Ends (N : Place → Place) (V : Held → Held) (row : Row Q) (s : Store) : Prop :=
  ∃ l c t, Runs N V row s l (.finish c) t

theorem Runs.trans {a b r : Row Q} {s u t : Store} {l m : List Act} (x : Runs N V a s l b u)
    (y : Runs N V b u m r t) : Runs N V a s (l ++ m) r t := by
  induction x with
  | refl => exact y
  | read got _ ih => exact .read got (ih y)
  | consume got put _ ih => exact .consume got put (ih y)
  | write put _ ih => exact .write put (ih y)
  | claim got put _ ih => exact .claim got put (ih y)

theorem Ends.stop {why : String} {s : Store} {P : Prop} (h : Ends N V (.outside why : Row Q) s) : P := by
  obtain ⟨_, _, _, run⟩ := h
  cases run

/-- What is left of a row after some of its accesses goes on to the same
control. -/
theorem Ends.rest {a b : Row Q} {s u : Store} {l : List Act} (h : Ends N V a s) (run : Runs N V a s l b u) :
    Ends N V b u := by
  induction run with
  | refl => exact h
  | read got _ ih =>
    obtain ⟨_, _, _, run⟩ := h
    cases run with
    | read got' rest =>
      cases got.symm.trans got'
      exact ih ⟨_, _, _, rest⟩
  | consume got put _ ih =>
    obtain ⟨_, _, _, run⟩ := h
    cases run with
    | consume got' put' rest =>
      cases got.symm.trans got'
      cases put.symm.trans put'
      exact ih ⟨_, _, _, rest⟩
  | write put _ ih =>
    obtain ⟨_, _, _, run⟩ := h
    cases run with
    | write put' rest =>
      cases put.symm.trans put'
      exact ih ⟨_, _, _, rest⟩
  | claim got put _ ih =>
    obtain ⟨_, _, _, run⟩ := h
    cases run with
    | claim got' put' rest =>
      cases got.symm.trans got'
      cases put.symm.trans put'
      exact ih ⟨_, _, _, rest⟩

/-- The accesses of the whole row are those of a part and those of what is
left. -/
theorem Runs.split {a b : Row Q} {s u t : Store} {l m : List Act} {c : Control Q}
    (run : Runs N V a s l b u) (all : Runs N V a s m (.finish c) t) :
    ∃ rest, m = l ++ rest ∧ Runs N V b u rest (.finish c) t := by
  induction run generalizing m with
  | refl => exact ⟨m, rfl, all⟩
  | read got _ ih =>
    cases all with
    | read got' rest =>
      cases got.symm.trans got'
      obtain ⟨more, rfl, left⟩ := ih rest
      exact ⟨more, rfl, left⟩
  | consume got put _ ih =>
    cases all with
    | consume got' put' rest =>
      cases got.symm.trans got'
      cases put.symm.trans put'
      obtain ⟨more, rfl, left⟩ := ih rest
      exact ⟨more, rfl, left⟩
  | write put _ ih =>
    cases all with
    | write put' rest =>
      cases put.symm.trans put'
      obtain ⟨more, rfl, left⟩ := ih rest
      exact ⟨more, rfl, left⟩
  | claim got put _ ih =>
    cases all with
    | claim got' put' rest =>
      cases got.symm.trans got'
      cases put.symm.trans put'
      obtain ⟨more, rfl, left⟩ := ih rest
      exact ⟨more, rfl, left⟩

/-! ## The reads a row begins with -/

theorem Ends.goes {row : Row Q} {s : Store} (h : Ends N V row s) : Goes (fun p => s.get? (N p)) row := by
  induction row generalizing s with
  | read p k ih =>
    obtain ⟨_, _, _, run⟩ := h
    cases run with
    | read got rest => exact ⟨_, got, ih _ ⟨_, _, _, rest⟩⟩
  | outside => exact h.stop
  | consume | write | claim | finish => trivial

theorem seen_runs {a b : Row Q} {s : Store} {ps : List Place} (seen : Seen (fun p => s.get? (N p)) a ps b) :
    Runs N V a s (ps.map fun p => ⟨false, p, s⟩) b s := by
  induction seen with
  | refl => exact .refl _ _
  | read got _ ih => exact .read got ih

/-! ## The row of a member -/

/-- A member's row makes the accesses of its source's, each where the member
finds it. Comparing before redirection identifies the cell, and comparing
after redirection identifies its physical copy. -/
theorem Runs.member {w : MemberAt} {own : ActId} {row : Row SourcePt} {s t : Store} {l : List Act}
    {c : Control SourcePt} (run : Runs N id (w.row own row) s l (.finish c) t) :
    ∃ m d, Runs (fun p => N (w.place own p)) (w.held own) row s m (.finish d) t ∧
      w.row own (.finish d) = .finish c ∧
      ∀ F : Place → Place, l.map (Act.seen F) = m.map (Act.seen fun p => F (w.place own p)) := by
  induction row generalizing s l with
  | read p k ih =>
    dsimp only [MemberAt.row] at run
    cases run with
    | read got rest =>
      obtain ⟨m, d, run, is, same⟩ := ih _ rest
      exact ⟨_, d, .read got run, is, fun F => congrArg (List.cons _) (same F)⟩
  | consume p k mark ih =>
    dsimp only [MemberAt.row] at run
    cases run with
    | consume got put rest =>
      obtain ⟨m, d, run, is, same⟩ := ih _ rest
      exact ⟨_, d, .consume got put run, is, fun F => congrArg (List.cons _) (same F)⟩
  | write p v n ih =>
    dsimp only [MemberAt.row] at run
    cases run with
    | write put rest =>
      obtain ⟨m, d, run, is, same⟩ := ih rest
      exact ⟨_, d, .write put run, is, fun F => congrArg (List.cons _) (same F)⟩
  | claim p u k ih =>
    dsimp only [MemberAt.row] at run
    cases run with
    | claim got put rest =>
      obtain ⟨m, d, run, is, same⟩ := ih _ rest
      refine ⟨_, d, .claim got ?_ run, is, fun F => congrArg (List.cons _) (same F)⟩
      dsimp only at put
      split
      · rename_i eq
        rw [eq] at put
        exact put
      · rename_i eq
        rw [eq] at put
        exact put
  | outside =>
    dsimp only [MemberAt.row] at run
    cases run
  | finish d =>
    cases d with
    | tail =>
      dsimp only [MemberAt.row] at run
      cases run
    | _ =>
      dsimp only [MemberAt.row] at run
      cases run
      exact ⟨[], _, .refl _ _, rfl, fun _ => rfl⟩

/-! ## The row an execution ran -/

theorem write_access (a : Access) (p : Place) (v : Held) : RowEvent.accesses (RowEvent.ofWrite a p v) = [a] := by
  unfold RowEvent.ofWrite
  split <;> rfl

/-- What a row's records say of its accesses. -/
def recorded (evs : List RowEvent) : List (Bool × Place) := (RowEvent.accesses evs).map fun a => (a.writes, a.place)

theorem recorded_append (xs ys : List RowEvent) : recorded (xs ++ ys) = recorded xs ++ recorded ys := by
  unfold recorded
  rw [RowEvent.accesses_append, List.map_append]

/-- **An execution of a row follows it to its control.** -/
theorem exec_runs {r : StrandReach} {row : Row Q} {s t : Store} {acc evs : List RowEvent} {c : Control Q}
    (ran : execRow r row s acc = .ok t evs c) :
    ∃ l, Runs (fun p => p.redirectBy r.redirect) id row s l (.finish c) t ∧
      recorded evs = recorded acc ++ l.map (Act.seen fun p => p.redirectBy r.redirect) := by
  induction row generalizing s acc with
  | read p k ih =>
    rw [execRow] at ran
    dsimp only at ran
    split at ran
    · rename_i h _ got
      obtain ⟨l, run, same⟩ := ih h ran
      refine ⟨_, .read got run, ?_⟩
      rw [same, recorded_append, List.append_assoc]
      rfl
    · cases ran
  | consume p k mark ih =>
    rw [execRow] at ran
    dsimp only at ran
    split at ran
    · rename_i h s' _ got put
      obtain ⟨l, run, same⟩ := ih h ran
      refine ⟨_, .consume got put run, ?_⟩
      rw [same, recorded_append, List.append_assoc]
      rfl
    · cases ran
  | write p v n ih =>
    rw [execRow] at ran
    dsimp only at ran
    split at ran
    · rename_i s' _ put
      obtain ⟨l, run, same⟩ := ih ran
      refine ⟨_, .write put run, ?_⟩
      rw [same, recorded_append, List.append_assoc]
      unfold recorded
      rw [write_access]
      rfl
    · cases ran
  | claim p u k ih =>
    rw [execRow] at ran
    dsimp only at ran
    split at ran
    · rename_i old _ got
      split at ran
      · rename_i none_
        obtain ⟨l, run, same⟩ := ih old ran
        refine ⟨_, .claim got (by rw [none_]) run, ?_⟩
        rw [same, recorded_append, List.append_assoc]
        rfl
      · rename_i new some_
        split at ran
        · rename_i s' put
          obtain ⟨l, run, same⟩ := ih old ran
          refine ⟨_, .claim got (by rw [some_]; exact put) run, ?_⟩
          rw [same, recorded_append, List.append_assoc]
          rfl
        · cases ran
    · cases ran
  | outside => cases ran
  | finish d =>
    rw [execRow] at ran
    cases ran
    exact ⟨[], .refl _ _, (List.append_nil _).symm⟩

#print axioms Ends.rest
#print axioms Runs.member
#print axioms exec_runs

end Kernel.RowRuns
