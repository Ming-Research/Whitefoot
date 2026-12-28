import Whitefoot.DescribeProof.Forms.Walks

/-!
# Cuts between the arguments of a row (#2122)

Each cut remembers the continuation of the actual call or start.
It advances by a completed operand, with exactly the store and records
the operand gave. A stopped operand therefore admits no later cut.
-/

namespace Kernel.FormsProof

variable {P : Type} {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
  {names : List (String × String)} {fuel : Nat} {start : Row P} {initial : Store}
  {args : List (String × Tree)} {k : List (String × Held) → Row P}
  {u : Store} {acc : List RowEvent}

abbrev ArgumentTail (k : List (String × Held) → Row P) (name : String) (h : Held) :=
  fun rest => k ((name, h) :: rest)

/-- A cut after some initial arguments, retaining their values in the
continuation. Keep the initial list so that an ownership event can
identify the argument by its position. -/
inductive ArgumentCut (r : StrandReach) (prm : RowParams) (src : Source) (act : ActId)
    (names : List (String × String)) (fuel : Nat) (args : List (String × Tree))
    (k : List (String × Held) → Row P) (u : Store) (acc : List RowEvent) :
    List (String × Tree) → (List (String × Held) → Row P) → Store → List RowEvent → Prop where
  | first : ArgumentCut r prm src act names fuel args k u acc args k u acc
  | next {a rest fin t evs t' more h} :
      ArgumentCut r prm src act names fuel args k u acc (a :: rest) fin t evs →
      Walks (Q := P) r t (withAtom prm src act names fuel a.2) (.gives t' more h) →
      ArgumentCut r prm src act names fuel args k u acc rest (ArgumentTail fin a.1 h) t' (evs ++ more)

variable {rest : List (String × Tree)} {fin : List (String × Held) → Row P}
  {t : Store} {evs : List RowEvent}

theorem ArgumentCut.prefix
    (cut : ArgumentCut r prm src act names fuel args k u acc rest fin t evs)
    (path : RowPrefix r start initial (withArgs prm src act names fuel args k) u acc) :
    RowPrefix r start initial (withArgs prm src act names fuel rest fin) t evs := by
  induction cut with
  | first => exact path
  | @next a rest fin t evs t' more h _ walk ih =>
    obtain ⟨last, actual, pass⟩ := ends_atom (P := P) (r := r) prm src act names fuel a.2 t
    obtain rfl := Walks.unique actual walk
    exact prefix_after ih (pass fun x =>
      withArgs prm src act names fuel rest (ArgumentTail fin a.1 x))

theorem ArgumentCut.remaining
    (cut : ArgumentCut r prm src act names fuel args k u acc rest fin t evs) :
    ∃ before, args = before ++ rest := by
  induction cut with
  | first => exact ⟨[], rfl⟩
  | @next a _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨before, eq⟩ := ih
    exact ⟨before ++ [a], by rw [List.append_assoc]; exact eq⟩

/-- Test a direct borrow only at the cut immediately following its
evaluation. No later continuation has to finish. -/
def PrefixBorrows (r : StrandReach) (prm : RowParams) (src : Source) (act : ActId)
    (names : List (String × String)) (fuel : Nat) (args : List (String × Tree))
    (k : List (String × Held) → Row P) (u : Store) (acc : List RowEvent) : Prop :=
  ∀ {a rest fin t evs}, ArgumentCut r prm src act names fuel args k u acc (a :: rest) fin t evs →
    borrowedOutright (atomExpr a.2) ≠ none → ∀ {t' more p keys},
    Walks (Q := P) r t (withAtom prm src act names fuel a.2) (.gives t' more (.ref p keys)) →
    t'.placeExists p = true

/-- Transport presence from the actual row to a walk that still holds
the update target. Replay only completed arguments. Each replay starts
at a cut of the actual row, with the same continuation and records. -/
theorem PrefixBorrows.transfer {other : Store}
    (present : PrefixBorrows r prm src act names fuel args k u acc)
    (same : Store → Store → Prop) (initially : same other u)
    (places : ∀ {s t}, same s t → ∀ p, t.placeExists p = true → s.placeExists p = true)
    (replay : ∀ {a rest fin t evs s},
      ArgumentCut r prm src act names fuel args k u acc (a :: rest) fin t evs →
      same s t → ∀ {s' more h},
      Walks (Q := P) r s (withAtom prm src act names fuel a.2) (.gives s' more h) →
      ∃ t', Walks (Q := P) r t (withAtom prm src act names fuel a.2) (.gives t' more h) ∧
        same s' t') :
    PrefixBorrows r prm src act names fuel args k other acc := by
  have align {left cont s events}
      (cut : ArgumentCut r prm src act names fuel args k other acc left cont s events) :
      ∃ t, ArgumentCut r prm src act names fuel args k u acc left cont t events ∧ same s t := by
    induction cut with
    | first => exact ⟨u, .first, initially⟩
    | next _ walk ih =>
      obtain ⟨_, actual, before⟩ := ih
      obtain ⟨_, step, after⟩ := replay actual before walk
      exact ⟨_, .next actual step, after⟩
  intro a rest fin s events cut direct s' more p keys walk
  obtain ⟨_, actual, before⟩ := align cut
  obtain ⟨_, step, after⟩ := replay actual before walk
  exact places after p (present actual direct step)

/-- The induction principle for a list of operand walks. The predicate
can be instantiated by the call proof's recursive presence condition. -/
theorem prefix_present (present : PrefixBorrows r prm src act names fuel args k u acc)
    (goal : List Tree → Store → Prop) (nil : ∀ s, goal [] s)
    (cons : ∀ a ns s,
      (borrowedOutright (atomExpr a) ≠ none → ∀ t' more p keys,
        Walks (Q := P) r s (withAtom prm src act names fuel a) (.gives t' more (.ref p keys)) →
          t'.placeExists p = true) →
      (∀ t' more h, Walks (Q := P) r s (withAtom prm src act names fuel a) (.gives t' more h) → goal ns t') →
      goal (a :: ns) s) :
    goal (args.map (·.2)) u := by
  suffices ∀ rest fin t evs, ArgumentCut r prm src act names fuel args k u acc rest fin t evs →
      goal (rest.map (·.2)) t from this _ _ _ _ .first
  intro rest
  induction rest with
  | nil => exact fun _ t _ _ => nil t
  | cons a rest ih =>
    intro fin t evs cut
    exact cons a.2 _ t (fun borrow _ _ _ _ walk => present cut borrow walk)
      fun _ _ _ walk => ih _ _ _ (.next cut walk)

end Kernel.FormsProof
