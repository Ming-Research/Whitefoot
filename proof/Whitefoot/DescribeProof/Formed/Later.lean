module

public import Whitefoot.DescribeProof.Formed.Arrivals

/-!
# No transfer goes back to a function's first point

A walk that leaves a statement goes on at a later statement of the body, or
inside a statement of the body: never at the first statement that runs, at its
first phase (`Later`). So the state of a function's first point comes from its
entry alone.
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

/-- The arrival is not at the first point of the body. -/
def Later (body : List Tree) (a : Arrival) : Prop :=
  ∀ j, firstRunnable body 0 = some j → a.1 ≠ ([j], 0)

theorem later_phase {body : List Tree} {pos : SPos} {phase : Nat} {passed : List Passed} (ne : phase ≠ 0) :
    Later body ((pos, phase), passed) :=
  fun _ _ same => ne (congrArg Prod.snd same)

/-- A position's index in the body is that of the block it is in. -/
theorem head_dropLast : ∀ {b : SPos} {h : Nat}, b.dropLast.head? = some h → b.head? = some h
  | [], _, e => by simp at e
  | [_], _, e => by simp at e
  | _ :: _ :: _, _, e => e

/-- Past the statement at `q` is a later index of the body. -/
theorem head_past {k : Nat} : ∀ {q : SPos}, q ≠ [] →
    (q.dropLast = [] ∧ q.getLast?.getD 0 + 1 ≤ k) ∨ (∃ h, q.dropLast.head? = some h ∧ h < k) →
    ∃ h, q.head? = some h ∧ h < k
  | [], ne, _ => absurd rfl ne
  | [x], _, .inl past => ⟨x, rfl, past.2⟩
  | _ :: _ :: _, _, .inl past => absurd past.1 (by simp)
  | _, _, .inr ⟨h, eq, lt⟩ => ⟨h, head_dropLast eq, lt⟩

/-- A walk resumed at index `i` of the body arrives at the first phase of a
statement of the body only from `i` on, and one resumed inside a statement of
the body only after it. -/
theorem resume_past (body : List Tree) : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat) (a : Arrival) (k : Nat),
    resumeCore body fuel here b i = some a → a.1 = ([k], 0) →
      (b = [] ∧ i ≤ k) ∨ ∃ h, b.head? = some h ∧ h < k := by
  intro fuel
  induction fuel with
  | zero => intro here b i a k h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b i a k h at'
    rw [resumeCore] at h
    cases block : blockAt body b with
    | none => simp [block] at h
    | some ss =>
      simp only [block] at h
      generalize (if (i == 0 && isLoopBody body b) = true then [Passed.header b.dropLast] else []) = header at h
      generalize header ++ (leadingInvariants (ss.drop i) i).map (fun j => Passed.invariant (b ++ [j])) = passed at h
      have joined : ∀ (keyed : Option Nat) (r : Option Arrival),
          (if here = true then
            match joinsAt body b ss keyed with
            | s :: _ => some ((b ++ [s], 5), header)
            | [] => r
          else r) = some a → r = some a := by
        intro keyed r h
        split at h
        · split at h
          · cases h
            exact absurd (congrArg Prod.snd at') (by simp)
          · exact h
        · exact h
      cases key : firstRunnable (ss.drop i) i with
      | some j =>
        simp only [key] at h
        have h := joined (some j) _ h
        cases h
        have pos : b ++ [j] = [k] := congrArg Prod.fst at'
        cases b with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, and_true] at pos
          exact .inl ⟨rfl, pos ▸ (first_some _ _ _ key).1⟩
        | cons x rest => simp at pos
      | none =>
        simp only [key] at h
        have h := joined none _ h
        cases last : b.getLast? with
        | none => simp [last] at h
        | some n =>
          simp only [last] at h
          have ne : b ≠ [] := by intro e; simp [e] at last
          have own : ∀ {p : String}, (stmtAt body b.dropLast).map (·.stmt.prod) = some p → b.dropLast ≠ [] := by
            intro p is e
            rw [e] at is
            simp [stmtAt] at is
          have above : ∀ {p : String}, (stmtAt body b.dropLast).map (·.stmt.prod) = some p →
              (resumeCore body fuel true b.dropLast.dropLast (b.dropLast.getLast?.getD 0 + 1)).map
                (fun (t, more) => (t, passed ++ more)) = some a → ∃ h, b.head? = some h ∧ h < k := by
            intro p is h
            obtain ⟨r, inner, eq⟩ := Option.map_eq_some_iff.1 h
            subst eq
            obtain ⟨x, head, lt⟩ := head_past (own is) (ih true _ _ r k inner at')
            exact ⟨x, head_dropLast head, lt⟩
          split at h
          · split at h
            · obtain ⟨r, inner, eq⟩ := Option.map_eq_some_iff.1 h
              subst eq
              rcases ih true b 0 r k inner at' with ⟨e, _⟩ | found
              · exact absurd e ne
              · exact .inr found
            · cases h
              exact absurd (congrArg Prod.snd at') (by simp [emptyBodyPhase])
          · cases h
            exact absurd (congrArg Prod.snd at') (by simp)
          · cases h
            exact absurd (congrArg Prod.snd at') (by simp)
          · rename_i is
            exact .inr (above is h)
          · rename_i is
            exact .inr (above is h)
          · cases h

/-- A statement that runs is in the body at its first statement to run, or
after it. -/
theorem runnable_head {body : List Tree} {pos : SPos} (runs : Runnable body pos) :
    ∃ h, pos.head? = some h ∧ ∃ j, firstRunnable body 0 = some j ∧ j ≤ h := by
  obtain ⟨s, at', ne⟩ := runs
  match pos, at' with
  | [], at' => simp [stmtAt] at at'
  | [i], at' =>
    obtain ⟨j, first, le⟩ := first_before body 0 i s at' ne
    exact ⟨i, rfl, j, first, by omega⟩
  | i :: k :: rest, at' =>
    simp only [stmtAt] at at'
    split at at'
    · rename_i t outer
      split at at'
      · rename_i block inner
        have runs : t.stmt.prod ≠ "invariant_stmt" := by
          intro inv
          have value : valueForm? t.stmt = none := by simp [valueForm?, inv]
          simp [blocksOf, value, formBlocks, inv] at inner
        obtain ⟨j, first, le⟩ := first_before body 0 i t outer runs
        exact ⟨i, rfl, j, first, by omega⟩
      · cases at'
    · cases at'

theorem following_later {body : List Tree} {q : SPos} {a : Arrival} (runs : Runnable body q)
    (h : followingWith body q = some a) : Later body a := by
  intro j first same
  obtain ⟨x, head, j', first', le⟩ := runnable_head runs
  rw [first] at first'
  cases first'
  have ne : q ≠ [] := by intro e; simp [e] at head
  obtain ⟨y, head', lt⟩ := head_past ne (resume_past body _ true _ _ a j h same)
  rw [head] at head'
  cases head'
  omega

theorem enter_later {body : List Tree} {q : SPos} {k : Nat} {a : Arrival} (runs : Runnable body q)
    (h : enterWith body q k = some a) : Later body a := by
  intro j first same
  obtain ⟨x, head, j', first', le⟩ := runnable_head runs
  rw [first] at first'
  cases first'
  rcases resume_past body _ true _ _ a j h same with ⟨e, _⟩ | ⟨y, head', lt⟩
  · simp at e
  · rw [List.head?_append, head, Option.some_or] at head'
    cases head'
    omega

theorem takeWhile_short {α : Type} (p : α → Bool) : ∀ (l : List α) (n : Nat) (x : α), l[n]? = some x →
    p x = false → (l.takeWhile p).length ≤ n
  | [], _, _, h, _ => by simp at h
  | y :: rest, 0, x, h, no => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [List.takeWhile, no]
  | y :: rest, n + 1, x, h, no => by
    have := takeWhile_short p rest n x (by simpa using h) no
    simp only [List.takeWhile]
    split
    · simp only [List.length_cons]; omega
    · simp

/-- A starting call joins after itself. -/
theorem siteKey_after {body : List Tree} {b : SPos} {ss : List Tree} {s n : Nat} {x : String}
    (h : siteKey ss (joinSiteOf body b ss s x) = some n) : s < n := by
  unfold joinSiteOf at h
  dsimp only at h
  split at h
  · rename_i j found
    have lt : s < j := by
      have := (List.mem_filter.1 (List.mem_of_find?_eq_some found)).2
      simpa using this
    simp only [siteKey] at h
    have := (first_some _ _ _ h).1
    omega
  · simp [siteKey] at h

theorem joinTarget_later {body : List Tree} {pos : SPos} {ss : List Tree} {key : Option Nat} {a : Arrival}
    (runs : Runnable body pos) (block : blockAt body pos.dropLast = some ss)
    (valid : ∀ n, key = some n → n ≤ ss.length) (after : ∀ n, key = some n → pos.getLast?.getD 0 < n)
    (h : joinTarget body pos.dropLast ss key = some a) : Later body a := by
  intro j first same
  obtain ⟨x, head, j', first', le⟩ := runnable_head runs
  rw [first] at first'
  cases first'
  have ne : pos ≠ [] := by intro e; simp [e] at head
  unfold joinTarget at h
  dsimp only at h
  have past := resume_past body _ false _ _ a j h same
  suffices ∃ y, pos.head? = some y ∧ y < j by
    obtain ⟨y, head', lt⟩ := this
    rw [head] at head'
    cases head'
    omega
  refine head_past ne ?_
  rcases past with ⟨empty, above⟩ | found
  · refine .inl ⟨empty, ?_⟩
    obtain ⟨s, at', run⟩ := runs
    obtain ⟨i, rfl⟩ : ∃ i, pos = [i] := by
      cases pos with
      | nil => exact absurd rfl ne
      | cons x rest =>
        cases rest with
        | nil => exact ⟨x, rfl⟩
        | cons y more => simp at empty
    have whole : body = ss := Option.some.inj block
    rw [whole] at at'
    have here : ss[i]? = some s := at'
    have bound : i < ss.length := (List.getElem?_eq_some_iff.1 here).1
    have low : i < key.getD ss.length := by
      cases key with
      | none => exact bound
      | some n => exact after n rfl
    have high : key.getD ss.length ≤ ss.length := by
      cases key with
      | none => exact Nat.le_refl _
      | some n => exact valid n rfl
    generalize key.getD ss.length = endAt at low high above
    have short := takeWhile_short (fun s : Tree => s.stmt.prod == "invariant_stmt") (ss.take endAt).reverse
      (endAt - 1 - i) s (by
        rw [List.getElem?_reverse (by simp only [List.length_take]; omega), List.length_take,
          show min endAt ss.length - 1 - (endAt - 1 - i) = i by omega, List.getElem?_take_of_lt low]
        exact here) (by simpa using run)
    show i + 1 ≤ j
    omega
  · exact .inr found

end Kernel.DescribeProof.Formed
