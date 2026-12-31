module

public import Whitefoot.FormedRows.Operands

/-!
# The paths evaluated by an operand

A length, borrow or range may shorten the path before reading it. Track
the tokens left in that path so each recursive reader has enough fuel.
-/

@[expose] public section


namespace Kernel.FormedRows

abbrev Other (why : String) := stuckOwner why ≠ some .form

def compatible (b a : String) : ReasonText → Bool
  | .exact t => (ReasonText.around b a).matches t
  | .around p s =>
    (p.toList.isPrefixOf b.toList || b.toList.isPrefixOf p.toList) &&
    (s.toList.isSuffixOf a.toList || a.toList.isSuffixOf s.toList)

private theorem around (b a x : String)
    (apart : ∀ e ∈ stopTable, e.1 = .form → ∀ r ∈ e.2, compatible b a r = false) :
    Other (b ++ x ++ a) := by
  intro owner
  unfold stuckOwner at owner
  split at owner
  · cases owner
  obtain ⟨e, found, kind⟩ := Option.map_eq_some_iff.mp owner
  have matchesEntry := List.find?_some found
  change e.2.any (·.matches (b ++ x ++ a)) = true at matchesEntry
  obtain ⟨r, mem, hit⟩ := List.any_eq_true.mp matchesEntry
  have no := apart e (List.mem_of_find?_eq_some found) kind r mem
  have start : b.toList <+: (b ++ x ++ a).toList := by
    simp only [String.toList_append, List.append_assoc]
    exact List.prefix_append _ _
  have last : a.toList <:+ (b ++ x ++ a).toList := by
    rw [String.toList_append]
    exact List.suffix_append _ _
  suffices compatible b a r = true by rw [no] at this; cases this
  cases r with
  | exact t =>
    have eq : b ++ x ++ a = t := eq_of_beq hit
    rw [← eq]
    exact Bool.and_eq_true_iff.mpr ⟨List.isPrefixOf_iff_prefix.mpr start, List.isSuffixOf_iff_suffix.mpr last⟩
  | around p s =>
    simp only [ReasonText.matches, Bool.and_eq_true, List.isPrefixOf_iff_prefix, List.isSuffixOf_iff_suffix] at hit
    simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, List.isPrefixOf_iff_prefix, List.isSuffixOf_iff_suffix]
    refine ⟨List.prefix_or_prefix_of_prefix hit.1 start, ?_⟩
    rcases Nat.le_total s.toList.length a.toList.length with h | h
    · exact .inl (List.suffix_of_suffix_length_le hit.2 last h)
    · exact .inr (List.suffix_of_suffix_length_le last hit.2 h)

theorem out_of_scope (x : String) : Other s!"the name {x} is not in scope" :=
  around "the name " " is not in scope" x (by decide +kernel)

theorem no_instance (x : String) : Other s!"no instance of {x} at a call position here" :=
  around "no instance of " " at a call position here" x (by decide +kernel)

theorem token_bound {n k : Tree} (mem : k ∈ n.kids) : k.tokens.length ≤ n.tokens.length := by
  cases n with
  | leaf => cases mem
  | node p ks =>
    obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
    simp only [Tree.tokens, Tree.tokensList_append, Tree.tokensList, List.length_append]
    omega

theorem StepShape.positive {s} (h : StepShape s) : 0 < s.tokens.length := by
  cases h <;> simp [Tree.tokens, Tree.tokensList]

private theorem shorter {x : Tok} {ss : List Tree} {z : Tree}
    (steps : ∀ s ∈ ss ++ [z], StepShape s) :
    PlaceShape (.node "place" (.node "pbase" [.leaf x] :: ss)) ∧
    (Tree.node "place" (.node "pbase" [.leaf x] :: ss)).tokens.length ≤
      (Tree.node "place" (.node "pbase" [.leaf x] :: (ss ++ [z]))).tokens.length := by
  refine ⟨.base _ _ (fun s mem => steps s (List.mem_append_left _ mem)), ?_⟩
  simp [Tree.tokens, Tree.tokensList_append, Tree.tokensList]

theorem PlaceShape.holder {p q} (h : PlaceShape p) (held : referentHolder? p = some q) :
    PlaceShape q ∧ q.tokens.length ≤ p.tokens.length := by
  cases h with
  | base x ss steps =>
    rcases List.eq_nil_or_concat ss with rfl | ⟨before, z, rfl⟩
    · cases held
    · rw [List.concat_eq_append] at steps held ⊢
      unfold referentHolder? at held
      split at held
      · simp only [Tree.kids, ← List.cons_append, List.dropLast_concat, Option.some.injEq] at held
        subst q
        exact shorter steps
      · cases held

/-- So is the container a page selector is of. -/
theorem PlaceShape.paged {p q} (h : PlaceShape p) (selects : pagedOwner? p = some q) :
    PlaceShape q ∧ q.tokens.length ≤ p.tokens.length := by
  cases h with
  | base x ss steps =>
    unfold pagedOwner? at selects
    rcases List.eq_nil_or_concat ss with rfl | ⟨before, z, rfl⟩
    · cases selects
    · rw [List.concat_eq_append] at steps selects ⊢
      simp only [Tree.kids, Tree.prod, ← List.cons_append, List.getLast?_concat, List.dropLast_concat] at selects
      split at selects
      · split at selects
        · cases selects
          exact shorter steps
        · cases selects
      · cases selects

theorem PlaceShape.measure {prm : RowParams} {src : Source} {p q m} (h : PlaceShape p)
    (read : measured? prm src p = some (q, m)) :
    PlaceShape q ∧ q.tokens.length ≤ p.tokens.length := by
  cases h with
  | base x ss steps =>
    rcases List.eq_nil_or_concat ss with rfl | ⟨before, z, rfl⟩
    · cases read
    · rw [List.concat_eq_append] at steps read ⊢
      simp only [measured?, namedLast?, Tree.kids, Tree.prod, ← List.cons_append,
        List.getLast?_concat, List.dropLast_concat] at read
      split at read
      · rename_i a b eq
        simp only [Option.bind_some, Option.map_eq_some_iff] at read
        obtain ⟨_, _, eq⟩ := read
        cases eq
        exact shorter steps
      · cases read

/-- The step that names a measure has two tokens the base is without. -/
theorem measured_shorter {prm : RowParams} {src : Source} {p q : Tree} {m : MeasureRead}
    (read : measured? prm src p = some (q, m)) : q.tokens.length + 2 ≤ p.tokens.length := by
  unfold measured? at read
  obtain ⟨⟨b, s⟩, named, eq⟩ := Option.bind_eq_some_iff.1 read
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 eq
  cases eq
  unfold namedLast? at named
  split at named
  · next z last =>
    split at named
    · next o f two =>
      cases named
      obtain ⟨init, shape⟩ := List.getLast?_eq_some_iff.1 last
      cases p with
      | leaf t => simp [Tree.kids] at last
      | node pr ks =>
        have shape : ks = init ++ [s] := shape
        subst shape
        cases s with
        | leaf t => simp [Tree.kids] at two
        | node zp zk =>
          have two : zk = [.leaf o, .leaf f] := two
          subst two
          simp [Tree.kids, Tree.tokens, Tree.tokensList_append, Tree.tokensList]
    · cases named
  · cases named

theorem PlaceShape.selection {key : Tree → Option KeyOffset} {p m q} (h : PlaceShape p)
    (read : entriesBorrow? key p = some (m, q)) :
    PlaceShape m ∧ m.tokens.length ≤ p.tokens.length ∧
    PlaceShape q ∧ q.tokens.length ≤ p.tokens.length := by
  cases h with
  | base x ss steps =>
    rcases List.eq_nil_or_concat ss with rfl | ⟨before, z, rfl⟩
    · cases read
    · rw [List.concat_eq_append] at steps read ⊢
      obtain ⟨base, bound⟩ := shorter steps
      have last := steps z (by simp)
      simp only [entriesBorrow?, placedLast?, Tree.kids, Tree.prod, ← List.cons_append,
        List.getLast?_concat, List.dropLast_concat] at read
      cases last with
      | index l r a =>
        cases a with
        | read place =>
          cases place with
          | base y tail valid =>
            simp only [Option.bind_some] at read
            split at read
            · cases read
              refine ⟨base, bound, .base y tail valid, ?_⟩
              simp only [Tree.tokens, Tree.tokensList_append, Tree.tokensList, List.length_append,
                List.length_cons, List.length_nil]
              omega
            · cases read
        | _ => cases read
      | range _ _ _ lo _ =>
        cases lo with
        | read place => cases place; cases read
        | _ => cases read
      | _ => cases read

structure RunShape (r : RunBorrow) (n : Nat) : Prop where
  base : PlaceShape (r.holder.getD r.base)
  lower : AtomShape r.lo
  upper : AtomShape r.hi
  base_lt : (r.holder.getD r.base).tokens.length < n
  lo_lt : r.lo.tokens.length < n
  hi_lt : r.hi.tokens.length < n

private theorem base_of_holder {p} (h : PlaceShape p) :
    PlaceShape ((referentHolder? p).getD p) ∧
      ((referentHolder? p).getD p).tokens.length ≤ p.tokens.length := by
  cases eq : referentHolder? p with
  | none => exact ⟨h, Nat.le_refl _⟩
  | some _ => exact h.holder eq

theorem PlaceShape.run {p r} (h : PlaceShape p) (read : runBorrow? p = some r) :
    RunShape r p.tokens.length := by
  cases h with
  | base x ss steps =>
    rcases List.eq_nil_or_concat ss with rfl | ⟨before, z, rfl⟩
    · cases read
    · rw [List.concat_eq_append] at steps read ⊢
      have base : PlaceShape (.node "place" (.node "pbase" [.leaf x] :: before)) :=
        .base _ _ fun s mem => steps s (List.mem_append_left _ mem)
      obtain ⟨held, le⟩ := base_of_holder base
      have last := steps z (by simp)
      simp only [runBorrow?, Tree.kids, Tree.prod, ← List.cons_append, List.getLast?_concat,
        List.dropLast_concat] at read
      cases last with
      | range l dots u lo hi =>
        cases read
        refine ⟨held, lo, hi, Nat.lt_of_le_of_lt le ?_, ?_, ?_⟩ <;>
          simp only [Tree.tokens, Tree.tokensList_append, Tree.tokensList, List.length_append,
            List.length_cons, List.length_nil] <;> omega
      | _ => cases read

end Kernel.FormedRows
