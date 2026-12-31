module

public import Whitefoot.DescribeProof.KnownReferents.Declared

/-!
# The bindings that refer to a fixed part of a root (part L8, #2272)

`PartOf` says that the source search finds one place for a binding, below its root,
through no range, no selection of map entries, no descriptor and no unknown
subscript. The statement that introduces such a binding then borrows a place that
ends in none of these, or copies another binding of the same kind (`part_source`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (FromLet FromArm source_of no_run no_entries)

variable {cells : Tree → Option SelectorCells} {f : SourceFn} {q pos : SPos} {r : String} {p s : Tree}

/-- The binding `r` refers to a fixed place strictly below a root, and to no run. The
search and the correction of its path both take `n` statements. -/
def PartOf (cells : Tree → Option SelectorCells) (f : SourceFn) (r : String) : Prop :=
  ∃ n q p, n ≤ (fnPositions f).length + 1 ∧ referentWithin f (fnPositions f) n q r = some p ∧ p.path ≠ [] ∧
    p.path.contains (.index "*") = false ∧ p.run = false ∧ bindingOwner cells f n r p.path = none

/-- The place `p` ends in no range, no selection by a key set and no descriptor. -/
structure PlainPlace (cells : Tree → Option SelectorCells) (p : Tree) : Prop where
  run : runBorrow? p = none
  entries : ∀ key, entriesBorrow? key p = none
  descriptor : descriptorBorrow? cells p = none

theorem part_place (h : PartOf cells f r) : ∃ q p, referentPlaceAt f q r = some p ∧ p.path ≠ [] := by
  obtain ⟨n, q, p, le, found, below, _⟩ := h
  exact ⟨q, p, within_full le found, below⟩

/-- No binding refers both to the whole of a root and to a part of one. -/
theorem part_apart {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (h : PartOf cells f r) (R : String) : ¬ Points f r R := by
  rintro ⟨q, point⟩
  obtain ⟨_, p, found, below⟩ := part_place h
  unfold referentAt at point
  obtain ⟨p', other, point⟩ := Option.bind_eq_some_iff.1 point
  cases fixed_unique reads hf found other
  split at point
  · next whole => exact below (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 whole).1)
  · cases point

/-- What the acts read of a binding, where it is no run, no subscript is unknown and the
acts know no root of it. -/
theorem selected_part {rp : ReferentPlace} (h : selectedReferent cells f pos r = some rp) (off : rp.run = false)
    (known : rp.path.contains (.index "*") = false) (nowhere : referentAt f pos r = none) : PartOf cells f r := by
  obtain ⟨old, hit, eq⟩ := Option.map_eq_some_iff.1 h
  split at eq
  · next owner =>
    cases eq
    by_cases path : rp.path = []
    · have root : referentAt f pos r = some rp.root := by simp [referentAt, hit, path, off]
      rw [nowhere] at root
      cases root
    · exact ⟨_, pos, rp, Nat.le_refl _, hit, path, known, off, owner⟩
  · cases eq
    cases off

theorem mapM_mem {α β : Type} {g : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM g = some r →
    ∀ a ∈ l, ∃ b ∈ r, g a = some b
  | [], _, _, _, mem => by cases mem
  | x :: l, r, h, a, mem => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hl, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨y, List.mem_cons_self, hy⟩
    · obtain ⟨b, hb, eq⟩ := mapM_mem hl a mem
      exact ⟨b, List.mem_cons_of_mem _ hb, eq⟩

theorem wild_selected {below : List Tree} {path : SPath}
    (h : wildPath (below.partition fun s => hasNode s.kids "range_tail").2 = some path) :
    wildPath below = some path := by
  rw [List.partition_eq_filter_filter] at h
  unfold wildPath at h ⊢
  dsimp only at h
  rw [List.filter_filter] at h
  simpa using h

/-- A place whose last step the path below names, by no unknown subscript, borrows no
run and no entries. -/
theorem last_plain {below : List Tree} {path : SPath} {last : Tree} (sel : wildPath below = some path)
    (none_ : (below.partition fun s => hasNode s.kids "range_tail").1.isEmpty = true)
    (known : SStep.index "*" ∉ path) (mem : last ∈ below) (at_ : p.kids.getLast? = some last) :
    runBorrow? p = none ∧ ∀ key, entriesBorrow? key p = none := by
  have single : hasNode last.kids "range_tail" = false := by
    cases yes : hasNode last.kids "range_tail" with
    | false => rfl
    | true =>
      rw [List.partition_eq_filter_filter] at none_
      have bad : last ∈ below.filter fun s => hasNode s.kids "range_tail" := List.mem_filter.2 ⟨mem, yes⟩
      have empty : (below.filter fun s => hasNode s.kids "range_tail") = [] := List.isEmpty_iff.1 none_
      rw [empty] at bad
      cases bad
  unfold wildPath at sel
  obtain ⟨step, inside, named⟩ := mapM_mem sel last (List.mem_filter.2 ⟨mem, by rw [single]; rfl⟩)
  constructor
  · cases h : runBorrow? p with
    | none => rfl
    | some v =>
      unfold runBorrow? at h
      obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
      cases at_.symm.trans hl
      split at h
      · next lo rest hk =>
        obtain ⟨tail, found, _⟩ := Option.bind_eq_some_iff.1 h
        have kid : tail ∈ last.kids := by
          rw [hk]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some found))
        rw [RootTypes.has_kid kid (RootTypes.found_prod found)] at single
        cases single
      · cases h
  · intro key
    cases h : entriesBorrow? key p with
    | none => rfl
    | some v =>
      obtain ⟨⟨m, t, k⟩, placed, _⟩ := Option.bind_eq_some_iff.1 h
      unfold placedLast? at placed
      rw [at_] at placed
      dsimp only at placed
      split at placed
      · next o ks c hk =>
        have eq : SStep.index "*" = step := by
          simp [wildStep, hk] at named
          exact named.2
        exact absurd (eq ▸ inside) known
      · cases placed

/-- Two empty steps after a path take none of it away. -/
theorem take_empty (l : SPath) : (l ++ ([] : SPath) ++ ([] : SPath)).take
    ((l ++ ([] : SPath) ++ ([] : SPath)).length - (([] : SPath).length + ([] : SPath).length)) = l := by
  have e : l ++ ([] : SPath) ++ ([] : SPath) = l := (List.append_nil _).trans (List.append_nil _)
  rw [e]
  simp

theorem owner_same {n : Nat} {b : String} {x y : SPath} (e : x = y) (h : bindingOwner cells f n b x = none) :
    bindingOwner cells f n b y = none := by
  subst e
  exact h

theorem guard_off {b : Bool} {α : Type} {v : α}
    (h : ((guard (b = true) : Option Unit) >>= fun _ => some v) = none) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

/-- Where the path of a binding needs no correction, the place it is formed of is no
descriptor's, and neither does the path of the reference it is formed through. -/
theorem owner_step {n : Nat} {path sfx payload : SPath} {y : Tok} {steps : List Tree}
    (source : referenceSource f (fnPositions f) r = some (pos, p, payload))
    (kids : p.kids = .node "pbase" [.leaf y] :: steps)
    (suffix : wildPath (if steps.head?.any isReferentStep then steps.drop 1 else steps) = some sfx)
    (owner : bindingOwner cells f (n + 1) r path = none) :
    descriptorBorrow? cells p = none ∧ (steps.head?.any isReferentStep = true → ∀ b,
      (scopeAt f pos).lookup y.text = some b →
        bindingOwner cells f n b (path.take (path.length - (sfx.length + payload.length))) = none) := by
  rw [bindingOwner, source] at owner
  simp only [Option.bind_eq_bind, Option.bind_some] at owner
  split at owner
  · next y' steps' hk =>
    cases kids.symm.trans hk
    rw [suffix] at owner
    simp only [Option.bind_some] at owner
    have off := guard_off owner
    obtain ⟨prior, own⟩ := Bool.or_eq_false_iff.1 off
    constructor
    · cases d : descriptorBorrow? cells p with
      | none => rfl
      | some _ => rw [d] at own; cases own
    · intro thr b hb
      rw [ite_eq_left thr, hb, Option.bind_some] at prior
      cases o : bindingOwner cells f n b (path.take (path.length - (sfx.length + payload.length))) with
      | none => rfl
      | some _ => rw [o] at prior; cases prior
  · next no => exact absurd kids (no _ _)

/-- The statement that introduces a binding of a fixed part borrows a plain place, or
copies another such binding. -/
theorem part_source (h : PartOf cells f r) : ∃ q s p payload y b steps, stmtAt f.body q = some s ∧
    (FromLet s.stmt q r p ∧ payload = [] ∨ FromArm s.stmt q r p payload) ∧
    p.kids = .node "pbase" [.leaf y] :: steps ∧ (scopeAt f q).lookup y.text = some b ∧ PlainPlace cells p ∧
    (payload = [] → ∀ step, steps = [step] → isReferentStep step = true → PartOf cells f b) := by
  obtain ⟨n, at_, rp, le, found, below, known, off, owner⟩ := h
  cases n with
  | zero => unfold referentWithin at found; cases found
  | succ n =>
  rw [referentWithin] at found
  obtain ⟨_, found⟩ := RootTypes.guarded found
  split at found
  · cases found
    exact absurd rfl below
  · obtain ⟨⟨q, p, payload⟩, source, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, s, hs, from_⟩ := source_of source
    dsimp only at found
    split at found
    · next y steps hk =>
      obtain ⟨b, hb, found⟩ := Option.bind_eq_some_iff.1 found
      cases steps with
      | nil =>
        have plain := (owner_step (sfx := []) source hk (by simp [wildPath]) owner).1
        refine ⟨q, s, p, payload, y, b, [], hs, from_, hk, hb, ⟨?_, fun _ => ?_, plain⟩,
          fun _ _ bad => by cases bad⟩
        · exact no_run (l := .node "pbase" [.leaf y]) (t := y) (by rw [hk]; rfl) rfl
        · exact no_entries (l := .node "pbase" [.leaf y]) (t := y) (by rw [hk]; rfl) rfl
      | cons a rest =>
        dsimp only at found
        split at found
        · next ref =>
          obtain ⟨_, start, found⟩ := Option.bind_eq_some_iff.1 found
          obtain ⟨above, earlier, e⟩ := Option.map_eq_some_iff.1 start
          cases e
          obtain ⟨path, sel, found⟩ := Option.bind_eq_some_iff.1 found
          cases found
          dsimp only at below known off owner
          have sel := wild_selected sel
          have head : ([a] ++ rest).head?.any isReferentStep = true := ref
          obtain ⟨plain, prior⟩ := owner_step (sfx := path) source hk
            (by rw [ite_eq_left (show (a :: rest).head?.any isReferentStep = true from head)]; exact sel) owner
          obtain ⟨aboveOff, noRange⟩ := Bool.or_eq_false_iff.1 off
          have noRange : (rest.partition fun s => hasNode s.kids "range_tail").1.isEmpty = true := by
            simpa using noRange
          have named : SStep.index "*" ∉ above.path ++ path ++ payload := by simpa using known
          have ends : runBorrow? p = none ∧ ∀ key, entriesBorrow? key p = none := by
            cases rest with
            | nil =>
              obtain ⟨t, one⟩ : ∃ t, a.kids = [.leaf t] := by
                unfold isReferentStep at ref
                split at ref
                · next t one => exact ⟨t, one⟩
                · cases ref
              exact ⟨no_run (l := a) (by rw [hk]; rfl) one, fun _ => no_entries (l := a) (by rw [hk]; rfl) one⟩
            | cons c rest =>
              cases hl : (c :: rest).getLast? with
              | none => simp at hl
              | some last =>
                exact last_plain sel noRange (fun mem => named (by simp [mem])) (List.mem_of_getLast? hl)
                  (by rw [hk, List.getLast?_cons_cons, List.getLast?_cons_cons]; exact hl)
          refine ⟨q, s, p, payload, y, b, a :: rest, hs, from_, hk, hb, ⟨ends.1, ends.2, plain⟩, ?_⟩
          intro none_ step eq _
          cases eq
          subst none_
          have empty : path = [] := by simpa [wildPath] using sel.symm
          subst empty
          have before : bindingOwner cells f n b above.path = none :=
            owner_same (take_empty above.path) (prior head b hb)
          simp only [List.append_nil] at below known
          exact ⟨n, q, above, Nat.le_trans (Nat.le_succ n) le, earlier, below, known, aboveOff, before⟩
        · next no =>
          obtain ⟨_, start, found⟩ := Option.bind_eq_some_iff.1 found
          cases start
          obtain ⟨path, sel, found⟩ := Option.bind_eq_some_iff.1 found
          cases found
          dsimp only at below known off owner
          have sel := wild_selected sel
          have head : ¬ (a :: rest).head?.any isReferentStep = true := no
          obtain ⟨plain, _⟩ := owner_step (sfx := path) source hk (by rw [ite_eq_right head]; exact sel) owner
          have noRange : ((a :: rest).partition fun s => hasNode s.kids "range_tail").1.isEmpty = true := by
            simpa using (Bool.or_eq_false_iff.1 off).2
          have named : SStep.index "*" ∉ [] ++ path ++ payload := by simpa using known
          have ends : runBorrow? p = none ∧ ∀ key, entriesBorrow? key p = none := by
            cases hl : (a :: rest).getLast? with
            | none => simp at hl
            | some last =>
              exact last_plain sel noRange (fun mem => named (by simp [mem])) (List.mem_of_getLast? hl)
                (by rw [hk, List.getLast?_cons_cons]; exact hl)
          refine ⟨q, s, p, payload, y, b, a :: rest, hs, from_, hk, hb, ⟨ends.1, ends.2, plain⟩, ?_⟩
          intro _ step eq ref
          cases eq
          exact absurd ref no
    · cases found

end Kernel.DescribeProof.KnownReferents
