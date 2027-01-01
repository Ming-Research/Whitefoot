module

public import Whitefoot.DescribeProof.Formed.Targets

/-!
# The atomic statements open at a point

An atomic statement is open at a point whose activation is inside its block,
at its end before its completion, or at the call of its guard or the test of
what the call returned (`Open`). A transfer to a statement that
runs arrives at a point where only statements around its source, or the one
whose block it enters, are open (`follow_open`, `enter_open`, `join_open`,
`wayOut_open`). A transfer inside an atomic statement's block keeps it open
(`follow_inside`, `enter_inside`, `join_inside`), and one that leaves its
loop or initializer does where it does not leave the statement
(`stays_open`).
-/

@[expose] public section


namespace Kernel.DescribeProof.AtomicPoints

open _root_.Kernel.DescribeProof.Formed

variable {body : List Tree}

/-- An atomic statement is at the position. -/
def AtomicAt (body : List Tree) (a : SPos) : Prop := prodAt body a = some "atomic_stmt"

/-- The atomic statement at `a` holds the position in its block. -/
def Around (body : List Tree) (a pos : SPos) : Prop := AtomicAt body a ∧ a <+: pos ∧ a ≠ pos

/-- The phases of a statement at which each atomic statement around it has
completed: a return's after its completion, and the point a completion on the
way out goes to. -/
def closedPhase (phase : Nat) : Bool := phase == 4 || phase == 9 || phase == 13 || phase == 14

/-- The atomic statement at `a` has begun at the point and has not
completed. -/
def Open (body : List Tree) (a pos : SPos) (phase : Nat) : Prop :=
  closedPhase phase = false ∧ (Around body a pos ∨ a = pos ∧ (phase = 2 ∨ phase = 3 ∨ phase = 7) ∧ AtomicAt body a)

theorem AtomicAt.odd {a : SPos} (h : AtomicAt body a) : a.length % 2 = 1 := by
  unfold AtomicAt prodAt at h
  cases eq : stmtAt body a with
  | none => simp [eq] at h
  | some s => exact stmtAt_length _ _ _ eq

theorem ne_nil_of_odd {q : SPos} (odd : q.length % 2 = 1) : q ≠ [] := by
  rintro rfl
  simp at odd

theorem enclosing_prefix {q pos : SPos} (h : q ∈ enclosing pos) : q <+: pos ∧ q ≠ pos := by
  simp only [enclosing, List.mem_map, List.mem_reverse, List.mem_filter, List.mem_range] at h
  obtain ⟨n, ⟨lt, _⟩, rfl⟩ := h
  refine ⟨List.take_prefix _ _, fun e => ?_⟩
  have := congrArg List.length e
  simp only [List.length_take] at this
  omega

theorem mem_enclosing {q pos : SPos} (odd : q.length % 2 = 1) (pre : q <+: pos) (ne : q ≠ pos) :
    q ∈ enclosing pos := by
  simp only [enclosing, List.mem_map, List.mem_reverse, List.mem_filter, List.mem_range]
  have le := pre.length_le
  have lt : q.length < pos.length := by
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · exact lt
    · exact absurd (pre.eq_of_length eq) ne
  exact ⟨q.length, ⟨lt, by simpa using odd⟩, (List.prefix_iff_eq_take.1 pre).symm⟩

theorem atomicAt_iff {q : SPos} :
    (stmtAt body q).any (·.stmt.prod == "atomic_stmt") = true ↔ AtomicAt body q := by
  unfold AtomicAt prodAt
  cases stmtAt body q <;> simp

theorem around_of {a pos : SPos} (h : atomicAround body pos = some a) : Around body a pos := by
  unfold atomicAround at h
  have := enclosing_prefix (List.mem_of_find?_eq_some h)
  have found : (stmtAt body a).any (·.stmt.prod == "atomic_stmt") = true :=
    List.find?_some (p := fun q => (stmtAt body q).any (·.stmt.prod == "atomic_stmt")) h
  exact ⟨atomicAt_iff.1 found, this.1, this.2⟩

theorem around_some {a pos : SPos} (h : Around body a pos) : ∃ b, atomicAround body pos = some b := by
  unfold atomicAround
  cases eq : (enclosing pos).find? fun q => (stmtAt body q).any (·.stmt.prod == "atomic_stmt") with
  | some b => exact ⟨b, rfl⟩
  | none =>
    rw [List.find?_eq_none] at eq
    exact absurd (atomicAt_iff.2 h.1) (eq a (mem_enclosing h.1.odd h.2.1 h.2.2))

/-- An atomic statement around a statement that holds the position is around
the position. -/
theorem Around.trans {a q pos : SPos} (h : Around body a q) (pre : q <+: pos) : Around body a pos :=
  ⟨h.1, h.2.1.trans pre, fun e => h.2.2 (h.2.1.eq_of_length_le (by rw [e]; exact pre.length_le))⟩

/-- A phase a transfer to another statement arrives at: its first; of a
statement that is not atomic, a join point's, an empty loop body's, or a
counted loop's header or update; or the end of an atomic block. -/
def Plain (body : List Tree) (pos : SPos) (phase : Nat) : Prop :=
  phase = 0 ∨ (phase = 1 ∨ phase = 2 ∨ phase = 3 ∨ phase = 5) ∧ ¬ AtomicAt body pos ∨
    phase = 7 ∧ AtomicAt body pos

theorem Plain.notClosed {pos : SPos} {phase : Nat} (h : Plain body pos phase) : closedPhase phase = false := by
  rcases h with rfl | ⟨rfl | rfl | rfl | rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

/-- A transfer to an atomic statement that has begun arrives at the end of its block. -/
theorem Plain.ends {pos : SPos} {phase : Nat} (h : Plain body pos phase) (atomic : AtomicAt body pos)
    (begun : phase ≠ 0) : phase = 7 := by
  rcases h with zero | ⟨_, no⟩ | ⟨seven, _⟩
  · exact absurd zero begun
  · exact absurd atomic no
  · exact seven

theorem not_atomic_of {pos : SPos} {p : String} (prod : prodAt body pos = some p) (ne : p ≠ "atomic_stmt") :
    ¬ AtomicAt body pos := by
  intro h
  rw [AtomicAt, prod] at h
  exact ne (Option.some.inj h)

/-- A join point stands at a `let`. -/
theorem join_not_atomic {b : SPos} {ss : List Tree} {key : Option Nat} {s : Nat}
    (block : blockAt body b = some ss) (h : s ∈ joinsAt body b ss key) : ¬ AtomicAt body (b ++ [s]) := by
  intro atomic
  have odd := atomic.odd
  have even : b.length % 2 = 0 := by
    simp only [List.length_append, List.length_singleton] at odd
    omega
  obtain ⟨t, x, ck, at', spawn, _⟩ := mem_joinsAt h
  have found : stmtAt body (b ++ [s]) = some t := by
    rw [stmtAt_snoc b body s even, block]
    simpa using at'
  exact not_atomic_of (p := "let_stmt") (by simp [prodAt, found, spawnBinding_prod spawn]) (by decide) atomic

/-- What a transfer that starts in the block at `b` arrives at: a plain point
where only atomic statements that hold the block are open. -/
def Lands (body : List Tree) (b : SPos) (t : SPos × Nat) : Prop :=
  Plain body t.1 t.2 ∧ ∀ a, Open body a t.1 t.2 → AtomicAt body a ∧ a <+: b

theorem Lands.wider {b c : SPos} {t : SPos × Nat} (h : Lands body b t) (pre : b <+: c) : Lands body c t :=
  ⟨h.1, fun a o => ⟨(h.2 a o).1, (h.2 a o).2.trans pre⟩⟩

theorem prefix_snoc {a b : SPos} {j : Nat} (h : a <+: b ++ [j]) (ne : a ≠ b ++ [j]) : a <+: b := by
  rcases List.prefix_concat_iff.1 h with e | p
  · exact absurd e ne
  · exact p

/-- A point of a statement of the block. -/
theorem lands_at {b : SPos} {j phase : Nat} (plain : Plain body (b ++ [j]) phase) (ne : phase ≠ 7) :
    Lands body b (b ++ [j], phase) := by
  refine ⟨plain, fun a o => ?_⟩
  rcases o.2 with around | ⟨rfl, held, atomic⟩
  · exact ⟨around.1, prefix_snoc around.2.1 around.2.2⟩
  · exact absurd (plain.ends atomic (by omega)) ne

/-- A point of the statement whose block it is. -/
theorem lands_over {b : SPos} {phase : Nat} (plain : Plain body b.dropLast phase) :
    Lands body b (b.dropLast, phase) := by
  refine ⟨plain, fun a o => ?_⟩
  rcases o.2 with around | ⟨rfl, _, at'⟩
  · exact ⟨around.1, around.2.1.trans (List.dropLast_prefix _)⟩
  · exact ⟨at', List.dropLast_prefix _⟩

theorem resume_lands : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat) (t : Arrival),
    resumeCore body fuel here b i = some t → Lands body b t.1 := by
  intro fuel
  induction fuel with
  | zero => intro here b i t h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b i t h
    rw [resumeCore] at h
    cases block : blockAt body b with
    | none => simp [block] at h
    | some ss =>
      simp only [block] at h
      have joined : ∀ (k : Option Nat) (more : List Passed) (r : Option Arrival),
          (if here = true then
            match joinsAt body b ss k with
            | s :: _ => some ((b ++ [s], 5), more)
            | [] => r
          else r) = some t → (r = some t → Lands body b t.1) → Lands body b t.1 := by
        intro k more r h good
        split at h
        · split at h
          · rename_i joins
            cases h
            exact lands_at (.inr (.inl ⟨.inr (.inr (.inr rfl)),
              join_not_atomic block (by rw [joins]; exact List.mem_cons_self)⟩)) (by decide)
          · exact good h
        · exact good h
      cases key : firstRunnable (ss.drop i) i with
      | some j =>
        simp only [key] at h
        refine joined (some j) _ _ h fun h' => ?_
        cases h'
        exact lands_at (.inl rfl) (by decide)
      | none =>
        simp only [key] at h
        refine joined none _ _ h fun h' => ?_
        clear h joined
        split at h'
        · cases h'
        · split at h'
          · rename_i prod
            split at h'
            · rw [Option.map_eq_some_iff] at h'
              obtain ⟨r, inner, rfl⟩ := h'
              exact ih true b 0 r inner
            · cases h'
              exact lands_over (.inr (.inl ⟨.inl rfl, not_atomic_of prod (by decide)⟩))
          · rename_i prod
            cases h'
            exact lands_over (.inr (.inl ⟨.inr (.inr (.inl rfl)), not_atomic_of prod (by decide)⟩))
          · rename_i prod
            cases h'
            exact lands_over (.inr (.inr ⟨rfl, prod⟩))
          · rw [Option.map_eq_some_iff] at h'
            obtain ⟨r, inner, rfl⟩ := h'
            exact (ih true _ _ r inner).wider ((List.dropLast_prefix _).trans (List.dropLast_prefix _))
          · rw [Option.map_eq_some_iff] at h'
            obtain ⟨r, inner, rfl⟩ := h'
            exact (ih true _ _ r inner).wider ((List.dropLast_prefix _).trans (List.dropLast_prefix _))
          · cases h'

/-! ## Transfers from a statement -/

theorem dropLast_strict {a pos : SPos} (ne : pos ≠ []) (h : a <+: pos.dropLast) : a <+: pos ∧ a ≠ pos := by
  refine ⟨h.trans (List.dropLast_prefix _), fun e => ?_⟩
  have := h.length_le
  rw [e, List.length_dropLast] at this
  have := List.length_pos_iff.2 ne
  omega

theorem follow_lands {pos : SPos} {t : Arrival} (h : followingWith body pos = some t) :
    Lands body pos.dropLast t.1 := resume_lands _ _ _ _ _ h

theorem follow_open {pos a : SPos} {t : Arrival} (ne : pos ≠ []) (h : followingWith body pos = some t)
    (o : Open body a t.1.1 t.1.2) : Around body a pos :=
  let ⟨at', pre⟩ := (follow_lands h).2 a o
  ⟨at', dropLast_strict ne pre⟩

theorem enter_lands {pos : SPos} {k : Nat} {t : Arrival} (h : enterWith body pos k = some t) :
    Lands body (pos ++ [k]) t.1 := resume_lands _ _ _ _ _ h

theorem enter_open {pos a : SPos} {k : Nat} {t : Arrival} (odd : pos.length % 2 = 1)
    (h : enterWith body pos k = some t) (o : Open body a t.1.1 t.1.2) :
    Around body a pos ∨ a = pos ∧ AtomicAt body a := by
  obtain ⟨at', pre⟩ := (enter_lands h).2 a o
  have p : a <+: pos := prefix_snoc pre fun e => by
    have := at'.odd
    rw [e, List.length_append, List.length_singleton] at this
    omega
  by_cases same : a = pos
  · exact .inr ⟨same, at'⟩
  · exact .inl ⟨at', p, same⟩

theorem join_open {pos a : SPos} {ss : List Tree} {key : Option Nat} {t : Arrival} (ne : pos ≠ [])
    (h : joinTarget body pos.dropLast ss key = some t) (o : Open body a t.1.1 t.1.2) : Around body a pos :=
  let ⟨at', pre⟩ := (resume_lands _ _ _ _ _ h).2 a o
  ⟨at', dropLast_strict ne pre⟩

/-- Where a statement that leaves its block goes: a `break` past its loop, a
`continue` to the loop's next iteration, a delivery past the initializer it
delivers to. -/
def wayOut (body : List Tree) (pos : SPos) : Option Arrival :=
  (stmtAt body pos).bind fun s0 =>
    let s := s0.stmt
    if s.prod = "break_stmt" then (enclosingLoop body pos (labelOf s.kids)).bind (followingWith body)
    else if s.prod = "continue_stmt" then
      (enclosingLoop body pos (labelOf s.kids)).bind fun q =>
        if (stmtAt body q).map (·.stmt.prod) == some "for_stmt" then some ((q, 3), []) else enterWith body q 0
    else if s.prod = "give_stmt" then (enclosingInit body pos).bind fun (q, _) => followingWith body q
    else none

theorem enclosingLoop_around {pos q : SPos} {label : Option String} (h : enclosingLoop body pos label = some q) :
    q <+: pos ∧ q ≠ pos ∧ q.length % 2 = 1 ∧ ¬ AtomicAt body q := by
  unfold enclosingLoop at h
  have pre := enclosing_prefix (List.mem_of_find?_eq_some h)
  have found := List.find?_some h
  cases eq : stmtAt body q with
  | none => simp [eq] at found
  | some s =>
    refine ⟨pre.1, pre.2, stmtAt_length _ _ _ eq, fun at' => ?_⟩
    simp only [AtomicAt, prodAt, eq, Option.map_some, Option.some.injEq] at at'
    simp [eq, at'] at found

theorem enclosingInit_around {pos q : SPos} {x : String} (h : enclosingInit body pos = some (q, x)) :
    q <+: pos ∧ q.length % 2 = 1 := by
  unfold enclosingInit at h
  obtain ⟨before, q', after, split, found, _⟩ := List.findSome?_eq_some_iff.1 h
  cases eq : stmtAt body q' with
  | none => simp [eq] at found
  | some s =>
    simp only [eq] at found
    split at found
    · cases found
      exact ⟨(enclosing_prefix (by rw [split]; simp)).1, stmtAt_length _ _ _ eq⟩
    · cases found

theorem wayOut_plain {pos : SPos} {t : Arrival} (h : wayOut body pos = some t) : Plain body t.1.1 t.1.2 := by
  unfold wayOut at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨s, _, h⟩ := h
  dsimp only at h
  split at h
  · obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.1 h
    exact (follow_lands h).1
  · split at h
    · obtain ⟨q, loop, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · cases h
        exact .inr (.inl ⟨.inr (.inr (.inl rfl)), (enclosingLoop_around loop).2.2.2⟩)
      · exact (enter_lands h).1
    · split at h
      · obtain ⟨⟨q, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
        exact (follow_lands h).1
      · cases h

theorem wayOut_open {pos a : SPos} {t : Arrival} (h : wayOut body pos = some t)
    (o : Open body a t.1.1 t.1.2) : Around body a pos := by
  unfold wayOut at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨s, _, h⟩ := h
  dsimp only at h
  split at h
  · obtain ⟨q, loop, h⟩ := Option.bind_eq_some_iff.1 h
    have q' := enclosingLoop_around loop
    exact (follow_open (ne_nil_of_odd q'.2.2.1) h o).trans q'.1
  · split at h
    · obtain ⟨q, loop, h⟩ := Option.bind_eq_some_iff.1 h
      have q' := enclosingLoop_around loop
      split at h
      · cases h
        rcases o.2 with around | ⟨same, _, atomic⟩
        · exact around.trans q'.1
        · have same : a = q := same
          exact absurd (same ▸ atomic) q'.2.2.2
      · rcases enter_open q'.2.2.1 h o with around | ⟨rfl, at'⟩
        · exact around.trans q'.1
        · exact absurd at' q'.2.2.2
    · split at h
      · obtain ⟨⟨q, x⟩, init, h⟩ := Option.bind_eq_some_iff.1 h
        have q' := enclosingInit_around init
        exact (follow_open (ne_nil_of_odd q'.2) h o).trans q'.1
      · cases h

/-! ## Transfers that stay inside -/

/-- A statement below a block is a statement of that block's list. -/
theorem stmtAt_below : ∀ (b : SPos) (body : List Tree) (j : Nat) (rest : SPos), b.length % 2 = 0 →
    stmtAt body (b ++ j :: rest) = (blockAt body b).bind (stmtAt · (j :: rest))
  | [], body, j, rest, _ => by simp [blockAt]
  | [_], _, _, _, even => by simp at even
  | i :: k :: b, body, j, rest, even => by
    have even' : b.length % 2 = 0 := by
      simp only [List.length_cons] at even
      omega
    rw [blockAt_two body i k b even']
    cases h : b ++ j :: rest with
    | nil => simp at h
    | cons x more =>
      have shape : (i :: k :: b) ++ j :: rest = i :: k :: x :: more := by simp [← h]
      rw [shape, stmtAt, ← h]
      cases body[i]? with
      | none => simp
      | some s =>
        cases hb : (blocksOf s)[k]? with
        | none => simp [hb]
        | some ss => simpa [hb] using stmtAt_below b ss j rest even'

/-- A statement inside an atomic statement is in its block. -/
theorem Around.inBlock {a pos : SPos} {s : Tree} (h : Around body a pos) (at' : stmtAt body pos = some s) :
    a ++ [0] <+: pos.dropLast := by
  obtain ⟨atomic, ⟨rest, rfl⟩, ne⟩ := h
  have odd := atomic.odd
  have odd' := stmtAt_length _ _ _ at'
  match rest, ne, at', odd' with
  | [], ne, _, _ => simp at ne
  | [k], _, _, odd' =>
    simp only [List.length_append, List.length_singleton] at odd'
    omega
  | k :: j :: more, _, at', _ =>
    have shape : a ++ k :: j :: more = (a ++ [k]) ++ j :: more := by simp
    rw [shape, stmtAt_below _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)] at at'
    cases block : blockAt body (a ++ [k]) with
    | none => simp [block] at at'
    | some ss =>
      cases atomic_block block atomic
      rw [shape, List.dropLast_append_cons]
      exact List.prefix_append _ _

/-- A transfer inside an atomic statement's block arrives where the statement
is open. -/
theorem resume_inside {a : SPos} (atomic : AtomicAt body a) : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat)
    (t : Arrival), b.length % 2 = 0 → a <+: b → resumeCore body fuel here b i = some t →
      Open body a t.1.1 t.1.2 := by
  have odd := atomic.odd
  intro fuel
  induction fuel with
  | zero => intro here b i t _ _ h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b i t even inside h
    have below : ∀ (j phase : Nat), closedPhase phase = false → Open body a (b ++ [j]) phase := by
      intro j phase notClosed
      refine ⟨notClosed, .inl ⟨atomic, inside.trans (List.prefix_append _ _), fun e => ?_⟩⟩
      have := inside.length_le
      rw [e, List.length_append, List.length_singleton] at this
      omega
    -- The statement whose block it is: the atomic one, or one inside it.
    have over : ∀ p, prodAt body b.dropLast = some p → p ≠ "atomic_stmt" → Around body a b.dropLast := by
      intro p prod ne
      have ne' : a ≠ b.dropLast := by
        rintro rfl
        exact not_atomic_of prod ne atomic
      refine ⟨atomic, ?_, ne'⟩
      have ne0 : b ≠ [] := by
        rintro rfl
        exact absurd (List.prefix_nil.1 inside) (ne_nil_of_odd odd)
      have split := List.dropLast_concat_getLast ne0
      have pre := inside
      rw [← split] at pre
      refine prefix_snoc pre fun e => ?_
      rw [split] at e
      rw [e] at odd
      omega
    rw [resumeCore] at h
    cases block : blockAt body b with
    | none => simp [block] at h
    | some ss =>
      simp only [block] at h
      have joined : ∀ (k : Option Nat) (more : List Passed) (r : Option Arrival),
          (if here = true then
            match joinsAt body b ss k with
            | s :: _ => some ((b ++ [s], 5), more)
            | [] => r
          else r) = some t → (r = some t → Open body a t.1.1 t.1.2) → Open body a t.1.1 t.1.2 := by
        intro k more r h good
        split at h
        · split at h
          · cases h
            exact below _ 5 rfl
          · exact good h
        · exact good h
      cases key : firstRunnable (ss.drop i) i with
      | some j =>
        simp only [key] at h
        refine joined (some j) _ _ h fun h' => ?_
        cases h'
        exact below _ 0 rfl
      | none =>
        simp only [key] at h
        refine joined none _ _ h fun h' => ?_
        clear h joined
        have climbs : ∀ p r, prodAt body b.dropLast = some p → p ≠ "atomic_stmt" →
            resumeCore body fuel true b.dropLast.dropLast (b.dropLast.getLast?.getD 0 + 1) = some r →
              Open body a r.1.1 r.1.2 := by
          intro p r prod ne inner
          have around := over p prod ne
          have odd' : b.dropLast.length % 2 = 1 := by
            unfold prodAt at prod
            cases eq : stmtAt body b.dropLast with
            | none => simp [eq] at prod
            | some s => exact stmtAt_length _ _ _ eq
          refine ih true _ _ r (by rw [List.length_dropLast]; omega) ?_ inner
          have split := List.dropLast_concat_getLast (ne_nil_of_odd odd')
          have pre := around.2.1
          rw [← split] at pre
          exact prefix_snoc pre (by rw [split]; exact around.2.2)
        split at h'
        · cases h'
        · split at h'
          · rename_i prod
            split at h'
            · rw [Option.map_eq_some_iff] at h'
              obtain ⟨r, inner, rfl⟩ := h'
              exact ih true b 0 r even inside inner
            · cases h'
              exact ⟨rfl, .inl (over _ prod (by decide))⟩
          · rename_i prod
            cases h'
            exact ⟨rfl, .inl (over _ prod (by decide))⟩
          · rename_i prod
            cases h'
            by_cases same : a = b.dropLast
            · exact ⟨rfl, .inr ⟨same, .inr (.inr rfl), atomic⟩⟩
            · refine ⟨rfl, .inl ⟨atomic, ?_, same⟩⟩
              have ne0 : b ≠ [] := by
                rintro rfl
                exact absurd (List.prefix_nil.1 inside) (ne_nil_of_odd odd)
              have split := List.dropLast_concat_getLast ne0
              have pre := inside
              rw [← split] at pre
              refine prefix_snoc pre fun e => ?_
              rw [split] at e
              rw [e] at odd
              omega
          · rename_i prod
            rw [Option.map_eq_some_iff] at h'
            obtain ⟨r, inner, rfl⟩ := h'
            exact climbs _ r prod (by decide) inner
          · rename_i prod
            rw [Option.map_eq_some_iff] at h'
            obtain ⟨r, inner, rfl⟩ := h'
            exact climbs _ r prod (by decide) inner
          · cases h'

theorem follow_inside {pos a : SPos} {s : Tree} {t : Arrival} (at' : stmtAt body pos = some s)
    (around : Around body a pos) (h : followingWith body pos = some t) : Open body a t.1.1 t.1.2 := by
  have odd := stmtAt_length _ _ _ at'
  exact resume_inside around.1 _ _ _ _ _ (by rw [List.length_dropLast]; omega)
    ((List.prefix_append a [0]).trans (around.inBlock at')) h

theorem enter_inside {pos a : SPos} {k : Nat} {s : Tree} {t : Arrival} (at' : stmtAt body pos = some s)
    (around : Around body a pos ∨ a = pos ∧ AtomicAt body a) (h : enterWith body pos k = some t) :
    Open body a t.1.1 t.1.2 := by
  have odd := stmtAt_length _ _ _ at'
  have pre : a <+: pos ++ [k] := by
    rcases around with around | ⟨rfl, _⟩
    · exact around.2.1.trans (List.prefix_append _ _)
    · exact List.prefix_append _ _
  exact resume_inside (around.elim (·.1) (·.2)) _ _ _ _ _
    (by rw [List.length_append, List.length_singleton]; omega) pre h

theorem join_inside {pos a : SPos} {ss : List Tree} {key : Option Nat} {s : Tree} {t : Arrival}
    (at' : stmtAt body pos = some s) (around : Around body a pos)
    (h : joinTarget body pos.dropLast ss key = some t) : Open body a t.1.1 t.1.2 := by
  have odd := stmtAt_length _ _ _ at'
  exact resume_inside around.1 _ _ _ _ _ (by rw [List.length_dropLast]; omega)
    ((List.prefix_append a [0]).trans (around.inBlock at')) h

/-- A transfer to a point where the innermost atomic statement around its
source is open does not leave it. -/
theorem no_leave {pos a q : SPos} {phase : Nat} {s : Tree} (around : atomicAround body pos = some a)
    (at' : stmtAt body q = some s) (plain : Plain body q phase) (o : Open body a q phase) :
    leavesAtomic body pos q phase = false := by
  simp only [leavesAtomic, around, inBlock, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  rcases o.2 with inside | ⟨same, held, atomic⟩
  · have pre := inside.inBlock at'
    have odd := stmtAt_length _ _ _ at'
    have le := pre.length_le
    rw [List.length_dropLast] at le
    exact .inl ⟨by omega, (List.prefix_iff_eq_take.1 (pre.trans (List.dropLast_prefix _))).symm⟩
  · exact .inr ⟨same.symm, plain.ends (same ▸ atomic) (by omega)⟩

/-- A transfer that does not leave the atomic statement around its source
arrives where the statement is open. -/
theorem stays_open {pos a q : SPos} {phase : Nat} (around : atomicAround body pos = some a)
    (stays : leavesAtomic body pos q phase = false) (plain : Plain body q phase) : Open body a q phase := by
  have at' := (around_of around).1
  refine ⟨plain.notClosed, ?_⟩
  simp only [leavesAtomic, around, inBlock, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at stays
  rcases stays with ⟨lt, pre⟩ | ⟨rfl, seven⟩
  · refine .inl ⟨at', (List.prefix_append a [0]).trans (pre ▸ List.take_prefix _ _), fun e => ?_⟩
    rw [← e, List.length_append] at lt
    omega
  · exact .inr ⟨rfl, .inr (.inr seven), at'⟩

theorem wayOut_not_atomic {pos : SPos} {t : Arrival} (h : wayOut body pos = some t) : ¬ AtomicAt body pos := by
  intro atomic
  unfold AtomicAt prodAt at atomic
  unfold wayOut at h
  cases eq : stmtAt body pos with
  | none => simp [eq] at atomic
  | some s =>
    have prod : s.stmt.prod = "atomic_stmt" := by simpa [eq] using atomic
    simp [eq, prod] at h

end Kernel.DescribeProof.AtomicPoints
