module

public import Whitefoot.DescribeProof.Forms.Returning.ScopeFrom
public import Whitefoot.DescribeProof.Forms.Returning.ScopeRows
public import Whitefoot.SourceStarts

/-!
# The points where a binding has to be in the state (part L8, #2124)

A binding is due at a point (`Due`) where it is in scope there and bound before
(`Settled`), or where it is bound already though the statement's scope does not
name it yet: the result of a call after its return (`Taken`), and the value a
delivery made on its way to the statement that takes it (`Given`). The last two
kinds of point are ones no edge goes to: a jump past the end of an atomic block
that it does not leave (`Stuck`), and a test's edge past the last block of the
statement whose value it is (`Past`).

For each way an edge goes on, a lemma says that a binding due where the edge
arrives does not leave on it, and is due where the edge starts or is one the
edge binds (`flow_next`, `flow_enter`, `flow_later`, `flow_jump`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Scope

open _root_.Kernel.DescribeProof.Formed
open _root_.Kernel.FormsProof (leavingScope)
open _root_.Kernel.OwedJoins

variable {deferred : Tree → Prop}

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pos q : SPos} {s s0 : Tree} {z : String} {k phase : Nat}

/-! ## The points -/

/-- Where a delivery, a break or a continue goes on. -/
def jump (f : SourceFn) (pos : SPos) (s : Tree) : Option Arrival :=
  if s.prod = "give_stmt" then (enclosingInit f.body pos).bind fun (q, _) => followingWith f.body q
  else if s.prod = "break_stmt" then
    (enclosingLoop f.body pos (labelOf s.kids)).bind fun q => followingWith f.body q
  else if s.prod = "continue_stmt" then
    (enclosingLoop f.body pos (labelOf s.kids)).bind fun q =>
      if (stmtAt f.body q).map (·.stmt.prod) == some "for_stmt" then some ((q, 3), [])
      else enterWith f.body q 0
  else none

/-- A target delivers the tuple to a hidden slot. Its individual
bindings are made by the resumed row, not by the call edge. -/
def deferredTuple (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (s : Tree) : Prop :=
  (formOf s).any (·.2 == "tuple") = true ∧ ∃ dc,
    ((s.kids.find? (·.prod == "call")).bind fun c => declaredCall? prm sp src f.name (.node "expr" [c])) = some dc ∧
    ∃ t, dc.way = .target t

/-- The result of a call that has returned, which the statement binds. -/
def Taken (deferred : Tree → Prop) (f : SourceFn) (z : String) (pos : SPos) (s0 s : Tree) (phase : Nat) : Prop :=
  phase = 1 ∧ z ∈ own f pos ∧ s.prod = "let_stmt" ∧ valueForm? s = none ∧ propagated? s = none ∧
    spawnBinding? s0 = none ∧ ¬ deferred s

/-- The value of a delivery, which the statement around it binds. -/
def Given (f : SourceFn) (z : String) (pos : SPos) (s : Tree) (phase : Nat) : Prop :=
  (phase = 1 ∨ phase = 12 ∨ phase = 13) ∧ s.prod = "give_stmt" ∧
    ∃ q x, enclosingInit f.body pos = some (q, x) ∧ z ∈ own f q

/-- The end of an atomic block, at a jump that stays in the block. -/
def Stuck (f : SourceFn) (pos : SPos) (s : Tree) (phase : Nat) : Prop :=
  (phase = 12 ∨ phase = 13) ∧ ∃ t, jump f pos s = some t ∧ leavesAtomic f.body pos t.1.1 t.1.2 = false

/-- A test's edge past the last block, of the statement that binds the value. -/
def Past (f : SourceFn) (z : String) (pos : SPos) (s : Tree) (phase : Nat) : Prop :=
  20 ≤ phase ∧ z ∈ own f pos ∧ (blocksOf s).length ≤ phase - 20

/-- The binding has to be in the state at the point. A statement's second row
is read at the point of its first. -/
def Due (deferred : Tree → Prop) (f : SourceFn) (z : String) (pos : SPos) (phase : Nat) : Prop :=
  Settled f z pos (if phase = afterPartMove then 0 else phase) ∨
    ∃ s0, stmtAt f.body pos = some s0 ∧
      (Taken deferred f z pos s0 (RootTypes.rowStmt f pos s0) phase ∨ Given f z pos (RootTypes.rowStmt f pos s0) phase ∨
        Stuck f pos (RootTypes.rowStmt f pos s0) phase ∨ Past f z pos (RootTypes.rowStmt f pos s0) phase)

/-- The first and the second row of a statement ask the same. -/
theorem due_second (h : Due deferred f z pos 0) : Due deferred f z pos afterPartMove := by
  rcases h with h | ⟨_, _, h | h | h | h⟩
  · exact .inl (by rw [ite_eq_left rfl]; rwa [ite_eq_right (by decide)] at h)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)

theorem due_first (h : Due deferred f z pos afterPartMove) : Due deferred f z pos 0 := by
  rcases h with h | ⟨_, _, h | h | h | h⟩
  · exact .inl (by rw [ite_eq_right (by decide)]; rwa [ite_eq_left rfl] at h)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)

/-- A binding in scope where an edge arrives does not leave on it. -/
theorem not_leaving {est : List String} {pos' : SPos} {phase' : Nat} (h : z ∈ leavingScope f pos' phase') :
    z ∉ leavingRootsBy posInfo f pos phase pos' phase' est := by
  intro mem
  unfold leavingRootsBy at mem
  dsimp only at mem
  have no := (List.mem_filter.1 mem).2
  unfold leavingScope at h
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at no
  exact no h

section Names

variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
include reads hf

/-- Where control comes to from another statement, a binding is due only if it
is settled. -/
theorem due_landed (between : RootTypes.Between f.body q phase) (h : Due deferred f z q phase) : Settled f z q phase := by
  obtain ⟨low, one⟩ := between
  rcases h with h | ⟨s0, stands, h⟩
  · rwa [ite_eq_right (by unfold afterPartMove; omega)] at h
  have B := row_binds reads hf stands
  have loop : phase = 1 → s0.stmt.prod = "loop_stmt" := fun e => by
    have := one e
    unfold prodAt at this
    rw [stands] at this
    exact Option.some.inj this
  rcases h with ⟨one', _, kind, _⟩ | ⟨at_, kind, _⟩ | ⟨at_, _⟩ | ⟨at_, _⟩
  · rw [B.prod, loop one'] at kind
    exact absurd kind (by decide)
  · rcases at_ with one' | e | e
    · rw [B.prod, loop one'] at kind
      exact absurd kind (by decide)
    · omega
    · omega
  · omega
  · omega

/-- A binding based at a statement is due at the points of the statement where
its scope is that of its start. -/
theorem due_based (stands : stmtAt f.body pos = some s0) (five : phase ≠ 5) (six : phase ≠ 6)
    (stays : [4, 9, 12, 13, 14].contains phase = false ∨ atomicAround f.body pos = none) (h : Based f z pos) :
    Due deferred f z pos phase := by
  have bare : s0.stmt.stmt = s0.stmt := RootTypes.stmt_same (RootTypes.stmt_bare_at reads hf stands)
  have no : z ∉ own f pos := fun mem => own_apart reads hf mem stands ⟨[], (List.append_nil _).symm⟩ h.1
  refine .inl ?_
  split
  · exact based_settled stands bare no (by decide) (by decide) (.inl (by decide)) h
  · exact based_settled stands bare no five six stays h

end Names

/-! ## Statements without arms -/

/-- A production that writes no arm has none. -/
theorem no_arms {p : String}
    (none_ : (grammar.all fun pr => pr.name != p || decide (RootTypes.mostE ["arm"] pr.rhs = 0)) = true)
    {ks : List Tree} (d : RootTypes.Derived (.node p ks)) : ks.filter (·.prod == "arm") = [] := by
  obtain ⟨pr, hp, shape⟩ := d
  have hm := DeliveryProof.production_mem hp
  have zero := List.all_eq_true.1 none_ pr hm.1
  rw [hm.2] at zero
  have zero : RootTypes.mostE ["arm"] pr.rhs = 0 := by simpa using zero
  have le := RootTypes.shapes_most (S := ["arm"]) (by decide) shape (by omega)
  have nil : RootTypes.among ["arm"] ks = [] := List.length_eq_zero_iff.1 (by omega)
  refine List.filter_eq_nil_iff.2 fun k mem is => ?_
  refine List.filter_eq_nil_iff.1 nil k mem ?_
  show ["arm"].contains k.prod = true
  rw [show k.prod = "arm" from eq_of_beq is]
  decide

/-- A statement whose form writes no arm binds nothing in its blocks, but for a
counted loop and an atomic statement. -/
theorem bound_none {p : String} {blk : SPos} (derived : RootTypes.Each RootTypes.Derived s0.stmt)
    (bare : s0.stmt.stmt = s0.stmt)
    (form : ((valueForm? s0.stmt).getD s0.stmt).prod = p) (word : p ≠ "")
    (none_ : (grammar.all fun pr => pr.name != p || decide (RootTypes.mostE ["arm"] pr.rhs = 0)) = true)
    (plain : s0.stmt.prod ≠ "for_stmt") (still : s0.stmt.prod ≠ "atomic_stmt") : boundIn s0 k blk = [] := by
  have arms : armsOf s0.stmt = [] := by
    have inner : RootTypes.Each RootTypes.Derived ((valueForm? s0.stmt).getD s0.stmt) := by
      cases value : valueForm? s0.stmt with
      | none => exact derived
      | some v => exact StatementNodes.down_value (RootTypes.each_down RootTypes.Derived) derived value
    obtain ⟨ks, eq⟩ := RootTypes.node_of form word
    unfold armsOf
    dsimp only
    rw [bare]
    rw [eq] at inner ⊢
    exact no_arms none_ inner.self
  unfold boundIn bindsIn
  dsimp only
  rw [ite_eq_right (by simpa using plain), ite_eq_right (by simpa using still), arms]
  rfl

theorem loop_no_arm :
    (grammar.all fun pr => pr.name != "loop_stmt" || decide (RootTypes.mostE ["arm"] pr.rhs = 0)) = true := by
  decide +kernel

theorem if_no_arm :
    (grammar.all fun pr => pr.name != "if_stmt" || decide (RootTypes.mostE ["arm"] pr.rhs = 0)) = true := by
  decide +kernel

theorem value_if_no_arm :
    (grammar.all fun pr => pr.name != "value_if" || decide (RootTypes.mostE ["arm"] pr.rhs = 0)) = true := by
  decide +kernel

/-! ## Where a jump goes on -/

/-- A statement inside its atomic block is no point the block's end leads to. -/
theorem here_stays {p : Nat} (stands : stmtAt f.body pos = some s0) : leavesAtomic f.body pos pos p = false := by
  unfold leavesAtomic
  cases around : atomicAround f.body pos with
  | none => rfl
  | some a =>
    obtain ⟨_, c, ne, shape⟩ := atomicAround_shape stands around
    have : inBlock (a ++ [0]) pos = true := by
      have split : a ++ 0 :: c = (a ++ [0]) ++ c := by simp
      rw [shape, split]
      have some_ : 0 < c.length := List.length_pos_iff.2 ne
      simp only [inBlock, List.length_append, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨by omega, List.take_left' (by simp)⟩
    dsimp only
    rw [this]
    rfl

/-- An edge to a later point of the statement goes there. -/
theorem through_own {p : Nat} {passed : List Passed} (stands : stmtAt f.body pos = some s0) :
    throughCompletion f.body pos phase ((pos, p), passed) = ((pos, p), passed) :=
  through_stays (here_stays stands)

/-- What encloses a statement is outside the atomic block around it, or the
statement is inside an atomic block that holds the other. -/
theorem around_split {a : SPos} {t : Tree} (stands : stmtAt f.body pos = some s0)
    (around : atomicAround f.body pos = some a) (outer : q ∈ enclosing pos) (at_ : stmtAt f.body q = some t)
    (kind : t.stmt.prod ≠ "atomic_stmt") :
    (∃ d, d ≠ [] ∧ a = q ++ d) ∨ ∃ d, d ≠ [] ∧ q = a ++ 0 :: d := by
  obtain ⟨prod, c, ne, shape⟩ := atomicAround_shape stands around
  obtain ⟨u, atA, kindA⟩ := Option.map_eq_some_iff.1 prod
  have oddA := stmtAt_length _ _ _ atA
  obtain ⟨r, neR, shapeR, oddQ⟩ := mem_enclosing outer
  rcases List.append_eq_append_iff.1 (shape.symm.trans shapeR) with ⟨d, eq, rest⟩ | ⟨d, eq, rest⟩
  · cases d with
    | nil =>
      rw [List.append_nil] at eq
      rw [eq, atA] at at_
      cases at_
      exact absurd kindA kind
    | cons x d =>
      have head : x = 0 := (List.cons.inj rest).1.symm
      subst head
      refine .inr ⟨d, fun none_ => ?_, eq⟩
      subst none_
      rw [eq, List.length_append, List.length_singleton] at oddQ
      omega
  · cases d with
    | nil =>
      rw [List.append_nil] at eq
      rw [← eq, atA] at at_
      cases at_
      exact absurd kindA kind
    | cons x d => exact .inl ⟨x :: d, by simp, eq⟩

/-- A walk from inside the atomic block does not leave it. -/
theorem walk_stays {a b : SPos} {fuel i : Nat} {here : Bool} {t : Arrival}
    (stands : stmtAt f.body pos = some s0)
    (around : atomicAround f.body pos = some a) (even : b.length % 2 = 0) (inside : ∃ c, b = a ++ 0 :: c)
    (h : resumeCore f.body fuel here b i = some t) : leavesAtomic f.body pos t.1.1 t.1.2 = false := by
  obtain ⟨atomic, _⟩ := atomicAround_shape stands around
  unfold leavesAtomic
  rw [around]
  dsimp only
  rcases resume_stays atomic fuel here b i t inside even h with ⟨c, ne, eq⟩ | eq
  · have : inBlock (a ++ [0]) t.1.1 = true := by
      have split : a ++ 0 :: c = (a ++ [0]) ++ c := by simp
      rw [eq, split]
      have some_ : 0 < c.length := List.length_pos_iff.2 ne
      simp only [inBlock, List.length_append, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨by omega, List.take_left' (by simp)⟩
    rw [this]
    rfl
  · rw [eq]
    simp

/-- What is in scope before a statement around `pos` is in scope at `pos`, and,
where a walk from there leaves the atomic block, before the block. -/
def Reach (f : SourceFn) (z : String) (pos : SPos) (t : Arrival) : Prop :=
  z ∈ rootsBefore f pos ∧
    (leavesAtomic f.body pos t.1.1 t.1.2 = true → ∀ a, atomicAround f.body pos = some a → z ∈ rootsBefore f a)

theorem before_reach {u : Arrival} {t : Tree} {b : SPos} {fuel i : Nat} {here : Bool}
    (stands : stmtAt f.body pos = some s0) (outer : q ∈ enclosing pos) (at_ : stmtAt f.body q = some t)
    (kind : t.stmt.prod ≠ "atomic_stmt") (from_ : b = q.dropLast ∨ ∃ n, b = q ++ [n])
    (h : resumeCore f.body fuel here b i = some u)
    (mem : z ∈ rootsBefore f q) : Reach f z pos u := by
  obtain ⟨r, ne, shape, odd⟩ := mem_enclosing outer
  refine ⟨?_, fun leaves a around => ?_⟩
  · rw [shape] at stands ⊢
    exact before_under r odd stands z mem
  obtain ⟨prod, _⟩ := atomicAround_shape stands around
  obtain ⟨v, atA, _⟩ := Option.map_eq_some_iff.1 prod
  rcases around_split stands around outer at_ kind with ⟨d, _, eq⟩ | ⟨d, some_, eq⟩
  · rw [eq] at atA ⊢
    exact before_under d odd atA z mem
  · have oddA := stmtAt_length _ _ _ atA
    have inside : (∃ c, b = a ++ 0 :: c) ∧ b.length % 2 = 0 := by
      rcases from_ with rfl | ⟨n, rfl⟩
      · refine ⟨⟨d.dropLast, ?_⟩, by simp only [List.length_dropLast]; omega⟩
        have shape' : q = (a ++ 0 :: d.dropLast) ++ [d.getLast some_] := by
          rw [eq]
          conv => lhs; rw [← List.dropLast_concat_getLast some_]
          simp
        rw [shape', List.dropLast_concat]
      · exact ⟨⟨d ++ [n], by simp [eq]⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    rw [walk_stays stands around inside.2 inside.1 h] at leaves
    cases leaves

/-- What is in scope at the update of a counted loop is in scope at each
continue to it, and before an atomic block the continue leaves. -/
theorem update_reach {t : Tree} (stands : stmtAt f.body pos = some s0) (outer : q ∈ enclosing pos)
    (at_ : stmtAt f.body q = some t) (kind : t.stmt.prod = "for_stmt") {passed : List Passed}
    (mem : z ∈ scopeOfPoint f q 2) : Reach f z pos ((q, 3), passed) := by
  obtain ⟨r, ne, shape, odd⟩ := mem_enclosing outer
  -- What the loop's block starts with is in scope at each statement in it.
  have below : ∀ {p : SPos} {u : Tree} {d : SPos}, stmtAt f.body p = some u → d ≠ [] → p = q ++ d →
      p.length % 2 = 1 → z ∈ rootsBefore f p := by
    intro p u d atP some_ eq oddP
    subst eq
    cases d with
    | nil => exact absurd rfl some_
    | cons n d =>
      have more : d ≠ [] := fun e => by
        rw [e, List.length_append, List.length_singleton] at oddP
        omega
      obtain ⟨ss, block⟩ := under_block q f.body n d u odd atP
      have one : n = 0 := by
        rw [blockAt_snoc, at_, Option.bind_some] at block
        have value : valueForm? t.stmt = none := by simp [valueForm?, kind]
        simp only [blocksOf, value, formBlocks, kind] at block
        cases n with
        | zero => rfl
        | succ n => simp at block
      subst one
      have blk := block
      rw [blockAt_snoc, at_, Option.bind_some] at blk
      exact inside_before odd more atP ((header_inside at_ (.inl kind) blk).1 mem)
  refine ⟨below stands ne shape (stmtAt_length _ _ _ stands), fun leaves a around => ?_⟩
  obtain ⟨prod, _⟩ := atomicAround_shape stands around
  obtain ⟨v, atA, _⟩ := Option.map_eq_some_iff.1 prod
  rcases around_split stands around outer at_ (by rw [kind]; decide) with ⟨d, some_, eq⟩ | ⟨d, some_, eq⟩
  · exact below atA some_ eq (stmtAt_length _ _ _ atA)
  · unfold leavesAtomic at leaves
    rw [around] at leaves
    dsimp only at leaves
    have : inBlock (a ++ [0]) q = true := by
      have split : a ++ 0 :: d = (a ++ [0]) ++ d := by simp
      rw [eq, split]
      have len : 0 < d.length := List.length_pos_iff.2 some_
      simp only [inBlock, List.length_append, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨by omega, List.take_left' (by simp)⟩
    rw [this] at leaves
    cases leaves

/-- A binding settled where a jump goes on is in scope at the jump, and owed no
join there, or it is the one the jump delivers. -/
theorem jump_settled (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {t : Arrival}
    (stands : stmtAt f.body pos = some s0) (kind : s.prod = s0.stmt.prod)
    (labels : s.prod = "break_stmt" ∨ s.prod = "continue_stmt" → labelOf s.kids = labelOf s0.stmt.kids)
    (h : jump f pos s = some t) (at_ : Settled f z t.1.1 t.1.2) :
    (s.prod = "give_stmt" ∧ ∃ q x, enclosingInit f.body pos = some (q, x) ∧ z ∈ own f q) ∨
      (Reach f z pos t ∧ ∀ x, Owed f.body pos 0 x → z ∉ own f x) := by
  unfold jump at h
  split at h
  · next give =>
    obtain ⟨⟨q, x⟩, init, h⟩ := Option.bind_eq_some_iff.1 h
    have h : followingWith f.body q = some t := h
    obtain ⟨outer, u, v, atQ, value⟩ := enclosingInit_mem init
    rcases follow_settled atQ h at_ with ⟨mine, _⟩ | based
    · exact .inl ⟨give, q, x, init, mine⟩
    · have still : u.stmt.prod ≠ "atomic_stmt" := fun e => by simp [valueForm?, e] at value
      exact .inr ⟨before_reach stands outer atQ still (.inl rfl) h based.1, fun x owes =>
        based.2 x ((init_owed stands (kind.symm.trans give) init).1 owes)⟩
  · split at h
    · next break_ =>
      obtain ⟨q, loop, h⟩ := Option.bind_eq_some_iff.1 h
      rw [labels (.inl break_)] at loop
      obtain ⟨outer, u, atQ, prods⟩ := enclosingLoop_mem loop
      have still : u.stmt.prod ≠ "atomic_stmt" := fun e => by rcases prods with p | p <;> simp [p] at e
      have plain : u.stmt.prod ≠ "let_stmt" := fun e => by rcases prods with p | p <;> simp [p] at e
      rcases follow_settled atQ h at_ with ⟨mine, _⟩ | based
      · rw [own_none atQ plain] at mine
        cases mine
      · exact .inr ⟨before_reach stands outer atQ still (.inl rfl) h based.1, fun x owes =>
          based.2 x ((loop_owed stands (.inl (kind.symm.trans break_)) loop).1 owes)⟩
    · split at h
      · next continue_ =>
        obtain ⟨q, loop, h⟩ := Option.bind_eq_some_iff.1 h
        rw [labels (.inr continue_)] at loop
        obtain ⟨outer, u, atQ, prods⟩ := enclosingLoop_mem loop
        have still : u.stmt.prod ≠ "atomic_stmt" := fun e => by rcases prods with p | p <;> simp [p] at e
        have owed := fun x => loop_owed (x := x) stands (.inr (kind.symm.trans continue_)) loop
        split at h
        · next counted =>
          cases h
          dsimp only at at_
          have counted : u.stmt.prod = "for_stmt" := by simpa [atQ] using counted
          refine .inr ⟨update_reach stands outer atQ counted ?_, fun x owes =>
            at_.2.2 x ((owed_plain (by decide) (by decide)).2 ((owed x).1 owes))⟩
          have mem := at_.1
          rw [mem_phase atQ (by decide) (by decide) (by decide) (by decide) (.inl (by decide)),
            ite_eq_left (by decide)] at mem
          exact mem
        · next plain =>
          have plain : u.stmt.prod = "loop_stmt" := by
            rcases prods with p | p
            · exact p
            · exact absurd (by simp [atQ, p]) plain
          obtain ⟨_, bound_ | caught | based⟩ := enter_settled atQ h at_
          · have none_ : boundIn u 0 (q ++ [0]) = [] :=
              bound_none (RootTypes.stmt_derived reads hf atQ)
                (RootTypes.stmt_same (RootTypes.stmt_bare_at reads hf atQ)) (by
                  have value : valueForm? u.stmt = none := by simp [valueForm?, plain]
                  rw [value]
                  exact plain) (by decide) loop_no_arm (by rw [plain]; decide) (by rw [plain]; decide)
            rw [none_] at bound_
            cases bound_
          · unfold captured at caught
            simp [plain] at caught
          · exact .inr ⟨before_reach stands outer atQ still (.inr ⟨0, rfl⟩) h based.1, fun x owes =>
              based.2 x ((owed x).1 owes)⟩
      · cases h

/-! ## What an edge carries to where it goes -/

/-- A binding settled at a later point of a statement is based there, but for
what the statement binds for its blocks. -/
theorem settled_based (stands : stmtAt f.body pos = some s0) (five : phase ≠ 5) (six : phase ≠ 6)
    (away : [4, 9, 12, 13, 14].contains phase = false) (h : Settled f z pos phase) :
    Based f z pos ∨
      (20 ≤ phase ∧ z ∈ (boundIn s0.stmt (phase - 20) (pos ++ [phase - 20])).map (·.2)) ∨
      (2 ≤ phase ∧ ((s0.stmt.prod = "for_stmt" ∧
          (z ∈ (boundIn s0 0 (pos ++ [0])).map (·.2) ∨ z ∈ captured s0 pos)) ∨
        (s0.stmt.prod = "atomic_stmt" ∧ z ∈ (boundIn s0 0 (pos ++ [0])).map (·.2)))) := by
  obtain ⟨mem, no, owes⟩ := h
  have no : z ∉ own f pos := (no.resolve_left five).resolve_left six
  have owes := owed_same (phase' := 0) five six (by decide) (by decide) owes
  have back : z ∈ own f pos ∨ z ∈ rootsBefore f pos → Based f z pos := fun h => ⟨h.resolve_left no, owes⟩
  by_cases zero : phase = 0
  · rw [zero] at mem
    exact .inl ⟨(start_mem stands mem).1, owes⟩
  by_cases high : 20 ≤ phase
  · obtain ⟨i, info, stmt, here, header, _⟩ := info_at stands
    unfold leavingScope at mem
    rw [ite_eq_right (by simpa using zero)] at mem
    unfold pointScopeBy at mem
    rw [ite_eq_left (by unfold leavePhase; omega), info] at mem
    dsimp only at mem
    split at mem
    · rw [header] at mem
      rcases mem_header stands mem with h | h
      · exact .inl (back h)
      · exact .inr (.inr ⟨by omega, h⟩)
    · rcases List.mem_append.1 mem with h | h
      · rw [stmt] at h
        exact .inr (.inl ⟨high, h⟩)
      · rw [here] at h
        exact .inl (back (mem_here stands (List.mem_of_mem_drop h)))
  · rw [mem_phase stands (by omega) zero five six (.inl away)] at mem
    split at mem
    · rcases mem_header stands mem with h | h
      · exact .inl (back h)
      · exact .inr (.inr ⟨by assumption, h⟩)
    · exact .inl (back (mem_here stands mem))

/-- Where an edge from the point goes on to `q`, a binding due there does not
leave on it, and is due at the point or `binds` holds. -/
def Flows (deferred : Tree → Prop) (f : SourceFn) (z : String) (pos : SPos) (phase : Nat) (est : List String) (q : Option Arrival)
    (binds : Prop) : Prop :=
  ∀ a, q = some a →
    Due deferred f z (throughCompletion f.body pos phase a).1.1 (throughCompletion f.body pos phase a).1.2 →
      z ∉ leavingRootsBy posInfo f pos phase (throughCompletion f.body pos phase a).1.1
          (throughCompletion f.body pos phase a).1.2 est ∧
        (Due deferred f z pos phase ∨ binds)

theorem Flows.more {est : List String} {q : Option Arrival} {b c : Prop} (h : Flows deferred f z pos phase est q b)
    (to : b → c) :
    Flows deferred f z pos phase est q c := fun a eq due => (h a eq due).imp_right (Or.imp_right to)

theorem flows_none {est : List String} {b : Prop} : Flows deferred f z pos phase est none b := fun _ h => by cases h

/-- A phase at which the scope of a statement is that of its start. -/
def Open (f : SourceFn) (pos : SPos) (phase : Nat) : Prop :=
  phase ≠ 5 ∧ phase ≠ 6 ∧ ([4, 9, 12, 13, 14].contains phase = false ∨ atomicAround f.body pos = none)

theorem open_lit {phase : Nat} (h : (phase != 5 && phase != 6 && ![4, 9, 12, 13, 14].contains phase) = true) :
    Open f pos phase := by
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, .inl h.2⟩

section Flow

variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
include reads hf

theorem flow_next {est : List String} (stands : stmtAt f.body pos = some s0) (at_ : Open f pos phase) :
    Flows deferred f z pos phase est (followingWith f.body pos) (z ∈ own f pos ∧ spawnBinding? s0 = none) := by
  intro a h due
  rw [through_stays (following_stays stands h)] at due ⊢
  have settled := due_landed reads hf (RootTypes.resume_between _ _ _ _ _ _ h) due
  exact ⟨not_leaving settled.1, (follow_settled stands h settled).elim .inr fun b =>
    .inl (due_based reads hf stands at_.1 at_.2.1 at_.2.2 b)⟩

theorem flow_enter {est : List String} (stands : stmtAt f.body pos = some s0) (at_ : Open f pos phase) :
    Flows deferred f z pos phase est (enterWith f.body pos k) (k < (blocksOf s0).length ∧
      (z ∈ (boundIn s0 k (pos ++ [k])).map (·.2) ∨ z ∈ captured s0 pos)) := by
  intro a h due
  rw [through_stays (enter_stays stands h)] at due ⊢
  have settled := due_landed reads hf (RootTypes.resume_between _ _ _ _ _ _ h) due
  obtain ⟨lt, from_⟩ := enter_settled stands h settled
  refine ⟨not_leaving settled.1, ?_⟩
  rcases from_ with h | h | h
  · exact .inr ⟨lt, .inl h⟩
  · exact .inr ⟨lt, .inr h⟩
  · exact .inl (due_based reads hf stands at_.1 at_.2.1 at_.2.2 h)

/-- What the edge `k` of a test has to bind. -/
def Tested (f : SourceFn) (z : String) (pos : SPos) (s0 : Tree) (k : Nat) : Prop :=
  (k < (blocksOf s0).length ∧ (z ∈ (boundIn s0 k (pos ++ [k])).map (·.2) ∨ z ∈ captured s0 pos)) ∨
    ((blocksOf s0).length ≤ k ∧ z ∈ own f pos)

theorem flow_test {est : List String} (stands : stmtAt f.body pos = some s0) (at_ : Open f pos phase)
    (B : SameBinds s0 s) :
    Flows deferred f z pos phase est (testEdge f.body pos s (followingWith f.body pos) k) (Tested f z pos s0 k) := by
  unfold testEdge
  split
  · exact (flow_enter reads hf stands at_).more .inl
  · next lt =>
    rw [B.blocks] at lt
    exact (flow_next reads hf stands at_).more fun h => .inr ⟨by omega, h.1⟩

/-- An edge to a later point of the statement. -/
theorem flow_later {est : List String} {p : Nat} {passed : List Passed} (stands : stmtAt f.body pos = some s0)
    (at_ : Open f pos phase) (low : p < 11) (one : p ≠ 1) (zero : p ≠ 0) (to : Open f pos p)
    (end_ : [4, 9, 12, 13, 14].contains p = false) :
    Flows deferred f z pos phase est (some ((pos, p), passed)) ((s0.stmt.prod = "for_stmt" ∧
        (z ∈ (boundIn s0 0 (pos ++ [0])).map (·.2) ∨ z ∈ captured s0 pos)) ∨
      (s0.stmt.prod = "atomic_stmt" ∧ z ∈ (boundIn s0 0 (pos ++ [0])).map (·.2))) := by
  intro a h due
  cases h
  rw [through_own stands] at due ⊢
  dsimp only at due ⊢
  have settled : Settled f z pos p := by
    rcases due with h | ⟨_, _, h | h | h | h⟩
    · rwa [ite_eq_right (by unfold afterPartMove; omega)] at h
    · exact absurd h.1 one
    · have := h.1
      omega
    · have := h.1
      omega
    · have := h.1
      omega
  refine ⟨not_leaving settled.1, ?_⟩
  rcases settled_based stands to.1 to.2.1 end_ settled with h | ⟨h, _⟩ | ⟨_, h⟩
  · exact .inl (due_based reads hf stands at_.1 at_.2.1 at_.2.2 h)
  · omega
  · exact .inr h

/-- An edge to a later point of a statement that has no block of its own. -/
theorem flow_plain {est : List String} {p : Nat} {passed : List Passed} (stands : stmtAt f.body pos = some s0)
    (at_ : Open f pos phase)
    (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "expr_stmt" ∨ s0.stmt.prod = "set_stmt")
    (part : p ≠ afterPartMove) (to : Open f pos p) (end_ : [4, 9, 12, 13, 14].contains p = false) :
    Flows deferred f z pos phase est (some ((pos, p), passed)) False := by
  intro a h due
  cases h
  rw [through_own stands] at due ⊢
  dsimp only at due ⊢
  have B := row_binds reads hf stands
  have away : s0.stmt.prod ≠ "let_stmt" ∧ s0.stmt.prod ≠ "give_stmt" ∧ s0.stmt.prod ≠ "for_stmt" ∧
      s0.stmt.prod ≠ "atomic_stmt" := by
    rcases kind with e | e | e <;> rw [e] <;> decide
  have none_ : z ∉ own f pos := by
    rw [own_none stands away.1]
    exact List.not_mem_nil
  have settled : Settled f z pos p := by
    rcases due with h | ⟨s1, at1, h⟩
    · rwa [ite_eq_right part] at h
    rw [stands] at at1
    cases at1
    rcases h with h | h | h | h
    · exact absurd h.2.1 none_
    · exact absurd (B.prod.symm.trans h.2.1) away.2.1
    · obtain ⟨at_, _⟩ := h
      rcases at_ with e | e <;> rw [e] at end_ <;> exact absurd end_ (by decide)
    · exact absurd h.2.1 none_
  have no : ∀ k, boundIn s0.stmt k (pos ++ [k]) = [] := by
    intro k
    have bare := RootTypes.stmt_same (RootTypes.stmt_bare_at reads hf stands)
    unfold boundIn bindsIn
    dsimp only
    have form : (valueForm? s0.stmt).getD s0.stmt = s0.stmt := by
      have value : valueForm? s0.stmt = none := by simp [valueForm?, away.1]
      rw [value]
      rfl
    have arms : armsOf s0.stmt = [] := by
      unfold armsOf
      dsimp only
      rw [bare, form]
      obtain ⟨ks, eq⟩ := RootTypes.node_of (q := s0.stmt.prod) rfl
        (by rcases kind with e | e | e <;> rw [e] <;> decide)
      have derived := (RootTypes.stmt_derived reads hf stands).self
      rw [eq] at derived ⊢
      refine no_arms ?_ derived
      rcases kind with e | e | e <;> rw [e] <;> decide +kernel
    rw [bare, ite_eq_right (by simpa using away.2.2.1), ite_eq_right (by simpa using away.2.2.2), arms]
    rfl
  refine ⟨not_leaving settled.1, .inl ?_⟩
  rcases settled_based stands to.1 to.2.1 end_ settled with h | ⟨_, h⟩ | ⟨_, h | h⟩
  · exact due_based reads hf stands at_.1 at_.2.1 at_.2.2 h
  · rw [no] at h
    cases h
  · exact absurd h.1 away.2.2.1
  · exact absurd h.1 away.2.2.2

/-- An edge to where the statement has a call's result: a call's result that the
statement binds, or delivers, is one the edge binds. -/
theorem flow_again {passed : List Passed} (stands : stmtAt f.body pos = some s0) (zero : phase = 0) :
    Flows deferred f z pos phase [] (some ((pos, 1), passed))
      (Taken deferred f z pos s0 (RootTypes.rowStmt f pos s0) 1 ∨ Given f z pos (RootTypes.rowStmt f pos s0) 1) := by
  subst zero
  intro a h due
  cases h
  rw [through_own stands] at due ⊢
  dsimp only at due ⊢
  have none_ : z ∉ leavingRootsBy posInfo f pos 0 pos 1 [] := by
    simp [leavingRootsBy]
  refine ⟨none_, ?_⟩
  rcases due with h | ⟨s1, at1, h⟩
  · rw [ite_eq_right (by decide)] at h
    rcases settled_based stands (by decide) (by decide) (by decide) h with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact .inl (due_based reads hf stands (by decide) (by decide) (.inl (by decide)) h)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rw [stands] at at1
    cases at1
    rcases h with h | h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)

/-- An edge that goes to where the statement has a call's result, if what comes
next lets a root leave, and else to what comes next. -/
theorem flow_resume {q : Option Arrival} {b : Prop} (stands : stmtAt f.body pos = some s0) (zero : phase = 0)
    (next : Flows deferred f z pos phase [] q b) :
    Flows deferred f z pos phase [] (q.map (stmtContinuation posInfo f pos))
      (b ∨ Taken deferred f z pos s0 (RootTypes.rowStmt f pos s0) 1 ∨ Given f z pos (RootTypes.rowStmt f pos s0) 1) := by
  intro a h
  obtain ⟨t, eq, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold stmtContinuation
  split
  · exact fun due => (next.more .inl) t eq due
  · exact fun due => ((flow_again reads hf stands zero).more .inr) _ rfl due

/-- An edge to where a return, a propagation or a delivery leaves the function or
an atomic block. A binding that is based at the statement, or in scope at another
such point, is due before it. -/
theorem flow_end {est : List String} {p : Nat} {passed : List Passed} (stands : stmtAt f.body pos = some s0)
    (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt") (to : [4, 9, 12, 13, 14].contains p = true)
    (at_ : Open f pos phase ∨ [4, 9, 12, 13, 14].contains phase = true ∧
      (phase = 12 ∨ phase = 13 ∨ p = 4 ∨ p = 9 ∨ p = 14)) :
    Flows deferred f z pos phase est (some ((pos, p), passed)) False := by
  intro a h due
  cases h
  rw [through_own stands] at due ⊢
  dsimp only at due ⊢
  have B := row_binds reads hf stands
  have low : p = 4 ∨ p = 9 ∨ p = 12 ∨ p = 13 ∨ p = 14 := by simpa using to
  have away : s0.stmt.prod ≠ "give_stmt" ∧ s0.stmt.prod ≠ "break_stmt" ∧ s0.stmt.prod ≠ "continue_stmt" ∧
      s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt" := by
    rcases kind with e | e <;> rw [e] <;> decide
  have settled : Settled f z pos p := by
    rcases due with h | ⟨s1, at1, h⟩
    · rwa [ite_eq_right (by unfold afterPartMove; omega)] at h
    rw [stands] at at1
    cases at1
    rcases h with h | h | h | h
    · have := h.1
      omega
    · exact absurd (B.prod.symm.trans h.2.1) away.1
    · obtain ⟨_, t, h, _⟩ := h
      unfold jump at h
      rw [ite_eq_right (by rw [B.prod]; exact away.1), ite_eq_right (by rw [B.prod]; exact away.2.1),
        ite_eq_right (by rw [B.prod]; exact away.2.2.1)] at h
      cases h
    · have := h.1
      omega
  refine ⟨not_leaving settled.1, .inl ?_⟩
  obtain ⟨mem, no, owes⟩ := settled
  have no : z ∉ own f pos := (no.resolve_left (by omega)).resolve_left (by omega)
  rcases at_ with at_ | ⟨is, out⟩
  · exact due_based reads hf stands at_.1 at_.2.1 at_.2.2
      ⟨(end_before stands away.2.2.2.1 away.2.2.2.2 to mem).resolve_left no,
        owed_same (by omega) (by omega) (by decide) (by decide) owes⟩
  · have low' : phase = 4 ∨ phase = 9 ∨ phase = 12 ∨ phase = 13 ∨ phase = 14 := by simpa using is
    refine .inl ?_
    rw [ite_eq_right (by unfold afterPartMove; omega)]
    exact ⟨end_outward stands to is out mem, .inr (.inr no),
      owed_same (by omega) (by omega) (by omega) (by omega) owes⟩

omit reads hf in
/-- An edge of the points that join the activation's calls and end it. -/
theorem flow_late {est : List String} {p : Nat} {passed : List Passed} (stands : stmtAt f.body pos = some s0)
    (from_ : phase = 9 ∨ phase = 14) (to : p = 4 ∨ p = 9) :
    Flows deferred f z pos phase est (some ((pos, p), passed)) False := by
  intro a h due
  cases h
  rw [through_own stands] at due ⊢
  dsimp only at due ⊢
  have settled : Settled f z pos p := by
    rcases due with h | ⟨_, _, h | h | h | h⟩
    · rwa [ite_eq_right (by unfold afterPartMove; omega)] at h
    · have := h.1
      omega
    · have := h.1
      omega
    · have := h.1
      omega
    · have := h.1
      omega
  refine ⟨not_leaving settled.1, .inl (.inl ?_)⟩
  obtain ⟨mem, no, owes⟩ := settled
  rw [ite_eq_right (by unfold afterPartMove; omega)]
  exact ⟨end_outward stands (by rcases to with e | e <;> rw [e] <;> decide)
    (by rcases from_ with e | e <;> rw [e] <;> decide) (by omega) mem,
    .inr (.inr ((no.resolve_left (by omega)).resolve_left (by omega))),
    owed_same (by omega) (by omega) (by omega) (by omega) owes⟩

omit reads hf in
/-- A binding in scope at the header of a counted loop, or once an atomic
statement's block runs, is due at the statement's points past its start. -/
theorem due_header (stands : stmtAt f.body pos = some s0) (from_ : phase = 2 ∨ phase = 3 ∨ phase = 7 ∨ phase = 8)
    (mem : z ∈ scopeOfPoint f pos 2) (no : z ∉ own f pos) (owes : ∀ x, Owed f.body pos 0 x → z ∉ own f x) :
    Due deferred f z pos phase := by
  refine .inl ?_
  have away : [4, 9, 12, 13, 14].contains phase = false := by rcases from_ with e | e | e | e <;> rw [e] <;> decide
  rw [ite_eq_right (by unfold afterPartMove; omega)]
  refine ⟨?_, .inr (.inr no), owed_same (by decide) (by decide) (by omega) (by omega) owes⟩
  rw [mem_phase stands (by omega) (by omega) (by omega) (by omega) (.inl away), ite_eq_left (by omega)]
  exact mem

omit reads hf in
/-- An edge between two points past a statement's start. -/
theorem flow_header {est : List String} {p : Nat} {passed : List Passed} (stands : stmtAt f.body pos = some s0)
    (from_ : phase = 2 ∨ phase = 3 ∨ phase = 7 ∨ phase = 8) (to : p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 8) :
    Flows deferred f z pos phase est (some ((pos, p), passed)) False := by
  intro a h due
  cases h
  rw [through_own stands] at due ⊢
  dsimp only at due ⊢
  have settled : Settled f z pos p := by
    rcases due with h | ⟨_, _, h | h | h | h⟩
    · rwa [ite_eq_right (by unfold afterPartMove; omega)] at h
    · have := h.1
      omega
    · have := h.1
      omega
    · have := h.1
      omega
    · have := h.1
      omega
  refine ⟨not_leaving settled.1, .inl ?_⟩
  obtain ⟨mem, no, owes⟩ := settled
  have away : [4, 9, 12, 13, 14].contains p = false := by rcases to with e | e | e | e <;> rw [e] <;> decide
  rw [mem_phase stands (by omega) (by omega) (by omega) (by omega) (.inl away), ite_eq_left (by omega)] at mem
  exact due_header stands from_ mem ((no.resolve_left (by omega)).resolve_left (by omega))
    (owed_same (by omega) (by omega) (by decide) (by decide) owes)

/-- An edge of a test, which goes on at once or by a point of its own: the
binding is one the arm binds. The statement has a block for each way its test
goes where it binds a value. -/
theorem flow_target {est est' : List String} (stands : stmtAt f.body pos = some s0) (at_ : Open f pos phase)
    (B : SameBinds s0 s) (plain : s0.stmt.prod ≠ "for_stmt") (still : s0.stmt.prod ≠ "atomic_stmt")
    (full : z ∈ own f pos → k < (blocksOf s0).length) :
    Flows deferred f z pos phase est
      (testTarget posInfo f pos phase est' s k (testEdge f.body pos s (followingWith f.body pos) k))
      (z ∈ (boundIn s0 k (pos ++ [k])).map (·.2)) := by
  have bare : s0.stmt.stmt = s0.stmt := RootTypes.stmt_same (RootTypes.stmt_bare_at reads hf stands)
  have none_ : ∀ {q : SPos}, captured s0 q = [] := by
    intro q
    unfold captured
    rw [ite_eq_right (by simpa using plain)]
  intro a h
  obtain ⟨t, eq, rfl⟩ := Option.map_eq_some_iff.1 h
  have still_ : throughCompletion f.body pos phase t = t := by
    unfold testEdge at eq
    split at eq
    · exact through_stays (enter_stays stands eq)
    · exact through_stays (following_stays stands eq)
  have direct := flow_test (deferred := deferred) (est := est) (k := k) reads hf stands at_ B (z := z) t eq
  rw [still_] at direct
  dsimp only
  rw [still_]
  split
  · rw [still_]
    intro due
    obtain ⟨off, from_⟩ := direct due
    refine ⟨off, from_.imp_right fun tested => ?_⟩
    rcases tested with ⟨_, h | h⟩ | ⟨le, h⟩
    · exact h
    · rw [none_] at h
      cases h
    · have := full h
      omega
  · rw [through_own stands]
    dsimp only
    intro due
    have settled : Settled f z pos (leavePhase k) := by
      rcases due with h | ⟨s1, at1, h | h | h | h⟩
      · rwa [ite_eq_right (by unfold afterPartMove leavePhase; omega)] at h
      · have := h.1
        unfold leavePhase at this
        omega
      · have := h.1
        unfold leavePhase at this
        omega
      · have := h.1
        unfold leavePhase at this
        omega
      · rw [stands] at at1
        cases at1
        have le : (blocksOf (RootTypes.rowStmt f pos s0)).length ≤ leavePhase k - 20 := h.2.2
        rw [(row_binds reads hf stands).blocks] at le
        have := full h.2.1
        unfold leavePhase at le
        omega
    refine ⟨not_leaving settled.1, ?_⟩
    have high : leavePhase k - 20 = k := by
      unfold leavePhase
      omega
    rcases settled_based stands (by unfold leavePhase; omega) (by unfold leavePhase; omega) (by
        have far : ∀ n ∈ [4, 9, 12, 13, 14], n ≠ leavePhase k := by
          intro n mem
          have : n ≤ 14 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
            omega
          unfold leavePhase
          omega
        rw [← Bool.not_eq_true, List.contains_iff_mem]
        exact fun mem => far _ mem rfl) settled with h | ⟨_, h⟩ | ⟨_, h | h⟩
    · exact .inl (due_based reads hf stands at_.1 at_.2.1 at_.2.2 h)
    · rw [high] at h
      refine .inr ?_
      unfold boundIn bindsIn at h ⊢
      rw [bare] at h
      exact h
    · exact absurd h.1 plain
    · exact absurd h.1 still

/-- An edge of a counted loop's test: its binder and its captures are in scope
at the header. -/
theorem flow_counted {est est' : List String} (stands : stmtAt f.body pos = some s0) (at_ : phase = 2)
    (B : SameBinds s0 s) (kind : s0.stmt.prod = "for_stmt") :
    Flows deferred f z pos phase est
      (testTarget posInfo f pos phase est' s k (testEdge f.body pos s (followingWith f.body pos) k))
      False := by
  have other : s0.stmt.prod ≠ "let_stmt" := by rw [kind]; decide
  have none_ : z ∉ own f pos := by
    rw [own_none stands other]
    exact List.not_mem_nil
  have one : (blocksOf s0).length = 1 := by
    have value : valueForm? s0.stmt = none := by simp [valueForm?, kind]
    simp [blocksOf, value, formBlocks, kind]
  have opened : Open f pos phase := by
    rw [at_]
    exact open_lit (by decide)
  intro a h
  obtain ⟨t, eq, rfl⟩ := Option.map_eq_some_iff.1 h
  have still_ : throughCompletion f.body pos phase t = t := by
    unfold testEdge at eq
    split at eq
    · exact through_stays (enter_stays stands eq)
    · exact through_stays (following_stays stands eq)
  have between : RootTypes.Between f.body t.1.1 t.1.2 := by
    unfold testEdge at eq
    split at eq <;> exact RootTypes.resume_between _ _ _ _ _ _ eq
  dsimp only
  rw [still_]
  split
  · rw [still_]
    intro due
    have settled := due_landed reads hf between due
    refine ⟨not_leaving settled.1, .inl ?_⟩
    unfold testEdge at eq
    split at eq
    · next lt =>
      rw [B.blocks, one] at lt
      have zero : k = 0 := by omega
      subst zero
      obtain ⟨_, from_⟩ := enter_settled stands eq settled
      have owes : ∀ x, Owed f.body pos 0 x → z ∉ own f x := fun x h =>
        settled.2.2 x ((enter_owed stands eq).2 h)
      refine due_header stands (.inl at_) ?_ none_ owes
      unfold scopeOfPoint
      rw [stands]
      simp only [show decide ((2 : Nat) ≥ 2) = true from rfl, Bool.and_true, kind, beq_self_eq_true, ↓reduceIte,
        List.mem_append]
      rcases from_ with h | h | h
      · exact .inl (.inl h)
      · unfold captured at h
        rw [ite_eq_left (by simpa using kind)] at h
        exact .inl (.inr h)
      · exact .inr h.1
    · rcases follow_settled stands eq settled with ⟨h, _⟩ | h
      · exact absurd h none_
      · exact due_based reads hf stands opened.1 opened.2.1 opened.2.2 h
  · rw [through_own stands]
    dsimp only
    intro due
    have settled : Settled f z pos (leavePhase k) := by
      rcases due with h | ⟨s1, at1, h | h | h | h⟩
      · rwa [ite_eq_right (by unfold afterPartMove leavePhase; omega)] at h
      · exact absurd h.2.1 none_
      · have := h.1
        unfold leavePhase at this
        omega
      · have := h.1
        unfold leavePhase at this
        omega
      · exact absurd h.2.1 none_
    refine ⟨not_leaving settled.1, .inl ?_⟩
    obtain ⟨mem, _, owes⟩ := settled
    refine due_header stands (.inl at_) ?_ none_
      (owed_same (by unfold leavePhase; omega) (by unfold leavePhase; omega) (by decide) (by decide) owes)
    obtain ⟨i, info, stmt, _, header, _⟩ := info_at stands
    unfold leavingScope at mem
    rw [ite_eq_right (by unfold leavePhase; simp)] at mem
    unfold pointScopeBy at mem
    rw [ite_eq_left (by unfold leavePhase; omega), info] at mem
    dsimp only at mem
    rw [stmt, ite_eq_left (by simpa using kind), header] at mem
    exact mem

/-- An edge by which a delivery, a break or a continue goes on. Where it leaves
an atomic block it goes first to the block's end. -/
theorem flow_jump (stands : stmtAt f.body pos = some s0) (is : s = RootTypes.rowStmt f pos s0)
    (kind : s0.stmt.prod = "give_stmt" ∨ s0.stmt.prod = "break_stmt" ∨ s0.stmt.prod = "continue_stmt")
    (labels : s.prod = "break_stmt" ∨ s.prod = "continue_stmt" → labelOf s.kids = labelOf s0.stmt.kids)
    (at_ : phase = 0 ∨ phase = 1 ∨ phase = 13) :
    Flows deferred f z pos phase [] (jump f pos s)
      (s.prod = "give_stmt" ∧ ∃ q x, enclosingInit f.body pos = some (q, x) ∧ z ∈ own f q) := by
  have B : SameBinds s0 s := is ▸ row_binds reads hf stands
  have away : s0.stmt.prod ≠ "let_stmt" ∧ s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt" := by
    rcases kind with e | e | e <;> rw [e] <;> decide
  have none_ : z ∉ own f pos := by
    rw [own_none stands away.1]
    exact List.not_mem_nil
  intro t h
  have between : RootTypes.Between f.body t.1.1 t.1.2 := by
    unfold jump at h
    split at h
    · obtain ⟨⟨q, x⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      exact RootTypes.resume_between _ _ _ _ _ _ h
    · split at h
      · obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.1 h
        exact RootTypes.resume_between _ _ _ _ _ _ h
      · split at h
        · obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.1 h
          split at h
          · cases h
            exact RootTypes.between_lit 3 (by decide) (by decide) (by decide)
          · exact RootTypes.resume_between _ _ _ _ _ _ h
        · cases h
  by_cases leaves : phase ≠ 13 ∧ leavesAtomic f.body pos t.1.1 t.1.2 = true
  · -- To the end of the atomic block.
    have goes : throughCompletion f.body pos phase t = ((pos, 12), []) := by
      unfold throughCompletion
      rw [ite_eq_left (by simp [leaves.1, leaves.2])]
    rw [goes]
    dsimp only
    intro due
    have opened : Open f pos phase := by
      rcases at_ with e | e | e
      · rw [e]
        exact open_lit (by decide)
      · rw [e]
        exact open_lit (by decide)
      · exact absurd e leaves.1
    rcases due with h' | ⟨s1, at1, h'⟩
    · rw [ite_eq_right (by decide)] at h'
      refine ⟨not_leaving h'.1, .inl (due_based reads hf stands opened.1 opened.2.1 opened.2.2 ⟨?_, ?_⟩)⟩
      · exact (end_before stands away.2.1 away.2.2 (by decide) h'.1).resolve_left none_
      · exact owed_same (by decide) (by decide) (by decide) (by decide) h'.2.2
    rw [stands] at at1
    cases at1
    rcases h' with h' | h' | h' | h'
    · exact absurd h'.2.1 none_
    · obtain ⟨_, give, q, x, init, mine⟩ := h'
      refine ⟨fun mem => ?_, .inr ⟨is ▸ give, q, x, init, mine⟩⟩
      obtain ⟨outer, u, v, atQ, value⟩ := enclosingInit_mem init
      obtain ⟨r, _, shape, _⟩ := mem_enclosing outer
      refine own_apart reads hf mine stands ⟨r, shape⟩ ?_
      obtain ⟨i, info, stmt, here, _⟩ := info_at stands
      unfold leavingRootsBy at mem
      dsimp only at mem
      have mem := (List.mem_filter.1 mem).1
      have early : ¬ leavePhase 0 ≤ phase := by
        unfold leavePhase
        omega
      rw [info] at mem
      dsimp only at mem
      split at mem
      · cases mem
      · rw [List.nil_append, ite_eq_left (by simp)] at mem
        have mem := List.mem_of_mem_drop mem
        unfold pointScopeBy at mem
        rw [ite_eq_right early] at mem
        have low : phase = 0 ∨ phase = 1 := by omega
        rcases low with e | e <;> rw [e] at mem <;> simp [info] at mem <;> rw [here] at mem <;>
          exact (mem_here stands mem).resolve_left none_
    · obtain ⟨_, t', h', stays⟩ := h'
      rw [← is, h] at h'
      cases h'
      rw [stays] at leaves
      exact absurd leaves.2 (by decide)
    · exact absurd h'.2.1 none_
  · have goes : throughCompletion f.body pos phase t = t := by
      unfold throughCompletion
      rw [ite_eq_right (by
        intro both
        rw [Bool.and_eq_true] at both
        exact leaves ⟨by simpa using both.1, both.2⟩)]
    rw [goes]
    intro due
    have settled := due_landed reads hf between due
    refine ⟨not_leaving settled.1, ?_⟩
    rcases jump_settled reads hf stands B.prod labels h settled with given | ⟨reach, owes⟩
    · exact .inr given
    refine .inl ?_
    rcases at_ with e | e | e
    · rw [e]
      exact due_based reads hf stands (by decide) (by decide) (.inl (by decide)) ⟨reach.1, owes⟩
    · rw [e]
      exact due_based reads hf stands (by decide) (by decide) (.inl (by decide)) ⟨reach.1, owes⟩
    · subst e
      by_cases out : leavesAtomic f.body pos t.1.1 t.1.2 = true
      · refine .inl ?_
        rw [ite_eq_right (by decide)]
        refine ⟨?_, .inr (.inr none_), owed_same (by decide) (by decide) (by decide) (by decide) owes⟩
        cases around : atomicAround f.body pos with
        | none =>
          unfold leavesAtomic at out
          rw [around] at out
          cases out
        | some a =>
          obtain ⟨prod, _⟩ := atomicAround_shape stands around
          obtain ⟨u, atA, _⟩ := Option.map_eq_some_iff.1 prod
          rw [leaving_inner around atA (by decide), ite_eq_left (by decide)]
          exact here_mem (reach.2 out a around)
      · exact .inr ⟨s0, stands, .inr (.inr (.inl ⟨.inr rfl, t, is ▸ h, by simpa using out⟩))⟩

omit reads hf in
/-- The edge past the end of an atomic block, at a jump or a return. -/
theorem flow_ended {passed : List Passed} (stands : stmtAt f.body pos = some s0) :
    Flows deferred f z pos 12 [] (some ((pos, 13), passed)) False := by
  intro a h due
  cases h
  rw [through_own stands] at due ⊢
  dsimp only at due ⊢
  have none_ : z ∉ leavingRootsBy posInfo f pos 12 pos 13 [] := by
    simp [leavingRootsBy]
  refine ⟨none_, .inl ?_⟩
  rcases due with h | ⟨s1, at1, h | h | h | h⟩
  · rw [ite_eq_right (by decide)] at h
    refine .inl ?_
    rw [ite_eq_right (by decide)]
    exact ⟨end_outward stands (by decide) (by decide) (.inl rfl) h.1, .inr (.inr
      ((h.2.1.resolve_left (by decide)).resolve_left (by decide))),
      owed_same (by decide) (by decide) (by decide) (by decide) h.2.2⟩
  · exact absurd h.1 (by decide)
  · exact .inr ⟨s1, at1, .inr (.inl ⟨.inr (.inl rfl), h.2⟩)⟩
  · exact .inr ⟨s1, at1, .inr (.inr (.inl ⟨.inl rfl, h.2⟩))⟩
  · exact absurd h.1 (by decide)

/-! ## Where a call that ran beside is joined -/

omit reads hf in
/-- A statement of the same block is inside the same atomic block. -/
theorem sibling_stays {j p : Nat} (stands : stmtAt f.body pos = some s0) :
    leavesAtomic f.body pos (pos.dropLast ++ [j]) p = false := by
  unfold leavesAtomic
  cases around : atomicAround f.body pos with
  | none => rfl
  | some a =>
    obtain ⟨_, c, ne, shape⟩ := atomicAround_shape stands around
    have eq : pos.dropLast ++ [j] = (a ++ [0]) ++ (c.dropLast ++ [j]) := by
      have shape' : pos = (a ++ 0 :: c.dropLast) ++ [c.getLast ne] := by
        rw [shape]
        conv => lhs; rw [← List.dropLast_concat_getLast ne]
        simp
      rw [shape', List.dropLast_concat]
      simp
    have : inBlock (a ++ [0]) (pos.dropLast ++ [j]) = true := by
      rw [eq]
      simp only [inBlock, List.length_append, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨by omega, List.take_left' (by simp)⟩
    dsimp only
    rw [this]
    rfl

omit reads hf in
/-- Where a point is of a join, a binding due there is settled. -/
theorem due_join (is : phase = 5 ∨ phase = 6) (h : Due deferred f z pos phase) : Settled f z pos phase := by
  rcases h with h | ⟨_, _, h | h | h | h⟩
  · rwa [ite_eq_right (by unfold afterPartMove; omega)] at h
  · have := h.1
    omega
  · have := h.1
    omega
  · have := h.1
    omega
  · have := h.1
    omega

omit reads hf in
/-- The edge of one join: to the join of the next call of the site, or past the
last. It binds the call's result. -/
theorem flow_join {est : List String} {x : String} {ck : List Tree} {ss : List Tree}
    (stands : stmtAt f.body pos = some s0) (start : spawnBinding? s0 = some (x, ck))
    (block : blockAt f.body pos.dropLast = some ss) :
    Flows deferred f z pos 5 est (some (match (joinsAt f.body pos.dropLast ss
        (siteKey ss (joinSiteOf f.body pos.dropLast ss (pos.getLast?.getD 0) x))).dropWhile
          (· != pos.getLast?.getD 0) with
        | _ :: j :: _ => ((pos.dropLast ++ [j], 5), [])
        | _ => ((pos, 6), []))) (z ∈ own f pos) := by
  obtain ⟨eq, even⟩ := snoc_of_statement stands
  have there := stmtAt_snoc pos.dropLast f.body (pos.getLast?.getD 0) even
  rw [← eq, stands, block, Option.bind_some] at there
  have mine : pos.getLast?.getD 0 ∈ joinsAt f.body pos.dropLast ss
      (siteKey ss (joinSiteOf f.body pos.dropLast ss (pos.getLast?.getD 0) x)) :=
    (joins_iff block fun _ h => siteKey_at h).2 ⟨ss, s0, x, ck, block, there.symm, start, rfl⟩
  have owed := fun (j : Nat) (y : SPos) => joined_owed (j := j) (x := y) stands start block
  have here : ∀ {p : Nat}, p = 5 ∨ p = 6 → (z ∈ leavingScope f pos p ↔ z ∈ before f pos.dropLast
      ((siteKey ss (joinSiteOf f.body pos.dropLast ss (pos.getLast?.getD 0) x)).getD ss.length)) := fun is => by
    have := mem_site (z := z) even block mine is
    rwa [← eq] at this
  -- What is owed here is this call's join, or is owed after it.
  have back : ∀ {q : SPos} {p : Nat}, p = 5 ∨ p = 6 → Settled f z q p →
      (z ∈ leavingScope f q p → z ∈ leavingScope f pos 5) →
      (∀ y, Owed f.body q p y ↔ Owed f.body pos 5 y ∧ y ≠ pos) →
      Due deferred f z pos 5 ∨ z ∈ own f pos := by
    intro q p _ settled scope same
    by_cases mem : z ∈ own f pos
    · exact .inr mem
    · refine .inl (.inl ?_)
      rw [ite_eq_right (by decide)]
      refine ⟨scope settled.1, .inl rfl, fun y h => ?_⟩
      by_cases self : y = pos
      · rwa [self]
      · exact settled.2.2 y ((same y).2 ⟨h, self⟩)
  intro a h
  cases h
  split
  · next n j more chain =>
    have inside : j ∈ joinsAt f.body pos.dropLast ss
        (siteKey ss (joinSiteOf f.body pos.dropLast ss (pos.getLast?.getD 0) x)) :=
      (List.dropWhile_sublist _).subset (by rw [chain]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have stays : throughCompletion f.body pos 5 ((pos.dropLast ++ [j], 5), []) = ((pos.dropLast ++ [j], 5), []) :=
      through_stays (sibling_stays stands)
    rw [stays]
    intro due
    have settled := due_join (.inl rfl) due
    exact ⟨not_leaving settled.1, back (.inl rfl) settled (fun mem =>
      (here (.inl rfl)).2 ((mem_site even block inside (.inl rfl)).1 mem)) fun y => (owed j y).1 n more chain⟩
  · next last =>
    rw [through_own stands]
    intro due
    have settled := due_join (.inr rfl) due
    exact ⟨not_leaving settled.1, back (.inr rfl) settled (fun mem => (here (.inl rfl)).2 ((here (.inr rfl)).1 mem))
      fun y => (owed 0 y).2 fun n j more chain => last n j more chain⟩

/-- The edge past a site's last join. -/
theorem flow_joined {est : List String} {x : String} {ck : List Tree} {ss : List Tree}
    (stands : stmtAt f.body pos = some s0) (start : spawnBinding? s0 = some (x, ck))
    (block : blockAt f.body pos.dropLast = some ss) :
    Flows deferred f z pos 6 est (joinTarget f.body pos.dropLast ss
      (siteKey ss (joinSiteOf f.body pos.dropLast ss (pos.getLast?.getD 0) x))) False := by
  obtain ⟨eq, even⟩ := snoc_of_statement stands
  have there := stmtAt_snoc pos.dropLast f.body (pos.getLast?.getD 0) even
  rw [← eq, stands, block, Option.bind_some] at there
  have mine : pos.getLast?.getD 0 ∈ joinsAt f.body pos.dropLast ss
      (siteKey ss (joinSiteOf f.body pos.dropLast ss (pos.getLast?.getD 0) x)) :=
    (joins_iff block fun _ h => siteKey_at h).2 ⟨ss, s0, x, ck, block, there.symm, start, rfl⟩
  have here := mem_site (z := z) even block mine (.inr rfl)
  rw [← eq] at here
  intro a h due
  rw [through_stays (target_stays stands h)] at due ⊢
  have settled := due_landed reads hf (RootTypes.resume_between _ _ _ _ _ _ h) due
  refine ⟨not_leaving settled.1, .inl (.inl ?_)⟩
  rw [ite_eq_right (by decide)]
  exact ⟨here.2 (joined_scope even block h settled.1), .inr (.inl rfl), fun y owes =>
    settled.2.2 y ((target_owed stands start block h).2 owes)⟩

end Flow

/-- A row starts a call whose result the statement binds only where the
statement in the source does, and binds it to the same name. -/
theorem row_spawn {ty : SourceTyping} (accepts : sourceRejections prm src ty = []) (hf : f ∈ src.fns)
    (stands : stmtAt f.body pos = some s0) (B : SameBinds s0 (RootTypes.rowStmt f pos s0)) {x : String}
    {ck : List Tree} (start : spawnBinding? (RootTypes.rowStmt f pos s0) = some (x, ck)) :
    ∃ ck0, spawnBinding? s0 = some (x, ck0) := by
  have carries : SourceStarts.Carries (scopeAt f pos) s0.stmt (RootTypes.rowStmt f pos s0) := by
    unfold RootTypes.rowStmt
    split
    · next m moved => exact .inr ⟨m, moved, rfl⟩
    · exact .inl rfl
  obtain ⟨is, k, t, rest, rhs, e, _, _, right, expr, kids⟩ := RootTypes.spawn_let start B.self
  obtain ⟨_, _, _, _, shape, _, _, marked⟩ := SourceStarts.binding_shape start
  have call : spawnCall? e = some ck := SourceStarts.spawnCall_of kids marked
  have some_ := (SourceStarts.let_start accepts hf stands carries is right expr call).1
  obtain ⟨⟨y, ck0⟩, found⟩ := Option.isSome_iff_exists.1 some_
  refine ⟨ck0, ?_⟩
  suffices same : y = x by rw [found, same]
  cases moves : partMove? (scopeAt f pos) s0.stmt with
  | none =>
    rw [RootTypes.rowStmt_none moves] at start
    obtain ⟨a, y', b, c, shape, rfl, form, marked⟩ := SourceStarts.binding_shape found
    rw [shape] at form start
    have := SourceStarts.letCall_binding form marked
    rw [this] at start
    exact congrArg Prod.fst (Option.some.inj start)
  | some m =>
    rw [RootTypes.rowStmt_some moves] at start
    obtain ⟨a, y', b, c, ck', shape, rfl, form, _, marked⟩ := SourceStarts.moved_binding found moves
    rw [shape] at form start
    have := SourceStarts.letCall_binding form marked
    rw [this] at start
    exact congrArg Prod.fst (Option.some.inj start)

end Kernel.DescribeProof.Scope
