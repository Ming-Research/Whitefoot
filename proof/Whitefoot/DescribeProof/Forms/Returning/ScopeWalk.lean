module

public import Whitefoot.DescribeProof.Forms.Returning.Scope

/-!
# No walk brings a binding into scope (part L8, #2124)

`resume_level` says where one level of a walk between statements arrives and
which joins it finds due. `walk_scope`: what is in scope where a walk arrives
is in scope where it resumes. So past a statement are the bindings before it
and its own (`following_scope`), at the start of its block those and what it
binds there (`enter_scope`), and past a site's last join those before the site
(`joined_scope`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Scope

open _root_.Kernel.DescribeProof.Formed
open _root_.Kernel.FormsProof (leavingScope)

variable {f : SourceFn}

/-- Where a walk past the last statement to run of the block at `b` goes. -/
def Outward (body : List Tree) (fuel : Nat) (b : SPos) (ss : List Tree) (a : Arrival) : Prop :=
  ∃ k, b = b.dropLast ++ [k] ∧
    ((prodAt body b.dropLast = some "loop_stmt" ∧ a.1 = (b.dropLast, 1)) ∨
      (prodAt body b.dropLast = some "loop_stmt" ∧ firstRunnable ss 0 ≠ none ∧
        ∃ r, resumeCore body fuel true b 0 = some r ∧ r.1 = a.1) ∨
      (prodAt body b.dropLast = some "for_stmt" ∧ a.1 = (b.dropLast, 3)) ∨
      (prodAt body b.dropLast = some "atomic_stmt" ∧ a.1 = (b.dropLast, 7)) ∨
      ((prodAt body b.dropLast = some "if_stmt" ∨ prodAt body b.dropLast = some "match_stmt") ∧
        ∃ r, resumeCore body fuel true b.dropLast.dropLast (b.dropLast.getLast?.getD 0 + 1) = some r ∧ r.1 = a.1))

/-- One level of a walk: it arrives at the first of the joins due at the first
statement to run; or none is due there, and it arrives at that statement, or
goes outward where none is left to run. -/
theorem resume_level {body : List Tree} {fuel : Nat} {here : Bool} {b : SPos} {i : Nat} {a : Arrival} {ss : List Tree}
    (block : blockAt body b = some ss) (h : resumeCore body (fuel + 1) here b i = some a) :
    (∃ s rest, joinsAt body b ss (firstRunnable (ss.drop i) i) = s :: rest ∧ a.1 = (b ++ [s], 5)) ∨
      ((here = true → joinsAt body b ss (firstRunnable (ss.drop i) i) = []) ∧
        ((∃ m, firstRunnable (ss.drop i) i = some m ∧ a.1 = (b ++ [m], 0)) ∨
          (firstRunnable (ss.drop i) i = none ∧ Outward body fuel b ss a))) := by
  have joined : ∀ (k : Option Nat) (hd : List Passed) (r : Option Arrival),
      (if here = true then
        match joinsAt body b ss k with
        | s :: _ => some ((b ++ [s], 5), hd)
        | [] => r
      else r) = some a → (∃ s rest, joinsAt body b ss k = s :: rest ∧ a.1 = (b ++ [s], 5)) ∨
        ((here = true → joinsAt body b ss k = []) ∧ r = some a) := by
    intro k hd r h
    split at h
    · split at h
      · rename_i s rest due
        cases h
        exact .inl ⟨s, rest, due, rfl⟩
      · rename_i due
        exact .inr ⟨fun _ => due, h⟩
    · rename_i off
      exact .inr ⟨fun on => absurd on off, h⟩
  rw [resumeCore] at h
  simp only [block] at h
  cases key : firstRunnable (ss.drop i) i with
  | some j =>
    simp only [key] at h
    rcases joined (some j) _ _ h with h | ⟨due, h⟩
    · exact .inl h
    · cases h
      exact .inr ⟨due, .inl ⟨j, rfl, rfl⟩⟩
  | none =>
    simp only [key] at h
    rcases joined none _ _ h with h | ⟨due, h⟩
    · exact .inl h
    · refine .inr ⟨due, .inr ⟨rfl, ?_⟩⟩
      cases last : b.getLast? with
      | none => simp [last] at h
      | some k =>
        simp only [last] at h
        have split : b = b.dropLast ++ [k] := by
          have ne : b ≠ [] := by intro e; simp [e] at last
          have := List.dropLast_concat_getLast ne
          rw [List.getLast?_eq_some_getLast ne, Option.some.injEq] at last
          rw [last] at this
          exact this.symm
        refine ⟨k, split, ?_⟩
        split at h
        · rename_i prod
          split at h
          · rename_i some0
            obtain ⟨⟨t, more⟩, inner, eq⟩ := Option.map_eq_some_iff.1 h
            subst eq
            exact .inr (.inl ⟨prod, fun e => by rw [e] at some0; simp at some0, (t, more), inner, rfl⟩)
          · cases h
            exact .inl ⟨prod, rfl⟩
        · rename_i prod
          cases h
          exact .inr (.inr (.inl ⟨prod, rfl⟩))
        · rename_i prod
          cases h
          exact .inr (.inr (.inr (.inl ⟨prod, rfl⟩)))
        all_goals
          first
          | simp at h; done
          | rename_i prod
            have two : prodAt body b.dropLast = some "if_stmt" ∨ prodAt body b.dropLast = some "match_stmt" := by
              first
              | exact .inl prod
              | exact .inr prod
            obtain ⟨⟨t, more⟩, inner, eq⟩ := Option.map_eq_some_iff.1 h
            subst eq
            exact .inr (.inr (.inr (.inr ⟨two, (t, more), inner, rfl⟩)))

/-- The statement a block belongs to, with the block. -/
theorem block_owner {b : SPos} {ss : List Tree} {k : Nat} (block : blockAt f.body b = some ss)
    (split : b = b.dropLast ++ [k]) {d : String} (prod : prodAt f.body b.dropLast = some d) :
    ∃ s, stmtAt f.body b.dropLast = some s ∧ (blocksOf s)[k]? = some ss ∧ s.stmt.prod = d := by
  rw [split, blockAt_snoc] at block
  obtain ⟨s, stands, blk⟩ := Option.bind_eq_some_iff.1 block
  unfold prodAt at prod
  rw [stands] at prod
  exact ⟨s, stands, blk, Option.some.inj prod⟩

/-- What is in scope where a walk arrives is in scope where it resumes. -/
theorem walk_scope : ∀ (fuel : Nat) (here : Bool) (b : SPos) (j : Nat) (a : Arrival), b.length % 2 = 0 →
    resumeCore f.body fuel here b j = some a → ∀ z ∈ leavingScope f a.1.1 a.1.2, z ∈ before f b j := by
  intro fuel
  induction fuel with
  | zero => intro here b j a _ h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b j a even h z mem
    cases block : blockAt f.body b with
    | none =>
      rw [resumeCore] at h
      simp [block] at h
    | some ss =>
      rcases resume_level block h with ⟨s, rest, due, at'⟩ | ⟨_, ⟨m, key, at'⟩ | ⟨key, k, split, out⟩⟩
      · rw [at'] at mem
        dsimp only at mem
        exact before_first block ((mem_site even block (by rw [due]; exact List.mem_cons_self) (.inl rfl)).1 mem)
      · rw [at'] at mem
        dsimp only at mem
        obtain ⟨le, s, there, _⟩ := first_some _ _ _ key
        rw [List.getElem?_drop, show j + (m - j) = m by omega] at there
        have stands : stmtAt f.body (b ++ [m]) = some s := by
          rw [stmtAt_snoc b f.body m even, block]
          exact there
        refine before_first block ?_
        rw [key, Option.getD_some]
        exact (start_mem stands mem).1
      · -- What is before the statement the block belongs to is in scope in the block.
        have inner : ∀ d, prodAt f.body b.dropLast = some d → ∀ z ∈ rootsBefore f b.dropLast, z ∈ before f b j := by
          intro d prod z mem
          obtain ⟨s, stands, blk, _⟩ := block_owner block split prod
          refine before_mono block (Nat.zero_le j) ?_
          rw [split]
          exact (mem_inside stands blk).2 (.inr (.inr mem))
        rcases out with ⟨prod, at'⟩ | ⟨_, _, r, inside, eq⟩ | ⟨prod, at'⟩ | ⟨prod, at'⟩ | ⟨prod, r, inside, eq⟩
        · rw [at'] at mem
          dsimp only at mem
          obtain ⟨s, stands, _, kind⟩ := block_owner block split prod
          refine inner _ prod z ?_
          rw [mem_phase stands (by decide) (by decide) (by decide) (by decide) (.inl (by decide)),
            ite_eq_right (by decide)] at mem
          rcases mem_here stands mem with mem | mem
          · rw [own_none stands (by rw [kind]; decide)] at mem
            cases mem
          · exact mem
        · rw [← eq] at mem
          exact before_mono block (Nat.zero_le j) (ih true b 0 r even inside z mem)
        all_goals try
          rw [at'] at mem
          dsimp only at mem
          obtain ⟨s, stands, blk, kind⟩ := block_owner block split prod
          have zero : k = 0 := by
            have bound := (List.getElem?_eq_some_iff.1 blk).1
            have value : valueForm? s.stmt = none := by simp [valueForm?, kind]
            simp only [blocksOf, value, formBlocks, kind, List.length_singleton] at bound
            omega
          subst zero
          refine before_mono block (Nat.zero_le j) ?_
          rw [split]
          refine (header_inside stands (by first | exact .inl kind | exact .inr kind) blk).1 ?_
          rw [mem_phase stands (by decide) (by decide) (by decide) (by decide) (.inl (by decide)),
            ite_eq_left (by decide)] at mem
          exact mem
        · rw [← eq] at mem
          obtain ⟨d, prod, other⟩ : ∃ d, prodAt f.body b.dropLast = some d ∧ d ≠ "let_stmt" := by
            rcases prod with prod | prod
            · exact ⟨_, prod, by decide⟩
            · exact ⟨_, prod, by decide⟩
          obtain ⟨s, stands, _, kind⟩ := block_owner block split prod
          have odd := stmtAt_length _ _ _ stands
          have ne : b.dropLast ≠ [] := by intro e; simp [e] at odd
          have outer : b.dropLast.dropLast.length % 2 = 0 := by
            rw [List.length_dropLast]
            omega
          have there := last_split ne
          have level : ∃ ts, blockAt f.body b.dropLast.dropLast = some ts := by
            rw [there, stmtAt_snoc _ _ _ outer] at stands
            obtain ⟨ts, found, _⟩ := Option.bind_eq_some_iff.1 stands
            exact ⟨ts, found⟩
          obtain ⟨ts, level⟩ := level
          refine inner d prod z ?_
          have mem := before_step outer level (ih true _ _ r outer inside z mem)
          rw [← there] at mem
          rcases mem with mem | mem
          · rw [own_none stands (by rw [kind]; exact other)] at mem
            cases mem
          · exact mem

/-- The block a statement stands in. -/
theorem stands_in {q : SPos} {s : Tree} (stands : stmtAt f.body q = some s) :
    q = q.dropLast ++ [q.getLast?.getD 0] ∧ q.dropLast.length % 2 = 0 ∧ ∃ ss, blockAt f.body q.dropLast = some ss := by
  have odd := stmtAt_length _ _ _ stands
  have ne : q ≠ [] := by intro e; simp [e] at odd
  have even : q.dropLast.length % 2 = 0 := by
    rw [List.length_dropLast]
    omega
  refine ⟨last_split ne, even, ?_⟩
  rw [last_split ne, stmtAt_snoc _ _ _ even] at stands
  obtain ⟨ss, found, _⟩ := Option.bind_eq_some_iff.1 stands
  exact ⟨ss, found⟩

/-- Past a statement are its bindings and those in scope before it. -/
theorem following_scope {q : SPos} {s : Tree} {a : Arrival} (stands : stmtAt f.body q = some s)
    (h : followingWith f.body q = some a) {z : String} (mem : z ∈ leavingScope f a.1.1 a.1.2) :
    z ∈ own f q ∨ z ∈ rootsBefore f q := by
  obtain ⟨split, even, ss, block⟩ := stands_in stands
  have back := before_step even block (walk_scope _ _ _ _ a even h z mem)
  rwa [← split] at back

/-- At the start of a statement's block are what the statement binds in the
block, what it keeps around it and the scope before the statement. -/
theorem enter_scope {q : SPos} {k : Nat} {s : Tree} {a : Arrival} (stands : stmtAt f.body q = some s)
    (h : enterWith f.body q k = some a) {z : String} (mem : z ∈ leavingScope f a.1.1 a.1.2) :
    k < (blocksOf s).length ∧
      (z ∈ (boundIn s k (q ++ [k])).map (·.2) ∨ z ∈ captured s q ∨ z ∈ rootsBefore f q) := by
  have odd := stmtAt_length _ _ _ stands
  have even : (q ++ [k]).length % 2 = 0 := by
    rw [List.length_append, List.length_singleton]
    omega
  obtain ⟨ss, blk⟩ : ∃ ss, (blocksOf s)[k]? = some ss := by
    cases block : blockAt f.body (q ++ [k]) with
    | none =>
      unfold enterWith resumeAtWith at h
      rw [resumeCore] at h
      simp [block] at h
    | some ss =>
      rw [blockAt_snoc, stands] at block
      exact ⟨ss, block⟩
  exact ⟨(List.getElem?_eq_some_iff.1 blk).1, (mem_inside stands blk).1 (walk_scope _ _ _ _ a even h z mem)⟩

/-- Past the last join of a site is what was in scope before the site. -/
theorem joined_scope {b : SPos} {ss : List Tree} {key : Option Nat} {a : Arrival} (even : b.length % 2 = 0)
    (block : blockAt f.body b = some ss) (h : joinTarget f.body b ss key = some a) {z : String}
    (mem : z ∈ leavingScope f a.1.1 a.1.2) : z ∈ before f b (key.getD ss.length) :=
  before_mono block (Nat.sub_le _ _) (walk_scope _ _ _ _ a even h z mem)

/-- What is in scope before a statement is in scope before each statement
inside it. -/
theorem before_under {q : SPos} : ∀ (rest : SPos) {s : Tree}, q.length % 2 = 1 →
    stmtAt f.body (q ++ rest) = some s → ∀ z ∈ rootsBefore f q, z ∈ rootsBefore f (q ++ rest)
  | [], _, _, _, z, mem => by rwa [List.append_nil]
  | [k], s, odd, stands, _, _ => by
    have := stmtAt_length _ _ _ stands
    rw [List.length_append, List.length_singleton] at this
    omega
  | k :: j :: rest, s, odd, stands, z, mem => by
    obtain ⟨ss, block⟩ := under_block q f.body k (j :: rest) s odd stands
    have shape : q ++ k :: j :: rest = q ++ [k] ++ [j] ++ rest := by simp
    have even : (q ++ [k]).length % 2 = 0 := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [shape] at stands ⊢
    refine before_under rest ?_ stands z ?_
    · rw [List.length_append, List.length_singleton]
      omega
    · have block' := block
      rw [blockAt_snoc] at block'
      obtain ⟨t, at', blk⟩ := Option.bind_eq_some_iff.1 block'
      exact before_mono block (Nat.zero_le j) ((mem_inside at' blk).2 (.inr (.inr mem)))

end Kernel.DescribeProof.Scope
