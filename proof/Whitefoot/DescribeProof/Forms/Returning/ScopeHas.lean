module

public import Whitefoot.DescribeProof.Forms.Returning.ScopeEdges
public import Whitefoot.DescribeProof.RootTypes.Placed

/-!
# The bindings a return leaves are in the state (part L8, #2124)

A return and a failed propagation leave every block around them, so no call
started before them is owed a join there, and each binding in scope is due at
their points (`scope_due`). The parameters are roots of a function's entry
state (`entry_has`), and each edge carries what is due where it arrives
(`live_kept`), so each such binding is a root of the point's state
(`scope_has`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Scope

open _root_.Kernel.DescribeProof.Formed
open _root_.Kernel.FormsProof (leavingScope HasRoot same_root)
open _root_.Kernel.OwedJoins

section Scopes

variable {f : SourceFn} {pos : SPos} {s0 : Tree} {z : String} {phase : Nat}

/-! ## The bindings in scope are the function's -/

theorem params_before : z ∈ before f [] 0 → z ∈ f.params := by
  intro h
  have h : z ∈ (letsBefore f.body [] 0 0 (f.params.reverse.map fun p => (p, p))).map (·.2) := h
  rw [RootTypes.lets_zero, List.map_map] at h
  obtain ⟨x, mem, rfl⟩ := List.mem_map.1 h
  exact List.mem_reverse.1 mem

theorem before_root : ∀ (n : Nat) (pos : SPos) {s0 : Tree}, pos.length ≤ n → stmtAt f.body pos = some s0 →
    z ∈ rootsBefore f pos → z ∈ bindingRoots f
  | 0, pos, s0, le, stands, _ => by
    have odd := stmtAt_length _ _ _ stands
    omega
  | n + 1, pos, s0, le, stands, mem => by
    obtain ⟨split, even, ss, block⟩ := stands_in stands
    have short : pos.dropLast.length + 1 = pos.length := by
      have := congrArg List.length split
      simpa using this.symm
    rw [split] at mem
    rcases (mem_before block).1 mem with h | ⟨m, s, x, at_, _, binds, eq⟩
    · rcases List.eq_nil_or_concat pos.dropLast with none_ | ⟨q, k, shape⟩
      · rw [none_] at h
        exact List.mem_append_left _ (params_before h)
      · rw [List.concat_eq_append] at shape
        rw [shape] at h block short
        have blk := block
        rw [blockAt_snoc] at blk
        obtain ⟨t, there, blk⟩ := Option.bind_eq_some_iff.1 blk
        have here := mem_bodyPositions there
        have lt := (List.getElem?_eq_some_iff.1 blk).1
        rcases (mem_inside there blk).1 h with h | h | h
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
          exact RootTypes.introduced_root (e := (x, binderName x (q ++ [k]))) here there
            (.inr ⟨k, lt, List.mem_reverse.1 hx, rfl⟩)
        · unfold bindingRoots
          refine List.mem_append_right _ (List.mem_flatMap.2 ⟨q, here, ?_⟩)
          rw [there]
          exact List.mem_append_right _ h
        · refine before_root n q ?_ there h
          rw [List.length_append, List.length_singleton] at short
          omega
    · have there : stmtAt f.body (pos.dropLast ++ [m]) = some s := by
        rw [stmtAt_snoc _ _ _ even, block]
        exact at_
      subst eq
      exact RootTypes.introduced_root (e := (x, binderName x (pos.dropLast ++ [m]))) (mem_bodyPositions there) there
        (.inl ⟨binds, rfl⟩)

/-! ## The first point -/

/-- No call is joined where a function starts. -/
theorem entry_phase {a : Arrival} (h : resumeAtWith f.body 8 [] 0 = some a) : a.1.2 = 0 := by
  have joins : ∀ s rest, joinsAt f.body [] f.body (firstRunnable f.body 0) = s :: rest → False := by
    intro s rest joins
    obtain ⟨t, x, ck, at_, spawn, site⟩ := mem_joinsAt (s := s) (by rw [joins]; exact List.mem_cons_self)
    obtain ⟨j, first, le⟩ := first_before f.body 0 s t at_ (by rw [spawnBinding_prod spawn]; decide)
    rw [first] at site
    have := siteKey_after site
    omega
  unfold resumeAtWith at h
  rw [resumeCore] at h
  simp only [blockAt, List.getLast?_nil, List.drop_zero, ite_true] at h
  cases found : joinsAt f.body [] f.body (firstRunnable f.body 0) with
  | cons s rest => exact (joins s rest found).elim
  | nil =>
    simp only [found] at h
    split at h
    · cases h
      rfl
    · cases h

/-- A binding due at the first point is a parameter. -/
theorem entry_params {deferred : Tree → Prop} (due : Due deferred f z (entryOf f).pos (entryOf f).phase) : z ∈ f.params := by
  have settled : Settled f z (entryOf f).pos 0 := by
    have zero : (entryOf f).phase = 0 := by
      unfold entryOf entryWith
      split <;> rfl
    rw [zero] at due
    rcases due with h | ⟨_, _, h | h | h | h⟩
    · rwa [ite_eq_right (by decide)] at h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  have mem := settled.1
  cases found : resumeAtWith f.body 8 [] 0 with
  | some a =>
    have at_ : (entryOf f).pos = a.1.1 := by
      unfold entryOf entryWith
      rw [found]
    rw [at_, ← entry_phase found] at mem
    unfold resumeAtWith at found
    exact params_before (walk_scope _ _ _ _ a (by simp) found z mem)
  | none =>
    have at_ : (entryOf f).pos = [0] := by
      unfold entryOf entryWith
      rw [found]
    rw [at_] at mem
    cases there : stmtAt f.body [0] with
    | some s => exact params_before (start_mem there mem).1
    | none =>
      unfold leavingScope posInfo at mem
      rw [there] at mem
      exact params_before mem

/-! ## The points of a return -/

/-- A binding in scope at a point of a return is in scope before it, and due
there. -/
theorem scope_due {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (stands : stmtAt f.body pos = some s0)
    (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt" ∧ hasNode s0.stmt.kids "propagate_let_rhs" = true)
    (low : phase < 20) (five : phase ≠ 5) (six : phase ≠ 6) (mem : z ∈ pointScopeBy posInfo f pos phase)
    (no : z ∉ own f pos) : z ∈ rootsBefore f pos ∧ Due (deferredTuple prm sp src f) f z pos phase := by
  have owes : ∀ x, ¬ Owed f.body pos 0 x := fun x => kind.elim (returns_owed stands) fun h => propagates_owed stands h.1 h.2
  have none_ : ∀ x, Owed f.body pos 0 x → z ∉ own f x := fun x h => absurd h (owes x)
  have plain : s0.stmt.prod ≠ "for_stmt" := by rcases kind with e | ⟨e, _⟩ <;> rw [e] <;> decide
  have still : s0.stmt.prod ≠ "atomic_stmt" := by rcases kind with e | ⟨e, _⟩ <;> rw [e] <;> decide
  by_cases zero : phase = 0
  · subst zero
    have mem : z ∈ scopeOfPoint f pos 0 := by
      obtain ⟨i, info, _, here, _⟩ := info_at stands
      rw [← here]
      unfold pointScopeBy at mem
      rw [info] at mem
      exact mem
    have before_ := (mem_here stands mem).resolve_left no
    exact ⟨before_, due_based reads hf stands five six (.inl (by decide)) ⟨before_, none_⟩⟩
  have mem : z ∈ leavingScope f pos phase := by
    unfold leavingScope
    rw [ite_eq_right (by simpa using zero)]
    exact mem
  by_cases end_ : [4, 9, 12, 13, 14].contains phase = true
  · refine ⟨(end_before stands plain still end_ mem).resolve_left no, .inl ?_⟩
    rw [ite_eq_right (fun e => by
      rw [e] at end_
      exact absurd end_ (by decide))]
    exact ⟨mem, .inr (.inr no), owed_same (by decide) (by decide) five six none_⟩
  · have away := Bool.eq_false_iff.2 end_
    rw [mem_phase stands low zero five six (.inl away)] at mem
    have before_ : z ∈ rootsBefore f pos := by
      split at mem
      · rcases mem_header stands mem with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact h.resolve_left no
        · exact absurd h plain
        · exact absurd h still
      · exact (mem_here stands mem).resolve_left no
    exact ⟨before_, due_based reads hf stands five six (.inl away) ⟨before_, none_⟩⟩

/-- What a return leaves in scope is what its point has, but the statement's own
bindings. -/
theorem return_scope {s : Tree} (stands : stmtAt f.body pos = some s0) (after : bindsAfter s = bindsAfter s0)
    (mem : z ∈ returnScope posInfo f s pos phase []) : z ∈ pointScopeBy posInfo f pos phase ∧ z ∉ own f pos := by
  unfold returnScope at mem
  dsimp only at mem
  rw [List.nil_append] at mem
  obtain ⟨mem, no⟩ := List.mem_filter.1 mem
  refine ⟨mem, fun mine => ?_⟩
  unfold own at mine
  rw [stands] at mine
  rw [after, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at no
  exact no mine

end Scopes

/-! ## The states -/

/-- The parameters are roots of a function's entry state. -/
theorem entry_has {σ : StateSetting} (laws : StateLaws σ) {sig : EntrySig σ} {z : String} (formed : sig.formed = true)
    (mem : z ∈ sig.params.map (·.1)) : HasRoot (stateAtEntry σ sig) z := by
  obtain ⟨⟨x, ty, r⟩, there, rfl⟩ := List.mem_map.1 mem
  exact same_root (RootTypes.entry_quiet laws formed).roots
    ⟨_, _root_.Kernel.StateProof.entryRoots_root_param formed there, rfl⟩

section States

variable {R : Reader} {src : SourceProgram} {f : SourceFn} {pos : SPos} {s0 s : Tree} {z : String} {phase : Nat}
  {st : State (R.setting src)}

variable (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) (hf : f ∈ (R.source src).fns)
include accepts reads laws hf

/-- A binding of the function that is due at a point is a root of its state. -/
theorem due_has (real : z ∈ bindingRoots f) (due : Due (deferredTuple (R.params src) (R.stateParams src) (R.source src) f) f z pos phase)
    (state : R.stateAt src (SPt.of ⟨f.name, pos, phase, none⟩) = some st) : HasRoot st z := by
  obtain ⟨settled, sig, entry, _, P, _⟩ := RootTypes.part_placed R src accepts reads laws hf
  obtain ⟨sig', entry', _, params, _⟩ := reads.entry f hf
  cases entry.symm.trans entry'
  exact due_rooted laws P entry (due := Due (deferredTuple (R.params src) (R.stateParams src) (R.source src) f) f z)
    (fun due formed => entry_has laws formed (by rw [params]; exact entry_params due))
    (live_kept reads hf real accepts.contexts) _ _ state rfl ⟨f.name, pos, phase, none⟩ (.inl ⟨rfl, rfl⟩) due

/-- Each binding in the scope a return or a failed propagation leaves is a root
of the state at each of its points. -/
theorem scope_has (stands : stmtAt f.body pos = some s0)
    (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt" ∧ hasNode s0.stmt.kids "propagate_let_rhs" = true)
    (after : bindsAfter s = bindsAfter s0) (low : phase < 20) (five : phase ≠ 5) (six : phase ≠ 6)
    (state : R.stateAt src (SPt.of ⟨f.name, pos, phase, none⟩) = some st) :
    ∀ x ∈ returnScope posInfo f s pos phase [], HasRoot st x := by
  intro x mem
  obtain ⟨mem, no⟩ := return_scope stands after mem
  obtain ⟨before_, due⟩ := scope_due reads hf stands kind low five six mem no
  exact due_has accepts reads laws hf (before_root _ _ (Nat.le_refl _) stands before_) due state

/-- Outside an atomic statement each is one where the return releases its
bindings. -/
theorem scope_stays (stands : stmtAt f.body pos = some s0) (outside : (atomicAround f.body pos).isSome = false)
    (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt" ∧ hasNode s0.stmt.kids "propagate_let_rhs" = true)
    (after : bindsAfter s = bindsAfter s0) (low : phase < 20) (five : phase ≠ 5) (six : phase ≠ 6)
    (state : R.stateAt src (SPt.of ⟨f.name, pos, 4, none⟩) = some st) :
    ∀ x ∈ returnScope posInfo f s pos phase [], (st.rootVer x).isSome = true := by
  intro x mem
  obtain ⟨mem, no⟩ := return_scope stands after mem
  obtain ⟨before_, _⟩ := scope_due reads hf stands kind low five six mem no
  have owes : ∀ y, ¬ Owed f.body pos 0 y := fun y =>
    kind.elim (returns_owed stands) fun h => propagates_owed stands h.1 h.2
  have none_ : atomicAround f.body pos = none := by
    cases around : atomicAround f.body pos with
    | none => rfl
    | some a =>
      rw [around] at outside
      cases outside
  have due : Due (deferredTuple (R.params src) (R.stateParams src) (R.source src) f) f x pos 4 := due_based reads hf stands (by decide) (by decide) (.inr none_)
    ⟨before_, fun y h => absurd h (owes y)⟩
  exact root_version (due_has accepts reads laws hf (before_root _ _ (Nat.le_refl _) stands before_) due state)

end States

end Kernel.DescribeProof.Scope
