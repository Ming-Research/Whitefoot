module

public import Whitefoot.DescribeProof.KnownReferents.Initializers

/-!
# Bindings for results and payloads (part L8, #2193)

The statements binding these values have no ordinary reference initializer.
The machine's own bindings cannot be source bindings at all.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Back stmt_derived root_of found_prod letParts let_alone)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q pos : SPos} {m : PartMove}
  {s s0 e c k : Tree} {x : String}

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
include reads hf

theorem machine_clear (word : x ∈ RootTypes.machineWords) (q : SPos) :
    ¬ (sourceFixes (prm.storage src) sp f).Whole (binderName x q) := by
  intro whole
  exact RootTypes.machine_no_binding reads hf ⟨x, word, q, rfl⟩ (whole_bound reads hf whole)

theorem result_clear (hs : stmtAt f.body q = some s0) (is : s0.stmt.prod = "let_stmt")
    (part : k ∈ s0.stmt.kids) (kind : letParts.contains k.prod = true) (ne : "ordinary_let_rhs" ≠ k.prod)
    (mem : x ∈ bindsAfter s0) : ¬ (sourceFixes (prm.storage src) sp f).Whole (binderName x q) := by
  intro whole
  have site : AtStmt f (binderName x q) q := ⟨s0, x, hs, .inl ⟨mem, rfl⟩⟩
  rcases whole_local reads hf whole site hs with bad | ⟨_, init⟩ | ⟨_, _, _, arm⟩
  · rw [is] at bad
    exact absurd bad (by decide)
  · obtain ⟨_, _, _, _, _, _, _, _, _, right, _⟩ := init
    rw [let_alone (stmt_derived reads hf hs).self is part kind (by decide) ne] at right
    cases right
  · exact absurd (RootTypes.binder_position arm) (by simp)

theorem give_clear (init : enclosingInit f.body pos = some (q, x)) :
    ¬ (sourceFixes (prm.storage src) sp f).Whole (binderName x q) := by
  obtain ⟨s0, v, hs, form, binds⟩ := RootTypes.init_binding reads hf init
  obtain ⟨is, mem, kind⟩ := RootTypes.value_right form
  refine result_clear reads hf hs is mem (RootTypes.right_part _ kind) ?_ (by rw [binds]; exact List.mem_cons_self)
  unfold valueForm? at form
  rw [is, ite_eq_left (by decide)] at form
  have test := List.find?_some (p := fun k : Tree => k.prod == "value_if" || k.prod == "value_match") form
  intro eq
  rw [← eq] at test
  cases test

variable (hs : stmtAt f.body q = some s0) (b : Back s0 m s) (is : s.prod = "let_stmt")
include hs b is

theorem outcome_clear (prop : propagated? s = some e) (mem : x ∈ bindsAfter s) :
    ¬ (sourceFixes (prm.storage src) sp f).Whole (binderName x q) := by
  obtain ⟨rhs, right, _⟩ := Option.bind_eq_some_iff.1 prop
  have right0 := b.find right
  have part := List.mem_of_find?_eq_some right0
  have original := b.prod.symm.trans is
  obtain ⟨_, _, _, shape, low, shaped, binds⟩ := RootTypes.name_after (root_of (stmt_derived reads hf hs))
    original part (by rw [found_prod right0]; decide)
  rw [RootTypes.single_back b is shape low shaped] at mem
  exact result_clear reads hf hs original part (by rw [found_prod right0]; decide)
    (by rw [found_prod right0]; decide) (by rw [binds]; exact mem)

theorem tuple_clear (tuple : (formOf s).any (·.2 == "tuple") = true)
    (call : s.kids.find? (·.prod == "call") = some c) (mem : x ∈ bindsAfter s) :
    ¬ (sourceFixes (prm.storage src) sp f).Whole (binderName x q) := by
  have call0 := b.find call
  rw [RootTypes.tuple_binds b is tuple] at mem
  exact result_clear reads hf hs (b.prod.symm.trans is) (List.mem_of_find?_eq_some call0)
    (by rw [found_prod call0]; decide) (by rw [found_prod call0]; decide) mem

end Kernel.DescribeProof.KnownReferents
