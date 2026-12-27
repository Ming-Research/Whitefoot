import Whitefoot.DescribeProof.RootTypes.Trees

/-!
# A `match` of a source has an arm (part L8, #1992)

Each statement of a function of a source read truly is one its production
derives (`RootTypes.stmt_derived`). So a `match`, or a `let` that binds the
value of one, has an arm (`match_arms`) [GRAM-4].
-/

namespace Kernel.DescribeProof.SourceForms

open RootTypes (Each each_down node_of)

/-- One or more of a production in a sequence leave a node of it. -/
theorem shapes_some {m : String} : ∀ {es : List Ebnf} {ks : List Tree}, Shapes (.seq es) ks →
    .plus (.ref m) ∈ es → ∃ cs, .node m cs ∈ ks
  | [], _, _, mem => absurd mem List.not_mem_nil
  | _ :: es, _, h, mem => by
    cases h with
    | seqCons a b =>
      rcases List.mem_cons.1 mem with rfl | mem
      · cases a with
        | plus one _ =>
          cases one with
          | ref _ _ => exact ⟨_, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)⟩
      · obtain ⟨cs, there⟩ := shapes_some b mem
        exact ⟨cs, List.mem_append_right _ there⟩

/-- Whether a right-hand side is a sequence with one or more arms. -/
def hasArms : Ebnf → Bool
  | .seq es => es.any fun
    | .plus (.ref m) => m == "arm"
    | _ => false
  | _ => false

theorem hasArms_eq {r : Ebnf} (h : hasArms r = true) : ∃ es, r = .seq es ∧ .plus (.ref "arm") ∈ es := by
  unfold hasArms at h
  split at h
  · obtain ⟨e, mem, is⟩ := List.any_eq_true.1 h
    split at is
    · exact ⟨_, rfl, eq_of_beq is ▸ mem⟩
    · cases is
  · cases h

theorem derived_arms {p : String} {ks : List Tree} (h : RootTypes.Derived (.node p ks))
    (match_ : p = "match_stmt" ∨ p = "value_match") : ks.filter (·.prod == "arm") ≠ [] := by
  obtain ⟨q, hq, hk⟩ := h
  have some_ : ["match_stmt", "value_match"].all (fun n => (production? n).all fun q => hasArms q.rhs) = true := by
    decide +kernel
  have here := List.all_eq_true.1 some_ p (by
    rcases match_ with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self)
  rw [hq] at here
  obtain ⟨es, eq, mem⟩ := hasArms_eq here
  rw [eq] at hk
  obtain ⟨cs, there⟩ := shapes_some hk mem
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨there, rfl⟩)

/-- A derived statement that is a `match`, or binds the value of one, has an
arm. -/
theorem match_arms {x : Tree} (derived : Each RootTypes.Derived x)
    (match_ : (testKind? x).getD x.prod = "match_stmt") :
    armsOf x ≠ [] := by
  have form : ((valueForm? x).getD x).prod = "match_stmt" ∨ ((valueForm? x).getD x).prod = "value_match" := by
    unfold testKind? at match_
    split at match_
    · exact absurd match_ (by simp)
    · exact absurd match_ (by simp)
    · exact .inl (by assumption)
    · exact .inr (by assumption)
    · have named : x.prod = "match_stmt" := match_
      have none_ : valueForm? x = none := by
        unfold valueForm?
        rw [named]
        rfl
      rw [none_]
      exact .inl named
  have inner : Each RootTypes.Derived ((valueForm? x).getD x) := by
    cases e : valueForm? x with
    | none => exact derived
    | some v => exact StatementNodes.down_value (each_down RootTypes.Derived) derived e
  have same : x.stmt = x := by
    unfold Tree.stmt
    split
    · rcases form with form | form <;> exact absurd form (by simp [valueForm?, Tree.prod])
    · rfl
  unfold armsOf
  dsimp only
  rw [same]
  generalize (valueForm? x).getD x = v at form inner ⊢
  have named : v.prod ≠ "" := by
    rcases form with form | form <;>
      · rw [form]
        decide
  obtain ⟨ks, eq⟩ := node_of (x := v) rfl named
  have here := inner.self
  rw [eq] at here ⊢
  exact derived_arms here form

end Kernel.DescribeProof.SourceForms
