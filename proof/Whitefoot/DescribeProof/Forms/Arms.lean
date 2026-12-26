import Whitefoot.DescribeProof.Forms.Params
import Whitefoot.SyntaxProof.DeliveryBasics

/-!
# A `match` of a source has an arm (part L8, #2025)

`match_stmt` and `value_match` derive one arm or more [GRAM-4], so the edges
of a `match` that stands in the source, one of each arm, are not none
(`match_arms`).
-/

namespace Kernel

namespace FormsProof

/-- A tree that, where it is a node, is one its production derives. -/
def Grown (n : Tree) : Prop := ∀ p ks, n = .node p ks → Shapes (.ref p) [.node p ks]

namespace Grown

theorem kid {n k : Tree} (h : Grown n) (mem : k ∈ n.kids) : Grown k := by
  obtain ⟨p, ks, rfl, mem⟩ := kid_of_kids mem
  rintro q cs rfl
  exact shapes_kid (h p ks rfl) mem

theorem stmt {n : Tree} (h : Grown n) : Grown n.stmt := by
  unfold Tree.stmt
  split
  · exact h.kid List.mem_cons_self
  · exact h

theorem value {s v : Tree} (h : Grown s) (e : valueForm? s = some v) : Grown v := by
  unfold valueForm? at e
  split at e
  · exact h.kid (List.mem_of_find?_eq_some e)
  · cases e

theorem braced {n x : Tree} {b : List Tree} (h : Grown n) (hb : b ∈ bracedBlocks n.kids) (hx : x ∈ b) : Grown x :=
  h.kid (DeliveryProof.mem_bracedBlocks hb hx)

theorem firstBraced {n x : Tree} (h : Grown n) (hx : x ∈ (bracedBlocks n.kids).headD []) : Grown x := by
  cases e : bracedBlocks n.kids with
  | nil =>
    rw [e] at hx
    exact absurd hx List.not_mem_nil
  | cons b bs =>
    rw [e] at hx
    exact h.braced (by rw [e]; exact List.mem_cons_self) hx

theorem form {s : Tree} (h : Grown s) : ∀ b ∈ formBlocks s, ∀ x ∈ b, Grown x := by
  intro b hb x hx
  unfold formBlocks at hb
  dsimp only at hb
  repeat' split at hb
  all_goals first
    | (cases hb; done)
    | exact h.braced hb hx
    | (rcases List.mem_append.mp hb with hb | hb
       · exact h.braced hb hx
       · obtain rfl := List.mem_singleton.mp hb
         obtain rfl := List.mem_singleton.mp hx
         exact h.kid (List.mem_of_find?_eq_some (by assumption)))
    | (obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
       exact firstBraced (h.kid (List.mem_filter.mp ha).1) hx)
    | (obtain rfl := List.mem_singleton.mp hb
       exact h.firstBraced hx)

theorem blocks {s : Tree} (h : Grown s) : ∀ b ∈ blocksOf s, ∀ x ∈ b, Grown x := by
  intro b hb
  unfold blocksOf at hb
  dsimp only at hb
  split at hb
  · exact (h.stmt.value (by assumption)).form b hb
  · exact h.stmt.form b hb

theorem stmtAt : ∀ {pos : SPos} {ss : List Tree} {s : Tree}, (∀ x ∈ ss, Grown x) →
    Kernel.stmtAt ss pos = some s → Grown s
  | [], _, _, _, h => by simp [Kernel.stmtAt] at h
  | [i], _, _, all, h => by
    simp only [Kernel.stmtAt] at h
    exact all _ (List.mem_of_getElem? h)
  | i :: k :: rest, _, _, all, h => by
    simp only [Kernel.stmtAt] at h
    split at h
    · rename_i x hx
      split at h
      · rename_i b hb
        exact stmtAt (blocks (all x (List.mem_of_getElem? hx)) b (List.mem_of_getElem? hb)) h
      · cases h
    · cases h

end Grown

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

theorem grown_arms {p : String} {ks : List Tree} (h : Shapes (.ref p) [.node p ks])
    (match_ : p = "match_stmt" ∨ p = "value_match") : ks.filter (·.prod == "arm") ≠ [] := by
  obtain ⟨q, hq, hk⟩ := shapes_kids h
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

/-- A statement of a function of a source read truly is one the grammar
derives. -/
theorem grown_at {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns)
    {pos : SPos} {s : Tree} (stands : stmtAt f.body pos = some s) : Grown s.stmt := by
  obtain ⟨dks, rfl, shapes, _⟩ := fn_derived reads hf
  have whole : Grown (.node "fn_decl" dks) := by
    rintro p ks eq
    cases eq
    exact shapes
  exact (Grown.stmtAt (fun x mem => whole.firstBraced (List.mem_filter.1 mem).1) stands).stmt

/-- A `match` that stands in a function of a source read truly has an arm. -/
theorem match_arms {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns)
    {pos : SPos} {s : Tree} (stands : stmtAt f.body pos = some s)
    (match_ : (testKind? s.stmt).getD s.stmt.prod = "match_stmt") : armsOf s.stmt ≠ [] := by
  have grown := grown_at reads hf stands
  generalize s.stmt = x at match_ grown ⊢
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
  have inner : Grown ((valueForm? x).getD x) := by
    cases e : valueForm? x with
    | none => exact grown
    | some v => exact grown.value e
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
  obtain ⟨ks, eq⟩ := node_of_prod named rfl
  have shapes := inner _ ks eq
  rw [eq]
  exact grown_arms shapes form

end FormsProof

end Kernel
