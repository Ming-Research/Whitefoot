import Whitefoot.StateReading
import Whitefoot.SyntaxProof.Compose
import Whitefoot.SyntaxProof.DeliveryBasics
import Whitefoot.SourceStarts

/-!
# The statements of a source have the grammar's forms (part L8, #1992)

Each statement of a function of a source read truly is one its production
derives (`statement_grown`). So a `match` has an arm (`match_arms`), and a
`let` statement has one right side, a call for a result list among them
(`let_side`) [GRAM-4].
-/

namespace Kernel.DescribeProof.SourceForms

/-! ## The nodes of a derivation -/

/-- A node among the trees of a derivation is one of its production's. -/
theorem shapes_node {e : Ebnf} {ks : List Tree} (h : Shapes e ks) :
    ∀ n cs, Tree.node n cs ∈ ks → Shapes (.ref n) [.node n cs] := by
  induction h with
  | term _ =>
    intro n cs mem
    cases List.mem_singleton.1 mem
  | ref hp hk _ =>
    intro n cs mem
    cases List.mem_singleton.1 mem
    exact .ref hp hk
  | seqNil =>
    intro _ _ mem
    cases mem
  | seqCons _ _ a b => exact fun n cs mem => (List.mem_append.1 mem).elim (a n cs) (b n cs)
  | alt _ _ ih => exact ih
  | optNone =>
    intro _ _ mem
    cases mem
  | optSome _ ih => exact ih
  | starNil =>
    intro _ _ mem
    cases mem
  | starCons _ _ a b => exact fun n cs mem => (List.mem_append.1 mem).elim (a n cs) (b n cs)
  | plus _ _ a b => exact fun n cs mem => (List.mem_append.1 mem).elim (a n cs) (b n cs)

theorem shapes_kids {n : String} {ks : List Tree} (h : Shapes (.ref n) [.node n ks]) :
    ∃ p, production? n = some p ∧ Shapes p.rhs ks := by
  cases h with
  | ref hp hk => exact ⟨_, hp, hk⟩

theorem shapes_kid {n m : String} {ks cs : List Tree} (h : Shapes (.ref n) [.node n ks]) (mem : .node m cs ∈ ks) :
    Shapes (.ref m) [.node m cs] := by
  obtain ⟨_, _, inner⟩ := shapes_kids h
  exact shapes_node inner m cs mem

theorem kid_of_kids {k n : Tree} (mem : k ∈ n.kids) : ∃ p ks, n = .node p ks ∧ k ∈ ks := by
  cases n with
  | leaf t => cases mem
  | node p ks => exact ⟨p, ks, rfl, mem⟩

theorem node_of_prod {n : Tree} {p : String} (named : p ≠ "") (h : n.prod = p) : ∃ ks, n = .node p ks := by
  cases n with
  | leaf t => exact absurd h.symm named
  | node q ks => exact ⟨ks, by rw [show q = p from h]⟩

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

section Source

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn}

/-- A function of a source read truly is read from a declaration the grammar
derives. -/
theorem fn_grown (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) :
    ∃ dks, readFn (.node "fn_decl" dks) = f ∧ Grown (.node "fn_decl" dks) := by
  obtain ⟨d, hd, prod, rfl⟩ := reads.functions f hf
  obtain ⟨kind, bs, tree, toks, derived, item, hi, hk⟩ := reads.derived d hd
  obtain ⟨_, _, hder⟩ := RenderInv.judgeRecord_derived derived
  obtain ⟨shapes, _⟩ := (recognitionExact _ toks).1 (RenderInv.start_isSome kind) tree hder
  obtain ⟨dks, rfl⟩ := node_of_prod (by decide) prod
  have whole : Grown tree := by
    rintro p ks rfl
    exact shapes_node shapes p ks (List.mem_singleton.2 rfl)
  exact ⟨dks, rfl, (whole.kid hi).kid hk⟩

/-- Each statement of a function of a source read truly is one its production
derives. -/
theorem statement_grown (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {pos : SPos} {s : Tree}
    (stands : stmtAt f.body pos = some s) : Grown s.stmt := by
  obtain ⟨dks, rfl, whole⟩ := fn_grown reads hf
  exact (Grown.stmtAt (fun x mem => whole.firstBraced (List.mem_filter.1 mem).1) stands).stmt

end Source

/-! ## A `match` has an arm -/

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

/-- A derived statement that is a `match`, or binds the value of one, has an
arm. -/
theorem match_arms {x : Tree} (grown : Grown x) (match_ : (testKind? x).getD x.prod = "match_stmt") :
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

/-! ## A `let` has one right side -/

/-- The productions of a `let` statement's right sides: the call of a result
list, or the right side of one name. -/
def sideNames : List String := "call" :: letRights

/-- How many of the trees are right sides of a `let` statement. -/
def sideCount (ns : List Tree) : Nat := ((ns.map Tree.prod).filter sideNames.contains).length

theorem sideCount_append (a b : List Tree) : sideCount (a ++ b) = sideCount a + sideCount b := by
  simp only [sideCount, List.map_append, List.filter_append, List.length_append]

mutual
/-- A bound of the right sides a right-hand side of a production derives,
where it is at most one. -/
def mostSides : Ebnf → Nat
  | .term _ => 0
  | .ref name => if sideNames.contains name then 1 else 0
  | .seq xs => sumSides xs
  | .alt xs => maxSides xs
  | .opt x => mostSides x
  | .star x => 2 * mostSides x
  | .plus x => 2 * mostSides x

def sumSides : List Ebnf → Nat
  | [] => 0
  | x :: xs => mostSides x + sumSides xs

def maxSides : List Ebnf → Nat
  | [] => 0
  | x :: xs => max (mostSides x) (maxSides xs)
end

theorem max_sides {x : Ebnf} : ∀ {xs : List Ebnf}, x ∈ xs → mostSides x ≤ maxSides xs
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    show mostSides x ≤ max (mostSides y) (maxSides ys)
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (max_sides h) (Nat.le_max_right _ _)

theorem sides_most {x : Ebnf} {ns : List Tree} (h : Shapes x ns) : mostSides x ≤ 1 → sideCount ns ≤ mostSides x := by
  induction h with
  | term _ =>
    intro _
    simp [sideCount, Tree.prod, sideNames, letRights]
  | @ref name p kids _ _ _ =>
    intro _
    show ([name].filter sideNames.contains).length ≤ if sideNames.contains name then 1 else 0
    rw [List.filter_cons]
    split <;> simp [*]
  | seqNil => exact fun _ => Nat.zero_le _
  | @seqCons y ys a b _ _ iha ihb =>
    intro small
    have small : mostSides y + sumSides ys ≤ 1 := small
    have ha := iha (by omega)
    have hb : sideCount b ≤ sumSides ys := ihb (show sumSides ys ≤ 1 by omega)
    rw [sideCount_append]
    show _ ≤ mostSides y + sumSides ys
    omega
  | @alt y ys a hx _ ih =>
    intro small
    have small : maxSides ys ≤ 1 := small
    have here := max_sides hx
    exact Nat.le_trans (ih (Nat.le_trans here small)) here
  | optNone => exact fun _ => Nat.zero_le _
  | optSome _ ih => exact ih
  | starNil => exact fun _ => Nat.zero_le _
  | @starCons y a b _ _ iha ihb =>
    intro small
    have small : 2 * mostSides y ≤ 1 := small
    have ha := iha (by omega)
    have hb : sideCount b ≤ 2 * mostSides y := ihb small
    rw [sideCount_append]
    show _ ≤ 2 * mostSides y
    omega
  | @plus y a b _ _ iha ihb =>
    intro small
    have small : 2 * mostSides y ≤ 1 := small
    have ha := iha (by omega)
    have hb : sideCount b ≤ 2 * mostSides y := ihb small
    rw [sideCount_append]
    show _ ≤ 2 * mostSides y
    omega

/-- A derived `let` statement has at most one right side. -/
theorem let_side {s : Tree} (grown : Grown s) (kind : s.prod = "let_stmt") : sideCount s.kids ≤ 1 := by
  obtain ⟨ks, rfl⟩ := node_of_prod (by decide) kind
  obtain ⟨q, hq, hk⟩ := shapes_kids (grown _ _ rfl)
  have small : ((production? "let_stmt").all fun q => decide (mostSides q.rhs ≤ 1)) = true := by decide +kernel
  rw [hq] at small
  have small : mostSides q.rhs ≤ 1 := of_decide_eq_true small
  exact Nat.le_trans (sides_most hk small) small

/-- Two right sides of a statement that has at most one are one. -/
theorem one_side : ∀ {ns : List Tree}, sideCount ns ≤ 1 → ∀ {a b : Tree}, a ∈ ns → b ∈ ns →
    a.prod ∈ sideNames → b.prod ∈ sideNames → a = b
  | [], _, _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | n :: ns, few, a, b, ha, hb, sa, sb => by
    have count : sideCount (n :: ns) = sideCount [n] + sideCount ns := sideCount_append [n] ns
    have some_ : ∀ {x : Tree}, x ∈ ns → x.prod ∈ sideNames → 1 ≤ sideCount ns := fun mem side =>
      List.length_pos_of_mem (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, mem, rfl⟩, List.contains_iff_mem.2 side⟩)
    have head : ∀ {x : Tree}, x = n → x.prod ∈ sideNames → 1 ≤ sideCount [n] := fun is side =>
      List.length_pos_of_mem
        (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, List.mem_singleton.2 is, rfl⟩, List.contains_iff_mem.2 side⟩)
    rcases List.mem_cons.1 ha with isA | ha <;> rcases List.mem_cons.1 hb with isB | hb
    · rw [isA, isB]
    · have := head isA sa
      have := some_ hb sb
      omega
    · have := head isB sb
      have := some_ ha sa
      omega
    · exact one_side (by omega) ha hb sa sb

end Kernel.DescribeProof.SourceForms
