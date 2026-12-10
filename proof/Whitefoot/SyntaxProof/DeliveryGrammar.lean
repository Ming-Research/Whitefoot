import Whitefoot.Grammar

/-!
# Grammar facts the proof of GIVE-1's two judgments reads

`SyntaxProof/Delivery.lean` reads four facts of the grammar data, each
evaluated here by the kernel: only `program` and `graph_segment` derive no
token, and no right-hand side refers to either; a rank of the productions
falls along each production a node of one child may hold; and a production
that holds no statement refers only to such productions. The module imports
only the grammar, so that the kernel's time reads from the build and a fix
to the shared statements does not evaluate it again.
-/

namespace Kernel

namespace Give

mutual
/-- The production references of a right-hand side. -/
def refsE : Ebnf → List String
  | .term _ => []
  | .ref name => [name]
  | .seq xs => refsL xs
  | .alt xs => refsL xs
  | .opt x => refsE x
  | .star x => refsE x
  | .plus x => refsE x

/-- The production references of a list of right-hand sides. -/
def refsL : List Ebnf → List String
  | [] => []
  | x :: xs => refsE x ++ refsL xs
end

/-- The productions that derive no token. -/
def nullNames : List String := ["program", "graph_segment"]

mutual
/-- Whether a right-hand side derives the empty token sequence, a reference
doing so where it names one of `nullNames`. -/
def nullT : Ebnf → Bool
  | .term _ => false
  | .ref name => nullNames.contains name
  | .seq xs => nullTAll xs
  | .alt xs => nullTAny xs
  | .opt _ => true
  | .star _ => true
  | .plus x => nullT x

/-- Whether every right-hand side of a list derives the empty sequence. -/
def nullTAll : List Ebnf → Bool
  | [] => true
  | x :: xs => nullT x && nullTAll xs

/-- Whether some right-hand side of a list derives the empty sequence. -/
def nullTAny : List Ebnf → Bool
  | [] => false
  | x :: xs => nullT x || nullTAny xs
end

mutual
/-- Whether a right-hand side derives the empty list of trees: a terminal
and a reference each add one tree. -/
def nul0 : Ebnf → Bool
  | .term _ => false
  | .ref _ => false
  | .seq xs => nul0All xs
  | .alt xs => nul0Any xs
  | .opt _ => true
  | .star _ => true
  | .plus x => nul0 x

/-- Whether every right-hand side of a list derives the empty list of trees. -/
def nul0All : List Ebnf → Bool
  | [] => true
  | x :: xs => nul0 x && nul0All xs

/-- Whether some right-hand side of a list derives the empty list of trees. -/
def nul0Any : List Ebnf → Bool
  | [] => false
  | x :: xs => nul0 x || nul0Any xs
end

mutual
/-- The productions whose one node a right-hand side may derive alone. -/
def unitE : Ebnf → List String
  | .term _ => []
  | .ref name => [name]
  | .seq xs => unitSeq xs
  | .alt xs => unitAlt xs
  | .opt x => unitE x
  | .star x => unitE x
  | .plus x => unitE x

/-- `unitE` of a sequence: one part derives the node and the others derive
nothing. -/
def unitSeq : List Ebnf → List String
  | [] => []
  | x :: xs => (if nul0All xs then unitE x else []) ++ (if nul0 x then unitSeq xs else [])

/-- `unitE` of a choice: what any arm derives alone. -/
def unitAlt : List Ebnf → List String
  | [] => []
  | x :: xs => unitE x ++ unitAlt xs
end

/-- The ranks above one: each production a node of one child may hold has a
lower rank than its parent's. -/
def rankTable : List (String × Nat) :=
  [("relation", 7), ("affine_expr", 6), ("affine_term", 5), ("affine_factor", 4), ("atom_list", 4),
   ("expr", 4), ("atom", 3), ("program", 3), ("rtype", 3), ("targ", 3), ("callee", 2), ("callee_path", 2),
   ("clause_op", 2), ("effect_path", 2), ("effects", 2), ("fieldbind_list", 2), ("fieldinit_list", 2),
   ("gparam", 2), ("graph_file", 2), ("graph_segment", 2), ("item", 2), ("param_list", 2), ("place", 2),
   ("stmt", 2), ("type", 2), ("vfield_list", 2)]

/-- The rank a table gives a name, one for a name it does not list. -/
def rankIn : List (String × Nat) → String → Nat
  | [], _ => 1
  | (n, r) :: rest, q => if q == n then r else rankIn rest q

/-- A production's rank. -/
def rankOf (q : String) : Nat := rankIn rankTable q

/-- The productions that hold a statement, and the statements. -/
def badNames : List String :=
  ["program", "item", "fn_decl", "stmt", "let_stmt", "if_stmt", "value_if", "match_stmt", "value_match",
   "arm", "loop_stmt", "for_stmt", "atomic_stmt", "give_stmt", "break_stmt", "continue_stmt",
   "return_stmt", "set_stmt", "expr_stmt", "invariant_stmt"]

/-- Only `program` and `graph_segment` derive no token. -/
theorem grammar_nullT : ∀ p ∈ grammar, nullT p.rhs = true → p.name ∈ nullNames := by
  decide +kernel

/-- No right-hand side refers to `program` or `graph_segment`. -/
theorem grammar_refs_nonnull : ∀ p ∈ grammar, ∀ q ∈ refsE p.rhs, q ∉ nullNames := by
  decide +kernel

/-- The rank falls from a production to each production its one child may
be. -/
theorem grammar_unit_rank : ∀ p ∈ grammar, ∀ q ∈ unitE p.rhs, rankOf q < rankOf p.name := by
  decide +kernel

/-- A production that holds no statement refers only to such productions. -/
theorem grammar_bad_closed : ∀ p ∈ grammar, p.name ∉ badNames → ∀ q ∈ refsE p.rhs, q ∉ badNames := by
  decide +kernel

/-- Every rank lies from one to seven. -/
theorem rankIn_bounds : ∀ (l : List (String × Nat)) (q : String), (∀ e ∈ l, 1 ≤ e.2 ∧ e.2 ≤ 7) →
    1 ≤ rankIn l q ∧ rankIn l q ≤ 7
  | [], _, _ => by simp [rankIn]
  | (n, r) :: rest, q, h => by
    simp only [rankIn]
    split
    · exact h (n, r) (by simp)
    · exact rankIn_bounds rest q (fun e he => h e (by simp [he]))

/-- Every rank lies from one to seven. -/
theorem rankOf_bounds (q : String) : 1 ≤ rankOf q ∧ rankOf q ≤ 7 :=
  rankIn_bounds rankTable q (by decide)

end Give

end Kernel
