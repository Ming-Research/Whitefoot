module

public import Whitefoot.Lexer

/-!
# Grammar facts the proof of GIVE-1's two judgments reads

`SyntaxProof/Delivery.lean` reads these facts of the grammar data, each
evaluated here by the kernel: only `program` and `graph_segment` derive no
token, and no right-hand side refers to either; a rank of the productions
falls along each production a node of one child may hold; a production that
holds no statement refers only to such productions; the right-hand side of
each production that holds a statement block, an arm or a value form; and
raw formation of `{` gives one punctuation token. The module imports only the
grammar and raw formation, so that the kernel's time reads from the build and
a fix to the shared statements does not evaluate it again.
-/

@[expose] public section


namespace Kernel

namespace DeliveryProof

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
def holdNames : List String :=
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
theorem grammar_hold_closed : ∀ p ∈ grammar, p.name ∉ holdNames → ∀ q ∈ refsE p.rhs, q ∉ holdNames := by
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


/-! ## The right-hand sides of the statement productions -/

mutual
/-- Whether two right-hand sides are the same. -/
def ebEq : Ebnf → Ebnf → Bool
  | .term a, .term b => decide (a = b)
  | .ref a, .ref b => decide (a = b)
  | .seq xs, .seq ys => ebEqL xs ys
  | .alt xs, .alt ys => ebEqL xs ys
  | .opt x, .opt y => ebEq x y
  | .star x, .star y => ebEq x y
  | .plus x, .plus y => ebEq x y
  | _, _ => false

/-- Whether two lists of right-hand sides are the same. -/
def ebEqL : List Ebnf → List Ebnf → Bool
  | [], [] => true
  | x :: xs, y :: ys => ebEq x y && ebEqL xs ys
  | _, _ => false
end

mutual
theorem ebEq_sound : ∀ (a b : Ebnf), ebEq a b = true → a = b
  | .term x, b, h => by
    cases b <;> simp [ebEq] at h
    rw [h]
  | .ref x, b, h => by
    cases b <;> simp [ebEq] at h
    rw [h]
  | .seq xs, b, h => by
    cases b <;> simp [ebEq] at h
    rw [ebEqL_sound _ _ h]
  | .alt xs, b, h => by
    cases b <;> simp [ebEq] at h
    rw [ebEqL_sound _ _ h]
  | .opt x, b, h => by
    cases b <;> simp [ebEq] at h
    rw [ebEq_sound _ _ h]
  | .star x, b, h => by
    cases b <;> simp [ebEq] at h
    rw [ebEq_sound _ _ h]
  | .plus x, b, h => by
    cases b <;> simp [ebEq] at h
    rw [ebEq_sound _ _ h]

theorem ebEqL_sound : ∀ (a b : List Ebnf), ebEqL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ebEqL] at h
  | _ :: _, [], h => by simp [ebEqL] at h
  | x :: xs, y :: ys, h => by
    simp only [ebEqL, Bool.and_eq_true] at h
    rw [ebEq_sound _ _ h.1, ebEqL_sound _ _ h.2]
end

/-- Whether the production of a name has the right-hand side `e`. -/
def rhsIs (n : String) (e : Ebnf) : Bool :=
  match production? n with
  | some p => ebEq p.rhs e
  | none => false

theorem rhs_of {n : String} {e : Ebnf} {p : Production} (hc : rhsIs n e = true) (h : production? n = some p) :
    p.rhs = e := by
  unfold rhsIs at hc
  rw [h] at hc
  exact ebEq_sound p.rhs e hc

/-- Whether the production of a name refers to no production that holds a
statement. -/
def refsOK (n : String) : Bool :=
  match production? n with
  | some p => (refsE p.rhs).all fun q => decide (q ∉ holdNames)
  | none => false

theorem refs_of {n : String} {p : Production} (hc : refsOK n = true) (h : production? n = some p) :
    (refsE p.rhs).all (fun q => decide (q ∉ holdNames)) = true := by
  unfold refsOK at hc
  rw [h] at hc
  exact hc

open Ebnf

/-- The statement productions, as `stmt` lists them. -/
def stmtNames : List String :=
  ["let_stmt", "set_stmt", "expr_stmt", "return_stmt", "loop_stmt", "for_stmt", "invariant_stmt",
   "break_stmt", "continue_stmt", "if_stmt", "match_stmt", "give_stmt", "atomic_stmt"]

/-- A block of statements between braces, followed by `post`. -/
def blockTail (post : List Ebnf) : List Ebnf := k "{" :: .star (r "stmt") :: k "}" :: post

/-- The arms of a match between braces. -/
def armsTail : List Ebnf := [k "{", .plus (r "arm"), k "}"]

/-- What a conditional writes before its first block. -/
def condPre : List Ebnf := [k "if", r "expr"]

/-- What a statement conditional writes after its first block. -/
def ifPost : List Ebnf := [.opt (.seq [k "else", .alt [r "if_stmt", .seq (blockTail [])]])]

/-- What a value conditional writes after its first block. -/
def vifPost : List Ebnf := [k "else", .alt [r "value_if", .seq (blockTail [])]]

/-- What a loop writes before its block. -/
def loopPre : List Ebnf :=
  [k "loop", .opt (.term .label),
   .opt (.seq [k "(", r "header_invariant", .star (.seq [k ",", r "header_invariant"]), k ")"])]

/-- What a counted loop writes before its block. -/
def forPre : List Ebnf :=
  [k "for", .opt (.term .label), k "(", r "for_binding", .star (.seq [k ",", r "header_invariant"]),
   .opt (.seq [k ",", r "apart_clause"]), k ")"]

/-- What an atomic statement writes before its block. -/
def atomicPre : List Ebnf :=
  [k "atomic", .term .ident, k "=", k "&", r "place", .star (.seq [k ",", .term .ident, k "=", k "&", r "place"]),
   .opt (.seq [k "when", r "expr"])]

/-- What an arm writes before its block. -/
def armPre : List Ebnf :=
  [.alt [.seq [.term .typeid, k "(", .opt (.alt [.seq [r "fieldbind_list", .opt (.seq [k ",", k ".."])], k ".."]),
     k ")"], .term .literal, .term .ident, k "else"], k "=>"]

/-- What a match writes before its arms. -/
def matchPre : List Ebnf := [k "match", r "expr"]

/-- A binding of one name. -/
def letBind : Ebnf :=
  .seq [.term .ident, k "=", .alt [r "ordinary_let_rhs", r "propagate_let_rhs", r "value_match", r "value_if"]]

/-- The bindings of a call's results and of a destructured place. -/
def letOthers : List Ebnf :=
  [.seq [k "(", .term .ident, .plus (.seq [k ",", .term .ident]), k ")", k "=", r "call", k ";"],
   .seq [.alt [.term .typeid, r "type_path"], k "(",
     .opt (.alt [.seq [r "fieldbind_list", .opt (.seq [k ",", k ".."])], k ".."]), k ")", k "=", .opt (k "move"),
     r "place", k ";"]]

theorem chk_stmt : rhsIs "stmt" (.alt (stmtNames.map r)) = true := by decide +kernel
theorem chk_let : rhsIs "let_stmt" (.seq [k "let", .alt (letBind :: letOthers)]) = true := by decide +kernel
theorem chk_if : rhsIs "if_stmt" (.seq (condPre ++ blockTail ifPost)) = true := by decide +kernel
theorem chk_vif : rhsIs "value_if" (.seq (condPre ++ blockTail vifPost)) = true := by decide +kernel
theorem chk_loop : rhsIs "loop_stmt" (.seq (loopPre ++ blockTail [])) = true := by decide +kernel
theorem chk_for : rhsIs "for_stmt" (.seq (forPre ++ blockTail [])) = true := by decide +kernel
theorem chk_atomic : rhsIs "atomic_stmt" (.seq (atomicPre ++ blockTail [])) = true := by decide +kernel
theorem chk_arm : rhsIs "arm" (.seq (armPre ++ blockTail [])) = true := by decide +kernel
theorem chk_match : rhsIs "match_stmt" (.seq (matchPre ++ armsTail)) = true := by decide +kernel
theorem chk_vmatch : rhsIs "value_match" (.seq (matchPre ++ armsTail)) = true := by decide +kernel

theorem chk_set : refsOK "set_stmt" = true := by decide +kernel
theorem chk_expr : refsOK "expr_stmt" = true := by decide +kernel
theorem chk_return : refsOK "return_stmt" = true := by decide +kernel
theorem chk_invariant : refsOK "invariant_stmt" = true := by decide +kernel
theorem chk_continue : refsOK "continue_stmt" = true := by decide +kernel
theorem chk_give : refsOK "give_stmt" = true := by decide +kernel
theorem chk_break : refsOK "break_stmt" = true := by decide +kernel

/-- Raw formation of the one byte `{` gives one punctuation token. -/
theorem brace_formed :
    (match formSegment 0 (bytesOf "{") with
     | Except.ok [u] => u.shape == Shape.punct
     | _ => false) = true := by
  decide +kernel

end DeliveryProof

end Kernel
