module

public import Whitefoot.DescribeProof.Forms.HeldSlots
public import Whitefoot.DescribeProof.Forms.ObjectArgs
public import Whitefoot.DescribeProof.Forms.PlainTrees
public import Whitefoot.SourceStarts

/-!
# The statement a moved part's second row evaluates (part L8, #2123)

The second row evaluates the statement with other operands (`moved_written`). A
statement with one expression keeps its shape (`RowKids`), with the expression
replaced (`RowKids.moved`). Where that expression is a call, it calls the same
function, marked as it was, and its arguments are the operands the row reads
(`restated_moved`), each of which stands for the one the source wrote.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.RootTypes

/-! ## A list with some members replaced -/

section Refill

variable {is : Tree → Bool}

theorem refill_nil (ks : List Tree) : refill is ks [] = ks := by cases ks <;> simp only [refill]

theorem refill_filter : ∀ (ks ns : List Tree), ns.length = (ks.filter is).length → (∀ n ∈ ns, is n = true) →
    (refill is ks ns).filter is = ns
  | [], ns, len, _ => by
    obtain rfl := List.length_eq_zero_iff.1 len
    simp only [refill, List.filter_nil]
  | k :: ks, [], len, _ => by
    rw [refill_nil]
    exact List.length_eq_zero_iff.1 len.symm
  | k :: ks, n :: ns, len, all => by
    simp only [refill]
    split
    · next hk =>
      rw [List.filter_cons, ite_eq_left hk] at len
      rw [List.filter_cons, ite_eq_left (all n List.mem_cons_self),
        refill_filter ks ns (Nat.succ.inj len) fun x mem => all x (List.mem_cons_of_mem _ mem)]
    · next hk =>
      rw [List.filter_cons, ite_eq_right hk] at len
      rw [List.filter_cons, ite_eq_right hk, refill_filter ks (n :: ns) len all]

theorem refill_find {e n : Tree} (fits : is n = true) : ∀ (ks : List Tree), ks.find? is = some e →
    (refill is ks [n]).find? is = some n
  | [], found => by cases found
  | k :: ks, found => by
    simp only [refill]
    split
    · rw [List.find?_cons_of_pos fits]
    · next hk =>
      rw [List.find?_cons_of_neg hk] at found ⊢
      exact refill_find fits ks found

end Refill

/-! ## A statement with one expression -/

/-- The statement `s` writes the one expression `e` of its row, and has one of
these shapes. -/
inductive RowKids (e : Tree) : Tree → Prop
  | bare (c : Tree) (b : Tok) : e = .node "expr" [c] → RowKids e (.node "expr_stmt" [c, .leaf b])
  | sets (x : Tok) (p : List Tree) (y z : Tok) : e.prod = "expr" →
      RowKids e (.node "set_stmt" [.leaf x, .node "place" p, .leaf y, e, .leaf z])
  | gives (x y : Tok) : e.prod = "expr" → RowKids e (.node "give_stmt" [.leaf x, e, .leaf y])
  | lets (x y z : Tok) (v : String) (cs : List Tree) : v ∈ letRights → cs.find? (·.prod == "expr") = some e →
      formOf (.node "let_stmt" [.leaf x, .leaf y, .leaf z, .node v cs]) = none →
      RowKids e (.node "let_stmt" [.leaf x, .leaf y, .leaf z, .node v cs])
  | returns (ks : List Tree) : ks.filter (·.prod == "expr") = [e] → RowKids e (.node "return_stmt" ks)
  | tests (p : String) (ks : List Tree) : p ∈ ["if_stmt", "match_stmt", "value_if"] →
      ks.find? (·.prod == "expr") = some e → RowKids e (.node p ks)

theorem RowKids.prod {e s : Tree} (kids : RowKids e s) : e.prod = "expr" := by
  cases kids with
  | bare c b is => rw [is]; rfl
  | sets _ _ _ _ is => exact is
  | gives _ _ is => exact is
  | lets _ _ _ _ _ _ found _ => exact eq_of_beq (by have is := List.find?_some found; exact is)
  | returns ks one =>
    have mem : e ∈ ks.filter (·.prod == "expr") := by rw [one]; exact List.mem_singleton.2 rfl
    exact eq_of_beq (List.mem_filter.1 mem).2
  | tests _ _ _ found => exact eq_of_beq (by have is := List.find?_some found; exact is)

/-- That expression is the row's only one. -/
theorem RowKids.rows {e s : Tree} (kids : RowKids e s) : rowExprs s = [e] := by
  obtain ⟨es, rfl⟩ := node_of kids.prod (by decide)
  cases kids with
  | bare c b is => simp [rowExprs, Tree.prod, Tree.kids, is]
  | sets => simp [rowExprs, Tree.prod, Tree.kids]
  | gives => simp [rowExprs, Tree.prod, Tree.kids]
  | lets x y z v cs right found _ =>
    simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at right
    rcases right with rfl | rfl | rfl | rfl <;> simpa [rowExprs, letRights, Tree.prod, Tree.kids] using found
  | returns ks one => simpa [rowExprs, Tree.prod, Tree.kids] using one
  | tests p ks is found =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at is
    rcases is with rfl | rfl | rfl <;> simpa [rowExprs, Tree.prod, Tree.kids] using found

/-- With another expression the statement keeps its shape. -/
theorem RowKids.moved {e s n : Tree} (kids : RowKids e s) (is : n.prod = "expr")
    (one : ∀ c, e = .node "expr" [c] → ∃ c', n = .node "expr" [c']) :
    RowKids n (.node s.prod (withRowExprs s [n]).kids) := by
  obtain ⟨es, rfl⟩ := node_of kids.prod (by decide)
  obtain ⟨ns, rfl⟩ := node_of is (by decide)
  cases kids with
  | bare c b eq =>
    obtain ⟨c', eq'⟩ := one c eq
    obtain rfl : ns = [c'] := (Tree.node.inj eq').2
    have eq : (Tree.node "expr_stmt" [c, .leaf b]).prod = "expr_stmt" ∧
        (withRowExprs (.node "expr_stmt" [c, .leaf b]) [.node "expr" [c']]).kids = [c', .leaf b] := by
      constructor
      · rfl
      · simp [withRowExprs, refill, Tree.prod, Tree.kids]
    rw [eq.1, eq.2]
    exact .bare c' b rfl
  | sets x p y z =>
    have eq : (withRowExprs (.node "set_stmt" [.leaf x, .node "place" p, .leaf y, .node "expr" es, .leaf z])
        [.node "expr" ns]).kids = [.leaf x, .node "place" p, .leaf y, .node "expr" ns, .leaf z] := by
      simp [withRowExprs, refill, Tree.prod, Tree.kids]
    rw [eq]
    exact .sets x p y z rfl
  | gives x y =>
    have eq : (withRowExprs (.node "give_stmt" [.leaf x, .node "expr" es, .leaf y]) [.node "expr" ns]).kids =
        [.leaf x, .node "expr" ns, .leaf y] := by
      simp [withRowExprs, refill, Tree.prod, Tree.kids]
    rw [eq]
    exact .gives x y rfl
  | lets x y z v cs right found form =>
    have eq : (withRowExprs (.node "let_stmt" [.leaf x, .leaf y, .leaf z, .node v cs]) [.node "expr" ns]).kids =
        [.leaf x, .leaf y, .leaf z, .node v (refill (·.prod == "expr") cs [.node "expr" ns])] := by
      simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at right
      rcases right with rfl | rfl | rfl | rfl <;> simp [withRowExprs, letRights, Tree.prod, Tree.kids]
    rw [eq]
    exact .lets x y z v _ right (refill_find (by rfl) cs found) (by simpa [formOf] using form)
  | returns ks all =>
    have eq : (withRowExprs (.node "return_stmt" ks) [.node "expr" ns]).kids =
        refill (·.prod == "expr") ks [.node "expr" ns] := by
      simp [withRowExprs, Tree.prod, Tree.kids]
    rw [eq]
    exact .returns _ (refill_filter ks _ (by rw [all]; rfl) fun n mem => by rw [List.mem_singleton.1 mem]; rfl)
  | tests p ks is found =>
    have eq : (withRowExprs (.node p ks) [.node "expr" ns]).kids =
        refill (·.prod == "expr") ks [.node "expr" ns] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at is
      rcases is with rfl | rfl | rfl <;> simp [withRowExprs, Tree.prod, Tree.kids]
    rw [eq]
    exact .tests p _ is (refill_find (by rfl) ks found)

/-- A binding statement of one of the shapes binds one name. -/
theorem RowKids.form {e s : Tree} (kids : RowKids e s) (is : s.prod = "let_stmt") : formOf s = none := by
  cases kids with
  | bare _ _ _ => exact absurd (show "expr_stmt" = "let_stmt" from is) (by decide)
  | sets _ _ _ _ _ => exact absurd (show "set_stmt" = "let_stmt" from is) (by decide)
  | gives _ _ _ => exact absurd (show "give_stmt" = "let_stmt" from is) (by decide)
  | lets _ _ _ _ _ _ _ form => exact form
  | returns _ _ => exact absurd (show "return_stmt" = "let_stmt" from is) (by decide)
  | tests p ks among _ =>
    have is : p = "let_stmt" := is
    subst is
    exact absurd among (by decide)

/-- A statement whose row evaluates an expression has a name, and is none that a
guard belongs to. -/
theorem row_named {s e : Tree} (mem : e ∈ rowExprs s) : s.prod ≠ "" ∧ s.prod ∉ guardNames := by
  refine ⟨fun none_ => by simp [rowExprs, none_] at mem, fun guard => ?_⟩
  simp only [guardNames, List.mem_cons, List.not_mem_nil, or_false] at guard
  rcases guard with guard | guard | guard <;> simp [rowExprs, guard] at mem

/-- A statement of the source that binds one name, with an expression of its row,
has one of the shapes. -/
theorem row_kids {s e : Tree} (grown : Grown s) (form : s.prod = "let_stmt" → formOf s = none)
    (mem : e ∈ rowExprs s)
    (single : s.prod = "return_stmt" → s.kids.filter (·.prod == "expr") = [e]) : RowKids e s := by
  have whole : ∀ {p : String}, p ≠ "" → s.prod = p → s = .node p s.kids := fun {p} some_ is => by
    cases s with
    | leaf _ => exact absurd is.symm some_
    | node q ks =>
      obtain rfl : q = p := is
      rfl
  by_cases ret : s.prod = "return_stmt"
  · rw [whole (by decide) ret]
    exact .returns _ (single ret)
  by_cases bare : s.prod = "expr_stmt"
  · have eq := whole (by decide) bare
    obtain ⟨c, b, kids⟩ := call_kids (grown _ _ eq)
    rw [kids] at eq
    rw [eq] at mem ⊢
    exact .bare _ b (List.mem_singleton.1 mem)
  by_cases sets : s.prod = "set_stmt"
  · have eq := whole (by decide) sets
    obtain ⟨x, p, y, e0, z, kids⟩ := set_kids (grown _ _ eq)
    rw [kids] at eq
    rw [eq] at mem ⊢
    obtain rfl : e = .node "expr" e0 := by simpa [rowExprs, Tree.prod, Tree.kids] using mem
    exact .sets x p y z rfl
  by_cases gives : s.prod = "give_stmt"
  · have eq := whole (by decide) gives
    obtain ⟨x, e0, y, kids⟩ := give_kids (grown _ _ eq)
    rw [kids] at eq
    rw [eq] at mem ⊢
    obtain rfl : e = .node "expr" e0 := by simpa [rowExprs, Tree.prod, Tree.kids] using mem
    exact .gives x y rfl
  by_cases lets : s.prod = "let_stmt"
  · have form := form lets
    have eq := whole (by decide) lets
    obtain ⟨x, y, z, v, cs, kids, _, _, _, right⟩ := FormsProof.let_kids (grown _ _ eq) (by rw [← eq]; exact form)
    rw [kids] at eq
    rw [eq] at mem form ⊢
    refine .lets x y z v cs right ?_ form
    simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at right
    rcases right with rfl | rfl | rfl | rfl <;> simpa [rowExprs, letRights, Tree.prod, Tree.kids] using mem
  have others : s.prod ∈ ["if_stmt", "match_stmt", "value_if"] := by
    unfold rowExprs at mem
    split at mem
    all_goals first
      | exact absurd mem List.not_mem_nil
      | (next is => first
          | exact absurd is ret
          | exact absurd is sets
          | exact absurd is gives
          | exact absurd is bare
          | exact absurd is lets
          | (rw [is]; decide))
  have some_ : s.prod ≠ "" := fun is => by
    rw [is] at others
    exact absurd others (by decide)
  rw [whole some_ rfl]
  refine .tests _ _ others ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at others
  rcases others with is | is | is <;> simpa [rowExprs, is] using mem

/-- Recover the source operand of a second row. Only a return needs
the number of expressions on the rewritten row. -/
theorem moved_row_kids {s : Tree} {scope : List (String × String)} {move : PartMove}
    (grown : Grown s) (form : s.prod = "let_stmt" → formOf s = none)
    (moved : partMove? scope s = some move)
    (single : s.prod = "return_stmt" → ∃ x, move.stmt.kids.filter (·.prod == "expr") = [x]) :
    ∃ original, RowKids original s := by
  by_cases ret : s.prod = "return_stmt"
  · obtain ⟨_, one⟩ := single ret
    obtain ⟨original, _, back, _⟩ := SourceStarts.moved_return moved ret one
    refine ⟨original, row_kids grown form ?_ (fun _ => back)⟩
    rw [SourceStarts.return_rows ret, back]
    exact List.mem_singleton.2 rfl
  · obtain ⟨original, inside⟩ := List.exists_mem_of_ne_nil _ (SourceStarts.moved_rows moved)
    exact ⟨original, row_kids grown form inside (fun eq => absurd eq ret)⟩

/-! ## A call with other arguments -/

/-- The children of a call with the operands `ops`, as `withOperands` gives them. -/
def withArguments (ops : List Tree) (k : Tree) : Tree :=
  if k.prod == "atom_list" then .node k.prod (refill (·.prod == "atom") k.kids ops)
  else if k.prod == "fieldinit_list" then
    .node k.prod (refill (·.prod == "fieldinit") k.kids
      (((k.kids.filter (·.prod == "fieldinit")).zip ops).map fun (i, a) => Tree.node i.prod (i.kids.dropLast ++ [a])))
  else k

theorem withArguments_prod (ops : List Tree) (k : Tree) : (withArguments ops k).prod = k.prod := by
  unfold withArguments
  split
  · rfl
  · split <;> rfl

/-- An expression that is a call once it has other operands was one before. -/
theorem withOperands_call {e : Tree} (prod : e.prod = "expr") {ops ck' : List Tree}
    (atoms : ∀ o ∈ ops, o.prod = "atom") (kids : (withOperands e ops).kids = [.node "call" ck']) :
    ∃ ck, e.kids = [.node "call" ck] ∧ ck' = ck.map (withArguments ops) := by
  obtain ⟨ks, rfl⟩ := node_of prod (by decide)
  unfold withOperands at kids
  simp only [Tree.kids] at kids ⊢
  have original : ∃ ck, ks = [.node "call" ck] := by
    split at kids
    · cases kids
    · cases kids
      exact absurd (show "call" = "atom" from atoms _ List.mem_cons_self) (by decide)
    · exact absurd (Tree.node.inj (List.cons.inj kids).1).1 (by decide)
    · exact ⟨_, rfl⟩
    · exact ⟨_, kids⟩
  obtain ⟨ck, rfl⟩ := original
  exact ⟨ck, rfl, (Tree.node.inj (List.cons.inj kids).1).2.symm⟩

/-- An expression of one tree is still one with other operands. -/
theorem withOperands_one (c : Tree) (ops : List Tree) :
    ∃ c', withOperands (.node "expr" [c]) ops = .node "expr" [c'] := by
  unfold withOperands
  simp only [Tree.kids, Tree.prod]
  split
  · next eq => cases eq
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem call_leaf (ops ck : List Tree) (w : String) : hasLeaf (ck.map (withArguments ops)) w = hasLeaf ck w := by
  unfold hasLeaf
  rw [List.any_map]
  refine congrArg (List.any ck) (funext fun k => ?_)
  cases k with
  | leaf t => rfl
  | node p ks =>
    have shape : ∃ ks', withArguments ops (.node p ks) = .node p ks' := by
      unfold withArguments
      split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩
    obtain ⟨ks', shape⟩ := shape
    simp only [Function.comp, shape]

theorem call_callee (ops ck : List Tree) :
    (ck.map (withArguments ops)).find? (·.prod == "callee") = ck.find? (·.prod == "callee") := by
  rw [List.find?_map]
  have same : ((fun k : Tree => k.prod == "callee") ∘ withArguments ops) = fun k => k.prod == "callee" := by
    funext k
    simp only [Function.comp, withArguments_prod]
  rw [same]
  cases found : ck.find? (·.prod == "callee") with
  | none => rfl
  | some k =>
    have is : k.prod = "callee" := eq_of_beq (by have h := List.find?_some found; exact h)
    simp [withArguments, is]

theorem call_resolved (prm : RowParams) (src : Source) (ops ck : List Tree) :
    resolveCall prm src (.node "call" (ck.map (withArguments ops))) = resolveCall prm src (.node "call" ck) := by
  unfold resolveCall
  simp only [Tree.kids]
  rw [call_callee]

/-- The list of a call's arguments is where it was. -/
theorem arguments_found (ops ck : List Tree) :
    (ck.map (withArguments ops)).find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") =
      (ck.find? fun k => k.prod == "atom_list" || k.prod == "fieldinit_list").map (withArguments ops) := by
  rw [List.find?_map]
  have same : ((fun k : Tree => k.prod == "atom_list" || k.prod == "fieldinit_list") ∘ withArguments ops) =
      fun k => k.prod == "atom_list" || k.prod == "fieldinit_list" := by
    funext k
    simp only [Function.comp, withArguments_prod]
  rw [same]

/-- The initializers of a call with other atoms. -/
theorem inits_operands : ∀ (is ops : List Tree), (∀ i ∈ is, ∃ n c a, i = .node "fieldinit" [.leaf n, c, a]) →
    ops.length = is.length →
    ((((is.zip ops).map fun (i, a) => Tree.node i.prod (i.kids.dropLast ++ [a])).filterMap fun f =>
      match f.kids with
      | [.leaf n, _, a] => some (some n.text, a)
      | _ => (none : Option (Option String × Tree))).map (·.2)) = ops
  | [], ops, _, len => by
    obtain rfl := List.length_eq_zero_iff.1 len
    rfl
  | i :: is, [], _, len => by cases len
  | i :: is, o :: ops, all, len => by
    obtain ⟨n, c, a, rfl⟩ := all i List.mem_cons_self
    have rest := inits_operands is ops (fun x mem => all x (List.mem_cons_of_mem _ mem)) (Nat.succ.inj len)
    simp only [List.zip_cons_cons, List.map_cons, Tree.kids, Tree.prod, List.dropLast, List.cons_append,
      List.nil_append, List.filterMap_cons]
    exact congrArg (o :: ·) rest

/-- The arguments of a call with other operands are these. -/
theorem call_operands_moved {ck ops : List Tree} (derived : Each RootTypes.Derived (.node "call" ck))
    (atoms : ∀ o ∈ ops, o.prod = "atom") (len : ops.length = (callArgs ck).length) :
    (callArgs (ck.map (withArguments ops))).map (·.2) = ops := by
  unfold callArgs at len ⊢
  rw [arguments_found]
  cases found : ck.find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") with
  | none =>
    rw [found] at len
    obtain rfl := List.length_eq_zero_iff.1 len
    rfl
  | some k =>
    rw [found] at len
    have mem := List.mem_of_find?_eq_some found
    have kind : k.prod = "atom_list" ∨ k.prod = "fieldinit_list" := by
      have := List.find?_some found
      simpa using this
    rcases kind with kind | kind
    · obtain ⟨as, rfl⟩ := node_of kind (by decide)
      have len : ops.length = (as.filter (·.prod == "atom")).length := by simpa using len
      have with_ : withArguments ops (.node "atom_list" as) = .node "atom_list" (refill (·.prod == "atom") as ops) := by
        simp [withArguments, Tree.prod, Tree.kids]
      rw [Option.map_some, with_]
      show (((refill (·.prod == "atom") as ops).filter (·.prod == "atom")).map fun a => ((none : Option String), a)).map
        (·.2) = ops
      rw [refill_filter as ops len fun o mem => beq_iff_eq.2 (atoms o mem), List.map_map]
      exact List.map_id _
    · obtain ⟨fs, rfl⟩ := node_of kind (by decide)
      have list : Each RootTypes.Derived (.node "fieldinit_list" fs) := derived.kid mem
      have shaped : ∀ i ∈ fs.filter (·.prod == "fieldinit"), ∃ n c a, i = .node "fieldinit" [.leaf n, c, a] := by
        intro i there
        obtain ⟨inside, is⟩ := List.mem_filter.1 there
        obtain ⟨ks, rfl⟩ := node_of (eq_of_beq is) (by decide)
        obtain ⟨n, c, a, rfl⟩ := fieldinit_shape (list.kid inside).self
        exact ⟨n, c, a, rfl⟩
      have all : ∀ (l : List Tree), (∀ i ∈ l, ∃ n c a, i = .node "fieldinit" [.leaf n, c, a]) →
          (l.filterMap fun f => match f.kids with
            | [.leaf n, _, a] => some (some n.text, a)
            | _ => (none : Option (Option String × Tree))).length = l.length := by
        intro l
        induction l with
        | nil => exact fun _ => rfl
        | cons i l ih =>
          intro shaped
          obtain ⟨n, c, a, rfl⟩ := shaped i List.mem_cons_self
          exact congrArg Nat.succ (ih fun x mem => shaped x (List.mem_cons_of_mem _ mem))
      have len : ops.length = (fs.filter (·.prod == "fieldinit")).length := by
        rw [← all _ shaped]
        exact len
      have with_ : withArguments ops (.node "fieldinit_list" fs) = .node "fieldinit_list" (refill
          (·.prod == "fieldinit") fs (((fs.filter (·.prod == "fieldinit")).zip ops).map fun (i, a) =>
            Tree.node i.prod (i.kids.dropLast ++ [a]))) := by
        simp [withArguments, Tree.prod, Tree.kids]
      rw [Option.map_some, with_]
      have inits : ∀ x ∈ ((fs.filter (·.prod == "fieldinit")).zip ops).map
          (fun (i, a) => Tree.node i.prod (i.kids.dropLast ++ [a])), (x.prod == "fieldinit") = true := by
        intro x there
        obtain ⟨⟨i, a⟩, paired, rfl⟩ := List.mem_map.1 there
        exact (List.mem_filter.1 (List.of_mem_zip paired).1).2
      show ((((refill (·.prod == "fieldinit") fs _).filter (·.prod == "fieldinit")).filterMap _).map
        (fun x : Option String × Tree => x.2)) = ops
      rw [refill_filter fs _ (by rw [List.length_map, List.length_zip, len, Nat.min_self]) inits]
      exact inits_operands _ ops shaped len

/-! ## The second row's call -/

section Call

variable {scope : List (String × String)} {s e : Tree} {m : PartMove}

/-- The second row's operands stand for those the source wrote. -/
theorem moved_written (moves : partMove? scope s = some m) (one : rowExprs s = [e]) (W : RootTypes.Written e) :
    ∃ ops, m.stmt = .node s.prod (withRowExprs s [withOperands e ops]).kids ∧ ops.map m.written = operandsOf e ∧
      m.written (withOperands e ops) = e ∧ Numbered m.held ∧ (∀ o ∈ ops, o.prod = "atom") ∧
      (∀ z ∈ m.held, moveOf z.1 ∈ ops ∨ (∃ b ∈ ops, Borrowing b) ∧ ∃ a ∈ operandsOf e, Borrowing a) ∧
      ∀ o ∈ ops, o ∈ operandsOf e ∨ Borrowing o ∨ ∃ x, o = moveOf x := by
  unfold partMove? at moves
  generalize endedOwners scope s = ended at moves
  cases ended with
  | nil => cases moves
  | cons owner owners =>
    have moves := Option.some.inj moves
    rw [one] at moves
    have fits : ∀ a ∈ operandsOf e, Each Fit a := fun a ha => operand_fit W.fit a ha
    let I : List Tree → List Tree × List (String × Tree) → Prop := fun pre st => Restored [] pre st ∧
      (∀ o ∈ st.1, o.prod = "atom") ∧
        (∀ z ∈ st.2, moveOf z.1 ∈ st.1 ∨ (∃ b ∈ st.1, Borrowing b) ∧ ∃ a ∈ pre, Borrowing a) ∧
          ∀ o ∈ st.1, o ∈ operandsOf e ∨ Borrowing o ∨ ∃ x, o = moveOf x
    have inner := folded_along (I := I) ((operandsOf e).drop (updateOperands s))
      ((operandsOf e).take (updateOperands s)) ((operandsOf e).take (updateOperands s), [])
      ⟨⟨Numbered.nil, List.prefix_refl _,
          fun m _ n => written_all_fit n _ fun a ha => fits a (List.mem_of_mem_take ha)⟩,
        fun o mem => W.atoms o (List.mem_of_mem_take mem), fun _ mem => absurd mem List.not_mem_nil,
        fun o mem => .inl (List.mem_of_mem_take mem)⟩
      (f := fun (done, held) a =>
        let (a', held) := holdOperand scope (owner :: owners) held a
        (done ++ [a'], held))
      fun pre st a ha h => by
        obtain ⟨done, held⟩ := st
        obtain ⟨restored, prods, each, tops⟩ := h
        have ha := List.mem_of_mem_drop ha
        obtain ⟨ak, rfl⟩ := node_of (W.atoms a ha) (by decide)
        obtain ⟨prod, new⟩ := holdOperand_held (scope := scope) (ended := owner :: owners) held
          (a := .node "atom" ak) rfl
        have top := holdOperand_top (scope := scope) (ended := owner :: owners) held (.node "atom" ak)
        refine ⟨restored.snoc (holdOperand_restores (scope := scope) (ended := owner :: owners) restored.1 (fits _ ha)),
          fun o mem => ?_, fun z mem => ?_, fun o mem => ?_⟩
        rotate_left 2
        · rcases List.mem_append.1 mem with mem | mem
          · exact tops o mem
          · rw [List.mem_singleton.1 mem]
            exact top.imp_left fun same => by rw [same]; exact ha
        · rcases List.mem_append.1 mem with mem | mem
          · exact prods o mem
          · rw [List.mem_singleton.1 mem]
            exact prod
        · rcases new with ⟨borrow, source⟩ | new
          · exact .inr ⟨⟨_, List.mem_append_right _ List.mem_cons_self, borrow⟩,
              ⟨_, List.mem_append_right _ List.mem_cons_self, source⟩⟩
          · rcases new z mem with old | here
            · rcases each z old with there | ⟨⟨b, hb, is⟩, ⟨a', ha', is'⟩⟩
              · exact .inl (List.mem_append_left _ there)
              · exact .inr ⟨⟨b, List.mem_append_left _ hb, is⟩, ⟨a', List.mem_append_left _ ha', is'⟩⟩
            · exact .inl (List.mem_append_right _ (List.mem_singleton.2 here.symm))
    rw [List.take_append_drop] at inner
    subst moves
    exact ⟨_, rfl, inner.1.2.2 _ (List.prefix_refl _) inner.1.1,
      operands_written inner.1.1 W (inner.1.2.2 _ (List.prefix_refl _) inner.1.1), inner.1.1, inner.2⟩

/-- Some operand of a statement that moves a part is the part. -/
theorem part_moved (moves : partMove? scope s = some m) (one : rowExprs s = [e]) :
    ∃ a ∈ operandsOf e, (movedPart? a).isSome = true := by
  refine Classical.byContradiction fun no => ?_
  have none_ : ∀ a ∈ operandsOf e, movedPart? a = none := fun a mem => by
    cases is : movedPart? a with
    | none => rfl
    | some x => exact absurd ⟨a, mem, by rw [is]; rfl⟩ no
  have ended : endedOwners scope s = [] := by
    have all : ((operandsOf e).drop (updateOperands s)).filterMap movedPart? = [] :=
      List.filterMap_eq_nil_iff.2 fun a mem => none_ a (List.mem_of_mem_drop mem)
    unfold endedOwners
    rw [one, List.flatMap_singleton, all]
    rfl
  unfold partMove? at moves
  rw [ended] at moves
  cases moves

/-- The arguments of a call. -/
abbrev argumentsOf (ck : List Tree) : List Tree := (callArgs ck).map (·.2)

/-- The call `ck` of the expression `e` of the source's statement `s` as the row
that executes `t` writes it: the call `ck'` of `e'`, of the same callee and with the
same markers, each argument for the one the source wrote. -/
structure Restated (prm : RowParams) (src : Source) (written : Tree → Tree) (s t e e' : Tree) (ck ck' : List Tree) :
    Prop where
  source : e = .node "expr" [.node "call" ck]
  call : e' = .node "expr" [.node "call" ck']
  kids : RowKids e' t
  back : written e' = e
  leaf : ∀ w, hasLeaf ck' w = hasLeaf ck w
  resolved : resolveCall prm src (.node "call" ck') = resolveCall prm src (.node "call" ck)
  args : (argumentsOf ck').map written = argumentsOf ck
  atoms : ∀ a ∈ argumentsOf ck', a.prod = "atom"
  bare : ∀ k, .node "atom" [k] ∈ argumentsOf ck' → written (.node "atom" [k]) = .node "atom" [written k]
  exprs : ∀ a, written (atomExpr a) = atomExpr (written a)
  binding : ∀ a y b k, s = SourceStarts.letCall a y b ck k → t = SourceStarts.letCall a y b ck' k

/-- The source's own statement states its call as it is. -/
theorem restated_own (prm : RowParams) (src : Source) (kids : RowKids e s) (W : RootTypes.Written e) {e' : Tree}
    (mem : e' ∈ rowExprs s) {ck' : List Tree} (call : e'.kids = [.node "call" ck']) :
    Restated prm src id s s e e' ck' ck' := by
  rw [kids.rows] at mem
  obtain rfl := List.mem_singleton.1 mem
  obtain ⟨ks, rfl⟩ := node_of W.prod (by decide)
  obtain rfl : ks = [.node "call" ck'] := call
  exact {
    source := rfl
    call := rfl
    kids := kids
    back := rfl
    leaf := fun _ => rfl
    resolved := rfl
    args := List.map_id _
    atoms := W.atoms
    bare := fun _ _ => rfl
    exprs := fun _ => rfl
    binding := fun _ _ _ _ eq => eq }

/-- The second row of a statement that moves a part states the source's call with
the operands it reads, which move each held value or have a borrow among them. -/
theorem restated_moved (prm : RowParams) (src : Source) (moves : partMove? scope s = some m) (kids : RowKids e s)
    (W : RootTypes.Written e) {e' : Tree} (mem : e' ∈ rowExprs m.stmt) {ck' : List Tree}
    (call : e'.kids = [.node "call" ck']) :
    ∃ ck, Restated prm src m.written s m.stmt e e' ck ck' ∧ (∃ a ∈ argumentsOf ck, (movedPart? a).isSome = true) ∧
      ∀ z ∈ m.held, moveOf z.1 ∈ argumentsOf ck' ∨
        (∃ b ∈ argumentsOf ck', Borrowing b) ∧ ∃ a ∈ argumentsOf ck, Borrowing a := by
  obtain ⟨ops, stmt, back, written, numbered, atoms, held, tops⟩ := moved_written moves kids.rows W
  have shaped : RowKids (withOperands e ops) m.stmt := by
    rw [stmt]
    refine kids.moved W.prod fun c eq => ?_
    rw [eq]
    exact withOperands_one c ops
  obtain rfl : e' = withOperands e ops := by
    rw [shaped.rows] at mem
    exact List.mem_singleton.1 mem
  obtain ⟨ck, before, rfl⟩ := withOperands_call W.prod atoms call
  have operands : operandsOf e = argumentsOf ck := by
    unfold operandsOf
    rw [before]
    rfl
  rw [operands] at back held
  have args : argumentsOf (ck.map (withArguments ops)) = ops :=
    call_operands_moved (W.call ck before) atoms (by simpa [argumentsOf] using congrArg List.length back)
  have source : e = .node "expr" [.node "call" ck] := by
    obtain ⟨ks, rfl⟩ := node_of W.prod (by decide)
    rw [show ks = [.node "call" ck] from before]
  have restated : withOperands e ops = .node "expr" [.node "call" (ck.map (withArguments ops))] := by
    obtain ⟨ks, eq⟩ := node_of shaped.prod (by decide)
    rw [eq] at call ⊢
    rw [show ks = [.node "call" (ck.map (withArguments ops))] from call]
  refine ⟨ck, {
    source := source
    call := restated
    kids := shaped
    back := written
    leaf := call_leaf ops ck
    resolved := call_resolved prm src ops ck
    args := by rw [args]; exact back
    atoms := by rw [args]; exact atoms
    bare := fun k mem => by
      rw [args] at mem
      rcases tops _ mem with own | ⟨w, p, kids⟩ | ⟨x, eq⟩
      · have fit := operand_fit W.fit _ own
        rw [written_fit numbered _ fit, written_fit numbered _ (fit.kid List.mem_cons_self)]
      · obtain rfl : k = .node "borrow_expr" [w, p] := (List.cons.inj kids).1
        exact written_single _ fun _ => node_apart (by decide)
      · cases eq
    exprs := written_expr
    binding := fun a y b k eq => ?_ }, ?_, ?_⟩
  · rw [stmt, restated, eq]
    simp [withRowExprs, SourceStarts.letCall, letRights, refill, Tree.prod, Tree.kids]
  · rw [← operands]
    exact part_moved moves kids.rows
  · rw [args]
    exact held

end Call

end FormsProof

end Kernel
