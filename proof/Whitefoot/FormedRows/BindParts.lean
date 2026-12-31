module

public import Whitefoot.FormedRows.Bindings

/-! # The call of a tuple binding and the place of a destructuring -/

@[expose] public section


namespace Kernel.FormedRows

def put (es : List Tree) (k : Tree) : Tree :=
  if k.prod == "call" then ((es.flatMap Tree.kids).find? (·.prod == "call")).getD k
  else if letRights.contains k.prod then .node k.prod (refill (·.prod == "expr") k.kids es)
  else if k.prod == "place" then (((es.flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place")).getD k
  else k

variable {pre : List Tree} {pi : PosInfo} {l x semi : Tok} {ks : List Tree}

private theorem skip (plain : ∀ k ∈ pre, PlainBinder k) (move : Bool) (rest : List Tree) :
    (pre ++ rest).findSome? (bindingRight move) = rest.findSome? (bindingRight move) := by
  induction pre with
  | nil => rfl
  | cons a xs ih =>
    have no := plain _ List.mem_cons_self
    simp only [PlainBinder, List.mem_cons, not_or] at no
    have miss : bindingRight move a = none := by simp [bindingRight, no.1, no.2.1, no.2.2]
    rw [List.cons_append, List.findSome?_cons, miss]
    exact ih (fun k m => plain k (List.mem_cons_of_mem _ m))

private theorem keep (plain : ∀ k ∈ pre, PlainBinder k) (es : List Tree) :
    pre.map (put es) = pre := by
  induction pre with
  | nil => rfl
  | cons a xs ih =>
    have no := plain a List.mem_cons_self
    simp only [PlainBinder, List.mem_cons, not_or] at no
    have same : put es a = a := by simp [put, no.1, no.2.1, no.2.2]
    rw [List.map_cons, same, ih (fun k m => plain k (List.mem_cons_of_mem _ m))]

private theorem find_last {p : String} (plain : ∀ k ∈ pre, PlainBinder k)
    (name : p = "call" ∨ p = "place") :
    (pre ++ [Tree.node p ks, Tree.leaf semi]).find? (fun k : Tree => k.prod == p) = some (.node p ks) := by
  induction pre with
  | nil => simp [Tree.prod]
  | cons a xs ih =>
    have no := plain a List.mem_cons_self
    have miss : (a.prod == p) = false := by
      simp only [PlainBinder, List.mem_cons, not_or] at no
      rcases name with rfl | rfl
      · simp [no.2.1]
      · simp [no.1]
    rw [List.cons_append, List.find?, miss]
    exact ih (fun k m => plain k (List.mem_cons_of_mem _ m))

private theorem front {ty : Tree} (ok : PlainBinder ty) (plain : ∀ k ∈ pre, PlainBinder k) :
    ∀ k ∈ Tree.leaf l :: ty :: pre, PlainBinder k := by
  intro k mem
  rcases List.mem_cons.mp mem with rfl | mem
  · change "" ∉ "place" :: "call" :: letRights; decide
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ok
  · exact plain k mem

private theorem tuple_ready {fuel : Nat} (text : x.text = "(") (plain : ∀ k ∈ pre, PlainBinder k)
    (call : CallShape fuel ks) :
    BindingReady fuel (.node "let_stmt" (.leaf l :: .leaf x :: (pre ++ [Tree.node "call" ks, Tree.leaf semi]))) := by
  refine .tuple (ck := ks) (by simp [formOf, text]) ?_ call
  exact find_last (pre := .leaf l :: .leaf x :: pre) (semi := semi)
    (front (by change "" ∉ "place" :: "call" :: letRights; decide) plain) (.inl rfl)

theorem tuple_after (stmt : pi.stmt = .node "let_stmt"
    (.leaf l :: .leaf x :: (pre ++ [Tree.node "call" ks, Tree.leaf semi])))
    (h : Within (pi.fuel / 2) pi.stmt) (text : x.text = "(") (plain : ∀ k ∈ pre, PlainBinder k) :
    (∀ e ∈ rowExprs pi.stmt, Original pi.fuel e) ∧ BindingReady pi.fuel (effective pi) := by
  rw [stmt] at h
  have call := h.child (r := "call") (js := ks) (by simp)
  have orig : Original pi.fuel (.node "expr" [.node "call" ks]) :=
    ⟨.call call.full.call, .call call.call⟩
  let head := Tree.leaf l :: Tree.leaf x :: pre
  have clean : ∀ k ∈ head, PlainBinder k :=
    front (by change "" ∉ "place" :: "call" :: letRights; decide) plain
  have one : rowExprs pi.stmt = [.node "expr" [.node "call" ks]] := by
    rw [stmt]
    let all := head ++ [Tree.node "call" ks, Tree.leaf semi]
    change (all.findSome? (bindingRight (hasLeaf all "move"))).toList = _
    rw [show all = head ++ [Tree.node "call" ks, Tree.leaf semi] from rfl, skip clean]
    rfl
  refine ⟨by rw [one]; simpa using orig, ?_⟩
  unfold effective
  cases move : partMove? pi.scope pi.stmt with
  | none => rw [stmt]; exact tuple_ready text plain call.full.call
  | some m =>
    obtain ⟨ops, args, _, same⟩ := single_move one orig move
    simp only [Option.map_some, Option.getD_some, same, stmt]
    let es := [withOperands (.node "expr" [.node "call" ks]) ops]
    change BindingReady pi.fuel (.node "let_stmt" ((head ++ [Tree.node "call" ks, Tree.leaf semi]).map (put es)))
    rw [List.map_append, keep clean]
    exact tuple_ready (l := l) (semi := semi) text plain (call.full.call.replace args)

variable {ty : Tree} {fuel : Nat}

private theorem destruct_ready (ok : PlainBinder ty)
    (mode : ∀ rest, formOf (.node "let_stmt" (.leaf l :: ty :: rest)) = some ("let_stmt", "destructure"))
    (plain : ∀ k ∈ pre, PlainBinder k) (path : Path fuel (.node "place" ks)) :
    BindingReady fuel (.node "let_stmt" (.leaf l :: ty :: (pre ++ [Tree.node "place" ks, Tree.leaf semi]))) :=
  .destruct (mode _) (find_last (pre := .leaf l :: ty :: pre) (semi := semi)
    (front ok plain) (.inr rfl)) path

private theorem put_path {a : Tree} (arg : Operand fuel a) (path : Path fuel (.node "place" ks)) :
    ∃ ps, put [.node "expr" [a]] (.node "place" ks) = .node "place" ps ∧ Path fuel (.node "place" ps) := by
  obtain ⟨shape, enough⟩ := arg
  cases shape with
  | literal | borrow => exact ⟨ks, rfl, path⟩
  | read place | move _ place =>
    cases place with
    | base x ss steps =>
      refine ⟨_, rfl, .base x ss steps, ?_⟩
      simp only [Tree.tokens, Tree.tokensList, List.length_append, List.length_cons, List.length_nil] at enough ⊢
      omega

theorem destruct_after (stmt : pi.stmt = .node "let_stmt"
    (.leaf l :: ty :: (pre ++ [Tree.node "place" ks, Tree.leaf semi])))
    (h : Within (pi.fuel / 2) pi.stmt) (ok : PlainBinder ty)
    (mode : ∀ rest, formOf (.node "let_stmt" (.leaf l :: ty :: rest)) = some ("let_stmt", "destructure"))
    (plain : ∀ k ∈ pre, PlainBinder k) :
    (∀ e ∈ rowExprs pi.stmt, Original pi.fuel e) ∧ BindingReady pi.fuel (effective pi) := by
  rw [stmt] at h
  have place := h.child (r := "place") (js := ks) (by simp)
  have path : Path pi.fuel (.node "place" ks) :=
    ⟨place.toChecked.place, by have := place.enough; omega⟩
  let head := Tree.leaf l :: ty :: pre
  let all := head ++ [Tree.node "place" ks, Tree.leaf semi]
  have clean : ∀ k ∈ head, PlainBinder k := front ok plain
  let e := Tree.node "expr" [.node "atom" [wordLeaf "move", .node "place" ks]]
  have rows : rowExprs pi.stmt = if hasLeaf all "move" then [e] else [] := by
    rw [stmt]
    change (all.findSome? (bindingRight (hasLeaf all "move"))).toList = _
    generalize hasLeaf all "move" = flag
    unfold all
    rw [skip clean]
    cases flag <;> rfl
  split at rows
  · have enough := h.enough
    have bound : 2 * (Tree.node "atom" [wordLeaf "move", .node "place" ks]).tokens.length + 4 ≤ pi.fuel / 2 := by
      simp only [wordLeaf, Tree.tokens, Tree.tokensList_append, Tree.tokensList, List.length_append,
        List.length_cons, List.length_nil] at enough ⊢
      omega
    have orig : Original pi.fuel e :=
      ⟨.atom ⟨.move _ place.toChecked.place, by omega⟩, .atom ⟨.move _ place.toChecked.place, bound⟩⟩
    refine ⟨by rw [rows]; simpa using orig, ?_⟩
    unfold effective
    cases move : partMove? pi.scope pi.stmt with
    | none => rw [stmt]; exact destruct_ready ok mode plain path
    | some m =>
      obtain ⟨ops, args, len, same⟩ := single_move rows orig move
      change ops.length = 1 at len
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp len
      obtain ⟨ps, changed, valid⟩ := put_path (args a List.mem_cons_self) path
      simp only [Option.map_some, Option.getD_some, same, stmt]
      let es := [Tree.node "expr" [a]]
      change BindingReady pi.fuel (.node "let_stmt" (all.map (put es)))
      unfold all
      rw [List.map_append, keep clean, List.map_cons, changed]
      exact destruct_ready (semi := semi) ok mode plain valid
  · have none : partMove? pi.scope pi.stmt = none := by simp [partMove?, endedOwners, rows]
    refine ⟨by simp [rows], ?_⟩
    unfold effective
    rw [none, stmt]
    exact destruct_ready ok mode plain path

theorem binding_after (h : Within (pi.fuel / 2) pi.stmt) (b : Binding pi.stmt) :
    (∀ e ∈ rowExprs pi.stmt, Original pi.fuel e) ∧ BindingReady pi.fuel (effective pi) := by
  generalize stmt : pi.stmt = s at b
  rw [← stmt]
  cases b with
  | simple _ _ _ _ ne lower kind => exact simple_after stmt h ne lower kind
  | tuple _ _ _ _ _ text plain => exact tuple_after stmt h text plain
  | destruct _ _ _ _ _ ok mode plain => exact destruct_after stmt h ok mode plain

end Kernel.FormedRows
