import Whitefoot.FormedRows.Bindings

/-! # The call of a tuple binding and the place of a destructuring -/

namespace Kernel.FormedRows

private def right (move : Bool) (k : Tree) : Option Tree :=
  if k.prod == "call" then some (.node "expr" [k])
  else if letRights.contains k.prod then k.kids.find? (·.prod == "expr")
  else if k.prod == "place" && move then some (.node "expr" [.node "atom" [wordLeaf "move", k]])
  else none

private def put (es : List Tree) (k : Tree) : Tree :=
  if k.prod == "call" then ((es.flatMap Tree.kids).find? (·.prod == "call")).getD k
  else if letRights.contains k.prod then .node k.prod (refill (·.prod == "expr") k.kids es)
  else if k.prod == "place" then (((es.flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place")).getD k
  else k

variable {pre : List Tree} {pi : PosInfo} {l x semi : Tok} {ks : List Tree}

private theorem skip (plain : ∀ k ∈ pre, PlainBinder k) (move : Bool) (rest : List Tree) :
    (pre ++ rest).findSome? (right move) = rest.findSome? (right move) := by
  induction pre with
  | nil => rfl
  | cons a xs ih =>
    have no := plain _ List.mem_cons_self
    simp only [PlainBinder, List.mem_cons, not_or] at no
    have miss : right move a = none := by simp [right, no.1, no.2.1, no.2.2]
    rw [List.cons_append, List.findSome?_cons, miss]
    exact ih (fun k m => plain k (List.mem_cons_of_mem _ m))

private theorem keep (plain : ∀ k ∈ pre, PlainBinder k) (es : List Tree) :
    pre.map (put es) = pre := by
  apply List.map_eq_self.mpr
  intro k mem
  have no := plain k mem
  simp only [PlainBinder, List.mem_cons, not_or] at no
  simp [put, no.1, no.2.1, no.2.2]

private theorem find_last {p : String} (plain : ∀ k ∈ pre, PlainBinder k)
    (name : p = "call" ∨ p = "place") :
    (pre ++ [.node p ks, .leaf semi]).find? (·.prod == p) = some (.node p ks) := by
  induction pre with
  | nil => simp [Tree.prod]
  | cons a xs ih =>
    have no := plain a List.mem_cons_self
    have miss : (a.prod == p) = false := by
      simp only [PlainBinder, List.mem_cons, not_or] at no
      rcases name with rfl | rfl <;> simp [no.1, no.2.1]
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
    BindingReady fuel (.node "let_stmt" (.leaf l :: .leaf x :: (pre ++ [.node "call" ks, .leaf semi]))) := by
  refine .tuple (ck := ks) (by simp [formOf, text]) ?_ call
  exact find_last (pre := .leaf l :: .leaf x :: pre) (semi := semi)
    (front (by change "" ∉ "place" :: "call" :: letRights; decide) plain) (.inl rfl)

theorem tuple_after (stmt : pi.stmt = .node "let_stmt"
    (.leaf l :: .leaf x :: (pre ++ [.node "call" ks, .leaf semi])))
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
    let all := head ++ [.node "call" ks, .leaf semi]
    change (all.findSome? (right (hasLeaf all "move"))).toList = _
    rw [show all = head ++ [.node "call" ks, .leaf semi] from rfl, skip clean]
    rfl
  refine ⟨by rw [one]; simpa using orig, ?_⟩
  unfold effective
  cases move : partMove? pi.scope pi.stmt with
  | none => rw [stmt]; exact tuple_ready text plain call.full.call
  | some m =>
    obtain ⟨ops, args, _, same⟩ := single_move one orig move
    simp only [Option.map_some, Option.getD_some, same, stmt]
    let es := [withOperands (.node "expr" [.node "call" ks]) ops]
    change BindingReady pi.fuel (.node "let_stmt" ((head ++ [.node "call" ks, .leaf semi]).map (put es)))
    rw [List.map_append, keep clean]
    exact tuple_ready (l := l) (semi := semi) text plain (call.full.call.replace args)

end Kernel.FormedRows
