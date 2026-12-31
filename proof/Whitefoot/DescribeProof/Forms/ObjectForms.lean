module

public import Whitefoot.DescribeProof.Forms.Coded

/-!
# The statements that make an object (part L8, #2123)

A call that makes an object or a further handle is no other call
(`object_alone`). Where a binding, a delivery, an assignment, an expression
statement or a return has one, its row evaluates the one argument and ends with the
object's event, and its edges are those of the argument's value (`Makes`): the
handle goes to the binding, or to the statement's hidden slot.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {e : Tree} {op : ObjectOp}
  {as : List Tree}

/-- A call that makes an object calls no function, starts none and transfers to
none. -/
theorem object_alone (caller : String) (object : objectOf prm src e = some (op, as)) :
    callOf prm src e = none ∧ declaredCall? prm sp src caller e = none ∧ spawnOf prm src e = none ∧
      (∀ caller marked, instanceOf? prm src caller marked e = none) ∧ ∀ f, tailArgs prm src f e = none := by
  obtain ⟨ck, kids, marks, resolved⟩ : ∃ ck, e.kids = [.node "call" ck] ∧
      (hasLeaf ck "musttail" || hasLeaf ck "spawn") = false ∧
      resolveCall prm src (.node "call" ck) = .object op := by
    unfold objectOf at object
    split at object
    · next ck kids =>
      split at object
      · cases object
      · next marks =>
        split at object
        · next resolved =>
          cases object
          exact ⟨ck, kids, by simpa using marks, resolved⟩
        · cases object
    · cases object
  obtain ⟨tail, spawn⟩ := Bool.or_eq_false_iff.1 marks
  have call : callOf prm src e = none := by
    unfold callOf
    simp only [kids, marks, resolved, Bool.false_eq_true, ↓reduceIte]
  have started : spawnCall? e = none := by
    unfold spawnCall?
    simp [kids, spawn]
  have external : ∀ caller marked, instanceOf? prm src caller marked e = none := by
    intro name marked
    unfold instanceOf?
    simp only [kids, resolved]
    split <;> rfl
  refine ⟨call, ?_, ?_, external, fun f => ?_⟩
  · unfold declaredCall?
    simp only [call, external, kids, marks, resolved, Bool.false_eq_true, ↓reduceIte]
  · unfold spawnOf
    rw [started]
  · unfold tailArgs
    simp only [kids, tail, Bool.false_eq_true, ↓reduceIte]

/-- The edges of a statement for the object its expression `e` makes, which go to
`target` and give the root `holder` the handle, named `name`. -/
def objectEdges (prm : RowParams) (src : Source) (fn : SourceFn) (pt : SourcePt) (rd : ActReads σ) (fuel : Nat)
    (target : Option Arrival) (e : Tree) (name holder : String) (after : List (Act σ)) : List (SymEdge σ) :=
  match objectOf prm src e with
  | some (_, [a]) =>
    match atomActs rd s!"{pt.pos}.{pt.phase} {"argument"}" fuel a, rd.exprTy e with
    | some (acts, v), some ty =>
      (mkEdge fn pt [] 0 target (acts ++ [.own name ty] ++ after) none [(name, holder)]).map
        ({ · with object := some (acts, v) })
    | _, _ => []
  | _ => []

/-- There are some only where the call has one argument, whose value the acts
give, a type, and a point the edge goes to. -/
theorem objectEdges_some {fn : SourceFn} {pt : SourcePt} {rd : ActReads σ} {fuel : Nat} {target : Option Arrival}
    {name holder : String} {after : List (Act σ)} (object : objectOf prm src e = some (op, as))
    (some_ : objectEdges prm src fn pt rd fuel target e name holder after ≠ []) :
    ∃ a acts v ty q, as = [a] ∧ atomActs rd s!"{pt.pos}.{pt.phase} {"argument"}" fuel a = some (acts, v) ∧
      rd.exprTy e = some ty ∧ target = some q ∧
      objectEdges prm src fn pt rd fuel target e name holder after =
        (mkEdge fn pt [] 0 (some q) (acts ++ [.own name ty] ++ after) none [(name, holder)]).map
          ({ · with object := some (acts, v) }) := by
  unfold objectEdges at some_ ⊢
  rw [object] at some_ ⊢
  match as with
  | [] => exact absurd rfl some_
  | _ :: _ :: _ => exact absurd rfl some_
  | [a] =>
    dsimp only at some_ ⊢
    cases gives : atomActs rd s!"{pt.pos}.{pt.phase} {"argument"}" fuel a with
    | none =>
      rw [gives] at some_
      exact absurd rfl some_
    | some made =>
      obtain ⟨acts, v⟩ := made
      cases typed : rd.exprTy e with
      | none =>
        rw [gives, typed] at some_
        exact absurd rfl some_
      | some ty =>
        cases target with
        | none =>
          rw [gives, typed] at some_
          exact absurd rfl some_
        | some q => exact ⟨a, acts, v, ty, q, rfl, gives, rfl, rfl, rfl⟩

variable (prm sp src) in
/-- The statement `s` of the point `pt` makes the object of its expression `e`, puts
the handle at the root `root` and goes on at `target`. -/
structure Makes (fn : SourceFn) (pt : SourcePt) (pi : PosInfo) (rd : ActReads σ) (fuel : Nat) (e : Tree) (op : ObjectOp)
    (target : Option Arrival) (name root : String) (after : List (Act σ)) : Prop where
  edges : stmtEdges prm sp src fn pt pi.stmt rd fuel = objectEdges prm src fn pt rd fuel target e name root after
  row : ∀ act a q, objectOf prm src e = some (op, [a]) → target = some q →
    stmtRow (fun q _ => q) prm src posInfo pt act fn pi =
      withAtom prm src act pi.scope pi.fuel a fun h =>
        op.apply h (Place.binding act root) { fn := pt.fn, pos := q.1.1, phase := q.1.2 }

variable {fn : SourceFn} {name : String} {pos : SPos} {pi : PosInfo} {rd : ActReads σ} {fuel : Nat}

/-- An expression statement keeps the handle for its release. -/
theorem expr_makes (kind : pi.stmt.prod = "expr_stmt") {c : Tree} {rest : List Tree} (kids : pi.stmt.kids = c :: rest)
    (object : objectOf prm src (.node "expr" [c]) = some (op, as)) :
    Makes prm sp src fn { fn := name, pos, phase := 0 } pi rd fuel (.node "expr" [c]) op (some ((pos, 15), []))
      s!"{pos}.0 {"result"}" (hiddenName "result" pos) [] := by
  obtain ⟨call, declared, spawn, external, _⟩ := object_alone (sp := sp) fn.name object
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  refine ⟨?_, fun act a q object goes => ?_⟩
  · simp only [stmtEdges, objectEdges, early0, test, kind, kids, declared, startedCall?, spawn, external, Option.map_none, object, Option.getD_none,
      Option.isSome_some, ↓reduceIte] <;> rfl
  · obtain rfl := Option.some.inj goes
    simp only [stmtRow, early0, kind, kids, call, spawn, object, ↓reduceIte] <;> rfl

/-- A binding takes the handle. -/
theorem let_makes (kind : pi.stmt.prod = "let_stmt") (form : formOf pi.stmt = none)
    (noValue : valueForm? pi.stmt = none) (noOutcome : propagated? pi.stmt = none)
    (next : pi.next = followingWith fn.body pos) {k : Tree} {x : Tok} {rest : List Tree}
    (kids : pi.stmt.kids = k :: .leaf x :: rest) {rhs e : Tree}
    (right : (k :: .leaf x :: rest).find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) (object : objectOf prm src e = some (op, as)) :
    Makes prm sp src fn { fn := name, pos, phase := 0 } pi rd fuel e op
      ((followingWith fn.body pos).map (stmtContinuation posInfo fn pos)) s!"{pos}.{0} {"object"}"
      (binderName x.text pos)
      [.declare x.text (binderName x.text pos) s!"{pos}.{0} {"object"}" s!"{pos}.{0} {"version"}"] := by
  obtain ⟨call, declared, spawn, external, _⟩ := object_alone (sp := sp) fn.name object
  have test : testKind? pi.stmt = none := by simp [testKind?, noValue, kind]
  refine ⟨?_, fun act a q object goes => ?_⟩
  · simp only [stmtEdges, objectEdges, early0, test, kind, form, noOutcome, kids, right, expr, declared, startedCall?, spawn, external, Option.map_none, object,
      Option.getD_none, Option.any_none, Option.bind_some, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · obtain ⟨t, on, rfl⟩ := Option.map_eq_some_iff.1 goes
    simp only [stmtRow, early0, kind, form, noValue, kids, right, expr, call, spawn, object, next, on, Option.map_some,
      Nat.zero_ne_one, beq_iff_eq, ↓reduceIte] <;> rfl

/-- A delivery gives it to the binding of its value initializer. -/
theorem give_makes (kind : pi.stmt.prod = "give_stmt") {at_ : SPos} {x : String}
    (init : enclosingInit fn.body pos = some (at_, x)) {e : Tree}
    (expr : pi.stmt.kids.find? (·.prod == "expr") = some e) (object : objectOf prm src e = some (op, as)) :
    Makes prm sp src fn { fn := name, pos, phase := 0 } pi rd fuel e op
      ((followingWith fn.body at_).map (stmtContinuation posInfo fn pos)) s!"{pos}.{0} {"object"}" (binderName x at_)
      [.declare x (binderName x at_) s!"{pos}.{0} {"object"}" s!"{pos}.{0} {"version"}"] := by
  obtain ⟨call, declared, _, _, _⟩ := object_alone (sp := sp) fn.name object
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  refine ⟨?_, fun act a q object goes => ?_⟩
  · simp only [stmtEdges, objectEdges, early0, test, kind, init, expr, declared, object, Option.getD_none,
      ↓reduceIte] <;> rfl
  · obtain ⟨t, on, rfl⟩ := Option.map_eq_some_iff.1 goes
    simp only [stmtRow, early0, kind, init, expr, call, object, on, Option.map_some, Nat.reduceBEq, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- An assignment keeps it for phase 1. -/
theorem set_makes (kind : pi.stmt.prod = "set_stmt") {p e : Tree}
    (target : pi.stmt.kids.find? (·.prod == "place") = some p)
    (expr : pi.stmt.kids.find? (·.prod == "expr") = some e) (object : objectOf prm src e = some (op, as)) :
    Makes prm sp src fn { fn := name, pos, phase := 0 } pi rd fuel e op (some ((pos, 1), []))
      s!"{pos}.0 {"result"}" (hiddenName "result" pos) [] := by
  obtain ⟨call, declared, _, library, _⟩ := object_alone (sp := sp) fn.name object
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have update : updateOf prm src pi.stmt = none := by simp only [updateOf, expr, Option.bind_some, call]
  have updated : targetUpdateOf? prm src name pi.stmt = none := by
    simp only [targetUpdateOf?, expr, Option.bind_some, library]
  refine ⟨?_, fun act a q object goes => ?_⟩
  · simp only [stmtEdges, objectEdges, early0, test, kind, target, expr, declared, object, Option.getD_none,
      Option.isSome_some, ↓reduceIte] <;> rfl
  · obtain rfl := Option.some.inj goes
    simp only [stmtRow, early0, kind, expr, update, updated, call, object, BEq.rfl, ↓reduceIte] <;> rfl

/-- So does a return. -/
theorem return_makes (kind : pi.stmt.prod = "return_stmt") {e : Tree}
    (expr : pi.stmt.kids.filter (·.prod == "expr") = [e]) (object : objectOf prm src e = some (op, as)) :
    Makes prm sp src fn { fn := name, pos, phase := 0 } pi rd fuel e op (some ((pos, 1), []))
      s!"{pos}.0 {"result"}" (hiddenName "result" pos) [] := by
  obtain ⟨call, declared, _, _, tail⟩ := object_alone (sp := sp) fn.name object
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have transfer : declaredTail? prm sp src fn e = none := by simp only [declaredTail?, tail, Option.bind_none]
  refine ⟨?_, fun act a q object goes => ?_⟩
  · simp only [stmtEdges, objectEdges, early0, test, kind, expr, transfer, declared, object, Option.getD_none,
      ↓reduceIte] <;> rfl
  · obtain rfl := Option.some.inj goes
    simp only [stmtRow, early0, kind, expr, call, tail, object, BEq.rfl, Bool.true_or, ↓reduceIte] <;> rfl

end FormsProof

end Kernel
