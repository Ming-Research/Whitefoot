module

public import Whitefoot.DescribeProof.Forms.Binding
public import Whitefoot.DescribeProof.Forms.Edges

/-!
# The forms of a statement that evaluate at most one expression (part L8, #2000)

Each form's row is taken by an edge of its point (`Takes`): a row that only
goes on, an expression evaluated for its effects, and a binding of an
expression's value.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof.Formed

/-- What a statement takes its value through is the slot of its result. -/
theorem taken_slot {prm : RowParams} {source : Source} {caller : String} {stmt : Tree} {pos : SPos} {x : String}
    (mem : x ∈ takenNames prm source caller stmt pos) : x = hiddenName "result" pos := by
  unfold takenNames at mem
  split at mem
  · split at mem
    · exact List.mem_singleton.1 mem
    · cases mem
  · cases mem

section Simple

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
  {name : String} {pos : SPos} {phase : Nat} {caller : Option SiteCaller}
  {acc : List RowEvent}

/-! ## Rows that only go on -/

theorem loop_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "loop_stmt")
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  refine jump_takes row.toAtPoint (hidden := []) (target := enterWith fn.body pos 0) (fun _ h => by cases h) ?_ ?_ begun
  · simp only [stmtEdges, early0, test, kind, Option.getD_none, ↓reduceIte]
  · simp only [stmtRow, early0, kind, ↓reduceIte]

theorem loop_empty_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 1, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "loop_stmt")
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  refine jump_takes row.toAtPoint (hidden := []) (target := enterWith fn.body pos 0) (fun _ h => by cases h) ?_ ?_ begun
  · simp only [stmtEdges, early1, test, kind, Option.getD_none, ↓reduceIte]
  · simp only [stmtRow, early1, kind, ↓reduceIte]

theorem invariant_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "invariant_stmt")
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  refine jump_takes row.toAtPoint (hidden := []) (target := followingWith fn.body pos) (fun _ h => by cases h) ?_ ?_ begun
  · simp only [stmtEdges, early0, test, kind, Option.getD_none, ↓reduceIte]
  · simp only [stmtRow, early0, kind, next, ↓reduceIte]

theorem expr_after_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 1, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "expr_stmt")
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  refine jump_takes row.toAtPoint (hidden := []) (target := followingWith fn.body pos) (fun _ h => by cases h) ?_ ?_ begun
  · simp only [stmtEdges, early1, test, kind, Option.getD_none, ↓reduceIte]
  · simp only [stmtRow, early1, kind, next, ↓reduceIte]

theorem atomic_after_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 8, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "atomic_stmt")
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 8, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 8, caller⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  refine jump_takes row.toAtPoint (hidden := []) (target := followingWith fn.body pos) (fun _ h => by cases h) ?_ ?_ begun
  · simp only [stmtEdges, early8, test, kind, Option.getD_none, ↓reduceIte]
  · simp only [stmtRow, early8, kind, next, ↓reduceIte]

/-- The edge of a test that leaves a scope, taken by a row of its own. The row
also ends the binding a returned value came through, `own` saying that no root
of the state is that binding. -/
theorem leaving_takes {phase : Nat}
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, phase, caller⟩ pi rd fuel written)
    (late : leavePhase 0 ≤ phase)
    (own : ∀ x ∈ takenNames (R.params src) (R.source src) name pi.stmt pos,
      ¬ OpenName x ∧ ∀ y ∈ st0.roots, y.1 ≠ x)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, phase, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, phase, caller⟩ pi rd fuel a.store acc := by
  have late := eq_true late
  have next : pi.next = followingWith fn.body pos := row.next
  refine jump_takes row.toAtPoint
    (target := testEdge fn.body pos pi.stmt (followingWith fn.body pos) (phase - leavePhase 0)) own ?_ ?_ begun
  · simp only [stmtEdges, late, ↓reduceIte]
  · simp only [stmtRow, late, next, ↓reduceIte]

theorem break_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, phase, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "break_stmt") (at_ : phase = 0 ∨ phase = 13)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, phase, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, phase, caller⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  cases loop : enclosingLoop fn.body pos (labelOf pi.stmt.kids) with
  | none =>
    refine absurd ?_ row.some_
    rcases at_ with rfl | rfl <;>
      simp only [stmtEdges, early0, early13, test, kind, loop, Option.getD_none, ↓reduceIte]
  | some q =>
    refine jump_takes row.toAtPoint (hidden := []) (target := followingWith fn.body q) (fun _ h => by cases h) ?_ ?_ begun
    · rcases at_ with rfl | rfl <;>
      simp only [stmtEdges, early0, early13, test, kind, loop, Option.getD_none, ↓reduceIte]
    · rcases at_ with rfl | rfl <;>
      simp only [stmtRow, early0, early13, kind, loop, ↓reduceIte]

theorem continue_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, phase, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "continue_stmt") (at_ : phase = 0 ∨ phase = 13)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, phase, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, phase, caller⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  cases loop : enclosingLoop fn.body pos (labelOf pi.stmt.kids) with
  | none =>
    refine absurd ?_ row.some_
    rcases at_ with rfl | rfl <;>
      simp only [stmtEdges, early0, early13, test, kind, loop, Option.getD_none, ↓reduceIte]
  | some q =>
    refine jump_takes row.toAtPoint (hidden := [])
      (target := if (stmtAt fn.body q).map (·.stmt.prod) == some "for_stmt" then some ((q, 3), [])
        else enterWith fn.body q 0) (fun _ h => by cases h) ?_ ?_ begun
    · rcases at_ with rfl | rfl <;>
      simp only [stmtEdges, early0, early13, test, kind, loop, Option.getD_none, ↓reduceIte] <;> split <;> rfl
    · rcases at_ with rfl | rfl <;>
      simp only [stmtRow, early0, early13, kind, loop, ↓reduceIte] <;> split <;> rfl

/-! ## An expression evaluated for its effects -/

/-- An expression with acts of its own calls no function without a source
body. -/
theorem no_instance {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}
    {truth : σ.Ty} {fuel : Nat} {tag : String} {e : Tree} {r : List (Act σ) × String}
    (gives : exprActs prm sp src rd truth fuel tag e = some r) (caller : String) (marked : Option String) :
    instanceOf? prm src caller marked e = none := by
  unfold instanceOf?
  split
  · rename_i ck kids
    split
    · rfl
    · split
      · rename_i external
        exfalso
        unfold exprActs at gives
        exact absurd gives (by simp [kids, external])
      · rfl
  · rfl

theorem expr_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "expr_stmt") {c : Tree} {rest : List Tree} (kids : pi.stmt.kids = c :: rest)
    (isCall : c.prod = "call") (inside : (f.point.pos, written (.node "expr" [c])) ∈ typedExprs fn)
    (call : callOf (R.params src) (R.source src) (.node "expr" [c]) = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) name (.node "expr" [c]) = none)
    (spawn : spawnOf (R.params src) (R.source src) (.node "expr" [c]) = none)
    (object : objectOf (R.params src) (R.source src) (.node "expr" [c]) = none)
    (noStart : instanceOf? (R.params src) (R.source src) name (some "spawn") (.node "expr" [c]) = none)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store acc := by
  have here : fn.name = name := row.named.symm
  have started : startedCall? (R.params src) (R.source src) name (.node "expr" [c]) = none := by
    unfold startedCall?
    rw [spawn, noStart] <;> rfl
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      s!"{pos}.{0} {"value"}" (.node "expr" [c]) with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, early0, test, kind, kids, here, declared, started, object, gives, Option.getD_none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
  | some found =>
    obtain ⟨acts, x⟩ := found
    have library := no_instance gives name
    have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, caller⟩ pi.stmt rd
        fuel = mkEdge fn ⟨name, pos, 0, caller⟩ [] 0 (followingWith fn.body pos) acts none [] := by
      simp only [stmtEdges, early0, test, kind, kids, here, declared, started, object, gives, Option.getD_none, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte]
    have edge_ : OnEdge R src f st0 acts :=
      onEdge_of_made (fun e mem => row.listed e (by rw [edges]; exact mem)) (by rw [← edges]; exact row.some_)
        (expr_rootless gives).plain
    unfold Takes
    have stood := begun.stood
    revert stood
    rw [edges]
    simp only [stmtRow, early0, kind, kids, call, spawn, object, library, next, row.scope, row.fuels, ↓reduceIte]
    intro stood
    have present : RowBorrowPresent R src strand f rd fuel (.node "expr" [c]) a.store := by
      intro borrow
      cases c with
      | leaf => exact absurd rfl borrow
      | node prod ks =>
        have eq : prod = "call" := isCall
        subst prod
        exact absurd rfl borrow
    refine does_expr row.expressions row.ready row.at_ row.fn_ row.reads inside ((row.childOrigin rfl (by rw [kind]; decide) (e := c)
      (by rw [kids]; exact List.mem_cons_self) (.inr (.inl isCall))).wrap (by decide)) gives begun.along edge_ stood present ?_
    intro h b out acc along _ stood _
    exact row.goes (expr_rootless gives).within (row.places along edge_ (expr_rootless gives)) along stood.valid

/-! ## A binding of an expression's value -/

/-- A root that stands for no referent is the activation's binding of its
name. -/
theorem reading_place {root : String} (own : referentBinding root = none) :
    (R.reading src m prior s f).place root = some (Place.binding f.readAct root) := by
  show placesAt _ _ _ _ root = _
  unfold placesAt
  rw [own]

/-- An ordinary binding retains its frame placement, even when the
walk starts at a call continuation. Only referents can be redirected. -/
theorem declares {done : List (Act (R.setting src))} {origin : Option (ArrivalAt (R.setting src))}
    (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    {x root v ver : String} (own : referentBinding root = none) {h : Held}
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) = some h ∧
        ValueTyped (st0.applyAll done) w v) :
    ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      WrittenAt (st0.applyAll done) w a (Place.binding f.readAct root) (some h) (.declare x root v ver) ∧
        WriteStands (st0.applyAll done) w a (.declare x root v ver) := by
  intro w holds covers
  have place := (along.placed w holds covers root).resolve_right (fun redirected => redirected.1 own)
  exact ⟨⟨own, place.trans (reading_place own), (value w holds covers).1.symm, rfl⟩,
    (value w holds covers).2⟩

theorem let_takes (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "let_stmt") (form : formOf pi.stmt = none) (noValue : valueForm? pi.stmt = none)
    (noOutcome : propagated? pi.stmt = none) {k : Tree} {x : Tok} {rest : List Tree}
    (kids : pi.stmt.kids = k :: .leaf x :: rest) {rhs e : Tree}
    (right : (k :: .leaf x :: rest).find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) (inside : (f.point.pos, written e) ∈ typedExprs fn)
    (given : (rd.exprTy e).isSome = true) (call : callOf (R.params src) (R.source src) e = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) name e = none)
    (spawn : spawnOf (R.params src) (R.source src) e = none)
    (object : objectOf (R.params src) (R.source src) e = none)
    (noStart : instanceOf? (R.params src) (R.source src) name (some "spawn") e = none)
    (bindings : BindingRows R src m f strand)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store acc := by
  have here : fn.name = name := row.named.symm
  have started : startedCall? (R.params src) (R.source src) name e = none := by
    unfold startedCall?
    rw [spawn, noStart] <;> rfl
  have test : testKind? pi.stmt = none := by simp [testKind?, noValue, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      s!"{pos}.{0} {"value"}" e with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, early0, test, kind, form, noOutcome, kids, right, expr, here, declared, started, object, gives,
      Option.getD_none, Option.any_none, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
  | some found =>
    obtain ⟨acts, v⟩ := found
    have library := no_instance gives name
    have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, caller⟩ pi.stmt rd
        fuel = mkEdge fn ⟨name, pos, 0, caller⟩ [] 0 (followingWith fn.body pos)
          (acts ++ [.declare x.text (binderName x.text pos) v s!"{pos}.{0} {"version"}"]) none [] := by
      simp only [stmtEdges, early0, test, kind, form, noOutcome, kids, right, expr, here, declared, started, object, gives,
        Option.getD_none, Option.any_none, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
    have edge_ : OnEdge R src f st0
        (acts ++ [.declare x.text (binderName x.text pos) v s!"{pos}.{0} {"version"}"]) :=
      onEdge_of_made (fun e mem => row.listed e (by rw [edges]; exact mem)) (by rw [← edges]; exact row.some_)
        (plain_append (expr_rootless gives).plain (plain_cons rfl plain_nil))
    unfold Takes
    have stood := begun.stood
    revert stood
    rw [edges]
    simp only [stmtRow, early0, kind, form, noValue, kids, right, expr, call, spawn, object, library, next, row.scope,
      row.fuels, Nat.zero_ne_one, beq_iff_eq, ↓reduceIte]
    intro stood
    refine does_binding (rd := rd) bindings binding_edge stood.path fun present => ?_
    refine does_expr row.expressions row.ready row.at_ row.fn_ row.reads inside (row.sideOrigin rfl kind (rhs := rhs)
      (by rw [kids]; exact List.mem_of_find?_eq_some right) (.inl (DescribeProof.RootTypes.found_prod right)) expr) gives begun.along
      edge_.before stood present ?_
    intro h b out acc along _ stood value
    refine does_write row.writes row.ready row.at_ row.plain along edge_ trivial
      (fun _ => declares along (binder_own _ _) fun v holds covers =>
        ⟨(value v holds covers).1, (value v holds covers).2 given⟩) stood fun c last acc along' stood _ kept => ?_
    exact row.goes (within_append (expr_rootless gives).within (within_one rfl))
      (fun r => (congrFun kept r).trans (row.places along edge_.before (expr_rootless gives) r)) along' stood.valid

end Simple

end FormsProof

end Kernel
