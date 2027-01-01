module

public import Whitefoot.DescribeProof.Forms.MatchRows
public import Whitefoot.DescribeProof.Forms.ResultMatched
public import Whitefoot.DescribeProof.Forms.ResumedRows

/-!
# A match resumed on its scrutinee (part L8, #2122)

A match whose scrutinee a call gives is at its phase 1 once the call has
returned. A part move replaces an operand of the call and leaves the arms as the
source writes them (`row_arms`), so what the reading says of the source's arms
holds of the row's. The result has the type of the source's scrutinee
(`Here.scrutinee_returned`), and the row goes on by the edge of the arm it
enters (`Here.resumed_match`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes

/-! ## The arms of the row's statement -/

section Trees

private theorem refill_arms : ∀ ks ns : List Tree, (∀ e ∈ ns, e.prod = "expr") →
    (refill (·.prod == "expr") ks ns).filter (·.prod == "arm") = ks.filter (·.prod == "arm")
  | [], _, _ => by simp only [refill]
  | _ :: _, [], _ => by simp only [refill]
  | k :: ks, n :: ns, h => by
    rw [refill]
    split
    · next hk =>
      have one : (k.prod == "arm") = false := by
        rw [eq_of_beq hk]
        decide
      have two : (n.prod == "arm") = false := by
        rw [h n List.mem_cons_self]
        decide
      simp only [List.filter_cons, one, two, Bool.false_eq_true, ↓reduceIte]
      exact refill_arms ks ns fun e he => h e (List.mem_cons_of_mem _ he)
    · simp only [List.filter_cons, refill_arms ks (n :: ns) h]

/-- A binding's other expressions leave its value form where it is, with the
arms it has. -/
private theorem let_arms {s : Tree} {es : List Tree} (is : s.prod = "let_stmt") (exprs : ∀ e ∈ es, e.prod = "expr")
    {v : Tree}
    (form : valueForm? (.node "let_stmt" (withRowExprs s es).kids) = some v) :
    ∃ v0, valueForm? s = some v0 ∧ v.kids.filter (·.prod == "arm") = v0.kids.filter (·.prod == "arm") := by
  obtain ⟨g, kids, same, inner⟩ : ∃ g : Tree → Tree, (withRowExprs s es).kids = s.kids.map g ∧
      (∀ k, (g k).prod = k.prod) ∧
      ∀ k, k.prod = "value_if" ∨ k.prod = "value_match" →
        (g k).kids.filter (·.prod == "arm") = k.kids.filter (·.prod == "arm") := by
    refine ⟨fun k =>
      if k.prod == "call" then ((es.flatMap Tree.kids).find? (·.prod == "call")).getD k
      else if letRights.contains k.prod then .node k.prod (refill (·.prod == "expr") k.kids es)
      else if k.prod == "place" then (((es.flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place")).getD k
      else k, ?_, fun k => ?_, fun k kind => ?_⟩
    · unfold withRowExprs
      rw [is] <;> rfl
    · dsimp only
      split
      · next call =>
        cases found : (es.flatMap Tree.kids).find? (·.prod == "call") with
        | none => rfl
        | some c => exact (found_prod found).trans (eq_of_beq call).symm
      · split
        · rfl
        · split
          · next place =>
            cases found : ((es.flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place") with
            | none => rfl
            | some c => exact (found_prod found).trans (eq_of_beq place).symm
          · rfl
    · dsimp only
      have call : (k.prod == "call") = false := by rcases kind with e | e <;> rw [e] <;> decide
      have right : letRights.contains k.prod = true := by rcases kind with e | e <;> rw [e] <;> decide
      rw [call, right, ite_eq_right Bool.false_ne_true, ite_eq_left (rfl : true = true)]
      exact refill_arms k.kids es exprs
  have form : (s.kids.map g).find? (fun k => k.prod == "value_if" || k.prod == "value_match") = some v := by
    rw [← kids]
    exact form
  have through : ((fun k : Tree => k.prod == "value_if" || k.prod == "value_match") ∘ g) =
      fun k => k.prod == "value_if" || k.prod == "value_match" := by
    funext k
    simp only [Function.comp_apply, same]
  rw [List.find?_map, through] at form
  obtain ⟨v0, found, rfl⟩ := Option.map_eq_some_iff.1 form
  have kind := List.find?_some found
  refine ⟨v0, ?_, inner v0 (by simpa using kind)⟩
  unfold valueForm?
  rw [ite_eq_left (by rw [is]; rfl)]
  exact found

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {fn : SourceFn} {pos : SPos} {s0 : Tree}

/-- A match with other operands has the arms the source writes. -/
theorem row_arms (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) (stands : stmtAt fn.body pos = some s0)
    (test : testKind? (RootTypes.rowStmt fn pos s0) = some "match_stmt") :
    armsOf (RootTypes.rowStmt fn pos s0) = armsOf s0.stmt := by
  have derived := stmt_derived reads hf stands
  have bare := stmt_bare_at reads hf stands
  cases move : partMove? (scopeAt fn pos) s0.stmt with
  | none => rw [rowStmt_none move]
  | some pm =>
    rw [rowStmt_some move] at test ⊢
    obtain ⟨_, es, stmt, _, exprs⟩ := partMove_restored move fun _ he => row_written (root_of derived) he
    have prod := Formed.partMove_prod move
    unfold armsOf
    rw [stmt_same bare, stmt_same (s := pm.stmt) (by rw [prod]; exact bare)]
    dsimp only
    by_cases is : s0.stmt.prod = "let_stmt"
    · obtain ⟨v, form, _, _⟩ := value_part (prod.trans is) (by rw [test]; rfl)
      have formed := form
      rw [stmt, is] at formed
      obtain ⟨v0, form0, same⟩ := let_arms is exprs formed
      rw [form, form0]
      exact same
    · have one : valueForm? s0.stmt = none := by simp [valueForm?, is]
      have two : valueForm? pm.stmt = none := by simp [valueForm?, prod, is]
      rw [one, two, Option.getD_none, Option.getD_none, stmt]
      have kids : (withRowExprs s0.stmt es).kids = refill (·.prod == "expr") s0.stmt.kids es := by
        have kind := RootTypes.matched_kind (s := pm.stmt) (by rw [test]; rfl)
        unfold matched at kind
        rw [two, Option.getD_none, prod] at kind
        unfold withRowExprs
        rcases kind with kind | kind
        · rw [kind] <;> rfl
        · rw [kind] <;> rfl
      change (withRowExprs s0.stmt es).kids.filter (·.prod == "arm") = _
      rw [kids]
      exact refill_arms _ _ exprs

/-- A match the grammar derives has an arm. -/
private theorem matched_arms (grown : Grown s0.stmt)
    (kind : (matched s0.stmt).prod = "match_stmt" ∨ (matched s0.stmt).prod = "value_match") : armsOf s0 ≠ [] := by
  have inner : Grown (matched s0.stmt) := by
    unfold matched
    cases form : valueForm? s0.stmt with
    | none => exact grown
    | some v => exact grown.value form
  suffices some_ : ∃ a, a ∈ (matched s0.stmt).kids.filter (·.prod == "arm") by
    obtain ⟨a, mem⟩ := some_
    exact List.ne_nil_of_mem (show a ∈ armsOf s0 from mem)
  rcases kind with kind | kind
  · obtain ⟨ks, eq⟩ := node_of kind (by decide)
    obtain ⟨cs, mem⟩ := matched_arm (.inl rfl) (inner _ _ eq)
    exact ⟨.node "arm" cs, List.mem_filter.2 ⟨by rw [eq]; exact mem, by simp [Tree.prod]⟩⟩
  · obtain ⟨ks, eq⟩ := node_of kind (by decide)
    obtain ⟨cs, mem⟩ := matched_arm (.inr rfl) (inner _ _ eq)
    exact ⟨.node "arm" cs, List.mem_filter.2 ⟨by rw [eq]; exact mem, by simp [Tree.prod]⟩⟩

/-- What an arm of a match binds. -/
theorem arm_binds {s : Tree} (self : s.stmt = s) (loops : s.prod ≠ "for_stmt") (holds : s.prod ≠ "atomic_stmt") (k : Nat) :
    bindsIn s k = ((armsOf s)[k]?.map fun a => (armBinders a).map (·.2)).getD [] := by
  unfold bindsIn
  rw [self]
  dsimp only
  rw [ite_eq_right fun is => loops (eq_of_beq is), ite_eq_right fun is => holds (eq_of_beq is)]

/-- A declared call supplies the value, never a path through a reference. -/
theorem call_not_through {c : Tree} {dc : DeclaredCall σ} {name : String}
    (called : declaredCall? prm sp src name c = some dc) : scrutineeThrough? c = none := by
  obtain ⟨_, kids, _⟩ := declared_decl called
  unfold scrutineeThrough?
  rw [kids]
  split
  · next e => simp at e
  · next e => simp at e
  · rfl

/-- A call is dispatched on as it stands. -/
theorem call_dispatched {c : Tree} {dc : DeclaredCall σ} {name : String}
    (called : declaredCall? prm sp src name c = some dc) : dispatchedExpr c = c := by
  unfold dispatchedExpr
  rw [call_not_through called]

end Trees

/-! ## The state at phase 1 -/

section Resumed

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- The state has the result, of the type the source's scrutinee has. -/
theorem Here.scrutinee_returned (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) (one : f.point.phase = 1)
    (test : testKind? (RootTypes.rowStmt fn f.point.pos s0) = some "match_stmt") :
    ∃ e ty, ((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr") = some e ∧
      (R.stateParams src).exprTy fn f.point.pos (dispatchedExpr e) = some ty ∧
      valueTy st0 (takenName f.point.pos) = some ty := by
  obtain ⟨_, sig, entry, counts, P, _⟩ := part_placed R src accepts reads laws h.mem
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads h.mem
  have walk := walk_ok (S := stateAt (R.symbolic src) (R.derives src)) (jump := fun _ _ => False) reads laws h.mem
    map entry (entry_formed P entry) counts
  have state := h.state
  rw [SPt.of_plain h.caller] at state
  have at_ := (base_all laws (P.states laws entry) entry walk _ st0 state h.named).1 (.inl Formed.tagClass_empty) st0 state
  have dispatch : (testKind? (RootTypes.rowStmt fn f.point.pos s0)).getD (RootTypes.rowStmt fn f.point.pos s0).prod =
      "match_stmt" := by rw [test]; rfl
  obtain ⟨c, dc, found, called, type⟩ := (at_.res.result one s0 h.stands (.inr dispatch)).scrutinee dispatch
  obtain ⟨pm, back⟩ := tested_back reads h.mem h.stands (by rw [test]; rfl)
  have here := (h.listed accepts reads).2.2
  have root := root_of (stmt_derived reads h.mem h.stands)
  obtain ⟨_, other, node, _, prod, kids, only⟩ := matched_back back root (RootTypes.matched_kind dispatch)
  have expr0 : (matched s0.stmt).kids.find? (·.prod == "expr") = some (pm.written c) := by
    rw [kids, find_back back.atoms, found] <;> rfl
  obtain ⟨own, only⟩ := only _ expr0
  have whole := (dispatched_back back.atoms (found_prod found) (back.plain.imp id fun ⟨e, he, moves⟩ => by
    rw [only e he] at moves
    exact moves)).1
  rw [call_dispatched called] at whole
  have there : (f.point.pos, pm.written c) ∈ typedExprs fn := by
    rw [whole]
    refine Listed.typed_at here h.stands ?_
    rw [Listed.no_guard node (no_when root.derived other)]
    exact RootTypes.dispatched_typed root own (found_prod expr0)
  have typed : ((R.stateParams src).exprTy fn f.point.pos (dispatchedExpr (pm.written c))).isSome = true := by
    refine reads.places.matched fn h.mem (f.point.pos, s0)
      (List.mem_filterMap.2 ⟨f.point.pos, here, by rw [h.stands]; rfl⟩) ?_ _ expr0
    exact matched_arms (grown_at reads h.mem h.stands) (by rw [prod]; exact RootTypes.matched_kind dispatch)
  obtain ⟨ty, typed⟩ := Option.isSome_iff_exists.1 typed
  have row : RowReads (R.params src) (R.stateParams src) (R.source src) fn f.point.pos pm False
      (heldReads pm f.point.pos (scopeReads (R.params src) (R.stateParams src) (R.source src) fn f.point.pos)) :=
    ⟨fun _ => rfl, back.atoms, fun bad => bad.elim⟩
  have result := (evals reads laws h.mem map row there (by rw [whole]; exact typed)).decl called
  exact ⟨pm.written c, ty, expr0, typed, type.trans (congrArg some result)⟩

/-- A match whose scrutinee a call returned goes on by the edge of the arm it
enters. -/
theorem Here.resumed_match (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) (plain : m.Plain)
    (others : OthersKeep R src env m prior)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (source : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (is : pi.stmt = RootTypes.rowStmt fn f.point.pos s0) (one : f.point.phase = 1)
    (row : AtRow R src env entryStart m prior s f st0 strand fn f.point pi rd fuel written)
    (kind : pi.stmt.prod = "match_stmt" ∨ (pi.stmt.prod = "let_stmt" ∧ formOf pi.stmt = none ∧
      ∃ v, valueForm? pi.stmt = some v ∧ v.prod = "value_match")) :
    Takes R src m prior s f st0 inputs strand fn f.point pi rd fuel (R.reading src m prior s f).store [] := by
  have begun := h.begun premises.validity source read
  have actual := source.trans (read.row f.act)
  have testP : testKind? pi.stmt = some "match_stmt" := by
    rcases kind with kind | ⟨kind, _, v, form, prod⟩
    · simp [testKind?, valueForm?, kind]
    · simp [testKind?, form, prod]
  have test := testP
  rw [is] at test
  have loops : pi.stmt.prod ≠ "for_stmt" := by rcases kind with kind | ⟨kind, _⟩ <;> rw [kind] <;> decide
  have holds : pi.stmt.prod ≠ "atomic_stmt" := by rcases kind with kind | ⟨kind, _⟩ <;> rw [kind] <;> decide
  have gives : pi.stmt.prod ≠ "give_stmt" := by rcases kind with kind | ⟨kind, _⟩ <;> rw [kind] <;> decide
  have bare : pi.stmt.prod ≠ "stmt" := by rcases kind with kind | ⟨kind, _⟩ <;> rw [kind] <;> decide
  have prods : pi.stmt.prod = s0.stmt.prod := by rw [is, RootTypes.rowStmt_prod]
  have arms : armsOf pi.stmt = armsOf s0.stmt := by
    rw [is]
    exact row_arms premises.reads h.mem h.stands test
  have self := stmt_same bare
  have self0 := stmt_same (stmt_bare_at premises.reads h.mem h.stands)
  have binds : ∀ k, bindsIn pi.stmt k = bindsIn s0.stmt k := fun k => by
    rw [arm_binds self loops holds, arm_binds self0 (prods ▸ loops) (prods ▸ holds), arms]
  obtain ⟨e, ty, expr, exprTy, type⟩ := h.scrutinee_returned premises.accepts premises.reads premises.laws one test
  have here := (h.listed premises.accepts premises.reads).2.2
  have taking : RootTypes.Taking (RootTypes.rowStmt fn f.point.pos s0) := .inr (by rw [test]; rfl)
  have point := h.point_one one
  have reserved : ¬ OpenName (scrutineeName f.point.pos) :=
    acting_reserved (w := "%scrutinee") (by decide +kernel) f.point.pos
  have spares : Spares st0 f.readAct (R.reading src m prior s f) (scrutineeName f.point.pos) := by
    intro r mem q at_ value got refers
    have placed := others.placed s f h.ready st0 h.state r mem q at_ (.inr ⟨value, got, refers⟩)
    exact ⟨congrArg Place.root placed, fun p inside => open_root reserved
      (plain.store.get (p := q) got p (List.mem_append.2 inside))⟩
  have fresh : ∀ z ∈ [scrutineeName f.point.pos, hiddenName "result" f.point.pos], ∀ (k : Nat) (a : Tree),
      (armsOf pi.stmt)[k]? = some a → ∀ x ∈ armBinders a, binderName x.2 (f.point.pos ++ [k]) ≠ z := by
    intro z mem k a at_ x inside eq
    have word : Word x.2 := by
      refine in_word premises.reads h.mem h.stands (k := k) x.2 ?_
      have same : bindsIn s0 k = bindsIn s0.stmt k := by
        unfold bindsIn armsOf
        simp only [self0]
      rw [same, ← binds k, arm_binds self loops holds, at_]
      exact List.mem_map.2 ⟨x, inside, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · have name : x.2 = "%scrutinee" := binder_name eq
      exact word.2 (by rw [name]; decide)
    · have name : x.2 = "#" ++ "result" := binder_name eq
      exact word.1 (by rw [name]; decide +kernel)
  have quiet : ∀ k, leavingRootsBy posInfo fn f.point.pos 1 f.point.pos (leavePhase k)
      ((boundIn pi.stmt k (f.point.pos ++ [k])).map (·.2)) = [] := fun k => by
    have same : boundIn pi.stmt k (f.point.pos ++ [k]) = boundIn s0.stmt k (f.point.pos ++ [k]) := by
      unfold boundIn
      rw [binds k]
    rw [same]
    exact arm_quiet h.stands (prods ▸ loops)
      ((resumed_same h.stands k).trans (choice_quiet h.stands (prods ▸ loops) (prods ▸ gives) k))
  have steps : ∃ copy, stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨fn.name, f.point.pos, 1, none⟩
      f.readAct fn pi = takeOne (Place.binding f.readAct (hiddenName "result" f.point.pos)) copy
        (dispatched (R.params src) (R.source src) f.readAct fn ⟨fn.name, f.point.pos, 1, none⟩ pi.stmt
          (takenNames (R.params src) (R.source src) fn.name pi.stmt f.point.pos) pi.next none) := by
    rcases kind with kind | ⟨kind, bound, v, form, prod⟩
    · exact match_after_row kind
    · exact value_match_after_row kind bound form prod
  obtain ⟨copy, steps⟩ := steps
  have same : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo f.point f.readAct fn pi =
      stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨fn.name, f.point.pos, 1, none⟩ f.readAct fn pi :=
    congrArg (fun q => stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo q f.readAct fn pi) point
  cases copy with
  | none =>
    unfold Takes
    rw [same, steps]
    exact does_outside fun owner => absurd owner (by decide +kernel)
  | some copy =>
    have mem := h.slot_listed (copy := copy) (by rw [actual, ← h.own]; exact same.trans steps)
    have free := slot_free (f := f) (strand := strand) premises plain (x := hiddenName "result" f.point.pos)
      (hidden_reserved (w := "#result") (by decide +kernel) (by decide +kernel) f.point.pos)
    have unnamed : ∀ r ∈ st0.roots, r.1 ≠ hiddenName "result" f.point.pos := fun r there =>
      (slots_apart h premises.accepts premises.reads premises.laws r there).2 f.point.pos
    have owned := fun found got => h.taken_owned premises.accepts premises.reads premises.laws one taking mem
      (value := found) got
    have content := fun found got => h.slot_content mem (value := found) got
    have typed : ∀ v, (R.reading src m prior s f).store.get? (Place.binding f.readAct (hiddenName "result" f.point.pos)) =
        some (.owned v) → (R.setting src).typed v ty = true := fun v got => by
      have held := h.slot_typed mem
        (h.slot_value_typed premises.accepts premises.reads premises.laws one (.inl taking) mem got) type got
      unfold typedHeld at held
      exact (Bool.and_eq_true_iff.1 held).2
    have read0 := arms_read premises.reads h.mem h.stands self0 here expr exprTy
    have fits := fun v => arms_fit premises.reads h.mem h.stands self0 here expr exprTy premises.laws v
    rw [← arms] at read0 fits
    have stands := h.stands
    rw [point] at row begun ⊢
    exact match_after_takes row premises.validity self loops holds (by rw [testP]; rfl) ⟨some copy, steps⟩ type free owned
      unnamed content typed fits read0 (fun v typed heap tag parts is step i => value_full premises.laws v typed heap tag parts is step i)
      spares fresh (fun k => Formed.own_stays stands (leavePhase k)) quiet begun

end Resumed

end Kernel.FormsProof
