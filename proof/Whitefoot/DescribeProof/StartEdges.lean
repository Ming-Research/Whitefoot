module

public import Whitefoot.DescribeProof.Formed.Inputs
public import Whitefoot.DescribeProof.StartedCalls

/-!
# The edge that starts a call (part L8, #2063)

A statement's row starts a call only where the statement is a binding or a
call that stands alone, neither of which has a block. The edge of the start is
the point's only one, no other call stands on it, and its acts are those that
evaluate the arguments, then the roots that leave scope (`start_edge`). A
statement that moves a part starts its call from its second row
(`afterPartMove`), to which its first row has its only edge.
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt}

/-! ## Edges that start nothing -/

/-- None of the edges starts a call. -/
def Startless (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, e.start = none

theorem startless_nil : Startless (σ := σ) [] := fun _ h => by cases h

theorem startless_append {es es' : List (SymEdge σ)} (h : Startless es) (h' : Startless es') : Startless (es ++ es') :=
  fun e mem => (List.mem_append.1 mem).elim (h e) (h' e)

theorem startless_flat {α : Type} {l : List α} {F : α → List (SymEdge σ)} (each : ∀ x ∈ l, Startless (F x)) :
    Startless (l.flatMap F) := by
  intro e he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
  exact each x hx e he

theorem startless_map {es : List (SymEdge σ)} {g : SymEdge σ → SymEdge σ} (keeps : ∀ e, (g e).start = e.start)
    (h : Startless es) : Startless (es.map g) := by
  intro e he
  obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
  exact (keeps e0).trans (h e0 mem)

theorem startless_mk {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)} :
    Startless (mkEdge f pt established k q acts call owns) := by
  intro e he
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 he
  cases call <;> rfl

/-- An edge with no call that `mkEdge` makes is alone, and has its acts before
the roots that leave. -/
theorem mk_alone {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {owns : List (String × String)} {e : SymEdge σ} (h : e ∈ mkEdge f pt established k q acts none owns) :
    mkEdge f pt established k q acts none owns = [e] ∧ e.call = none ∧
      ∃ leaves : List String, e.acts = acts ++ leaves.map Act.leave := by
  unfold mkEdge at h ⊢
  cases q with
  | none => simp at h
  | some a =>
    simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at h ⊢
    subst h
    exact ⟨rfl, rfl, _, rfl⟩

/-! ## The edge of a start -/

/-- What the edge `e` is, where it starts the call `info` from phase 0 of the
statement `s`. -/
structure StartRow (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (pt : SourcePt) (s : Tree)
    (e : SymEdge σ) (before : List (Act σ)) (info : CallInfo σ) : Prop where
  acts : ∃ leaves : List String, e.acts = before ++ leaves.map Act.leave
  call : e.call = none
  read : ∃ caller rd fuel t launch result site,
    startCall prm sp src caller rd fuel t launch result site = some (before, info)
  first : pt.phase = 0
  form : valueForm? s = none ∧ (s.prod = "let_stmt" ∨ s.prod = "expr_stmt")

/-- An edge of the list that starts a call is its only one. -/
def Starts (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (pt : SourcePt) (s : Tree)
    (es : List (SymEdge σ)) : Prop :=
  ∀ e ∈ es, ∀ before info, e.start = some (before, info) → es = [e] ∧ StartRow prm sp src pt s e before info

theorem starts_of {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {s : Tree} {es : List (SymEdge σ)}
    (h : Startless es) : Starts prm sp src pt s es := by
  intro e he before info some_
  rw [h e he] at some_
  cases some_

theorem start_form {s : Tree} {d : String} (h : (testKind? s).getD s.prod = d)
    (kind : d = "let_stmt" ∨ d = "expr_stmt") :
    valueForm? s = none ∧ (s.prod = "let_stmt" ∨ s.prod = "expr_stmt") := by
  have none' : testKind? s = none := by
    cases test : testKind? s with
    | none => rfl
    | some t =>
      rw [test, Option.getD_some] at h
      subst h
      rcases testKind_cases test with rfl | rfl <;> simp at kind
  rw [none', Option.getD_none] at h
  subst h
  refine ⟨?_, kind⟩
  cases value : valueForm? s with
  | none => rfl
  | some v =>
    exfalso
    have is : v.prod = "value_if" ∨ v.prod = "value_match" := by
      unfold valueForm? at value
      split at value
      · have := List.find?_some value
        simpa using this
      · cases value
    unfold testKind? at none'
    rw [value, Option.getD_some] at none'
    rcases is with is | is <;> rw [is] at none' <;> cases none'

set_option maxHeartbeats 2000000 in
theorem stmtEdges_starts (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (s : Tree)
    (rd : ActReads σ) (fuel : Nat) : Starts prm sp src pt s (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hEdge : ∀ (k : Nat) q acts call owns, Startless (edge k q acts call owns) :=
    fun _ _ _ _ _ => startless_mk
  have hWith : ∀ est (k : Nat) q dc after, Startless (callEdgeWith est k q dc after) := by
    intro est k q dc after
    simp only [callEdgeWith]
    split
    · exact startless_mk
    · exact startless_nil
  have hCall : ∀ (k : Nat) q dc after, Startless (callEdge k q dc after) :=
    fun k q dc after => hWith [] k q dc after
  have hBranches : ∀ acts c, Startless (branches acts c) :=
    fun _ _ => startless_append (hEdge _ _ _ _ _) (hEdge _ _ _ _ _)
  have hArms : ∀ acts after v m, Startless (armEdges acts after v m) := by
    intro acts after v m
    simp only [armEdges]
    exact startless_flat fun _ _ => startless_mk
  have hEnding : ∀ (k : Nat) acts call, Startless (ending k acts call) := by
    intro k acts call e he
    simp only [ending, List.mem_map] at he
    obtain ⟨x, _, rfl⟩ := he
    rfl
  have hReturning : ∀ (k : Nat) acts, Startless (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _
    · exact startless_flat fun x hx => hEdge _ _ _ _ _
  have hReturningCall : ∀ (k : Nat) dc after, Startless (returningCall k dc after) := by
    intro k dc after
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _
      · exact startless_nil
    · exact startless_flat fun x hx => hCall _ _ _ _
  have hObject : ∀ q e name holder after, Startless (objectEdge q e name holder after) := by
    intro q e name holder after
    simp only [objectEdge]
    split
    · split
      · exact startless_map (fun _ => rfl) (hEdge _ _ _ _ _)
      · exact startless_nil
    · exact startless_nil
  have hStart : ∀ q e, pt.phase = 0 → valueForm? s = none ∧ (s.prod = "let_stmt" ∨ s.prod = "expr_stmt") →
      Starts prm sp src pt s (startEdge q e) := by
    intro q t zero kind
    simp only [startEdge]
    split
    · rename_i before info made
      intro e he before' info' some_
      obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
      obtain ⟨alone, call, leaves, acts⟩ := mk_alone (f := f) (pt := pt) mem
      cases some_
      refine ⟨?_, ⟨leaves, acts⟩, call, ⟨_, _, _, _, _, _, _, made⟩, zero, kind⟩
      show (mkEdge f pt [] 0 q before none []).map _ = _
      rw [alone]
      rfl
    · exact starts_of startless_nil
  have hApart : ∀ es, apart = some es → Startless es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      repeat' first
        | exact startless_nil
        | exact hEdge _ _ _ _ _
        | split
        | (dsimp only)
    · cases h
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact starts_of (hEdge _ _ _ _ _)
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  all_goals
    with_reducible repeat' first
      | exact starts_of startless_nil
      | exact starts_of (hEdge _ _ _ _ _)
      | exact starts_of (hCall _ _ _ _)
      | exact starts_of (hBranches _ _)
      | exact starts_of (hArms _ _ _ _)
      | exact starts_of (hEnding _ _ _)
      | exact starts_of (hReturning _ _)
      | exact starts_of (hReturningCall _ _ _)
      | exact starts_of (hObject _ _ _ _ _)
      | exact starts_of (hApart _ rfl)
      | exact starts_of (startless_append (hEdge _ _ _ _ _) (hEdge _ _ _ _ _))
      | exact starts_of (startless_append (hEdge _ _ _ _ _) (hReturning _ _))
      | exact starts_of (startless_append (hCall _ _ _ _) (hCall _ _ _ _))
      | exact starts_of (startless_append (hCall _ _ _ _) (hReturningCall _ _ _))
      | exact starts_of (startless_flat fun _ _ => hWith _ _ _ _ _)
      | exact hStart _ _ (by first | assumption | (subst_vars; assumption))
          (start_form (d := "let_stmt") (by first | assumption | (subst_vars; assumption)) (.inl rfl))
      | exact hStart _ _ (by first | assumption | (subst_vars; assumption))
          (start_form (d := "expr_stmt") (by first | assumption | (subst_vars; assumption)) (.inr rfl))
      | split
      | (dsimp only)

theorem listEdges_startless (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ)
    (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) :
    Startless (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, Startless (value rd e leaves) := by
    intro rd e leaves
    simp only [value]
    split
    · split
      · exact startless_mk
      · exact startless_nil
    · split
      · exact startless_map (fun _ => rfl) startless_mk
      · exact startless_nil
    · exact startless_nil
    · split
      · exact startless_mk
      · exact startless_nil
  split
  · exact startless_nil
  · dsimp only [listedItem, ListedItem.resume]
    split
    · exact hValue _ _ _
    · split
      · exact hValue _ _ _
      · split
        · exact startless_mk
        · exact startless_nil

/-! ## A statement that moves a part -/

/-- A binding statement binds a value form after the move only if it did
before. -/
theorem moved_form {scope : List (String × String)} {s : Tree} {m : PartMove} (h : partMove? scope s = some m)
    (none' : valueForm? m.stmt = none) : valueForm? s = none := by
  obtain ⟨es, shape⟩ : ∃ es, m.stmt = .node s.prod (withRowExprs s es).kids := by
    unfold partMove? at h
    split at h
    · cases h
    · dsimp only at h
      cases h
      exact ⟨_, rfl⟩
  rw [shape] at none'
  by_cases is : s.prod = "let_stmt"
  · have before : (withRowExprs s es).kids = s.kids.map fun k =>
        if k.prod == "call" then ((es.flatMap Tree.kids).find? (·.prod == "call")).getD k
        else if letRights.contains k.prod then .node k.prod (refill (·.prod == "expr") k.kids es)
        else if k.prod == "place" then (((es.flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place")).getD k
        else k := by
      unfold withRowExprs
      rw [is]
      rfl
    have none' : (withRowExprs s es).kids.find? (fun k => k.prod == "value_if" || k.prod == "value_match") = none := by
      unfold valueForm? at none'
      rw [show (Tree.node s.prod (withRowExprs s es).kids).prod = "let_stmt" from is] at none'
      exact none'
    unfold valueForm?
    rw [is]
    show s.kids.find? (fun k => k.prod == "value_if" || k.prod == "value_match") = none
    rw [before, List.find?_eq_none] at none'
    rw [List.find?_eq_none]
    intro k hk form
    refine none' _ (List.mem_map_of_mem hk) ?_
    have is' : k.prod = "value_if" ∨ k.prod = "value_match" := by
      rcases Bool.or_eq_true_iff.1 form with h | h
      · exact .inl (beq_iff_eq.1 h)
      · exact .inr (beq_iff_eq.1 h)
    have call : (k.prod == "call") = false := by rcases is' with e | e <;> rw [e] <;> decide
    have right : letRights.contains k.prod = true := by rcases is' with e | e <;> rw [e] <;> decide
    rw [call, right]
    exact form
  · have off : (s.prod == "let_stmt") = false := beq_eq_false_iff_ne.2 is
    unfold valueForm?
    rw [off]
    rfl

theorem no_blocks {s : Tree} (form : valueForm? s.stmt = none)
    (kind : s.stmt.prod = "let_stmt" ∨ s.stmt.prod = "expr_stmt") : blocksOf s = [] := by
  unfold blocksOf
  dsimp only
  rw [form]
  show formBlocks s.stmt = []
  unfold formBlocks
  rcases kind with kind | kind <;> simp [kind]

/-- What the edge of a start is, among those of its point. -/
structure StartEdge (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt)
    (e : SymEdge σ) (before : List (Act σ)) (info : CallInfo σ) : Prop where
  alone : symEdgesOf prm sp src f pt = [e]
  acts : ∃ leaves : List String, e.acts = before ++ leaves.map Act.leave
  call : e.call = none
  read : ∃ caller rd fuel t launch result site,
    startCall prm sp src caller rd fuel t launch result site = some (before, info)
  less : Blockless f.body pt.pos.dropLast (pt.pos.getLast?.getD 0)
  split : pt.pos = pt.pos.dropLast ++ [pt.pos.getLast?.getD 0]
  phase : pt.phase = 0 ∨ (pt.phase = afterPartMove ∧
    ∀ e' ∈ symEdgesOf prm sp src f { pt with phase := 0 }, e'.dst.pos = pt.pos ∧ e'.dst.phase = afterPartMove)

theorem start_edge {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {e : SymEdge σ}
    {before : List (Act σ)} {info : CallInfo σ} (he : e ∈ symEdgesOf prm sp src f pt)
    (start : e.start = some (before, info)) : StartEdge prm sp src f pt e before info := by
  cases at' : stmtAt f.body pt.pos with
  | none =>
    unfold symEdgesOf at he
    simp only [at'] at he
    cases he
  | some s0 =>
    have cut : pt.pos = pt.pos.dropLast ++ [pt.pos.getLast?.getD 0] := last_split fun none' => by
      have odd := stmtAt_length _ _ _ at'
      rw [none'] at odd
      cases odd
    -- A statement with these forms has no block.
    have blockless : valueForm? s0.stmt = none → (s0.stmt.prod = "let_stmt" ∨ s0.stmt.prod = "expr_stmt") →
        Blockless f.body pt.pos.dropLast (pt.pos.getLast?.getD 0) := by
      intro form kind
      have odd := stmtAt_length _ _ _ at'
      refine ⟨by rw [List.length_dropLast]; omega, s0, ?_, ?_, no_blocks form kind⟩
      · rw [← cut]
        exact at'
      · rcases kind with kind | kind <;> rw [kind] <;> decide
    unfold symEdgesOf at he
    simp only [at'] at he
    cases stage : listStage? prm src f.name s0.stmt pt.phase with
    | some x =>
      obtain ⟨es, i, second⟩ := x
      simp only [stage] at he
      rw [listEdges_startless _ _ _ _ _ _ _ _ e he] at start
      cases start
    | none =>
      simp only [stage] at he
      cases moves : statementMove? prm src f.name (scopeAt f pt.pos) s0.stmt with
      | none =>
        simp only [moves] at he
        obtain ⟨alone, row⟩ := stmtEdges_starts prm sp src s0.stmt _ _ e he before info start
        refine ⟨?_, row.acts, row.call, row.read, blockless row.form.1 row.form.2, cut, .inl row.first⟩
        unfold symEdgesOf
        simp only [at', stage, moves]
        exact alone
      | some m =>
        simp only [moves] at he
        have same : m.stmt.prod = s0.stmt.prod := partMove_prod (statementMove_some moves)
        by_cases zero : pt.phase = 0
        · rw [zero] at he
          simp only [beq_self_eq_true, ↓reduceIte] at he
          split at he
          · cases List.mem_singleton.1 he
            cases start
          · cases he
        have zero' : (pt.phase == 0) = false := by simpa using zero
        simp only [zero', Bool.false_eq_true, ↓reduceIte] at he
        by_cases second : pt.phase = afterPartMove
        · have second' : (pt.phase == afterPartMove) = true := by simpa using second
          simp only [second', ↓reduceIte] at he
          obtain ⟨e0, mem, eq⟩ := List.mem_map.1 he
          have start0 : e0.start = some (before, info) := by
            rw [← start, ← eq]
            split <;> rfl
          obtain ⟨alone, row⟩ := stmtEdges_starts prm sp src m.stmt _ _ e0 mem before info start0
          obtain ⟨leaves, acts⟩ := row.acts
          have shape : e = { e0 with src := pt, acts := e0.acts ++
              ((if e0.dst.phase == 16 then [] else m.names pt.pos).map fun (_, r) => .leave r) } := by
            rw [← eq]
            simp only [row.call]
          refine ⟨?_, ⟨leaves ++ (if e0.dst.phase == 16 then [] else m.names pt.pos).map (·.2), ?_⟩, ?_, row.read, ?_, cut, .inr ⟨second, ?_⟩⟩
          · unfold symEdgesOf
            simp only [at', stage, moves, zero', Bool.false_eq_true, second', ↓reduceIte]
            rw [alone]
            exact congrArg (fun x => [x]) eq
          · rw [shape]
            simp only [acts, List.map_append, List.map_map, List.append_assoc]
            rfl
          · rw [shape]
            exact row.call
          · exact blockless (moved_form (statementMove_some moves) row.form.1) (same ▸ row.form.2)
          · intro e' he'
            have list0 : listStage? prm src f.name s0.stmt 0 = none := by
              have kind : s0.stmt.prod = "let_stmt" ∨ s0.stmt.prod = "expr_stmt" := same ▸ row.form.2
              rw [listStage_eq]
              rcases kind with kind | kind <;> simp [kind]
            unfold symEdgesOf at he'
            simp only [at', list0, moves, beq_self_eq_true, ↓reduceIte] at he'
            split at he'
            · cases List.mem_singleton.1 he'
              exact ⟨rfl, rfl⟩
            · cases he'
        · have second' : (pt.phase == afterPartMove) = false := by simpa using second
          simp only [second', Bool.false_eq_true, ↓reduceIte] at he
          obtain ⟨_, row⟩ := stmtEdges_starts prm sp src m.stmt _ _ e he before info start
          exact absurd row.first zero

/-! ## What a started call is given -/

/-- Each argument a start passes is of a parameter whose type refers to
nothing. -/
theorem start_values {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {caller : String} {rd : ActReads σ}
    {fuel : Nat} {t : Tree} {launch : String → String} {result site : String} {before : List (Act σ)} {info : CallInfo σ}
    (h : startCall prm sp src caller rd fuel t launch result site = some (before, info)) {y x : String}
    (mem : (y, x) ∈ info.values) : ∃ ty, (y, ty) ∈ info.ctx.params ∧ (σ.referent ty).isSome = false := by
  unfold startCall at h
  obtain ⟨⟨g, args⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨decl, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨acts, info'⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  unfold callInfoOf callInfoBy at made
  obtain ⟨parts, all, eq⟩ := Option.map_eq_some_iff.1 made
  cases eq
  obtain ⟨⟨n, as, v, b⟩, hp, is⟩ := List.mem_filterMap.1 mem
  dsimp only at is
  split at is
  · cases is
  · rename_i plain
    cases is
    obtain ⟨⟨n', a⟩, _, read⟩ := FormsProof.mapM_from _ _ all _ hp
    obtain ⟨ty, found, read⟩ := Option.bind_eq_some_iff.1 read
    obtain ⟨⟨as', v'⟩, _, read⟩ := Option.bind_eq_some_iff.1 read
    cases read
    exact ⟨ty, found_mem found, by simpa using plain⟩

end Kernel.DescribeProof.Formed
