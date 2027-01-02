module

public import Whitefoot.DescribeProof.CalleeEnds.Propagation

/-!
# All phases of a statement with an exit (part L8, #2189)

A phase used to leave a test can only resume between statements.
In particular its destination at phase 1 would be a loop, never
the return that forwards a result.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open RootTypes StateProof.Extend FormsProof LedAlike

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pt : SourcePt} {s0 s : Tree} {m : PartMove}
  {rd : ActReads σ} {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
  {st : State σ} {ty : σ.Ty} {prior : SValuation → Prop} {ex : SymExit}


theorem test_away (stands : stmtAt f.body pt.pos = some s0) (prod : s.prod = s0.stmt.prod)
    {edge : SymEdge σ} {k : Nat}
    (mem : edge ∈ mkEdge f pt [] 0 (testEdge f.body pt.pos s (followingWith f.body pt.pos) k) [] none [])
    (same : edge.exit = none → edge.dst.pos = pt.pos) (need : Needed s edge) : False := by
  unfold mkEdge at mem
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 mem
  obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 ha)
  have target : followingWith f.body pt.pos = some b ∨ ∃ i, enterWith f.body pt.pos i = some b := by
    unfold testEdge at found
    split at found
    · exact .inr ⟨_, found⟩
    · exact .inl found
  rw [Formed.stays (phase := pt.phase) stands target] at same need
  have between : Between f.body b.1.1 b.1.2 := by
    rcases target with h | ⟨i, h⟩
    · exact resume_between _ _ _ _ _ b h
    · exact resume_between _ _ _ _ _ b h
  specialize same rfl
  change b.1.1 = pt.pos at same
  rcases need with h | h | ⟨kind, one⟩
  · cases h
  · change Finishing b.1.2 at h
    obtain ⟨small, four⟩ := between.1
    unfold Finishing at h
    omega
  · have loop := between.2 one
    simp [Formed.prodAt, same, stands, ← prod, kind] at loop

set_option maxHeartbeats 1800000 in
theorem other_row (stands : stmtAt f.body pt.pos = some s0) (prod : s.prod = s0.stmt.prod)
    (dispatch : (testKind? s).getD s.prod = "return_stmt" ∨ (testKind? s).getD s.prod = "let_stmt")
    (siteNone : spawnBinding? s = none)
    (zero : pt.phase ≠ 0) (one : pt.phase ≠ 1)
    (pack : pt.phase = 17 → (testKind? s).getD s.prod ≠ "return_stmt")
    (join : pt.phase = 16 → (testKind? s).getD s.prod ≠ "return_stmt")
    (done_ : ¬ Finishing pt.phase)
    (rd : ActReads σ) (fuel : Nat) {e : SymEdge σ}
    (mem : e ∈ stmtEdges prm sp src f pt s rd fuel)
    (same : e.exit = none → e.dst.pos = pt.pos) (need : Needed s e) : False := by
  unfold stmtEdges at mem
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard at mem
  have empty : site = none := by simp only [site, siteNone]
  split at mem
  · exact test_away stands prod mem same need
  generalize (testKind? s).getD s.prod = d at dispatch pack join mem
  generalize pt.phase = phase at zero one pack join done_ mem
  split at mem
  all_goals first
    | (exact List.not_mem_nil mem)
    | (simp [Finishing] at done_; done)
    | (simp at zero; done)
    | (simp at one; done)
    | (simp at pack; done)
    | (simp at join; done)
    | (simp at dispatch; done)
    | (simp [empty] at mem)

/-- At phase zero the expression is still to be evaluated. No other
phase needs the names of the operands, which may already be gone. -/
theorem statement_delivery (reads : StateReading src prm sp bound) (laws : StateLaws σ) (counts : CountsFit σ)
    (hf : f ∈ src.fns) (map : MapRead prm sp src f rootTy pageTy) (here : pt.pos ∈ fnPositions f)
    (stands : stmtAt f.body pt.pos = some s0) (back : Back s0 m s)
    (inputs : pt.phase = 0 → WalkReads prm sp src f pt.pos m rd ∧ Rooted rd (nameTy sp f pt.pos m rootTy) st)
    (wf : WF st) (record : statementExit prm sp src f pt.pos s = some ex)
    (result : (sp.declared f.name).map (·.resultTy) = some ty)
    (packed : pt.phase = 17 → 2 ≤ (s0.stmt.kids.filter (·.prod == "expr")).length)
    (fuel : Nat) {e : SymEdge σ} (mem : e ∈ stmtEdges prm sp src f pt s rd fuel)
    (same : e.exit = none → e.dst.pos = pt.pos) (need : Needed s e) :
    e.passed = [] ∧ ((Finishing pt.phase ∨ (s.prod = "return_stmt" ∧ pt.phase = 1) → ExitValue st prior ex ty) →
      Delivers st prior ex ty e.acts e.call) := by
  have kinds := exit_kinds (pt := pt) (stmt_derived reads hf stands).self back record
  have dispatch : (testKind? s).getD s.prod = "return_stmt" ∨ (testKind? s).getD s.prod = "let_stmt" := by
    rcases kinds with ret | h
    · exact .inl (by simp [testKind?, valueForm?, ret])
    · exact .inr h.2.1
  by_cases carried : Finishing pt.phase ∨ (s.prod = "return_stmt" ∧ pt.phase = 1)
  · have condition : Finishing pt.phase ∨ ((testKind? s).getD s.prod = "return_stmt" ∧ pt.phase = 1) := by
      rcases carried with h | ⟨kind, one⟩
      · exact .inl h
      · exact .inr ⟨by simp [testKind?, valueForm?, kind], one⟩
    obtain ⟨passed, call⟩ := finishing_row stands dispatch condition rd fuel e mem
    refine ⟨passed, fun ready => ?_⟩
    rw [call]
    intro rest a b out formed run
    exact ExitValue.kept laws wf formed run (ready carried)
  have finish : ¬ Finishing pt.phase := fun h => carried (.inl h)
  suffices h : e.passed = [] ∧ Delivers st prior ex ty e.acts e.call from ⟨h.1, fun _ => h.2⟩
  rcases kinds with ret | ⟨bind, kind, ⟨expr, prop⟩, alone⟩
  · by_cases zero : pt.phase = 0
    · obtain ⟨walk, roots⟩ := inputs zero
      exact return_row reads laws counts hf map here stands back walk wf roots ret zero record result fuel e mem need
    by_cases stage : pt.phase = 17
    · refine return_later laws wf stands ret record result stage ?_ rd fuel e mem need
      intro last
      have many := packed last
      rw [back.kids, filter_back back.atoms, List.length_map] at many
      exact many
    by_cases joined : pt.phase = 16
    · exact return_joined ret record result joined rd fuel e mem need
    exact False.elim (other_row stands back.prod dispatch (exit_unspawned (.inl ret)) zero
      (fun h => carried (.inr ⟨ret, h⟩)) (fun h => absurd h stage) (fun h => absurd h joined) finish rd fuel mem same need)
  · by_cases phase : pt.phase = 0 ∨ pt.phase = 1
    · exact propagation_row laws wf stands kind (by rw [bind]; decide) prop alone record result phase rd fuel e mem need
    have unspawned := exit_unspawned (s := s) (.inr ⟨bind, by rw [prop]; rfl⟩)
    exact False.elim (other_row stands back.prod dispatch unspawned (fun h => phase (.inl h))
      (fun h => phase (.inr h)) (fun _ => by rw [kind]; decide) (fun _ => by rw [kind]; decide) finish rd fuel mem same need)

/-- A move that replaces a destructuring place cannot also propagate.
For every actual exit the held statement recovers the original children. -/
theorem moved_exit_back (derived : Each RootTypes.Derived s0.stmt)
    (atoms : HeldAtoms m.held) (moves : partMove? (scopeAt f pt.pos) s0.stmt = some m)
    (record : statementExit prm sp src f pt.pos m.stmt = some ex) :
    Back s0 m m.stmt := by
  have root := root_of derived
  apply second_back root atoms moves
  intro kind p mem place
  obtain ⟨bind, v, kids, isPlace, _⟩ := second_place root atoms moves kind mem place
  have none_ := (replaced_place root kind mem place kids isPlace).1
    (n := "propagate_let_rhs") (by decide) (by decide)
  simp [statementExit, bind, propagated?, none_] at record

set_option maxHeartbeats 1200000 in
/-- A complete value on the edge out of this statement, including when
the row starts with operands held by a partial move. -/
theorem row_delivery (reads : StateReading src prm sp bound) (laws : StateLaws σ) (counts : CountsFit σ)
    (hf : f ∈ src.fns) (map : MapRead prm sp src f rootTy pageTy) (here : pt.pos ∈ fnPositions f)
    (stands : stmtAt f.body pt.pos = some s0)
    (wf : WF st) (typed : RootTypes.Typed (Want prm sp src f pt.pos pt.phase) st)
    (reached : RootTypes.Reached prm sp src f pt.pos pt.phase st)
    (record : statementExit prm sp src f pt.pos (RootTypes.rowStmt f pt.pos s0) = some ex)
    (result : (sp.declared f.name).map (·.resultTy) = some ty)
    (packed : pt.phase = 17 → 2 ≤ (s0.stmt.kids.filter (·.prod == "expr")).length)
    {e : SymEdge σ} (mem : e ∈ symEdgesOf prm sp src f pt)
    (same : e.exit = none → e.dst.pos = pt.pos) (need : Needed (RootTypes.rowStmt f pt.pos s0) e) :
    e.passed = [] ∧ ((Finishing pt.phase ∨ (s0.stmt.prod = "return_stmt" ∧ pt.phase = 1) → ExitValue st prior ex ty) →
      Delivers st prior ex ty e.acts e.call) := by
  unfold symEdgesOf at mem
  rw [stands] at mem
  dsimp only at mem
  split at mem
  · have h : e.passed = [] ∧ Delivers st prior ex ty e.acts e.call :=
      (list_intermediate stands).deliveries e mem need
    exact ⟨h.1, fun _ => h.2⟩
  · next staged =>
    have stage : listStage? prm src f.name s0.stmt pt.phase = none :=
      Option.eq_none_iff_forall_ne_some.2 fun ⟨es, i, second⟩ h => staged es i second h
    split at mem
    · next plain =>
      obtain ⟨record, need⟩ : statementExit prm sp src f pt.pos s0.stmt = some ex ∧ Needed s0.stmt e := by
        by_cases listed : (stagedList? prm src f.name s0.stmt).isSome = true
        · refine ⟨(staged_exit reads hf stands listed).symm.trans record, ?_⟩
          unfold Needed at need ⊢
          rw [rowStmt_prod] at need
          exact need
        · have raw : partMove? (scopeAt f pt.pos) s0.stmt = none := by
            unfold statementMove? at plain
            rw [ite_eq_right listed] at plain
            exact plain
          rw [rowStmt_none raw] at record need
          exact ⟨record, need⟩
      have written := written_none (m := noMove) rfl
      have back : Back s0 noMove s0.stmt :=
        ⟨HeldAtoms.nil, rfl, (map_same fun k _ => written k).symm, .inl written⟩
      exact statement_delivery (rd := scopeReads prm sp src f pt.pos) reads laws counts hf map here stands back
        (fun _ => ⟨scope_walks, scope_rooted reads hf map here wf typed⟩) wf record result packed _ mem same need
    · next m moves =>
      rw [rowStmt_some (statementMove_some moves)] at record need
      have held := unstaged_held stands stage
      rw [moves] at held
      have hm : m ∈ heldMoves prm src f pt.pos pt.phase := by rw [held]; exact List.mem_cons_self
      have all := held_reads (body_derived reads hf) stands hm
      have atoms : HeldAtoms m.held := fun x hx => ⟨(all x hx).1, (all x hx).2.1⟩
      have back := moved_exit_back (pt := pt) (stmt_derived reads hf stands) atoms (statementMove_some moves) record
      split at mem
      · split at mem
        · cases List.mem_singleton.1 mem
          simp [Needed, Finishing, afterPartMove] at need
        · cases mem
      · next other =>
        split at mem
        · next second =>
          have out : leavingSlots prm src f pt.pos pt.phase = true := (unstaged_leaving stands stage).trans second
          have H := held_read reads hf map here hm (reached.parts out m hm)
          obtain ⟨original, inside, rfl⟩ := List.mem_map.1 mem
          have needed : Needed m.stmt original := by split at need <;> exact need
          have pos : original.exit = none → original.dst.pos = pt.pos := by split at same <;> exact same
          obtain ⟨passed, deliver⟩ := statement_delivery (prior := prior) (pt := { pt with phase := 0 })
            (rd := heldReads m pt.pos (scopeReads prm sp src f pt.pos)) reads laws counts hf map here stands back
            (fun _ => ⟨second_walks H, second_rooted reads hf map here wf typed hm H⟩) wf record result
            (by simp) _ inside pos needed
          have delivered := deliver (by simp [Finishing])
          obtain ⟨src, k, dst, crossed, acts, call, owns, start, object, exit⟩ := original
          cases call <;> exact ⟨passed, fun _ => Delivers.append delivered _⟩
        · rw [← back.prod]
          exact statement_delivery (rd := heldReads m pt.pos (scopeReads prm sp src f pt.pos))
            reads laws counts hf map here stands back (fun zero => absurd (beq_iff_eq.2 zero) other)
            wf record result packed _ mem same need

end Kernel.DescribeProof.CalleeEnds
