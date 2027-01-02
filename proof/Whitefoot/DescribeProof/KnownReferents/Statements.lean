module

public import Whitefoot.DescribeProof.KnownReferents.Functions
public import Whitefoot.DescribeProof.KnownReferents.Arms
public import Whitefoot.DescribeProof.KnownReferents.Children
public import Whitefoot.DescribeProof.KnownReferents.Headers

/-!
# The walks of each statement (part L8, #2193)

Separate the acts of the expression, the destination and the continuation.
An ordinary initializer can introduce a fixed reference. The other results,
including those read out of a tuple or an outcome, cannot. Atomic bindings
have their own introduction rule.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn}

set_option maxHeartbeats 4000000 in
theorem statement_walks (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
    {sig : EntrySig σ} (entry : sp.entry f = some sig) (formed : sig.formed = true) :
    StatementWalks prm sp src f := by
  intro pt s0 s m rd fn hs row held1 fuel
  have formal : FormalRoots sp f := known_param reads hf entry formed
  have I := source_inputs reads hf row.names
  have empty : Locals [] := fun _ h => by cases h
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  have stem : WrittenStem (nm "written") := ⟨s!"{pt.pos}.{pt.phase} ", rfl⟩
  have hEdge : ∀ (k : Nat) q acts owns, ReachesSite f q → Walks (sourceFixes prm src sp f) acts →
      EdgeList (sourceFixes prm src sp f) (edge k q acts none owns) :=
    fun _ _ _ _ dest w => edge_walk reads hf formal empty dest w
  have hWith : ∀ est (k : Nat) q (dc : DeclaredCall σ) after, Locals est → ReachesSite f q →
      Arguments (Operand f pt.pos m) dc.args → Walks (sourceFixes prm src sp f) after →
      EdgeList (sourceFixes prm src sp f) (callEdgeWith est k q dc after) := by
    intro est k q dc after local_ dest args w
    simp only [callEdgeWith]
    split
    · next made => exact call_edge_walk reads hf formal local_ (.inl dest) (call_walks I args made) w
    · exact edges_nil
  have hCall : ∀ (k : Nat) q (dc : DeclaredCall σ) after, ReachesSite f q →
      Arguments (Operand f pt.pos m) dc.args → Walks (sourceFixes prm src sp f) after →
      EdgeList (sourceFixes prm src sp f) (callEdge k q dc after) := fun k q dc after => hWith [] k q dc after empty
  have hOn : ∀ est k, ReachesSite f (onEdge est k) := fun _ _ => branch_site (test_site following_site)
  have hBranches : ∀ acts c, Walks (sourceFixes prm src sp f) acts →
      EdgeList (sourceFixes prm src sp f) (branches acts c) := by
    intro acts c w
    exact edges_append (hEdge _ _ _ _ (hOn _ _) (w.append (walks_one trivial)))
      (hEdge _ _ _ _ (hOn _ _) (w.append (walks_one trivial)))
  have hSteps : ∀ after v opt steps est, (steps, est) ∈ armSteps after v opt →
      RootTypes.ArmNamed s pt.pos v opt (fun k t => nm s!"arm {k} {t}") after steps ∧ Locals est := by
    intro after v opt steps est mem
    obtain ⟨arm, locals⟩ := RootTypes.arm_named (x := (steps, est)) (pattern := armPattern)
      (A := fun k => nm s!"arm {k}") (N := fun k t => nm s!"arm {k} {t}") mem
    exact ⟨arm, arm_locals locals⟩
  have hArms : ∀ acts after v opt,
      ArmFit (sourceFixes prm src sp f) s pt.pos acts opt (fun k t => nm s!"arm {k} {t}") →
      Formed.Gives opt (MatchOK (sourceFixes prm src sp f)) → Walks (sourceFixes prm src sp f) acts →
      Walks (sourceFixes prm src sp f) after → EdgeList (sourceFixes prm src sp f) (armEdges acts after v opt) := by
    intro acts after v opt clear safe w u
    simp only [armEdges]
    refine edges_flat fun ⟨⟨steps, est⟩, k⟩ hx => ?_
    obtain ⟨arm, locals⟩ := hSteps after _ _ _ _ (RootTypes.mem_index hx)
    exact edge_walk reads hf formal locals (hOn _ _) (arm_walks w safe clear u arm)
  have hReturn : ∀ q rest, (q, rest) ∈ returned → ReachesSite f (some q) ∧ Walks (sourceFixes prm src sp f) rest := by
    intro q rest hx
    obtain ⟨p, mem, eq⟩ := List.mem_map.1 hx
    cases eq
    refine ⟨literal_site p (by have := Formed.leavesVia_cases (Option.mem_toList.1 mem); omega), ?_⟩
    split
    · exact released_walk reads hf fn _ (return_apart reads hf _ _ _) (fun r => nm s!"{r} released")
    · exact .nil
  have hReturning : ∀ (k : Nat) acts, Walks (sourceFixes prm src sp f) acts →
      EdgeList (sourceFixes prm src sp f) (returning k acts) := by
    intro k acts w
    simp only [returning]
    split
    · exact ends_walk w
    · refine edges_flat fun ⟨q, rest⟩ hx => ?_
      obtain ⟨dest, u⟩ := hReturn q rest hx
      exact hEdge _ _ _ _ dest (w.append u)
  have hReturningCall : ∀ (k : Nat) (dc : DeclaredCall σ) after, Arguments (Operand f pt.pos m) dc.args →
      Walks (sourceFixes prm src sp f) after → EdgeList (sourceFixes prm src sp f) (returningCall k dc after) := by
    intro k dc after args w
    simp only [returningCall]
    split
    · split
      · next made => exact ends_call_walk (call_walks I args made) w
      · exact edges_nil
    · refine edges_flat fun ⟨q, rest⟩ hx => ?_
      obtain ⟨dest, u⟩ := hReturn q rest hx
      exact hCall _ _ _ _ dest args (w.append u)
  have hObject : ∀ q e name holder after, ReachesSite f q → Args (Operand f pt.pos m) e →
      Walks (sourceFixes prm src sp f) after → EdgeList (sourceFixes prm src sp f) (objectEdge q e name holder after) := by
    intro q e name holder after dest args w
    simp only [objectEdge]
    split
    · next obj =>
      split
      · next acts v ty made _ =>
        have a := (evaluations I fuel).atom _ _ (object_arg args obj) (acts, v) made
        exact edges_object _ (hEdge _ _ _ _ dest ((a.append (walks_one (a := .own name ty) trivial)).append w))
      · exact edges_nil
    · exact edges_nil
  have hStart : ∀ q e, ReachesSite f q → Args (Operand f pt.pos m) e →
      EdgeList (sourceFixes prm src sp f) (startEdge q e) := by
    intro q e dest args
    simp only [startEdge]
    split
    · next acts info made =>
      have w := start_walks I args made
      exact edges_start (x := (acts, info)) w (hEdge _ _ _ _ dest w)
    · exact edges_nil
  have out := machine_clear reads hf (x := "%outcome") (by decide) pt.pos
  have hFailed : ∀ v, Walks (sourceFixes prm src sp f) (failed v) := by
    intro v
    simp only [failed]
    refine .calm trivial ?_
    cases failure with
    | none => exact .nil
    | some pair =>
      cases pair
      exact .calm out (.calm trivial (.calm (local_leave reads hf formal _ _) (walks_one trivial)))
  have hSucceeded : s.prod = "let_stmt" → ∀ e, propagated? s = some e → ∀ v,
      Walks (sourceFixes prm src sp f) (succeeded v) := by
    intro is e prop v
    obtain ⟨_, right, _⟩ := Option.bind_eq_some_iff.1 prop
    have back := row.right (by decide) (by decide) right
    refine walks_flat fun x hx => .calm trivial (.calm out (.calm trivial (.calm ?_ ?_)))
    · exact outcome_clear reads hf hs back is prop hx
    · exact walks_one (local_leave reads hf formal _ _)
  have hSite : ∀ x ck chain key ss, site = some (x, ck, chain, key, ss) →
      spawnBinding? s = some (x, ck) ∧ blockAt f.body pt.pos.dropLast = some ss ∧
        chain = joinsAt f.body pt.pos.dropLast ss key := by
    intro x ck chain key ss found
    simp only [site] at found
    split at found
    · next e block =>
      cases found
      exact ⟨e, block, rfl⟩
    · cases found
  have hApart : s.prod = "let_stmt" → ∀ es, apart = some es → EdgeList (sourceFixes prm src sp f) es := by
    intro is es h
    simp only [apart] at h
    split at h
    · next pl _ found =>
      cases h
      have take := row.parts is pl found
      split
      · next acts q made =>
        obtain ⟨w, output⟩ := (evaluations I fuel).place _ _ take.path (acts, q) made
        split
        · next value bs es hv hbs hes =>
          have read : Calm (sourceFixes prm src sp f) value := reading_calm q _ value hv
          refine hEdge _ _ _ _ following_site ?_
          rw [show acts ++ value :: bs.map Prod.fst = (acts ++ [value]) ++ bs.map Prod.fst by
            simp only [List.append_assoc, List.cons_append, List.nil_append]]
          refine walks_pairs (w.append (walks_one read)) ?_ ?_
          · refine Formed.gives_mapM (P := fun l : Act σ × Act σ =>
              Calm (sourceFixes prm src sp f) l.1 ∧ Calm (sourceFixes prm src sp f) l.2) _ (fun ⟨fld, bd⟩ hx => ?_) bs hbs
            obtain ⟨fb, hfb, kids⟩ := List.mem_filterMap.1 hx
            split at kids
            · next tf y tb hk =>
              cases kids
              have clear := take.fields fb hfb tf y tb hk
              intro l made'
              dsimp only at made'
              split at made'
              · cases made'
                exact ⟨trivial, clear⟩
              · cases made'
                exact ⟨trivial, clear⟩
              · cases made'
            · cases kids
          · split at hes
            · cases hes
              exact .nil
            · next no =>
              split at hes
              · next root eq bare =>
                split at hes
                · cases hes
                  exact walks_one
                    ⟨output.root (Bool.eq_false_iff.2 no) root eq, output.direct bare root eq, fun e => nomatch e⟩
                · cases hes
              · cases hes
        · exact edges_nil
      · exact edges_nil
    · cases h
  have hListed : s.prod = "let_stmt" → (formOf s).any (·.2 == "tuple") = true → ∀ acts,
      listed = some acts → Walks (sourceFixes prm src sp f) acts := by
    intro is tuple acts made
    simp only [listed] at made
    obtain ⟨c, found, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨results, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, made⟩ := RootTypes.guarded made
    cases made
    have back := row.right (by decide) (by decide) found
    refine .calm (machine_clear reads hf (x := "%results") (by decide) _)
      (Walks.append ?_ (walks_one (local_leave reads hf formal _ _)))
    exact walks_flat fun ⟨_, _⟩ hx => .calm trivial
      (walks_one (tuple_clear reads hf hs back is tuple found (List.of_mem_zip hx).2))
  have hEnd : EdgeList (sourceFixes prm src sp f) (ending 0 [] none) := ends_walk .nil
  have hNext : ReachesSite f next := following_site
  have hResume : ReachesSite f resume := continue_site hNext
  have hAgain : ReachesSite f again := literal_site 1 (by decide)
  have hDiscard : ∀ c, ReachesSite f ((discarding c).orElse fun _ => resume) := by
    intro c
    cases eq : discarding c with
    | none => exact hResume
    | some a =>
      obtain ⟨⟨_, _⟩, _, eq⟩ := Option.bind_eq_some_iff.1 eq
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 eq
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
      exact literal_site discardPhase (by decide)
  have hGive : ReachesSite f ((enclosingInit f.body pt.pos).bind fun (q, _) => followingWith f.body q) := by
    intro a eq
    obtain ⟨⟨q, _⟩, _, found⟩ := Option.bind_eq_some_iff.1 eq
    exact following_site (p := q) a found
  have hPacked : ∀ n vs, Walks (sourceFixes prm src sp f) (resultTy.toList.map fun ty =>
      Act.construct (σ := σ) n 0 vs ty) := by
    intro n vs
    refine walks_all fun a ha => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    trivial
  clear_value onEdge ending returning returningCall returned site apart listed armSteps armEdges
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ (test_site hNext) .nil
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  all_goals try
    (with_reducible repeat' first
      | exact edges_nil
      | exact hEnd
      | exact hReturning _ _ .nil
      | exact hReturning _ _ (hPacked _ _)
      | exact hBranches _ _ .nil
      | exact hEdge _ _ _ _ hGive .nil
      | exact hEdge _ _ _ _ hNext .nil
      | exact hEdge _ _ _ _ hResume .nil
      | exact hEdge _ _ _ _ hAgain .nil
      | exact hEdge _ _ _ _ enter_site .nil
      | exact hEdge _ _ _ _ following_site .nil
      | exact hEdge _ _ _ _ target_site .nil
      | exact hEdge _ _ _ _ (literal_site 3 (by decide)) .nil
      | exact hEdge _ _ _ _ (hOn _ _) (walks_one (by with_unfolding_all trivial))
      | (refine edges_append ?_ ?_)
      | split
      | (dsimp only)
     done)
  -- Joining a starting call binds its result at the site.
  · split
    · next x ck chain key ss =>
      obtain ⟨spawn, block, eq⟩ := hSite _ _ _ _ _ rfl
      dsimp only
      split
      · refine call_edge_walk reads hf formal empty ?_ .nil
          (walks_one (RowSource.joined reads hf hs row spawn))
        rw [eq]
        split
        · next chain => exact .inl (chain_site block chain)
        · exact .inr ⟨at_, rfl⟩
      · exact edges_nil
    · exact edges_nil
  -- Completing an atomic block on return or by reaching its end.
  · split
    · next found =>
      obtain ⟨q, _, mapped⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨t, _, eq⟩ := Option.map_eq_some_iff.1 mapped
      refine hEdge _ _ _ _ (literal_site 13 (by decide)) ?_
      rw [← eq]
      exact close_states reads hf formal t.stmt q
    · exact edges_nil
  · split
    · next found =>
      refine hEdge _ _ _ _ (literal_site 8 (by decide)) ?_
      rw [← found]
      exact close_states reads hf formal s pt.pos
    · exact edges_nil
  -- A destructuring, result list, propagation or ordinary initializer.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    split
    · next es => exact hApart is es rfl
    · split
      · next tuple =>
        split
        · next dc called =>
          obtain ⟨c, found, decl⟩ := Option.bind_eq_some_iff.1 called
          have back := row.right (by decide) (by decide) found
          have args := wrapped_args reads hf hs back (by rw [is]; decide)
            (List.mem_of_find?_eq_some found) (RootTypes.found_prod found)
          split
          · exact hCall _ _ _ _ hResume (declared_args args decl) (hListed is tuple _ rfl)
          · exact hCall _ _ _ _ hAgain (declared_args args decl) .nil
          · exact edges_nil
        · exact edges_nil
      · split
        · next e prop =>
          obtain ⟨rhs, right, expr⟩ := Option.bind_eq_some_iff.1 prop
          have back := row.right (by decide) (by decide) right
          have args := right_args reads hf hs back is (by decide) (by decide) (by decide) right expr
          split
          · next dc called =>
            have ok := declared_args args called
            split
            · exact hCall _ _ _ _ hAgain ok .nil
            · exact edges_append (hCall _ _ _ _ hNext ok (hSucceeded is e prop _))
                (hReturningCall _ _ _ ok (hFailed _))
          · split
            · next made =>
              have w := expr_walks I args made
              exact edges_append (hEdge _ _ _ _ hNext (w.append (hSucceeded is e prop _)))
                (hReturning _ _ (w.append (hFailed _)))
            · exact edges_nil
        · split
          · next k x rest e kids found =>
            obtain ⟨rhs, right, expr⟩ := Option.bind_eq_some_iff.1 found
            have back := row.right (by decide) (by decide) right
            have init := ordinary_init reads hf hs back row.direct is kids right expr
            dsimp only
            split
            · next called =>
              refine hCall _ _ _ _ ?_ (declared_args init.args called) (walks_one (init.declared called))
              split
              · exact hResume
              · exact hNext
            · exact hStart _ _ hNext init.args
            · next obj => exact hObject _ _ _ _ _ hResume init.args (walks_one (init.object obj))
            · split
              · next made =>
                refine hEdge _ _ _ _ hNext ?_
                have w := initialized reads hf hs entry formed row.names (row.prod.symm.trans is) init expr made x.text
                simp only [nm, at_]
                exact w
              · exact edges_nil
          · exact edges_nil
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    split
    · next some_ =>
      obtain ⟨e, prop⟩ := Option.isSome_iff_exists.1 some_
      exact edges_append (hEdge _ _ _ _ hNext (hSucceeded is e prop _)) (hReturning _ _ (hFailed _))
    · split
      · next tuple =>
        split
        · split
          · exact hEdge _ _ _ _ hNext (hListed is tuple _ rfl)
          · exact edges_nil
          · exact hEdge _ _ _ _ hNext .nil
        · exact hEdge _ _ _ _ hNext .nil
      · exact hEdge _ _ _ _ hNext .nil
  -- A delivery binds the enclosing value initializer.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have back := row.other (by rw [dispatched]; decide)
    split
    · next q x e init expr =>
      have args := child_args reads hf hs back (by rw [is]; decide)
        (List.mem_of_find?_eq_some expr) (RootTypes.found_prod expr)
      have clear := give_clear reads hf init
      dsimp only
      split
      · next called =>
        refine hCall _ _ _ _ ?_ (declared_args args called) (walks_one clear)
        split
        · exact continue_site following_site
        · exact following_site
      · exact hObject _ _ _ _ _ (continue_site following_site) args (walks_one clear)
      · split
        · next made => exact hEdge _ _ _ _ following_site ((expr_walks I args made).append (walks_one clear))
        · exact edges_nil
    · exact edges_nil
  -- Assignment, including in-place update, and its resumed write.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have back := row.other (by rw [dispatched]; decide)
    split
    · next p e left found =>
      have path := assignment_input reads hf hs back row.names row.target is left
      have seen := child_seen reads hf hs back (by rw [is]; decide)
        (List.mem_of_find?_eq_some found) (by rw [RootTypes.found_prod found]; decide)
      have args := seen_args back.atoms seen (RootTypes.found_prod found)
      split
      · next dc param place called got =>
        have target := update_input reads hf hs back row.names row.target is left found seen got
        split
        · next made =>
          obtain ⟨w, put⟩ := update_walks I (declared_args args called) target stem made
          exact call_edge_walk reads hf formal empty (.inl hResume) w (walks_one put)
        · exact edges_nil
      · next dc called _ =>
        have ok := declared_args args called
        split
        · exact hCall _ _ _ _ hAgain ok .nil
        · split
          · next made => exact hCall _ _ _ _ hNext ok (target_walks I path stem made)
          · exact edges_nil
      · split
        · exact hObject _ _ _ _ _ hAgain args .nil
        · split
          · next made =>
            split
            · next written => exact hEdge _ _ _ _ hNext ((expr_walks I args made).append (target_walks I path stem written))
            · exact edges_nil
          · exact edges_nil
    · exact edges_nil
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have back := row.other (by rw [dispatched]; decide)
    split
    · exact hEdge _ _ _ _ hNext .nil
    · split
      · next left =>
        have path := assignment_input reads hf hs back row.names row.target is left
        split
        · next made => exact hEdge _ _ _ _ hNext (target_walks I path stem made)
        · exact edges_nil
      · exact edges_nil
  -- A call standing alone, and the result or results of a return.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have back := row.other (by rw [dispatched]; decide)
    split
    · next kids =>
      have args := standalone_args reads hf hs back is kids
      split
      · next called =>
        refine hCall _ _ _ _ ?_ (declared_args args called) .nil
        simp only [alone]
        split
        · exact hDiscard _
        · exact literal_site 15 (by decide)
        · exact hNext
      · exact hStart _ _ hResume args
      · split
        · exact hObject _ _ _ _ _ (literal_site 15 (by decide)) args .nil
        · split
          · next made => exact hEdge _ _ _ _ hNext (expr_walks I args made)
          · exact edges_nil
    · exact edges_nil
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have back := row.other (by rw [dispatched]; decide)
    have args : ∀ e ∈ s.kids.filter (·.prod == "expr"), Args (Operand f pt.pos m) e := by
      intro e he
      obtain ⟨mem, expr⟩ := List.mem_filter.1 he
      exact child_args reads hf hs back (by rw [is]; decide) mem (eq_of_beq expr)
    split
    · next e one =>
      have ok := args e (by rw [one]; exact List.mem_cons_self)
      split
      · next transfer =>
        split
        · exact edges_nil
        · split
          · exact hEdge _ _ _ _ (literal_site 16 (by decide)) .nil
          · exact hReturningCall _ _ _ (tail_args ok transfer) .nil
      · split
        · next called =>
          split
          · exact hCall _ _ _ _ hAgain (declared_args ok called) .nil
          · exact hReturningCall _ _ _ (declared_args ok called) .nil
        · exact hObject _ _ _ _ _ hAgain ok .nil
        · split
          · next made => exact hReturning _ _ (expr_walks I ok made)
          · exact edges_nil
    · split
      · next parts made =>
        dsimp only
        refine hReturning _ _ (Walks.append (walks_flat ?_) (hPacked _ _))
        exact Formed.gives_mapM (P := fun x : List (Act σ) × String => Walks (sourceFixes prm src sp f) x.1) _
          (fun ⟨e, _⟩ he ⟨_, _⟩ h => expr_walks I (args e (RootTypes.mem_index he)) h) parts made
      · exact edges_nil
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have back := row.other (by rw [dispatched]; decide)
    split
    · next e one =>
      have ok : Args (Operand f pt.pos m) e := by
        obtain ⟨mem, expr⟩ := List.mem_filter.1
          (show e ∈ s.kids.filter (·.prod == "expr") by rw [one]; exact List.mem_cons_self)
        exact child_args reads hf hs back (by rw [is]; decide) mem (eq_of_beq expr)
      split
      · next transfer =>
        split
        · exact hReturningCall _ _ _ (tail_args ok transfer) (transfer_leaves reads hf formal _)
        · exact edges_nil
      · exact edges_nil
    · exact edges_nil
  -- Tests, including tests returning a value to a binding.
  · have back := row.other (by rw [dispatched]; decide)
    split
    · next found =>
      have args := condition_args reads hf hs back dispatched found
      split
      · next called =>
        have ok := declared_args args called
        split
        · exact hCall _ _ _ _ hAgain ok .nil
        · exact edges_append (hCall _ _ _ _ (hOn _ _) ok (walks_one trivial))
            (hCall _ _ _ _ (hOn _ _) ok (walks_one trivial))
      · split
        · next made => exact hBranches _ _ (expr_walks I args made)
        · exact edges_nil
    · exact edges_nil
  · have back := row.other (by rw [dispatched]; decide)
    have named : ∀ (k : Nat) (t : String), nm s!"arm {k} {t}" = s!"{pt.pos}.{0} {s!"arm {k} {t}"}" := by
      intro k t
      simp only [nm, at_]
    have heldOK : Formed.Gives (some (Matched.value (σ := σ) held (nm0 "result"))) (MatchOK (sourceFixes prm src sp f)) :=
      fun _ eq => by cases eq; exact value_ok reads hf formal _ _
    split
    · next c found =>
      have input := dispatch reads hf hs back row.names dispatched found
      split
      · next dc called =>
        have ok := declared_args input.args called
        split
        · exact hCall _ _ _ _ hAgain ok .nil
        · have fit := arm_fit reads hf hs back row.direct dispatched (A := [])
            (opt := some (Matched.value (σ := σ) held (nm0 "result"))) (N := fun (k : Nat) t => nm s!"arm {k} {t}")
            fun c' p expr through => by
              cases found.symm.trans expr
              rw [called_through called] at through
              cases through
          refine edges_flat fun ⟨⟨steps, est⟩, k⟩ hx => ?_
          obtain ⟨arm, locals⟩ := hSteps [] _ _ _ _ (RootTypes.mem_index hx)
          exact hWith _ _ _ _ _ locals (hOn _ _) ok (arm_walks .nil heldOK fit .nil arm)
      · split
        · next acts v made =>
          have w := expr_walks I input.read made
          refine hArms _ _ _ _ (arm_fit reads hf hs back row.direct dispatched fun c' p expr through => ?_)
            (matched_ok I input (value_ok reads hf formal pt.pos v)) (w.take _) w.after
          cases found.symm.trans expr
          have place := (RootTypes.back_dispatch reads hf hs back dispatched expr through).1
          have most : ∀ keep : Act σ → Bool,
              acts.length - 1 ≤ acts.length - ((acts.drop (acts.length - 1)).filter keep).length := fun keep =>
            Nat.sub_le_sub_left (Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_drop]; omega)) _
          exact ⟨named, fun scope S off => matched_spot scope through place S off made (most _),
            fun b steps scope from_ inside => matched_run through place from_ inside (by rw [scope]; rfl) made (most _)⟩
        · exact edges_nil
    · exact edges_nil
  · have back := row.other (by rw [dispatched]; decide)
    obtain ⟨c, dc, found, called⟩ := held1 at_ dispatched
    have fit := arm_fit reads hf hs back row.direct dispatched (A := [])
      (opt := some (Matched.value (σ := σ) held (nm0 "result"))) (N := fun (k : Nat) t => nm s!"arm {k} {t}")
      fun c' p expr through => by
        cases found.symm.trans expr
        rw [called_through called] at through
        cases through
    refine hArms _ _ _ _ fit ?_ .nil .nil
    intro _ eq
    cases eq
    exact value_ok reads hf formal _ _
  -- Endpoints and binder of a counted loop, then the update.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have back := row.other (by rw [dispatched]; decide)
    split
    · next fb x found one =>
      split
      · next lo hi two =>
        have lower := counted_atom reads hf hs back is found (a := lo) (by rw [two]; simp)
        have upper := counted_atom reads hf hs back is found (a := hi) (by rw [two]; simp)
        split
        · next las l uas u h1 h2 =>
          have w := (evaluations I fuel).atom _ _ lower (las, l) h1
          have v := (evaluations I fuel).atom _ _ upper (uas, u) h2
          exact hEdge _ _ _ _ (literal_site 2 (by decide)) ((w.append v).append
            (.calm (held_clear reads hf (y := "#lower") _ (by decide))
              (.calm (held_clear reads hf (y := "#upper") _ (by decide))
                (walks_one (counted_clear reads hf hs back is one)))))
        · exact edges_nil
      · exact edges_nil
    · exact edges_nil
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have back := row.other (by rw [dispatched]; decide)
    split
    · next one _ =>
      exact hEdge _ _ _ _ (literal_site 2 (by decide))
        (.calm trivial (.calm trivial (.calm trivial (walks_one ⟨counted_clear reads hf hs back is one,
          fun y => RootTypes.binder_no_referent _ y _, fun e => nomatch e⟩))))
    · exact edges_nil
  -- Handles use the outer scope. The guard sees the freshly bound states.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have original := row.prod.symm.trans is
    rcases row.direct with ⟨rfl, rfl⟩ | ⟨e, mem, _⟩
    · split
      · next b bs handles binds gs dest _ read made given entered =>
        have w := atomic_handles reads hf hs original read
        simp only [tag, nm, at_] at made
        have v := atomic_binds reads hf formal hs original _ made (fun _ h => h)
        refine hEdge _ _ _ _ (by rw [← entered]; exact enter_site) ((w.append v).append ?_)
        simp only [guard] at given
        split at given
        · next guard_ =>
          obtain ⟨⟨_, _⟩, expr, eq⟩ := Option.map_eq_some_iff.1 given
          cases eq
          exact (atomic_guard reads hf hs original guard_ expr).append (walks_one trivial)
        · cases given
          exact .nil
      · exact edges_nil
    · rw [rowExprs, original] at mem
      cases mem

end Kernel.DescribeProof.KnownReferents
