module

public import Whitefoot.DescribeProof.LedAtomic

/-!
# Offset sources on statement edges (#2191)

Account for calls, returns and the acts that follow a result separately.
The match case uses the type of the scrutinee only when the arm takes
a payload and the row evaluates the scrutinee itself.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof DescribeProof.KnownReferents

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {pt : SourcePt}
  {k : Nat} {acts after : List (Act σ)} {info : CallInfo σ} {applies : Option String} {exit : Option SymExit}

theorem started_sources {xs : List (SymEdge σ)} {x : List (Act σ) × CallInfo σ}
    (w : PathSources f x.1) (h : EdgesSources f xs) : EdgesSources f (xs.map ({ · with start := some x })) := by
  intro e he
  obtain ⟨e, member, rfl⟩ := List.mem_map.1 he
  refine ⟨(h e member).acts, (h e member).after, fun y eq => ?_⟩
  cases eq
  exact w

theorem end_sources (w : PathSources f acts) : EdgesSources f (exit.toList.map fun x =>
    ({ src := pt, k, dst := pt, passed := [], acts, call := none, exit := some x } : SymEdge σ)) := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
  exact ⟨w, (fun _ eq => nomatch eq), fun _ eq => nomatch eq⟩

theorem end_call_sources (w : PathSources f acts) (u : PathSources f after) :
    EdgesSources f (exit.toList.map fun x =>
      ({ src := pt, k, dst := pt, passed := [], acts, call := some { info, after, applies }, exit := some x } : SymEdge σ)) := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
  refine ⟨w, fun _ eq => ?_, fun _ eq => nomatch eq⟩
  cases eq
  exact u

set_option maxHeartbeats 4000000 in
theorem statement_sources (reads : StateReading src prm sp consts) (laws : StateLaws σ) (hf : f ∈ src.fns)
    {s0 s : Tree} {m : PartMove} {rd : ActReads σ} (hs : stmtAt f.body pt.pos = some s0)
    (row : RowSource prm sp src f pt.pos m rd s0 s) (source : EvaluationSources f rd)
    (types : pt.phase = 0 → ∃ B, RootTypes.RowTypes prm sp src f pt.pos True rd B s) (fuel : Nat) :
    EdgesSources f (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  have hEdge : ∀ (k : Nat) q acts owns, PathSources f acts → EdgesSources f (edge k q acts none owns) :=
    fun _ _ _ _ w => edge_sources w
  have hWith : ∀ est (k : Nat) q (dc : DeclaredCall σ) after, PathSources f after →
      EdgesSources f (callEdgeWith est k q dc after) := by
    intro est k q dc after w
    simp only [callEdgeWith]
    split
    · next made => exact call_edge_sources (call_sources source made) w
    · exact .nil
  have hCall : ∀ (k : Nat) q (dc : DeclaredCall σ) after, PathSources f after →
      EdgesSources f (callEdge k q dc after) := hWith []
  have hBranches : ∀ acts c, PathSources f acts → EdgesSources f (branches acts c) := by
    intro acts c w
    exact EdgesSources.append (hEdge _ _ _ _ (w.append (.short (fun _ _ h => by cases h))))
      (hEdge _ _ _ _ (w.append (.short (fun _ _ h => by cases h))))
  have hSteps : ∀ after v opt steps est, (steps, est) ∈ armSteps after v opt →
      RootTypes.ArmStep s pt.pos v opt after steps := by
    intro after v opt steps est mem
    exact (RootTypes.arm_steps (x := (steps, est)) (pattern := armPattern)
      (A := fun k => nm s!"arm {k}") (N := fun k t => nm s!"arm {k} {t}") mem).1
  have hArms : ∀ acts after v opt, (∀ steps, RootTypes.ArmStep s pt.pos v opt after steps →
      PathSources f (acts ++ steps)) → EdgesSources f (armEdges acts after v opt) := by
    intro acts after v opt w
    simp only [armEdges]
    refine flat_edges fun ⟨⟨steps, est⟩, k⟩ hx => ?_
    exact edge_sources (w steps (hSteps _ _ _ _ _ (RootTypes.mem_index hx)))
  have hValue : ∀ steps, RootTypes.ArmStep s pt.pos (nm0 "result")
      (some (Kernel.Matched.value (σ := σ) held (nm0 "result"))) [] steps → PathSources f steps := by
    intro steps arm
    exact arm_sources (pre := []) .nil (fun _ eq => by cases eq; exact value_sources _ _ _) arm
  have hReturn : ∀ q rest, (q, rest) ∈ returned → PathSources f rest := by
    intro q rest hx
    obtain ⟨p, _, eq⟩ := List.mem_map.1 hx
    cases eq
    split
    · apply PathSources.all_short
      intro a mem r path place
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      cases place
      exact ⟨rfl, rfl⟩
    · exact .nil
  have hReturning : ∀ (k : Nat) acts, PathSources f acts → EdgesSources f (returning k acts) := by
    intro k acts w
    simp only [returning]
    split
    · exact end_sources w
    · exact flat_edges fun ⟨q, rest⟩ hx => hEdge _ _ _ _ (w.append (hReturn q rest hx))
  have hReturningCall : ∀ (k : Nat) (dc : DeclaredCall σ) after, PathSources f after →
      EdgesSources f (returningCall k dc after) := by
    intro k dc after w
    simp only [returningCall]
    split
    · split
      · next made => exact end_call_sources (call_sources source made) w
      · exact .nil
    · exact flat_edges fun ⟨q, rest⟩ hx => hCall _ _ _ _ (w.append (hReturn q rest hx))
  have hObject : ∀ q e name holder after, PathSources f after →
      EdgesSources f (objectEdge q e name holder after) := by
    intro q e name holder after w
    simp only [objectEdge]
    split
    · split
      · next acts v ty made _ =>
        have a := (evaluated source fuel).atom _ _ (acts, v) made
        exact object_sources _ (hEdge _ _ _ _ ((a.append (.short (fun _ _ h => by cases h))).append w))
      · exact .nil
    · exact .nil
  have hStart : ∀ q e, EdgesSources f (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · next acts info made =>
      have w := start_sources source made
      exact started_sources (x := (acts, info)) w (hEdge _ _ _ _ w)
    · exact .nil
  have hFailed : ∀ v, PathSources f (failed v) := by
    intro v
    simp only [failed]
    refine .prepend (fun _ _ h => by cases h) ?_
    cases failure with
    | none => exact .nil
    | some pair =>
      cases pair
      refine .prepend (fun _ _ h => by cases h) ?_
      exact (PathSources.local_read _ _ _ _).append
        (.prepend (fun _ _ h => by cases h) (.short (fun _ _ h => by cases h)))
  have hSucceeded : ∀ v, PathSources f (succeeded v) := by
    intro v
    refine sources_flat fun x _ => .prepend (fun _ _ h => by cases h) (.prepend (fun _ _ h => by cases h) ?_)
    exact (PathSources.local_read _ _ _ _).append
      (.prepend (fun _ _ h => by cases h) (.short (fun _ _ h => by cases h)))
  have hApart : ∀ es, apart = some es → EdgesSources f es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      split
      · next acts q made =>
        split
        · next value bs es read hbs hes =>
          refine hEdge _ _ _ _ (fields_sources source made read hbs ?_)
          split at hes
          · cases hes; exact .nil
          · split at hes
            · split at hes
              · cases hes; exact .short (fun _ _ h => by cases h; exact ⟨rfl, rfl⟩)
              · cases hes
            · cases hes
        · exact .nil
      · exact .nil
    · cases h
  have hListed : ∀ acts, listed = some acts → PathSources f acts := by
    intro acts made
    simp only [listed] at made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, made⟩ := RootTypes.guarded made
    cases made
    refine .prepend (fun _ _ h => by cases h) (PathSources.append (sources_flat ?_) (.short (fun _ _ h => by cases h)))
    exact fun ⟨_, _⟩ _ => (PathSources.local_read _ _ _ _).append (.short (fun _ _ h => by cases h))
  have hEnd : EdgesSources f (ending 0 [] none) := end_sources .nil
  have hPacked : ∀ n vs, PathSources f (resultTy.toList.map fun ty =>
      Act.construct (σ := σ) n 0 vs ty) := by
    intro n vs
    apply PathSources.all_short
    intro a ha _ _ h
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    cases h
  clear_value onEdge ending returning returningCall returned site apart listed armSteps armEdges
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ .nil
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  all_goals try
    (with_reducible repeat' first
      | exact EdgesSources.nil
      | exact hEnd
      | exact hReturning _ _ .nil
      | exact hReturning _ _ (hPacked _ _)
      | exact hBranches _ _ .nil
      | exact hEdge _ _ _ _ .nil
      | exact hEdge _ _ _ _ (.short (fun _ _ h => by with_unfolding_all cases h))
      | (refine EdgesSources.append ?_ ?_)
      | split
      | (dsimp only)
     done)
  · split
    · dsimp only
      split
      · exact call_edge_sources .nil (.short (fun _ _ h => by cases h))
      · exact .nil
    · exact .nil
  · split
    · exact hEdge _ _ _ _ (leaves_sources _ _)
    · exact .nil
  · split
    · exact hEdge _ _ _ _ (leaves_sources _ _)
    · exact .nil
  -- Destructuring, tuples, propagation and ordinary initialization.
  · split
    · exact hApart _ rfl
    · split
      · split
        · split
          · exact hCall _ _ _ _ (hListed _ rfl)
          · exact hCall _ _ _ _ .nil
          · exact .nil
        · exact .nil
      · split
        · split
          · split
            · exact hCall _ _ _ _ .nil
            · exact EdgesSources.append (hCall _ _ _ _ (hSucceeded _)) (hReturningCall _ _ _ (hFailed _))
          · split
            · next made =>
              have w := expr_sources source made
              exact EdgesSources.append (hEdge _ _ _ _ (w.append (hSucceeded _)))
                (hReturning _ _ (w.append (hFailed _)))
            · exact .nil
        · split
          · dsimp only
            split
            · exact hCall _ _ _ _ (.short (fun _ _ h => by cases h))
            · exact hStart _ _
            · exact hObject _ _ _ _ _ (.short (fun _ _ h => by cases h))
            · split
              · next made => exact hEdge _ _ _ _ ((expr_sources source made).append (.short (fun _ _ h => by cases h)))
              · exact .nil
          · exact .nil
  · split
    · exact EdgesSources.append (hEdge _ _ _ _ (hSucceeded _)) (hReturning _ _ (hFailed _))
    · split
      · split
        · split
          · exact hEdge _ _ _ _ (hListed _ rfl)
          · exact .nil
          · exact hEdge _ _ _ _ .nil
        · exact hEdge _ _ _ _ .nil
      · exact hEdge _ _ _ _ .nil
  · split
    · dsimp only
      split
      · exact hCall _ _ _ _ (.short (fun _ _ h => by cases h))
      · exact hObject _ _ _ _ _ (.short (fun _ _ h => by cases h))
      · split
        · next made => exact hEdge _ _ _ _ ((expr_sources source made).append (.short (fun _ _ h => by cases h)))
        · exact .nil
    · exact .nil
  -- Assignment can postpone its entire destination until the return.
  · split
    · split
      · split
        · next made =>
          obtain ⟨w, put⟩ := update_sources source made
          exact call_edge_sources w put
        · exact .nil
      · split
        · exact hCall _ _ _ _ .nil
        · split
          · next made => exact hCall _ _ _ _ (target_sources source made)
          · exact .nil
      · split
        · exact hObject _ _ _ _ _ .nil
        · split
          · next made =>
            split
            · next written => exact hEdge _ _ _ _ ((expr_sources source made).append (target_sources source written))
            · exact .nil
          · exact .nil
    · exact .nil
  · split
    · exact hEdge _ _ _ _ .nil
    · split
      · split
        · next made => exact hEdge _ _ _ _ (target_sources source made)
        · exact .nil
      · exact .nil
  · split
    · split
      · exact hCall _ _ _ _ .nil
      · exact hStart _ _
      · split
        · exact hObject _ _ _ _ _ .nil
        · split
          · next made => exact hEdge _ _ _ _ (expr_sources source made)
          · exact .nil
    · exact .nil
  · split
    · split
      · split
        · exact .nil
        · split
          · exact hEdge _ _ _ _ .nil
          · exact hReturningCall _ _ _ .nil
      · split
        · split
          · exact hCall _ _ _ _ .nil
          · exact hReturningCall _ _ _ .nil
        · exact hObject _ _ _ _ _ .nil
        · split
          · next made => exact hReturning _ _ (expr_sources source made)
          · exact .nil
    · split
      · next parts made =>
        dsimp only
        refine hReturning _ _ (PathSources.append (sources_flat ?_) (hPacked _ _))
        exact Formed.gives_mapM (P := fun x : List (Act σ) × String => PathSources f x.1) _
          (fun ⟨_, _⟩ _ ⟨_, _⟩ h => expr_sources source h) parts made
      · exact .nil
  · split
    · split
      · split
        · exact hReturningCall _ _ _ (by unfold heldAtTransfer; exact leaves_sources _ _)
        · exact .nil
      · exact .nil
    · exact .nil
  -- Conditions, scrutinees and payloads.
  · split
    · split
      · split
        · exact hCall _ _ _ _ .nil
        · exact EdgesSources.append (hCall _ _ _ _ (.short (fun _ _ h => by cases h)))
            (hCall _ _ _ _ (.short (fun _ _ h => by cases h)))
      · split
        · next made => exact hBranches _ _ (expr_sources source made)
        · exact .nil
    · exact .nil
  · split
    · next c found =>
      split
      · split
        · exact hCall _ _ _ _ .nil
        · refine flat_edges fun ⟨⟨steps, est⟩, k⟩ hx => ?_
          exact hWith _ _ _ _ _ (hValue _ (hSteps _ _ _ _ _ (RootTypes.mem_index hx)))
      · split
        · next acts v made =>
          obtain ⟨B, typed⟩ := types at_
          refine hArms _ _ _ _ fun steps arm => ?_
          exact evaluated_arm_sources source made laws typed trivial dispatched found rfl arm
        · exact .nil
    · exact .nil
  · exact hArms _ _ _ _ hValue
  -- Loop endpoints and update.
  · split
    · split
      · split
        · next las l uas u h1 h2 =>
          have w := (evaluated source fuel).atom _ _ (las, l) h1
          have v := (evaluated source fuel).atom _ _ (uas, u) h2
          exact hEdge _ _ _ _ ((w.append v).append
            (.prepend (fun _ _ h => by cases h) (.prepend (fun _ _ h => by cases h) (.short (fun _ _ h => by cases h)))))
        · exact .nil
      · exact .nil
    · exact .nil
  · split
    · exact hEdge _ _ _ _ (PathSources.append (as := [_]) (PathSources.local_read _ _ _ _)
        (.prepend (fun _ _ h => by cases h) (.prepend (fun _ _ h => by cases h) (.short (fun _ _ h => by cases h; exact ⟨rfl, rfl⟩)))))
    · exact .nil
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    have original := row.prod.symm.trans is
    rcases row.direct with ⟨rfl, rfl⟩ | ⟨e, mem, _⟩
    · split
      · next b bs handles binds gs dest bound read made given _ =>
        have states := state_sources (f := f) _ _ made (by
          rintro ⟨t, i⟩ ht y param eq
          have binding := RootTypes.bound_target (zipped_mem ht)
          exact RootTypes.param_binder reads hf param _ _ (eq.symm.trans binding.2))
        refine hEdge _ _ _ _ (((handle_sources source _ _ read).append states).append ?_)
        simp only [guard] at given
        split at given
        · obtain ⟨⟨_, _⟩, expr, eq⟩ := Option.map_eq_some_iff.1 given
          cases eq
          exact (expr_sources (guard_sources reads hf (pt := pt) at_ hs original bound) expr).append (.short (fun _ _ h => by cases h))
        · cases given
          exact .nil
      · exact .nil
    · rw [rowExprs, original] at mem
      cases mem

end Kernel.LedAlike
