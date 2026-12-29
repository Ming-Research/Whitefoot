import Whitefoot.DescribeProof.CalleeEnds.Delivery

/-!
# The first row of a return (part L8, #2189)

The row either finishes here or continues through the statement's
remaining phases. The computation that supplies the result is the same
in both cases. The second row of a partial move uses this row too, with
the held values in scope.
-/

namespace Kernel.DescribeProof.CalleeEnds

open RootTypes StateProof.Extend FormsProof LedAlike

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pt : SourcePt} {s0 s : Tree} {m : PartMove}
  {rd : ActReads σ} {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
  {st : State σ} {ty : σ.Ty} {prior : SValuation → Prop} {ex : SymExit}

theorem deliveries_nil : Deliveries st prior s ex ty [] := fun _ h => by cases h

theorem deliveries_end {k : Nat} {acts : List (Act σ)} {call : Option (SymCall σ)}
    {value : Option SymExit} (h : Delivers st prior ex ty acts call) :
    Deliveries st prior s ex ty (value.toList.map fun x =>
      { src := pt, k, dst := pt, passed := [], acts, call, exit := some x }) := by
  intro e he _
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, h⟩

theorem deliveries_flat {α : Type} {l : List α} {g : α → List (SymEdge σ)}
    (each : ∀ x ∈ l, Deliveries st prior s ex ty (g x)) :
    Deliveries st prior s ex ty (l.flatMap g) := by
  intro e he
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 he
  exact each x hx e mem

theorem supplies_pack (kind : s.prod = "return_stmt") (many : ∀ t, s.kids.filter (·.prod == "expr") ≠ [t])
    (record : statementExit prm sp src f pt.pos s = some ex)
    (result : (sp.declared f.name).map (·.resultTy) = some ty)
    (laws : StateLaws σ) (wf : WF st) {fs : List (SStep × String)} :
    Supplies st prior ex ty (((sp.declared f.name).map (·.resultTy)).toList.map fun t =>
      .construct (exitName pt.pos "values") 0 fs t) := by
  intro rest a b out formed taken
  refine packed_exit kind many record result laws wf formed taken (fs := fs) ?_
  rw [result]
  exact List.mem_append_left _ List.mem_cons_self

set_option maxHeartbeats 1600000 in
theorem return_row (reads : StateReading src prm sp bound) (laws : StateLaws σ) (counts : CountsFit σ)
    (hf : f ∈ src.fns) (map : MapRead prm sp src f rootTy pageTy) (here : pt.pos ∈ fnPositions f)
    (stands : stmtAt f.body pt.pos = some s0) (back : Back s0 m s)
    (walk : WalkReads prm sp src f pt.pos m rd) (wf : WF st) (roots : Rooted rd (nameTy sp f pt.pos m rootTy) st)
    (kind : s.prod = "return_stmt") (zero : pt.phase = 0)
    (record : statementExit prm sp src f pt.pos s = some ex)
    (result : (sp.declared f.name).map (·.resultTy) = some ty) (fuel : Nat) :
    Deliveries st prior s ex ty (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  have ret : ∀ acts, Supplies st prior ex ty acts → Deliveries st prior s ex ty (returning 0 acts) := by
    intro acts supply
    simp only [returning]
    split
    · apply deliveries_end
      exact supply
    · apply deliveries_flat
      intro x hx
      simp only [returned, List.mem_map] at hx
      obtain ⟨p, _, rfl⟩ := hx
      apply deliveries_mk stands
      exact supply.append _
  have dispatch : (testKind? s).getD s.prod = "return_stmt" := by
    simp [testKind?, valueForm?, kind]
  have name : nm = exitName pt.pos := by
    funext label
    simp only [nm, zero, exitName]
    change toString pt.pos ++ "." ++ toString (0 : Nat) ++ " " ++ label = toString pt.pos ++ ".0 " ++ label
    apply congrArg (fun stem : String => stem ++ label)
    rw [String.append_assoc, String.append_assoc]
    rfl
  rw [ite_eq_right (show ¬ leavePhase 0 ≤ pt.phase by rw [zero]; decide), dispatch, zero]
  dsimp only
  split
  all_goals first
    | exact deliveries_nil
    | (rename_i eq; exact absurd eq (by decide))
    | (rename_i eq _; exact absurd eq (by decide))
    | skip
  split
  · next e one =>
    have row : RowReads prm sp src f pt.pos m True rd := ⟨walk.exprs, walk.atoms, fun _ => walk⟩
    obtain ⟨mem, ev⟩ := return_evals reads laws hf map here stands back row kind one result
    split
    · next dc decl =>
      have call : ∀ p after, Deliveries st prior s ex ty (callEdge 0 (some ((pt.pos, p), [])) dc after) := by
        intro p after
        simp only [callEdge, callEdgeWith]
        split
        · next acts info made =>
          apply deliveries_mk stands
          exact Or.inl (forwarded kind one record ev decl made)
        · exact deliveries_nil
      split
      · exact call 1 []
      · simp only [returningCall]
        split
        · split
          · next acts info made =>
            apply deliveries_end
            exact Or.inl (forwarded kind one record ev decl made)
          · exact deliveries_nil
        · apply deliveries_flat
          intro x hx
          simp only [returned, List.mem_map] at hx
          obtain ⟨p, _, rfl⟩ := hx
          exact call p _
    · next object =>
      simp only [objectEdge]
      split
      · split
        · next acts v t atom read =>
          have same := Option.some.inj (read.symm.trans ev.reads)
          subst t
          intro edge' he need
          obtain ⟨base, hb, rfl⟩ := List.mem_map.1 he
          refine deliveries_mk (st := st) (prior := prior) (s := s) (ex := ex) (ty := ty) stands ?_ base hb need
          apply object_supplies kind one record (by rw [object]; rfl) laws wf
          exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        · exact deliveries_nil
      · exact deliveries_nil
    · next plain ordinary =>
      split
      · next acts v eval =>
        rw [name] at eval
        apply ret
        intro rest a b out formed run
        exact expression_exit reads laws counts hf map kind one record plain ordinary walk mem ev.reads wf roots
          eval formed run
      · exact deliveries_nil
  · next many =>
    split
    · apply ret
      rw [name]
      intro rest a b out formed run
      refine packed_exit kind (fun t eq => many t eq) record result laws wf formed run ?_
      apply List.mem_append_left
      apply List.mem_append_right
      simp only [resultTy, result, Option.toList_some, List.map_cons, List.map_nil]
      exact List.mem_cons_self
    · exact deliveries_nil

end Kernel.DescribeProof.CalleeEnds
