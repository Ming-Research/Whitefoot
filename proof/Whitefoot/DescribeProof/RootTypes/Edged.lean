module

public import Whitefoot.DescribeProof.RootTypes.Stmt

/-!
# Each edge of a statement's row gives its roots their types (#2031)

`stmtEdges_good` goes through the edges of a statement's row (`stmtEdges`), by
the statement's kind and the point's phase. Most of their acts make no root.
The rest bind a name, a payload, a part or a reference, whose types `RowAt`
gives, or fill a root of the machine's own.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open _root_.Kernel.DescribeProof.Formed (Rootless rootless_append rootless_nil rootless_cons rootless_one rootless_flat
  Plain plain_append plain_nil plain_cons place_rootless atom_rootless target_rootless expr_rootless testKind_cases)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {P : Prop} {rd : ActReads σ}
  {B : String → Option σ.Ty} {W : String → σ.Ty → Prop} {s : Tree} {st : State σ} {pt : SourcePt}

theorem mem_index {α : Type} {l : List α} {x : α} {k : Nat} (h : (x, k) ∈ l.zipIdx) : x ∈ l :=
  List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h)

theorem parts_rootless {fuel : Nat} {N : Nat → String} {es : List Tree} {parts : List (List (Act σ) × String)}
    (h : (es.zipIdx.mapM fun (e, i) => exprActs prm sp src rd σ.truth fuel (N i) e) = some parts) :
    Rootless (parts.flatMap (·.1)) := by
  refine rootless_flat fun x hx => ?_
  exact Formed.gives_mapM (P := fun x : List (Act σ) × String => Rootless x.1) _
    (fun ⟨_, _⟩ _ ⟨_, _⟩ e => expr_rootless e) parts h x hx

/-- The releases before a transfer give no root a type. -/
theorem held_silent (f : SourceFn) (pos : SPos) : Silent (σ := σ) (heldAtTransfer f pos) := by
  intro a mem st r ty gives
  unfold heldAtTransfer at mem
  obtain ⟨⟨_, root⟩, _, rfl⟩ := List.mem_map.1 mem
  exact gives

set_option maxHeartbeats 4000000 in
theorem stmtEdges_good (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns) (fuel : Nat)
    (X : RowAt prm sp src f pt P rd B W s st) :
    AllGood (Clean prm sp src f) st (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  have hEdge : ∀ (k : Nat) q acts owns, Good (Passes q) (Clean prm sp src f) st acts →
      AllGood (Clean prm sp src f) st (edge k q acts none owns) := fun _ _ _ _ h => made_good h
  have hQuiet : ∀ (k : Nat) q acts owns, Rootless acts → AllGood (Clean prm sp src f) st (edge k q acts none owns) :=
    fun _ _ _ _ h => made_good (good_rootless h)
  have hUpdate : ∀ (k : Nat) q dc param place acts info put owns,
      updateActs rd fuel dc param place nm (nm0 "result") (nm0 "call") (nm "written") = some (acts, info, put) →
      AllGood (Clean prm sp src f) st (edge k q acts (some { info, after := [put] }) owns) := by
    intro k q dc param place acts info put owns h
    obtain ⟨quiet, still⟩ := update_rootless h
    exact call_good quiet fun _ _ => good_rootless (rootless_one still)
  have hJoin : ∀ (k : Nat) q info after owns, (∀ t, WF t → valueTy t info.result = some info.resultTy →
      Good (Passes q) (Clean prm sp src f) t after) →
      AllGood (Clean prm sp src f) st (edge k q [] (some { info, after }) owns) := by
    intro k q info after owns h
    refine call_good rootless_nil fun hf hi => ?_
    obtain ⟨w', val⟩ := called_value laws X.wf rootless_nil hf hi
    exact h _ w' val
  have hWith : ∀ est (k : Nat) q dc after, (∀ t, WF t → valueTy t (nm0 "result") = some dc.decl.resultTy →
      Good (Passes q) (Clean prm sp src f) t after) →
      AllGood (Clean prm sp src f) st (callEdgeWith est k q dc after) := by
    intro est k q dc after h
    simp only [callEdgeWith]
    split
    · next made => exact named_good laws X.wf made h
    · exact good_nil
  have hCall : ∀ (k : Nat) q dc after, (∀ t, WF t → valueTy t (nm0 "result") = some dc.decl.resultTy →
      Good (Passes q) (Clean prm sp src f) t after) →
      AllGood (Clean prm sp src f) st (callEdge k q dc after) := fun k q dc after h => hWith [] k q dc after h
  have hCallQuiet : ∀ (k : Nat) q dc after, Rootless after →
      AllGood (Clean prm sp src f) st (callEdge k q dc after) :=
    fun k q dc after h => hCall k q dc after fun _ _ _ => good_rootless h
  have hBranches : ∀ acts c, Rootless acts → AllGood (Clean prm sp src f) st (branches acts c) := by
    intro acts c h
    exact good_both (hQuiet _ _ _ _ (rootless_append h (rootless_one rfl)))
      (hQuiet _ _ _ _ (rootless_append h (rootless_one rfl)))
  have hSteps : ∀ after v m steps est, (steps, est) ∈ armSteps after v m → ArmStep s pt.pos v m after steps :=
    fun after v m steps est mem => (arm_steps (x := (steps, est)) (pattern := armPattern) (A := fun k => nm s!"arm {k}")
      (N := fun k tag => nm s!"arm {k} {tag}") mem).1
  have hArms : ∀ acts after v m, (∀ steps, ArmStep s pt.pos v m after steps → ∀ p,
      Good p (Clean prm sp src f) st (acts ++ steps)) →
      AllGood (Clean prm sp src f) st (armEdges acts after v m) := by
    intro acts after v m h
    simp only [armEdges]
    refine good_flat fun ⟨⟨steps, est⟩, k⟩ hx => ?_
    have mem := mem_index hx
    exact made_good (h steps (hSteps _ _ _ _ _ mem) _)
  have hEnding : ∀ (k : Nat) acts, Good False (Clean prm sp src f) st acts →
      AllGood (Clean prm sp src f) st (ending k acts none) := fun _ _ h => ending_good h
  have hReturning : ∀ (k : Nat) acts, Good False (Clean prm sp src f) st acts →
      AllGood (Clean prm sp src f) st (returning k acts) := by
    intro k acts h
    simp only [returning]
    split
    · exact hEnding _ _ h
    · refine good_flat fun ⟨q, rest⟩ hx => ?_
      simp only [returned, List.mem_map] at hx
      obtain ⟨p, _, made⟩ := hx
      cases made
      refine hEdge _ _ _ _ ((h.more ?_).mono no_passes)
      split
      · exact list_rootless fun _ => rfl
      · exact rootless_nil
  have hReturningQuiet : ∀ (k : Nat) acts, Rootless acts → AllGood (Clean prm sp src f) st (returning k acts) :=
    fun k acts h => hReturning k acts (good_rootless h)
  have hReturningCall : ∀ (k : Nat) dc after, (∀ t, AllWanted (Clean prm sp src f) t after) →
      AllGood (Clean prm sp src f) st (returningCall k dc after) := by
    intro k dc after h
    simp only [returningCall]
    split
    · split
      · next made => exact ending_call (info_rootless (fun _ _ ⟨_, _⟩ e => atom_rootless e) made) h
      · exact good_nil
    · refine good_flat fun ⟨q, rest⟩ hx => ?_
      simp only [returned, List.mem_map] at hx
      obtain ⟨p, _, made⟩ := hx
      cases made
      refine hCall _ _ _ _ fun t _ _ => Good.mono (Good.more (good_still fun _ => h t) ?_) no_passes
      split
      · exact list_rootless fun _ => rfl
      · exact rootless_nil
  have hObject : ∀ q e name holder after, (∀ acts ty, Rootless acts →
      Good (Passes q) (Clean prm sp src f) st (acts ++ [.own name ty] ++ after) ∨ rd.exprTy e ≠ some ty) →
      AllGood (Clean prm sp src f) st (objectEdge q e name holder after) := by
    intro q e name holder after h
    simp only [objectEdge]
    split
    · split
      · next made ty =>
        rcases h _ _ (atom_rootless made) with g | no
        · exact object_good _ (hEdge _ _ _ _ g)
        · exact absurd ty no
      · exact good_nil
    · exact good_nil
  have hObjectQuiet : ∀ q e name holder, AllGood (Clean prm sp src f) st (objectEdge q e name holder []) :=
    fun q e name holder => hObject q e name holder [] fun _ _ quiet =>
      .inl (good_rootless (rootless_append (rootless_append quiet (rootless_one rfl)) rootless_nil))
  have hStart : ∀ q e, AllGood (Clean prm sp src f) st (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · next made =>
      obtain ⟨_, quiet, _⟩ := start_decl made
      exact start_good quiet (hQuiet _ _ _ _ quiet)
    · exact good_nil
  -- A binding of what an expression the statement evaluates gives.
  have hBinds : ∀ (now : P) (e : Tree) (ty : σ.Ty) (root : String), Evals prm sp src f.name P rd B e ty →
      Bound prm sp src f root ty → ∀ x ver,
      (∀ dc, declaredCall? prm sp src f.name e = some dc → ∀ (k : Nat) q,
        AllGood (Clean prm sp src f) st (callEdge k q dc [Act.declare x root (nm0 "result") ver])) ∧
      (∀ q name holder, AllGood (Clean prm sp src f) st (objectEdge q e name holder [Act.declare x root name ver])) ∧
      ∀ name acts v, exprActs prm sp src rd σ.truth fuel name e = some (acts, v) → ∀ (k : Nat) q,
        AllGood (Clean prm sp src f) st (edge k q (acts ++ [Act.declare x root v ver]) none []) := by
    intro now e ty root ev b x ver
    have c := b.clean reads hf
    refine ⟨fun dc called k q => hCall _ _ _ _ fun t _ val => named_bind (val.trans (congrArg some (ev.decl called))) c,
      fun q name holder => hObject _ _ _ _ _ fun acts ty' quiet => ?_, fun name acts v made k q => hEdge _ _ _ _ ?_⟩
    · by_cases same : rd.exprTy e = some ty'
      · cases same.symm.trans ev.reads
        refine .inl (bind_good (rootless_append quiet (rootless_one rfl)) (fun hf => ?_) c)
        obtain ⟨w1, g, e'⟩ := last_formed laws X.wf hf
        rw [e']
        exact value_own g
      · exact .inr same
    · exact bind_good (expr_rootless made) (ev.value laws now made X.wf (X.rooted now _ X.wf X.typed)) c
  have machine : ∀ w ∈ machineWords, ∀ ty, Clean prm sp src f (binderName w pt.pos) ty :=
    fun w hw ty => machine_clean reads hf hw _ ty
  have hFailed : ∀ v t, AllWanted (Clean prm sp src f) t (failed v) := by
    intro v t
    simp only [failed]
    exact failed_wanted rfl (machine _ (by decide)) _
  have hSucceeded : s.prod = "let_stmt" → ∀ e, propagated? s = some e → ∀ t acts v, WF t → Rootless acts →
      (∀ ty, Evals prm sp src f.name P rd B e ty → t.actsFormed acts = true → valueTy (t.applyAll acts) v = some ty) → ∀ p,
      Good p (Clean prm sp src f) t (acts ++ succeeded v) := by
    intro is e he t acts v w quiet val p
    obtain ⟨ty, x, u, ev, one, path, b⟩ := X.types.outcome is e he
    simp only [succeeded]
    exact succeeded_good laws w quiet one rfl (val ty ev) path (b.clean reads hf) (machine _ (by decide))
      (b.apart reads hf (by decide) _)
  have hSite : ∀ x ck chain key ss, site = some (x, ck, chain, key, ss) → spawnBinding? s = some (x, ck) := by
    intro x ck chain key ss found
    simp only [site] at found
    split at found
    · next e _ =>
      cases found
      exact e
    · cases found
  have hApart : s.prod = "let_stmt" → P → ∀ es, apart = some es → AllGood (Clean prm sp src f) st es := by
    intro is now es h
    simp only [apart] at h
    split at h
    · next pl _ found =>
      cases h
      split
      · next acts q made =>
        split
        · next value bs es hv hbs hes =>
          refine hEdge _ _ _ _ (parts_good laws X.wf made (X.rooted now) X.typed ?_
            (Formed.reading_rootless _ _ _ hv) ?_)
          · split at hes
            · cases hes
              exact rootless_nil
            · split at hes
              · split at hes
                · cases hes
                  exact rootless_one rfl
                · cases hes
              · cases hes
          · refine Formed.gives_mapM _ (fun ⟨fld, bd⟩ hx => ?_) bs hbs
            obtain ⟨fb, hfb, kids⟩ := List.mem_filterMap.1 hx
            split at kids
            · next tf y tb hk =>
              cases kids
              obtain ⟨t, u, typed, path, b⟩ := X.types.parts is pl found fb hfb tf y tb hk
              intro l made'
              dsimp only at made'
              split at made'
              · next hr =>
                cases made'
                refine ⟨_, _, [.field tf.text], tb.text, _, _, t, u, rfl, ?_, rfl, typed now, path, b.clean reads hf⟩
                unfold PlaceAt.reading
                dsimp only
                rw [hr] <;> rfl
              · next hr ht =>
                cases made'
                refine ⟨_, _, [.field tf.text], tb.text, _, _, t, u, rfl, ?_, rfl, typed now, path, b.clean reads hf⟩
                unfold PlaceAt.reading
                dsimp only
                rw [hr, ht] <;> rfl
              · cases made'
            · cases kids
        · exact good_nil
      · exact good_nil
    · cases h
  have hListed : s.prod = "let_stmt" → (formOf s).any (·.2 == "tuple") = true → ∀ acts, listed = some acts → ∀ dc,
      ((s.kids.find? (·.prod == "call")).bind fun c => declaredCall? prm sp src f.name (.node "expr" [c])) = some dc →
      ∀ t, WF t → valueTy t (nm0 "result") = some dc.decl.resultTy → ∀ p, Good p (Clean prm sp src f) t acts := by
    intro is tuple acts made dc called t w val p
    simp only [listed] at made
    obtain ⟨c, found, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨rs, results, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, made⟩ := guarded made
    cases made
    rw [found, Option.bind_some] at called
    refine listed_good (A := fun x => nm s!"result {x}") (V := fun x => nm s!"version {x}")
      (root := fun x => binderName x pt.pos) laws w val (machine "%results" (by decide)) fun r x mem => ?_
    obtain ⟨ty, u, ev, path, b⟩ := X.types.listed is tuple c rs found results r x mem
    cases ev.decl called
    exact ⟨u, path, b.clean reads hf, b.apart reads hf (by decide) _⟩
  clear_value onEdge ending returning returningCall returned site apart listed armSteps armEdges
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hQuiet _ _ _ _ rootless_nil
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  all_goals try
    (with_reducible repeat' first
      | exact good_nil
      | exact hObjectQuiet _ _ _ _
      | exact hStart _ _
      | exact hUpdate _ _ _ _ _ _ _ _ _ (by assumption)
      | exact hEdge _ _ _ _ binder_good
      | exact hEdge _ _ _ _ (good_leaves _ _)
      | (refine hQuiet _ _ _ _ ?_)
      | (refine hBranches _ _ ?_)
      | exact hReturning _ _ ((good_rootless (toList_rootless fun _ => by with_unfolding_all rfl)).leaves _)
      | (refine hReturningQuiet _ _ ?_)
      | (refine hCallQuiet _ _ _ _ ?_)
      | (refine hReturningCall _ _ _ fun _ => silent_wanted (rootless_silent ?_))
      | (refine hEnding _ _ (good_rootless ?_))
      | (refine good_both ?_ ?_)
      | exact rootless_nil
      | exact expr_rootless (by assumption)
      | exact target_rootless (by assumption)
      | exact parts_rootless (by assumption)
      | exact toList_rootless fun _ => by with_unfolding_all rfl
      | exact rootless_one (by with_unfolding_all rfl)
      | (refine rootless_append ?_ ?_)
      | (refine rootless_cons (by with_unfolding_all rfl) ?_)
      | split
      | (dsimp only)
     done)
  -- The join of a call that ran beside the statements before it.
  · split
    · next x ck chain key ss =>
      dsimp only
      split
      · next acts info made =>
        refine hJoin _ _ _ _ _ fun t _ val => ?_
        have spawned := hSite _ _ _ _ _ rfl
        obtain ⟨is, k, tk, rest, rhs, e, kids, rfl, right, expr, call⟩ := spawn_let spawned X.self
        obtain ⟨ty, ev, b⟩ := X.types.lets is k tk rest rhs e kids right expr
        obtain ⟨_, _, ck', d', kids', called, given⟩ := start_decl made
        cases kids'
        rw [given, ev.called ck _ call called] at val
        exact named_bind val (b.clean reads hf)
      · exact good_nil
    · exact good_nil
  -- A binding.
  · have is := kind_plain dispatched (by decide) (by decide)
    have now := X.now at_
    split
    · next es => exact hApart is now es rfl
    · split
      · next tuple =>
        split
        · next dc called =>
          split
          · exact hCall _ _ _ _ fun t w val => hListed is tuple _ rfl dc called t w val _
          · exact hCallQuiet _ _ _ _ rootless_nil
          · exact good_nil
        · exact good_nil
      · split
        · next e he =>
          split
          · next dc called =>
            split
            · exact hCallQuiet _ _ _ _ rootless_nil
            · refine good_both (hCall _ _ _ _ fun t w val => ?_) (hReturningCall _ _ _ (hFailed _))
              exact hSucceeded is e he t [] _ w rootless_nil
                (fun ty ev _ => val.trans (congrArg some (ev.decl called))) _
          · split
            · next acts v made =>
              refine good_both (hEdge _ _ _ _ (hSucceeded is e he st acts v X.wf (expr_rootless made)
                (fun ty ev => ev.value laws now made X.wf (X.rooted now _ X.wf X.typed)) _)) (hReturning _ _ ?_)
              exact good_still fun _ => AllWanted.append.2
                ⟨silent_wanted (rootless_silent (expr_rootless made)), hFailed _ _⟩
            · exact good_nil
        · split
          · next k x rest e kids found =>
            obtain ⟨rhs, right, expr⟩ := Option.bind_eq_some_iff.1 found
            obtain ⟨ty, ev, b⟩ := X.types.lets is _ x _ rhs e kids right expr
            obtain ⟨onCall, onObject, onValue⟩ := hBinds now e ty _ ev b x.text (nm "version")
            dsimp only
            split
            · next called => exact onCall _ called _ _
            · exact hStart _ _
            · exact onObject _ _ _
            · split
              · next made => exact onValue _ _ _ made _ _
              · exact good_nil
          · exact good_nil
  -- A propagation or a list of results once its call has returned.
  · have is := kind_plain dispatched (by decide) (by decide)
    split
    · next some_ =>
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 some_
      obtain ⟨dc, called, _, val⟩ := (X.returned at_).outcome dispatched e he
      refine good_both (hEdge _ _ _ _ ?_) (hReturning _ _ (good_still fun _ => hFailed _ _))
      exact hSucceeded is e he st [] _ X.wf rootless_nil
        (fun ty ev _ => val.trans (congrArg some (ev.decl called))) _
    · split
      · next tuple =>
        split
        · next dc called =>
          have val := (X.returned at_).listed dispatched tuple dc called
          split
          · next way => exact hEdge _ _ _ _ (hListed is tuple _ rfl dc called st X.wf (val _ way) _)
          · exact good_nil
          · exact hQuiet _ _ _ _ rootless_nil
        · exact hQuiet _ _ _ _ rootless_nil
      · exact hQuiet _ _ _ _ rootless_nil
  -- A delivery.
  · have is := kind_plain dispatched (by decide) (by decide)
    have now := X.now at_
    split
    · next q x e init expr =>
      obtain ⟨ty, ev, b⟩ := X.types.gives is q x e init expr
      obtain ⟨onCall, onObject, onValue⟩ := hBinds now e ty _ ev b x (nm "version")
      dsimp only
      split
      · next called => exact onCall _ called _ _
      · exact onObject _ _ _
      · split
        · next made => exact onValue _ _ _ made _ _
        · exact good_nil
    · exact good_nil
  -- A return's values.
  · split
    · split
      · split
        · exact good_nil
        · split
          · exact hQuiet _ _ _ _ rootless_nil
          · exact hReturningCall _ _ _ fun _ => trivial
      · split
        · split
          · exact hCallQuiet _ _ _ _ rootless_nil
          · exact hReturningCall _ _ _ fun _ => trivial
        · exact hObjectQuiet _ _ _ _
        · split
          · next made => exact hReturningQuiet _ _ (expr_rootless made)
          · exact good_nil
    · split
      · next made =>
        dsimp only
        exact hReturningQuiet _ _ (rootless_append
          (parts_rootless (N := fun i => nm s!"value {i}") made) (toList_rootless fun _ => rfl))
      · exact good_nil
  -- A transfer that waited for a join.
  · split
    · split
      · split
        · exact hReturningCall _ _ _ fun _ => silent_wanted
            (held_silent f pt.pos)
        · exact good_nil
      · exact good_nil
    · exact good_nil
  -- A match, on what it evaluates and on the result of its call.
  · have now := X.now at_
    split
    · next c found =>
      split
      · next dc called =>
        split
        · exact hCallQuiet _ _ _ _ rootless_nil
        · refine good_flat fun ⟨⟨steps, est⟩, k⟩ hx => hWith _ _ _ _ _ fun t w val => ?_
          have mem := mem_index hx
          exact result_arm reads laws hf X.types dispatched found called w val (hSteps _ _ _ _ _ mem)
      · split
        · next acts v made =>
          exact hArms _ _ _ _ fun steps arm p => evaluated_arm reads laws hf X now dispatched found made rfl arm
        · exact good_nil
    · exact good_nil
  · obtain ⟨c, dc, found, called, val⟩ := (X.returned at_).scrutinee dispatched
    refine hArms _ _ _ _ fun steps arm p => ?_
    rw [List.nil_append]
    exact result_arm reads laws hf X.types dispatched found called X.wf val arm
  -- A counted loop's start.
  · have is := kind_plain dispatched (by decide) (by decide)
    have now := X.now at_
    split
    · next fb x found one =>
      split
      · next lo hi two =>
        split
        · next las l uas u h1 h2 =>
          obtain ⟨t, t', typed, e1, e2, b1, b2, b3⟩ := X.types.counted is fb lo hi x found two one
          exact hEdge _ _ _ _ (counted_good laws X.wf h1 h2 (X.rooted now _ X.wf X.typed) (typed now) e1 e2
            (b1.clean reads hf) (b2.clean reads hf) (b3.clean reads hf))
        · exact good_nil
      · exact good_nil
    · exact good_nil
  -- An atomic statement's start.
  · have is := kind_plain dispatched (by decide) (by decide)
    split
    · next b bs handles binds gs entry _ read made guard_ _ =>
      obtain ⟨plain, all⟩ := binds_wanted (C := Clean prm sp src f)
        (((atomicTargets s).map (·.2)).zip (atomicBindings s pt.pos)).zipIdx made
      refine hEdge _ _ _ _ (good_mid (reads_rootless _ read) plain ?_ fun _ hc => all (fun y hy => ?_) _ hc)
      · simp only [guard] at guard_
        split at guard_
        · obtain ⟨⟨_, _⟩, made, e⟩ := Option.map_eq_some_iff.1 guard_
          cases e
          exact rootless_append (expr_rootless made) (rootless_one rfl)
        · cases guard_
          exact rootless_nil
      · obtain ⟨member, at_⟩ := bound_target (mem_index (x := y.1) (k := y.2) hy)
        obtain ⟨hty, sty, rty, e1, e2, e3, b, e4⟩ := X.types.atomic is _ _ member
        refine ⟨hty, sty, rty, e1, e2, e3, ?_, ?_⟩
        · rw [at_]
          exact b.clean reads hf
        · rw [at_]
          exact want_referent reads hf b.root b.typed e4
    · exact good_nil

end Kernel.DescribeProof.RootTypes
