module

public import Whitefoot.DescribeProof.Expressions.LengthEdges

/-! # Locating range measures in statements and call continuations

Follow both sides of each call independently. A trailing write of a
dispatched expression may move to the arm, but the length read stays
in the evaluated prefix.
-/

@[expose] public section


namespace Kernel.DescribeProof.LengthEdges

open _root_.Kernel.DescribeProof.Formed
variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt}

def After : Option (SymCall σ) → Prop
  | none => True
  | some c => Located c.after

def Edges (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, Located e.acts ∧ After e.call

theorem batch_append {xs ys : List (Act σ)} (h : Free xs) (h' : Free ys) : Free (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem batch_nil : Free ([] : List (Act σ)) := fun _ h => by cases h

theorem mkEdge_batch {f : SourceFn} {pt : SourcePt} {established : List String} {k : Nat} {q : Option Arrival}
    {acts : List (Act σ)} {call : Option (SymCall σ)} {owns : List (String × String)} (h : Located acts) (post : After call) :
    Edges (mkEdge f pt established k q acts call owns) := by
  intro e he
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, he⟩ := List.mem_map.1 he
  have leaves : ∀ l : List String, Free (l.map (Act.leave (σ := σ))) := by
    intro l a mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    rfl
  cases call with
  | none =>
    subst he
    exact ⟨Located.ending h (leaves _),trivial⟩
  | some c =>
    subst he
    exact ⟨h,Located.ending post (leaves _)⟩

theorem batch_cons {a : Act σ} {acts : List (Act σ)} (h : readsLength a = false) (rest : Free acts) :
    Free (a :: acts) := fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (rest b)

theorem batch_map {α : Type _} {l : List α} {g : α → Act σ} (h : ∀ x, readsLength (g x) = false) : Free (l.map g) := by
  intro a mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
  exact h x

theorem batch_pairs {α : Type _} {l : List α} {g : α → Act σ} (h : ∀ x ∈ l, readsLength (g x) = false) :
    Free (l.map g) := by
  intro a mem
  obtain ⟨x, there, rfl⟩ := List.mem_map.1 mem
  exact h x there

theorem batch_flat {α : Type _} {l : List α} {g : α → List (Act σ)} (h : ∀ x ∈ l, Free (g x)) :
    Free (l.flatMap g) := by
  intro a mem
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.1 mem
  exact h x there a mem

theorem gives_use {α : Type _} {o : Option α} {x : α} {Q : α → Prop} (h : o = some x) (all : Gives o Q) : Q x :=
  all x h

theorem reading_shape {q : PlaceAt} {name : String} {act : Act σ} (h : q.reading name = some act) : readsLength act = false := by
  unfold PlaceAt.reading at h
  split at h
  · cases h
    rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl

def HoldsFree (m : Option (Matched σ)) : Prop := Gives m fun m => Free m.hold ∧ Free m.drop

theorem value_holds (x : String) (pos : SPos) (v : String) :
    HoldsFree (σ := σ) (some (.value (binderName x pos) v)) :=
  gives_some ⟨batch_cons rfl batch_nil, batch_cons rfl batch_nil⟩

theorem matched_holds (rd : ActReads σ) (refOf : σ.Ty → Option σ.Ty) (fuel : Nat) (x : String) (pos : SPos)
    (v : String) (e : Tree) : HoldsFree (matchedOf rd refOf fuel (binderName x pos) v e) := by
  have plain : ∀ m : Matched σ, m.hold = [] → m.drop = [] → HoldsFree (some m) := fun m hh hd =>
    gives_some ⟨hh ▸ batch_nil, hd ▸ batch_nil⟩
  have place : ∀ p : Tree, HoldsFree ((placeActs rd v fuel p).bind fun (_, q) =>
      match q.root, q.through.or (if (scrutineeThrough? e).isSome then some v else none) with
      | some root, none => some { root := some root, path := q.path }
      | root, some ref => some
        { root, path := q.path, through := some ref, values := !(scrutineeThrough? e).isSome,
          refTy := fun variant field =>
            ((rd.exprTy (dispatchedExpr e)).bind (σ.payloadField · variant field)).bind fun (_, ty) => refOf ty }
      | none, none => none) := by
    intro p
    refine gives_bind (gives_any _) fun ⟨_, q⟩ _ => ?_
    dsimp only
    split
    · exact plain _ rfl rfl
    · exact plain _ rfl rfl
    · exact gives_none
  unfold matchedOf
  dsimp only
  split
  · exact place _
  · split
    · exact place _
    · exact value_holds _ _ _
  · exact value_holds _ _ _

theorem bind_batch {m : Matched σ} {nm : String → String} {blk : SPos} {arm : Tree} {after : List (Act σ)}
    (held : Free m.hold ∧ Free m.drop) (h : Free after) : Gives (bindPayloads m nm blk arm after) Free := by
  have payload : ∀ name variant field, Gives (m.payload name variant field) fun a => readsLength a = false := by
    intro name variant field
    unfold Matched.payload
    split
    · exact gives_map (gives_any _) fun _ _ => rfl
    · exact gives_map (gives_any _) fun _ _ => rfl
    · split
      · exact gives_some rfl
      · exact gives_map (gives_any _) fun _ _ => rfl
  unfold bindPayloads
  split
  · refine gives_bind (Q := fun ys => ∀ y ∈ ys, readsLength y.1 = false ∧ readsLength y.2 = false)
      (gives_mapM _ fun ⟨_, _⟩ _ => ?one) fun takes each => ?all
    case one => exact gives_bind (payload _ _ _) fun _ ha => gives_some ⟨ha, rfl⟩
    case all => exact gives_some (batch_append (batch_append (batch_append (batch_append held.1
        (batch_pairs fun y hy => (each y hy).1)) h) (batch_pairs fun y hy => (each y hy).2)) held.2)
  · exact gives_some h

theorem edges_nil : Edges ([] : List (SymEdge σ)) := fun _ h => by cases h

theorem edges_append {xs ys : List (SymEdge σ)} (h : Edges xs) (h' : Edges ys) : Edges (xs ++ ys) :=
  fun e mem => (List.mem_append.1 mem).elim (h e) (h' e)

theorem edges_flat {α : Type _} {l : List α} {g : α → List (SymEdge σ)} (h : ∀ x ∈ l, Edges (g x)) :
    Edges (l.flatMap g) := by
  intro e mem
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.1 mem
  exact h x there e mem

theorem edges_zip {α : Type _} {l : List α} {g : α × Nat → List (SymEdge σ)} (h : ∀ x ∈ l, ∀ k, Edges (g (x, k))) :
    Edges (l.zipIdx.flatMap g) := by
  have all : ∀ (l : List α) (n : Nat), (∀ x ∈ l, ∀ k, Edges (g (x, k))) → Edges ((l.zipIdx n).flatMap g) := by
    intro l
    induction l with
    | nil => intro _ _; exact edges_nil
    | cons x rest ih =>
      intro n h
      simp only [List.zipIdx_cons, List.flatMap_cons]
      exact edges_append (h x List.mem_cons_self n) (ih (n + 1) fun y hy => h y (List.mem_cons_of_mem _ hy))
  exact all l 0 h

theorem edges_map {es : List (SymEdge σ)} {g : SymEdge σ → SymEdge σ} (same : ∀ e, (g e).acts = e.acts ∧ (g e).call = e.call) (h : Edges es) :
    Edges (es.map g) := by
  intro e mem
  obtain ⟨e', there, rfl⟩ := List.mem_map.1 mem
  rw [(same e').1, (same e').2]
  exact h e' there

theorem put_shape {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree}
    {nm : String → String} {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) : readsLength put = false := by
  unfold updateActs at h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨⟨_,_⟩,take,h⟩ := Option.bind_eq_some_iff.mp h
    cases take
  all_goals
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rfl

theorem afterPut {info : CallInfo σ} {put : Act σ} (h : readsLength put = false) :
    After (some { info, after := [put] }) := Free.located (batch_cons h batch_nil)

theorem exprLocated {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {n x : String} {e : Tree} {xs : List (Act σ)}
    (made : exprActs prm sp src rd truth fuel n e = some (xs, x)) : Located xs := (LengthEdges.expr made).1

theorem atomLocated {rd : ActReads σ} {fuel : Nat} {n x : String} {a : Tree} {xs : List (Act σ)}
    (made : atomActs rd n fuel a = some (xs, x)) : Located xs := (LengthEdges.atom made).1

/-- The two endpoints a counted loop evaluates, one after the other. -/
theorem atoms {rd : ActReads σ} {fuel : Nat} {n k x y : String} {a b : Tree} {xs ys : List (Act σ)}
    (first : atomActs rd n fuel a = some (xs, x)) (second : atomActs rd k fuel b = some (ys, y)) :
    Located (xs ++ ys) :=
  (Sequence.append (LengthEdges.atom first) (LengthEdges.atom second)).1

set_option maxHeartbeats 4000000 in
theorem stmtEdges_edges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (s : Tree) (rd : ActReads σ)
    (fuel : Nat) : Edges (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  have hEdge : ∀ (k : Nat) q acts call owns, Located acts → After call → Edges (edge k q acts call owns) :=
    fun _ _ _ _ _ h post => mkEdge_batch h post
  have hWith : ∀ est (k : Nat) q dc after, Located after → Edges (callEdgeWith est k q dc after) := by
    intro est k q dc after post
    simp only [callEdgeWith]
    split
    · exact mkEdge_batch (LengthEdges.call (by assumption)) post
    · exact edges_nil
  have hCall : ∀ (k : Nat) q dc after, Located after → Edges (callEdge k q dc after) :=
    fun k q dc after => hWith [] k q dc after
  have hBranches : ∀ acts c, Located acts → Edges (branches acts c) := fun acts c h =>
    edges_append (hEdge _ _ _ _ _ (Located.ending h (batch_cons rfl batch_nil)) trivial)
      (hEdge _ _ _ _ _ (Located.ending h (batch_cons rfl batch_nil)) trivial)
  have hSteps : ∀ after v m, Free after → HoldsFree m → ∀ y ∈ armSteps after v m, Free y.1 := by
    intro after v m ha hm
    simp only [armSteps]
    have getD_all : ∀ {o : Option (List (List (Act σ) × List String))}, (Gives o fun ys => ∀ y ∈ ys, Free y.1) →
        ∀ y ∈ o.getD [], Free y.1 := by
      intro o h
      cases o with
      | none => exact fun _ no => absurd no List.not_mem_nil
      | some ys => exact h ys rfl
    refine getD_all (gives_bind (gives_any _) fun pats _ => gives_mapM _ fun ⟨a, k⟩ _ => ?_)
    dsimp only
    cases m with
    | none =>
      cases armBinders a with
      | nil => exact gives_some (batch_cons rfl ha)
      | cons _ _ => exact gives_none
    | some m => exact gives_map (bind_batch (hm m rfl) ha) fun _ h => batch_cons rfl h
  have hArms : ∀ acts after v m, Located acts → Free after → HoldsFree m → Edges (armEdges acts after v m) := by
    intro acts after v m h ha hm
    simp only [armEdges]
    exact edges_zip fun ⟨steps, est⟩ there k => mkEdge_batch (Located.ending h (hSteps after v m ha hm _ there)) trivial
  have hReturned : ∀ x ∈ returned, Free x.2 := by
    intro x hx
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, _, rfl⟩ := hx
    dsimp only
    split
    · exact batch_map fun _ => rfl
    · exact batch_nil
  have hSucceeded : ∀ v, Free (succeeded v) := fun v => batch_flat fun x _ =>
    batch_cons rfl (batch_cons rfl (batch_cons rfl
      (batch_cons rfl (batch_cons rfl batch_nil))))
  have hFailed : ∀ v, Free (failed v) := by
    intro v
    simp only [failed]
    refine batch_cons rfl ?_
    cases failure with
    | none => exact batch_nil
    | some p =>
      obtain ⟨ty, k⟩ := p
      exact batch_cons rfl (batch_cons rfl (batch_cons rfl (batch_cons rfl batch_nil)))
  have hEnding : ∀ (k : Nat) acts call, Located acts → After call → Edges (ending k acts call) := by
    intro k acts call h post e he
    simp only [ending] at he
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 he
    exact ⟨h,post⟩
  have hReturning : ∀ (k : Nat) acts, Located acts → Edges (returning k acts) := by
    intro k acts h
    simp only [returning]
    split
    · exact hEnding _ _ _ h trivial
    · exact edges_flat fun x hx => hEdge _ _ _ _ _ (Located.ending h (hReturned x hx)) trivial
  have hReturningCall : ∀ (k : Nat) dc after, Located after → Edges (returningCall k dc after) := by
    intro k dc after post
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _ (LengthEdges.call (by assumption)) post
      · exact edges_nil
    · exact edges_flat fun x hx => hCall _ _ _ _ (Located.ending post (hReturned x hx))
  have hObject : ∀ q e name holder after, Free after → Edges (objectEdge q e name holder after) := by
    intro q e name holder after h
    simp only [objectEdge]
    split
    · split
      · exact edges_map (fun _ => ⟨rfl,rfl⟩) (hEdge _ _ _ _ _ (Located.ending (Located.ending
          (LengthEdges.atom (by assumption)).1 (batch_cons rfl batch_nil)) h) trivial)
      · exact edges_nil
    · exact edges_nil
  have hStart : ∀ q e, Edges (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · exact edges_map (fun _ => ⟨rfl,rfl⟩) (hEdge _ _ _ _ _ (launch (by assumption)) trivial)
    · exact edges_nil
  have hApart : ∀ es, apart = some es → Edges es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      split
      · split
        · refine hEdge _ _ _ _ _ (Located.ending (Located.ending (Located.ending
            (LengthEdges.place (by assumption)).1 ?_) ?_) ?_) trivial
          · refine batch_cons (reading_shape (by assumption)) (batch_pairs
              (gives_use (Q := fun ys : List (Act σ × Act σ) => ∀ y ∈ ys, readsLength y.1 = false)
              (by assumption) ?_))
            refine gives_mapM (P := fun y : Act σ × Act σ => readsLength y.1 = false) _ ?_
            rintro ⟨_, _⟩ _
            try dsimp only
            split <;> first | exact gives_some rfl | exact gives_none
          · refine gives_use (Q := Free (σ := σ)) (by assumption) ?_
            repeat' first
              | exact gives_none
              | exact gives_some batch_nil
              | exact gives_some (batch_cons rfl batch_nil)
              | split
          · refine batch_pairs (gives_use (Q := fun ys : List (Act σ × Act σ) => ∀ y ∈ ys, readsLength y.2 = false)
              (by assumption) ?_)
            refine gives_mapM (P := fun y : Act σ × Act σ => readsLength y.2 = false) _ ?_
            rintro ⟨_, _⟩ _
            try dsimp only
            split <;> first | exact gives_some (rfl) | exact gives_none
        · exact edges_nil
      · exact edges_nil
    · cases h
  have hListed : ∀ acts, listed = some acts → Free acts := by
    intro acts made
    simp only [listed] at made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, made⟩ := DescribeProof.RootTypes.guarded made
    cases made
    refine batch_cons rfl (batch_append ?_ (batch_cons rfl batch_nil))
    exact batch_flat fun ⟨_, _⟩ _ => batch_cons rfl (batch_cons rfl batch_nil)
  have guardFree : ∀ acts, guard = some acts → Located acts := by
    intro acts h
    simp only [guard] at h
    split at h
    · obtain ⟨⟨_,_⟩,eval,rfl⟩ := Option.map_eq_some_iff.mp h
      exact Located.ending (LengthEdges.expr eval).1 (batch_cons rfl batch_nil)
    · cases h
      exact Free.located batch_nil
  clear_value callEdgeWith callEdge onEdge branches armSteps armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone succeeded failed returned guard
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ _ (Free.located batch_nil) trivial
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  -- Each branch is a few matches around edges of the shapes above.
  all_goals
    repeat' first
      | with_reducible exact edges_nil
      | with_reducible exact batch_nil
      | exact trivial
      | with_reducible exact handles (by assumption)
      | with_reducible exact bindings (by assumption)
      | with_reducible exact guardFree _ rfl
      | with_reducible exact afterPut (put_shape (by assumption))
      | exact afterPut rfl
      | with_reducible refine hWith _ _ _ _ _ ?_
      | with_reducible refine hCall _ _ _ _ ?_
      | with_reducible exact hStart _ _
      | with_reducible refine hReturningCall _ _ _ ?_
      | with_reducible exact hApart _ rfl
      | with_reducible exact hApart _ (by assumption)
      | with_reducible exact hListed _ rfl
      | with_reducible exact hSucceeded _
      | with_reducible exact hFailed _
      | with_reducible exact exprLocated (by assumption)
      | with_reducible exact atomLocated (by assumption)
      | with_reducible exact LengthEdges.expr (by assumption)
      | with_reducible exact LengthEdges.atom (by assumption)
      | with_reducible exact target (by assumption)
      | with_reducible exact truncated (by assumption)
      | with_reducible exact update (by assumption)
      | exact matched_holds _ _ _ _ _ _ _
      | exact value_holds _ _ _
      | with_reducible refine hBranches _ _ ?_
      | with_reducible refine hArms _ _ _ _ ?_ ?_ ?_
      | with_reducible refine hEnding _ _ _ ?_ ?_
      | with_reducible refine hReturning _ _ ?_
      | with_reducible refine hObject _ _ _ _ _ ?_
      | with_reducible refine hEdge _ _ _ _ _ ?_ ?_
      | with_reducible refine edges_append ?_ ?_
      | with_reducible refine batch_append ?_ ?_
      | exact edges_zip fun ⟨_, _⟩ mem _ => hWith _ _ _ _ _ (Free.located (hSteps _ _ _ batch_nil (value_holds _ _ _) _ mem))
      | (refine (LengthEdges.parts (by assumption) ?_).1
         rintro ⟨_, _⟩ _ ⟨_, _⟩ found
         exact LengthEdges.expr found)
      | with_reducible refine Sequence.append ?_ ?_
      | with_reducible refine Sequence.thenLocated ?_ (target (by assumption))
      | with_reducible refine Sequence.thenLocated ?_ (guardFree _ rfl)
      | with_reducible exact atoms (by assumption) (by assumption)
      | with_reducible refine Located.ending ?_ ?_
      | with_reducible refine Free.located ?_
      | (intro a ha
         have ok := (List.mem_filter.1 ha).2
         cases a <;> first | rfl | cases ok)
      | exact batch_map fun _ => rfl
      | refine batch_cons rfl ?_
      | split
      | (dsimp only)

theorem listEdges_edges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ)
    (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) :
    Edges (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, Free leaves → Edges (value rd e leaves) := by
    intro rd e leaves h
    simp only [value]
    split
    · split
      · exact mkEdge_batch (LengthEdges.call (by assumption)) (Free.located h)
      · exact edges_nil
    · split
      · exact edges_map (fun _ => ⟨rfl,rfl⟩) (mkEdge_batch (Located.ending (Located.ending
          (LengthEdges.atom (by assumption)).1 (batch_cons rfl batch_nil)) h) trivial)
      · exact edges_nil
    · exact edges_nil
    · split
      · exact mkEdge_batch (Located.ending (LengthEdges.expr (by assumption)).1 h) trivial
      · exact edges_nil
  split
  · exact edges_nil
  · dsimp only [listedItem, ListedItem.resume]
    split
    · exact hValue _ _ _ batch_nil
    · split
      · exact hValue _ _ _ batch_nil
      · split
        · exact mkEdge_batch (LengthEdges.moved (by assumption)) trivial
        · exact edges_nil



theorem symEdges_shape (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt)
    (edge : SymEdge σ) (mem : edge ∈ symEdgesOf prm sp src f pt) :
    Located edge.acts ∧ ∀ call, edge.call = some call → Located call.after := by
  suffices Edges (symEdgesOf prm sp src f pt) by
    obtain ⟨batch,post⟩ := this edge mem
    refine ⟨batch, fun call eq => ?_⟩
    rw [eq] at post
    exact post
  unfold symEdgesOf
  split
  · exact edges_nil
  · dsimp only
    split
    · exact listEdges_edges _ _ _ _ _ _ _ _
    · split
      · exact stmtEdges_edges _ _ _ _ _ _
      · rename_i m moved
        split
        · split
          · intro e he
            obtain rfl := List.mem_singleton.1 he
            exact ⟨LengthEdges.moved (by assumption),trivial⟩
          · exact edges_nil
        · split
          · intro e he
            obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
            obtain ⟨inner,post⟩ := stmtEdges_edges (f := f) (pt := { pt with phase := 0 }) prm sp src m.stmt _ _ e0 mem
            split
            · next c eq =>
              rw [eq] at post
              exact ⟨inner,Located.ending post (batch_map fun _ => rfl)⟩
            · next eq => exact ⟨Located.ending inner (batch_map fun _ => rfl),by simp [eq,After]⟩
          · exact stmtEdges_edges _ _ _ _ _ _

end Kernel.DescribeProof.LengthEdges
