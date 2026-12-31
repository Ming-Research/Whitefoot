module

public import Whitefoot.DescribeProof.ScopeEdges

/-!
# The bindings each row of the symbolic code brings on (part L8, #2350)

Each statement gives a root only to a binding of its own, to a block's binders on
the edge into the block, or to the binding a delivery goes to. So every edge of
the symbolic code goes on with roots its target keeps (`symEdges_brings`).
-/

@[expose] public section


namespace Kernel.DescribeProof.ScopeRoots

open FormsProof (leavingScope)
open RootTypes (Finishing leaving)
open _root_.Kernel.DescribeProof.Formed hiding Plain Goes Lands

variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt} {t s : Tree} {r : String} {est : List String}

/-! ## The names of bindings -/

theorem binder_same {u v : String} {p q : SPos} (hp : p ≠ []) (hq : q ≠ []) (h : binderName u p = binderName v q) :
    u = v ∧ p = q := by
  refine ⟨RootTypes.binder_name h, ?_⟩
  cases p with
  | nil => exact absurd rfl hp
  | cons _ _ =>
    cases q with
    | nil => exact absurd rfl hq
    | cons _ _ => exact FormsProof.binder_position h

theorem stands_some {body : List Tree} {pos : SPos} (stands : stmtAt body pos = some t) : pos ≠ [] := by
  rintro rfl
  cases stands

/-- A name bound inside a block of a statement is none the statement binds after
itself. -/
theorem block_apart (stands : stmtAt f.body pt.pos = some t) {k : Nat} :
    ∀ x ∈ (boundIn s k (pt.pos ++ [k])).map (·.2), ¬Own f pt.pos x := by
  rintro x mem ⟨_, _, own⟩
  obtain ⟨_, inner, rfl⟩ := List.mem_map.mp mem
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp inner
  obtain ⟨z, _, same⟩ := List.mem_map.mp own
  have len := congrArg List.length (binder_same (stands_some stands) (by simp) same).2
  simp at len

/-- What a test's kind says of the statement. -/
theorem kind_plain (h : (testKind? s).getD s.prod = "let_stmt") : s.prod = "let_stmt" ∧ valueForm? s = none := by
  cases kind : testKind? s with
  | some k =>
    rw [kind, Option.getD_some] at h
    rcases testKind_cases kind with e | e <;> rw [e] at h <;> simp at h
  | none =>
    rw [kind, Option.getD_none] at h
    refine ⟨h, ?_⟩
    cases form : valueForm? s with
    | none => rfl
    | some v =>
      have value : v.prod = "value_if" ∨ v.prod = "value_match" := by
        unfold valueForm? at form
        split at form
        · simpa using List.find?_some form
        · cases form
      unfold testKind? at kind
      rw [form, Option.getD_some] at kind
      rcases value with e | e <;> simp [e] at kind

theorem kind_same {p : String} (is : s.prod = p) (ne : p ≠ "let_stmt" ∧ p ≠ "if_stmt" ∧ p ≠ "match_stmt" ∧
    p ≠ "value_if" ∧ p ≠ "value_match") : (testKind? s).getD s.prod = p := by
  have none_ : testKind? s = none := by
    unfold testKind? valueForm?
    rw [is]
    simp only [beq_iff_eq, ne.1, ↓reduceIte, Option.getD_none, is]
    split
    · exact absurd (by assumption) ne.2.1
    · exact absurd (by assumption) ne.2.2.2.1
    · exact absurd (by assumption) ne.2.2.1
    · exact absurd (by assumption) ne.2.2.2.2
    · rfl
  rw [none_]
  exact is

/-- A dispatched kind that is no binding's and no test's is the statement's own. -/
theorem kind_own {p : String} (h : (testKind? s).getD s.prod = p) (ne : p ≠ "if_stmt" ∧ p ≠ "match_stmt") :
    s.prod = p := by
  cases kind : testKind? s with
  | none => rwa [kind, Option.getD_none] at h
  | some k =>
    rw [kind, Option.getD_some] at h
    rcases testKind_cases kind with e | e
    · exact absurd (h.symm.trans e) ne.1
    · exact absurd (h.symm.trans e) ne.2

section Source

variable {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
include reads hf

/-- A root named at a binding statement is one the statement binds. -/
theorem own_root {pos : SPos} (stands : stmtAt f.body pos = some t) (kind : t.stmt.prod = "let_stmt") {x : String}
    (root : binderName x pos ∈ bindingRoots f) : Own f pos (binderName x pos) := by
  have odd := stmtAt_length _ _ _ stands
  have some_ := stands_some stands
  unfold bindingRoots at root
  rcases List.mem_append.mp root with h | h
  · exact absurd rfl (RootTypes.param_binder reads hf h x pos)
  obtain ⟨q, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · next s hs =>
    have other := stands_some hs
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨y, hy, e⟩ := List.mem_map.mp h
        obtain ⟨rfl, rfl⟩ := binder_same other some_ e
        exact ⟨s, hs, List.mem_map.mpr ⟨_, (same_after reads hf hs).2 ▸ hy, rfl⟩⟩
      · obtain ⟨k, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨y, _, e⟩ := List.mem_map.mp h
        have len := congrArg List.length (binder_same (by simp) some_ e).2
        have odd' := stmtAt_length _ _ _ hs
        rw [List.length_append, List.length_singleton] at len
        omega
    · split at h
      · next loop =>
        have same : q = pos := by
          simp only [countedCaptures, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with e | e <;> exact (binder_same some_ other e).2.symm
        subst same
        cases stands.symm.trans hs
        rw [kind] at loop
        exact absurd loop (by decide)
      · cases h
  · cases h

/-- A binding statement's own names are in scope at its first row and where it
takes a call's result. -/
theorem own_here {pos : SPos} {phase : Nat} (stands : stmtAt f.body pos = some t) (kind : t.stmt.prod = "let_stmt")
    (plain : valueForm? t.stmt = none) (at_ : phase = 0 ∨ phase = 1) (own : Own f pos r) : Here f pos phase r := by
  obtain ⟨i, info, _, here, _⟩ := point_info stands
  refine ⟨?_, fun ⟨t', at', is⟩ => ?_⟩
  · have scope : pointScopeBy posInfo f pos phase = i.here := by
      rcases at_ with rfl | rfl <;> simp [pointScopeBy, info, leavePhase]
    rw [scope, here, let_scope stands kind]
    exact List.mem_append_left _ ((own_iff reads hf stands).mp own)
  · cases stands.symm.trans at'
    rw [plain] at is
    cases is

/-- At the join of a started call its binding is in scope. -/
theorem join_here {pos : SPos} (stands : stmtAt f.body pos = some t) (start : (spawnBinding? t).isSome = true)
    (own : Own f pos r) : Here f pos 5 r := by
  obtain ⟨⟨x, ck⟩, spawn⟩ := Option.isSome_iff_exists.mp start
  have kind := spawnBinding_prod spawn
  have plain := spawn_plain spawn
  refine ⟨?_, fun ⟨t', at', is⟩ => ?_⟩
  · obtain ⟨i, info, _, _, _, site⟩ := point_info stands
    have again : spawnBinding? t.stmt = some (x, ck) := by
      rw [← spawn]
      unfold spawnBinding?
      rw [(same_after reads hf stands).1]
    have scope : pointScopeBy posInfo f pos 5 = siteScope f pos x := by
      rw [again] at site
      simpa [pointScopeBy, info, leavePhase] using site
    rw [scope]
    have now : r ∈ scopeOfPoint f pos 0 := by
      rw [let_scope stands kind]
      exact List.mem_append_left _ ((own_iff reads hf stands).mp own)
    obtain ⟨split_, even⟩ := OwedJoins.snoc_of_statement stands
    generalize pos.dropLast = b at split_ even
    generalize pos.getLast?.getD 0 = i at split_
    subst split_
    have there := stands
    rw [stmtAt_snoc b f.body i even] at there
    obtain ⟨ss, block, there⟩ := Option.bind_eq_some_iff.mp there
    have inside := OwedJoins.index_lt there
    unfold siteScope
    rw [List.dropLast_concat, List.getLast?_concat, Option.getD_some]
    simp only [block]
    split
    · next j key => exact FormsProof.roots_later stands even (siteKey_after key) r now
    · by_cases last : ss.length - 1 = i
      · rw [last]
        exact now
      · exact before_point (FormsProof.roots_later stands even (by omega) r now)
  · cases stands.symm.trans at'
    rw [plain] at is
    cases is

/-- The roots the machine makes for itself are no binding's. -/
theorem fair_machine {w x v ver : String} {q : SPos} (word : w ∈ RootTypes.machineWords) :
    Fair (σ := σ) f pt est (.declare x (binderName w q) v ver) := fun root =>
  absurd root (RootTypes.machine_no_binding reads hf ⟨w, word, q, rfl⟩)

/-- A binding statement's names, where it binds them. -/
theorem fair_own (stands : stmtAt f.body pt.pos = some t) (kind : t.stmt.prod = "let_stmt")
    (plain : valueForm? t.stmt = none) (at_ : pt.phase = 0 ∨ pt.phase = 1) {x y v ver : String} :
    Fair (σ := σ) f pt est (.declare y (binderName x pt.pos) v ver) := fun root =>
  .inr (.inr (own_here reads hf stands kind plain at_ (own_root reads hf stands kind root)))

/-! ## The arms of a match -/

/-- What an arm binds its payloads from is held in no binding's root. -/
def HoldsFair (f : SourceFn) (pt : SourcePt) (m : Option (Matched σ)) : Prop :=
  Gives m fun m => ∀ est, Named f pt est m.hold ∧ Named f pt est m.drop

theorem value_fair (v : String) :
    HoldsFair (σ := σ) f pt (some (.value (binderName "%scrutinee" pt.pos) v)) :=
  gives_some fun _ => ⟨named_cons (fair_machine reads hf (by decide)) named_nil, named_cons trivial named_nil⟩

theorem matched_fair (rd : ActReads σ) (refOf : σ.Ty → Option σ.Ty) (fuel : Nat) (v : String) (e : Tree) :
    HoldsFair f pt (matchedOf rd refOf fuel (binderName "%scrutinee" pt.pos) v e) := by
  have plain : ∀ m : Matched σ, m.hold = [] → m.drop = [] → HoldsFair f pt (some m) := fun m hh hd =>
    gives_some fun _ => ⟨hh ▸ named_nil, hd ▸ named_nil⟩
  have place : ∀ p : Tree, HoldsFair f pt ((placeActs rd v fuel p).bind fun (_, q) =>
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
    · exact value_fair reads hf _
  · exact value_fair reads hf _

omit reads hf in
theorem bind_fair {m : Matched σ} {nm : String → String} {blk : SPos} {arm : Tree} {after : List (Act σ)}
    (held : Named f pt est m.hold ∧ Named f pt est m.drop) (h : Named f pt est after)
    (binders : ∀ b ∈ armBinders arm, binderName b.2 blk ∈ est) :
    Gives (bindPayloads m nm blk arm after) (Named f pt est) := by
  have payload : ∀ name variant field, Gives (m.payload name variant field) fun a => Fair f pt est a := by
    intro name variant field
    unfold Matched.payload
    split
    · exact gives_map (gives_any _) fun _ _ => trivial
    · exact gives_map (gives_any _) fun _ _ => trivial
    · split
      · exact gives_some trivial
      · exact gives_map (gives_any _) fun _ _ => trivial
  unfold bindPayloads
  split
  · next b bs _ listed =>
    refine gives_bind (Q := fun ys => ∀ y ∈ ys, Fair f pt est y.1 ∧ Fair f pt est y.2)
      (gives_mapM _ fun ⟨_, x⟩ mem => ?one) fun takes each => ?all
    case one => exact gives_bind (payload _ _ _) fun _ ha =>
      gives_some ⟨ha, fun _ => .inl (binders (_, x) (by rw [listed]; exact mem))⟩
    case all => exact gives_some (named_append (named_append (named_append (named_append held.1
        (named_map fun y hy => (each y hy).1)) h) (named_map fun y hy => (each y hy).2)) held.2)
  · exact gives_some h

/-! ## The edges of a statement's row -/

omit reads hf in
theorem bring_exits {es : List (SymEdge σ)} (h : ∀ e ∈ es, e.exit ≠ none) : AllBring f pt es :=
  fun e mem none_ => absurd none_ (h e mem)

set_option maxHeartbeats 4000000 in
/-- A statement's edges bring on each root its point keeps and each its acts make,
but for the edge of the first row of a counted loop or an atomic statement, and
where a return is being finished. -/
theorem stmtEdges_brings (stands : stmtAt f.body pt.pos = some t) (self : s.stmt = s)
    (prod : s.prod = t.stmt.prod) (form : valueForm? s = none → valueForm? t.stmt = none)
    (starts : (spawnBinding? s).isSome = true → (spawnBinding? t).isSome = true) (quiet : Quiet f pt)
    (later : pt.phase = 0 → s.prod ≠ "for_stmt" ∧ s.prod ≠ "atomic_stmt") (rd : ActReads σ) (fuel : Nat) :
    AllBring f pt (stmtEdges prm sp src f pt s rd fuel) := by
  have now : (testKind? s).getD s.prod = "let_stmt" → pt.phase = 0 ∨ pt.phase = 1 → ∀ est x y v ver,
      Fair (σ := σ) f pt est (.declare y (binderName x pt.pos) v ver) := fun kind at_ _ _ _ _ _ =>
    fair_own reads hf stands (prod.symm.trans (kind_plain kind).1) (form (kind_plain kind).2) at_
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form' i moved fields apart values tag targets binders guard
  have hNext : Aims f pt next := aims_follow quiet _
  have hResume : Aims f pt resume := aims_resume quiet hNext
  have hAgain : Aims f pt again := aims_own quiet 1 (by decide)
  have no_call : ∀ est (c : SymCall σ), (none : Option (SymCall σ)) = some c → Named f pt est c.after :=
    fun _ _ e => by cases e
  have no_est : ∀ x ∈ ([] : List String), ¬Own f pt.pos x := fun _ h => by cases h
  have hEdge : ∀ (k : Nat) q acts call owns, Aims f pt q → Named f pt [] acts →
      (∀ c, call = some c → Named f pt [] c.after) → AllBring f pt (edge k q acts call owns) :=
    fun _ _ _ _ _ h h' h'' => mk_brings reads hf stands h no_est h' h''
  have hWith : ∀ est (k : Nat) q dc after, Aims f pt q → (∀ x ∈ est, ¬Own f pt.pos x) → Named f pt est after →
      AllBring f pt (callEdgeWith est k q dc after) := by
    intro est k q dc after h h' h''
    simp only [callEdgeWith]
    split
    · next made =>
      exact mk_brings reads hf stands h h' (named_rootless (Opening.call_rootless made)) fun _ e => by
        cases e
        exact h''
    · exact bring_nil
  have hCall : ∀ (k : Nat) q dc after, Aims f pt q → Named f pt [] after → AllBring f pt (callEdge k q dc after) :=
    fun k q dc after h h' => hWith [] k q dc after h no_est h'
  have hOnEdge : ∀ est (k : Nat), Aims f pt (onEdge est k) := by
    intro est k
    simp only [onEdge]
    exact aims_target quiet (aims_test quiet)
  have hBranches : ∀ acts c, Named f pt [] acts → AllBring f pt (branches acts c) := fun acts c h =>
    bring_append
      (hEdge _ _ _ _ _ (hOnEdge _ _) (named_append h (named_cons trivial named_nil)) (no_call _))
      (hEdge _ _ _ _ _ (hOnEdge _ _) (named_append h (named_cons trivial named_nil)) (no_call _))
  have hSteps : s.prod ≠ "for_stmt" → s.prod ≠ "atomic_stmt" → ∀ after v m, (∀ est, Named f pt est after) →
      HoldsFair f pt m → ∀ y ∈ armSteps after v m, Named f pt y.2 y.1 ∧ ∀ x ∈ y.2, ¬Own f pt.pos x := by
    intro loop atomic after v m ha hm
    simp only [armSteps]
    have getD_all : ∀ {o : Option (List (List (Act σ) × List String))},
        (Gives o fun ys => ∀ y ∈ ys, Named f pt y.2 y.1 ∧ ∀ x ∈ y.2, ¬Own f pt.pos x) →
          ∀ y ∈ o.getD [], Named f pt y.2 y.1 ∧ ∀ x ∈ y.2, ¬Own f pt.pos x := by
      intro o h
      cases o with
      | none => exact fun _ no => absurd no List.not_mem_nil
      | some ys => exact h ys rfl
    refine getD_all (gives_bind (gives_any _) fun pats _ => gives_mapM _ fun ⟨a, k⟩ mem => ?_)
    have there : (armsOf s)[k]? = some a := List.mem_zipIdx_iff_getElem?.mp mem
    dsimp only
    cases m with
    | none =>
      cases armBinders a with
      | nil => exact gives_some ⟨named_cons trivial (ha _), no_est⟩
      | cons _ _ => exact gives_none
    | some m =>
      refine gives_map (bind_fair (est := (boundIn s k (pt.pos ++ [k])).map (·.2)) (hm m rfl _) (ha _)
        fun b hb => ?_) fun _ h => ⟨named_cons trivial h, block_apart stands⟩
      refine List.mem_map.mpr ⟨(b.2, binderName b.2 (pt.pos ++ [k])), List.mem_map.mpr ⟨b.2, ?_, rfl⟩, rfl⟩
      refine List.mem_reverse.mpr ?_
      unfold bindsIn
      dsimp only
      rw [self, ite_eq_right (by simpa using loop), ite_eq_right (by simpa using atomic), there, Option.map_some,
        Option.getD_some]
      exact List.mem_map.mpr ⟨b, hb, rfl⟩
  have hArms : s.prod ≠ "for_stmt" → s.prod ≠ "atomic_stmt" → ∀ acts after v m, Named f pt [] acts →
      (∀ est, Named f pt est after) → HoldsFair f pt m → AllBring f pt (armEdges acts after v m) := by
    intro loop atomic acts after v m h ha hm
    simp only [armEdges]
    exact bring_zip fun ⟨steps, est⟩ mem k =>
      have step := hSteps loop atomic after v m ha hm _ mem
      mk_brings reads hf stands (hOnEdge _ _) step.2 (named_append h.wider step.1) (no_call _)
  have hReturned : ∀ x ∈ returned, Aims f pt (some x.1) ∧ Named f pt [] x.2 := by
    intro x hx
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, via, rfl⟩ := hx
    refine ⟨aims_own quiet p ?_, ?_⟩
    · rcases leavesVia_cases via with e | e | e | e | e <;> rw [e] <;> decide
    · dsimp only
      split
      · exact named_map fun _ _ => trivial
      · exact named_nil
  have hSucceeded : (∀ est x y v ver, Fair (σ := σ) f pt est (.declare y (binderName x pt.pos) v ver)) →
      ∀ v, Named f pt [] (succeeded v) := fun own v => named_flat fun x _ =>
    named_cons trivial (named_cons (fair_machine reads hf (by decide)) (named_cons trivial
      (named_cons (own _ _ _ _ _) (named_cons trivial named_nil))))
  have hFailed : ∀ v, Named f pt [] (failed v) := by
    intro v
    simp only [failed]
    refine named_cons trivial ?_
    cases failure with
    | none => exact named_nil
    | some p =>
      obtain ⟨ty, k⟩ := p
      exact named_cons (fair_machine reads hf (by decide)) (named_cons trivial (named_cons trivial
        (named_cons trivial named_nil)))
  have hEnding : ∀ (k : Nat) acts call, AllBring f pt (ending k acts call) := by
    intro k acts call
    refine bring_exits fun e he => ?_
    simp only [ending] at he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    exact fun no => nomatch no
  have hReturning : ∀ (k : Nat) acts, Named f pt [] acts → AllBring f pt (returning k acts) := by
    intro k acts h
    simp only [returning]
    split
    · exact hEnding _ _ _
    · exact bring_flat fun x hx => hEdge _ _ _ _ _ (hReturned x hx).1 (named_append h (hReturned x hx).2) (no_call _)
  have hReturningCall : ∀ (k : Nat) dc after, Named f pt [] after → AllBring f pt (returningCall k dc after) := by
    intro k dc after h
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _
      · exact bring_nil
    · exact bring_flat fun x hx => hCall _ _ _ _ (hReturned x hx).1 (named_append h (hReturned x hx).2)
  have hObject : ∀ q e name holder after, Aims f pt q → Named f pt [] after →
      AllBring f pt (objectEdge q e name holder after) := by
    intro q e name holder after h h'
    simp only [objectEdge]
    split
    · split
      · next made _ =>
        exact bring_map (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (hEdge _ _ _ _ _ h
          (named_append (named_append (named_rootless (atom_rootless made)) (named_cons trivial named_nil)) h')
          (no_call _))
      · exact bring_nil
    · exact bring_nil
  have hStart : ∀ q e, Aims f pt q → AllBring f pt (startEdge q e) := by
    intro q e h
    simp only [startEdge]
    split
    · next made =>
      exact bring_map (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
        (hEdge _ _ _ _ _ h (named_rootless (Opening.start_rootless made)) (no_call _))
    · exact bring_nil
  have hListed : (∀ est x y v ver, Fair (σ := σ) f pt est (.declare y (binderName x pt.pos) v ver)) →
      ∀ acts, listed = some acts → Named f pt [] acts := by
    intro own acts h
    simp only [listed] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h⟩ := RootTypes.guarded h
    cases h
    refine named_cons (fair_machine reads hf (by decide)) (named_append (named_flat fun ⟨_, _⟩ _ => ?_)
      (named_cons trivial named_nil))
    exact named_cons trivial (named_cons (own _ _ _ _ _) named_nil)
  have hUpdate : ∀ {dc : DeclaredCall σ} {param : String} {place : Tree} {ver : String} {acts : List (Act σ)}
      {info : CallInfo σ} {put : Act σ},
      updateActs rd fuel dc param place nm (nm0 "result") (nm0 "call") ver = some (acts, info, put) →
        Named f pt [] acts ∧ ∀ c : SymCall σ, some { info, after := [put] } = some c → Named f pt [] c.after := by
    intro dc param place ver acts info put h
    refine ⟨named_rootless (RootTypes.update_rootless h).1, fun c e => ?_⟩
    cases e
    exact named_rootless (rootless_one (RootTypes.update_rootless h).2)
  have hApart : (∀ est x y v ver, Fair (σ := σ) f pt est (.declare y (binderName x pt.pos) v ver)) →
      ∀ es, apart = some es → AllBring f pt es := by
    intro own es h
    simp only [apart] at h
    split at h
    · cases h
      split
      · next q placed =>
        split
        · next value bs ends whole binds over =>
          have each : ∀ y ∈ bs, Fair f pt [] y.1 ∧ Fair f pt [] y.2 := by
            refine gives_mapM (P := fun y => Fair f pt [] y.1 ∧ Fair f pt [] y.2) _ (fun ⟨_, _⟩ _ => ?_) bs binds
            dsimp only
            refine gives_bind (Q := fun a => Fair f pt [] a) ?_ fun _ ha => gives_some ⟨ha, own _ _ _ _ _⟩
            split
            · exact gives_some trivial
            · exact gives_some trivial
            · exact gives_none
          have ended : Named f pt [] ends := by
            refine Opening.gives_use (Q := Named f pt []) over ?_
            split
            · exact gives_some named_nil
            · split
              · split
                · exact gives_some (named_cons trivial named_nil)
                · exact gives_none
              · exact gives_none
          refine hEdge _ _ _ _ _ hNext (named_append (named_append (named_append
            (named_rootless (place_rootless placed)) (named_cons ?_ (named_map fun y hy => (each y hy).1))) ended)
            (named_map fun y hy => (each y hy).2)) (no_call _)
          exact named_rootless (rootless_one (reading_rootless _ _ _ whole)) _ List.mem_cons_self
        · exact bring_nil
      · exact bring_nil
    · cases h
  have hDiscarding : ∀ c, Aims f pt (discarding c) := by
    intro c a h
    simp only [discarding] at h
    obtain ⟨⟨g, args⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact aims_own quiet discardPhase (passed := []) (by decide) _ rfl
  have hOr : ∀ c, Aims f pt ((discarding c).orElse fun _ => resume) := by
    intro c
    cases eq : discarding c with
    | none => exact hResume
    | some r =>
      have := hDiscarding c
      rw [eq] at this
      exact this
  have hAlone : ∀ dc c, Aims f pt (alone dc c) := by
    intro dc c
    simp only [alone]
    split
    · exact hOr _
    · exact aims_own quiet 15 (by decide)
    · exact hNext
  have hSite : ∀ x ck chain key ss, site = some (x, ck, chain, key, ss) → (spawnBinding? s).isSome = true ∧
      blockAt f.body pt.pos.dropLast = some ss ∧ chain = joinsAt f.body pt.pos.dropLast ss key := by
    intro x ck chain key ss h
    simp only [site] at h
    split at h
    · next spawn block =>
      cases h
      exact ⟨by rw [spawn]; rfl, block, rfl⟩
    · cases h
  have hChain : ∀ x ck chain key ss, site = some (x, ck, chain, key, ss) → ∀ y j rest,
      chain.dropWhile (· != pt.pos.getLast?.getD 0) = y :: j :: rest →
        Aims f pt (some ((pt.pos.dropLast ++ [j], 5), [])) := by
    intro x ck chain key ss h y j rest dropped a e
    cases e
    obtain ⟨_, block, rfl⟩ := hSite x ck chain key ss h
    refine quiet.goes (show (5 : Nat) ≠ 11 by decide) fun v => absurd v (joined_valued block (key := key) ?_)
    exact (List.dropWhile_suffix _).subset (dropped ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have hJoin : pt.phase = 5 → ∀ x ck chain key ss, site = some (x, ck, chain, key, ss) → ∀ z y v ver,
      Fair (σ := σ) f pt [] (.declare y (binderName z pt.pos) v ver) := by
    intro at_ x ck chain key ss h z y v ver root
    have start := starts (hSite x ck chain key ss h).1
    obtain ⟨_, spawn⟩ := Option.isSome_iff_exists.mp start
    refine .inr (.inr ?_)
    rw [at_]
    exact join_here reads hf stands start (own_root reads hf stands (spawnBinding_prod spawn) root)
  have hGive : pt.phase = 0 → s.prod = "give_stmt" → ∀ q x, enclosingInit f.body pt.pos = some (q, x) → ∀ y v ver,
      Fair (σ := σ) f pt [] (.declare y (binderName x q) v ver) := fun at_ kind q x init _ _ _ _ =>
    .inr (.inl ⟨by omega, t, q, x, stands, prod.symm.trans kind, init, rfl⟩)
  have hParts : ∀ {l : List (Tree × Nat)} {g : Tree × Nat → Option (List (Act σ) × String)}
      {parts : List (List (Act σ) × String)}, l.mapM g = some parts →
      (∀ x ∈ l, Gives (g x) fun y => Rootless y.1) → Named f pt [] (parts.flatMap (·.1)) :=
    fun made each => named_flat fun x hx =>
      named_rootless (gives_mapM (P := fun y => Rootless y.1) _ each _ made x hx)
  have some_part : ∀ {xs ys : List (Act σ)}, Rootless ys → (∀ a ∈ xs, a ∈ ys) → ∀ est, Named f pt est xs :=
    fun h sub _ => named_rootless fun a mem => h a (sub a mem)
  have test_apart : ∀ {d : String}, (testKind? s).getD s.prod = d → d = "match_stmt" →
      s.prod ≠ "for_stmt" ∧ s.prod ≠ "atomic_stmt" := by
    rintro _ rfl is
    constructor <;> intro e <;>
      exact absurd (is.symm.trans (kind_same e (by decide))) (by decide)
  clear_value callEdgeWith callEdge onEdge branches armSteps armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone succeeded failed returned
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ _ (aims_test quiet) named_nil (no_call _)
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d at now ⊢
  generalize at_ : pt.phase = phase
  split
  -- Each branch is a few matches around edges of the shapes above.
  all_goals
    repeat' first
      | with_reducible exact bring_nil
      | with_reducible exact named_nil
      | with_reducible exact no_call _
      | with_reducible exact hEnding _ _ _
      | exact absurd at_ quiet.2
      | exact absurd (kind_own dispatched (by decide)) (later at_).1
      | exact absurd (kind_own dispatched (by decide)) (later at_).2
      | with_reducible exact hApart (now rfl (.inl at_)) _ rfl
      | with_reducible exact hApart (now rfl (.inl at_)) _ (by assumption)
      | with_reducible exact hSucceeded (now rfl (.inl at_)) _
      | with_reducible exact hSucceeded (now rfl (.inr at_)) _
      | with_reducible exact hFailed _
      | with_reducible exact hListed (now rfl (.inl at_)) _ (by assumption)
      | with_reducible exact hListed (now rfl (.inr at_)) _ (by assumption)
      | exact hListed (now rfl (.inl at_)) _ rfl
      | exact hListed (now rfl (.inr at_)) _ rfl
      | with_reducible exact (hUpdate (by assumption)).1
      | with_reducible exact (hUpdate (by assumption)).2
      | with_reducible exact named_rootless (expr_rootless (by assumption))
      | with_reducible exact named_rootless (target_rootless (by assumption))
      | with_reducible exact named_rootless (atom_rootless (by assumption))
      | with_reducible exact hParts (by assumption) fun _ _ _ made => expr_rootless made
      | with_reducible exact hNext
      | with_reducible exact hResume
      | with_reducible exact hAgain
      | with_reducible exact hOnEdge _ _
      | with_reducible exact hAlone _ _
      | with_reducible exact aims_none
      | with_reducible exact aims_follow quiet _
      | with_reducible exact aims_enter quiet _ _
      | with_reducible exact aims_join quiet _ _ _
      | exact hChain _ _ _ _ _ (by assumption) _ _ _ (by assumption)
      | exact aims_own quiet _ (by decide)
      | exact aims_loop quiet (by assumption)
      | exact aims_resume quiet (aims_follow quiet _)
      | exact fun _ e => by
          cases e
          exact named_cons (hJoin at_ _ _ _ _ _ (by assumption) _ _ _ _) named_nil
      | (intro a e
         obtain ⟨⟨_, _⟩, _, e⟩ := Option.bind_eq_some_iff.mp e
         exact aims_follow quiet _ a e)
      | exact bring_zip fun ⟨_, _⟩ there _ =>
          have step := hSteps (test_apart dispatched rfl).1 (test_apart dispatched rfl).2 _ _ _ (fun _ => named_nil)
            (value_fair reads hf _) _ there
          hWith _ _ _ _ _ (hOnEdge _ _) step.2 step.1
      | exact hArms (test_apart dispatched rfl).1 (test_apart dispatched rfl).2 _ _ _ _ named_nil (fun _ => named_nil)
          (value_fair reads hf _)
      | exact hArms (test_apart dispatched rfl).1 (test_apart dispatched rfl).2 _ _ _ _
          (some_part (expr_rootless (by assumption)) (fun _ => List.mem_of_mem_take) _)
          (some_part (expr_rootless (by assumption)) fun _ mem => List.mem_of_mem_drop (List.mem_filter.mp mem).1)
          (matched_fair reads hf _ _ _ _ _)
      | with_reducible refine hBranches _ _ ?_
      | with_reducible refine hReturning _ _ ?_
      | with_reducible refine hReturningCall _ _ _ ?_
      | with_reducible refine hObject _ _ _ _ _ ?_ ?_
      | with_reducible refine hStart _ _ ?_
      | with_reducible refine hCall _ _ _ _ ?_ ?_
      | with_reducible refine hEdge _ _ _ _ _ ?_ ?_ ?_
      | with_reducible refine bring_append ?_ ?_
      | exact named_cons (now rfl (.inl at_) _ _ _ _ _) named_nil
      | exact named_cons (hGive at_ (kind_own dispatched (by decide)) _ _ (by assumption) _ _ _) named_nil
      | exact named_map fun _ _ => trivial
      | with_reducible refine named_append ?_ ?_
      | exact named_cons trivial named_nil
      | with_reducible refine named_cons trivial ?_
      | split
      | (dsimp only)

set_option maxHeartbeats 1000000 in
/-- A return that is being finished goes on at its own statement, with no new
root. -/
theorem stmtEdges_finish (stands : stmtAt f.body pt.pos = some t) (prod : s.prod = t.stmt.prod)
    (fin : Finishing pt.phase) (kind : pt.phase = 12 ∨ t.stmt.prod = "let_stmt") (rd : ActReads σ) (fuel : Nat) :
    AllBring f pt (stmtEdges prm sp src f pt s rd fuel) := by
  have tests : pt.phase = 12 ∨ (testKind? s).getD s.prod = "let_stmt" ∨ (testKind? s).getD s.prod = "if_stmt" ∨
      (testKind? s).getD s.prod = "match_stmt" := kind.imp_right fun is => by
    cases test : testKind? s with
    | none => exact .inl (prod.trans is)
    | some k => exact .inr (testKind_cases test)
  have small : ¬leavePhase 0 ≤ pt.phase := by
    unfold Finishing at fin
    unfold leavePhase
    omega
  have no_est : ∀ x ∈ ([] : List String), ¬Own f pt.pos x := fun _ h => by cases h
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form' i moved fields apart values tag targets binders guard
  have hEnding : ∀ (k : Nat) acts call, AllBring f pt (ending k acts call) := by
    intro k acts call
    refine bring_exits fun e he => ?_
    simp only [ending] at he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    exact fun no => nomatch no
  have hReturning : pt.phase ≠ 12 → ∀ k, AllBring f pt (returning k []) := by
    intro twelve k
    simp only [returning]
    split
    · exact hEnding _ _ _
    · refine bring_flat fun x hx => ?_
      simp only [returned, List.mem_map, Option.mem_toList] at hx
      obtain ⟨p, via, rfl⟩ := hx
      refine mk_brings reads hf stands (aims_finish ?_ fun e => absurd e twelve) no_est
        (named_append named_nil ?_) fun _ e => by cases e
      · unfold Finishing
        rcases leavesVia_cases via with e | e | e | e | e <;> omega
      · dsimp only
        split
        · exact named_map fun _ _ => trivial
        · exact named_nil
  have hTwelve : ∀ (bs : List (String × String)), AllBring f pt (edge 0 (some ((pt.pos, 13), []))
      (bs.map fun b => .leave (referentName b.2)) none []) := fun bs =>
    mk_brings reads hf stands (aims_finish (.inr (.inr (.inr (.inl rfl)))) fun _ => rfl) no_est
      (named_map fun _ _ => trivial) fun _ e => by cases e
  clear_value callEdgeWith callEdge onEdge branches armSteps armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone succeeded failed returned
  rw [ite_eq_right small]
  clear small
  generalize (testKind? s).getD s.prod = d at tests ⊢
  generalize at_ : pt.phase = phase at tests ⊢
  split
  all_goals first
    | with_reducible exact hEnding _ _ _
    | exact hReturning (by rw [at_]; decide) _
    | (split
       · exact hTwelve _
       · exact bring_nil)
    | exact bring_nil
    | exact absurd fin (by rw [at_]; simp [Finishing])
    | exact absurd tests (by decide)

end Source

end Kernel.DescribeProof.ScopeRoots
