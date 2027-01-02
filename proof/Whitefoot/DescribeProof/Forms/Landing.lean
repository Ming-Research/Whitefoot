module

public import Whitefoot.DescribeProof.Forms.Plain
public import Whitefoot.DescribeProof.Forms.PlainTrees
public import Whitefoot.DescribeProof.Formed.Released
public import Whitefoot.DescribeProof.SiteTargets

/-!
# Where the edges of the plain group go (part L8, #2025)

An edge of a plain statement goes to a point control comes to from another
statement, or to a point of its own statement's on the way out: the phase that
takes an edge of a test, or the completion of an atomic statement it leaves
(`plain_lands`). At neither does a row take what an earlier row of the statement
kept, and no such statement returns, so no hidden slot is listed there
(`plain_slots`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.SiteTargets DescribeProof.FirstReads

private theorem node_prod (p : String) (ks : List Tree) : (Tree.node p ks).prod = p := rfl

private theorem node_kids (p : String) (ks : List Tree) : (Tree.node p ks).kids = ks := rfl

private theorem leaf_prod (t : Tok) : (Tree.leaf t).prod = "" := rfl

/-! ## A statement that does not return -/

section Exits

variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt}

/-- The exit recorded by the statement, independent of how many steps
it takes to leave the scopes around it. -/
def statementExit (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (pos : SPos) (s : Tree) : Option SymExit :=
  let nm0 := fun (tag : String) => s!"{pos}.0 {tag}"
  let resultTy : Option σ.Ty := (sp.declared f.name).map (·.resultTy)
  let failure : Option (σ.Ty × Nat) := do
    let ty ← resultTy
    let k ← indexIn "Err" (← σ.variants ty)
    return (ty, k)
  if s.prod == "return_stmt" then
    match s.kids.filter (·.prod == "expr") with
    | [e] =>
      let named := (declaredCall? prm sp src f.name e).isSome || (objectOf prm src e).isSome ||
        (tailArgs prm src f e).isSome
      let variant := match e.kids with
        | [.node "call" ck] =>
          match resolveCall prm src (.node "call" ck) with
          | .construction tag _ => some [tag]
          | _ => none
        | _ => none
      some { value := nm0 (if named then "result" else "value"), info := { mayHold := variant } }
    | _ => resultTy.map fun _ => { value := nm0 "values", info := { mayHold := none } }
  else if (propagated? s).isSome then failure.map fun (_, k) => { value := nm0 "failed", info := .propagated k }
  else none

variable {allowed : Option SymExit}

/-- Every ending edge uses the same exit description. -/
def ExitsAs (allowed : Option SymExit) (es : List (SymEdge σ)) : Prop :=
  ∀ e ∈ es, ∀ x, e.exit = some x → allowed = some x

theorem continues_nil : ExitsAs allowed ([] : List (SymEdge σ)) := fun _ h => by cases h

theorem continues_append {xs ys : List (SymEdge σ)} (h : ExitsAs allowed xs) (h' : ExitsAs allowed ys) :
    ExitsAs allowed (xs ++ ys) :=
  fun e mem => (List.mem_append.1 mem).elim (h e) (h' e)

theorem continues_flat {α : Type} {l : List α} {F : α → List (SymEdge σ)} (each : ∀ x ∈ l, ExitsAs allowed (F x)) :
    ExitsAs allowed (l.flatMap F) := by
  intro e he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
  exact each x hx e he

theorem continues_map {xs : List (SymEdge σ)} (g : SymEdge σ → SymEdge σ) (kept : ∀ e, (g e).exit = e.exit)
    (h : ExitsAs allowed xs) : ExitsAs allowed (xs.map g) := by
  intro e mem
  obtain ⟨e0, inner, rfl⟩ := List.mem_map.1 mem
  exact fun x eq => h e0 inner x ((kept e0).symm.trans eq)

theorem continues_mk {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)} :
    ExitsAs allowed (mkEdge f pt established k q acts call owns) := by
  intro e he
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, he⟩ := List.mem_map.1 he
  cases call with
  | none =>
    subst he
    intro x impossible
    cases impossible
  | some c =>
    subst he
    intro x impossible
    cases impossible

set_option maxHeartbeats 2000000 in
theorem stmtEdges_exit (prm : RowParams) (sp : SourceStateParams σ) (src : Source) {s : Tree} (rd : ActReads σ)
    (fuel : Nat) :
    ExitsAs (statementExit prm sp src f pt.pos s) (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  let expected := statementExit prm sp src f pt.pos s
  change ExitsAs expected _
  have hEdge : ∀ (k : Nat) q acts call owns, ExitsAs expected (edge k q acts call owns) :=
    fun _ _ _ _ _ => continues_mk
  have hWith : ∀ est (k : Nat) q dc after, ExitsAs expected (callEdgeWith est k q dc after) := by
    intro est k q dc after
    simp only [callEdgeWith]
    split
    · exact continues_mk
    · exact continues_nil
  have hCall : ∀ (k : Nat) q dc after, ExitsAs expected (callEdge k q dc after) :=
    fun k q dc after => hWith [] k q dc after
  have hBranches : ∀ acts c, ExitsAs expected (branches acts c) := by
    intro acts c
    exact continues_append (hEdge _ _ _ _ _) (hEdge _ _ _ _ _)
  have hArms : ∀ acts after v m, ExitsAs expected (armEdges acts after v m) := by
    intro acts after v m
    simp only [armEdges]
    exact continues_flat fun ⟨⟨_, _⟩, _⟩ _ => continues_mk
  have hEnding : ∀ (k : Nat) acts call, ExitsAs expected (ending k acts call) := by
    intro k acts call e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    intro y eq
    change some x = some y at eq
    have recorded : exitValue = some x := Option.mem_def.1 (Option.mem_toList.1 hx)
    exact recorded.trans eq
  have hReturning : ∀ (k : Nat) acts, ExitsAs expected (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _
    · exact continues_flat fun _ _ => hEdge _ _ _ _ _
  have hReturningCall : ∀ (k : Nat) dc after, ExitsAs expected (returningCall k dc after) := by
    intro k dc after
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _
      · exact continues_nil
    · exact continues_flat fun _ _ => hCall _ _ _ _
  have hObject : ∀ q e name holder after, ExitsAs expected (objectEdge q e name holder after) := by
    intro q e name holder after
    simp only [objectEdge]
    split
    · split
      · exact continues_map _ (fun _ => rfl) (hEdge _ _ _ _ _)
      · exact continues_nil
    · exact continues_nil
  have hStart : ∀ q e, ExitsAs expected (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · exact continues_map _ (fun _ => rfl) (hEdge _ _ _ _ _)
    · exact continues_nil
  have hApart : ∀ es, apart = some es → ExitsAs expected es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      repeat' first
        | exact continues_nil
        | exact hEdge _ _ _ _ _
        | split
        | (dsimp only)
    · cases h
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed alone discarding
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ _
  rw [ite_eq_right leaving]
  clear leaving
  generalize (testKind? s).getD s.prod = d
  generalize pt.phase = phase
  split
  all_goals
    with_reducible repeat' first
      | exact continues_nil
      | exact hBranches _ _
      | exact hArms _ _ _ _
      | (refine continues_flat fun ⟨⟨_, _⟩, _⟩ _ => hWith _ _ _ _ _)
      | (refine continues_append ?_ ?_)
      | exact hEnding _ _ _
      | exact hReturning _ _
      | exact hReturningCall _ _ _
      | exact hEdge _ _ _ _ _
      | exact hCall _ _ _ _
      | exact hObject _ _ _ _ _
      | exact hStart _ _
      | exact hApart _ rfl
      | split
      | (dsimp only)

/-- A statement that neither returns nor propagates has no edge that ends the
activation. -/
theorem stmtEdges_continue (prm : RowParams) (sp : SourceStateParams σ) (src : Source) {s : Tree} (rd : ActReads σ)
    (fuel : Nat) (ret : s.prod ≠ "return_stmt") (passed : propagated? s = none) :
    ∀ e ∈ stmtEdges prm sp src f pt s rd fuel, e.exit = none := by
  intro e he
  cases h : e.exit with
  | none => rfl
  | some x =>
    have found := stmtEdges_exit prm sp src rd fuel e he x h
    simp only [statementExit, beq_false_of_ne ret, passed, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, reduceCtorEq] at found

/-- The position of what the code records of an activation's ends is that of an
edge that ends it. -/
theorem exits_at {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {settled : List (SPt × HeaderInfo)}
    {sig : EntrySig σ} (entry : sp.entry f = some sig) {x} (hx : x ∈ (buildFn prm sp src f settled).exits) :
    ∃ e ∈ exitEdges prm sp src f, x.point.fn = e.src.fn ∧ x.point.pos = e.src.pos ∧
      e.exit = some ⟨x.value, x.info⟩ := by
  have eq : (buildFn prm sp src f settled).exits =
      ((exitEdges prm sp src f).filterMap SymEdge.exitPoints).map (·.2) := by
    unfold buildFn
    rw [entry]
    rfl
  rw [eq] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨e, he, made⟩ := List.mem_filterMap.1 hy
  refine ⟨e, he, ?_⟩
  unfold SymEdge.exitPoints at made
  obtain ⟨x, exit, rfl⟩ := Option.map_eq_some_iff.1 made
  exact ⟨rfl, rfl, exit⟩

end Exits

section Whole

variable {R : Reader} {src : SourceProgram} {fn : SourceFn} {pos : SPos} {s0 : Tree}

theorem ending_at (reads : R.Reads src) (hf : fn ∈ (R.source src).fns)
    {x : ExitPoint (R.setting src)} (hx : x ∈ (R.symbolic src).exits) (sameFn : x.point.fn = fn.name) :
    ∃ e : SymEdge (R.setting src), e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn e.src ∧
      e.src.pos = x.point.pos ∧ e.exit = some ⟨x.value, x.info⟩ := by
  rw [symbolic_exits] at hx
  obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨settled, eq⟩ := part_exits R src g
  rw [eq] at hx
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  obtain ⟨e, he, atFn, atPos, exit⟩ := exits_at entry hx
  have he := (List.mem_filter.1 he).1
  rw [fnEdges_eq] at he
  obtain ⟨he, _⟩ := List.mem_filter.1 he
  obtain ⟨he, gfn, _, _⟩ := edge_at _ _ _ g he
  obtain rfl : g = fn := same_of_nodup_map reads.functionKeys g hg fn hf
    (gfn.symm.trans (atFn.symm.trans sameFn))
  exact ⟨e, he, atPos.symm, exit⟩

/-- A statement that neither returns, propagates nor moves a part records no end
of its function's activation. -/
theorem no_exits (reads : R.Reads src) (hf : fn ∈ (R.source src).fns) (stands : stmtAt fn.body pos = some s0)
    (ret : s0.stmt.prod ≠ "return_stmt") (passed : propagated? s0.stmt = none)
    (moved : partMove? (scopeAt fn pos) s0.stmt = none) :
    (R.symbolic src).exits.filter (fun x => x.point.fn == fn.name && x.point.pos == pos) = [] := by
  refine List.filter_eq_nil_iff.2 fun x hx same => ?_
  obtain ⟨sameFn, samePos⟩ := Bool.and_eq_true_iff.1 same
  obtain ⟨e, he, atPos, ends⟩ := ending_at reads hf hx (beq_iff_eq.1 sameFn)
  have here := atPos.trans (beq_iff_eq.1 samePos)
  have listed : listStage? (R.params src) (R.source src) fn.name s0.stmt e.src.phase = none := by
    simp [listStage_eq, ret]
  simp only [symEdgesOf, here, stands, listed, statementMove_none moved] at he
  rw [stmtEdges_continue _ _ _ _ _ ret passed e he] at ends
  cases ends

end Whole

/-! ## Where the edges go -/

section Lands

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {pt : SourcePt} {s0 s : Tree} {rd : ActReads σ} {fuel : Nat}

/-- Where the edges of a plain statement go: where control comes to from another
statement, or, from phase 0, to a point of the statement's own on its way out. -/
def Lands (fn : SourceFn) (pt : SourcePt) (p : SPos × Nat) : Prop :=
  Came fn.body p ∨ (p.1 = pt.pos ∧ pt.phase = 0 ∧ (leavePhase 0 ≤ p.2 ∨ p.2 = 12))

/-- An edge goes to a point of the same function that `Lands` holds of. -/
def Landed (fn : SourceFn) (pt : SourcePt) (e : SymEdge σ) : Prop :=
  e.dst.fn = pt.fn ∧ e.dst.caller = none ∧ Lands fn pt (e.dst.pos, e.dst.phase)

theorem following_came {q : SPos} {a : Arrival} (h : followingWith fn.body q = some a) : Came fn.body a.1 :=
  resume_came _ _ _ _ _ h

theorem enter_came {q : SPos} {k : Nat} {a : Arrival} (h : enterWith fn.body q k = some a) : Came fn.body a.1 :=
  resume_came _ _ _ _ _ h

theorem mk_landed {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)}
    (goes : ∀ a, q = some a → Lands fn pt (throughCompletion fn.body pt.pos pt.phase a).1) :
    ∀ e ∈ mkEdge fn pt established k q acts call owns, Landed fn pt e := by
  intro e he
  unfold mkEdge at he
  obtain ⟨t, mem, made⟩ := List.mem_map.1 he
  obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 (Option.mem_toList.1 mem))
  have lands := goes a rfl
  revert made lands
  generalize throughCompletion fn.body pt.pos pt.phase a = t
  obtain ⟨⟨pos, phase⟩, passed⟩ := t
  intro made lands
  cases call with
  | none =>
    subst made
    exact ⟨rfl, rfl, lands⟩
  | some c =>
    subst made
    exact ⟨rfl, rfl, lands⟩

/-- An edge past the statement or into one of its blocks completes no atomic
statement on the way. -/
theorem mk_stays (stands : stmtAt fn.body pt.pos = some s0) {established : List String} {k : Nat} {q : Option Arrival}
    {acts : List (Act σ)} {owns : List (String × String)}
    (goes : ∀ a, q = some a → followingWith fn.body pt.pos = some a ∨ ∃ i, enterWith fn.body pt.pos i = some a) :
    ∀ e ∈ mkEdge fn pt established k q acts none owns, Landed fn pt e := by
  refine mk_landed fun a eq => ?_
  rw [stays stands (goes a eq)]
  rcases goes a eq with h | ⟨i, h⟩
  · exact .inl (following_came h)
  · exact .inl (enter_came h)

/-- From phase 0 it may. -/
theorem mk_first (first : pt.phase = 0) {established : List String} {k : Nat} {q : Option Arrival}
    {acts : List (Act σ)} {owns : List (String × String)} (goes : ∀ a, q = some a → Lands fn pt a.1) :
    ∀ e ∈ mkEdge fn pt established k q acts none owns, Landed fn pt e := by
  refine mk_landed fun a eq => ?_
  unfold throughCompletion
  split
  · exact .inr ⟨rfl, first, .inr rfl⟩
  · exact goes a eq

theorem test_goes {k : Nat} {a : Arrival} (h : testEdge fn.body pt.pos s (followingWith fn.body pt.pos) k = some a) :
    followingWith fn.body pt.pos = some a ∨ ∃ i, enterWith fn.body pt.pos i = some a := by
  unfold testEdge at h
  split at h
  · exact .inr ⟨k, h⟩
  · exact .inl h

/-- Each edge of a test goes on its way or to the phase that takes it. -/
theorem target_lands (stands : stmtAt fn.body pt.pos = some s0) (first : pt.phase = 0) {established : List String}
    {k : Nat} {a : Arrival} (h : testTarget posInfo fn pt.pos pt.phase established s k
      (testEdge fn.body pt.pos s (followingWith fn.body pt.pos) k) = some a) : Lands fn pt a.1 := by
  unfold testTarget at h
  obtain ⟨t, found, eq⟩ := Option.map_eq_some_iff.1 h
  have goes := test_goes found
  dsimp only at eq
  rw [stays stands goes] at eq
  split at eq
  · subst eq
    rcases goes with h | ⟨i, h⟩
    · exact .inl (following_came h)
    · exact .inl (enter_came h)
  · subst eq
    refine .inr ⟨rfl, first, .inl ?_⟩
    show 20 + 0 ≤ 20 + k
    omega

/-- Phase 8 is an atomic statement's alone. -/
theorem other_eight {name : String} {pos : SPos} {caller : Option SiteCaller} (kind : s.prod ≠ "atomic_stmt") :
    stmtEdges prm sp src fn ⟨name, pos, 8, caller⟩ s rd fuel = [] := by
  have other : (testKind? s).getD s.prod ≠ "atomic_stmt" := by
    unfold testKind?
    split
    all_goals first
      | exact kind
      | exact (by decide : "if_stmt" ≠ "atomic_stmt")
      | exact (by decide : "match_stmt" ≠ "atomic_stmt")
  simp only [stmtEdges, early8, ↓reduceIte]
  generalize (testKind? s).getD s.prod = tested at other
  split
  all_goals first
    | rfl
    | exact absurd rfl other
    | (exfalso; omega)
    | contradiction

/-- A conditional's edges at phase 0. -/
theorem branch_lands (stands : stmtAt fn.body pt.pos = some s0) (first : pt.phase = 0) {acts acts' : List (Act σ)}
    {established established' : List String} :
    ∀ e ∈ mkEdge fn pt [] 0 (testTarget posInfo fn pt.pos pt.phase established s 0
          (testEdge fn.body pt.pos s (followingWith fn.body pt.pos) 0)) acts none [] ++
        mkEdge fn pt [] 1 (testTarget posInfo fn pt.pos pt.phase established' s 1
          (testEdge fn.body pt.pos s (followingWith fn.body pt.pos) 1)) acts' none [], Landed fn pt e := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact mk_first first (fun a h => target_lands stands first h) e he
  · exact mk_first first (fun a h => target_lands stands first h) e he

/-- Phase 0 of a plain statement. -/
theorem opening_lands (stands : stmtAt fn.body pt.pos = some s0) (grown : Grown s) (first : pt.phase = 0)
    (group : openingGroup prm sp src fn.name s = .plain) : ∀ e ∈ stmtEdges prm sp src fn pt s rd fuel, Landed fn pt e := by
  obtain ⟨name, pos, phase, caller⟩ := pt
  obtain rfl : phase = 0 := first
  obtain ⟨calls, passed, kinds⟩ := plain_opening group
  have next : ∀ {q : SPos} a, followingWith fn.body q = some a → Lands fn ⟨name, pos, 0, caller⟩ a.1 :=
    fun _ h => .inl (following_came h)
  intro e he
  rcases kinds with kind | ⟨kind, form, value⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
    rcases kind with kind | kind | kind | kind | kind | kind | kind | kind
    · have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
      simp only [stmtEdges, early0, test, kind, Option.getD_none, ↓reduceIte] at he
      exact mk_first rfl (fun a h => .inl (enter_came h)) e he
    · have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
      simp only [stmtEdges, early0, test, kind, Option.getD_none, ↓reduceIte] at he
      exact mk_first rfl next e he
    · have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
      cases loop : enclosingLoop fn.body pos (labelOf s.kids) with
      | none =>
        simp only [stmtEdges, early0, test, kind, loop, Option.getD_none, ↓reduceIte] at he
        cases he
      | some q =>
        simp only [stmtEdges, early0, test, kind, loop, Option.getD_none, ↓reduceIte] at he
        exact mk_first rfl next e he
    · have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
      cases loop : enclosingLoop fn.body pos (labelOf s.kids) with
      | none =>
        simp only [stmtEdges, early0, test, kind, loop, Option.getD_none, ↓reduceIte] at he
        cases he
      | some q =>
        simp only [stmtEdges, early0, test, kind, loop, Option.getD_none, ↓reduceIte] at he
        split at he
        · next counted =>
          refine mk_first rfl (fun a h => ?_) e he
          cases h
          exact .inl (.inr (.inr (.inr (.inr ⟨rfl, beq_iff_eq.1 counted⟩))))
        · exact mk_first rfl (fun a h => .inl (enter_came h)) e he
    · have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
      cases kids : s.kids with
      | nil =>
        simp only [stmtEdges, early0, test, kind, kids, Option.getD_none, ↓reduceIte] at he
        cases he
      | cons c rest =>
        obtain ⟨_, declared, spawn, object, _, noStart⟩ := calls (.node "expr" [c]) (by simp [rowExprs, kind, kids])
        simp only [stmtEdges, early0, test, kind, kids, declared, startedCall?, spawn, noStart, Option.map_none, object, Option.getD_none, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte] at he
        split at he
        · exact mk_first rfl next e he
        · cases he
    · have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
      cases init : enclosingInit fn.body pos with
      | none =>
        simp only [stmtEdges, early0, test, kind, init, Option.getD_none, ↓reduceIte] at he
        cases he
      | some q =>
        cases expr : s.kids.find? (·.prod == "expr") with
        | none =>
          simp only [stmtEdges, early0, test, kind, init, expr, Option.getD_none, ↓reduceIte] at he
          cases he
        | some c =>
          obtain ⟨_, declared, _, object, _, _⟩ := calls c (by simp [rowExprs, kind, expr])
          simp only [stmtEdges, early0, test, kind, init, expr, declared, object, Option.getD_none, ↓reduceIte] at he
          split at he
          · exact mk_first rfl next e he
          · cases he
    · have plain : valueForm? s = none := by simp [valueForm?, kind]
      have test : testKind? s = some "if_stmt" := by simp [testKind?, plain, kind]
      cases expr : s.kids.find? (·.prod == "expr") with
      | none =>
        simp only [stmtEdges, early0, test, plain, expr, Option.getD_none, Option.getD_some, ↓reduceIte] at he
        cases he
      | some c =>
        obtain ⟨_, declared, _, _⟩ := calls c (by simp [rowExprs, kind, expr])
        simp only [stmtEdges, early0, test, plain, expr, declared, Option.getD_none, Option.getD_some,
          ↓reduceIte] at he
        split at he
        · exact branch_lands (pt := ⟨name, pos, 0, caller⟩) stands rfl e he
        · cases he
    · have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
      cases target : s.kids.find? (·.prod == "place") with
      | none =>
        simp only [stmtEdges, early0, test, kind, target, Option.getD_none, ↓reduceIte] at he
        cases he
      | some p =>
        cases expr : s.kids.find? (·.prod == "expr") with
        | none =>
          simp only [stmtEdges, early0, test, kind, target, expr, Option.getD_none, ↓reduceIte] at he
          cases he
        | some c =>
          obtain ⟨_, declared, _, object, _, _⟩ := calls c (by simp [rowExprs, kind, expr])
          simp only [stmtEdges, early0, test, kind, target, expr, declared, object, Option.getD_none,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at he
          split at he
          · split at he
            · exact mk_first rfl next e he
            · cases he
          · cases he
  · obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
    have one : formOf (.node "let_stmt" ks) = none := by rw [← eq]; exact form
    obtain ⟨x, y, z, v, cs, rfl, _, _, _, right⟩ := let_kids (grown _ _ eq) one
    have kids : s.kids = [.leaf x, .leaf y, .leaf z, .node v cs] := by rw [eq]; rfl
    have shapes : Shapes (.ref v) [.node v cs] :=
      grown.kid (show Tree.node v cs ∈ s.kids by rw [kids]; simp) _ _ rfl
    simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at right
    rcases right with rfl | rfl | rfl | rfl
    · obtain ⟨c, u, rfl⟩ := right_kids shapes
      have noValue : valueForm? s = none := by simp [valueForm?, kids, Tree.prod]
      have test : testKind? s = none := by simp [testKind?, noValue, kind]
      obtain ⟨_, declared, spawn, object, _, noStart⟩ := calls (.node "expr" c)
        (by simp [rowExprs, kind, kids, letRights, node_prod, node_kids, leaf_prod])
      have found : ([.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" [.node "expr" c, .leaf u]] : List Tree).find?
          (·.prod == "ordinary_let_rhs") = some (.node "ordinary_let_rhs" [.node "expr" c, .leaf u]) := by
        simp [Tree.prod]
      have expr : (Tree.node "ordinary_let_rhs" [.node "expr" c, .leaf u]).kids.find? (·.prod == "expr") =
          some (.node "expr" c) := by simp [Tree.prod, Tree.kids]
      simp only [stmtEdges, early0, test, kind, form, passed, kids, found, expr, declared, startedCall?, spawn, noStart, Option.map_none, object,
        Option.getD_none, Option.any_none, Option.bind_some, Bool.false_eq_true, ↓reduceIte] at he
      split at he
      · exact mk_first rfl next e he
      · cases he
    · obtain ⟨u, c, w, rfl⟩ := propagated_kids shapes
      exact absurd passed (by simp [propagated?, kids, node_prod, node_kids, leaf_prod])
    · have is := value (.node "value_match" cs) (by simp [valueForm?, kind, kids, node_prod, leaf_prod])
      exact absurd is (by simp [Tree.prod])
    · obtain ⟨u, c, rest, rfl⟩ := tested_kids (.inr rfl) shapes
      have tests : valueForm? s = some (.node "value_if" (.leaf u :: .node "expr" c :: rest)) := by
        simp [valueForm?, kind, kids, node_prod, leaf_prod]
      have expr : (Tree.node "value_if" (.leaf u :: .node "expr" c :: rest)).kids.find? (·.prod == "expr") =
          some (.node "expr" c) := by simp [Tree.prod, Tree.kids]
      obtain ⟨_, declared, _, _⟩ := calls (.node "expr" c)
        (by simp [rowExprs, kind, kids, letRights, node_prod, node_kids, leaf_prod])
      have test : testKind? s = some "if_stmt" := by simp [testKind?, tests, Tree.prod]
      simp only [stmtEdges, early0, test, tests, expr, declared, Option.getD_some, ↓reduceIte] at he
      split at he
      · exact branch_lands (pt := ⟨name, pos, 0, caller⟩) stands rfl e he
      · cases he

/-- An edge of a plain statement goes where control comes to from another
statement, or out by a point of the statement's own. -/
theorem plain_lands (stands : stmtAt fn.body pt.pos = some s0) (grown : pt.phase = 0 → Grown s)
    (group : stmtGroup prm sp src fn.name s pt.phase = .plain) :
    ∀ e ∈ stmtEdges prm sp src fn pt s rd fuel, Landed fn pt e := by
  rcases plain_phase group with late | eight | ⟨one, kind⟩ | ⟨first, opening⟩
  · intro e he
    simp only [stmtEdges, eq_true late, ↓reduceIte] at he
    exact mk_stays stands (fun a h => test_goes h) e he
  · obtain ⟨name, pos, phase, caller⟩ := pt
    obtain rfl : phase = 8 := eight
    intro e he
    by_cases kind : s.prod = "atomic_stmt"
    · have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
      simp only [stmtEdges, early8, test, kind, Option.getD_none, ↓reduceIte] at he
      exact mk_stays stands (fun a h => .inl h) e he
    · rw [other_eight kind] at he
      cases he
  · obtain ⟨name, pos, phase, caller⟩ := pt
    obtain rfl : phase = 1 := one
    have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
    intro e he
    simp only [stmtEdges, early1, test, kind, Option.getD_none, ↓reduceIte] at he
    exact mk_stays stands (fun a h => .inr ⟨0, h⟩) e he
  · exact opening_lands stands (grown first) first opening

end Lands

/-! ## What is kept there -/

section Slots

variable {R : Reader} {src : SourceProgram} {fn : SourceFn} {pt : SourcePt} {s0 : Tree}

/-- A statement control comes to begins with no result an earlier row of it
kept. -/
theorem came_fresh {d : SourcePt} (fn_ : (R.source src).fn? d.fn = some fn) (came : Came fn.body (d.pos, d.phase)) :
    ∀ g pi, (R.source src).fn? d.fn = some g → posInfo g d.pos = some pi → Fresh d.phase pi := by
  intro g pi found info
  obtain rfl : fn = g := Option.some.inj (fn_.symm.trans found)
  obtain ⟨s1, at_, eq⟩ := Option.map_eq_some_iff.1 info
  have prod : ∀ {p : String}, prodAt fn.body d.pos = some p → pi.stmt.prod = p := by
    intro p h
    unfold prodAt at h
    rw [at_] at h
    rw [← eq]
    exact Option.some.inj h
  rcases came with h | h | h | ⟨h, k⟩ | ⟨h, k⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl ⟨h, prod k⟩)))
  · exact .inr (.inr (.inr (.inr (.inr ⟨.inr h, prod k⟩))))

/-- The row at a point is the statement's, or that of a site's launch, which
begins at no hidden binding. -/
theorem row_begins (reads : R.Reads src) {d : SourcePt} (plain : d.caller = none)
    (header : d.phase ≠ 2) (leave : d.phase ≠ runLeavePhase) (resume : d.phase ≠ loopLaunchPhase) {act : ActId}
    (own : Begins (fun r => r ≠ .binding act (hiddenName "result" d.pos))
      (sourceRowOf (R.params src) (R.source src) posInfo d act)) :
    Begins (fun r => r ≠ .binding act (hiddenName "result" d.pos)) (Code.rowAt (R.code src) d act) := by
  show Begins _ ((R.code src).rowAt d act)
  unfold SiteCode.rowAt
  split
  · exact launch_begins (fun g hg => reads_unhashed reads hg) _ _ _
  · rw [plain]
    show Begins _ ((R.code src).plainRow d act)
    unfold SiteCode.plainRow
    split
    · exact own
    · simp only [beq_eq_false_iff_ne.2 header, beq_eq_false_iff_ne.2 leave, beq_eq_false_iff_ne.2 resume,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact own

/-- A successor reached by ordinary statement flow needs no result slot. -/
theorem came_slots (reads : R.Reads src) {d : SourcePt} (plain : d.caller = none)
    (fn' : (R.source src).fn? d.fn = some fn) (came : Came fn.body (d.pos, d.phase)) (act : ActId) :
    hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) d act) d act = [] := by
  have phases : d.phase ≠ 2 ∧ d.phase ≠ runLeavePhase ∧ d.phase ≠ loopLaunchPhase := by
    unfold runLeavePhase loopLaunchPhase
    rcases came with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only at h <;> omega
  refine SitePlaces.no_slots ?_ (row_begins reads plain phases.1 phases.2.1 phases.2.2
    (fresh_begins (fun g hg => reads_unhashed reads hg) plain (came_fresh fn' came) act))
  rcases came with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only at h <;> omega

/-- No hidden slot is listed where an edge of a plain statement goes. -/
theorem plain_slots (reads : R.Reads src) (hf : fn ∈ (R.source src).fns) (fn_ : (R.source src).fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0)
    (first : pt.phase = 0 → s0.stmt.prod ≠ "return_stmt" ∧ propagated? s0.stmt = none ∧
      partMove? (scopeAt fn pt.pos) s0.stmt = none)
    {e : SymEdge (R.setting src)} (landed : Landed fn pt e) (act : ActId) :
    hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) e.dst act) e.dst act = [] := by
  obtain ⟨sameFn, plain, lands⟩ := landed
  have fn' : (R.source src).fn? e.dst.fn = some fn := by rw [sameFn]; exact fn_
  rcases lands with came | ⟨here, zero, late⟩
  · exact came_slots reads plain fn' came act
  · obtain ⟨ret, passed, moved⟩ := first zero
    have here : e.dst.pos = pt.pos := here
    have late : leavePhase 0 ≤ e.dst.phase ∨ e.dst.phase = 12 := late
    have phases : e.dst.phase ≠ 2 ∧ e.dst.phase ≠ runLeavePhase ∧ e.dst.phase ≠ loopLaunchPhase := by
      unfold leavePhase at late
      unfold runLeavePhase loopLaunchPhase
      omega
    have begins := row_begins reads plain phases.1 phases.2.1 phases.2.2 (act := act) (later_begins plain late (by
      intro g pi found info
      obtain rfl : fn = g := Option.some.inj (fn'.symm.trans found)
      obtain ⟨s1, at_, eq⟩ := Option.map_eq_some_iff.1 info
      rw [here, stands] at at_
      cases at_
      have is : pi.stmt = s0.stmt := by rw [← eq]
      simp [listStage_eq, is, ret]) act)
    have named : e.dst.fn = fn.name := (by simpa using List.find?_some fn' : fn.name = e.dst.fn).symm
    revert begins
    generalize Code.rowAt (R.code src) e.dst act = row
    intro begins
    unfold hiddenSlots
    dsimp only
    refine List.append_eq_nil_iff.mpr ⟨List.append_eq_nil_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · cases row <;> first | rfl | exact ite_eq_right fun e => begins (congrArg Place.root e)
    · split
      · simp only [named, here, no_exits reads hf stands ret passed moved, List.flatMap_nil]
      · rfl
    · rw [fn', Option.bind_some, here, stands]
      dsimp only [Option.map_some]
      exact ite_eq_right (by simpa using ret)

end Slots

end FormsProof

end Kernel
